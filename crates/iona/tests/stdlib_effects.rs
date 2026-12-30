//! End-to-end tests for stdlib host effect resources (`console`, `file`, `env`, `rand`):
//! least-privilege lattice checks, `with`-provider pure overrides, and pure-by-default HashMap.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

fn error_codes(name: &str, text: &str) -> Vec<&'static str> {
    let dir = std::env::temp_dir().join(format!("iona-stdeff-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("test.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.bugs.is_empty(), "{name}: bugs: {:?}", read.bugs);
    read.diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect()
}

fn run_ok(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-stdeff-ok-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("test.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.bugs.is_empty(), "{name}: bugs: {:?}", read.bugs);
    let errors: Vec<_> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| format!("{}: {}", d.code.name(), d.message))
        .collect();
    assert!(errors.is_empty(), "{name}: errors: {errors:?}");
    let ran = run_main(&read.program, &map, &Limits::default()).expect("main runs");
    match ran {
        Ran::Value { text, run } => {
            assert!(run.leaks.is_empty(), "{name}: leaks: {:?}", run.leaks);
            text
        }
        Ran::Stop { name: stop, .. } => panic!("{name}: stopped with {stop}"),
    }
}

#[test]
fn file_and_console_ops_are_orthogonal_under_least_privilege() {
    let write_under_read = "\
import std.effects with IoError
import std.fs with file
import std.unit with Unit
import std.result with Result
fn f () -> Result[Unit, IoError] ! {file.read} = file.write \"a\" \"b\"
fn main () -> Int = 0
";
    assert_eq!(
        error_codes("file_write_under_read", write_under_read),
        ["undeclared-effect"]
    );

    let read_under_write = "\
import std.effects with IoError
import std.console with console
import std.string with String
import std.result with Result
fn f () -> Result[String, IoError] ! {console.write} = console.read_line ()
fn main () -> Int = 0
";
    assert_eq!(
        error_codes("console_read_under_write", read_under_write),
        ["undeclared-effect"]
    );

    let wildcard_covers = "\
import std.effects with IoError
import std.console with console
import std.fs with file, FileMeta
import std.os with env, rand
import std.unit with Unit
import std.option with Option
import std.result with Result
import std.string with String
import std.internals.bits with U64
fn use_fs () -> Result[FileMeta, IoError] ! {file.*} = file.metadata \"/tmp\"
fn use_con () -> Result[Unit, IoError] ! {console.*} = console.write_line \"hi\"
fn use_env () -> Option[String] ! {env.*} = env.get \"HOME\"
fn use_rand () -> U64 ! {rand.*} = rand.u64 ()
fn main () -> Int = 0
";
    assert_eq!(
        error_codes("wildcards", wildcard_covers),
        Vec::<&str>::new()
    );
}

#[test]
fn with_overrides_discharge_console_and_file_effects() {
    let text = "\
import std.effects with IoError
import std.console with console
import std.unit with Unit
import std.string with String
import std.result with Result, Ok
type FakeConsole {
  reply : String
  fn read_line (self : view FakeConsole) -> Result[String, IoError] = Ok self.reply
  fn write (self : view FakeConsole) (text : view String) -> Result[Unit, IoError] = Ok ()
  fn write_line (self : view FakeConsole) (text : view String) -> Result[Unit, IoError] = Ok ()
}
fn greet () -> Result[String, IoError] ! {console.read_line, console.write_line} = {
  let _ = console.write_line \"hello\"
  console.read_line ()
}
fn main () -> String ! {} = with console = FakeConsole { reply = \"iona\" } {
  match greet () {
    | Ok s -> s
    | Err e -> \"err\"
  }
}
";
    assert_eq!(run_ok("fake_console", text), "iona");
}

#[test]
fn hashmap_new_is_pure_and_with_seed_accepts_rand_effect() {
    let text = "\
import std.containers.map with HashMap
import std.os with rand
import std.internals.bits with U64, u64_from_int
import std.string with Bytes
import std.effects with IoError
import std.result with Result, Ok
type FakeRand {
  seed : U64
  fn u64 (self : view FakeRand) -> U64 = self.seed
  fn bytes (self : view FakeRand) (len : Int) -> Result[Bytes, IoError] = Ok (\"\".as_bytes)
}
partial fn pure_map () -> Int ! {} = {
  let m = HashMap.new ()
  let _ = m.insert \"k\" 42
  match m.get \"k\" { | Some v -> v | None -> 0 }
}
partial fn seeded_map () -> Int ! {rand.u64} = {
  let m = HashMap.with_seed (rand.u64 ())
  let _ = m.insert \"k\" 99
  match m.get \"k\" { | Some v -> v | None -> 0 }
}
partial fn main () -> Int ! {} = {
  let a = pure_map ()
  let b = with rand = FakeRand { seed = u64_from_int 123 } { seeded_map () }
  a + b
}
";
    assert_eq!(run_ok("pure_and_seeded_map", text), "141");
}

#[test]
fn default_host_console_works_and_with_takes_precedence() {
    use iona::pipeline::run_main_with_opt_and_host;
    use iona_mir::opt::OptSettings;
    use iona_vm::host::{FileMeta, HostBackend, HostError};
    use std::sync::{Arc, Mutex};

    struct RecordingHost {
        log: Arc<Mutex<Vec<String>>>,
        reply: String,
    }

    impl HostBackend for RecordingHost {
        fn console_read_line(&mut self) -> Result<String, HostError> {
            self.log.lock().unwrap().push("read".to_owned());
            Ok(self.reply.clone())
        }
        fn console_write(&mut self, text: &str) -> Result<(), HostError> {
            self.log.lock().unwrap().push(format!("write:{text}"));
            Ok(())
        }
        fn console_write_line(&mut self, text: &str) -> Result<(), HostError> {
            self.log.lock().unwrap().push(format!("writeln:{text}"));
            Ok(())
        }
        fn file_read(&mut self, _path: &str) -> Result<String, HostError> {
            Err(HostError::UnsupportedPlatform("test"))
        }
        fn file_write(&mut self, _path: &str, _content: &str) -> Result<(), HostError> {
            Err(HostError::UnsupportedPlatform("test"))
        }
        fn file_list(&mut self, _path: &str) -> Result<Vec<String>, HostError> {
            Err(HostError::UnsupportedPlatform("test"))
        }
        fn file_metadata(&mut self, _path: &str) -> Result<FileMeta, HostError> {
            Err(HostError::UnsupportedPlatform("test"))
        }
        fn env_get(&mut self, _key: &str) -> Option<String> {
            None
        }
        fn env_args(&mut self) -> Vec<String> {
            Vec::new()
        }
        fn rand_u64(&mut self) -> Result<u64, HostError> {
            Err(HostError::UnsupportedPlatform("test"))
        }
        fn rand_bytes(&mut self, _len: usize) -> Result<Vec<u8>, HostError> {
            Err(HostError::UnsupportedPlatform("test"))
        }
    }

    let text = "\
import std.effects with IoError
import std.console with console
import std.unit with Unit
import std.string with String
import std.result with Result, Ok, Err
type FakeConsole {
  reply : String
  fn read_line (self : view FakeConsole) -> Result[String, IoError] = Ok self.reply
  fn write (self : view FakeConsole) (text : view String) -> Result[Unit, IoError] = Ok ()
  fn write_line (self : view FakeConsole) (text : view String) -> Result[Unit, IoError] = Ok ()
}
fn main () -> String ! {console.write, console.write_line, console.read_line} = {
  let _ = console.write \"hi \"
  let _ = console.write_line \"world\"
  let overridden = with console = FakeConsole { reply = \"override\" } {
    let _ = console.write_line \"hidden\"
    match console.read_line () { | Ok s -> s | Err e -> \"err\" }
  }
  let host_line = match console.read_line () { | Ok s -> s | Err e -> \"err\" }
  overridden + \"+\" + host_line
}
";
    let dir = std::env::temp_dir().join(format!("iona-host-console-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("test.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.bugs.is_empty(), "bugs: {:?}", read.bugs);
    let errors: Vec<_> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| format!("{}: {}", d.code.name(), d.message))
        .collect();
    assert!(errors.is_empty(), "errors: {errors:?}");

    let log = Arc::new(Mutex::new(Vec::new()));
    let host = Box::new(RecordingHost {
        log: Arc::clone(&log),
        reply: "host".to_owned(),
    });
    let ran = run_main_with_opt_and_host(
        &read.program,
        &map,
        &Limits::default(),
        &OptSettings::default(),
        host,
    )
    .expect("main runs");
    match ran {
        Ran::Value { text, run } => {
            assert!(run.leaks.is_empty(), "leaks: {:?}", run.leaks);
            assert_eq!(text, "override+host");
        }
        Ran::Stop { name: stop, .. } => panic!("stopped with {stop}"),
    }
    assert_eq!(
        *log.lock().unwrap(),
        vec!["write:hi ", "writeln:world", "read"]
    );
}

#[test]
fn default_host_dispatches_file_env_and_rand_ops() {
    use iona::pipeline::run_main_with_opt_and_host;
    use iona_mir::opt::OptSettings;
    use iona_vm::host::{FileMeta, HostBackend, HostError};

    struct StubHost;

    impl HostBackend for StubHost {
        fn console_read_line(&mut self) -> Result<String, HostError> {
            Err(HostError::UnexpectedEof)
        }
        fn console_write(&mut self, _text: &str) -> Result<(), HostError> {
            Ok(())
        }
        fn console_write_line(&mut self, _text: &str) -> Result<(), HostError> {
            Ok(())
        }
        fn file_read(&mut self, path: &str) -> Result<String, HostError> {
            if path == "hello.txt" {
                Ok("abc".to_owned())
            } else {
                Err(HostError::NotFound)
            }
        }
        fn file_write(&mut self, _path: &str, _content: &str) -> Result<(), HostError> {
            Ok(())
        }
        fn file_list(&mut self, _path: &str) -> Result<Vec<String>, HostError> {
            Ok(vec!["a.iona".to_owned(), "b.iona".to_owned()])
        }
        fn file_metadata(&mut self, _path: &str) -> Result<FileMeta, HostError> {
            Ok(FileMeta {
                size: 123,
                is_dir: false,
                is_file: true,
            })
        }
        fn env_get(&mut self, key: &str) -> Option<String> {
            (key == "IONA_TEST").then(|| "ok".to_owned())
        }
        fn env_args(&mut self) -> Vec<String> {
            vec!["iona".to_owned(), "run".to_owned()]
        }
        fn rand_u64(&mut self) -> Result<u64, HostError> {
            Ok(7)
        }
        fn rand_bytes(&mut self, len: usize) -> Result<Vec<u8>, HostError> {
            Ok(vec![42u8; len])
        }
    }

    let text = "\
import std.effects with IoError
import std.fs with file, FileMeta
import std.os with env, rand
import std.unit with Unit
import std.string with String, Bytes
import std.vec with Vec
import std.option with Option, Some, None
import std.result with Result, Ok, Err
import std.internals.bits with U64, u64_to_int
fn main () -> Bool ! {file.*, env.*, rand.*} = {
  let wrote = match file.write \"hello.txt\" \"abc\" { | Ok _ -> True | Err _ -> False }
  let read_ok = match file.read \"hello.txt\" { | Ok s -> s == \"abc\" | Err _ -> False }
  let missing = match file.read \"missing.txt\" {
    | Ok _ -> False
    | Err _ -> True
  }
  let listed = match file.list \".\" {
    | Ok xs -> (xs.len == 2)
    | Err _ -> False
  }
  let meta_ok = match file.metadata \"hello.txt\" {
    | Ok m -> (m.size == 123) and (not m.is_dir) and m.is_file
    | Err _ -> False
  }
  let env_hit = match env.get \"IONA_TEST\" { | Some v -> v == \"ok\" | None -> False }
  let env_miss = match env.get \"NOPE\" { | Some _ -> False | None -> True }
  let args_ok = (env.args ()).len == 2
  let r_u64 = (u64_to_int (rand.u64 ())) == 7
  let r_bytes = match rand.bytes 4 { | Ok bs -> bs.length == 4 | Err _ -> False }
  wrote and read_ok and missing and listed and meta_ok and env_hit and env_miss and args_ok and r_u64 and r_bytes
}
";
    let dir = std::env::temp_dir().join(format!("iona-host-all-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("test.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.bugs.is_empty(), "bugs: {:?}", read.bugs);
    let errors: Vec<_> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| format!("{}: {}", d.code.name(), d.message))
        .collect();
    assert!(errors.is_empty(), "errors: {errors:?}");

    let ran = run_main_with_opt_and_host(
        &read.program,
        &map,
        &Limits::default(),
        &OptSettings::default(),
        Box::new(StubHost),
    )
    .expect("main runs");
    match ran {
        Ran::Value { text, run } => {
            assert!(run.leaks.is_empty(), "leaks: {:?}", run.leaks);
            assert_eq!(text, "True");
        }
        Ran::Stop { name: stop, .. } => panic!("stopped with {stop}"),
    }
}

#[test]
fn dir_handle_enforces_containment_with_pure_override() {
    let text = "\
import std.bool with Bool, True, False
import std.effects with IoError, PermissionDenied
import std.fs with file, FileMeta, DirHandle, open_dir
import std.result with Result, Ok, Err
import std.string with String
import std.unit with Unit
import std.vec with Vec
type EchoFile {
  tag : Int
  fn read (self : view EchoFile) (path : view String) -> Result[String, IoError] = Ok (path.concat \"\")
  fn write (self : view EchoFile) (path : view String) (content : view String) -> Result[Unit, IoError] = Ok ()
  fn list (self : view EchoFile) (path : view String) -> Result[Vec[String], IoError] = Err PermissionDenied
  fn metadata (self : view EchoFile) (path : view String) -> Result[FileMeta, IoError] = Err PermissionDenied
}
partial fn is_denied (r : Result[String, IoError]) -> Bool = match r {
  | Err PermissionDenied -> True
  | _ -> False
}
partial fn check (d : view DirHandle) -> Bool ! {file.read} = {
  let ok1 = match d.read \"guide.md\" {
    | Ok s -> s == \"./docs/guide.md\"
    | _ -> False
  }
  let ok2 = match d.read \"sub/../guide.md\" {
    | Ok s -> s == \"./docs/sub/../guide.md\"
    | _ -> False
  }
  let d1 = is_denied (d.read \"../secret.txt\")
  let d2 = is_denied (d.read \"sub/../../secret.txt\")
  let d3 = is_denied (d.read \"/etc/passwd\")
  let d4 = is_denied (d.read \"C:\\\\Windows\\\\win.ini\")
  let d5 = is_denied (d.read \"\")
  ok1 and ok2 and d1 and d2 and d3 and d4 and d5
}
partial fn main () -> Bool ! {} = with file = EchoFile { tag = 0 } {
  match open_dir \"./docs\" {
    | Ok d -> check d
    | Err e -> False
  }
}
";
    assert_eq!(run_ok("dir_handle_containment", text), "True");
}
