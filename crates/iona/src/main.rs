//! The Iona compiler driver.

use std::process::ExitCode;

use iona_base::Code;

const USAGE: &str = "usage: iona explain <code>";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args.as_slice() {
        ["explain", name] => explain(name),
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(1)
        }
    }
}

/// Prints the explanation of a diagnostic code, or lists the known codes.
fn explain(name: &str) -> ExitCode {
    match Code::from_name(name) {
        Some(code) => {
            println!("{}", code.explanation());
            ExitCode::SUCCESS
        }
        None => {
            let known: Vec<&str> = Code::ALL.iter().map(|code| code.name()).collect();
            eprintln!(
                "unknown diagnostic code `{name}`; known codes: {}",
                known.join(", ")
            );
            ExitCode::from(1)
        }
    }
}
