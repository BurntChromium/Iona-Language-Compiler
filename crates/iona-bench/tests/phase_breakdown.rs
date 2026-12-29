//! Detailed per-phase timing breakdown for `benchmarks/programs/{iter,hashmap}.iona`.
//!
//! Measures front-end (`load_program`), SIR lowering + monomorphization, MIR build/opt/emit,
//! bytecode encode/decode/verify, VM load/startup, and VM execution (both with hot paths enabled
//! and with hot paths disabled via `HotPathConfig::all_disabled()`).
//!
//! Run with:
//! `cargo test -p iona-bench --release --test phase_breakdown -- --ignored --nocapture`

use std::path::PathBuf;
use std::time::{Duration, Instant};

use iona::pipeline::load_program;
use iona_base::SourceMap;
use iona_bc::codec::{decode, encode};
use iona_bc::verify::verify as verify_unit;
use iona_mir::build::build;
use iona_mir::emit::emit;
use iona_mir::opt::{self, OptLevel, OptSettings};
use iona_mir::verify::verify as verify_mir;
use iona_vm::{
    HotPathConfig, Limits, load, run_function_consuming, run_function_consuming_with_hot_paths,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn measure_best<T>(runs: usize, mut f: impl FnMut() -> T) -> (Duration, T) {
    let mut best = Duration::MAX;
    let mut last = None;
    for _ in 0..runs {
        let t0 = Instant::now();
        let val = f();
        let dt = t0.elapsed();
        if dt < best {
            best = dt;
        }
        last = Some(val);
    }
    (best, last.unwrap())
}

fn breakdown(name: &str, opt_level: OptLevel) {
    let path = repo_root()
        .join("benchmarks/programs")
        .join(format!("{name}.iona"));

    let (t_frontend, (read, map)) = measure_best(3, || {
        let mut map = SourceMap::new();
        let read = load_program(&mut map, &path).expect("load_program");
        (read, map)
    });

    let (t_sir, (sir_mod, fn_defs)) = measure_best(3, || {
        let (module, origins) = iona_sir::lower_with_defs(&read.program, &map).expect("sir lower");
        let mut prog = read.program.clone();
        let (mono, fn_defs) = iona_sir::monomorphize(&mut prog, &module, &origins).expect("mono");
        iona_sir::verify(&mono).expect("sir verify");
        (mono, fn_defs)
    });

    let opt = OptSettings {
        level: opt_level,
        verify: false,
        only: None,
    };

    let (t_mir_build, mir_raw) = measure_best(3, || {
        let mir = build(&sir_mod).expect("mir build");
        verify_mir(mir).expect("mir verify")
    });

    let (t_mir_opt, mir_opt) = measure_best(3, || {
        let m = opt::run(mir_raw.module.clone(), &opt).expect("mir opt");
        verify_mir(m).expect("mir verify post-opt")
    });

    let (t_emit_codec, bc_unit) = measure_best(3, || {
        let unit = emit(mir_opt.clone()).expect("emit");
        let bytes = encode(&unit);
        let decoded = decode(&bytes).expect("decode");
        verify_unit(decoded).expect("bc verify").unit
    });

    let (t_vm_load, loaded) = measure_best(3, || load(bc_unit.clone()).expect("vm load"));

    let main_def = read.program.main.expect("main def");
    let main_fn = fn_defs
        .iter()
        .position(|&d| d == main_def)
        .expect("main fn") as u32;
    let limits = Limits::default();

    let (t_vm_hot, (run_hot, _)) = measure_best(3, || {
        run_function_consuming(&loaded, main_fn, &[], &limits, |_, _| ()).expect("vm run hot")
    });

    let (t_vm_slow, (run_slow, _)) = measure_best(3, || {
        run_function_consuming_with_hot_paths(
            &loaded,
            main_fn,
            &[],
            &limits,
            HotPathConfig::all_disabled(),
            |_, _| (),
        )
        .expect("vm run slow")
    });

    assert_eq!(run_hot.outcome, run_slow.outcome);

    let total_compile = t_frontend + t_sir + t_mir_build + t_mir_opt + t_emit_codec + t_vm_load;
    println!(
        "\n=== {name} ({opt_level:?}) ===\n\
         front-end (parse/resolve/check): {:8.3} ms\n\
         SIR lower + mono + verify:       {:8.3} ms\n\
         MIR build + verify:              {:8.3} ms\n\
         MIR opt (verify=false):          {:8.3} ms\n\
         emit + encode + decode + verify: {:8.3} ms\n\
         VM load/startup:                 {:8.3} ms\n\
         ------------------------------------------\n\
         Total compile + load:            {:8.3} ms\n\
         VM run (hot paths ON):           {:8.3} ms  (allocs={}, bytes={})\n\
         VM run (hot paths OFF):          {:8.3} ms\n\
         Total (compile + load + VM hot): {:8.3} ms",
        t_frontend.as_secs_f64() * 1e3,
        t_sir.as_secs_f64() * 1e3,
        t_mir_build.as_secs_f64() * 1e3,
        t_mir_opt.as_secs_f64() * 1e3,
        t_emit_codec.as_secs_f64() * 1e3,
        t_vm_load.as_secs_f64() * 1e3,
        total_compile.as_secs_f64() * 1e3,
        t_vm_hot.as_secs_f64() * 1e3,
        run_hot.heap.allocations,
        run_hot.heap.allocated_bytes,
        t_vm_slow.as_secs_f64() * 1e3,
        (total_compile + t_vm_hot).as_secs_f64() * 1e3,
    );
}

#[test]
#[ignore]
fn report_phase_breakdown() {
    for name in ["iter", "hashmap"] {
        breakdown(name, OptLevel::O0);
        breakdown(name, OptLevel::O1);
    }
}
