//! Criterion benches of the compiler on surface programs, one group per stage and one for the
//! whole run. Each stage is timed alone, on its input from the stage before it, which is built in
//! the setup and not timed. The programs come from `iona_bench::surface::mixed`.
//!
//! The sizes are 200 and 2000 functions. Throughput is in bytes of source, so the rates compare
//! across sizes.
//!
//! Run with `cargo bench -p iona-bench --features bench --bench surface`.

use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::time::Duration;

use criterion::{BatchSize, BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use iona::pipeline::{load_program, run_main};
use iona_base::SourceMap;
use iona_bench::surface::{mixed, stage};
use iona_vm::Limits;

const SIZES: [usize; 2] = [200, 2000];
const PATH: &str = "bench.iona";

fn configure(group: &mut criterion::BenchmarkGroup<'_, criterion::measurement::WallTime>) {
    group.sample_size(10);
    group.measurement_time(Duration::from_secs(2));
}

/// Writes a generated program to a file in a fresh directory, for the whole-run bench, which
/// goes through the driver's own loader.
fn write_program(n: usize) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("iona-bench-surface-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join(PATH);
    std::fs::write(&path, mixed(n)).expect("the program is written");
    path
}

fn stages(c: &mut Criterion) {
    let mut group = c.benchmark_group("stage");
    configure(&mut group);
    for n in SIZES {
        let text = mixed(n);
        let path = Path::new(PATH);
        group.throughput(Throughput::Bytes(text.len() as u64));

        let mut map = SourceMap::new();
        let file = map
            .add(PATH, text.clone())
            .expect("the program fits in a map");
        group.bench_with_input(BenchmarkId::new("lex", n), &n, |b, _| {
            b.iter(|| black_box(stage::lex(black_box(file), black_box(&text))));
        });
        group.bench_with_input(BenchmarkId::new("parse", n), &n, |b, _| {
            b.iter(|| black_box(stage::parse(black_box(file), black_box(&text))));
        });
        group.bench_with_input(BenchmarkId::new("resolve", n), &n, |b, _| {
            b.iter_batched(
                SourceMap::new,
                |mut map| black_box(stage::resolve(&mut map, path, &text)),
                BatchSize::LargeInput,
            );
        });

        let resolve = || {
            let mut map = SourceMap::new();
            let resolution = stage::resolve(&mut map, path, &text);
            assert!(!resolution.has_errors(), "the program resolves");
            (map, resolution)
        };
        group.bench_with_input(BenchmarkId::new("desugar", n), &n, |b, _| {
            b.iter_batched(
                resolve,
                |(map, resolution)| black_box(stage::desugar(&map, &resolution)),
                BatchSize::LargeInput,
            );
        });

        let desugar = || {
            let (map, resolution) = resolve();
            let desugared = stage::desugar(&map, &resolution);
            assert!(
                desugared.diagnostics.is_empty(),
                "the program desugars cleanly"
            );
            (map, desugared.program)
        };
        group.bench_with_input(BenchmarkId::new("infer", n), &n, |b, _| {
            b.iter_batched(
                desugar,
                |(_, mut program)| black_box(stage::infer(&mut program)),
                BatchSize::LargeInput,
            );
        });

        let infer = || {
            let (map, mut program) = desugar();
            assert!(
                stage::infer(&mut program).is_empty(),
                "the program infers cleanly"
            );
            (map, program)
        };
        group.bench_with_input(BenchmarkId::new("own", n), &n, |b, _| {
            b.iter_batched(
                infer,
                |(_, mut program)| black_box(stage::check(&mut program)),
                BatchSize::LargeInput,
            );
        });

        let checked = || {
            let (map, mut program) = infer();
            assert!(
                stage::check(&mut program).is_empty(),
                "the program checks cleanly"
            );
            (map, program)
        };
        group.bench_with_input(BenchmarkId::new("lower", n), &n, |b, _| {
            b.iter_batched(
                checked,
                |(map, program)| black_box(stage::lower(&map, &program)),
                BatchSize::LargeInput,
            );
        });

        let lowered = || {
            let (map, program) = checked();
            stage::lower(&map, &program)
        };
        group.bench_with_input(BenchmarkId::new("mir_bytecode", n), &n, |b, _| {
            b.iter_batched(
                lowered,
                |module| black_box(stage::backend(&module)),
                BatchSize::LargeInput,
            );
        });
    }
    group.finish();
}

fn whole_run(c: &mut Criterion) {
    let mut group = c.benchmark_group("run");
    configure(&mut group);
    for n in SIZES {
        let path = write_program(n);
        let bytes = std::fs::metadata(&path).expect("the program exists").len();
        group.throughput(Throughput::Bytes(bytes));
        group.bench_with_input(BenchmarkId::new("source_to_result", n), &path, |b, path| {
            b.iter(|| {
                let mut map = SourceMap::new();
                let read = load_program(&mut map, path).expect("the file reads");
                assert!(read.diagnostics.is_empty() && read.bugs.is_empty());
                black_box(run_main(&read.program, &map, &Limits::default()).is_ok())
            });
        });
    }
    group.finish();
}

criterion_group!(benches, stages, whole_run);
criterion_main!(benches);
