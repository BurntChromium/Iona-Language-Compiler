//! Criterion benches of the bytecode: decoding and verifying, and the VM's run loop.
//!
//! Run with `cargo bench -p iona-bench --features bench --bench vm`.

use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use iona_bench::vm::{
    alloc_free_loop, decode_and_verify, encoded, load_and_run, many_functions, tail_loop,
};

fn decode_verify(c: &mut Criterion) {
    let mut group = c.benchmark_group("decode_verify");
    for n in [2_000usize, 16_000] {
        let bytes = encoded(&many_functions(n));
        group.throughput(Throughput::Bytes(bytes.len() as u64));
        group.bench_with_input(BenchmarkId::new("many_functions", n), &bytes, |b, bytes| {
            b.iter(|| black_box(decode_and_verify(black_box(bytes))));
        });
    }
    group.finish();
}

fn run_loop(c: &mut Criterion) {
    let mut group = c.benchmark_group("run_loop");
    for n in [40_000usize, 320_000] {
        let bytes = encoded(&tail_loop(n));
        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::new("tail_loop", n), &bytes, |b, bytes| {
            b.iter(|| black_box(load_and_run(black_box(bytes))));
        });
    }
    group.finish();
}

fn heap_churn(c: &mut Criterion) {
    let mut group = c.benchmark_group("heap_churn");
    for n in [20_000usize, 160_000] {
        let bytes = encoded(&alloc_free_loop(n));
        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(
            BenchmarkId::new("alloc_free_loop", n),
            &bytes,
            |b, bytes| {
                b.iter(|| black_box(load_and_run(black_box(bytes))));
            },
        );
    }
    group.finish();
}

criterion_group!(benches, decode_verify, run_loop, heap_churn);
criterion_main!(benches);
