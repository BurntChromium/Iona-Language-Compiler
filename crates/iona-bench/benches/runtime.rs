//! Criterion micro-benchmarks for the Phase A §18 runtime groundwork: task spawning, bounded
//! channel ping-pong, zero-copy ownership transfer, iterative `promote_to_shared`, concurrent
//! atomic-RC churn, batched remote-free draining, and timer scheduling.
//!
//! Run with `cargo bench -p iona-bench --features bench --bench runtime`.

use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use iona_bench::runtime::{
    chan_ping_pong, promote_chain, remote_free_drain, shared_rc_churn, task_spawn_run,
    timer_schedule_drain, zero_copy_transfer,
};

fn bench_task_spawn(c: &mut Criterion) {
    let mut group = c.benchmark_group("task_spawn");
    for workers in [1usize, 4] {
        for n in [1_000usize, 8_000] {
            group.throughput(Throughput::Elements(n as u64));
            group.bench_with_input(BenchmarkId::new(format!("{workers}w"), n), &n, |b, &n| {
                b.iter(|| black_box(task_spawn_run(black_box(n), workers)))
            });
        }
    }
    group.finish();
}

fn bench_chan_ping_pong(c: &mut Criterion) {
    let mut group = c.benchmark_group("chan_ping_pong");
    for workers in [1usize, 4] {
        for rounds in [1_000u64, 4_000] {
            group.throughput(Throughput::Elements(rounds));
            group.bench_with_input(
                BenchmarkId::new(format!("{workers}w"), rounds),
                &rounds,
                |b, &rounds| b.iter(|| black_box(chan_ping_pong(black_box(rounds), workers))),
            );
        }
    }
    group.finish();
}

fn bench_zero_copy_transfer(c: &mut Criterion) {
    let mut group = c.benchmark_group("zero_copy_transfer");
    let count = 10_000usize;
    group.throughput(Throughput::Elements(count as u64));
    for payload_bytes in [64usize, 4096, 65536] {
        group.bench_with_input(
            BenchmarkId::from_parameter(format!("{payload_bytes}B")),
            &payload_bytes,
            |b, &bytes| b.iter(|| black_box(zero_copy_transfer(count, black_box(bytes)))),
        );
    }
    group.finish();
}

fn bench_promote_chain(c: &mut Criterion) {
    let mut group = c.benchmark_group("promote_to_shared");
    for depth in [500usize, 4_000] {
        group.throughput(Throughput::Elements(depth as u64));
        group.bench_with_input(BenchmarkId::from_parameter(depth), &depth, |b, &depth| {
            b.iter(|| black_box(promote_chain(black_box(depth))));
        });
    }
    group.finish();
}

fn bench_shared_rc_churn(c: &mut Criterion) {
    let mut group = c.benchmark_group("shared_rc_churn");
    let iters = 20_000usize;
    group.throughput(Throughput::Elements(iters as u64));
    for threads in [1usize, 4] {
        group.bench_with_input(
            BenchmarkId::new(format!("{threads}t"), iters),
            &iters,
            |b, &iters| b.iter(|| black_box(shared_rc_churn(black_box(iters), threads))),
        );
    }
    group.finish();
}

fn bench_remote_free_drain(c: &mut Criterion) {
    let mut group = c.benchmark_group("remote_free_drain");
    for n in [4_000usize, 32_000] {
        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::from_parameter(n), &n, |b, &n| {
            b.iter(|| black_box(remote_free_drain(black_box(n))));
        });
    }
    group.finish();
}

fn bench_timer_heap(c: &mut Criterion) {
    let mut group = c.benchmark_group("timer_heap");
    for n in [1_000usize, 8_000] {
        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::from_parameter(n), &n, |b, &n| {
            b.iter(|| black_box(timer_schedule_drain(black_box(n))));
        });
    }
    group.finish();
}

criterion_group!(
    benches,
    bench_task_spawn,
    bench_chan_ping_pong,
    bench_zero_copy_transfer,
    bench_promote_chain,
    bench_shared_rc_churn,
    bench_remote_free_drain,
    bench_timer_heap
);
criterion_main!(benches);
