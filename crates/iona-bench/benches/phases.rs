//! Criterion benches of each phase, over the same generators as the scaling checks.
//!
//! One group per phase. Each case runs at its base size and at eight times that size. Reads
//! are measured per byte of source. Renders are measured per diagnostic, and runs per unit of
//! the case's size (a call, a function or a list cell), so that the rates compare across sizes.
//!
//! Run with `cargo bench -p iona-bench --features bench`.

use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use iona_base::has_errors;
use iona_bench::{
    CASES, Case, Phase, check_ownership, lower_program, pipeline_text, read_text, render_all,
    run_program, sort_for_render,
};

/// The sizes measured for a case: its base size, and eight times it.
fn sizes(case: &Case) -> [usize; 2] {
    [case.base, case.base * 8]
}

fn read_phase(c: &mut Criterion) {
    let mut group = c.benchmark_group("read");
    for case in CASES
        .iter()
        .filter(|case| case.phases.contains(&Phase::Read))
    {
        for n in sizes(case) {
            let text = (case.generate)(n);
            group.throughput(Throughput::Bytes(text.len() as u64));
            group.bench_with_input(BenchmarkId::new(case.name, n), &text, |b, text| {
                b.iter(|| black_box(read_text(black_box(text))));
            });
        }
    }
    group.finish();
}

fn render_phase(c: &mut Criterion) {
    let mut group = c.benchmark_group("render");
    for case in CASES
        .iter()
        .filter(|case| case.phases.contains(&Phase::Render))
    {
        for n in sizes(case) {
            let (map, mut read) = read_text(&(case.generate)(n));
            sort_for_render(&map, &mut read);
            group.throughput(Throughput::Elements(read.diagnostics.len() as u64));
            group.bench_with_input(BenchmarkId::new(case.name, n), &n, |b, _| {
                b.iter(|| black_box(render_all(black_box(&map), black_box(&read.diagnostics))));
            });
        }
    }
    group.finish();
}

/// A read program that has passed the ownership check, as the phases after the check need it.
fn checked(text: &str) -> (iona_base::SourceMap, iona_core::Read) {
    let (map, mut read) = read_text(text);
    assert!(!has_errors(&check_ownership(&mut read.program)));
    (map, read)
}

fn lower_phase(c: &mut Criterion) {
    let mut group = c.benchmark_group("lower");
    for case in CASES
        .iter()
        .filter(|case| case.phases.contains(&Phase::Lower))
    {
        for n in sizes(case) {
            let (map, read) = checked(&(case.generate)(n));
            group.throughput(Throughput::Elements(n as u64));
            group.bench_with_input(BenchmarkId::new(case.name, n), &n, |b, _| {
                b.iter(|| black_box(lower_program(black_box(&map), black_box(&read.program))));
            });
        }
    }
    group.finish();
}

fn run_phase(c: &mut Criterion) {
    let mut group = c.benchmark_group("run");
    for case in CASES
        .iter()
        .filter(|case| case.phases.contains(&Phase::Run))
    {
        for n in sizes(case) {
            let (map, read) = checked(&(case.generate)(n));
            group.throughput(Throughput::Elements(n as u64));
            group.bench_with_input(
                BenchmarkId::new(case.name, n),
                &read.program,
                |b, program| {
                    b.iter(|| black_box(run_program(black_box(&map), black_box(program))));
                },
            );
        }
    }
    group.finish();
}

fn pipeline_phase(c: &mut Criterion) {
    let mut group = c.benchmark_group("pipeline");
    for case in CASES
        .iter()
        .filter(|case| case.phases.contains(&Phase::Pipeline))
    {
        for n in sizes(case) {
            let text = (case.generate)(n);
            group.throughput(Throughput::Bytes(text.len() as u64));
            group.bench_with_input(BenchmarkId::new(case.name, n), &text, |b, text| {
                b.iter(|| black_box(pipeline_text(black_box(text))));
            });
        }
    }
    group.finish();
}

criterion_group!(
    benches,
    read_phase,
    render_phase,
    lower_phase,
    run_phase,
    pipeline_phase
);
criterion_main!(benches);
