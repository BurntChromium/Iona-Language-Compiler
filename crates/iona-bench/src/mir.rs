//! MIR generators for the scaling checks. Each returns the text of a module of size `n`.
//!
//! The three shapes separate the costs the design names. `many_blocks` grows the number of
//! blocks with one value live at a time. `many_live` grows the number of values live at once in
//! one block, which exercises the allocator's spilling. `threaded` keeps a fixed set of values
//! live across every block, so its liveness work grows with the number of blocks and not with
//! the product of blocks and values.

/// The number of values `threaded` keeps live across every block.
pub const THREADED_LIVE: usize = 32;

/// A chain of `n` blocks, each adding one to the value it receives.
pub fn many_blocks(n: usize) -> String {
    let mut src = String::from(
        "module many_blocks\nentry main main\nfn main(%x: i64) -> (i64) {\n  ^entry():\n    jump ^b0(%x)\n",
    );
    for i in 0..n {
        src.push_str(&format!(
            "  ^b{i}(%p{i}: i64):\n    %one{i} = const i64 1;\n    %w{i} = add %p{i}, %one{i};\n    jump ^b{}(%w{i})\n",
            i + 1
        ));
    }
    src.push_str(&format!("  ^b{n}(%p{n}: i64):\n    return %p{n}\n}}\n"));
    src
}

/// `n` values defined together and summed at the end, so all of them are live at once.
pub fn many_live(n: usize) -> String {
    let mut src =
        String::from("module many_live\nentry main main\nfn main() -> (i64) {\n  ^entry():\n");
    for i in 0..n {
        src.push_str(&format!("    %v{i} = const i64 {};\n", i + 1));
    }
    // The sum runs from the top value down: s{i} = s{i+1} + v{i}, with s{last} the top pair.
    let last = n - 1;
    src.push_str(&format!(
        "    %s{} = add %v{}, %v{last};\n",
        last - 1,
        last - 1
    ));
    for i in (0..last - 1).rev() {
        src.push_str(&format!("    %s{i} = add %s{}, %v{i};\n", i + 1));
    }
    src.push_str("    return %s0\n}\n");
    src
}

/// `THREADED_LIVE` constants defined at the entry, each used by blocks in turn, and a chain of
/// `n` blocks that each combine the value they receive with one of them.
pub fn threaded(n: usize) -> String {
    let mut src = String::from(
        "module threaded\nentry main main\nfn main(%x: i64) -> (i64) {\n  ^entry():\n",
    );
    for k in 0..THREADED_LIVE {
        src.push_str(&format!("    %k{k} = const i64 {k};\n"));
    }
    src.push_str("    jump ^b0(%x)\n");
    for i in 0..n {
        let k = i % THREADED_LIVE;
        src.push_str(&format!(
            "  ^b{i}(%p{i}: i64):\n    %w{i} = add %p{i}, %k{k};\n    jump ^b{}(%w{i})\n",
            i + 1
        ));
    }
    src.push_str(&format!("  ^b{n}(%p{n}: i64):\n    return %p{n}\n}}\n"));
    src
}
