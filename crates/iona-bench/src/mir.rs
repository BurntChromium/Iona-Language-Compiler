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

/// `n` values defined at the entry, each live across a chain of `n` blocks and summed in the
/// last one. The number of live values and the number of blocks grow together, so a liveness
/// pass that visits every block for every value would grow with their product.
pub fn long_lived(n: usize) -> String {
    let mut src = String::from(
        "module long_lived\nentry main main\nfn main(%x: i64) -> (i64) {\n  ^entry():\n",
    );
    for k in 0..n {
        src.push_str(&format!("    %k{k} = const i64 {k};\n"));
    }
    src.push_str("    jump ^b0(%x)\n");
    for i in 0..n {
        src.push_str(&format!(
            "  ^b{i}(%p{i}: i64):\n    jump ^b{}(%p{i})\n",
            i + 1
        ));
    }
    src.push_str(&format!(
        "  ^b{n}(%p{n}: i64):\n    %s0 = add %p{n}, %k0;\n"
    ));
    for k in 1..n {
        src.push_str(&format!("    %s{k} = add %s{}, %k{k};\n", k - 1));
    }
    src.push_str(&format!("    return %s{}\n}}\n", n - 1));
    src
}

/// `n` loops nested `n` deep. Loop `i` has header `h{i}` and exit `x{i}`, and the exit of loop
/// `i + 1` jumps back to the header of loop `i`, so the loops nest. The value the entry defines
/// is read in every loop.
pub fn nested_loops(n: usize) -> String {
    let mut src = String::from(
        "module nested_loops\nentry main main\nfn main(%x: i64) -> (i64) {\n  ^entry():\n    %one = const i64 1;\n    jump ^h0(%one, %x)\n",
    );
    for i in 0..n {
        src.push_str(&format!(
            "  ^h{i}(%v{i}: i64, %a{i}: i64):\n    branch %v{i}, ^b{i}(%a{i}), ^x{i}(%a{i})\n"
        ));
        if i + 1 < n {
            src.push_str(&format!(
                "  ^b{i}(%ba{i}: i64):\n    jump ^h{}(%one, %ba{i})\n",
                i + 1
            ));
        } else {
            src.push_str(&format!("  ^b{i}(%ba{i}: i64):\n    jump ^x{i}(%ba{i})\n"));
        }
        if i == 0 {
            src.push_str(&format!("  ^x{i}(%xa{i}: i64):\n    return %xa{i}\n"));
        } else {
            src.push_str(&format!(
                "  ^x{i}(%xa{i}: i64):\n    %zero{i} = const i64 0;\n    jump ^h{}(%zero{i}, %xa{i})\n",
                i - 1
            ));
        }
    }
    src.push_str("}\n");
    src
}

/// A loop of one block with `n` values in its parameters, whose back edge rotates them by one.
/// That is one parallel move of `n` words forming a single cycle. The values are more than the
/// registers, so the cycle runs through stack slots as well.
pub fn wide_move(n: usize) -> String {
    let mut src = String::from(
        "module wide_move\nentry main main\nfn main(%k: i64) -> (i64) {\n  ^entry():\n    %zero = const i64 0;\n    %one = const i64 1;\n",
    );
    for i in 0..n {
        src.push_str(&format!("    %v{i} = const i64 {};\n", i + 1));
    }
    let initial: Vec<String> = (0..n).map(|i| format!("%v{i}")).collect();
    src.push_str(&format!("    jump ^loop(%k, {})\n", initial.join(", ")));
    let params: Vec<String> = (0..n).map(|i| format!("%p{i}: i64")).collect();
    src.push_str(&format!(
        "  ^loop(%c: i64, {}):\n    %done = eq %c, %zero;\n    %j = sub %c, %one;\n",
        params.join(", ")
    ));
    let rotated: Vec<String> = (1..n)
        .chain(std::iter::once(0))
        .map(|i| format!("%p{i}"))
        .collect();
    src.push_str(&format!(
        "    branch %done, ^out(%p0), ^loop(%j, {})\n  ^out(%r: i64):\n    return %r\n}}\n",
        rotated.join(", ")
    ));
    src
}

/// `n` slots, each addressed in the entry. Each slot is loaded as a pointer before any store, so
/// every load waits for its slot to be held, and then a store holds each slot in turn: slot `i`
/// stores the address of slot `i - 1`. The escape check's held-slot worklist does work for each
/// slot and each load.
pub fn many_slots(n: usize) -> String {
    let mut src = String::from("module many_slots\nentry main main\nfn main() -> (i64) {\n");
    for i in 0..n {
        src.push_str(&format!("  $s{i}: 8, 8;\n"));
    }
    src.push_str("  ^entry():\n");
    for i in 0..n {
        src.push_str(&format!("    %p{i} = slot $s{i};\n"));
    }
    for i in 0..n {
        src.push_str(&format!("    %w{i}: ptr = load 64 %p{i}+0;\n"));
    }
    for i in 1..n {
        src.push_str(&format!("    store 64 %p{i}+0, %p{};\n", i - 1));
    }
    src.push_str("    %z = const i64 0;\n    return %z\n}\n");
    src
}
