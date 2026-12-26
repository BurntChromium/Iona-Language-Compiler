//! SIR generators for the scaling checks. Each returns the text of a module of size `n`, which
//! verifies and builds.

/// A match whose empty arm fills `n` locals and whose other arm fills none, so that every local
/// is maybe-full after the match and is released once after it. This is the wide case of the
/// release rule: `n` releases after one join.
pub fn wide_match_releases(n: usize) -> String {
    let mut s = String::from(
        "data Box = Empty | Full(v: Int)\n\
         fn f(b: Box) -> Int !{} {\n",
    );
    for i in 0..n {
        s.push_str(&format!("  let x{i}: Box;\n"));
    }
    s.push_str("  match b by move {\n    Empty => {\n");
    for i in 0..n {
        s.push_str(&format!("      x{i} = construct Full({i});\n"));
    }
    s.push_str("      _0 = 1;\n    }\n    Full(v) => {\n      _0 = move v;\n    }\n  }\n");
    for i in 0..n {
        s.push_str(&format!("  release x{i};\n"));
    }
    s.push_str(
        "}\n\
         fn main() -> Int !{} {\n\
           let b: Box;\n\
           b = construct Empty();\n\
           _0 = call f(move b);\n\
         }\n",
    );
    s
}

/// A match with `n` arms, where arm `i` fills its own local `x{i}` and no other, so that the
/// arms of the match each contribute one local to the join. The locals are released after it.
pub fn arms_fill_different_locals(n: usize) -> String {
    let mut s = String::from("data Box = Empty | Full(v: Int)\n");
    let ctors: Vec<String> = (0..n).map(|i| format!("C{i}")).collect();
    s.push_str(&format!("data W = {}\n", ctors.join(" | ")));
    s.push_str("fn f(w: W) -> Int !{} {\n");
    for i in 0..n {
        s.push_str(&format!("  let x{i}: Box;\n"));
    }
    s.push_str("  match w by move {\n");
    for (i, c) in ctors.iter().enumerate() {
        s.push_str(&format!(
            "    {c} => {{\n      x{i} = construct Full({i});\n      _0 = {i};\n    }}\n"
        ));
    }
    s.push_str("  }\n");
    for i in 0..n {
        s.push_str(&format!("  release x{i};\n"));
    }
    s.push_str(
        "}\n\
         fn main() -> Int !{} {\n\
           let w: W;\n\
           w = construct C0();\n\
           _0 = call f(move w);\n\
         }\n",
    );
    s
}
