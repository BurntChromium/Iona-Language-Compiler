//! The standard library's source files, embedded in the compiler. A module `std.a.b` is the file
//! `std/a/b.iona` in the repository, and only the modules listed here exist.

/// The path and text of a standard library module, if there is one with that name.
pub(crate) fn source(name: &str) -> Option<(&'static str, &'static str)> {
    Some(match name {
        "std.prelude" => (
            "std/prelude.iona",
            include_str!("../../../std/prelude.iona"),
        ),
        "std.bool" => ("std/bool.iona", include_str!("../../../std/bool.iona")),
        "std.unit" => ("std/unit.iona", include_str!("../../../std/unit.iona")),
        "std.option" => ("std/option.iona", include_str!("../../../std/option.iona")),
        "std.result" => ("std/result.iona", include_str!("../../../std/result.iona")),
        "std.never" => ("std/never.iona", include_str!("../../../std/never.iona")),
        "std.ops" => ("std/ops.iona", include_str!("../../../std/ops.iona")),
        "std.vec" => ("std/vec.iona", include_str!("../../../std/vec.iona")),
        "std.string" => ("std/string.iona", include_str!("../../../std/string.iona")),
        "std.fmt" => ("std/fmt.iona", include_str!("../../../std/fmt.iona")),
        "std.nonzero" => (
            "std/nonzero.iona",
            include_str!("../../../std/nonzero.iona"),
        ),
        "std.internals.buffers" => (
            "std/internals/buffers.iona",
            include_str!("../../../std/internals/buffers.iona"),
        ),
        "std.internals.bits" => (
            "std/internals/bits.iona",
            include_str!("../../../std/internals/bits.iona"),
        ),
        "std.prng" => ("std/prng.iona", include_str!("../../../std/prng.iona")),
        "std.hash" => ("std/hash.iona", include_str!("../../../std/hash.iona")),
        "std.containers.map" => (
            "std/containers/map.iona",
            include_str!("../../../std/containers/map.iona"),
        ),
        "std.containers.set" => (
            "std/containers/set.iona",
            include_str!("../../../std/containers/set.iona"),
        ),
        "std.effects" => (
            "std/effects.iona",
            include_str!("../../../std/effects.iona"),
        ),
        "std.console" => (
            "std/console.iona",
            include_str!("../../../std/console.iona"),
        ),
        "std.fs" => ("std/fs.iona", include_str!("../../../std/fs.iona")),
        "std.os" => ("std/os.iona", include_str!("../../../std/os.iona")),
        "std.iter" => ("std/iter.iona", include_str!("../../../std/iter.iona")),
        "std.session" => (
            "std/session.iona",
            include_str!("../../../std/session.iona"),
        ),
        _ => return None,
    })
}
