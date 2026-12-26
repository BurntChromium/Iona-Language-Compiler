//! The allow-list: the disagreements between the Rust checker and the oracle that are differences
//! by design, each with its explanation. A disagreement is allowed only if one entry matches it,
//! and the test prints how many times each entry matched. Nothing else is excused: a disagreement
//! that no entry matches fails the test, so an unexplained difference cannot be hidden by a
//! narrower generator.

/// A disagreement, as the classifier sees it: its class key (see `checker::class_key`), which
/// names the direction, the oracle's rule and premise, and the Rust checker's diagnostic codes.
pub struct Disagreement<'a> {
    pub class: &'a str,
}

/// An explained difference: the class key it excuses (exactly, so it cannot excuse another class),
/// a name, and why the difference is by design.
pub struct Entry {
    pub name: &'static str,
    pub class: &'static str,
    pub explanation: &'static str,
}

/// The entries. Empty until a disagreement is classified as a design difference; each new entry
/// names one class key exactly and says why that difference is by design.
pub const ENTRIES: &[Entry] = &[];

/// The entry that explains a disagreement, if one does.
pub fn explain(d: &Disagreement<'_>) -> Option<&'static Entry> {
    ENTRIES.iter().find(|e| e.class == d.class)
}
