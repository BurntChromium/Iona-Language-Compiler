//! Property tests for V2 ownership rules (`formalization/Iona/V2/Typing.lean` and `Soundness.lean`).
//!
//! Replaces the deleted V1 `oracle_differential` suite (which mirrored the removed
//! `formalization/Iona/Oracle/` and `formalization/Iona/Core/` models).

use iona_check::{
    BorrowTrie, PerceusAction, Uniq, V2Error, VEntry, VStep, check_vdone, join_contexts,
};
use iona_core::{Cap, RefMode};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() as usize) % n
    }
}

fn comparable(a: &[VStep], b: &[VStep]) -> bool {
    let n = a.len().min(b.len());
    a[..n] == b[..n]
}

#[derive(Clone)]
struct Active {
    root: u32,
    steps: Vec<VStep>,
    mode: RefMode,
}

#[test]
fn random_borrow_sequences_preserve_mut_exclusivity() {
    let mut rng = Rng(0x104a_c0de_2026_0002);
    for _trial in 0..50 {
        let mut trie = BorrowTrie::new();
        let mut active: Vec<Active> = Vec::new();
        for _step in 0..200 {
            match rng.below(5) {
                0 => {
                    // borrow_view
                    let root = rng.below(3) as u32;
                    let steps = random_path(&mut rng);
                    let expected_conflict = active.iter().any(|b| {
                        b.root == root && b.mode == RefMode::Mut && comparable(&b.steps, &steps)
                    });
                    let ok = trie.borrow_view(root, &steps);
                    assert_eq!(ok, !expected_conflict);
                    if ok {
                        active.push(Active {
                            root,
                            steps,
                            mode: RefMode::View,
                        });
                    }
                }
                1 => {
                    // borrow_mut
                    let root = rng.below(3) as u32;
                    let steps = random_path(&mut rng);
                    let expected_conflict = active
                        .iter()
                        .any(|b| b.root == root && comparable(&b.steps, &steps));
                    let ok = trie.borrow_mut(root, &steps);
                    assert_eq!(ok, !expected_conflict);
                    if ok {
                        active.push(Active {
                            root,
                            steps,
                            mode: RefMode::Mut,
                        });
                    }
                }
                2 => {
                    // split_mut
                    if let Some(pos) = active.iter().position(|b| b.mode == RefMode::Mut) {
                        let b = active.remove(pos);
                        let (left, right) = trie
                            .split_mut(b.root, &b.steps)
                            .expect("active mut borrow must split");
                        assert!(!comparable(&left, &right));
                        active.push(Active {
                            root: b.root,
                            steps: left,
                            mode: RefMode::Mut,
                        });
                        active.push(Active {
                            root: b.root,
                            steps: right,
                            mode: RefMode::Mut,
                        });
                    }
                }
                3 => {
                    // end_borrow
                    if !active.is_empty() {
                        let idx = rng.below(active.len());
                        let b = active.remove(idx);
                        trie.end_borrow(b.root, &b.steps, b.mode);
                    }
                }
                _ => {
                    // rollback check
                    let mark = trie.mark();
                    trie.logging = true;
                    let root = rng.below(3) as u32;
                    let steps = random_path(&mut rng);
                    let was_ok = trie.borrow_mut(root, &steps);
                    trie.rollback(mark);
                    trie.logging = false;
                    let expected_conflict = active
                        .iter()
                        .any(|b| b.root == root && comparable(&b.steps, &steps));
                    assert_eq!(was_ok, !expected_conflict);
                }
            }
        }
        // Release all remaining borrows and confirm zero active borrows on every root.
        for b in active {
            trie.end_borrow(b.root, &b.steps, b.mode);
        }
        for root in 0..3 {
            assert!(!trie.has_any_borrow_on_root(root));
        }
    }
}

fn random_path(rng: &mut Rng) -> Vec<VStep> {
    let len = rng.below(4);
    (0..len)
        .map(|_| VStep::Field {
            ctor: 0,
            field: rng.below(2) as u32,
        })
        .collect()
}

#[test]
fn below_v_join_is_commutative_and_enforces_strict() {
    let entries = [
        None,
        Some(VEntry::Gone),
        Some(VEntry::Val {
            uniq: Uniq::Uniq,
            cap: Cap::Plain,
        }),
        Some(VEntry::Val {
            uniq: Uniq::Uniq,
            cap: Cap::Value,
        }),
        Some(VEntry::Val {
            uniq: Uniq::Shared,
            cap: Cap::Value,
        }),
        Some(VEntry::Val {
            uniq: Uniq::Uniq,
            cap: Cap::Strict,
        }),
    ];
    for a in &entries {
        for b in &entries {
            let ab = join_contexts(std::slice::from_ref(a), std::slice::from_ref(b));
            let ba = join_contexts(std::slice::from_ref(b), std::slice::from_ref(a));
            match (ab, ba) {
                (Ok(o1), Ok(o2)) => {
                    assert_eq!(o1.ctx, o2.ctx);
                    assert_eq!(o1.drop_left, o2.drop_right);
                    assert_eq!(o1.drop_right, o2.drop_left);
                }
                (Err(e1), Err(e2)) => assert_eq!(e1, e2),
                (x, y) => panic!("asymmetric join: {x:?} vs {y:?}"),
            }
        }
    }
    let val = [Some(VEntry::Val {
        uniq: Uniq::Uniq,
        cap: Cap::Value,
    })];
    let gone = [Some(VEntry::Gone)];
    let out = join_contexts(&val, &gone).unwrap();
    assert_eq!(out.drop_left, vec![PerceusAction::Drop { local: 0 }]);
    assert!(out.drop_right.is_empty());

    let strict = [Some(VEntry::Val {
        uniq: Uniq::Uniq,
        cap: Cap::Strict,
    })];
    assert_eq!(
        join_contexts(&strict, &gone),
        Err(V2Error::StrictBranchMismatch { local: 0 })
    );
}

#[test]
fn vdone_rejects_all_escapes_and_strict_leaks() {
    let ok = [
        Some(VEntry::Val {
            uniq: Uniq::Shared,
            cap: Cap::Value,
        }),
        Some(VEntry::Gone),
        None,
    ];
    assert!(check_vdone(0, &ok).is_ok());

    let borrow_dest = [Some(VEntry::Mut {
        root: 1,
        steps: vec![],
    })];
    assert_eq!(
        check_vdone(0, &borrow_dest),
        Err(V2Error::BorrowEscape { local: 0 })
    );

    let borrow_other = [
        Some(VEntry::Val {
            uniq: Uniq::Uniq,
            cap: Cap::Plain,
        }),
        Some(VEntry::View {
            root: 0,
            steps: vec![],
        }),
    ];
    assert_eq!(
        check_vdone(0, &borrow_other),
        Err(V2Error::BorrowEscape { local: 1 })
    );

    let strict_other = [
        Some(VEntry::Val {
            uniq: Uniq::Uniq,
            cap: Cap::Plain,
        }),
        Some(VEntry::Val {
            uniq: Uniq::Uniq,
            cap: Cap::Strict,
        }),
    ];
    assert_eq!(
        check_vdone(0, &strict_other),
        Err(V2Error::StrictLeak { local: 1 })
    );
}
