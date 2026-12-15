// SPDX-License-Identifier: AGPL-3.0-or-later
//! Observe admitted nodes before their queue insertion. A sorted closure
//! alone cannot distinguish different discovery orders or first parents.
use super::*;
use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
use fsl_engine_explicit::model_check::observe_discoveries_for_test;
use std::cell::RefCell;

#[derive(Debug, Eq, PartialEq)]
struct Discovery {
    key: Vec<u8>,
    root: usize,
    parent: Option<usize>,
    depth: usize,
}

thread_local! {
    static ORDER: RefCell<Vec<Discovery>> = const { RefCell::new(Vec::new()) };
}

fn observe(key: &[u8], root: usize, parent: Option<usize>, depth: usize) {
    ORDER.with(|order| {
        order.borrow_mut().push(Discovery {
            key: key.to_vec(),
            root,
            parent,
            depth,
        })
    });
}

fn parity(
    world: &World,
    package: &CheckedPackage,
    keys: &[&str],
    item: ModelCheckItem<'_>,
    refutation: Option<CounterexampleKind>,
) -> Vec<Discovery> {
    let run = |fingerprint, spill_memory_ceiling_bytes| {
        observe_discoveries_for_test(Some(observe));
        let result = check_model(
            ModelCheckRequest {
                fingerprint,
                spill_memory_ceiling_bytes,
                workers: 1,
                temporal_clock_selections: &[],
                subject: subject(
                    package,
                    &world.documents,
                    world.initial.clone(),
                    keys,
                    UNLIMITED,
                ),
                item,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Reductions::default(),
            },
            &Cancel::new(),
        );
        observe_discoveries_for_test(None);
        let order = ORDER.with(RefCell::take);
        let outcome = result.expect("admitted Counter search");
        assert!(order.len() > 1, "{outcome:?}");
        assert_eq!(order.len() as u64, outcome.stats().product_states);
        (outcome, order)
    };
    let seed = FingerprintSeed::from_hex(&"6a".repeat(32)).unwrap();
    let (ordinary, discoveries) = run(None, None);
    if let Some(kind) = &refutation {
        assert_eq!(&violated(&ordinary).kind, kind);
    } else {
        assert!(
            matches!(ordinary, ModelCheckOutcome::Holds { .. }),
            "{ordinary:?}"
        );
    }
    for bits in [
        None,
        Some(FingerprintBits::Bits64),
        Some(FingerprintBits::Bits128),
    ] {
        let options = bits.map(|bits| FingerprintOptions { bits, seed });
        let mut attempts = None;
        for ceiling in [None, Some(1024)] {
            let (actual, order) = run(options, ceiling);
            assert_eq!(order, discoveries, "{bits:?} {ceiling:?}");
            assert_eq!(actual.stats(), ordinary.stats(), "{bits:?} {ceiling:?}");
            match (bits, &refutation, &actual) {
                (_, Some(_), ModelCheckOutcome::Violated { counterexample, .. }) => {
                    assert_eq!(counterexample.as_ref(), violated(&ordinary));
                }
                (None, None, ModelCheckOutcome::Holds { .. }) => {
                    assert_eq!(certificate_bytes(&actual), certificate_bytes(&ordinary));
                }
                (
                    Some(width),
                    None,
                    ModelCheckOutcome::FingerprintComplete {
                        fingerprint_bits,
                        fingerprint_seed,
                        fingerprint_key_inputs,
                        ..
                    },
                ) => {
                    assert_eq!(*fingerprint_bits, width.get());
                    assert_eq!(*fingerprint_seed, seed.bytes());
                    assert!(*fingerprint_key_inputs > 0);
                    assert_eq!(
                        *attempts.get_or_insert(*fingerprint_key_inputs),
                        *fingerprint_key_inputs
                    );
                }
                _ => panic!("unexpected Counter result for {bits:?}, {ceiling:?}: {actual:?}"),
            }
        }
    }
    discoveries
}

#[trace("TC-3245", "FR-126-AC-34", "FR-126-AC-33")]
#[test]
fn deadlock_spill_preserves_discoveries_statistics_and_evidence() {
    let (pairs, edges, parents) = pairs();
    for (terminal, violation) in [(ANY, None), ("", Some(CounterexampleKind::Deadlock))] {
        let graph = world(terminal, &[&[("a", 0), ("b", 0)]]);
        let order = parity(
            &graph,
            &graph.package,
            &["a", "b"],
            ModelCheckItem::DeadlockFreedom,
            violation,
        );
        assert_eq!(order.len(), pairs.len());
        assert_eq!((order.len(), edges), (16, 96));
        for (node, pair) in order.iter().zip(&pairs) {
            assert_eq!(node.root, 0);
            assert_eq!(
                node.parent,
                parents
                    .get(pair)
                    .map(|parent| pairs.iter().position(|p| p == parent).unwrap())
            );
        }
    }
}

#[trace("TC-3245", "FR-126-AC-34", "FR-126-AC-33")]
#[test]
fn clause_spill_preserves_discoveries_statistics_and_evidence() {
    let graph = world("", &[&[("c", 0)]]);
    for (formula, atom, violation) in [
        (
            "always holds(c.value <= 3)",
            (|v| Some(v <= 3)) as fn(i64) -> Option<bool>,
            None,
        ),
        (
            "always holds(c.value != 2)",
            |v| Some(v != 2),
            Some(CounterexampleKind::Formula),
        ),
    ] {
        let (package, clauses) = package_with_clauses(
            &graph.documents.document,
            &graph.extra.body,
            &[("C", "", formula)],
        );
        let letters = Letters { atom };
        let order = parity(
            &graph,
            &package,
            &["c"],
            ModelCheckItem::Clause {
                clause: &clauses[0],
                letters: &letters,
            },
            violation,
        );
        for (index, node) in order.iter().enumerate() {
            assert_eq!(node.depth, index);
            assert_eq!(node.parent, index.checked_sub(1));
        }
    }
}
