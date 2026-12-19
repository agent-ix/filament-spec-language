// SPDX-License-Identifier: AGPL-3.0-or-later
//! Observe admitted nodes before their queue insertion. A sorted closure
//! alone cannot distinguish different discovery orders or first parents.
use super::*;
use crate::model_settle_support::search::{assert_clean, observed, Discovery};
use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};

fn parity(
    world: &World,
    package: &CheckedPackage,
    keys: &[&str],
    item: ModelCheckItem<'_>,
    refutation: Option<CounterexampleKind>,
) -> Vec<Discovery> {
    let check = |fingerprint, spill_memory_ceiling_bytes| {
        let root = fsl_analyze::test_context::TestRoot::new();
        check_model(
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
                ),
                item,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Reductions::default(),
            },
            &Cancel::new(),
            &root.exec(),
        )
        .expect("admitted Counter search")
    };
    let seed = FingerprintSeed::from_hex(&"6a".repeat(32)).unwrap();
    let Some(kind) = refutation else {
        return assert_clean(check);
    };
    let (ordinary, discoveries) = observed(|| check(None, None));
    assert_eq!(violated(&ordinary).kind, kind);
    for bits in [
        None,
        Some(FingerprintBits::Bits64),
        Some(FingerprintBits::Bits128),
    ] {
        let options = bits.map(|bits| FingerprintOptions { bits, seed });
        for ceiling in [None, Some(1024)] {
            let (actual, order) = observed(|| check(options, ceiling));
            assert_eq!(order, discoveries, "{bits:?} {ceiling:?}");
            assert_eq!(actual.stats(), ordinary.stats(), "{bits:?} {ceiling:?}");
            assert_eq!(violated(&actual), violated(&ordinary));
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
        for ((_, root, parent, _), pair) in order.iter().zip(&pairs) {
            assert_eq!(*root, 0);
            assert_eq!(
                *parent,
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
        for (index, (_, _, parent, depth)) in order.iter().enumerate() {
            assert_eq!(*depth, index);
            assert_eq!(*parent, index.checked_sub(1));
        }
    }
}
