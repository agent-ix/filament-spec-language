// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-097 and FR-075 (ADR-014 §4 "Bounded request"): a requirement item
//! read from a checked package carries no proof bound, and its bounded
//! follow-up is the single item of its own request, at the original
//! occurrence, carrying the substituted proof bounds with FSL's domain
//! kinds (FSpec FR-331 `extent.bounds`); a temporal item's subject proof
//! bounds are separate (`temporal.subject.proof_bounds`).

use std::collections::BTreeMap;

use filament_checked::model::capability::Capability;
use filament_exact::PathSegment;
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, FiniteBoundKind, ProofBound};
use fsl_foundation::RequestIndex;
use fsl_replay_base::test_support::prelude::*;
use fsl_route::request::{
    items_from_requirements, BoundRefusal, ExtentClassification, RequirementItem,
};
use fsl_route::Registry;
use ix_trace_rs::trace;

use super::request_builder::package;

/// The requirement items of the unit `declarations`, in record order.
fn items(declarations: &str) -> Vec<RequirementItem> {
    let package = package(declarations);
    items_from_requirements(
        package.checker_record().requirements(),
        &Registry::new(),
        None,
    )
}

/// The one requirement item of the unit `declarations`.
fn item(declarations: &str) -> RequirementItem {
    let [item] = <[RequirementItem; 1]>::try_from(items(declarations)).unwrap_or_else(|items| {
        panic!("one item: {items:#?}");
    });
    item
}

fn range(lower: i64, upper: i64) -> FiniteBound {
    let fixture = FixtureContext::new();
    FiniteBound::integer_range(
        fixture_integer_value(i128::from(lower)),
        fixture_integer_value(i128::from(upper)),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("a non-empty range")
}

fn copy_finite_bound(bound: &FiniteBound) -> FiniteBound {
    match bound {
        FiniteBound::Cardinality { maximum } => FiniteBound::cardinality(*maximum),
        FiniteBound::IntegerRange(range) => {
            let fixture = FixtureContext::new();
            FiniteBound::IntegerRange(
                range
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture integer range copies within bounds"),
            )
        }
        FiniteBound::Depth { maximum } => {
            FiniteBound::depth(maximum.get()).expect("a copied depth remains nonzero")
        }
        FiniteBound::Variants { members } => FiniteBound::variants(members.iter().cloned())
            .expect("copied variants remain nonempty and unique"),
    }
}

/// The bounded follow-up of `item` with `bound` for its one unbounded
/// domain, and that domain with the kind FSL classified for it.
fn bounded(item: &RequirementItem, bound: FiniteBound) -> (RequirementItem, ProofBound) {
    let fixture = FixtureContext::new();
    let [(domain, kind)] = item.unbounded() else {
        panic!("one unbounded domain: {:?}", item.unbounded());
    };
    let follow_up = item
        .bounded(
            &BTreeMap::from([(domain.clone(), copy_finite_bound(&bound))]),
            (fixture.bounds(), fixture.storage()),
        )
        .expect("one bound of the domain's kind");
    let expected = ProofBound::new(domain.clone(), Some(*kind), bound).expect("a paired bound");
    (follow_up, expected)
}

/// A `value-validity` item over an unbounded set has no proof bound and is
/// no temporal item; its bounded follow-up keeps the occurrence, classifies
/// `bounded`, and carries the cardinality bound with the `collection` kind.
#[trace("TC-438", "FR-097-AC-9")]
#[test]
fn a_bounded_follow_up_carries_its_proof_bounds_at_its_occurrence() {
    let item = item("function f using v(s: Set<Int[0, 9999]>): Integer pure { size(s) + 1 }");
    assert_eq!(item.kind(), Capability::ValueValidity);
    assert!(
        item.proof_bounds().is_empty(),
        "a record substitutes nothing"
    );
    assert_eq!(item.temporal_proof_bounds(), None);

    let (follow_up, expected) = bounded(&item, FiniteBound::cardinality(8));
    assert_eq!(expected.kind(), Some(DomainKind::Collection));
    assert_eq!(follow_up.occurrence(), item.occurrence());
    assert_eq!(follow_up.extent(), ExtentClassification::Bounded);
    assert!(follow_up.unbounded().is_empty());
    assert_eq!(follow_up.proof_bounds(), [expected]);
    assert_eq!(follow_up.temporal_proof_bounds(), None);
}

/// Over a package with several records, the follow-up of every unbounded
/// item, one at a non-zero record position among them, is the single item
/// of its own request: index 0, the original occurrence, `bounded`, and one
/// `integer` proof bound per domain in key order (two domains for the outer
/// `+`); the original item keeps its own index and classification.
#[trace("TC-438", "TC-449", "FR-075-AC-8", "FR-097-AC-3")]
#[test]
fn a_follow_up_from_a_later_record_has_its_own_index_and_the_original_occurrence() {
    let items = items("function g using v(n: Integer, m: Integer): Integer pure { (n + 1) + m }");
    assert!(items.len() > 1, "several records: {items:#?}");
    let unbounded: Vec<_> = items
        .iter()
        .filter(|item| !item.unbounded().is_empty())
        .collect();
    assert!(
        unbounded
            .iter()
            .any(|item| item.index() != RequestIndex::new(0)),
        "an unbounded item past position 0: {items:#?}"
    );
    let mut two_domains = false;
    for item in unbounded {
        let bounds: BTreeMap<DomainKey, FiniteBound> = item
            .unbounded()
            .iter()
            .enumerate()
            .map(|(offset, (domain, _))| {
                let upper = i64::try_from(offset).expect("few domains") + 3;
                (domain.clone(), range(0, upper))
            })
            .collect();
        let before = (item.index(), item.extent());
        let fixture = FixtureContext::new();
        let follow_up = item
            .bounded(&bounds, (fixture.bounds(), fixture.storage()))
            .expect("one integer range per domain");
        assert_eq!(follow_up.index(), RequestIndex::new(0));
        assert_eq!(follow_up.occurrence(), item.occurrence());
        assert_eq!(follow_up.extent(), ExtentClassification::Bounded);
        let expected: Vec<_> = item
            .unbounded()
            .iter()
            .map(|(domain, kind)| {
                assert_eq!(*kind, DomainKind::Integer);
                ProofBound::new(
                    domain.clone(),
                    Some(*kind),
                    copy_finite_bound(&bounds[domain]),
                )
                .expect("a paired bound")
            })
            .collect();
        assert_eq!(follow_up.proof_bounds(), expected.as_slice());
        let keys: Vec<_> = follow_up
            .proof_bounds()
            .iter()
            .map(ProofBound::domain)
            .collect();
        assert!(keys.windows(2).all(|pair| pair[0] < pair[1]), "key order");
        two_domains |= keys.len() > 1;
        assert_eq!((item.index(), item.extent()), before);
    }
    assert!(two_domains, "the outer `+` reads both parameters");
}

/// A `temporal-satisfaction` item over a record with an unranged `Integer`
/// field is temporal with no subject proof bound; its bounded follow-up
/// carries the integer-range bound with the `integer` kind as its extent's
/// bounds, at the same occurrence; its subject's bounds stay empty.
#[trace("TC-438", "FR-097-AC-9")]
#[test]
fn a_temporal_follow_up_carries_its_extent_bounds_at_its_occurrence() {
    let item = item(
        "profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
         record Loose { n: Integer; }\n\
         temporal C using t over (c: Loose) clock \"events\" on origin \
         { eventually[0, 3] holds(c.n = 2) }",
    );
    assert_eq!(item.kind(), Capability::TemporalSatisfaction);
    assert_eq!(
        item.extent(),
        ExtentClassification::Unbounded {
            finite_bound_available: true
        }
    );
    assert_eq!(
        item.temporal_proof_bounds(),
        None,
        "over a record, no subject"
    );

    let (follow_up, expected) = bounded(&item, range(0, 3));
    assert_eq!(expected.kind(), Some(DomainKind::Integer));
    assert_eq!(follow_up.occurrence(), item.occurrence());
    assert_eq!(follow_up.extent(), ExtentClassification::Bounded);
    assert_eq!(follow_up.proof_bounds(), std::slice::from_ref(&expected));
    assert_eq!(
        follow_up.temporal_proof_bounds(),
        None,
        "over a record, no subject; the extent's bounds are not the subject's"
    );
}

/// FR-097-AC-10: a model-subject temporal item's subject proof bounds are
/// supplied by the caller as population cardinalities, written with FSL's
/// `population` kind in key order, and independent of the extent. A
/// supplied-trace item and a non-temporal item have none and refuse; so do a
/// non-population key and a non-cardinality bound, each with the
/// `invalid_runtime_input`/`invalid-value` code.
#[trace("TC-438", "FR-097-AC-10")]
#[test]
fn subject_proof_bounds_are_independent_of_the_extent() {
    let fixture = FixtureContext::new();
    let graph = super::fairness_item_path::graph_of("always eventually holds(c.versionNumber = 2)");
    let items = items_from_requirements(graph.requirements(), &Registry::new(), None);
    let [model] = items.as_slice() else {
        panic!("one temporal item: {items:#?}");
    };
    assert_eq!(model.temporal_proof_bounds(), Some(&[][..]));

    let key = |ordinal: u32| DomainKey::Population {
        member_type: fsl_replay_base::test_support::fixture_key(
            "fixture",
            vec![PathSegment::Text("member".into())],
            0,
        ),
        ordinal,
    };
    let bounds = BTreeMap::from([
        (key(1), FiniteBound::cardinality(3)),
        (key(0), FiniteBound::cardinality(2)),
    ]);
    let with = model
        .with_subject_proof_bounds(&bounds, (fixture.bounds(), fixture.storage()))
        .expect("populations");
    let expected: Vec<_> = bounds
        .iter()
        .map(|(domain, bound)| {
            ProofBound::new(
                domain.clone(),
                Some(DomainKind::Population),
                copy_finite_bound(bound),
            )
            .expect("a paired bound")
        })
        .collect();
    assert_eq!(with.temporal_proof_bounds(), Some(expected.as_slice()));
    assert_eq!(with.occurrence(), model.occurrence());
    assert_eq!(with.index(), model.index());
    assert_eq!(with.extent(), model.extent());
    assert_eq!(with.unbounded(), model.unbounded());
    assert!(with.proof_bounds().is_empty());

    let trace = item(
        "profile t = \"filament.temporal.infinite-trace/v1\";\n\
         record Counter { level: Int[0, 9]; }\n\
         temporal C using t over (c: Counter) clock \"events\" on origin \
         { eventually holds(c.level = 2) }",
    );
    assert_eq!(trace.kind(), Capability::TemporalSatisfaction);
    assert_eq!(trace.temporal_proof_bounds(), None);
    let set = item("function f using v(s: Set<Int[0, 9999]>): Integer pure { size(s) + 1 }");
    let node = DomainKey::Node {
        node: fsl_replay_base::test_support::fixture_key(
            "fixture",
            vec![PathSegment::Text("node".into())],
            0,
        ),
        path: Vec::new(),
    };
    let refusals = [
        trace
            .with_subject_proof_bounds(&bounds, (fixture.bounds(), fixture.storage()))
            .expect_err("a supplied trace has no subject"),
        set.with_subject_proof_bounds(&bounds, (fixture.bounds(), fixture.storage()))
            .expect_err("not temporal"),
        model
            .with_subject_proof_bounds(
                &BTreeMap::from([(node.clone(), FiniteBound::cardinality(3))]),
                (fixture.bounds(), fixture.storage()),
            )
            .expect_err("not a population"),
        model
            .with_subject_proof_bounds(
                &BTreeMap::from([(key(0), range(0, 3))]),
                (fixture.bounds(), fixture.storage()),
            )
            .expect_err("not a cardinality"),
    ];
    assert_eq!(refusals[0], BoundRefusal::NoModelSubject);
    assert_eq!(refusals[1], BoundRefusal::NoModelSubject);
    assert_eq!(refusals[2], BoundRefusal::NotAPopulation { domain: node });
    assert!(matches!(
        refusals[3],
        BoundRefusal::KindMismatch {
            expected: FiniteBoundKind::Cardinality,
            supplied: FiniteBoundKind::IntegerRange,
            ..
        }
    ));
    for refusal in refusals {
        assert_eq!(
            refusal.catalog_code(),
            CatalogCode::new("invalid_runtime_input", "invalid-value")
        );
    }
}

/// `bounded` refuses `invalid_runtime_input`/`invalid-value` for an item
/// that is already bounded (a follow-up) and for an infinite-trace temporal
/// item, whose formula domain no finite bound stands for, and it is over a record,
/// so it has no subject.
#[trace("TC-438", "FR-097-AC-4")]
#[test]
fn bounded_refuses_a_bounded_item_and_an_infinite_trace_item() {
    let fixture = FixtureContext::new();
    let set = item("function f using v(s: Set<Int[0, 9999]>): Integer pure { size(s) + 1 }");
    let (follow_up, _) = bounded(&set, FiniteBound::cardinality(8));
    let again = follow_up
        .bounded(&BTreeMap::new(), (fixture.bounds(), fixture.storage()))
        .expect_err("a bounded item has no follow-up");
    assert_eq!(again, BoundRefusal::NoUnboundedDomain);

    let temporal = item(
        "profile t = \"filament.temporal.infinite-trace/v1\";\n\
         record Counter { level: Int[0, 9]; }\n\
         temporal C using t over (c: Counter) clock \"events\" on origin \
         { eventually holds(c.level = 2) }",
    );
    assert_eq!(
        temporal.extent(),
        ExtentClassification::Unbounded {
            finite_bound_available: false
        }
    );
    let [(formula, DomainKind::InfiniteTrace)] = temporal.unbounded() else {
        panic!("one infinite-trace domain: {:?}", temporal.unbounded());
    };
    let refusal = temporal
        .bounded(
            &BTreeMap::from([(formula.clone(), FiniteBound::cardinality(8))]),
            (fixture.bounds(), fixture.storage()),
        )
        .expect_err("no finite bound stands for an infinite-trace formula");
    assert_eq!(
        refusal,
        BoundRefusal::UnboundableDomain {
            domain: formula.clone(),
            kind: DomainKind::InfiniteTrace,
        }
    );
    for refusal in [again, refusal] {
        assert_eq!(
            refusal.catalog_code(),
            CatalogCode::new("invalid_runtime_input", "invalid-value")
        );
    }
    assert_eq!(temporal.temporal_proof_bounds(), None);
}
