// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-846 step 4: the EN-1 request path's `ModelRequest` seam, driven from a
//! real `ModelSubject` over the `Counter` package (`crate::liveness`'s
//! fixture) and its checked `fair weak each` clause.
//!
//! The request is built by `SubjectContext::author_clause`,
//! which reads the clause's requirement record from the subject's own checked
//! package and identifies the subject by its `SubjectIdentity`. Two requests
//! for one clause over subjects that differ only in a universe get two
//! request indices, and a `proved` result joins only the obligation at its own
//! index.

use crate::counter::CounterStarts as _;
use filament_semantic_value::bound::DomainKey;
use fsl_analyze::model_check::RequestRefusal;
use fsl_eval::model_subject::ModelSubject;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, ProofBound};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::{node_occurrence, SubjectIdentity, TerminalRecord};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureCheckedCopy};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::model_request::ModelRequest;
use fsl_route::request::ExtentClassification;
use ix_trace_rs::trace;

use crate::counter::{document, key, subject};
use crate::liveness_support::{counter, Fixture};

fn reaches_two() -> Fixture {
    counter(
        document(false),
        "fair weak each M::Counter::inc;",
        "always eventually holds(c.value = 2)",
    )
}

fn over<'a>(fixture: &'a Fixture, keys: &[&str]) -> ModelSubject<'a> {
    subject(
        &fixture.package,
        &fixture.documents,
        fixture.initial.clone(),
        keys,
    )
}

fn identity(subject: &ModelSubject<'_>) -> SubjectIdentity {
    SubjectIdentity::of(subject, fixture_bounds(), fixture_storage())
        .expect("bounded subject identity")
}

/// `ReachesTwo` under `fair weak each` over universe `{a, b}` and over `{a,
/// b, c}` gives two obligations that differ only in the subject's universe,
/// with the same requirement record (the clause's own, unbounded) and no
/// proof bounds; each `proved` result joins its own request index and no
/// other.
#[trace("TC-846", "FR-336-AC-4")]
#[test]
fn two_universes_are_two_obligations_and_each_result_joins_its_own_index() {
    let fixture = reaches_two();
    let [clause] = fixture.package.checked().temporal_clauses() else {
        panic!("one declared clause");
    };
    let (two, three) = (
        over(&fixture, &["a", "b"]),
        over(&fixture, &["a", "b", "c"]),
    );

    let again = over(&fixture, &["a", "b"]);
    let two_context = crate::derived_request_support::subject_context(&two);
    let three_context = crate::derived_request_support::subject_context(&three);
    let again_context = crate::derived_request_support::subject_context(&again);
    let mut request = ModelRequest::new();
    let at_two = two_context
        .author_clause(&mut request, clause)
        .expect("the clause has a record");
    let at_three = three_context
        .author_clause(&mut request, clause)
        .expect("the clause has a record");
    assert_eq!([at_two.get(), at_three.get()], [0, 1]);
    // Writing the same obligation again is the same item.
    assert_eq!(
        again_context
            .author_clause(&mut request, clause)
            .expect("the clause has a record"),
        at_two
    );
    assert_eq!(request.items().len(), 2);

    let occurrence = node_occurrence(clause);
    let obligation = |subject: &ModelSubject<'_>| ItemObligation {
        subject: identity(subject),
        kind: ObligationKind::Authored(occurrence.clone()),
        reductions: fsl_route::reductions::ObligationReductions::default(),
    };
    assert_ne!(obligation(&two), obligation(&three));
    assert_ne!(obligation(&two), obligation(&over(&fixture, &["b", "a"])));
    // They differ only in the universe: with the same keys the identities
    // are equal, and the identity names the universe it holds.
    assert_eq!(obligation(&two), obligation(&again));
    let population = key("counters");
    let keys = |identity: &SubjectIdentity| identity.universe(&population).map(<[String]>::to_vec);
    assert_eq!(
        keys(&identity(&three)),
        Some(vec!["a".to_owned(), "b".to_owned(), "c".to_owned()])
    );

    // A universe is no proof bound and no part of the requirement record.
    let [first, second] = request.items() else {
        panic!("two items");
    };
    assert_eq!(first.extent(), second.extent());
    assert_eq!(first.kind(), second.kind());
    assert!(matches!(
        first.extent(),
        ExtentClassification::Unbounded { .. }
    ));
    assert!(first.domains().is_empty() && second.domains().is_empty());

    for (index, subject, other, context) in [
        (at_two, &two, &three, &again_context),
        (at_three, &three, &two, &three_context),
    ] {
        let proved = TerminalRecord::proved(index, BackendId::new("fsl-en-1"), 1);
        let joined = request
            .obligation(proved.request_index())
            .expect("the result's index is an item of the request");
        let expected = obligation(subject);
        let other = obligation(other);
        assert_eq!(joined.subject, &expected.subject);
        assert_eq!(joined.kind, expected.kind);
        assert_eq!(joined.reductions, expected.reductions);
        assert_ne!(joined.subject, &other.subject);
        let borrowed = ItemObligation {
            subject: context.identity(),
            kind: expected.kind,
            reductions: expected.reductions,
        };
        assert_eq!(request.index_of(&borrowed), Some(index));
    }
    assert_eq!(request.obligation(RequestIndex::new(2)), None);
}

/// FR-336's identity projection: a proof bound or another initial state is a
/// different subject, and a clause the subject's package never declared is
/// refused rather than written.
#[trace("TC-846", "FR-336-AC-5")]
#[test]
fn a_proof_bound_or_an_initial_state_changes_the_identity_and_a_foreign_clause_is_refused() {
    let mut fixture = reaches_two();
    let plain = identity(&over(&fixture, &["a", "b"]));

    let mut bounded = over(&fixture, &["a", "b"]);
    bounded.proof_bounds.push(
        ProofBound::new(
            DomainKey::Node {
                node: crate::fixture_ids::node_key([9]),
                path: Vec::new(),
            },
            Some(DomainKind::Population),
            FiniteBound::Cardinality { maximum: 3 },
        )
        .expect("a population takes a cardinality bound"),
    );
    assert_ne!(identity(&bounded), plain);

    // A provision carrying a package the model does not select is the same
    // subject.
    let mut provision = fixture.documents.packages.clone();
    provision
        .insert(
            "unselected/package".to_owned(),
            fsl_semantics::model::intake::ModelPackageDocument::from_value(
                serde_json::json!({"package":{"identity":"unselected/package"}}),
            ),
            1,
        )
        .expect("identity is unique");
    let mut padded = over(&fixture, &["a", "b"]);
    padded.simulation.packages = &provision;
    assert_eq!(identity(&padded), plain);

    let second = fixture.documents.start("s1", &[("c", 1)]);
    let mut restarted = over(&fixture, &["a", "b"]);
    restarted.simulation.initial.push(second);
    assert_ne!(identity(&restarted), plain);

    // A clause of another package has no record in this subject's package.
    let other = counter(
        document(false),
        "fair weak each M::Counter::inc;",
        "always eventually holds(c.value = 3)",
    );
    let [foreign] = other.package.checked().temporal_clauses() else {
        panic!("one declared clause");
    };
    let subject = over(&fixture, &["a"]);
    let context = crate::derived_request_support::subject_context(&subject);
    let mut request = ModelRequest::new();
    let refusal = context
        .author_clause(&mut request, foreign)
        .expect_err("the clause is not a claim site of the subject's package");
    assert_eq!(
        refusal,
        RequestRefusal::NoRequirementRecord {
            occurrence: node_occurrence(foreign)
        }
    );
    assert!(request.items().is_empty());
}

fn hash_of(identity: &SubjectIdentity) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    identity.hash(&mut hasher);
    hasher.finish()
}

fn bound(node: u8, maximum: u64) -> ProofBound {
    ProofBound::new(
        DomainKey::Node {
            node: crate::fixture_ids::node_key([node]),
            path: Vec::new(),
        },
        Some(DomainKind::Population),
        FiniteBound::Cardinality { maximum },
    )
    .expect("a population takes a cardinality bound")
}

/// `fsl_replay::SubjectIdentity::of` is the identity the request path writes
/// into the item. Listing the initial states and the proof bounds in reverse
/// order gives an equal identity with an equal hash; listing the universe's
/// keys in another order gives a different identity (FSpec FR-475-AC-3).
#[trace("TC-1190", "FR-336-AC-6", "FSpec-FR-475-AC-3")]
#[test]
fn the_identity_keeps_universe_order_and_no_other_listing_order() {
    let mut fixture = reaches_two();
    let second = fixture.documents.start("s1", &[("c", 1)]);
    let [clause] = fixture.package.checked().temporal_clauses() else {
        panic!("one declared clause");
    };

    let first = fixture.initial[0].clone();
    let bounds: Vec<ProofBound> = (1..=8).map(|node| bound(node, u64::from(node))).collect();
    let mut forward = over(&fixture, &["a", "b", "c"]);
    forward.simulation.initial = vec![first.clone(), second.clone()];
    forward.proof_bounds = bounds
        .iter()
        .map(FixtureCheckedCopy::fixture_copy)
        .collect();
    let mut reverse = over(&fixture, &["a", "b", "c"]);
    reverse.simulation.initial = vec![second, first];
    reverse.proof_bounds = bounds
        .iter()
        .rev()
        .map(FixtureCheckedCopy::fixture_copy)
        .collect();

    // The item the request path writes holds the facade's identity.
    let expected_identity = identity(&forward);
    let context = crate::derived_request_support::subject_context(&forward);
    let mut request = ModelRequest::new();
    let index = context
        .author_clause(&mut request, clause)
        .expect("the clause has a record");
    let item = request
        .obligation(index)
        .expect("the item is in the request");
    assert_eq!(item.subject, &expected_identity);

    // Every rebuild of the reversed subject, and of each rotation of the
    // bounds, is equal with an equal hash: no listing order or per-set hash
    // seed shows through.
    for rotation in 0..bounds.len() {
        let mut rotated: Vec<_> = bounds
            .iter()
            .map(FixtureCheckedCopy::fixture_copy)
            .collect();
        rotated.rotate_left(rotation);
        for list in [
            rotated
                .iter()
                .map(FixtureCheckedCopy::fixture_copy)
                .collect(),
            rotated.into_iter().rev().collect(),
        ] {
            reverse.proof_bounds = list;
            let rebuilt = identity(&reverse);
            assert_eq!(rebuilt, expected_identity);
            assert_eq!(hash_of(&rebuilt), hash_of(&expected_identity));
        }
    }

    // The universe's order is part of the identity.
    let mut reordered = over(&fixture, &["c", "b", "a"]);
    reordered.simulation.initial = forward.simulation.initial.clone();
    reordered.proof_bounds = bounds
        .iter()
        .map(FixtureCheckedCopy::fixture_copy)
        .collect();
    assert_ne!(identity(&reordered), expected_identity);

    // The order-independence is not an identity that ignores its members.
    let mut other = over(&fixture, &["a", "b", "c"]);
    other.proof_bounds = bounds
        .iter()
        .skip(1)
        .map(FixtureCheckedCopy::fixture_copy)
        .collect();
    assert_ne!(identity(&other), expected_identity);
}
