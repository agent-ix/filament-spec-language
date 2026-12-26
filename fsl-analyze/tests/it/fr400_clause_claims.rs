// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-8 over the occurrence a certificate request names a clause item
//! by: `clause_claim` finds the clause's node by clause equality, so the keys
//! are recorded for clauses that differ only in name beside ones that differ
//! in formula and activation.

use filament_exact::Cancel;
use fsl_analyze::model_check::ModelCheckRequest;
use fsl_replay::spine::{self, AuthenticationFailure, SpineLimits};
use ix_trace_rs::trace;
use serde_json::json;

use crate::model_world::{self, Clause, World, BOUNDED};

/// FR-400-AC-8: the certificate occurrence key of every clause does not change
/// when the clause type moves.
#[test]
#[trace("FR-400-AC-8")]
fn each_clause_is_claimed_by_the_recorded_occurrence() {
    let clause = |formula| Clause {
        activation: "on origin",
        formula,
    };
    let world = World::new(
        model_world::counter(),
        "post Toggle using v on M::Counter::inc { self.value = 3 - pre(self.value) }\n",
        BOUNDED,
        &[
            clause("always[0,2] holds(c.value = 0)"),
            clause("always[0,2] holds(c.value = 0)"),
            clause("eventually[0,2] holds(c.value = 1)"),
        ],
        &[("a", json!({"value": {"integer": "0"}}))],
    );
    let subject = world.subject(&["a"]);
    let claims = world
        .package
        .checked()
        .temporal_clauses()
        .iter()
        .map(|node| {
            ModelCheckRequest::clause_claim(&subject, node.clause())
                .expect("the checked clause has a claim occurrence")
        })
        .collect::<Vec<_>>();
    let [first, twin, distinct] = claims.as_slice() else {
        panic!("the package has its three temporal clauses");
    };
    assert_eq!(first.node(), twin.node(), "the named twins share one node");
    assert_ne!(
        first.origin(),
        twin.origin(),
        "the named twins keep distinct claim occurrences"
    );
    assert_ne!(
        first.node(),
        distinct.node(),
        "the different formula has a different node"
    );
    assert_eq!(
        first.origin().ordinal(),
        distinct.origin().ordinal(),
        "the distinct clause keeps its own claim ordinal"
    );
}

/// Two clauses that differ only in name share a node key and differ by
/// `claim` origin. Each reads its own declaration's facts, so a refusal at the
/// second one's span names the second one.
#[test]
#[trace("FR-400-AC-8")]
fn twin_clauses_each_read_their_own_source_facts() {
    let twin = || Clause {
        activation: "on origin",
        formula: "always[0,2] holds(c.value = 0)",
    };
    let build = || {
        World::new(
            model_world::counter(),
            "post Toggle using v on M::Counter::inc { self.value = 3 - pre(self.value) }\n",
            BOUNDED,
            &[twin(), twin()],
            &[("a", json!({"value": {"integer": "0"}}))],
        )
    };
    let world = build();
    let rebuilt = build();
    let graph = world.package.checker_record();
    let [first, second] = graph.checked().temporal_clauses() else {
        panic!("two clauses");
    };
    assert_eq!(first.identity(), second.identity(), "the clauses are twins");
    let [first_facts, second_facts] = graph.temporal_clause_facts() else {
        panic!("two clauses' facts");
    };
    assert_ne!(first_facts.span(), second_facts.span());
    let [rebuilt_first, rebuilt_second] = rebuilt.package.checked().temporal_clauses() else {
        panic!("two independently checked clauses");
    };
    for (node, rebuilt, own) in [
        (first, rebuilt_first, first_facts),
        (second, rebuilt_second, second_facts),
    ] {
        for held in [node, rebuilt] {
            let found = graph.temporal_clause_facts_of(held).expect("its facts");
            assert_eq!(found.span(), own.span(), "{}", node.clause().name());
        }
    }

    for (selected, missing) in [(first_facts, "C1"), (second_facts, "C0")] {
        let selection = fsl_package::temporal_clock_selection(
            graph.source().clone(),
            selected.span(),
            fsl_package::ClockConfiguration::EventPosition {
                sequence_authority: "caller-events".into(),
            },
        );
        let Err(failure) = spine::authenticate_emission(
            &world.package,
            &[selection],
            &world.documents.packages,
            &SpineLimits::default(),
            &Cancel::new(),
        ) else {
            panic!("one clause has no selection");
        };
        assert!(
            matches!(
                &failure,
                AuthenticationFailure::MissingSelection { clause: Some(name) }
                    if name == missing
            ),
            "expected {missing}: {failure:?}"
        );
    }
}
