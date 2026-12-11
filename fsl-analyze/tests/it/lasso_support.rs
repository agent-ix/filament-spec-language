// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared bounded-lasso fixture constructors.

use crate::counter::CounterStarts as _;
use crate::counter::{document, unit_text, CONTRACT};
use crate::liveness_support::Fixture;
use crate::shared_world::ModelDocuments;
use filament_semantic_value::checking::CheckMode;

/// A `Counter` fixture whose one clause `formula` is under the event-position
/// false-extension profile, `on origin`.
pub(crate) fn bounded_fixture(formula: &str) -> Fixture {
    bounded_fixture_on("on origin", formula)
}

/// [`bounded_fixture`] activated as `activation`.
pub(crate) fn bounded_fixture_on(activation: &str, formula: &str) -> Fixture {
    bounded_fixture_over(document(false), CONTRACT, activation, formula)
}

/// [`bounded_fixture_on`] over the domain package `doc` and the operation
/// clauses `contract`.
pub(crate) fn bounded_fixture_over(
    doc: Vec<u8>,
    contract: &str,
    activation: &str,
    formula: &str,
) -> Fixture {
    bounded_fixture_over_with_mode(doc, contract, activation, formula, CheckMode::Linked)
}

/// [`bounded_fixture_over`] checked under `mode`, for runtime partial predicates.
pub(crate) fn bounded_fixture_over_with_mode(
    doc: Vec<u8>,
    contract: &str,
    activation: &str,
    formula: &str,
    mode: CheckMode,
) -> Fixture {
    let body = contract.to_owned()
        + &format!(
            "temporal C using tb over (c: M::Counter) clock \"model-steps\" {activation} {{ {formula} }}\n"
        );
    let text = unit_text(&body).replace(
        "profile t0 = \"filament.temporal.infinite-trace/v1\";\n",
        "profile tb = \"filament.temporal.event-position.false-extension/v1\";\n",
    );
    let package = crate::counter::package_from_text_with_mode(&doc, &text, mode);
    let clauses = package
        .checked()
        .temporal_clauses()
        .iter()
        .map(|node| node.clause().clone())
        .collect();
    let mut documents = ModelDocuments::new(doc);
    let initial = vec![documents.start("s0", &[("c", 0)])];
    let temporal_clock_selections = crate::fill::tcb_01_event_position_selection(&package);
    let claims = crate::liveness_support::claims_of(&package);
    Fixture {
        package,
        temporal_clock_selections,
        clauses,
        claims,
        documents,
        initial,
        keys: vec!["c"],
        unit: text.into_bytes(),
    }
}
