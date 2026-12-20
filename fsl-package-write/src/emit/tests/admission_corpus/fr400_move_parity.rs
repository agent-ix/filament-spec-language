// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-8, the text and order `fr400_parity` does not cover: the `Debug`
//! text of the checked values that reaches findings and recordings (a state
//! clause's operation, a protocol's node ids), and the order of the refusals
//! of a protocol and of probabilistic declarations that each have several.

use ix_trace_rs::trace;

use super::super::protocol_compensation::{checked_prepared, unit_text};
use super::fr400_parity::{probabilistic_refusals, Recording};
use super::*;

const EXPECTED: &str = include_str!("fr400_move_parity.expected");

/// A state clause's operation in the layout its derived `Debug` writes, with
/// the declaring identity spelled completely: outside the kernel's own tests
/// an `EffectiveId`'s `Debug` names only its owner depth, so the recording
/// writes the kernel's bounded debug spelling in its place.
fn operation_text(
    operation: Option<&filament_checked::model::operation::ClauseOperation>,
) -> String {
    let Some(operation) = operation else {
        return "None".to_owned();
    };
    let (bounds, storage) = crate::emit::tests::execution();
    let declaring = operation
        .declaring()
        .to_debug_text(&bounds, &storage)
        .expect("the roomy test limits stop nothing");
    format!(
        "Some(ClauseOperation {{ declaring: {}, declaration: {:?} }})",
        declaring.as_str(),
        operation.declaration()
    )
}

fn record() -> Recording {
    let mut recording = Recording::default();
    for fixture in Fixture::ALL {
        for (index, emitted) in fixture.emit().into_iter().enumerate() {
            let operations = emitted
                .package
                .checked()
                .state_clauses()
                .iter()
                .map(|clause| operation_text(clause.operation()))
                .collect::<Vec<_>>();
            recording.section(&format!("{fixture:?}[{index}]|operations"), &operations);
        }
    }

    let unit = unit_text("", "true", "false");
    let (graph, _) = checked_prepared(&unit).expect("the compensation unit checks");
    let nodes = graph
        .checked()
        .protocols()
        .iter()
        .flat_map(|protocol| {
            protocol
                .controls()
                .controls()
                .iter()
                .map(|control| format!("{:?}|{:?}", control.node(), control.children()))
                .chain([format!("anchors|{:?}", protocol.resolved_anchors())])
        })
        .collect::<Vec<_>>();
    recording.section("Compensation|nodes", &nodes);

    // Every slot of the protocol that can name an unreadable value does.
    let faulty = unit_text("", "missing", "unknown")
        .replace("M::Money = fwd;", "M::Money = nothing;")
        .replace(
            "recover (recB: M::Money) { true }",
            "recover (recB: M::Money) { absent }",
        )
        .replace(
            "as (committed: Boolean) { true }",
            "as (committed: Boolean) { lost }",
        )
        .replace(
            "as (outcome: Boolean) { true }",
            "as (outcome: Boolean) { gone }",
        );
    let refused = checked_prepared(&faulty)
        .err()
        .expect("the unreadable names refuse");
    recording.refusals("Protocol", &refused);

    recording.refusals(
        "ProbabilisticOrder",
        &probabilistic_refusals(&[
            "reward early on ConfigVersion::missing = 1;",
            "probabilistic Unread using ev on Config under every scheduler on origin \
             { probability >= 0.5 [ holds(missing) ] }",
            "probabilistic High using ev on Config under every scheduler on origin \
             { probability >= 1.5 [ holds(true) ] }",
            "probabilistic Each using ev on Config under every scheduler \
             on each (m: Config::Absent) { probability >= 0.25 [ holds(true) ] }",
            "reward late on ConfigVersion::absent = 1;",
        ]),
    );
    recording
}

/// FR-400-AC-8: the checked text and the refusal order do not change when the
/// types the checker builds move.
#[test]
#[trace("FR-400-AC-8")]
fn the_checked_text_and_the_refusal_order_are_the_recorded_ones() {
    record().compare("fr400_move_parity", EXPECTED);
}
