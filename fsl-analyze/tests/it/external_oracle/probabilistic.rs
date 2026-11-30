// SPDX-License-Identifier: AGPL-3.0-or-later
//! The two legs of the probabilistic cases that need no tool: analysis
//! against the hand value, and the export against its reviewed golden.

use std::collections::BTreeSet;

use filament_exact::{Integer, Value};
use fsl_definitional_reference::{
    export_prism, ReferenceFiniteState, ReferenceObject, ReferenceOperation, ReferencePrismExport,
    ReferenceRefusal,
};
use fsl_replay::TerminalValue;
use ix_trace_rs::trace;

use super::super::probability_forgery_support::{proof, settled};
use super::cases::{self, Case};
use crate::prob_world::World;

/// The export of claim `claim` of `case` as built in `world`.
fn export(
    world: &World,
    case: &Case,
    claim: &str,
) -> Result<ReferencePrismExport, ReferenceRefusal> {
    let model = case.model();
    let reference = Value::Reference(world.reference(&model, model.key));
    let objects = [ReferenceObject {
        id: model.key.to_owned(),
        type_name: model.object.to_owned(),
        reference: reference.clone(),
    }];
    let operations: Vec<_> = case
        .operations
        .iter()
        .map(|operation| ReferenceOperation {
            operation: (*operation).to_owned(),
            receiver: model.key.to_owned(),
        })
        .collect();
    let initial = ReferenceFiniteState::new(case.start().into_iter().map(|(field, value)| {
        (
            model.key.to_owned(),
            field.to_owned(),
            Value::Integer(Integer::from(value)),
        )
    }))
    .expect("the hand-written start is a finite valuation");
    export_prism(
        world.package.graph(),
        world.claim(claim),
        &objects,
        &operations,
        &initial,
        &reference,
    )
}

#[trace("FR-1051-AC-27")]
#[test]
fn every_storm_row_has_a_case() {
    let found: BTreeSet<_> = cases::probabilistic()
        .iter()
        .map(|case| case.route)
        .collect();
    for route in cases::STORM_ROUTES {
        assert!(found.contains(route), "no case for route {route}");
    }
}

#[trace("FR-1051-AC-27")]
#[test]
fn analysis_settles_each_hand_value_proved_and_just_past_it_refuted() {
    for case in cases::probabilistic() {
        let world = World::new(&case.model());
        for quantity in &case.quantities {
            let at = quantity.at();
            if quantity.value.is_none() {
                assert_eq!(
                    settled(&world, &at),
                    TerminalValue::Refuted,
                    "{} {at}: an infinite value exceeds every upper bound",
                    case.route
                );
                continue;
            }
            let value = settled(&world, &at);
            assert!(
                matches!(value, TerminalValue::Proved { .. }),
                "{} {at}: {value:?}",
                case.route
            );
            assert_eq!(
                proof(&world, &at)["objective"]["profile"],
                case.profile,
                "{} {at}: another route settled it",
                case.route
            );
            let past = quantity.past();
            assert_eq!(
                settled(&world, &past),
                TerminalValue::Refuted,
                "{} {past}",
                case.route
            );
        }
    }
}

/// Where the reviewed export of each case is kept.
fn golden(case: &Case) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/it/external_oracle/golden")
        .join(format!("{}.prism", case.name))
}

/// The golden text of a case: the model, then each quantity's property as a
/// comment of the quantity's name.
fn rendered(world: &World, case: &Case) -> String {
    let exports: Vec<_> = case
        .quantities
        .iter()
        .map(|quantity| {
            let export = export(world, case, &quantity.at()).unwrap_or_else(|refusal| {
                panic!("{} {}: {}", case.route, quantity.name, refusal.construct)
            });
            assert_eq!(
                (export.states, export.choices, export.transitions),
                case.counts,
                "{}: the counts differ from the hand count",
                case.route
            );
            (quantity.name, export)
        })
        .collect();
    let (_, first) = &exports[0];
    let mut text = first.model.clone();
    for (name, export) in &exports {
        assert_eq!(export.model, first.model, "one model serves every claim");
        text.push_str(&format!("\n// property {name}: {}", export.property));
    }
    text.push('\n');
    text
}

#[trace("FR-1051-AC-29")]
#[test]
fn each_case_exports_its_reviewed_golden() {
    for case in cases::probabilistic() {
        let world = World::new(&case.model());
        let expected = std::fs::read_to_string(golden(&case))
            .unwrap_or_else(|error| panic!("{}: {error}", golden(&case).display()));
        assert_eq!(rendered(&world, &case), expected, "{}", case.name);
    }
}
