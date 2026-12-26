// SPDX-License-Identifier: AGPL-3.0-or-later
//! Component comparisons over genuine checked source facts. These tests do
//! not issue an observation view or claim completed joint admission.

use filament_exact::{Cancel, Integer, StorageBudget, StorageClass};
use fsl_foundation::SourceIdentity;
use fsl_model_intake::package_input;
use fsl_replay::spine::{check, parse, select, DependencyInput, ParseRequest, SpineLimits};
use ix_trace_rs::trace;

use super::*;

fn integer_text(value: &Integer) -> String {
    let root = crate::test_context::TestRoot::new();
    let exec = root.exec();
    let storage = StorageBudget::new(StorageClass::Builder, 1 << 20);
    value
        .to_decimal_text(exec.bounds(), &storage)
        .expect("fixture integer text is bounded")
        .as_str()
        .to_owned()
}

fn checked_source(digital: bool) -> (fsl_replay::spine::CheckedUnit, progress::ClaimOccurrence) {
    let root = crate::test_context::TestRoot::new();
    let context = root.exec();
    let packages = package_input(
        [include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../examples/config-version/model.semantic-ir.json"
        ))
        .as_slice()],
        context.bounds(),
        context.builder(),
    )
    .unwrap();
    let time = if digital {
        "time M tick M::ConfigVersion::attemptUpdate period 2 ms unit ms;"
    } else {
        "time M dense unit ms;"
    };
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.timed/v1\";\n\
         profile tc = \"filament.temporal.complete/v1\";\n\
         model M = \"example/config-version\";\n\
         dimension Time; unit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         {time}\n\
         temporal C using t over (c: M::ConfigVersion) clock \"model-time\" on origin {{\n\
             always holds(c.versionNumber = 2)\n\
         }}"
    );
    let source = SourceIdentity::new("agent-ix", "progress-component");
    let cancel = Cancel::new();
    let limits = SpineLimits::default();
    let parsed = parse(
        &ParseRequest {
            source: &source,
            path: "progress.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .unwrap_or_else(|error| panic!("parse fixture source: {error:?}"))
    .into_value();
    let admitted = select(
        &parsed,
        &packages,
        limits.model,
        context.bounds(),
        context.builder(),
    )
    .unwrap_or_else(|error| panic!("admit fixture model: {error:?}"))
    .into_value();
    let unit = check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &admitted,
            &DependencyInput::default(),
            limits,
            context.bounds(),
            context.builder(),
        ),
    )
    .unwrap_or_else(|error| panic!("check fixture unit: {error:?}"))
    .into_value();
    assert_eq!(unit.package().checker_record().time_sources().len(), 1);
    let clause = &unit.package().checker_record().checked().temporal_clauses()[0];
    let claim = progress::ClaimOccurrence::new(
        progress::NodeIdentity::from_key(
            clause.identity().clone(),
            filament_observation::authority::Limits::owner_max(),
        )
        .unwrap(),
        clause.claim(),
    );
    (unit, claim)
}

fn row(source: &ModelTimeSource, claim: progress::ClaimOccurrence) -> progress::AssociationRow {
    progress::AssociationRow {
        model: source.model.clone(),
        model_node: progress::NodeIdentity::from_key(
            source.model_node.clone(),
            filament_observation::authority::Limits::owner_max(),
        )
        .unwrap(),
        claim,
        source: match &source.source {
            TimeSourceKind::Dense => progress::TimeSource::Dense,
            TimeSourceKind::Tick { operation, period } => progress::TimeSource::Tick {
                operation: operation.clone(),
                operation_node: progress::NodeIdentity::from_key(
                    source.tick_operation_anchor.as_ref().unwrap().clone(),
                    filament_observation::authority::Limits::owner_max(),
                )
                .unwrap(),
                period_numerator: integer_text(period.numerator()),
                period_denominator: integer_text(period.denominator()),
            },
        },
        unit: source.unit.clone(),
        unit_node: progress::NodeIdentity::from_key(
            source.unit_node.clone(),
            filament_observation::authority::Limits::owner_max(),
        )
        .unwrap(),
        time_dimension: progress::NodeIdentity::from_key(
            source.time_dimension.clone(),
            filament_observation::authority::Limits::owner_max(),
        )
        .unwrap(),
        observation_source: "source:events".to_owned(),
        observation_clock: "clock:events".to_owned(),
        observation_revision: "1".to_owned(),
    }
}

fn check_component_labels(
    source: &ModelTimeSource,
    row: &progress::AssociationRow,
    selected_source: &Identity,
    clock: &clock::Selection,
) -> Result<(), ProgressSelectionRefusalCode> {
    let root = crate::test_context::TestRoot::new();
    let exec = root.exec();
    let storage = StorageBudget::new(StorageClass::Workspace, 1_000_000);
    let result = check_time_source_labels(
        source,
        row,
        selected_source,
        clock,
        &mut admission::SelectionBudget::new(exec.bounds(), &storage),
    );
    match result {
        Ok(()) => Ok(()),
        Err(PlanAuthorityRefusal::Selection(code)) => Err(code),
        Err(other) => panic!("component labels refused outside selection: {other:?}"),
    }
}

#[trace("TC-1081", "FR-251-AC-46")]
#[test]
fn source_field_component_checks_use_original_checked_dense_and_tick_facts() {
    let selected_source = Identity::new("source:events");
    let clock = clock::Selection::new(Identity::new("clock:events"), Identity::new("1"));
    for digital in [false, true] {
        let (unit, claim) = checked_source(digital);
        let source = &unit.package().checker_record().time_sources()[0];
        let original = row(&source, claim);
        assert_eq!(
            check_component_labels(&source, &original, &selected_source, &clock),
            Ok(())
        );
        for (candidate, expected) in [
            (
                {
                    let mut r = original.clone();
                    r.model.push_str("_foreign");
                    r
                },
                ProgressSelectionRefusalCode::Model,
            ),
            (
                {
                    let mut r = original.clone();
                    r.unit = "s".to_owned();
                    r
                },
                ProgressSelectionRefusalCode::Unit,
            ),
            (
                {
                    let mut r = original.clone();
                    r.observation_source.push_str("_foreign");
                    r
                },
                ProgressSelectionRefusalCode::Source,
            ),
            (
                {
                    let mut r = original.clone();
                    r.observation_clock.push_str("_foreign");
                    r
                },
                ProgressSelectionRefusalCode::Clock,
            ),
            (
                {
                    let mut r = original.clone();
                    r.observation_revision = "2".to_owned();
                    r
                },
                ProgressSelectionRefusalCode::Clock,
            ),
        ] {
            assert_eq!(
                check_component_labels(&source, &candidate, &selected_source, &clock),
                Err(expected)
            );
        }
        let mut changed_kind = original.clone();
        changed_kind.source = if digital {
            progress::TimeSource::Dense
        } else {
            {
                let (unit, claim) = checked_source(true);
                let source = &unit.package().checker_record().time_sources()[0];
                row(&source, claim).source
            }
        };
        assert_eq!(
            check_component_labels(&source, &changed_kind, &selected_source, &clock),
            Err(ProgressSelectionRefusalCode::TimeSource)
        );
        if digital {
            let mut changed = original.clone();
            if let progress::TimeSource::Tick { operation, .. } = &mut changed.source {
                operation.push_str("_foreign");
            }
            assert_eq!(
                check_component_labels(&source, &changed, &selected_source, &clock),
                Err(ProgressSelectionRefusalCode::TimeSource)
            );
        }
    }
}
