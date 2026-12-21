// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1274 (FR-491-AC-1 to -5, -8; AC-6 is `clause_evaluation_root_only.rs`, AC-7 a unit test): `evaluate_clause` evaluates one
//! state clause at a kind-correct current or pre-call observation and returns
//! a typed `Completed`, `Undefined`, `Refused` or `Incomplete` result. The
//! FR-491 calls and result types reach only the `fsl_replay` root (FR-491-AC-6).
//! A shared `ParentOrder` fixture also supports outcome-facade tests of a
//! real clause-run violation. The unit is the `example/config-version` model.

use std::collections::BTreeMap;

use filament_exact::ValueLimits;
use fsl_replay::{
    evaluate_clause, AnchorKind, Cancel, CancelCause, ClauseEvaluation, ClauseEvaluationRequest,
    ClauseIncomplete, ClauseObservation, ClauseRefusal, DependencyInput, ObservationLimits,
    SelectedAnchor, SelectedObject, SourceIdentity, SpineLimits,
};
use fsl_semantics::model::key::PopulationKey;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const PACKAGE: &str = "example/config-version";
const MODEL: &str = include_str!("../../../examples/config-version/model.semantic-ir.json");

fn unit() -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {PACKAGE:?};\n\
         invariant ParentOrder using v on Config::ConfigVersion at current {{ \
         present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber }}\n\
         pre ParentPresent using v on Config::ConfigVersion::attemptUpdate {{ \
         present(self.parent) }}\n"
    )
}

fn population() -> String {
    format!("ix://{PACKAGE}/config_history")
}

/// A snapshot of role `role` over `(key, version, parent)` rows.
fn snapshot(role: &str, rows: &[(&str, i64, Option<&str>)]) -> Vec<u8> {
    let objects: Vec<Value> = rows
        .iter()
        .map(|(key, version, parent)| {
            let parent = match parent {
                Some(parent) => {
                    json!({"present": {"reference": {"population": population(), "key": parent}}})
                }
                None => json!({"absent": {}}),
            };
            json!({
                "key": key, "type": format!("ix://{PACKAGE}/ConfigVersion"),
                "fields": {"versionNumber": {"integer": version.to_string()}, "parent": parent},
            })
        })
        .collect();
    let mut document = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "t", "identity": format!("ix://t/{role}")},
        "observation": role,
        "model": {"identity": PACKAGE},
        "populations": [{"population": population(), "complete": true, "objects": objects}],
    });
    if role == "current" {
        document["anchor"] = json!({"kind": "handler", "name": "validate"});
    }
    document.to_string().into_bytes()
}

fn rows_with_parent(child_version: i64) -> Vec<(&'static str, i64, Option<&'static str>)> {
    vec![("root", 1, None), ("child", child_version, Some("root"))]
}

fn object(key: &str) -> Option<SelectedObject> {
    Some(SelectedObject {
        population: PopulationKey::decode(population()),
        key: key.to_owned(),
    })
}

fn current(rows: &[(&str, i64, Option<&str>)], key: &str) -> ClauseObservation {
    ClauseObservation::Current {
        snapshot: snapshot("current", rows),
        anchor: SelectedAnchor {
            kind: AnchorKind::Handler,
            name: "validate".to_owned(),
        },
        self_object: object(key),
    }
}

fn pre_call(rows: &[(&str, i64, Option<&str>)], key: &str) -> ClauseObservation {
    ClauseObservation::PreCall {
        snapshot: snapshot("pre", rows),
        self_object: object(key),
        parameters: BTreeMap::new(),
    }
}

fn accounting() -> ValueLimits {
    fsl_replay_base::limits::default_value_limits()
}

fn evaluate(clause: &str, observation: ClauseObservation) -> ClauseEvaluation {
    evaluate_source(unit(), clause, observation, Cancel::new())
}

fn evaluate_source(
    source: String,
    clause: &str,
    observation: ClauseObservation,
    cancel: Cancel,
) -> ClauseEvaluation {
    evaluate_clause(ClauseEvaluationRequest {
        source: SourceIdentity::new("a", "u"),
        package_name: "fixture".to_owned(),
        path: "unit.native".to_owned(),
        bytes: source.into_bytes(),
        packages: fsl_model_intake::package_input(
            [MODEL.as_bytes()],
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("the fixture model package admits"),
        dependencies: DependencyInput::default(),
        clause: clause.to_owned(),
        observation,
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: accounting(),
        cancel,
    })
}

/// Reuse this module's config-version package, source and snapshot fixture when
/// another integration test needs the `ParentOrder` violation document.
pub(super) fn parent_order_violation_document(child_version: i64) -> fsl_replay::OutcomeDocument {
    use fsl_replay::spine::{run_clause, ClauseRunRequest, ClauseRunSource};
    use fsl_replay::{OutcomeDocument, OutcomeStage};
    use fsl_replay_spine::spine::ClauseRunSelection;
    use fsl_semantics::model::observation::{
        document_reference, ClauseSelection, ClauseSelectionInput, DocumentRef,
    };

    let source = unit();
    let packages = fsl_model_intake::package_input(
        [MODEL.as_bytes()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the checked-in config-version model is valid");
    let label = DocumentRef {
        authority: "t".to_owned(),
        identity: "ix://t/current".to_owned(),
    };
    let snapshot = snapshot("current", &rows_with_parent(child_version));
    let selection = ClauseSelection {
        name: "ParentOrder".to_owned(),
        input: ClauseSelectionInput::Current {
            snapshot: label.clone(),
            anchor: SelectedAnchor {
                kind: AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: object("child"),
        },
    };
    let request = ClauseRunRequest {
        source: ClauseRunSource::Program {
            identity: SourceIdentity::new("a", "u"),
            path: "unit.native".to_owned(),
            bytes: source.into_bytes(),
        },
        package_name: "fixture".to_owned(),
        packages,
        dependencies: DependencyInput::default(),
        snapshots: BTreeMap::from([(
            document_reference(&snapshot).expect("snapshot identity"),
            snapshot,
        )]),
        invocations: BTreeMap::new(),
        selection: ClauseRunSelection::Clause(selection),
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: accounting(),
        clocks: Default::default(),
        cancel: Cancel::new(),
    };
    let report = run_clause(request).expect("the well-formed clause request produces a report");
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    OutcomeDocument::from_clause_runs(Some(OutcomeStage::S6a), [("ParentOrder", &report)])
        .expect("a violation settles as an outcome item")
}

#[trace("TC-1274", "FR-491-AC-1")]
#[test]
fn an_invariant_completes_true_or_false_at_its_current_snapshot() {
    // ParentOrder is `parent < self`: root 1 < child 2 holds, root 1 < child 0 does not.
    let holds = evaluate("ParentOrder", current(&rows_with_parent(2), "child"));
    assert!(
        matches!(holds, ClauseEvaluation::Completed(true)),
        "{holds:?}"
    );
    let violated = evaluate("ParentOrder", current(&rows_with_parent(0), "child"));
    assert!(
        matches!(violated, ClauseEvaluation::Completed(false)),
        "{violated:?}"
    );
}

#[trace("TC-1274", "FR-491-AC-2")]
#[test]
fn a_precondition_is_evaluated_at_its_pre_call_observation() {
    let with_parent = evaluate("ParentPresent", pre_call(&rows_with_parent(2), "child"));
    assert!(
        matches!(with_parent, ClauseEvaluation::Completed(true)),
        "{with_parent:?}"
    );
    let without = evaluate("ParentPresent", pre_call(&rows_with_parent(2), "root"));
    assert!(
        matches!(without, ClauseEvaluation::Completed(false)),
        "{without:?}"
    );
}

#[trace("TC-1274", "FR-491-AC-3")]
#[test]
fn an_observation_of_the_wrong_kind_is_refused() {
    let rows = rows_with_parent(2);
    for (clause, observation) in [
        ("ParentOrder", pre_call(&rows, "child")),
        ("ParentPresent", current(&rows, "child")),
    ] {
        match evaluate(clause, observation) {
            ClauseEvaluation::Refused(ClauseRefusal::WrongObservation) => {}
            other => panic!("{clause}: {other:?}"),
        }
    }
}

#[trace("TC-1274", "FR-491-AC-5")]
#[test]
fn refusals_and_stops_have_their_own_variants() {
    let rows = rows_with_parent(2);
    let missing = evaluate("Absent", current(&rows, "child"));
    assert!(
        matches!(&missing, ClauseEvaluation::Refused(ClauseRefusal::MissingClause { name }) if name == "Absent"),
        "{missing:?}"
    );
    let unreadable = evaluate(
        "ParentOrder",
        ClauseObservation::Current {
            snapshot: b"not json {".to_vec(),
            anchor: SelectedAnchor {
                kind: AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: object("child"),
        },
    );
    assert!(
        matches!(
            unreadable,
            ClauseEvaluation::Refused(ClauseRefusal::UnreadableObservation)
        ),
        "{unreadable:?}"
    );
    // A cancelled handle stops the evaluation: a stop is never a verdict.
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let stopped = evaluate_source(unit(), "ParentOrder", current(&rows, "child"), cancel);
    assert!(
        !matches!(
            stopped,
            ClauseEvaluation::Completed(_) | ClauseEvaluation::Undefined { .. }
        ),
        "{stopped:?}"
    );
}

#[trace("TC-1274", "FR-491-AC-4")]
#[test]
fn an_unproved_divisor_refuses_the_public_clause_before_evaluation() {
    let zero = [("root", 0, None)];
    let source = unit() + "invariant Quotient using v on Config::ConfigVersion at current { 10 mod self.versionNumber >= 0 }\n";
    let result = evaluate_source(source, "Quotient", current(&zero, "root"), Cancel::new());
    assert!(
        matches!(
            result,
            ClauseEvaluation::Refused(ClauseRefusal::Coded {
                code: "undefined_expression",
                cause: "unproved-nonzero",
                ..
            })
        ),
        "{result:?}"
    );
}

#[trace("TC-1274", "FR-491-AC-8")]
#[test]
fn a_snapshot_over_the_observation_byte_limit_is_incomplete() {
    let rows = rows_with_parent(2);
    let size = snapshot("current", &rows).len() as u64;
    let request = |bound: u64| ClauseEvaluationRequest {
        source: SourceIdentity::new("a", "u"),
        package_name: "fixture".to_owned(),
        path: "unit.native".to_owned(),
        bytes: unit().into_bytes(),
        packages: fsl_model_intake::package_input(
            [MODEL.as_bytes()],
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("the fixture model package admits"),
        dependencies: DependencyInput::default(),
        clause: "ParentOrder".to_owned(),
        observation: current(&rows, "child"),
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default().with_document_bytes(bound),
        accounting: accounting(),
        cancel: Cancel::new(),
    };
    match evaluate_clause(request(size - 1)) {
        ClauseEvaluation::Incomplete(incomplete) => match incomplete.as_ref() {
            ClauseIncomplete::Observation { code, cause } => assert_eq!(
                (*code, *cause),
                ("resource_exhausted", "observation-input-bytes")
            ),
            other => panic!("{other:?}"),
        },
        other => panic!("{other:?}"),
    }
    assert!(matches!(
        evaluate_clause(request(size)),
        ClauseEvaluation::Completed(true)
    ));
}
