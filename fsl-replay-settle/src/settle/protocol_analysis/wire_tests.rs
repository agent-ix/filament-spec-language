// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-352 "Protocol-analysis result" (FSpec TC-255): the record of
//! each result a protocol analysis settles, written and read back, and the
//! strict reader's refusals.

use std::collections::BTreeSet;

use filament_contract_model::CheckedNodePathSegment;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::map::SettleProtocolAnalysis as _;
use filament_contract_model::CheckedNodeId;
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_replay_base::proof_result::verdict_label::{Execution, ResultLabel, Truth};
use fsl_replay_base::proof_result::SettlementBasis;
use fsl_replay_base::proof_result::{Certification, ProofBasis, TerminalValue};
use fsl_replay_base::result::terminal_data::{IncompleteCause, ModelCheckLimit};
use fsl_replay_base::result::SeparatingWitnessRecord;
use fsl_replay_base::shared_wire::node_id_text::node_text;
use fsl_replay_engine::protocol_analysis::ProtocolAnalysisKey;
use fsl_replay_engine::protocol_analysis::{
    AnalysisOutcome, AnalyzerIdentity, AssessedRoot, AssessedRootDraft, BoundsDraft, MissingMember,
    ProjectionBoundsDraft, ProjectionKeyDraft, RealizabilityKeyDraft, RunLimit, UnsupportedCause,
    UnsupportedSlug,
};
use fsl_replay_spine::spine::{read_native_run_result, NativeRunResult};
use fsl_replay_spine::spine::{
    NativeRunReadError, ProtocolAnalysisRecord, ProtocolAnalysisSettlement, ProtocolRecordError,
};

fn id(name: &str) -> CheckedNodeId {
    CheckedNodeId {
        package: "pkg".into(),
        path: vec![CheckedNodePathSegment::Name(name.into())],
        ordinal: 0,
    }
}

fn projection() -> ProtocolAnalysisKey {
    ProtocolAnalysisKey::projection(ProjectionKeyDraft {
        definition_key: Some("pkg/Flow".to_owned()),
        role: Some("Warehouse".to_owned()),
        profile: Some("bounded-static".to_owned()),
        channels: Some(Vec::new()),
        choices: Some(Vec::new()),
        bounds: Some(ProjectionBoundsDraft { max_depth: Some(8) }),
    })
    .unwrap()
}

fn realizability() -> ProtocolAnalysisKey {
    ProtocolAnalysisKey::realizability(RealizabilityKeyDraft {
        definition_key: Some("pkg/Flow".to_owned()),
        strategy_profile: Some("bounded-static".to_owned()),
        role_knowledge: Some(Some(BTreeSet::new())),
        channels: Some(Vec::new()),
        choices: Some(Vec::new()),
        environment: Some(Some(BTreeSet::new())),
        bounds: Some(BoundsDraft {
            max_depth: Some(8),
            max_history: Some(3),
        }),
        analyzer: Some(AnalyzerIdentity {
            identity: "fsl-analyze::protocol_analysis".to_owned(),
            version: "0.1.0".to_owned(),
        }),
    })
    .unwrap()
}

fn witness() -> SeparatingWitnessRecord {
    AssessedRoot::new(Some(AssessedRootDraft {
        observation: Some(ObservationIdentity {
            authority: "test".to_owned(),
            identity: "protocol-claim".to_owned(),
        }),
        object: Some(fsl_replay_base::test_support::fixture_object_reference(
            fsl_replay_base::test_support::fixture_universe(1),
            fsl_replay_base::test_support::fixture_effective(2),
            "flow-1",
        )),
    }))
    .unwrap()
    .record(&id("PickedUp"), 2)
    .unwrap()
}

type Outcome = AnalysisOutcome<(), ()>;

fn record(key: &ProtocolAnalysisKey, outcome: Outcome) -> ProtocolAnalysisRecord {
    let context = fsl_replay_base::test_support::FixtureContext::new();
    let witness = matches!(outcome, AnalysisOutcome::Refuted(())).then(witness);
    let settlement = ProtocolAnalysisSettlement::of(&key, &outcome);
    ProtocolAnalysisRecord::new(
        key.clone(),
        &settlement,
        witness.as_ref(),
        context.bounds(),
        context.storage(),
    )
    .unwrap()
}

fn read(bytes: &[u8]) -> Result<ProtocolAnalysisRecord, NativeRunReadError> {
    match read_native_run_result(bytes)? {
        NativeRunResult::ProtocolAnalysis(record) => Ok(*record),
        NativeRunResult::Clause(_) | NativeRunResult::CommandError(_) => {
            panic!("a protocol-analysis record reads as one")
        }
    }
}

fn document(record: &ProtocolAnalysisRecord) -> Value {
    serde_json::from_slice(&record.to_bytes().unwrap()).unwrap()
}

fn read_value(value: &Value) -> Result<ProtocolAnalysisRecord, NativeRunReadError> {
    read(&serde_json::to_vec(value).unwrap())
}

#[test]
#[trace("FSpec-FR-352-AC-14", "FSpec-FR-352-AC-15", "FR-286-AC-5")]
fn protocol_stop_record_round_trips_canonical_counters_and_rejects_edits() {
    let mut valid = document(&record(
        &projection(),
        AnalysisOutcome::Failed(RunLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 5,
        }),
    ));
    valid["analysis"]["settlement"]["cause"] = json!({
        "type": "stopped",
        "stop": {
            "cause": "search-limit",
            "setting": "model_check.max_states",
            "bound": "5",
            "needed": {"kind": "at-least", "amount": u64::MAX.to_string(), "unit": "count"},
            "location": null,
            "call_stack": null,
            "position": {"kind": "state", "index": "0"},
            "steps": u64::MAX.to_string()
        }
    });
    assert_eq!(document(&read_value(&valid).unwrap()), valid);

    let mut unmeasured = valid.clone();
    let stop = &mut unmeasured["analysis"]["settlement"]["cause"]["stop"];
    stop["needed"] = Value::Null;
    stop["call_stack"] = json!([{"callee": "advance", "location": null}]);
    assert_eq!(document(&read_value(&unmeasured).unwrap()), unmeasured);
    for member in ["cause", "setting", "bound", "needed", "location", "call_stack", "position"] {
        let mut edited = valid.clone();
        edited["analysis"]["settlement"]["cause"]["stop"]
            .as_object_mut().unwrap().remove(member);
        let refusal = read_value(&edited).expect_err(member);
        assert!(refusal.to_string().contains(member), "{refusal}");
    }

    for (member, pointer) in [
        ("bound", "bound"),
        ("needed.amount", "needed/amount"),
        ("position.index", "position/index"),
        ("steps", "steps"),
    ] {
        let pointer = format!("/analysis/settlement/cause/stop/{pointer}");
        for malformed in ["", "00", "01", "+1", "18446744073709551616"] {
            let mut edited = valid.clone();
            *edited.pointer_mut(&pointer).unwrap() = json!(malformed);
            let refusal = read_value(&edited).expect_err(member);
            assert!(refusal.to_string().contains(member), "{refusal}");
        }
    }
    valid["analysis"]["settlement"]["cause"]["stop"]["cause"] = json!("storage-limit");
    let refusal = read_value(&valid).expect_err("a state count is a search stop");
    assert!(
        refusal
            .to_string()
            .contains("analysis.settlement.cause.stop.setting"),
        "{refusal}"
    );
}

#[test]
#[trace("FSpec-FR-352-AC-15")]
fn protocol_limit_reached_requires_the_setting_for_its_limit() {
    let valid = document(&record(
        &projection(),
        AnalysisOutcome::Failed(RunLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 5,
        }),
    ));
    assert_eq!(document(&read_value(&valid).unwrap()), valid);
    for setting in ["model_check.max_transitions", "unknown.max_states"] {
        let mut edited = valid.clone();
        edited["analysis"]["settlement"]["cause"]["setting"] = json!(setting);
        let refusal = read_value(&edited).expect_err("the setting does not raise this limit");
        assert!(
            refusal
                .to_string()
                .contains("analysis.settlement.cause.setting"),
            "{refusal}"
        );
    }
}

/// Each result of `kind`'s rows, with its `settlement`, top-level `basis`
/// and the `label`, `execution` and `truth` it is written with.
fn rows(realizable: bool) -> Vec<(Outcome, Value, &'static str, [&'static str; 3])> {
    use fsl_replay_engine::protocol_analysis::InconclusiveCause as Cause;
    let inconclusive = |cause: Cause, wire: Value| {
        (
            AnalysisOutcome::Inconclusive(cause),
            json!({"result": "inconclusive", "cause": wire}),
            "unsettled",
            ["inconclusive", "completed", "pending"],
        )
    };
    let mut rows = vec![
        (
            AnalysisOutcome::Proved(()),
            json!({"result": "proved", "basis": {"type": "exhaustive"},
                   "certification": "uncertified"}),
            "closed-scope",
            ["proved", "completed", "satisfied"],
        ),
        (
            AnalysisOutcome::Refuted(()),
            json!({"result": "refuted"}),
            "decisive-counterexample",
            ["refuted", "completed", "violated"],
        ),
        inconclusive(Cause::Horizon, json!({"type": "bound-reached", "depth": 8})),
        inconclusive(Cause::ReplayDisagreed, json!({"type": "replay-disagreed"})),
        (
            AnalysisOutcome::Unsupported(UnsupportedCause {
                slug: UnsupportedSlug::UnsupportedJoin,
                node: id("Join"),
                detail: Some("quorum".to_owned()),
            }),
            json!({"result": "unsupported", "diagnostic": {
                "code": "unsupported_projection", "cause": "unsupported-join",
                "detail": {"node": node_text(&id("Join")).unwrap(), "reason": "quorum"}}}),
            "unavailable",
            ["unsupported", "unsupported", "unavailable"],
        ),
        (
            AnalysisOutcome::Failed(RunLimit {
                limit: ModelCheckLimit::MaxStates,
                value: 5,
            }),
            json!({"result": "incomplete", "cause": {"type": "limit-reached",
                   "limit": "max_states", "value": 5, "setting": "model_check.max_states"}}),
            "unavailable",
            ["failed", "resource-incomplete", "unavailable"],
        ),
    ];
    if realizable {
        rows.extend([
            inconclusive(
                Cause::PremiseNotStated {
                    member: "role_knowledge",
                },
                json!({"type": "premise-not-stated"}),
            ),
            inconclusive(Cause::Unforced, json!({"type": "unforced-refutation"})),
            inconclusive(
                Cause::StrategyReplayFailed,
                json!({"type": "strategy-replay-failed"}),
            ),
            inconclusive(Cause::CutCount, json!({"type": "cut-count"})),
            inconclusive(Cause::Undecided, json!({"type": "undecided-evaluation"})),
            inconclusive(
                Cause::InstanceBoundReached {
                    max_live_instances: 2,
                },
                json!({"type": "instance-bound-reached", "max_live_instances": 2}),
            ),
        ]);
    }
    rows
}

/// FSpec FR-352-AC-14: each result of each kind is written with exactly
/// `format`, `analysis`, `basis` and, with a decisive basis, `witness`, and
/// reads back to an equal record.
#[trace("FSpec-TC-255", "FSpec-FR-352-AC-14", "TC-1414", "FR-574-AC-8")]
#[test]
fn each_protocol_analysis_result_round_trips_as_its_record() {
    for (key, kind, realizable) in [
        (projection(), "local-projection", false),
        (realizability(), "realizability", true),
    ] {
        for (outcome, settlement, basis, [label, execution, truth]) in rows(realizable) {
            let decisive = matches!(outcome, AnalysisOutcome::Refuted(()));
            let written = record(&key, outcome);
            let bytes = written.to_bytes().unwrap();
            let value: Value = serde_json::from_slice(&bytes).unwrap();
            let members: Vec<&str> = value
                .as_object()
                .unwrap()
                .keys()
                .map(String::as_str)
                .collect();
            let expected: &[&str] = if decisive {
                &["analysis", "basis", "format", "witness"]
            } else {
                &["analysis", "basis", "format"]
            };
            assert_eq!(members, expected, "{kind} {label}");
            assert_eq!(value["format"], "native-run-result/2");
            assert_eq!(value["basis"], basis, "{kind} {label}");
            let analysis = &value["analysis"];
            assert_eq!(analysis["kind"], kind);
            assert_eq!(
                [
                    &analysis["label"],
                    &analysis["execution"],
                    &analysis["truth"]
                ],
                [label, execution, truth],
                "{kind} {label}"
            );
            assert_eq!(analysis["settlement"], settlement, "{kind} {label}");
            assert_eq!(
                ProtocolAnalysisKey::from_json(&analysis["key"].to_string()).unwrap(),
                key
            );
            if decisive {
                let witness = &value["witness"];
                assert!(witness.get("quantifier").is_none() && witness.get("index").is_none());
                assert_eq!(
                    witness["deciding_element"],
                    node_text(&id("PickedUp")).unwrap()
                );
                assert_eq!(witness["value_path"]["kind"], "runtime_value");
                assert_eq!(
                    witness["value_path"]["root"]["observation"],
                    json!({"authority": "test", "identity": "protocol-claim"})
                );
                assert_eq!(witness["value_path"]["root"]["subject"]["tag"], "object");
                assert_eq!(witness["value_path"]["steps"], json!([]));
                assert_eq!(witness["trace_position"], "2");
            }
            let back = read(&bytes).unwrap();
            assert_eq!(back.key(), written.key(), "{kind} {label}");
            assert_eq!(back.label(), written.label(), "{kind} {label}");
            assert_eq!(back.execution(), written.execution(), "{kind} {label}");
            assert_eq!(back.truth(), written.truth(), "{kind} {label}");
            assert_eq!(back.settlement(), written.settlement(), "{kind} {label}");
            assert_eq!(back.basis(), written.basis(), "{kind} {label}");
            assert_eq!(back.has_witness(), written.has_witness(), "{kind} {label}");
            assert_eq!(back.to_bytes().unwrap(), bytes);
            assert_eq!(back.has_witness(), decisive);
            if decisive {
                let mut owner = fsl_foundation::budget::OutputAdmission::new(
                    fsl_foundation::budget::OutputAdmissionLimits {
                        projected_nodes: 100_000,
                    },
                );
                assert!(back
                    .witness_is(
                        &witness(),
                        &mut owner,
                        fsl_replay_base::test_support::fixture_bounds(),
                        fsl_replay_base::test_support::fixture_storage(),
                    )
                    .unwrap());
                assert!(written
                    .witness_is(
                        &witness(),
                        &mut owner,
                        fsl_replay_base::test_support::fixture_bounds(),
                        fsl_replay_base::test_support::fixture_storage(),
                    )
                    .unwrap());
                assert_eq!(back.deciding_node(), Some(id("PickedUp")));
                assert_eq!(back.trace_position(), Some(2));
            }
        }
    }
}

/// FSpec FR-352-AC-15: each defect is refused with a located diagnostic
/// naming the member; a removed key member is
/// `invalid_runtime_input`/`missing-member` naming it.
#[trace("FSpec-TC-255", "FSpec-FR-352-AC-15")]
#[test]
fn the_strict_reader_refuses_each_defect_naming_the_member() {
    use fsl_replay_engine::protocol_analysis::InconclusiveCause as Cause;
    let proved = document(&record(&projection(), AnalysisOutcome::Proved(())));
    let refuted = document(&record(&projection(), AnalysisOutcome::Refuted(())));
    let failed = document(&record(
        &projection(),
        AnalysisOutcome::Failed(RunLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 5,
        }),
    ));
    let horizon = document(&record(
        &projection(),
        AnalysisOutcome::Inconclusive(Cause::Horizon),
    ));
    let reordered = {
        let canonical: serde_json::Map<String, Value> =
            serde_json::from_str(&node_text(&id("PickedUp")).unwrap()).unwrap();
        let members: Vec<String> = canonical
            .iter()
            .rev()
            .map(|(name, value)| format!("{}:{value}", Value::from(name.as_str())))
            .collect();
        format!("{{{}}}", members.join(","))
    };
    type Edit = fn(&mut Value, &str);
    let cases: [(&Value, Edit, &str); 14] = [
        (&proved, |d, _| d["disposition"] = json!({}), "disposition"),
        (
            &refuted,
            |d, _| {
                d.as_object_mut().unwrap().remove("analysis");
            },
            "disposition",
        ),
        (&proved, |d, _| d["usage"] = json!({}), "usage"),
        (
            &proved,
            |d, _| d["analysis"]["kind"] = json!("refinement"),
            "analysis.kind",
        ),
        (
            &proved,
            |d, _| {
                d["analysis"]["key"].as_object_mut().unwrap().remove("role");
            },
            "analysis.key",
        ),
        (
            &proved,
            |d, _| d["analysis"]["truth"] = json!("pending"),
            "analysis.label",
        ),
        (
            &refuted,
            |d, _| {
                d["analysis"]["settlement"] =
                    json!({"result": "inconclusive", "cause": {"type": "replay-disagreed"}});
            },
            "analysis.settlement.result",
        ),
        (
            &failed,
            |d, _| d["analysis"]["execution"] = json!("failed"),
            "analysis.execution",
        ),
        (
            &horizon,
            |d, _| d["analysis"]["settlement"]["cause"]["depth"] = json!(9),
            "analysis.settlement.cause.depth",
        ),
        (
            &horizon,
            |d, _| d["analysis"]["settlement"]["cause"] = json!({"type": "cut-count"}),
            "analysis.settlement.cause",
        ),
        (&refuted, |d, _| d["witness"]["index"] = json!(0), "index"),
        (
            &refuted,
            |d, text| d["witness"]["deciding_element"] = json!(text),
            "deciding_element",
        ),
        (
            &refuted,
            |d, _| {
                d["witness"]["value_path"]["steps"] = json!([{"tag": "member", "name": "m"}]);
            },
            "value_path",
        ),
        (
            &refuted,
            |d, _| d["witness"]["trace_position"] = json!("02"),
            "trace_position",
        ),
    ];
    for (base, edit, member) in cases {
        let mut broken = base.clone();
        edit(&mut broken, &reordered);
        let refusal = read_value(&broken).expect_err(member);
        assert!(refusal.to_string().contains(member), "{member}: {refusal}");
    }
    let mut removed = proved.clone();
    removed["analysis"]["key"]
        .as_object_mut()
        .unwrap()
        .remove("role");
    match read_value(&removed) {
        Err(NativeRunReadError::AnalysisKey(refusal)) => {
            assert_eq!(
                (refusal.code(), refusal.cause()),
                ("invalid_runtime_input", "missing-member")
            );
            assert!(matches!(
                refusal,
                fsl_replay_engine::protocol_analysis::KeyReadError::Missing(MissingMember { ref member }) if member == "role"
            ));
        }
        other => panic!("a missing key member: {:?}", other.err()),
    }
}

/// Storage-only sharing must preserve every protocol settlement row and its wire fields.
#[test]
#[trace("FSpec-FR-352-AC-14", "FR-574-AC-8", "FSpec-FR-331-AC-87")]
fn shared_protocol_settlement_rows_preserve_the_native_wire() {
    use fsl_replay_base::proof_result::{RetainedOutput, SharedOutput};

    fn retained<T: std::fmt::Debug>(value: T) -> SharedOutput<T> {
        RetainedOutput::admit(
            value,
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .unwrap_or_else(|_| panic!("the protocol fixture storage admits the shared value"))
    }

    fn shared(value: TerminalValue) -> TerminalValue {
        TerminalValue::Shared(retained(value))
    }

    fn incomplete_shared(cause: IncompleteCause) -> TerminalValue {
        TerminalValue::IncompleteShared(retained(cause))
    }

    for (key, realizable) in [(projection(), false), (realizability(), true)] {
        for sharing in 0..4 {
            for (outcome, _, _, _) in rows(realizable) {
                let witness = matches!(&outcome, AnalysisOutcome::Refuted(())).then(witness);
                let native = ProtocolAnalysisSettlement::of(&key, &outcome);
                let expected = ProtocolAnalysisRecord::new(
                    key.clone(),
                    &native,
                    witness.as_ref(),
                    fsl_replay_base::test_support::fixture_bounds(),
                    fsl_replay_base::test_support::fixture_storage(),
                )
                    .unwrap()
                    .to_bytes()
                    .unwrap();
                let value = match (sharing, native.value) {
                    (0, value) => shared(value),
                    (1, value) => shared(shared(value)),
                    (2, TerminalValue::Incomplete(cause)) => incomplete_shared(cause),
                    (2, value) => shared(value),
                    (3, TerminalValue::Incomplete(cause)) => shared(incomplete_shared(cause)),
                    (3, value) => shared(value),
                    _ => unreachable!("the fixture has four storage forms"),
                };
                let shared = ProtocolAnalysisSettlement { value, ..native };
                let actual = ProtocolAnalysisRecord::new(
                    key.clone(),
                    &shared,
                    witness.as_ref(),
                    fsl_replay_base::test_support::fixture_bounds(),
                    fsl_replay_base::test_support::fixture_storage(),
                )
                    .expect("sharing retains the same protocol settlement")
                    .to_bytes()
                    .unwrap();
                assert_eq!(actual, expected, "sharing form {sharing}");
                assert_eq!(read(&actual).unwrap().to_bytes().unwrap(), expected);
            }
        }
    }
}

/// A byte-read proof cap keeps its original source while the protocol row
/// spells the effective uncertified certification through its existing codec.
#[test]
#[trace("FR-529-AC-12", "FSpec-FR-492-AC-8", "FSpec-FR-352-AC-14")]
fn capped_protocol_settlement_preserves_effective_certification_and_source() {
    use std::sync::Arc;
    use fsl_replay_base::proof_result::{RetainedOutput, SharedOutput};

    fn retained<T: std::fmt::Debug>(value: T) -> SharedOutput<T> {
        RetainedOutput::admit(
            value,
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .unwrap_or_else(|_| panic!("the protocol fixture storage admits the shared value"))
    }

    fn shared(value: TerminalValue) -> TerminalValue {
        TerminalValue::Shared(retained(value))
    }

    for key in [projection(), realizability()] {
        let expected = ProtocolAnalysisSettlement::of(&key, &AnalysisOutcome::<(), ()>::Proved(()));
        let expected_bytes = ProtocolAnalysisRecord::new(
            key.clone(),
            &expected,
            None,
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
            .unwrap()
            .to_bytes()
            .unwrap();
        let source = retained(TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        });
        for sharing in 0..3 {
            let capped = TerminalValue::Shared(Arc::clone(&source)).cap_certification_from_bytes();
            let capped = match sharing {
                0 => capped,
                1 => shared(capped),
                2 => shared(shared(capped)),
                _ => unreachable!(),
            };
            assert!(matches!(capped.native_value(), TerminalValue::ProofView(_)));
            let (basis, certification) = capped.proof_view().unwrap();
            assert!(std::ptr::eq(basis, source.proof_view().unwrap().0));
            assert_eq!(certification, Certification::Uncertified);
            let held_sources = Arc::strong_count(&source);
            let settlement = ProtocolAnalysisSettlement {
                value: capped,
                ..ProtocolAnalysisSettlement::of(&key, &AnalysisOutcome::<(), ()>::Proved(()))
            };
            let actual = ProtocolAnalysisRecord::new(
                key.clone(),
                &settlement,
                None,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
                .expect("the existing protocol codec accepts an effective proof view")
                .to_bytes()
                .unwrap();
            assert_eq!(actual, expected_bytes, "sharing form {sharing}");
            assert_eq!(read(&actual).unwrap().to_bytes().unwrap(), expected_bytes);
            assert_eq!(source.proof_view().unwrap().1, Certification::Certified);
            assert_eq!(Arc::strong_count(&source), held_sources);
            assert!(std::ptr::eq(
                settlement.value.proof_view().unwrap().0,
                source.proof_view().unwrap().0
            ));
        }
    }

    let unsupported_basis = retained(TerminalValue::Proved {
        basis: ProofBasis::Checks { success_checks: 1 },
        certification: Certification::Certified,
    });
    let capped = TerminalValue::Shared(unsupported_basis).cap_certification_from_bytes();
    assert!(matches!(
        ProtocolAnalysisRecord::new(
            projection(),
            &ProtocolAnalysisSettlement {
                value: capped,
                label: ResultLabel::Proved,
                execution: Execution::Completed,
                truth: Truth::Satisfied,
                basis: SettlementBasis::ClosedScope
            },
            None,
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        ),
        Err(ProtocolRecordError::NotProtocolSettlement)
    ));
}
