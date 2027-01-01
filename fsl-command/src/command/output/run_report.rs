// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-100, FR-295: execution metadata beside the backend-neutral lifecycle result.

use super::super::{RequirementResults, RunCause, RunResult};
use super::{spine_location, spine_locus, types, NativeResult, NativeResultDocument, RunEcho};
use fsl_foundation::node_wire::OwnedJson;
use fsl_replay::spine::NativeRunResultError;
use ix_trace_rs::implements;

/// Build the outer report without adding execution identity to the lifecycle document.
#[implements("FR-100-AC-27", "FR-295-AC-4")]
pub(super) fn spine_run_document(
    exec: &fsl_foundation::exec::Exec<'_>,
    echo: RunEcho<'_>,
    function: &str,
    mut outcome: fsl_replay::spine::CallOutcome,
    backend: Option<filament_eval::ExecutionBackendChoice>,
    settled: Option<fsl_analyze::analyze::document::SettledRun>,
    mut output_admission: Option<&mut fsl_foundation::budget::OutputAdmission>,
) -> super::super::Result<RunResult> {
    use fsl_replay::spine::{CallOutcome, CallRefusal};
    let call_category = outcome.category();
    let wire = fsl_foundation::identity_text::WireLimits::new(exec.bounds(), exec.storage().budget());
    let lifecycle = fsl_replay::OutcomeDocument::from_call(
        &mut outcome,
        output_admission.as_deref_mut().map(|owner| (owner, &wire)),
    ).map_err(|error| RunCause::clause_output(NativeRunResultError::Witness(error)))?;
    // FR-963: the run's category is the most severe of the call's and
    // every settled item's, the call's on a tie.
    let category = settled.as_ref().map_or(call_category, |settled| {
        let categories: Vec<filament_semantic_value::catalog::Category> =
            std::iter::once(call_category)
                .chain(
                    settled
                        .records
                        .iter()
                        .map(|record| record.value().category()),
                )
                .collect();
        filament_semantic_value::catalog::Category::most_severe(
            categories.iter().map(|category| category.exit_code()),
        )
        .and_then(|worst| {
            categories
                .iter()
                .copied()
                .find(|category| category.exit_code() == worst)
        })
        .unwrap_or(call_category)
    });
    let exit_code = category.exit_code();
    let (lifecycle, results) = match settled {
        None => (lifecycle, None),
        Some(mut settled) => {
            let items = settled.take_items();
            let registry = serde_json::Value::Array(
                settled
                    .registry
                    .iter()
                    .map(fsl_analyze::analyze::document::RegistryEntry::wire)
                    .collect(),
            );
            (
                lifecycle.with_requirement_items(category, items, registry),
                Some(RequirementResults {
                    records: settled.records,
                    counterexamples: settled.counterexamples,
                    registry: settled.registry,
                }),
            )
        }
    };
    // A completed value is inserted after serialization: serde would recurse
    // once per level of it.
    let mut completed = None;
    let outcome = match outcome {
        CallOutcome::Completed(value) => {
            completed = Some(OwnedJson::new(
                value
                    .form(exec.bounds(), exec.storage().budget())
                    .map_err(RunCause::NativeStop)?,
            ));
            types::SpineOutcome::Completed {
                value: serde_json::Value::Null,
            }
        }
        CallOutcome::Refused(CallRefusal::Record {
            code,
            fields,
            locus,
            location,
        }) => types::SpineOutcome::Refused {
            code: code.code(),
            cause: code.cause(),
            fields: Some(fields),
            locus: locus.map(spine_locus),
            location: location.as_ref().map(spine_location),
        },
        CallOutcome::Refused(CallRefusal::Family { code, location }) => {
            types::SpineOutcome::Refused {
                code: code.code(),
                cause: code.cause(),
                fields: None,
                locus: None,
                location: location.as_ref().map(spine_location),
            }
        }
        CallOutcome::Undefined {
            reason,
            detail,
            operation,
            location,
        } => types::SpineOutcome::Undefined {
            reason,
            detail,
            operation: operation.filter(|_| detail.is_some()),
            location: location
                .as_ref()
                .filter(|_| detail.is_some())
                .map(spine_location),
        },
        // The stop's cause, configured bound and raising setting, as the
        // lifecycle document's `ResultLimit` reports them.
        CallOutcome::Incomplete(incomplete) => types::SpineOutcome::Incomplete {
            limit: incomplete.stop.cause.as_str(),
            value: incomplete
                .stop
                .bound
                .map(|bound| bound.to_string())
                .unwrap_or_default(),
            setting: incomplete.stop.setting.unwrap_or(""),
        },
        CallOutcome::FamilyIncomplete(cause) => {
            let fields = cause
                .projected_fields()
                .map_err(|state| {
                    RunCause::clause_output(NativeRunResultError::IncompleteProjection(state))
                })?
                .map(|fields| {
                    let owner = output_admission
                        .as_deref_mut()
                        .ok_or(fsl_replay::CauseCodecError::OutputAdmissionUnavailable)?;
                    fsl_replay::projected_fields_json(fields, owner, &wire)
                })
                .transpose()
                .map_err(|error| RunCause::clause_output(NativeRunResultError::Witness(error)))?;
            let value_path = cause
                .source_value_path()
                .map(|path| {
                    fsl_replay::runtime_value_path_json(
                        path,
                        output_admission,
                        &wire,
                    )
                })
                .transpose()
                .map_err(NativeRunResultError::Witness)
                .map_err(RunCause::clause_output)?;
            types::SpineOutcome::FamilyIncomplete {
                code: cause.code.clone(),
                cause: cause.cause.clone(),
                fields,
                occurrence_index: cause.occurrence_index,
                value_path,
            }
        }
        CallOutcome::RelationshipIncomplete(reasons) => types::SpineOutcome::IncompleteReasons {
            reasons: reasons.clone(),
        },
        CallOutcome::RelationshipLimit(limit) => types::SpineOutcome::IncompleteLimit { limit },
    };
    let (source, package) = match echo {
        RunEcho::Source(source) => (Some(source), None),
        RunEcho::Package(package) => (None, Some(package)),
    };
    let (requirements, registry) = match lifecycle.requirement_items() {
        Some((items, registry)) => (Some(items), Some(registry)),
        None => (None, None),
    };
    let document = types::SpineRunReport {
        format: types::Format::SpineRunResult,
        source,
        package,
        function,
        backend: backend.map(filament_eval::ExecutionBackendChoice::name),
        outcome,
        requirements,
        registry,
    };
    let mut document = serde_json::to_value(document).map_err(RunCause::Output)?;
    if let Some(form) = completed {
        document["outcome"]["value"] = form.into_json();
    }
    Ok(RunResult {
        exit_code,
        value: NativeResult(NativeResultDocument::Ordinary(document), None),
        outcome: Some(lifecycle),
        requirements: results,
        sources: crate::Sources::default(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn assert_indexed_execute_origin_required(document: &fsl_replay::OutcomeDocument) {
        use fsl_foundation::canonical_json::encode_value;
        use fsl_replay::{read_outcome_document, OutcomeReadError};
        use serde_json::{json, Value};

        let wire = crate::outcome_format::outcome_document_value(document).unwrap();
        for supplied in [
            None,
            Some(Value::Null),
            Some(json!({"declaration": {"kind": "expression"}, "path": ["x"]})),
        ] {
            let mut mutated = wire.clone();
            let result = mutated["result"].as_object_mut().unwrap();
            if let Some(supplied) = supplied {
                result.insert("location".to_owned(), supplied);
            } else {
                result.remove("location");
            }
            let failure = read_outcome_document(&encode_value(&mutated).unwrap())
                .expect_err("malformed-number needs its checked expression location");
            let at = match &failure {
                OutcomeReadError::Schema(located) => &located.at,
                OutcomeReadError::Member { path, .. } => path,
                _ => panic!("expected the existing outcome reader's location error: {failure}"),
            };
            assert_eq!(at, "/result/location");
        }
        for supplied in [
            None,
            Some(json!(false)),
            Some(json!("filament.op.integer.eq")),
        ] {
            let mut mutated = wire.clone();
            let result = mutated["result"].as_object_mut().unwrap();
            if let Some(supplied) = supplied {
                result.insert("operation".to_owned(), supplied);
            } else {
                result.remove("operation");
            }
            let failure = read_outcome_document(&encode_value(&mutated).unwrap())
                .expect_err("malformed-number needs its checked catalog operation");
            assert!(matches!(
                failure,
                OutcomeReadError::Schema(located) if located.at == "/result/operation"
            ));
        }
        for (member, supplied) in [
            ("value", json!({"type": "integer", "value": "7"})),
            ("operand_text", json!("not a number")),
        ] {
            let mut mutated = wire.clone();
            mutated["result"][member] = supplied;
            let failure = read_outcome_document(&encode_value(&mutated).unwrap())
                .expect_err("malformed-number contains no value or operand text");
            assert!(matches!(
                failure,
                OutcomeReadError::Schema(located) if located.at == "/result"
            ));
        }
        let mut other = wire.clone();
        let result = other["result"].as_object_mut().unwrap();
        result.insert("reason".to_owned(), json!("division-by-zero"));
        result.remove("detail");
        result.remove("location");
        let operation = result
            .remove("operation")
            .expect("the writer emits the conversion ID");
        read_outcome_document(&encode_value(&other).unwrap())
            .expect("another undefined reason has no conversion operation");
        other["result"]["operation"] = operation;
        let failure = read_outcome_document(&encode_value(&other).unwrap())
            .expect_err("another undefined reason cannot carry a conversion operation");
        assert!(matches!(
            failure,
            OutcomeReadError::Schema(located) if located.at == "/result/operation"
        ));
    }

    #[test]
    #[trace("FSpec-FR-478-AC-13", "FR-286-AC-4")]
    fn outcome_reader_requires_a_text_reason_at_each_undefined_boundary() {
        use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
        use fsl_foundation::canonical_json::encode_value;
        use fsl_foundation::RequestIndex;
        use fsl_replay::spine::CallOutcome;
        use fsl_replay::{
            read_outcome_document, Operation, OutcomeDocument, OutcomeItem, OutcomeReadError,
            OutcomeStage,
        };
        use fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail;
        use fsl_replay_base::test_support::FixtureContext;
        use serde_json::{json, Value};

        let location = ExpressionLocation::at(
            ExpressionOwner::Body {
                function: "convert_value".to_owned(),
                index: 1,
            },
            &[2, 4],
        );
        let fixture = FixtureContext::new();
        let run = spine_run_document(
            &fixture.exec(),
            RunEcho::Package(&json!("checked-program")),
            "convert_value",
            CallOutcome::Undefined {
                reason: "malformed-number",
                operation: Some("filament.op.string.to_integer"),
                detail: MalformedNumberDetail::from_kernel(
                    &filament_exact::Undefined::MalformedNumber { scalar_index: 3 },
                ),
                location: Some(location),
            },
            None,
            None,
            None,
        )
        .unwrap();
        assert_eq!(run.exit_code, 10);
        assert_eq!(
            run.value.as_value()["outcome"],
            json!({
                "kind": "undefined", "reason": "malformed-number",
                "operation": "filament.op.string.to_integer",
                "detail": {"scalar_index": "3"},
                "location": {
                    "origin": {"kind": "body", "function": "convert_value", "index": 1},
                    "path": [2, 4]
                }
            })
        );
        let execute = run.outcome.unwrap();
        assert_eq!(
            serde_json::to_value(execute.result_data()).unwrap(),
            json!({
                "kind": "undefined",
                "reason": "malformed-number",
                "operation": "filament.op.string.to_integer",
                "detail": {"scalar_index": "3"},
                "location": {
                    "declaration": {"kind": "body", "function": "convert_value", "index": 1},
                    "path": [2, 4]
                }
            })
        );
        assert_indexed_execute_origin_required(&execute);
        let analyze = OutcomeDocument::settled(
            Operation::Analyze,
            Some(OutcomeStage::S6c),
            vec![OutcomeItem::undefined_evaluation(
                RequestIndex::new(0),
                "position 1",
                "division-by-zero",
            )],
        )
        .with_empty_analyze_members();

        let mut diagnostic = crate::outcome_format::outcome_document_value(&analyze).unwrap();
        diagnostic["items"][0]["cause"]["cause"] = json!("malformed-number");
        diagnostic["items"][0]["cause"]["detail"] = json!({"scalar_index": "3"});
        read_outcome_document(&encode_value(&diagnostic).unwrap())
            .expect("an indexed malformed-number diagnostic reads");
        diagnostic["items"][0]["cause"]
            .as_object_mut()
            .unwrap()
            .remove("detail");
        assert!(matches!(
            read_outcome_document(&encode_value(&diagnostic).unwrap()),
            Err(OutcomeReadError::Schema(located)) if located.at == "/items/0/cause/detail"
        ));

        for (document, object, member, pointer) in [
            (execute, "/result", "reason", "/result/reason"),
            (analyze, "/items/0/cause", "cause", "/items/0/cause/cause"),
        ] {
            let wire = crate::outcome_format::outcome_document_value(&document).unwrap();
            read_outcome_document(&encode_value(&wire).unwrap())
                .expect("the standard writer's original document is readable");
            for supplied in [None, Some(Value::Bool(false))] {
                let mut mutated = wire.clone();
                let record = mutated
                    .pointer_mut(object)
                    .unwrap()
                    .as_object_mut()
                    .unwrap();
                match supplied {
                    None => {
                        record.remove(member);
                    }
                    Some(supplied) => {
                        record.insert(member.to_owned(), supplied);
                    }
                }
                let error = read_outcome_document(&encode_value(&mutated).unwrap())
                    .expect_err("the undefined record requires its textual reason");
                assert!(
                    matches!(error, OutcomeReadError::Schema(ref located) if located.at == pointer),
                    "{error}"
                );
            }
        }
    }
}
