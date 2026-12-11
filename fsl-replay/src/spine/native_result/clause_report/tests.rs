// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native clause-result projections that build clause-rank reports.

#[cfg(test)]
mod family_incomplete_call_wire_tests {
    use crate::proof_result::SettlementBasis;
    use crate::spine::clause::ClauseRunReport;
    use crate::spine::native_result::{
        read_native_run_result, write_clause_run_result, NativeRunOutcome, NativeRunResult,
    };
    use crate::spine::{
        CallIncomplete, CallOutcome, CallRefusal, ClauseDisposition, ClauseRunUsage,
    };
    use filament_exact::{ChargePoint, Incomplete, LimitKind};
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_foundation::semantic_incomplete::SemanticIncomplete;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    fn report(disposition: ClauseDisposition) -> ClauseRunReport {
        ClauseRunReport {
            binding: None,
            disposition,
            usage: ClauseRunUsage::default(),
            basis: SettlementBasis::Unavailable,
            witness: None,
            state_clause_counterexample: None,
            frame_field_values: None,
            consequent_source_events: Default::default(),
            ledger: None,
            finite_window: None,
            counterexample: None,
            decisive: None,
            authenticated_temporal_selection: None,
            refused_at: None,
        }
    }

    #[test]
    #[trace("FR-644-AC-7")]
    fn public_disposition_changes_include_refusal_fields_and_ignore_usage() {
        use crate::spine::IdentityEncodingRefusal as EncodingRefusal;
        use crate::spine::TemporalTraceRefusal;
        use fsl_foundation::diagnostic::LimitExceeded;
        let refused = |bound, actual| {
            report(ClauseDisposition::TemporalRefusal(
                TemporalTraceRefusal::Encoding(EncodingRefusal::Limit(LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    bound,
                    actual,
                ))),
            ))
        };
        let before = refused(9, 10);
        let mut usage_only = refused(9, 10);
        usage_only.usage.trace_positions = 3;
        usage_only.usage.evaluation_admissions = 7;
        assert!(crate::spine::native_result::same_clause_run_disposition(
            &before,
            &usage_only,
            None
        )
        .expect("valid public reports"));
        let changed = refused(10, 11);
        assert!(
            !crate::spine::native_result::same_clause_run_disposition(&before, &changed, None)
                .expect("valid public refusal fields")
        );
        let before_wire: serde_json::Value = serde_json::from_slice(
            &write_clause_run_result(&before).expect("public before report"),
        )
        .expect("native JSON");
        let after_wire: serde_json::Value = serde_json::from_slice(
            &write_clause_run_result(&changed).expect("public after report"),
        )
        .expect("native JSON");
        assert_eq!(
            before_wire["disposition"]["outcome"]["fields"]["bound"],
            "9"
        );
        assert_eq!(
            after_wire["disposition"]["outcome"]["fields"]["bound"],
            "10"
        );
        assert_eq!(
            before_wire["disposition"]["category"],
            after_wire["disposition"]["category"]
        );
    }

    #[test]
    #[trace("FR-259-AC-6", "FR-259-AC-7")]
    fn identity_encoding_refusals_keep_resource_fields_in_native_results() {
        use crate::spine::IdentityEncodingRefusal as EncodingRefusal;
        use crate::spine::TemporalTraceRefusal;
        use fsl_foundation::diagnostic::LimitExceeded;
        let cases = [
            (
                EncodingRefusal::Limit(LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    9,
                    10,
                )),
                "stage_limit_exceeded",
                "input-bytes-exceeded",
                serde_json::json!({"kind":"input-bytes-exceeded", "bound":"9", "actual":"10", "setting":"identity.input_bytes"}),
            ),
            (
                EncodingRefusal::Allocation { requested: 4096 },
                "resource_exhausted",
                "allocation-failed",
                serde_json::json!({"requested":"4096"}),
            ),
        ];
        for (error, code, cause, fields) in cases {
            let bytes = write_clause_run_result(&report(ClauseDisposition::TemporalRefusal(
                TemporalTraceRefusal::Encoding(error),
            )))
            .expect("a resource refusal writes");
            let value: serde_json::Value = serde_json::from_slice(&bytes).expect("native JSON");
            assert_eq!(value["disposition"]["outcome"]["code"], code);
            assert_eq!(value["disposition"]["outcome"]["cause"], cause);
            assert_eq!(value["disposition"]["outcome"]["fields"], fields);
            assert_eq!(value["disposition"]["outcome"]["kind"], "refused");
            assert!(value["disposition"].get("refusal").is_none());
            let read = read_native_run_result(&bytes)
                .expect("the strict native reader accepts the typed resource outcome");
            assert!(matches!(read, NativeRunResult::Clause(_)));
        }
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn call_wire_round_trip_keeps_semantic_cause_distinct_from_meter_limit() {
        let cause = SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "missing-required-valuation".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(2),
            value_path: None,
            source: None,
        };
        let bytes = write_clause_run_result(&report(ClauseDisposition::Evaluate(
            CallOutcome::FamilyIncomplete(cause),
        )))
        .expect("the call writer emits the semantic-incomplete outcome");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes)
            .expect("the strict reader accepts the call writer's semantic-incomplete row")
        else {
            panic!("a clause result")
        };
        assert!(matches!(
            record.outcome(),
            Some(NativeRunOutcome::FamilyIncomplete {
                code: "unavailable_observation",
                cause: "missing-required-valuation",
                fields: None,
                occurrence_index: Some(2),
                value_path: None,
            })
        ));
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn family_incomplete_keeps_meter_incomplete_and_refusal_siblings_distinct() {
        let incomplete = CallOutcome::Incomplete(CallIncomplete {
            record: Incomplete {
                limit_kind: LimitKind::WorkUnits,
                limit: 1,
                consumed: 1,
                next_charge: filament_exact::Integer::from(1_u64),
                charge_point: ChargePoint::FunctionCall,
            },
            location: None,
        });
        let bytes = write_clause_run_result(&report(ClauseDisposition::Evaluate(incomplete)))
            .expect("the meter-incomplete writer remains available");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).unwrap() else {
            panic!("a clause result")
        };
        assert!(matches!(
            record.outcome(),
            Some(NativeRunOutcome::Incomplete {
                limit: "work_units",
                value: Some("1"),
                setting: Some("accounting.work_units"),
            })
        ));

        let refused = CallOutcome::Refused(CallRefusal::Family {
            code: CatalogCode::new("wrong_snapshot", "wrong-anchor"),
            location: None,
        });
        let bytes = write_clause_run_result(&report(ClauseDisposition::Evaluate(refused)))
            .expect("the refusal writer remains available");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).unwrap() else {
            panic!("a clause result")
        };
        assert!(matches!(
            record.outcome(),
            Some(NativeRunOutcome::Refused {
                code: "wrong_snapshot",
                cause: "wrong-anchor",
                fields: None,
                ..
            })
        ));
    }
}

mod execution_refusal_tests {
    use crate::spine::RunRefusal;
    use filament_eval::{
        ExecutionBackendChoice, PrepareLimitReached, PrepareSetting, UnsupportedCause,
        UnsupportedEntry, UntranslatableConstruct,
    };
    use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
    use ix_trace_rs::trace;

    fn location() -> ExpressionLocation {
        ExpressionLocation::root(ExpressionOwner::Body {
            function: "id".to_owned(),
            index: 2,
        })
    }

    /// FR-294, FR-279: the native result's refusal record carries the
    /// untranslatable construct's `backend`, `construct`, `construct_name` and
    /// `location`, and a reached prepare limit's `setting`, `bound` and `actual`.
    #[trace("TC-778", "FR-294-AC-7")]
    #[test]
    fn the_native_result_renders_the_unsupported_and_prepare_limit_refusals() {
        let report = |refusal: RunRefusal| crate::spine::clause::ClauseRunReport {
            binding: None,
            usage: Default::default(),
            basis: crate::proof_result::SettlementBasis::Unavailable,
            witness: None,
            state_clause_counterexample: None,
            frame_field_values: None,
            consequent_source_events: Default::default(),
            finite_window: None,
            counterexample: None,
            decisive: None,
            authenticated_temporal_selection: None,
            refused_at: None,
            ledger: None,
            disposition: crate::spine::ClauseDisposition::ArgumentRefusal(Box::new(refusal)),
        };
        let fields = |refusal: RunRefusal| -> serde_json::Value {
            let bytes = crate::spine::write_clause_run_result(&report(refusal)).expect("writes");
            let document: serde_json::Value = serde_json::from_slice(&bytes).expect("JSON");
            document["disposition"]["refusal"].clone()
        };
        let unsupported = fields(RunRefusal::Unsupported(UnsupportedEntry {
            backend: ExecutionBackendChoice::Jit,
            cause: UnsupportedCause::Untranslatable {
                construct: UntranslatableConstruct::ExpressionForm("let".to_owned()),
                location: location(),
            },
        }));
        assert_eq!(unsupported["code"], "unimplemented_capability");
        assert_eq!(unsupported["fields"]["backend"], "jit");
        assert_eq!(unsupported["fields"]["construct"], "expression-form");
        assert_eq!(unsupported["fields"]["construct_name"], "let");
        let rendered: serde_json::Value = serde_json::from_str(
            unsupported["fields"]["location"]
                .as_str()
                .expect("a location field"),
        )
        .expect("the location is JSON");
        assert_eq!(
            rendered,
            serde_json::json!({
                "origin": {"kind": "body", "function": "id", "index": 2},
                "path": [],
            })
        );
        let limit = fields(RunRefusal::PrepareLimit(PrepareLimitReached {
            setting: PrepareSetting::CodeBytes,
            bound: 1,
            actual: 2,
        }));
        assert_eq!(limit["code"], "stage_limit_exceeded");
        assert_eq!(limit["fields"]["setting"], "prepare.code_bytes");
        assert_eq!(limit["fields"]["bound"], "1");
        assert_eq!(limit["fields"]["actual"], "2");
    }
}
