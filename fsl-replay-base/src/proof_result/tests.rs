// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
#[cfg(test)]
use crate::model_check::state_graph::RunEnd;
#[cfg(test)]
use crate::proof_result::refinement_values::RetainedRefinementReplayParityExt as _;
use filament_exact::CancelCause;

#[test]
#[trace("FSpec-FR-520-AC-28")]
fn a_provider_cannot_claim_native_finite_induction() {
    let result: Result<TerminalRecord, _> = TerminalRecord::from_plugin_proof(
        RequestIndex::new(0),
        BackendId::new("provider"),
        ProofBasis::FiniteInduction,
    );
    assert!(matches!(result, Err(PluginResultRefusal::CoreOnlyBasis)));
}

#[test]
#[trace("FR-621-AC-43")]
fn weak_access_failure_writes_raw_shape_and_omits_absent_transition() {
    let failure = WeakAccessFailure {
        site: "SB::reader".to_owned(),
        transition: None,
        shape: r#"{"reads":["x","y"]}"#.to_owned(),
    };
    assert_eq!(
        serde_json::to_string(&failure).expect("the shape is valid JSON"),
        r#"{"site":"SB::reader","shape":{"reads":["x","y"]}}"#
    );
}

#[test]
#[ix_trace_rs::trace("FR-630-AC-14")]
fn retained_refinement_parity_rejects_other_original_settlements() {
    use crate::proof_result::refinement_values::RefinementTraceSettlement;
    use crate::proof_result::refinement_values::RetainedRefinementReplayParity;
    use std::sync::Arc;

    for settlement in [
        RefinementTraceSettlement::Stopped(crate::ModelCheckLimit::MaxStates.stop_record(
            7,
            Some(fsl_foundation::stop_record::StopNeeded {
                amount: filament_exact::Needed::Exact(8),
                unit: fsl_foundation::stop_record::StopUnit::Count,
            }),
        )),
        RefinementTraceSettlement::Reproduced {
            failure: crate::model_check::counterexample::RefinementFailure::InitialNotAbstract {
                initial: 7,
            },
            mapped: Vec::new(),
        },
    ] {
        let original = RetainedOutput::admit(
            settlement,
            crate::test_support::fixture_bounds(),
            crate::test_support::fixture_storage(),
        )
        .unwrap();
        let returned = RetainedRefinementReplayParity::new(Arc::clone(&original))
            .expect_err("another native settlement is never replay parity");
        assert!(Arc::ptr_eq(&returned, &original));
    }
}

#[test]
#[trace("FR-069-AC-4", "FR-277-AC-4")]
fn retained_raw_kernel_stop_keeps_its_exact_cause() {
    use filament_exact::{Needed, PhysicalStop, Stop, StorageBudget, StorageClass};

    let stop = Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Exact(59),
    });
    let storage = StorageBudget::new(StorageClass::Builder, 4096);
    let retained = RetainedOutput::admit(
        IncompleteCause::KernelStopped(stop.clone()),
        crate::test_support::fixture_bounds(),
        &storage,
    )
    .expect("a raw stop fits in the retained incomplete cause");

    assert!(matches!(
        retained.as_ref().as_ref(),
        IncompleteCause::KernelStopped(actual) if actual == &stop
    ));
    assert_eq!(retained.as_str(), "stopped");
}

#[test]
#[trace("FR-169-AC-8", "FSpec-FR-331-AC-87")]
fn run_end_retains_observed_cancellation_and_propagates_storage_stop() {
    use filament_exact::{CancelCause, Needed, PhysicalStop, Stop, StorageBudget, StorageClass};
    use fsl_foundation::stop_record::StopRecord;

    let context = crate::test_support::FixtureContext::new().with_deadline();
    let observed = StopRecord::from_kernel(
        Stop::Cancelled {
            cause: CancelCause::Deadline,
        },
        "storage.builder_bytes",
    )
    .expect("a deadline is a stop record");
    let retained = RunEnd::Stopped(observed.clone())
        .try_into_shared(context.bounds(), context.storage())
        .expect("the already-observed cancellation can be retained");
    let RunEnd::StoppedShared { stop } = retained else {
        panic!("expected the original cancellation to be shared");
    };
    assert_eq!(stop.as_ref().as_ref(), &observed);

    let storage = StorageBudget::new(StorageClass::Builder, 0);
    let (returned, failure) = RunEnd::Stopped(observed.clone())
        .try_into_shared(context.bounds(), &storage)
        .expect_err("the storage ceiling still refuses retention");
    assert!(matches!(returned, RunEnd::Stopped(kept) if kept == observed));
    assert_eq!(
        failure,
        Stop::Physical(PhysicalStop::WorkspaceLimit {
            class: StorageClass::Builder,
            bound: 0,
            requested: Needed::Exact(u64::try_from(RunEnd::shared_stop_bytes()).unwrap()),
        })
    );
}

#[test]
#[ix_trace_rs::trace("FR-146-AC-7", "FR-146-AC-8", "FSpec-FR-331-AC-87")]
fn shared_certificate_locus_admits_once_and_returns_original_on_denial() {
    use filament_exact::{length_amount, Needed, PhysicalStop, Stop, StorageBudget, StorageClass};

    let point = "/proof/0".to_owned();
    let original_text = point.as_ptr();
    let header = length_amount(SharedCertificateLocus::retained_bytes());
    let bytes = header + length_amount(point.capacity());
    let bounds = crate::test_support::fixture_bounds();
    let storage = StorageBudget::new(StorageClass::Builder, bytes);
    let shared = SharedCertificateLocus::try_new(
        CertificateLocus::CertificatePointer(point),
        bounds,
        &storage,
    )
    .expect("the owner admits exactly one shared locus");
    let sibling = shared.clone();
    assert!(std::ptr::eq(shared.as_locus(), sibling.as_locus()));
    let CertificateLocus::CertificatePointer(point) = shared.as_locus() else {
        panic!("the native locus kind is unchanged");
    };
    assert_eq!(point.as_ptr(), original_text);
    assert_eq!(storage.live(), bytes);

    let second = "/proof/1".to_owned();
    let second_text = second.as_ptr();
    let (returned, failure) = SharedCertificateLocus::try_new(
        CertificateLocus::CertificatePointer(second),
        bounds,
        &storage,
    )
    .expect_err("the same owner cannot fund a second locus");
    assert!(matches!(
        failure,
        Stop::Physical(PhysicalStop::WorkspaceLimit { bound, requested: Needed::Exact(requested), .. })
            if bound == bytes && requested == bytes + header
    ));
    let CertificateLocus::CertificatePointer(point) = returned else {
        panic!("denial returns the original native locus");
    };
    assert_eq!(point.as_ptr(), second_text);
    assert_eq!(point, "/proof/1");
    drop(shared);
    assert_eq!(storage.live(), bytes);
    drop(sibling);
    assert_eq!(storage.live(), 0);
}

/// Every other evaluator outcome is no missing premise.
#[test]
#[trace("FR-132-AC-1")]
fn no_other_outcome_is_a_missing_fairness_premise() {
    assert_eq!(
        UnavailabilityCause::from_temporal_outcome(&TemporalOutcome::Holds),
        None
    );
    assert_eq!(
        UnavailabilityCause::from_temporal_outcome(&TemporalOutcome::Pending),
        None
    );
    // A window over `max_window_values` is an incomplete run, a limit
    // reached, not a premise the trace lacks.
    assert_eq!(
        UnavailabilityCause::from_temporal_outcome(&TemporalOutcome::WindowLimitReached(
            fsl_eval::temporal::WindowLimitReached {
                limit: 10,
                value: 11,
                setting: "monitor.max_window_values",
                position: fsl_eval::temporal::TemporalPosition::new(10),
            }
        )),
        None
    );
    let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Retained, 4096);
    let outcome = TemporalOutcome::FamilyIncomplete(Box::new(
        fsl_foundation::semantic_incomplete::SemanticIncomplete {
            code: "semantic_incomplete".to_owned(),
            cause: "missing-value".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Unavailable,
            occurrence_index: None,
            value_path: None,
            source: None,
        },
    ))
    .try_share_family(crate::test_support::fixture_bounds(), &storage)
    .expect("one admitted original family cause");
    let used = storage.live();
    assert!(matches!(
        outcome,
        TemporalOutcome::FamilyIncompleteShared(_)
    ));
    assert_eq!(UnavailabilityCause::from_temporal_outcome(&outcome), None);
    assert_eq!(
        storage.live(),
        used,
        "pure classification does not project or copy the source"
    );
}
/// V-8, cause only: an item the request writer disposed
/// `PunctualInterval` maps to the `punctual-interval` cause with basis
/// `unavailable` and category `unsupported`. No settlement path exists
/// yet, so this backs no acceptance criterion.
#[trace("TC-690")]
#[test]
fn a_punctual_item_settles_unsupported_naming_the_interval() {
    let span = fsl_foundation::Span { start: 4, end: 16 };
    let cause = UnavailabilityCause::from(&UnsupportedItem::PunctualInterval { span });
    assert_eq!(cause, UnavailabilityCause::PunctualInterval { span });
    assert_eq!(cause.as_str(), "punctual-interval");
    assert_eq!(cause.basis().as_str(), "unavailable");
    assert_eq!(
        TerminalValue::Unsupported(cause).category(),
        Category::Unsupported
    );
}

#[cfg(test)]
use crate::bounds::DEFAULT_INPUT_BYTES;
#[cfg(test)]
use crate::result::ReplayResultVerdict;
#[cfg(test)]
use filament_contract_model::std001_code;
#[cfg(test)]
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use ix_trace_rs::trace;

#[trace("FR-621-AC-30")]
#[test]
fn an_unavailable_graph_disposition_retains_the_stop_category_and_cause() {
    for (code, cause, expected) in [
        (
            Code::MissingDeclaration,
            "missing-selection",
            Category::Refusal,
        ),
        (
            Code::StageLimitExceeded,
            "output-bytes-exceeded",
            Category::Incomplete,
        ),
        (
            Code::UnsupportedConstruct,
            "not-yet-implemented",
            Category::Unsupported,
        ),
    ] {
        let diagnostic = CatalogCode::new(code.as_str(), cause);
        let record = TerminalRecord::disposition_unavailable_graph(
            RequestIndex::new(3),
            code,
            diagnostic,
            serde_json::Map::new(),
        );
        assert_eq!(record.value().category(), expected);
        assert_eq!(record.request_index(), RequestIndex::new(3));
        assert_eq!(record.diagnostic(), Some(diagnostic));
        assert!(record.settled_by_disposition());
        assert!(record.backend().is_none());
    }
}

/// A disposition an engine refused names the engine, on
/// the record and in `producer`, whether it settled `unsupported` or
/// `invalid-request`; a disposition no engine decided names none, even
/// when its item was negotiated to a backend.
#[test]
fn a_disposition_an_engine_refused_names_the_engine() {
    let diagnostic = CatalogCode::new("unsupported_projection", "unbounded-extent");
    let engine = BackendId::new("en-5");
    let negotiated = BackendId::new("en-1");
    let index = RequestIndex::new(2);

    let unsupported = TerminalRecord::disposition_unsupported_by(
        index,
        Some(engine.clone()),
        diagnostic,
        serde_json::Map::new(),
    );
    let invalid = TerminalRecord::disposition_invalid_request_by(
        index,
        Some(engine.clone()),
        CatalogCode::new("invalid_capability", "not-statistical"),
        serde_json::Map::new(),
    );
    for record in [&unsupported, &invalid] {
        assert!(record.settled_by_disposition());
        assert_eq!(record.backend(), Some(&engine));
        assert_eq!(record.producer(Some(&negotiated)), Some(&engine));
    }
    assert!(matches!(
        invalid.value(),
        TerminalValue::Declined {
            cause: ProofRefusalCause::InvalidInput,
            ..
        }
    ));

    let undecided = [
        TerminalRecord::disposition_unsupported(index, diagnostic, serde_json::Map::new()),
        TerminalRecord::disposition_invalid_request(index, diagnostic, serde_json::Map::new()),
    ];
    for record in &undecided {
        assert!(record.settled_by_disposition());
        assert_eq!(record.backend(), None);
        assert_eq!(record.producer(Some(&negotiated)), None);
    }
}

/// Place the supplied terminal items in the fixture's backend source.
pub fn source<A>(items: Vec<TerminalStorage<A>>) -> BackendProviderSource<A> {
    BackendProviderSource {
        backend_identity: "kani-backend-1".to_owned(),
        items,
    }
}

/// FR-069-AC-4: semantic-incomplete terminal causes retain owned catalog
/// field bytes in the reader measurement and enforce the exact boundary.
#[trace("FR-069-AC-4")]
#[test]
fn bounded_semantic_incomplete_terminal_counts_owned_field_bytes() {
    use filament_semantic_value::catalog::projection::{
        incomplete_fields, FieldFormatter, ProjectionFailure,
    };
    use filament_semantic_value::incomplete::IncompleteCoded;
    use fsl_foundation::semantic_incomplete::SemanticIncomplete;

    #[derive(Debug)]
    struct Cause;

    impl IncompleteCoded for Cause {
        fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
            filament_semantic_value::catalog::CatalogCode::new(
                "semantic_incomplete",
                "missing-value",
            )
        }

        fn project_incomplete_fields(
            &self,
            output: &mut FieldFormatter<'_>,
        ) -> Result<Option<()>, ProjectionFailure> {
            output.text("field", "Aλ")?;
            Ok(Some(()))
        }
    }

    let (bounds, storage) = crate::shared_wire::serde_context();
    let fields = incomplete_fields(&Cause, bounds, storage, &mut |_| {
        Ok::<(), std::convert::Infallible>(())
    })
    .expect("the actual fixture owner admits projection")
    .expect("the cause supports projection")
    .expect("the cause provides fields");

    let terminal = |fields| {
        TerminalRecord::incomplete(
            RequestIndex::new(0),
            BackendId::new("kani-backend-1"),
            IncompleteCause::FamilySemanticIncomplete(Box::new(SemanticIncomplete {
                code: "semantic_incomplete".to_owned(),
                cause: "missing-value".to_owned(),
                fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(fields),
                occurrence_index: Some(2),
                value_path: None,
                source: None,
            })),
        )
    };
    let bare = source(vec![terminal(None)]);
    let result = source(vec![terminal(Some(fields))]);
    let measured = measured_encoded_bytes(&result, ReplayLimits::default())
        .expect("the fixture's diagnostic traversal is admitted");
    let expected_field_bytes = "field".len() + "Aλ".len();
    assert_eq!(
        measured
            - measured_encoded_bytes(&bare, ReplayLimits::default())
                .expect("the bare fixture's diagnostic traversal is admitted"),
        u128::try_from(expected_field_bytes).expect("small field payload")
    );

    let exact = ReplayLimits::default()
        .with_input_bytes(u64::try_from(measured).expect("small semantic incomplete result"));
    assert!(read_backend_provider_envelope(&result, exact).is_ok());
    let one_short = ReplayLimits::default()
        .with_input_bytes(u64::try_from(measured - 1).expect("small semantic incomplete result"));
    assert_eq!(
        read_backend_provider_envelope(&result, one_short).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: one_short.input_bytes,
            actual: measured,
        })
    );
}

/// A completed verdict with no test and no witness.
pub fn verdict_of(decision: crate::statistical::Decision) -> StatisticalVerdict {
    use crate::statistical::{
        Coverage, StatisticalBasis, StatisticalConfidence, StatisticalMethod, StatisticalProvenance,
    };
    use filament_semantic_value::selection::DefinitionRef;

    let half = || crate::test_support::fixture_rational(1, 2);
    StatisticalVerdict {
        decision,
        bound: crate::statistical::VerdictBound {
            form: crate::statistical::ClaimForm::Probability,
            comparison: crate::statistical::BoundComparison::GreaterOrEqual,
            threshold: half(),
            level: None,
        },
        estimate: None,
        interval: None,
        quantile: None,
        basis: StatisticalBasis {
            method: StatisticalMethod::Okamoto,
            delay_grid_bits: None,
            confidence: StatisticalConfidence::new(half(), half(), half()).unwrap(),
            samples: 0,
            draws: 0,
            tests: 0,
            alpha_per_test: half(),
            beta_per_test: half(),
            coverage: Coverage::FiniteSample,
        },
        provenance: StatisticalProvenance {
            seed: 0,
            sampler: DefinitionRef::new("test", "sampler").unwrap(),
            timed_horizon: None,
            delay_grid_bits: None,
            max_sample_steps: None,
            tests: Vec::new(),
        },
        tests: Vec::new(),
        witnesses: Vec::new(),
        witnesses_found: 0,
    }
}

/// The spelled JSON a verdict holds per witness counts toward the
/// reader bound: a bound that admits the verdict without it refuses the
/// same verdict with it, naming exactly its bytes.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn a_spelled_witness_counts_toward_the_reader_bound() {
    use crate::statistical::{Decision, SampledWitness, WitnessValue};

    let witness = |wire: Option<serde_json::Value>| SampledWitness {
        test: 0,
        trace: 0,
        steps: Vec::new(),
        path_probability: crate::shared_wire::whole_rational(&filament_exact::Integer::one())
            .expect("one"),
        value: WitnessValue::Event(false),
        end: None,
        wire: wire.map(Ok),
    };
    let provider = |wire: Option<serde_json::Value>| {
        let mut verdict = verdict_of(Decision::Rejected);
        verdict.witnesses = vec![witness(wire)];
        source(vec![TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Measured(Box::new(verdict)),
        )])
    };
    // `{"text":"` and `"}` are 11 bytes around 4096 more.
    let spelled = serde_json::json!({"text": "x".repeat(4096)});
    let bare = provider(None);
    let limits = ReplayLimits::default().with_input_bytes(
        u64::try_from(
            measured_encoded_bytes(&bare, ReplayLimits::default()).expect("borrowed measurement"),
        )
        .expect("a small record"),
    );

    assert!(read_backend_provider_envelope(&bare, limits).is_ok());
    assert_eq!(
        read_backend_provider_envelope(&provider(Some(spelled)), limits).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: limits.input_bytes,
            actual: u128::from(limits.input_bytes) + 4107,
        })
    );
}

/// The spelled `over` binding a verdict holds per test counts toward the
/// reader bound as well.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn a_spelled_test_binding_counts_toward_the_reader_bound() {
    use crate::statistical::{Decision, TestProvenance, TraceRange};

    let provider = |binding_wire: Option<serde_json::Value>| {
        let mut verdict = verdict_of(Decision::Rejected);
        verdict.provenance.tests = (0..2)
            .map(|index| TestProvenance {
                index,
                initial: 0,
                binding: None,
                reference: None,
                binding_wire: binding_wire.clone(),
                traces: TraceRange {
                    first: 0,
                    step: 2,
                    count: 0,
                },
            })
            .collect();
        source(vec![TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Measured(Box::new(verdict)),
        )])
    };
    // `{"text":"` and `"}` are 11 bytes around 4096 more, once per test.
    let spelled = serde_json::json!({"text": "x".repeat(4096)});
    let bare = provider(None);
    let limits = ReplayLimits::default().with_input_bytes(
        u64::try_from(
            measured_encoded_bytes(&bare, ReplayLimits::default()).expect("borrowed measurement"),
        )
        .expect("a small record"),
    );

    assert!(read_backend_provider_envelope(&bare, limits).is_ok());
    assert_eq!(
        read_backend_provider_envelope(&provider(Some(spelled)), limits).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: limits.input_bytes,
            actual: u128::from(limits.input_bytes) + 2 * 4107,
        })
    );
}

#[trace("TC-522", "FR-127-AC-2", "FR-127-AC-9")]
#[test]
fn proof_reader_preserves_every_basis_and_required_certification() {
    let bases = || {
        [
            (
                ProofBasis::Checks { success_checks: 0 },
                Category::Inconclusive,
            ),
            (ProofBasis::Checks { success_checks: 1 }, Category::Success),
            (ProofBasis::Checks { success_checks: 3 }, Category::Success),
            (ProofBasis::Exhaustive, Category::Success),
            (ProofBasis::BoundedComplete { depth: 5 }, Category::Success),
            (ProofBasis::Inductive { depth: 2 }, Category::Success),
            (ProofBasis::BoundedComplete { depth: 0 }, Category::Success),
            (ProofBasis::Inductive { depth: u64::MAX }, Category::Success),
        ]
    };
    let certifications = [
        (Certification::Certified, "certified"),
        (Certification::Uncertified, "uncertified"),
        (Certification::Trusted, "trusted"),
    ];
    for (certification, spelling) in certifications {
        for index in 0..bases().len() {
            let pick = || bases().into_iter().nth(index).expect("in range");
            let (basis, category) = pick();
            let value = TerminalValue::Proved {
                basis: pick().0,
                certification,
            };
            let source = BackendProviderSource {
                backend_identity: "proof-provider".to_owned(),
                items: vec![TerminalRecord::from_value(RequestIndex::new(0), value)],
            };
            let envelopes = read_backend_provider_envelope(&source, ReplayLimits::default())
                .expect("the complete proof record admits");
            assert_eq!(envelopes.len(), 1);
            let envelope = &envelopes[0];
            assert_eq!(
                envelope.category(),
                category,
                "{basis:?}, {certification:?}"
            );
            assert!(std::ptr::eq(
                envelope.record().value(),
                source.items[0].value(),
            ));
            let TerminalValue::Proved {
                basis: retained_basis,
                certification: retained_certification,
            } = envelope.record().value()
            else {
                panic!("the reader must retain Proved");
            };
            assert_eq!(*retained_basis, basis);
            assert_eq!(retained_certification.as_str(), spelling);
            if category == Category::Inconclusive {
                assert!(matches!(
                    envelope.inconclusive_cause(),
                    Some(ReportedInconclusiveCause::KaniVacuousProof)
                ));
            } else {
                assert!(envelope.inconclusive_cause().is_none());
            }
        }
    }
}

#[trace("TC-522", "FR-127-AC-2")]
#[test]
fn temporal_inconclusive_causes_keep_depth_and_exact_category() {
    for (cause, spelling) in [
        (
            InconclusiveCause::BoundReached { depth: 1 },
            "bound-reached",
        ),
        (
            InconclusiveCause::InductionNotClosed { depth: 2 },
            "induction-not-closed",
        ),
        (InconclusiveCause::UndecidedSuccessor, "undecided-successor"),
        (InconclusiveCause::NoInitialState, "no-initial-state"),
        (InconclusiveCause::NoInstance, "no-instance"),
    ] {
        let source = BackendProviderSource {
            backend_identity: "model-provider".to_owned(),
            items: vec![TerminalRecord::from_value(
                RequestIndex::new(7),
                TerminalValue::Inconclusive(cause),
            )],
        };
        let envelopes = read_backend_provider_envelope(&source, ReplayLimits::default())
            .expect("the complete inconclusive record admits");
        assert_eq!(envelopes.len(), 1);
        assert_eq!(envelopes[0].category(), Category::Inconclusive);
        assert!(std::ptr::eq(envelopes[0].record(), &source.items[0]));
        let TerminalValue::Inconclusive(original) = source.items[0].value() else {
            panic!("the native record remains inconclusive");
        };
        let Some(ReportedInconclusiveCause::Cause(retained)) = envelopes[0].inconclusive_cause()
        else {
            panic!("the reader retains the native cause");
        };
        assert!(std::ptr::eq(*retained, original));
        assert_eq!(
            envelopes[0].inconclusive_cause().unwrap().as_str(),
            spelling
        );
    }
}

#[trace("TC-522", "FR-127-AC-10", "FR-072-AC-2")]
#[test]
fn replay_verdict_disagreement_reads_as_replay_parity() {
    use crate::result::{EvaluatedValue, WitnessArmResult, WitnessCheck, WitnessSettlement};

    let proved = ReplayResultVerdict::from_category(Category::Violation);
    let replayed = ReplayResultVerdict::from_category(Category::Success);
    let replay = WitnessArmResult::settle(
        proved,
        replayed,
        Category::Success,
        Some(EvaluatedValue::Boolean(true)),
        WitnessCheck::Agrees(None),
        Vec::new(),
    );
    assert_eq!(replay.settlement(), WitnessSettlement::Inconclusive);
    assert!(matches!(
        replay.disagreement(),
        Some(DisagreementCause::Verdicts { proved: actual_proved, replayed: actual_replayed })
            if *actual_proved == proved && *actual_replayed == replayed
    ));
    // The proof reader consumes a supplied terminal record and retains
    // the replay's typed disagreement without reclassifying it.
    let source = BackendProviderSource {
        backend_identity: "model-provider".to_owned(),
        items: vec![TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                replay
                    .into_disagreement()
                    .expect("the original disagreement moves"),
            )),
        )],
    };
    let envelopes = read_backend_provider_envelope(&source, ReplayLimits::default()).unwrap();
    assert_eq!(envelopes.len(), 1);
    assert_eq!(envelopes[0].category(), Category::Inconclusive);
    assert!(std::ptr::eq(envelopes[0].record(), &source.items[0]));
    assert!(matches!(
        envelopes[0].inconclusive_cause(),
        Some(ReportedInconclusiveCause::Cause(InconclusiveCause::ReplayParity(
            DisagreementCause::Verdicts { proved: actual_proved, replayed: actual_replayed }
        ))) if *actual_proved == proved && *actual_replayed == replayed
    ));
    assert_eq!(
        envelopes[0].inconclusive_cause().unwrap().as_str(),
        "replay-parity"
    );
}

#[trace("TC-522", "FR-127-AC-4")]
#[test]
fn cancelled_terminal_records_keep_requested_and_deadline_sources() {
    for source in [CancelCause::Requested, CancelCause::Deadline] {
        let stop = fsl_foundation::stop_record::StopRecord {
            cause: source.into(),
            setting: (source == CancelCause::Deadline)
                .then_some(fsl_foundation::stop_record::DEADLINE_SETTING),
            bound: None,
            needed: None,
            location: None,
            call_stack: Vec::new(),
            position: None,
            steps: None,
        };
        let value = TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(stop.clone()),
        });
        let input = BackendProviderSource {
            backend_identity: "model-provider".to_owned(),
            items: vec![TerminalRecord::from_value(RequestIndex::new(0), value)],
        };
        let envelopes = read_backend_provider_envelope(&input, ReplayLimits::default()).unwrap();
        assert_eq!(envelopes.len(), 1);
        assert_eq!(envelopes[0].category(), Category::Incomplete);
        assert!(matches!(
            envelopes[0].record().value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop: retained })
                if retained.as_ref() == &stop
        ));
        assert_eq!(
            IncompleteCause::Stopped {
                stop: Box::new(stop)
            }
            .as_str(),
            "stopped"
        );
    }
}

/// FR-285-AC-1 (TC-769 step 1): a `refuted` terminal record reports
/// its category as the one `Category::Violation`, which the exit
/// function maps to 10; no FR-331 value is undefined.
#[trace("TC-769", "FR-285-AC-1")]
#[test]
fn tc_769_refuted_terminal_record_is_violation_exit_10() {
    let input = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Refuted,
    )]);
    let envelopes = read_backend_provider_envelope(&input, crate::ReplayLimits::default()).unwrap();
    assert_eq!(envelopes[0].category(), Category::Violation);
    assert_eq!(envelopes[0].category().exit_code(), 10);
    for value in [
        TerminalValue::Proved {
            basis: ProofBasis::Checks { success_checks: 1 },
            certification: Certification::Certified,
        },
        TerminalValue::Proved {
            basis: ProofBasis::Checks { success_checks: 0 },
            certification: Certification::Certified,
        },
        TerminalValue::Tested,
        TerminalValue::Refuted,
        TerminalValue::Declined {
            cause: ProofRefusalCause::Refused,
            code: DeclineCode::Fsl(Code::MissingDeclaration),
        },
        TerminalValue::Unsupported(UnavailabilityCause::SolverAbsent),
        TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(fsl_foundation::stop_record::StopRecord::search_limit(
                "test.stop",
                1,
                2,
            )),
        }),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency)),
        TerminalValue::Failed,
    ] {
        assert_ne!(value.category(), Category::Undefined, "{value:?}");
    }
}

/// FR-069-AC-4 (TC-178): an oversized encoding refuses before any item
/// is read, with no partial envelope returned.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn tc_178_refuses_an_oversized_envelope() {
    // B3: the bound check measures the source's own content -- there is
    // no `encoded_bytes` field a caller could understate -- so an
    // oversized source has to actually carry oversized content.
    let mut oversized = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Tested,
    )]);
    oversized.backend_identity = "x".repeat(DEFAULT_INPUT_BYTES + 1);
    let result = read_backend_provider_envelope(&oversized, crate::ReplayLimits::default());
    assert!(matches!(result, Err(ProofResultRefusal::BoundExceeded(_))));
}

#[cfg(test)]
fn refuted_source_with_region(authority: &str, identity: String) -> BackendProviderSource {
    let source_ref = RawSourceRef::new(authority, identity).unwrap();
    let region = SourceRegion::new(source_ref, 0, 1).unwrap();
    let replay = ReplayResult::Witness(crate::WitnessArmResult::settle_range_violation(
        None,
        vec![region],
    ));
    source(vec![TerminalRecord::new(
        RequestIndex::new(0),
        BackendId::new("kani-backend-1"),
        replay,
    )
    .unwrap()])
}

/// FR-069-AC-4 (TC-178): retained replay source identity bytes count at
/// the exact bound, one byte beyond it, and beyond the default 1 MiB.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn retained_replay_bytes_obey_exact_envelope_bound() {
    let at_limit = refuted_source_with_region("registry", "source".to_owned());
    let expected = at_limit.backend_identity.len()
        + std::mem::size_of::<RequestIndex>()
        + std::mem::size_of::<TerminalValue>()
        + "kani-backend-1".len()
        + "registry".len()
        + "source".len();
    let limits = ReplayLimits::default().with_input_bytes(expected as u64);
    assert_eq!(
        read_backend_provider_envelope(&at_limit, limits)
            .unwrap()
            .len(),
        1
    );

    let over_limit = refuted_source_with_region("registry", "source!".to_owned());
    assert_eq!(
        read_backend_provider_envelope(&over_limit, limits).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: expected as u64,
            actual: (expected + 1) as u128,
        })
    );

    let huge_identity = refuted_source_with_region("registry", "x".repeat(DEFAULT_INPUT_BYTES + 1));
    assert!(matches!(
        read_backend_provider_envelope(&huge_identity, ReplayLimits::default()),
        Err(ProofResultRefusal::BoundExceeded(_))
    ));
}

/// A reproduced witness's nested value path remains part of the proof
/// envelope after the replay result is retained in a refuted record.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn retained_witness_path_cannot_bypass_envelope_bound() {
    use filament_exact::Value;
    use filament_semantic_value::provenance::OccurrenceKey;
    use filament_semantic_value::value_path::{RuntimeValuePath, ValuePathStep, ValuePathSubject};

    let occurrence = OccurrenceKey::new(
        crate::test_support::fixture_node(7),
        crate::test_support::fixture_origin("expression", 0),
    );
    let record = crate::SeparatingWitnessRecord {
        quantifier: Some(occurrence.clone()),
        deciding_comparison: None,
        operands: None,
        decision_path: None,
        deciding_element: crate::DecidingElement::Value(Value::Boolean(false)),
        index: Some(0),
        value_path: RuntimeValuePath {
            observation: filament_semantic_value::value_path::ObservationIdentity {
                authority: "source".to_owned(),
                identity: "item".to_owned(),
            },
            subject: ValuePathSubject::Built(occurrence),
            steps: vec![ValuePathStep::Member("x".repeat(DEFAULT_INPUT_BYTES + 1))],
        },
        trace_position: None,
    };
    let violation = ReplayResultVerdict::from_category(Category::Violation);
    let replay = ReplayResult::Witness(crate::WitnessArmResult::settle(
        violation,
        violation,
        Category::Violation,
        Some(crate::EvaluatedValue::Boolean(false)),
        crate::WitnessCheck::Agrees(Some(Box::new(record))),
        Vec::new(),
    ));
    let provider = source(vec![TerminalRecord::new(
        RequestIndex::new(0),
        BackendId::new("kani-backend-1"),
        replay,
    )
    .unwrap()]);
    assert!(matches!(
        read_backend_provider_envelope(&provider, ReplayLimits::default()),
        Err(ProofResultRefusal::BoundExceeded(_))
    ));
}

/// A range-violation witness retains its optional incomplete record;
/// the mathematical integer charge remains bounded by the proof reader.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn retained_replay_stop_frames_cannot_bypass_envelope_bound() {
    let replay = ReplayResult::Witness(
        crate::WitnessArmResult::settle_range_violation(None, Vec::new())
            .with_stop(stop_with_frame(99)),
    );
    let provider = source(vec![TerminalRecord::new(
        RequestIndex::new(0),
        BackendId::new("kani-backend-1"),
        replay,
    )
    .unwrap()]);
    let base = provider.backend_identity.len()
        + std::mem::size_of::<RequestIndex>()
        + std::mem::size_of::<TerminalValue>()
        + "kani-backend-1".len();
    let limits = ReplayLimits::default().with_input_bytes((base + 1) as u64);
    assert_eq!(
        read_backend_provider_envelope(&provider, limits).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: (base + 1) as u64,
            // The 99-byte call-frame callee is counted in full.
            actual: (base + 99) as u128,
        })
    );

    let mut huge_limit = provider.items[0]
        .replay_result()
        .unwrap()
        .stop()
        .unwrap()
        .clone();
    huge_limit.call_stack[0].callee = "f".repeat(DEFAULT_INPUT_BYTES);
    let huge_replay = ReplayResult::Witness(
        crate::WitnessArmResult::settle_range_violation(None, Vec::new()).with_stop(huge_limit),
    );
    let huge_source = source(vec![TerminalRecord::new(
        RequestIndex::new(0),
        BackendId::new("kani-backend-1"),
        huge_replay,
    )
    .unwrap()]);
    assert!(matches!(
        read_backend_provider_envelope(&huge_source, ReplayLimits::default()),
        Err(ProofResultRefusal::BoundExceeded(_))
    ));
}

/// Every variable-length member retained in a proof result increases
/// the structural byte count when its own encoded content grows.
#[trace("TC-178", "FR-069-AC-4")]
#[trace("TC-191", "FR-072-AC-5")]
#[test]
fn retained_field_growth_increases_measured_size() {
    use filament_exact::{Integer, Value};
    use filament_semantic_value::provenance::OccurrenceKey;
    use filament_semantic_value::value_path::{RuntimeValuePath, ValuePathStep, ValuePathSubject};

    fn replay_source(replay: ReplayResult) -> BackendProviderSource {
        source(vec![TerminalRecord::new(
            RequestIndex::new(0),
            BackendId::new("kani-backend-1"),
            replay,
        )
        .unwrap()])
    }

    fn witness_source(record: crate::SeparatingWitnessRecord) -> BackendProviderSource {
        let verdict = ReplayResultVerdict::from_category(Category::Violation);
        replay_source(ReplayResult::Witness(crate::WitnessArmResult::settle(
            verdict,
            verdict,
            Category::Violation,
            Some(crate::EvaluatedValue::Boolean(false)),
            crate::WitnessCheck::Agrees(Some(Box::new(record))),
            Vec::new(),
        )))
    }

    fn base_witness() -> crate::SeparatingWitnessRecord {
        let quantifier = OccurrenceKey::new(
            crate::test_support::fixture_node(7),
            crate::test_support::fixture_origin("q", 0),
        );
        crate::SeparatingWitnessRecord {
            quantifier: Some(quantifier.clone()),
            deciding_comparison: None,
            operands: None,
            decision_path: None,
            deciding_element: crate::DecidingElement::Value(Value::Integer(Integer::from(1_u64))),
            index: Some(0),
            value_path: RuntimeValuePath {
                observation: filament_semantic_value::value_path::ObservationIdentity {
                    authority: "a".to_owned(),
                    identity: "i".to_owned(),
                },
                subject: ValuePathSubject::Built(quantifier),
                steps: vec![ValuePathStep::Member("m".to_owned())],
            },
            trace_position: Some(crate::TracePosition::new("t".to_owned())),
        }
    }

    let base_source = || {
        replay_source(ReplayResult::Witness(
            crate::WitnessArmResult::settle_range_violation(None, Vec::new()),
        ))
    };
    let base = base_source();
    let mut cases: Vec<(&str, u128, u128)> = Vec::new();
    fn replay_size(replay: &ReplayResult) -> u128 {
        u128::try_from(crate::result::measured_encoded_bytes(replay))
            .expect("a retained usize byte count fits u128")
    }
    let mut check = |name, before: &BackendProviderSource, after: &BackendProviderSource| {
        cases.push((
            name,
            measured_encoded_bytes(before, ReplayLimits::default()).expect("borrowed measurement"),
            measured_encoded_bytes(after, ReplayLimits::default()).expect("borrowed measurement"),
        ));
    };

    let mut grown = base_source();
    grown.backend_identity.push('x');
    check("provider identity String", &base, &grown);
    let mut grown = base_source();
    grown.items.push(TerminalRecord::tested(
        RequestIndex::new(1),
        BackendId::new("kani-backend-1"),
    ));
    check("terminal records Vec", &base, &grown);
    let mut grown = base_source();
    grown.items[0].backend = Some(BackendId::new("kani-backend-1x"));
    check("record backend String", &base, &grown);

    let bare = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Refuted,
    )]);
    check("retained ReplayResult", &bare, &base);

    let refusal_cause = || DisagreementCause::Witness {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Violation),
        given: None,
        derived: None,
        failure: crate::WitnessFailure::Separation {
            step: fsl_foundation::witness::SeparationStep::Body,
            reason: crate::SeparationReason::Refused(crate::SeparationRefusal {
                code: "code".to_owned(),
                cause: "x".to_owned(),
                fields: std::collections::BTreeMap::new(),
            }),
        },
    };
    let short_cause = refusal_cause();
    let mut longer_cause = refusal_cause();
    if let DisagreementCause::Witness {
        failure:
            crate::WitnessFailure::Separation {
                reason: crate::SeparationReason::Refused(crate::SeparationRefusal { cause, .. }),
                ..
            },
        ..
    } = &mut longer_cause
    {
        cause.push('x');
    }
    let cause_source = |cause| {
        source(vec![TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(cause)),
        )])
    };
    check(
        "terminal cause String",
        &cause_source(short_cause),
        &cause_source(longer_cause),
    );

    let short_region = refuted_source_with_region("r", "i".to_owned());
    let long_region = refuted_source_with_region("r", "ii".to_owned());
    check("replay source identity String", &short_region, &long_region);
    check(
        "replay source authority String",
        &short_region,
        &refuted_source_with_region("rr", "i".to_owned()),
    );
    check("resolved regions Vec", &base, &short_region);

    check(
        "nested witness record",
        &base,
        &witness_source(base_witness()),
    );
    type WitnessEdit = (&'static str, fn(&mut crate::SeparatingWitnessRecord));
    let witness_edits: &[WitnessEdit] = &[
        ("quantifier role String", |record| {
            record.quantifier = Some(OccurrenceKey::new(
                crate::test_support::fixture_node(7),
                crate::test_support::fixture_origin("qq", 0),
            ));
        }),
        ("deciding Integer", |record| {
            record.deciding_element =
                crate::DecidingElement::Value(Value::Integer(Integer::from(10_u64)));
        }),
        ("observation authority String", |record| {
            record.value_path.observation.authority.push('x');
        }),
        ("observation identity String", |record| {
            record.value_path.observation.identity.push('x');
        }),
        ("subject role String", |record| {
            record.value_path.subject = ValuePathSubject::Built(OccurrenceKey::new(
                crate::test_support::fixture_node(7),
                crate::test_support::fixture_origin("qq", 0),
            ));
        }),
        ("value path Vec", |record| {
            record.value_path.steps.push(ValuePathStep::OptionValue);
        }),
        ("value path member String", |record| {
            record.value_path.steps[0] = ValuePathStep::Member("mm".to_owned());
        }),
        ("trace position String", |record| {
            record.trace_position = Some(crate::TracePosition::new("tt".to_owned()));
        }),
    ];
    for (name, edit) in witness_edits {
        let mut grown = base_witness();
        edit(&mut grown);
        check(
            name,
            &witness_source(base_witness()),
            &witness_source(grown),
        );
    }

    let region = SourceRegion::new(RawSourceRef::new("a", "i").unwrap(), 0, 1).unwrap();
    let input =
        |regions| ReplayResult::Input(crate::InputArmResult::settle_range_violation(None, regions));
    cases.push((
        "input resolved regions Vec",
        replay_size(&input(Vec::new())),
        replay_size(&input(vec![region])),
    ));

    let disagreeing = |cause: &str, is_witness: bool| {
        let verdict = ReplayResultVerdict::from_category(Category::Violation);
        let disagreement = crate::WitnessCheck::Disagrees {
            given: None,
            derived: None,
            failure: crate::WitnessFailure::Separation {
                step: fsl_foundation::witness::SeparationStep::Body,
                reason: crate::SeparationReason::Refused(crate::SeparationRefusal {
                    code: "code".to_owned(),
                    cause: cause.to_owned(),
                    fields: std::collections::BTreeMap::new(),
                }),
            },
        };
        if is_witness {
            ReplayResult::Witness(crate::WitnessArmResult::settle(
                verdict,
                verdict,
                Category::Violation,
                Some(crate::EvaluatedValue::Boolean(false)),
                disagreement,
                Vec::new(),
            ))
        } else {
            ReplayResult::Input(crate::InputArmResult::settle(
                verdict,
                verdict,
                Category::Violation,
                Some(crate::EvaluatedValue::Boolean(false)),
                disagreement,
                Vec::new(),
            ))
        }
    };
    for (name, is_witness) in [
        ("witness disagreement String", true),
        ("input disagreement String", false),
    ] {
        cases.push((
            name,
            replay_size(&disagreeing("x", is_witness)),
            replay_size(&disagreeing("xx", is_witness)),
        ));
    }

    for (name, is_witness) in [
        ("witness limit Integer", true),
        ("input limit Integer", false),
    ] {
        let replay = |digits: &str| {
            let limit = stop_with_frame(digits.len());
            if is_witness {
                ReplayResult::Witness(
                    crate::WitnessArmResult::settle_range_violation(None, Vec::new())
                        .with_stop(limit),
                )
            } else {
                ReplayResult::Input(
                    crate::InputArmResult::settle_range_violation(None, Vec::new())
                        .with_stop(limit),
                )
            }
        };
        cases.push((name, replay_size(&replay("9")), replay_size(&replay("99"))));
    }

    for (name, before, after) in cases {
        assert!(after > before, "{name}: {before} -> {after}");
    }
}

/// FR-069-AC-1 (TC-177): a `Declined` with a STD-001 code, even an
/// unregistered one, builds, compares by the code, and is distinct from a
/// FSL catalog code of the same cause: no code is remapped across
/// registries.
#[trace("TC-177", "FR-069-AC-1")]
#[test]
fn a_declined_value_carries_a_std001_code_without_remapping_it() {
    let parsed = Std001Code::new("kani_corpus_identity_collision").unwrap();
    assert!(!parsed.is_registered());

    let std001 = TerminalValue::Declined {
        cause: ProofRefusalCause::Refused,
        code: DeclineCode::Std001(parsed),
    };
    let same = TerminalValue::Declined {
        cause: ProofRefusalCause::Refused,
        code: DeclineCode::Std001(std001_code!("kani_corpus_identity_collision")),
    };
    let fsl = TerminalValue::Declined {
        cause: ProofRefusalCause::Refused,
        code: DeclineCode::Fsl(Code::MissingDeclaration),
    };
    let TerminalValue::Declined { cause, code } = &std001 else {
        panic!("STD-001 fixture is declined");
    };
    let TerminalValue::Declined {
        cause: same_cause,
        code: same_code,
    } = same
    else {
        panic!("the equal-code fixture is declined");
    };
    let TerminalValue::Declined {
        cause: fsl_cause,
        code: fsl_code,
    } = fsl
    else {
        panic!("the FSL-code fixture is declined");
    };
    assert_eq!(*cause, same_cause);
    assert_eq!(*code, same_code);
    assert_eq!(*cause, fsl_cause);
    assert_ne!(*code, fsl_code);
    assert_eq!(std001.category(), Category::Refusal);
    let record = TerminalRecord::from_value(RequestIndex::new(3), std001);
    assert!(matches!(
        record.value(),
        TerminalValue::Declined {
            cause: ProofRefusalCause::Refused,
            code: DeclineCode::Std001(retained),
        } if *retained == parsed
    ));
}

/// FR-069-AC-4 (TC-178): an oversized replay-parity cause refuses even
/// though the record's own fixed size is small -- the bound counts the
/// cause's failure strings.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn tc_178_refuses_an_oversized_replay_parity_cause() {
    use crate::result::{SeparationReason, SeparationRefusal, WitnessFailure};
    use fsl_foundation::witness::SeparationStep;
    use std::collections::BTreeMap;

    let cause = DisagreementCause::Witness {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Violation),
        given: None,
        derived: None,
        failure: WitnessFailure::Separation {
            step: SeparationStep::Body,
            reason: SeparationReason::Refused(SeparationRefusal {
                code: "invalid_runtime_input".to_owned(),
                cause: "x".repeat(DEFAULT_INPUT_BYTES + 1),
                fields: BTreeMap::new(),
            }),
        },
    };
    let oversized = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(cause)),
    )]);
    assert!(matches!(
        read_backend_provider_envelope(&oversized, crate::ReplayLimits::default()),
        Err(ProofResultRefusal::BoundExceeded(_))
    ));
}

/// `to_source` on an empty slice returns [`EnvelopeSourceRefusal::Empty`] instead of
/// panicking: there is no envelope to take the `backend` from.
#[test]
fn to_source_refuses_an_empty_envelope_set() {
    assert_eq!(
        ProofResultEnvelope::<std::convert::Infallible>::to_source(&[]).unwrap_err(),
        EnvelopeSourceRefusal::Empty
    );
}

#[test]
fn to_source_refuses_envelopes_from_distinct_source_documents() {
    let source_a = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Refuted,
    )]);
    let source_b = source(vec![TerminalRecord::from_value(
        RequestIndex::new(1),
        TerminalValue::Tested,
    )]);
    let a = read_backend_provider_envelope(&source_a, crate::ReplayLimits::default()).unwrap();
    let b = read_backend_provider_envelope(&source_b, crate::ReplayLimits::default()).unwrap();
    let mut mixed = a;
    mixed.extend(b);
    assert!(matches!(
        ProofResultEnvelope::to_source(&mixed),
        Err(EnvelopeSourceRefusal::MixedSources)
    ));
}

#[test]
fn partial_value_bounds_serialize_positive_infinity_and_exploration() {
    let json = serde_json::json!({
        "lower": crate::test_support::fixture_exact(1),
        "upper": ExactBound::Infinity,
        "exploration": BoundsExploration::Partial,
    });
    assert_eq!(json["upper"], "infinity");
    assert_eq!(json["exploration"], "partial");
}

#[trace("FR-1042-AC-11", "FR-125-AC-9", "FR-267-AC-32")]
#[test]
fn exact_entry_bindings_use_the_actual_typed_reference_wire_form() {
    let reference = |identity| {
        crate::test_support::fixture_object_reference(
            crate::test_support::fixture_universe(1),
            crate::test_support::fixture_effective(2),
            identity,
        )
    };
    let mut entry = ExactEntry {
        initial: 0,
        binding: Some(reference("m")),
        instance: Some(reference("é")),
        value: ExactOrBounds::Bounds {
            lower: crate::test_support::fixture_exact(1),
            upper: ExactBound::Infinity,
        },
        extremum: Some(Extremum::Min),
    };
    let written = serde_json::to_value(&entry).unwrap();
    assert_eq!(written["binding"]["identity"], "6d");
    assert_eq!(written["instance"]["identity"], "c3a9");
    for member in ["binding", "instance"] {
        assert_eq!(written[member]["type"], "reference");
        assert!(!written[member]["universe"].is_null());
        assert!(!written[member]["object_type"].is_null());
    }
    entry.binding = None;
    entry.instance = None;
    let unbound = serde_json::to_value(&entry).unwrap();
    assert!(unbound["binding"].is_null());
    assert!(unbound["instance"].is_null());
}

/// FR-1052-AC-17, FR-1052-AC-19, FR-1069-AC-2: the one definition of the
/// certification default, over lock selections and over the selected flag.
#[test]
#[trace("TC-3240", "FR-1052-AC-17", "FR-1052-AC-19", "FR-1069-AC-2")]
fn profile_default_respects_explicit_overrides_and_exact_lock_identity() {
    use filament_contract_model::{CheckedArtifactRef, CheckedSelection, CheckedSelectionRole};

    let selected = CheckedSelection {
        role: CheckedSelectionRole::AssuranceProfile,
        definition: CheckedArtifactRef {
            authority: "agent-ix".into(),
            identity: "filament.assurance.certified/v1".into(),
        },
    };
    let other_authority = CheckedSelection {
        definition: CheckedArtifactRef {
            authority: "other".into(),
            identity: "filament.assurance.certified/v1".into(),
        },
        ..selected.clone()
    };
    let other_identity = CheckedSelection {
        definition: CheckedArtifactRef {
            authority: "agent-ix".into(),
            identity: "filament.assurance.other/v1".into(),
        },
        ..selected.clone()
    };

    assert_eq!(
        CertificationPolicy::for_assurance_selections(None, std::slice::from_ref(&selected)),
        CertificationPolicy::RequireCertified
    );
    assert_eq!(
        CertificationPolicy::for_assurance_selections(
            Some(CertificationPolicy::AdmitAny),
            std::slice::from_ref(&selected)
        ),
        CertificationPolicy::AdmitAny
    );
    assert_eq!(
        CertificationPolicy::for_assurance_selections(
            Some(CertificationPolicy::RequireCertified),
            std::slice::from_ref(&selected)
        ),
        CertificationPolicy::RequireCertified
    );
    for non_profile in [&other_authority, &other_identity] {
        assert_eq!(
            CertificationPolicy::for_assurance_selections(None, std::slice::from_ref(non_profile)),
            CertificationPolicy::AdmitAny
        );
    }
    assert_eq!(
        CertificationPolicy::for_assurance_selections(None, &[]),
        CertificationPolicy::AdmitAny
    );
    for requested in [
        None,
        Some(CertificationPolicy::AdmitAny),
        Some(CertificationPolicy::RequireCertified),
    ] {
        for flag in [false, true] {
            let by_selection = CertificationPolicy::for_assurance_selections(
                requested,
                if flag {
                    std::slice::from_ref(&selected)
                } else {
                    &[]
                },
            );
            assert_eq!(
                CertificationPolicy::for_profile_selected(requested, flag),
                by_selection
            );
        }
    }
}

/// A stop record whose call stack holds one frame of `bytes` bytes, the
/// retained text a replay result's measured size counts.
#[cfg(test)]
fn stop_with_frame(bytes: usize) -> fsl_foundation::stop_record::StopRecord {
    fsl_foundation::stop_record::StopRecord {
        cause: fsl_foundation::stop_record::StopCause::SearchLimit,
        setting: Some("exact_prob.max_state_edge_visits"),
        bound: Some(1),
        needed: None,
        location: None,
        call_stack: vec![fsl_foundation::stop_record::CallFrame {
            callee: "f".repeat(bytes),
            location: None,
        }],
        position: None,
        steps: None,
    }
}
