// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-773: native settlement and observational readback have distinct owners.
//! The facade preserves native replay results without admitting supplied ones.

use filament_semantic_value::catalog::{Category, InternalFault};
use fsl_foundation::BackendId;
use fsl_replay::{
    read_backend_provider_envelope, BackendProviderSource, CallSiteRefusal, DeclineCode,
    EvaluatedValue, InconclusiveCause, InputArmResult, ProofRefusalCause, ReplayRefusal,
    ReplayResult, ReplayResultVerdict, ReportedInconclusiveCause, RequestIndex, TerminalRecord,
    TerminalValue, WitnessArmResult, WitnessCheck,
};
use ix_trace_rs::trace;

#[test]
#[trace("FR-529-AC-12", "FSpec-FR-492-AC-8")]
fn facade_caps_byte_read_proof_without_copying_its_source() {
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use fsl_replay::{Certification, OutcomeItem, ProofBasis};
    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 100_000,
        output_bytes: 100_000,
    });
    let record = TerminalRecord::proved(RequestIndex::new(23), BackendId::new("core"), 4);
    let capped = record.cap_certification_from_bytes();
    assert_eq!(capped.value().category(), Category::Success);
    let Some((ProofBasis::Checks { success_checks: 4 }, Certification::Uncertified)) =
        capped.value().proof_view()
    else {
        panic!("the public byte-read cap retains the same proved basis");
    };
    assert!(matches!(
        capped.value(),
        TerminalValue::Proved {
            basis: ProofBasis::Checks { success_checks: 4 },
            certification: Certification::Uncertified,
        }
    ));
    assert_eq!(capped.request_index(), RequestIndex::new(23));
    assert_eq!(capped.backend().map(BackendId::as_str), Some("core"));
    let wire = OutcomeItem::wire_from_terminal_using(&capped, &mut owner).unwrap();
    assert_eq!(wire["result"], "proved");
    assert_eq!(wire["certification"], "uncertified");
}

fn violating_replay() -> ReplayResult {
    ReplayResult::Witness(WitnessArmResult::settle_range_violation(
        None,
        Vec::new(),
        fsl_replay::spine::default_accounting(0),
    ))
}

fn assert_range_violation_replay(actual: Option<&ReplayResult>, charges: fsl_replay::ScalarLimits) {
    let Some(ReplayResult::Witness(actual)) = actual else {
        panic!("the original range-violation witness must be retained");
    };
    assert_eq!(
        actual.settlement(),
        fsl_replay::WitnessSettlement::ReproducedWithEvaluatedWitness
    );
    assert_eq!(actual.category(), Category::Violation);
    assert_eq!(actual.value(), None);
    assert!(actual.record().is_none());
    assert!(actual.disagreement().is_none());
    assert!(actual.resolved_regions().is_empty());
    assert_eq!(actual.charges(), charges);
    assert!(actual.limit().is_none());
    assert!(actual.pre_call_limit().is_none());
    assert!(actual.function_parameter_paths().is_empty());
}

fn native_refutation(index: RequestIndex, backend: BackendId) -> TerminalRecord {
    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function p using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
    let mut wire = crate::input_replay_fixture::request_with_value(
        SOURCE,
        "p",
        fsl_replay::WitnessValue::Integer(7),
    );
    wire.backend = backend.as_str().to_owned();
    crate::input_replay_fixture::settle_plugin_request(
        wire,
        index,
        backend,
        fsl_replay::ReplayLimits::default(),
    )
}

#[trace("TC-773", "FR-289-AC-3", "FR-289-AC-4")]
#[test]
fn native_refuted_record_requires_the_original_request_and_backend_evidence() {
    let record = native_refutation(RequestIndex::new(7), BackendId::new("replay-backend"));
    assert!(matches!(record.value(), TerminalValue::Refuted));
    let Some(ReplayResult::Input(original)) = record.replay_result() else {
        panic!("the independently reproduced input must be retained");
    };
    let charges = original.charges();
    let source = BackendProviderSource {
        backend_identity: "replay-backend".to_owned(),
        items: vec![record],
    };
    let first =
        read_backend_provider_envelope(&source, fsl_replay::ReplayLimits::default()).unwrap();
    let serialized = fsl_replay::ProofResultEnvelope::to_source(&first).unwrap();
    let second =
        read_backend_provider_envelope(serialized, fsl_replay::ReplayLimits::default()).unwrap();
    for envelope in [&first[0], &second[0]] {
        assert_eq!(envelope.backend().as_str(), "replay-backend");
        assert_eq!(envelope.record().request_index(), RequestIndex::new(7));
        assert!(matches!(envelope.record().value(), TerminalValue::Refuted));
        let Some(ReplayResult::Input(actual)) = envelope.record().replay_result() else {
            panic!("readback must retain the original native input replay");
        };
        assert_eq!(
            actual.settlement(),
            fsl_replay::InputSettlement::ReproducedWithoutWitness
        );
        assert_eq!(actual.category(), Category::Violation);
        assert_eq!(actual.value(), Some(EvaluatedValue::Boolean(false)));
        assert_eq!(actual.charges(), charges);
        assert!(actual.disagreement().is_none());
        assert!(actual.limit().is_none());
        assert!(actual.pre_call_limit().is_none());
    }
}

/// Supplied witness observations retain their exact readback data without
/// becoming a native terminal record.
#[trace("TC-773", "FR-072-AC-2")]
#[test]
fn supplied_witness_observations_retain_their_readback_evidence() {
    use fsl_replay_base::proof_result::{
        BackendProviderSource, ProofResultEnvelope, TerminalRecord,
    };
    let replay = violating_replay();
    let charges = replay.charges();
    let record = TerminalRecord::new(
        RequestIndex::new(7),
        BackendId::new("replay-backend"),
        replay,
    )
    .unwrap();
    let source = BackendProviderSource {
        backend_identity: "replay-backend".to_owned(),
        items: vec![record],
    };
    let first =
        read_backend_provider_envelope(&source, fsl_replay::ReplayLimits::default()).unwrap();
    assert!(matches!(first[0].record().value(), TerminalValue::Refuted));
    assert_eq!(first[0].backend().as_str(), "replay-backend");
    assert_eq!(
        first[0].record().backend().unwrap().as_str(),
        "replay-backend"
    );
    assert_range_violation_replay(first[0].record().replay_result(), charges);

    let serialized = ProofResultEnvelope::to_source(&first).unwrap();
    let second =
        read_backend_provider_envelope(serialized, fsl_replay::ReplayLimits::default()).unwrap();
    assert!(matches!(second[0].record().value(), TerminalValue::Refuted));
    assert_eq!(second[0].backend().as_str(), "replay-backend");
    assert_range_violation_replay(second[0].record().replay_result(), charges);
}

/// The observational constructor rejects a non-violation witness result.
#[trace("TC-773", "FR-072-AC-2")]
#[test]
fn non_violating_replay_is_refused() {
    use fsl_replay_base::proof_result::TerminalRecord;
    let replay = ReplayResult::Witness(WitnessArmResult::settle(
        fsl_replay::ReplayResultVerdict::from_category(Category::Success),
        fsl_replay::ReplayResultVerdict::from_category(Category::Success),
        Category::Success,
        Some(EvaluatedValue::Boolean(true)),
        fsl_replay::WitnessCheck::Agrees(None),
        Vec::new(),
        fsl_replay::spine::default_accounting(0),
    ));

    assert_eq!(
        TerminalRecord::new(
            RequestIndex::new(9),
            BackendId::new("replay-backend"),
            replay,
        )
        .unwrap_err(),
        fsl_replay::TerminalRecordRefusal::ReplayDidNotRefute(Category::Success)
    );
}

/// A violation category cannot change an observational parity disagreement.
#[trace("TC-773", "FR-072-AC-2")]
#[test]
fn inconclusive_witness_replay_cannot_refute() {
    use fsl_replay_base::proof_result::TerminalRecord;
    let violation = ReplayResultVerdict::from_category(Category::Violation);
    let success = ReplayResultVerdict::from_category(Category::Success);
    for (replayed, value) in [
        (success, Some(EvaluatedValue::Boolean(false))),
        (violation, None),
    ] {
        let replay = ReplayResult::Witness(WitnessArmResult::settle(
            violation,
            replayed,
            Category::Violation,
            value,
            WitnessCheck::Agrees(None),
            Vec::new(),
            fsl_replay::spine::default_accounting(0),
        ));
        assert_eq!(
            TerminalRecord::new(RequestIndex::new(0), BackendId::new("backend"), replay)
                .unwrap_err(),
            fsl_replay::TerminalRecordRefusal::ReplayDidNotRefute(Category::Inconclusive)
        );
    }
}

/// The witness-observation constructor cannot accept an input-arm result.
#[trace("TC-773", "FR-072-AC-2")]
#[test]
fn violating_input_arm_cannot_refute() {
    use fsl_replay_base::proof_result::TerminalRecord;
    let violation = ReplayResultVerdict::from_category(Category::Violation);
    let replay = ReplayResult::Input(InputArmResult::settle(
        violation,
        violation,
        Category::Violation,
        Some(EvaluatedValue::Boolean(false)),
        WitnessCheck::Agrees(None),
        Vec::new(),
        fsl_replay::spine::default_accounting(0),
    ));
    assert_eq!(
        TerminalRecord::new(RequestIndex::new(0), BackendId::new("backend"), replay).unwrap_err(),
        fsl_replay::TerminalRecordRefusal::ReplayLacksWitness
    );
}

/// FR-289-AC-3 / TC-773: a provider envelope cannot claim a record
/// produced by a different backend.
#[trace("TC-773", "FR-289-AC-3")]
#[test]
fn record_backend_must_match_provider_identity() {
    let record = native_refutation(RequestIndex::new(4), BackendId::new("record-backend"));
    let source = BackendProviderSource {
        backend_identity: "manifest-backend".to_owned(),
        items: vec![record],
    };
    let result = read_backend_provider_envelope(&source, fsl_replay::ReplayLimits::default());
    assert!(matches!(
        result,
        Err(fsl_replay::ProofResultRefusal::BackendIdentityMismatch { .. })
    ));
}

/// TC-177 / FR-069-AC-1: public constructors for non-refuted values remain
/// available to an external facade client.
#[trace("TC-177", "FR-069-AC-1")]
#[test]
fn non_refuted_records_are_constructible_through_the_facade() {
    let backend = BackendId::new("provider-backend");
    let records = vec![
        TerminalRecord::declined(
            RequestIndex::new(0),
            backend.clone(),
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(fsl_replay::Code::MissingDeclaration),
        ),
        TerminalRecord::inconclusive(
            RequestIndex::new(1),
            backend.clone(),
            InconclusiveCause::ReplayRefused(fsl_replay::Code::StaleDependency),
        ),
        TerminalRecord::proved(RequestIndex::new(2), backend.clone(), 1),
        TerminalRecord::failed(RequestIndex::new(3), backend.clone()),
    ];
    let source = BackendProviderSource {
        backend_identity: backend.as_str().to_owned(),
        items: records,
    };
    let envelopes =
        read_backend_provider_envelope(&source, fsl_replay::ReplayLimits::default()).unwrap();
    assert_eq!(envelopes[0].record().value().category(), Category::Refusal);
    assert_eq!(
        envelopes[1].record().value().category(),
        Category::Inconclusive
    );
    assert!(matches!(
        envelopes[2].record().value().native_value(),
        TerminalValue::Proved {
            basis: fsl_replay::ProofBasis::Checks { success_checks: 1 },
            certification: fsl_replay::Certification::Certified,
        }
    ));
    assert!(matches!(
        envelopes[3].record().value().native_value(),
        TerminalValue::Failed
    ));
}

/// FR-127-AC-2 / AC-9: the certificate rejection labels and typed query/proof-step loci
/// remain constructible and observable through the public facade.
#[trace("TC-522", "FR-127-AC-2", "FR-127-AC-9")]
#[test]
fn certificate_rejection_vocabulary_is_constructible_through_the_public_facade() {
    use fsl_replay::{CertificateLocus, CertificateRule, QueryPart};

    let backend = BackendId::new("certificate-provider");
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 100,
            output_bytes: 10_000,
        },
    );
    let values = [
        InconclusiveCause::CertificateRejected {
            rule: CertificateRule::QueryMismatch,
            at: fsl_replay::SharedCertificateLocus::try_new(
                CertificateLocus::Query {
                    part: QueryPart::Unrolling,
                },
                &mut owner,
            )
            .expect("the fixture owner admits the locus"),
        },
        InconclusiveCause::CertificateRejected {
            rule: CertificateRule::ProofStepInvalid,
            at: fsl_replay::SharedCertificateLocus::try_new(
                CertificateLocus::ProofStep {
                    part: QueryPart::Step { row: None },
                    index: u64::MAX,
                },
                &mut owner,
            )
            .expect("the fixture owner admits the locus"),
        },
    ];
    let expected_count = values.len();
    let source = BackendProviderSource {
        backend_identity: backend.as_str().to_owned(),
        items: values
            .into_iter()
            .enumerate()
            .map(|(index, cause)| {
                TerminalRecord::inconclusive(RequestIndex::new(index), backend.clone(), cause)
            })
            .collect(),
    };
    let read =
        read_backend_provider_envelope(&source, fsl_replay::ReplayLimits::default()).unwrap();
    assert_eq!(read.len(), expected_count);
    for (index, envelope) in read.iter().enumerate() {
        assert_eq!(envelope.category(), Category::Inconclusive);
        match (index, envelope.record().value().native_value()) {
            (
                0,
                TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }),
            ) => {
                assert_eq!(*rule, CertificateRule::QueryMismatch);
                assert!(matches!(
                    at.as_locus(),
                    CertificateLocus::Query {
                        part: QueryPart::Unrolling
                    }
                ));
            }
            (
                1,
                TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }),
            ) => {
                assert_eq!(*rule, CertificateRule::ProofStepInvalid);
                assert!(matches!(at.as_locus(), CertificateLocus::ProofStep {
                    part: QueryPart::Step { row: None }, index
                } if *index == u64::MAX));
            }
            other => panic!("unexpected certificate rejection record {other:?}"),
        }
        assert!(matches!(
            envelope.inconclusive_cause(),
            Some(ReportedInconclusiveCause::Cause(_))
        ));
    }
}

/// FR-121-AC-16: an `InternalFault` built through `filament_semantic_value::catalog::InternalFault`
/// is a `ReplayRefusal::Fault`, and `TerminalValue::from(&ReplayRefusal)`
/// settles it `Failed` (an internal failure), never `Inconclusive`.
#[trace("TC-516", "FR-121-AC-16")]
#[test]
fn a_replay_fault_built_through_the_facade_settles_failed() {
    let fault = InternalFault::new("terminal-map", "kind-total");
    assert_eq!(fault.category(), Category::InternalFailure);
    let settled = TerminalValue::from(&ReplayRefusal::Fault(fault));
    assert!(matches!(settled.native_value(), TerminalValue::Failed));
    assert_eq!(settled.category(), Category::InternalFailure);
}

/// FR-121-AC-17: a `CallSiteRefusal::Fault` built through the facade settles
/// `Failed` by `TerminalValue::from(&CallSiteRefusal)`, never `Declined`.
#[trace("TC-516", "FR-121-AC-17")]
#[test]
fn a_call_site_fault_built_through_the_facade_settles_failed() {
    let fault = CallSiteRefusal::Fault(InternalFault::new("call-site", "function-node"));
    let settled = TerminalValue::from(&fault);
    assert!(matches!(settled.native_value(), TerminalValue::Failed));
    assert_eq!(settled.category(), Category::InternalFailure);
}

/// FR-289-AC-10 / TC-773: a plugin proof is `proved`, `trusted`, names the
/// plugin and reads back through the envelope; the Kani check-count basis is
/// refused.
#[trace("TC-773", "FR-289-AC-10")]
#[test]
fn plugin_proof_is_trusted_and_names_the_plugin() {
    let record = TerminalRecord::from_plugin_proof(
        RequestIndex::new(1),
        BackendId::new("acme-prover"),
        fsl_replay::ProofBasis::Exhaustive,
    )
    .unwrap();
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Proved {
            basis: fsl_replay::ProofBasis::Exhaustive,
            certification: fsl_replay::Certification::Trusted,
        }
    ));
    let source = BackendProviderSource {
        backend_identity: "acme-prover".to_owned(),
        items: vec![record],
    };
    let envelopes =
        read_backend_provider_envelope(&source, fsl_replay::ReplayLimits::default()).unwrap();
    assert_eq!(envelopes[0].category(), Category::Success);
    assert_eq!(envelopes[0].backend().as_str(), "acme-prover");

    assert!(matches!(
        TerminalRecord::from_plugin_proof(
            RequestIndex::new(1),
            BackendId::new("acme-prover"),
            fsl_replay::ProofBasis::Checks { success_checks: 0 },
        ),
        Err(fsl_replay::PluginResultRefusal::CoreOnlyBasis)
    ));
    assert!(matches!(
        TerminalRecord::from_plugin_proof(
            RequestIndex::new(1),
            BackendId::new("acme-prover"),
            fsl_replay::ProofBasis::ClosedForm {
                analysis: fsl_replay::ClosedFormAnalysis::FixedPriorityRta
            },
        ),
        Err(fsl_replay::PluginResultRefusal::CoreOnlyBasis)
    ));
    assert!(matches!(
        TerminalRecord::from_plugin_proof(
            RequestIndex::new(1),
            BackendId::new("acme-prover"),
            fsl_replay::ProofBasis::Witness {
                sources: Vec::new()
            },
        ),
        Err(fsl_replay::PluginResultRefusal::CoreOnlyBasis)
    ));
}

/// FR-289-AC-11 / TC-773: a plugin result naming an FSL-only cause kind is
/// refused and its item settles `failed`; any other kind is not refused.
#[trace("TC-773", "FR-289-AC-11", "FR-289-AC-13")]
#[test]
fn plugin_result_claiming_a_fsl_only_cause_fails() {
    for (kind, cause) in [
        ("replay-parity", fsl_replay::FslOnlyCause::ReplayParity),
        ("replay-refused", fsl_replay::FslOnlyCause::ReplayRefused),
        (
            "kani_vacuous_proof",
            fsl_replay::FslOnlyCause::KaniVacuousProof,
        ),
    ] {
        let refusal = fsl_replay::read_plugin_cause_kind(kind).unwrap_err();
        assert_eq!(
            refusal,
            fsl_replay::PluginResultRefusal::FslOnlyCause(cause)
        );
        assert_eq!(cause.as_str(), kind);
        let record: TerminalRecord =
            refusal.record(RequestIndex::new(2), BackendId::new("acme-prover"));
        assert!(matches!(
            record.value().native_value(),
            TerminalValue::Failed
        ));
        assert_eq!(record.value().category(), Category::InternalFailure);
    }
    for cause in [
        InconclusiveCause::BoundReached { depth: 1 },
        InconclusiveCause::InductionNotClosed { depth: 1 },
        InconclusiveCause::UndecidedSuccessor,
        InconclusiveCause::NoInitialState,
        InconclusiveCause::NoInstance,
        InconclusiveCause::MatchUndetermined,
        InconclusiveCause::VacuousMatch,
        InconclusiveCause::MappingUndetermined,
        InconclusiveCause::SufficientTestFailed,
        InconclusiveCause::SolverInconclusive {
            trace: None,
            replay: None,
        },
    ] {
        assert_eq!(fsl_replay::read_plugin_cause_kind(cause.as_str()), Ok(()));
    }
    // The remaining `InconclusiveCause` kinds carry payloads built elsewhere;
    // their spellings are listed so every kind but the three is covered.
    // FR-331 spells the vacuity cause with an underscore on the plugin wire;
    // FSL's outcome-document spelling is no plugin cause and is not refused.
    assert_eq!(
        fsl_replay::read_plugin_cause_kind("kani-vacuous-proof"),
        Ok(())
    );
    for kind in [
        "certificate-rejected",
        "scalar-agrees",
        "well-definedness-unchecked",
        "reduction-not-preserving",
        "symmetry-broken",
        "constraint-reached",
        "reduction-horizon",
        "memory-bound-reached",
        "instance-bound-reached",
    ] {
        assert_eq!(fsl_replay::read_plugin_cause_kind(kind), Ok(()));
    }
}

/// FR-289-AC-12 / TC-773: the typed `inconclusive` constructor refuses the
/// FSL-only causes and keeps any other.
#[trace("TC-773", "FR-289-AC-12")]
#[test]
fn plugin_inconclusive_refuses_fsl_only_causes() {
    let plugin = || BackendId::new("acme-prover");
    let refused = TerminalRecord::from_plugin_inconclusive(
        RequestIndex::new(0),
        plugin(),
        InconclusiveCause::ReplayRefused(fsl_replay::Code::StaleDependency),
    );
    let refused = refused.unwrap_err();
    assert_eq!(
        refused.refusal,
        fsl_replay::PluginResultRefusal::FslOnlyCause(fsl_replay::FslOnlyCause::ReplayRefused)
    );
    assert!(matches!(
        refused.original,
        InconclusiveCause::ReplayRefused(fsl_replay::Code::StaleDependency)
    ));
    let parity = TerminalRecord::from_plugin_inconclusive(
        RequestIndex::new(0),
        plugin(),
        InconclusiveCause::ReplayParity(fsl_replay::DisagreementCause::NoValue {
            proved: ReplayResultVerdict::from_category(Category::Violation),
            replayed: ReplayResultVerdict::from_category(Category::Violation),
        }),
    );
    let parity = parity.unwrap_err();
    assert_eq!(
        parity.refusal,
        fsl_replay::PluginResultRefusal::FslOnlyCause(fsl_replay::FslOnlyCause::ReplayParity)
    );
    let InconclusiveCause::ReplayParity(fsl_replay::DisagreementCause::NoValue {
        proved,
        replayed,
    }) = parity.original
    else {
        panic!("the original native replay-parity cause must be returned");
    };
    assert_eq!(
        proved,
        ReplayResultVerdict::from_category(Category::Violation)
    );
    assert_eq!(
        replayed,
        ReplayResultVerdict::from_category(Category::Violation)
    );
    let kept = TerminalRecord::from_plugin_inconclusive(
        RequestIndex::new(0),
        plugin(),
        InconclusiveCause::NoInitialState,
    )
    .unwrap();
    assert!(matches!(
        kept.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
    ));
}

/// FR-289-AC-14 / TC-773: a refused plugin result carries the
/// `invalid_result` code with the cause PL-7 names, and the member it
/// offended.
#[trace("TC-773", "FR-289-AC-14")]
#[test]
fn refused_plugin_results_carry_pl7_diagnostics() {
    let unknown_cause = fsl_replay::read_plugin_cause_kind("replay-parity")
        .unwrap_err()
        .diagnostic(2, "replay-parity");
    assert_eq!(unknown_cause.code(), "invalid_result");
    assert_eq!(unknown_cause.cause(), Some("unknown-cause"));
    assert!(unknown_cause.message().contains("/cause/type"));
    assert!(unknown_cause.message().contains("replay-parity"));
    assert!(unknown_cause.message().contains('2'));

    let unknown_basis =
        fsl_replay::PluginResultRefusal::CoreOnlyBasis.diagnostic(0, "zone-certified");
    assert_eq!(unknown_basis.code(), "invalid_result");
    assert_eq!(unknown_basis.cause(), Some("unknown-cause"));
    assert!(unknown_basis.message().contains("/basis/type"));
    assert!(unknown_basis.message().contains("zone-certified"));

    let no_counterexample = fsl_replay::PluginResultRefusal::MissingCounterexample {
        pointer: "/counterexample".to_owned(),
        cause: fsl_replay::ValueFault::MissingMember,
    };
    let missing = no_counterexample.diagnostic(1, "");
    assert_eq!(missing.code(), "invalid_result");
    assert_eq!(missing.cause(), Some("missing-member"));
    assert!(missing.message().contains("/counterexample"));
    let record: TerminalRecord =
        no_counterexample.record(RequestIndex::new(1), BackendId::new("acme-prover"));
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Failed
    ));
}

/// Non-hybrid plugin proof bases settle through the generic entry, which
/// refuses `bounded-solver`; hybrid bounded-solver proofs use the coverage
/// check in `hybrid_plugin_proof_record` (FR-250).
#[test]
fn every_plugin_basis_is_trusted() {
    use fsl_replay::ProofBasis;
    let horizon = fsl_replay::SolverHorizon::new(filament_exact::Rational::from_integer(
        fsl_replay::Integer::from(5_i64),
    ))
    .unwrap();
    // A `bounded-solver` basis needs a hybrid claim's coverage (FR-250).
    assert!(TerminalRecord::from_plugin_proof(
        RequestIndex::new(0),
        BackendId::new("acme-prover"),
        ProofBasis::BoundedSolver {
            method: fsl_replay::SolverMethod::DeltaComplete,
            horizon,
            jumps: 4,
            exhaustive: std::collections::BTreeSet::new(),
        },
    )
    .is_err());
    for basis in [
        ProofBasis::Exhaustive,
        ProofBasis::BoundedComplete { depth: 3 },
        ProofBasis::Inductive { depth: 2 },
        ProofBasis::Reduced {
            reductions: Vec::new(),
        },
    ] {
        let record = TerminalRecord::from_plugin_proof(
            RequestIndex::new(0),
            BackendId::new("acme-prover"),
            basis.clone(),
        )
        .unwrap();
        let TerminalValue::Proved {
            basis: actual_basis,
            certification,
        } = record.value().native_value()
        else {
            panic!("the plugin result must remain proved: {:?}", record.value());
        };
        assert_eq!(*certification, fsl_replay::Certification::Trusted);
        match (actual_basis, &basis) {
            (ProofBasis::Exhaustive, ProofBasis::Exhaustive) => {}
            (
                ProofBasis::BoundedComplete { depth: actual },
                ProofBasis::BoundedComplete { depth: expected },
            )
            | (
                ProofBasis::Inductive { depth: actual },
                ProofBasis::Inductive { depth: expected },
            ) => {
                assert_eq!(actual, expected);
            }
            (
                ProofBasis::Reduced { reductions: actual },
                ProofBasis::Reduced {
                    reductions: expected,
                },
            ) => {
                assert_eq!(actual.len(), expected.len());
            }
            _ => panic!("plugin proof basis changed: actual={actual_basis:?} expected={basis:?}"),
        }
        assert_eq!(record.backend().map(BackendId::as_str), Some("acme-prover"));
    }
}
