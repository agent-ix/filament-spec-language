// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical requests preserve the external value-provider boundary.
//!
//! The provider is a deterministic I/O-boundary double. Counterexamples still
//! pass through the production native evaluator and replay; these tests do
//! not claim an SMT solver cross-check or genuine CG negotiation coverage.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use filament_exact::{Cancel, CancelCause, Integer, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{
    analyze, AnalyzeLimits, AnalyzeOutcome, AnalyzeRequest, ClaimItem, Counterexample,
    DeadlineSupply, Engine, Engines, ItemCounterexample, NegotiatedItem, SourceProvision,
    SubjectBinding,
};
use fsl_analyze::provider::{self, ProviderResults};
use fsl_analyze::provider::{ExternalProvider, ProviderLimit, ProviderRequest, ProviderVerdict};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::CheckedPackage;
use fsl_replay::value_check::ValueTarget;
use fsl_replay::{
    Certification, CertificationPolicy, IncompleteCause, InconclusiveCause, ProofBasis,
    TerminalValue, ToolFailure,
};
use fsl_route::request::ExtentClassification;
use fsl_route::routing::Disposition;
use fsl_route::{Candidate, Mode, ProviderOrigin};
use fsl_semantics::check::Capability;
use ix_trace_rs::trace;

pub(crate) const EXTERNAL: &str = "fsl.canonical-test-provider";
const UNBOUNDED: &str = "function q using v(a: Integer, b: Integer): Integer pure { a div b }";
const FINITE_VIOLATED: &str =
    "function q using v(a: Int[0,3], b: Int[0,1]): Integer pure { a div b }";
const FINITE_HOLDING: &str =
    "function q using v(a: Int[0,3], b: Int[1,2]): Integer pure { a div b }";

struct Fixture {
    package: CheckedPackage,
    source: Vec<u8>,
    claim: OccurrenceKey,
}

impl Fixture {
    fn new(declaration: &str) -> Self {
        let (package, source) = crate::value_validity_support::package_with_source(declaration);
        let claims = package
            .graph()
            .requirements()
            .iter()
            .filter(|(_, record)| {
                record.requirements().kind() == Capability::ValueValidity
                    && record.owner() == Some("q")
            })
            .map(|(key, _)| key.clone())
            .collect::<Vec<_>>();
        let [claim] = claims.as_slice() else {
            panic!("one producer-recorded division claim: {claims:?}")
        };
        ValueTarget::select(&package, "q", claim)
            .expect("the producer's division occurrence selects a real target");
        Self {
            package,
            source,
            claim: claim.clone(),
        }
    }

    fn item(&self, engines: &Engines, extent: ExtentClassification) -> NegotiatedItem {
        let mut registry = fsl_route::Registry::new();
        for descriptor in engines.registrations() {
            registry
                .register(descriptor.clone())
                .expect("unique registered backends");
        }
        let backend = BackendId::new(EXTERNAL);
        let fsl_route::CandidateOutcome::Candidates(candidates) = registry.candidates_for_evidence(
            Capability::ValueValidity,
            &fsl_route::ItemEvidence::Absent,
            Some(&backend),
        ) else {
            panic!("the external provider is a registered candidate")
        };
        let [candidate] = candidates.candidates() else {
            panic!("one named registered external candidate")
        };
        let mut item = ClaimItem::new(
            &self.package,
            RequestIndex::new(7),
            self.claim.clone(),
            Capability::ValueValidity,
            extent,
        )
        .expect("the checked constructor admits the producer's claim");
        item.backend = Some(backend);
        item.candidates = vec![candidate.clone()];
        item.options.required = true;
        NegotiatedItem {
            item,
            disposition: Disposition::Supported(candidate.clone()),
            diagnostic: None,
        }
    }
}

#[derive(Debug)]
struct RecordingProvider {
    verdict: ProviderVerdict,
    calls: Arc<AtomicUsize>,
    cancel_during_check: bool,
}

impl ExternalProvider for RecordingProvider {
    fn settle(&self, request: &ProviderRequest<'_>, cancel: &Cancel) -> Vec<ProviderVerdict> {
        let verdict = {
            self.calls.fetch_add(1, Ordering::SeqCst);
            if self.cancel_during_check {
                cancel.cancel(CancelCause::Deadline);
            }
            self.verdict.clone()
        };
        vec![verdict; request.items().len()]
    }
}

pub(crate) fn engines(
    verdict: ProviderVerdict,
    bounded: bool,
    origin: ProviderOrigin,
    cancel_during_check: bool,
) -> (Engines, Arc<AtomicUsize>) {
    let mut advertised = vec![(
        Some(Capability::ValueValidity.to_wire()),
        Some(Mode::Unbounded.to_wire()),
    )];
    if bounded {
        advertised.push((
            Some(Capability::ValueValidity.to_wire()),
            Some(Mode::Bounded.to_wire()),
        ));
    }
    let descriptor = fsl_route::descriptor_from_manifest(
        Candidate::new(BackendId::new(EXTERNAL)),
        origin,
        advertised,
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the descriptor advertises the real external value arm");
    let calls = Arc::new(AtomicUsize::new(0));
    let mut engines = Engines::fsl().expect("FSL manifests register");
    engines
        .with(
            Engine::external(
                descriptor,
                fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
                Box::new(RecordingProvider {
                    verdict,
                    calls: calls.clone(),
                    cancel_during_check,
                }),
            )
            .expect("the provider advertises unbounded value-validity"),
        )
        .expect("the external backend is distinct");
    (engines, calls)
}

fn both_entries(
    fixture: &Fixture,
    engines: &Engines,
    extent: ExtentClassification,
    pre_cancelled: bool,
) -> (AnalyzeOutcome, ProviderResults) {
    both_entries_under(
        fixture,
        engines,
        extent,
        pre_cancelled,
        CertificationPolicy::AdmitAny,
    )
}

fn both_entries_under(
    fixture: &Fixture,
    engines: &Engines,
    extent: ExtentClassification,
    pre_cancelled: bool,
    certification: CertificationPolicy,
) -> (AnalyzeOutcome, ProviderResults) {
    let packages = fsl_semantics::model::intake::package_input(std::iter::empty::<&[u8]>())
        .expect("no domain packages are required");
    let snapshots = fsl_semantics::model::observation::DocumentProvision::default();
    let request = AnalyzeRequest {
        binding: SubjectBinding {
            packages: &packages,
            snapshots: &snapshots,
            initial: Vec::new(),
            universes: Vec::new(),
        },
        provision: SourceProvision::single(fixture.package.graph().source(), &fixture.source),
        items: vec![fixture.item(engines, extent)],
        certification,
        invocation: None,
    };
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let analyze_cancel = Cancel::new();
    let provider_cancel = Cancel::new();
    if pre_cancelled {
        analyze_cancel.cancel(CancelCause::Requested);
        provider_cancel.cancel(CancelCause::Requested);
    }
    let analyzed = analyze(
        &fixture.package,
        &request,
        engines,
        &limits,
        &analyze_cancel,
    )
    .expect("the canonical request admits")
    .into_value();
    let served = provider::run(
        &fixture.package,
        &request.binding,
        &request.provision,
        &request.items,
        engines,
        &limits,
        &provider_cancel,
        certification,
    );
    assert_eq!(analyzed.records.len(), 1);
    assert_eq!(analyzed.records, served.records);
    assert_eq!(analyzed.records[0].request_index(), RequestIndex::new(7));
    (analyzed, served)
}

fn large_division_assignment() -> Vec<Value> {
    vec![
        Value::Integer(Integer::from(1_i128 << 100)),
        Value::Integer(Integer::from(0_i64)),
    ]
}

fn assert_division_assignment(assignment: &[Value]) {
    let [Value::Integer(dividend), Value::Integer(divisor)] = assignment else {
        panic!("the two reported mathematical integers: {assignment:?}")
    };
    assert_eq!(dividend, &Integer::from(1_i128 << 100));
    assert_eq!(divisor, &Integer::from(0_i64));
}

fn assignment_counterexample(
    counterexamples: &[ItemCounterexample],
) -> &fsl_analyze::value_check::ValueCounterexample {
    let [item] = counterexamples else {
        panic!("one reproduced value counterexample: {counterexamples:?}")
    };
    assert_eq!(item.request_index, RequestIndex::new(7));
    assert_eq!(item.backend.as_str(), EXTERNAL);
    let Counterexample::Assignments(counterexample) = &item.counterexample else {
        panic!("the native-replayed assignment: {:?}", item.counterexample)
    };
    counterexample
}

#[trace("TC-1337", "FR-281-AC-14", "TC-761", "FR-280-AC-2")]
#[test]
fn external_unbounded_counterexamples_are_called_and_replayed_by_both_entries() {
    let fixture = Fixture::new(UNBOUNDED);
    let (engines, calls) = engines(
        ProviderVerdict::Refuted {
            counterexample: large_division_assignment(),
        },
        false,
        ProviderOrigin::Linked,
        false,
    );
    let (analyzed, served) = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    assert_eq!(
        calls.load(Ordering::SeqCst),
        2,
        "each entry calls the provider"
    );
    assert_eq!(analyzed.records[0].value(), &TerminalValue::Refuted);
    assert_eq!(
        analyzed.records[0].backend().map(BackendId::as_str),
        Some(EXTERNAL)
    );
    let target = ValueTarget::select(&fixture.package, "q", &fixture.claim)
        .expect("the replay target is the producer's division claim");
    for result in [&analyzed.counterexamples, &served.counterexamples] {
        let kept = assignment_counterexample(result);
        assert_eq!(kept.claim, fixture.claim);
        assert_division_assignment(kept.reproduced.assignment());
        let replayed = target
            .replay(
                kept.reproduced.assignment(),
                kept.reproduced.violation(),
                &Cancel::new(),
            )
            .expect("the native evaluator admits the assignment")
            .expect("the violation reproduces independently");
        assert_division_assignment(replayed.assignment());
        assert_eq!(replayed.violation(), kept.reproduced.violation());
    }
}

/// Process-provider assignments settle only after the native replay agrees.
/// This exercises the reproduced and parity cases; the external-provider
/// fixture cannot express AC-2's missing named-function-parameter refusal.
#[trace("TC-1337", "FR-288-AC-4")]
#[test]
fn process_counterexamples_require_replay_agreement_before_terminal_settlement() {
    let reproduced = Fixture::new(UNBOUNDED);
    let (replay_engines, _) = engines(
        ProviderVerdict::Refuted {
            counterexample: large_division_assignment(),
        },
        false,
        ProviderOrigin::Process,
        false,
    );
    let (outcome, _) = both_entries(
        &reproduced,
        &replay_engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    let descriptor_id = replay_engines
        .registrations()
        .find(|descriptor| descriptor.id().as_str() == EXTERNAL)
        .expect("the routed process provider has one registered descriptor")
        .id()
        .clone();
    assert_eq!(outcome.records[0].value(), &TerminalValue::Refuted);
    let replayed = assignment_counterexample(&outcome.counterexamples);
    assert_eq!(outcome.counterexamples[0].backend, descriptor_id);
    assert_eq!(outcome.records[0].backend(), Some(&descriptor_id));
    assert_division_assignment(replayed.reproduced.assignment());

    let parity = Fixture::new(UNBOUNDED);
    let (engines, _) = engines(
        ProviderVerdict::Refuted {
            counterexample: vec![
                Value::Integer(Integer::from(7_i64)),
                Value::Integer(Integer::from(2_i64)),
            ],
        },
        false,
        ProviderOrigin::Process,
        false,
    );
    let (outcome, _) = both_entries(
        &parity,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    assert!(matches!(
        outcome.records[0].value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
            fsl_replay::DisagreementCause::Verdicts { .. }
        ))
    ));
    assert!(outcome.counterexamples.is_empty());
}

#[trace("TC-1337", "FR-281-AC-15", "TC-761", "FR-280-AC-2")]
#[test]
fn a_bounded_external_candidate_keeps_its_unknown_verdict_instead_of_a_native_result() {
    let fixture = Fixture::new(FINITE_VIOLATED);
    let native = fsl_analyze::value_check::check_value(
        &fsl_analyze::value_check::ValueRequest {
            target: ValueTarget::select(&fixture.package, "q", &fixture.claim)
                .expect("the finite native target exists"),
            max_cases: None,
            reported: None,
        },
        fsl_analyze::value_check::manifest::DEFAULT_MAX_CASES,
        &Cancel::new(),
    )
    .expect("the native control evaluates");
    assert!(matches!(
        native,
        fsl_analyze::value_check::ValueOutcome::Refuted(_)
    ));
    let (engines, calls) = engines(
        ProviderVerdict::Unknown,
        true,
        ProviderOrigin::Linked,
        false,
    );
    let (analyzed, served) = both_entries(&fixture, &engines, ExtentClassification::Bounded, false);
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    assert!(matches!(
        analyzed.records[0].value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
    ));
    assert_eq!(
        analyzed.records[0].backend().map(BackendId::as_str),
        Some(EXTERNAL)
    );
    assert!(analyzed.counterexamples.is_empty());
    assert!(served.counterexamples.is_empty());
}

#[trace("TC-1337", "FR-281-AC-15", "TC-761", "FR-280-AC-2")]
#[test]
fn a_nonviolating_external_assignment_is_never_promoted_to_refuted() {
    let fixture = Fixture::new(UNBOUNDED);
    let (engines, calls) = engines(
        ProviderVerdict::Refuted {
            counterexample: vec![
                Value::Integer(Integer::from(7_i64)),
                Value::Integer(Integer::from(2_i64)),
            ],
        },
        false,
        ProviderOrigin::Linked,
        false,
    );
    let (analyzed, served) = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    assert!(matches!(
        analyzed.records[0].value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
    ));
    assert!(analyzed.counterexamples.is_empty());
    assert!(served.counterexamples.is_empty());
}

#[trace("TC-1337", "FR-281-AC-18", "TC-761", "FR-280-AC-2")]
#[test]
fn external_proofs_preserve_the_selected_provider_origin_through_both_entries() {
    let fixture = Fixture::new(FINITE_HOLDING);
    for (origin, certification) in [
        (ProviderOrigin::Linked, Certification::Uncertified),
        (ProviderOrigin::Process, Certification::Trusted),
    ] {
        let (engines, calls) = engines(ProviderVerdict::Proved, true, origin, false);
        let (analyzed, served) =
            both_entries(&fixture, &engines, ExtentClassification::Bounded, false);
        assert_eq!(calls.load(Ordering::SeqCst), 2);
        assert_eq!(
            analyzed.records[0].value(),
            &TerminalValue::Proved {
                basis: ProofBasis::Inductive { depth: 0 },
                certification,
            }
        );
        assert_eq!(
            analyzed.records[0].backend().map(BackendId::as_str),
            Some(EXTERNAL)
        );
        assert!(analyzed.counterexamples.is_empty());
        assert!(served.counterexamples.is_empty());
    }
}

#[trace("TC-1337", "FR-281-AC-19", "TC-763", "FR-281-AC-12")]
#[test]
fn pre_cancelled_external_requests_do_not_invoke_the_provider() {
    let fixture = Fixture::new(UNBOUNDED);
    let (engines, calls) = engines(
        ProviderVerdict::Refuted {
            counterexample: large_division_assignment(),
        },
        false,
        ProviderOrigin::Linked,
        false,
    );
    let (analyzed, served) = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        true,
    );
    assert_eq!(calls.load(Ordering::SeqCst), 0);
    assert_eq!(
        analyzed.records[0].value(),
        &TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested
        })
    );
    assert!(analyzed.counterexamples.is_empty());
    assert!(served.counterexamples.is_empty());
}

#[trace("TC-1337", "FR-281-AC-19", "TC-763", "FR-281-AC-12")]
#[test]
fn cancellation_from_each_external_callback_keeps_no_candidate_counterexample() {
    let fixture = Fixture::new(UNBOUNDED);
    let (engines, calls) = engines(
        ProviderVerdict::Refuted {
            counterexample: large_division_assignment(),
        },
        false,
        ProviderOrigin::Linked,
        true,
    );
    let (analyzed, served) = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    assert_eq!(
        analyzed.records[0].value(),
        &TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Deadline
        })
    );
    assert_eq!(
        analyzed.records[0].backend().map(BackendId::as_str),
        Some(EXTERNAL)
    );
    assert!(analyzed.counterexamples.is_empty());
    assert!(served.counterexamples.is_empty());
}

fn process_failure_result(verdict: ProviderVerdict) -> (AnalyzeOutcome, ProviderResults) {
    let fixture = Fixture::new(UNBOUNDED);
    let (engines, calls) = engines(verdict, false, ProviderOrigin::Process, false);
    let result = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    result
}

fn assert_process_failure(verdict: ProviderVerdict, cause: ToolFailure) {
    let (analyzed, served) = process_failure_result(verdict);
    assert_eq!(
        analyzed.records[0].value(),
        &TerminalValue::ToolFailed(cause)
    );
    assert_eq!(
        analyzed.records[0].backend().map(BackendId::as_str),
        Some(EXTERNAL)
    );
    assert!(analyzed.counterexamples.is_empty());
    assert!(served.counterexamples.is_empty());
    let document = served
        .document()
        .expect("failed provider result has an outcome document");
    assert_eq!(document.category().exit_code(), 30);
    let written: serde_json::Value =
        serde_json::from_slice(&document.to_bytes().expect("encodes")).expect("JSON outcome");
    assert_eq!(written["items"][0]["result"], "failed");
    let mut expected = serde_json::json!({
        "kind": "tool-failure", "defect": cause.defect(),
    });
    if let ToolFailure::FrameLength { limit, value } | ToolFailure::TotalBytes { limit, value } =
        cause
    {
        expected["limit"] = limit.into();
        expected["value"] = value.into();
    }
    assert_eq!(written["items"][0]["cause"], expected);
}

/// Explicit memory breaches preserve the observed FR-462 process death.
#[trace("FR-291-AC-4")]
#[test]
fn process_memory_limits_settle_typed_failures_through_both_entries() {
    assert_eq!(ProviderLimit::MaxMemoryBytes.as_str(), "max_memory_bytes");
    for cause in [ToolFailure::Crash, ToolFailure::NonzeroExit] {
        assert_process_failure(
            ProviderVerdict::Failed {
                limit: ProviderLimit::MaxMemoryBytes,
                cause,
            },
            cause,
        );
    }
}

/// A CPU-limit signal is a crash; no unobserved CPU count is fabricated.
#[trace("FR-291-AC-4")]
#[test]
fn process_cpu_limits_settle_typed_failures_through_both_entries() {
    assert_eq!(ProviderLimit::MaxCpuMs.as_str(), "max_cpu_ms");
    assert_process_failure(
        ProviderVerdict::Failed {
            limit: ProviderLimit::MaxCpuMs,
            cause: ToolFailure::Crash,
        },
        ToolFailure::Crash,
    );
}

/// A process death with no evidence of which limit fired retains only its defect.
#[trace("FR-291-AC-4")]
#[test]
fn process_deaths_without_limit_evidence_keep_only_the_observed_cause() {
    for cause in [ToolFailure::Crash, ToolFailure::NonzeroExit] {
        assert_process_failure(ProviderVerdict::ProcessFailed { cause }, cause);
    }
}

/// A malformed process verdict is rejected, rather than accepted as a limit breach.
#[trace("FR-291-AC-4")]
#[test]
fn process_failure_verdicts_reject_nonprocess_and_mismatched_causes() {
    for verdict in [
        ProviderVerdict::Failed {
            limit: ProviderLimit::MaxMemoryBytes,
            cause: ToolFailure::FrameLength {
                limit: 10,
                value: 11,
            },
        },
        ProviderVerdict::Failed {
            limit: ProviderLimit::MaxCpuMs,
            cause: ToolFailure::NonzeroExit,
        },
        ProviderVerdict::ProcessFailed {
            cause: ToolFailure::MalformedFrame,
        },
    ] {
        let (analyzed, _) = process_failure_result(verdict);
        assert_eq!(analyzed.records[0].value(), &TerminalValue::Failed);
    }
}

/// Frame and total byte limits accept only their own typed failure.
#[trace("FR-291-AC-4")]
#[test]
fn process_byte_limits_settle_typed_failures_through_both_entries() {
    let frame = ToolFailure::FrameLength {
        limit: 10,
        value: 11,
    };
    let total = ToolFailure::TotalBytes {
        limit: 10,
        value: 11,
    };
    assert_process_failure(
        ProviderVerdict::Failed {
            limit: ProviderLimit::MaxFrameBytes,
            cause: frame,
        },
        frame,
    );
    assert_process_failure(
        ProviderVerdict::Failed {
            limit: ProviderLimit::MaxTotalBytes,
            cause: total,
        },
        total,
    );
}

/// Every limit refuses each failure it does not accept (`limit-cause-mismatch`),
/// and a process failure refuses every cause but `Crash` and `NonzeroExit`
/// (`process-cause-mismatch`); none settles as a typed tool failure.
#[trace("FR-291-AC-4")]
#[test]
fn limit_and_process_failures_refuse_non_accepted_causes() {
    let frame = ToolFailure::FrameLength {
        limit: 10,
        value: 11,
    };
    let total = ToolFailure::TotalBytes {
        limit: 10,
        value: 11,
    };
    let all = [
        ToolFailure::Crash,
        ToolFailure::NonzeroExit,
        ToolFailure::MalformedFrame,
        ToolFailure::NoncanonicalFrame,
        frame,
        total,
        ToolFailure::UnknownProtocol,
        ToolFailure::UnknownFrameKind,
        ToolFailure::EnvelopeMember,
        ToolFailure::UnknownRequestId,
        ToolFailure::MalformedBody,
        ToolFailure::UnroutedItem,
        ToolFailure::UnadvertisedKind,
        ToolFailure::MissingTerminalRecord,
    ];
    let limit_mismatch =
        InternalFault::new("external-provider", "limit-cause-mismatch").catalog_code();
    let process_mismatch =
        InternalFault::new("external-provider", "process-cause-mismatch").catalog_code();
    let accepts = |limit: ProviderLimit, cause: ToolFailure| match limit {
        ProviderLimit::MaxMemoryBytes => {
            matches!(cause, ToolFailure::Crash | ToolFailure::NonzeroExit)
        }
        ProviderLimit::MaxCpuMs => matches!(cause, ToolFailure::Crash),
        ProviderLimit::MaxFrameBytes => matches!(cause, ToolFailure::FrameLength { .. }),
        ProviderLimit::MaxTotalBytes => matches!(cause, ToolFailure::TotalBytes { .. }),
    };
    for limit in [
        ProviderLimit::MaxMemoryBytes,
        ProviderLimit::MaxCpuMs,
        ProviderLimit::MaxFrameBytes,
        ProviderLimit::MaxTotalBytes,
    ] {
        for cause in all {
            if accepts(limit, cause) {
                continue;
            }
            let (analyzed, served) =
                process_failure_result(ProviderVerdict::Failed { limit, cause });
            assert_eq!(
                analyzed.records[0].value(),
                &TerminalValue::Failed,
                "{limit:?} {cause:?}"
            );
            assert_eq!(
                analyzed.records[0].diagnostic(),
                Some(limit_mismatch),
                "{limit:?} {cause:?}"
            );
            assert_eq!(analyzed.records, served.records);
        }
    }
    for cause in all {
        if matches!(cause, ToolFailure::Crash | ToolFailure::NonzeroExit) {
            continue;
        }
        let (analyzed, _) = process_failure_result(ProviderVerdict::ProcessFailed { cause });
        assert_eq!(
            analyzed.records[0].value(),
            &TerminalValue::Failed,
            "{cause:?}"
        );
        assert_eq!(
            analyzed.records[0].diagnostic(),
            Some(process_mismatch),
            "{cause:?}"
        );
    }
}

/// FR-1052: the policy withholds a linked provider's `uncertified` proof and
/// a process provider's `trusted` one at both library entries.
#[trace("TC-3240", "FR-1052-AC-2", "FR-1052-AC-4", "FR-1052-AC-8")]
#[test]
fn a_required_certification_withholds_provider_proofs_at_both_entries() {
    let fixture = Fixture::new(FINITE_HOLDING);
    for (origin, certification) in [
        (ProviderOrigin::Linked, Certification::Uncertified),
        (ProviderOrigin::Process, Certification::Trusted),
    ] {
        let (engines, _) = engines(ProviderVerdict::Proved, true, origin, false);
        let (analyzed, _) = both_entries_under(
            &fixture,
            &engines,
            ExtentClassification::Bounded,
            false,
            CertificationPolicy::RequireCertified,
        );
        assert_eq!(
            analyzed.records[0].value(),
            &TerminalValue::Inconclusive(InconclusiveCause::ProofNotCertified {
                basis: Some(Box::new(ProofBasis::Inductive { depth: 0 })),
                certification,
            })
        );
    }
}
