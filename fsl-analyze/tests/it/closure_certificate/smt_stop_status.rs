// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_checked::model::capability::Capability;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::document::{
    settle_run_with_temporal_smt_outcomes, AnalyzeRun, ResolvedClaim, ResolvedItem,
    SubjectSelection, TemporalSmtOutcomeRefusal,
};
use fsl_analyze::analyze::{
    AnalyzeLimits, ClaimItem, DeadlineSupply, Engines, ItemForm, ItemOptions, SourceProvision,
    SubjectBinding, TemporalItem,
};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::{
    CertificateCheckLimits, IncompleteCause, ModelCheckItem, SolverStatus, TerminalValue,
};
use fsl_route::request::ExtentClassification;
use ix_trace_rs::trace;

/// The FR-290 negotiator, expiring the run's deadline as it answers when
/// asked to: the item is then still open, so it settles `incomplete`
/// (FR-276), where a handle expired before the call stops the whole run.
struct DeadlineAtNegotiation(bool);

impl fsl_analyze::analyze::document::Negotiate for DeadlineAtNegotiation {
    fn negotiate(
        &mut self,
        item: &ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        use fsl_analyze::analyze::document::Negotiate as _;
        let answer = crate::analyze_cli_support::Fr290
            .negotiate(item, candidates, bounds, storage, cancel);
        if self.0 {
            cancel.cancel(filament_exact::CancelCause::Deadline);
        }
        answer
    }
}

fn settle_under_statuses(
    limit: i64,
    deadline: bool,
    statuses: &[SolverStatus],
) -> (
    TerminalValue,
    Vec<(SolverStatus, Result<TerminalValue, SolverStatus>)>,
) {
    let world = world(CONTRACT, &[("c", 0)]);
    let package = crate::counter::bounded_package_with_clauses(
        &world.documents.document,
        &[(
            "Bounded",
            "",
            &format!("always[0,3] holds(c.value <= {limit})"),
        )],
    );
    let clause_node = &package.checked().temporal_clauses()[0];
    let claim = OccurrenceKey::new(clause_node.identity().clone(), clause_node.claim().clone());
    let clause = clause_node.clause();
    let letters = crate::counter::Letters {
        atom: if limit == 3 {
            |value| Some(value <= 3)
        } else {
            |value| Some(value <= 2)
        },
    };
    let temporal_clock_selections = fsl_replay::spine::request_model_selections(&package)
        .expect("the temporal declaration has valid clock selections");
    let mut certificate_request = world.request_in(
        &package,
        ModelCheckItem::Clause {
            clause,
            letters: &letters,
        },
        Some(&claim),
    );
    certificate_request.temporal_clock_selections = &temporal_clock_selections;

    let backend = BackendId::new("en-1");
    let engines = Engines::fsl().expect("the manifests register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("a unique backend");
    }
    let candidates = registry.candidates_for_evidence(
        Capability::TemporalSatisfaction,
        &fsl_route::ItemEvidence::Absent,
        Some(&backend),
    );
    let fsl_route::CandidateOutcome::Candidates(candidates) = &candidates else {
        panic!("the temporal satisfaction item has an engine candidate");
    };
    let source = crate::counter::unit_text("")
        + &crate::counter::clause_text(
            "Bounded",
            "",
            &format!("always[0,3] holds(c.value <= {limit})"),
        );
    let source = source.replace(
        "filament.temporal.infinite-trace/v1",
        "filament.temporal.event-position.false-extension/v1",
    );
    let item = || ClaimItem {
        request_index: RequestIndex::new(0),
        claim: claim.clone(),
        kind: Capability::TemporalSatisfaction,
        extent: ExtentClassification::Bounded,
        backend: Some(backend.clone()),
        candidates: candidates.candidates().to_vec(),
        options: ItemOptions {
            required: true,
            ..ItemOptions::default()
        },
        form: Some(ItemForm::Temporal(TemporalItem::default())),
    };
    let bound_request = fsl_analyze::model_check::smt::BoundSmtProofRequest::new(
        &item(),
        backend.clone(),
        certificate_request,
        &TestRoot::new().exec(),
    )
    .expect("bounded proof-request identity")
    .expect("the proof request binds to the exact claim occurrence");
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &world.documents.packages,
        snapshots: &world.documents.snapshots,
        initial: world.initial.clone(),
        universes: bound_request
            .certificate_request()
            .subject
            .binding
            .universes
            .clone(),
    };
    let request_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&request_limits);
    let make_run = || AnalyzeRun {
        source_observation: None,
        selections: &[],
        package: &package,
        binding: binding.clone(),
        provision: SourceProvision::single(package.checker_record().source(), source.as_bytes()),
        items: vec![ResolvedItem::Claim(Box::new(ResolvedClaim {
            item: item(),
            claim_name: "Bounded".to_owned(),
            candidates: fsl_route::CandidateOutcome::Candidates(candidates.clone()),
            subject: SubjectSelection::default_over(&world.documents.snapshots),
            unrouted: false,
        }))],
        engines: &engines,
        limits: request_limits,
        certification: Default::default(),
        invocation: None,
    };

    let base = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
        make_run(),
        &mut DeadlineAtNegotiation(deadline),
        &filament_exact::Cancel::new(),
        Vec::new(),
    )
    .expect("the base temporal run settles");
    let base_value = base
        .records
        .into_iter()
        .next()
        .expect("one base record")
        .into_value();

    let mut outcomes = Vec::new();
    for &status in statuses {
        let evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
            &bound_request,
            Err(status),
            Vec::new(),
            &CertificateCheckLimits::default(),
            &mut output_admission,
            &mut TestRoot::new().exec(),
        )
        .expect("the observed solver status is recorded");
        let result = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut DeadlineAtNegotiation(deadline),
            &filament_exact::Cancel::new(),
            vec![evidence],
        );
        outcomes.push((
            status,
            match result {
                Ok(settled) => Ok(settled
                    .records
                    .into_iter()
                    .next()
                    .expect("one settled record")
                    .into_value()),
                Err(fsl_analyze::analyze::document::AnalyzeDocumentError::TemporalSmtOutcome(
                    TemporalSmtOutcomeRefusal::NonProofPrimaryMismatch { status: got, .. },
                )) => Err(got),
                Err(_) => panic!("{status:?} is refused for a reason other than the mismatch"),
            },
        ));
    }
    (base_value, outcomes)
}

/// The stop statuses FR-290-AC-16 leaves on the AnalyzeRun record.
const KEEP_STATUSES: [SolverStatus; 7] = [
    SolverStatus::MissingTool,
    SolverStatus::StoppedAtInputLimit,
    SolverStatus::StoppedAtWallClockLimit,
    SolverStatus::StoppedAtOutputLimit,
    SolverStatus::MalformedResponse,
    SolverStatus::ProcessFailed,
    SolverStatus::Cancelled,
];

#[trace("FR-290-AC-16")]
#[test]
fn non_proof_stop_status_cannot_preserve_a_proved_primary() {
    let all = [
        SolverStatus::Sat,
        SolverStatus::Unsat,
        SolverStatus::Unknown,
        SolverStatus::MissingTool,
        SolverStatus::StoppedAtInputLimit,
        SolverStatus::StoppedAtMemoryLimit,
        SolverStatus::StoppedAtWallClockLimit,
        SolverStatus::StoppedAtOutputLimit,
        SolverStatus::MalformedResponse,
        SolverStatus::ProcessFailed,
        SolverStatus::Cancelled,
    ];
    let (base, outcomes) = settle_under_statuses(3, false, &all);
    assert!(
        matches!(base, TerminalValue::Proved { .. }),
        "the control must begin with a decisive proved record"
    );
    for (status, outcome) in outcomes {
        match status {
            // Only these two replace the record with an inconclusive one.
            SolverStatus::Unknown | SolverStatus::StoppedAtMemoryLimit => assert!(
                matches!(outcome, Ok(TerminalValue::Inconclusive { .. })),
                "{status:?} settles inconclusive"
            ),
            _ => match outcome {
                Err(actual) => assert_eq!(
                    actual, status,
                    "{status:?} cannot preserve a decisive proved record"
                ),
                Ok(actual) => {
                    panic!("{status:?} cannot preserve a decisive proved record: {actual:?}")
                }
            },
        }
    }
}

#[trace("FR-290-AC-16")]
#[test]
fn non_proof_stop_status_cannot_preserve_a_refuted_primary() {
    let (base, outcomes) = settle_under_statuses(2, false, &KEEP_STATUSES);
    assert!(
        matches!(base, TerminalValue::Refuted),
        "the control begins refuted"
    );
    for (status, outcome) in outcomes {
        match outcome {
            Err(actual) => assert_eq!(
                actual, status,
                "{status:?} cannot preserve a decisive refuted record"
            ),
            Ok(actual) => {
                panic!("{status:?} cannot preserve a decisive refuted record: {actual:?}")
            }
        }
    }
}

#[trace("FR-290-AC-16")]
#[test]
fn non_proof_stop_status_keeps_a_non_decisive_primary_as_it_is() {
    let (base, outcomes) = settle_under_statuses(3, true, &KEEP_STATUSES);
    assert!(
        !matches!(base, TerminalValue::Proved { .. } | TerminalValue::Refuted),
        "the control begins non-decisive, got {base:?}"
    );
    let TerminalValue::Incomplete(IncompleteCause::Stopped { stop: base_stop }) = &base else {
        panic!("the explicitly deadline-cancelled control retains its native source: {base:?}");
    };
    for (status, outcome) in outcomes {
        match outcome {
            Ok(TerminalValue::Incomplete(IncompleteCause::Stopped { stop })) => {
                assert_eq!(stop, *base_stop, "{status:?} keeps the AnalyzeRun record");
            }
            actual => panic!("{status:?} keeps the AnalyzeRun record: {actual:?}"),
        }
    }
}
