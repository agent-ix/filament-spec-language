// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_exact::Cancel;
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
use fsl_replay::{CertificateCheckLimits, ModelCheckItem, TerminalValue};
use fsl_route::request::ExtentClassification;
use fsl_semantics::check::Capability;
use ix_trace_rs::trace;

#[trace("FR-290-AC-16")]
#[test]
fn non_proof_stop_status_cannot_preserve_a_proved_primary() {
    let world = world(CONTRACT, &[("c", 0)]);
    let package = crate::counter::bounded_package_with_clauses(
        &world.documents.document,
        &[("Bounded", "", "always[0,3] holds(c.value <= 3)")],
    );
    let clause_node = &package.graph().temporal_clauses()[0];
    let claim = OccurrenceKey::new(clause_node.identity(), clause_node.claim().clone());
    let clause = clause_node.clause();
    let letters = crate::counter::Letters {
        atom: |value| Some(value <= 3),
    };
    let temporal_clock_selections = fsl_replay::RequestClocks::model_selections(&package)
        .expect("the temporal declaration has valid clock selections");
    let mut certificate_request = world.request_in(
        &package,
        ModelCheckItem::Clause {
            clause,
            letters: &letters,
        },
        Some(&claim),
        UNLIMITED,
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
    let subject = SubjectSelection::default_over(&world.documents.snapshots);
    let source = crate::counter::unit_text("")
        + &crate::counter::clause_text("Bounded", "", "always[0,3] holds(c.value <= 3)");
    let source = source.replace(
        "filament.temporal.infinite-trace/v1",
        "filament.temporal.event-position.false-extension/v1",
    );
    let item = ClaimItem {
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
        &item,
        backend.clone(),
        certificate_request,
    )
    .expect("the proof request binds to the exact claim occurrence");
    let binding = SubjectBinding {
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
    let make_run = || AnalyzeRun {
        selections: &[],
        package: &package,
        binding: binding.clone(),
        provision: SourceProvision::single(package.graph().source(), source.as_bytes()),
        items: vec![ResolvedItem::Claim(Box::new(ResolvedClaim {
            item: item.clone(),
            claim_name: "Bounded".to_owned(),
            candidates: fsl_route::CandidateOutcome::Candidates(candidates.clone()),
            subject: subject.clone(),
            unrouted: false,
        }))],
        engines: &engines,
        limits: AnalyzeLimits::published(DeadlineSupply::Unbounded),
        certification: Default::default(),
        invocation: None,
    };

    let cancel = Cancel::new();
    let base = settle_run_with_temporal_smt_outcomes(
        make_run(),
        &crate::analyze_cli_support::Fr290,
        &cancel,
        &[],
    )
    .expect("the base temporal run settles");
    assert!(
        matches!(base.records[0].value(), TerminalValue::Proved { .. }),
        "the control must begin with a decisive proved record"
    );

    use fsl_replay::SolverStatus as S;
    // Every status through the non-proof mapping: only `Unknown` and
    // `StoppedAtMemoryLimit` replace the record with an inconclusive one; every
    // other status keeps the AnalyzeRun record, so a `proved` record is refused.
    let table = [
        (S::Sat, false),
        (S::Unsat, false),
        (S::Unknown, true),
        (S::MissingTool, false),
        (S::StoppedAtInputLimit, false),
        (S::StoppedAtMemoryLimit, true),
        (S::StoppedAtWallClockLimit, false),
        (S::StoppedAtOutputLimit, false),
        (S::MalformedResponse, false),
        (S::ProcessFailed, false),
        (S::Cancelled, false),
    ];
    for (status, replaces_record) in table {
        let evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
            &bound_request,
            Err(status),
            Vec::new(),
            &CertificateCheckLimits::default(),
            &cancel,
        )
        .expect("the observed solver status is recorded");
        let result = settle_run_with_temporal_smt_outcomes(
            make_run(),
            &crate::analyze_cli_support::Fr290,
            &cancel,
            &[evidence],
        );
        if replaces_record {
            let settled = result.unwrap_or_else(|_| panic!("{status:?} settles inconclusive"));
            assert!(
                matches!(settled.records[0].value(), TerminalValue::Inconclusive { .. }),
                "{status:?} replaces the proved record with an inconclusive one"
            );
        } else {
            assert!(
                matches!(
                    result,
                    Err(fsl_analyze::analyze::document::AnalyzeDocumentError::TemporalSmtOutcome(
                        TemporalSmtOutcomeRefusal::NonProofPrimaryMismatch { status: got, .. }
                    )) if got == status
                ),
                "{status:?} cannot preserve a decisive proved record"
            );
        }
    }
}
