// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual operation-contract row and invariant issuance for simulation controls.

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::settle::model_check::step_records::StepRecordResult;
use fsl_replay::TerminalRecord;
use fsl_replay_base::outcome::ItemLabel;
use fsl_replay_base::test_support::prelude::*;

pub(crate) fn issue(
    request: &fsl_eval::smt::RefinementCertificateRequest<'_>,
    claim: OccurrenceKey,
    index: usize,
    output: &mut OutputAdmission,
) -> TerminalRecord {
    issue_with_limit(request, claim, index, 1_000_000, output)
}

pub(crate) fn issue_with_limit(
    request: &fsl_eval::smt::RefinementCertificateRequest<'_>,
    claim: OccurrenceKey,
    index: usize,
    max_cases: u64,
    output: &mut OutputAdmission,
) -> TerminalRecord {
    let native = fsl_replay_base::contract_check::vocabulary::ContractReplayRequest {
        subject: fsl_replay_certificate_check::certificate::subject::checked_subject(
            &request.concrete.simulation,
            Vec::new(),
        )
        .unwrap(),
        claim,
        abstract_initial: request.abstract_.simulation.initial.clone(),
    };
    let cancel = Cancel::new();
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let report = fsl_engine_arms::contract_check::check_contract_record(
        &native,
        None,
        std::num::NonZeroU64::new(max_cases).unwrap(),
        &mut ctx,
        output,
    )
    .expect("the original native operation-contract request is admitted");
    let (record, _, refusal) = fsl_replay::settle::settle_contract_report(
        RequestIndex::new(index),
        BackendId::new("contract-checker"),
        report,
        output,
    )
    .expect("the original owner funds native terminal retention");
    assert!(
        refusal.is_none(),
        "the genuine native issuer completed: {refusal:?}"
    );
    record
}

pub(crate) fn rows(
    request: &fsl_eval::smt::RefinementCertificateRequest<'_>,
    output: &mut OutputAdmission,
) -> (Vec<StepRecordResult>, Vec<ItemLabel>) {
    let entries = request
        .package
        .checker_record()
        .refinement_emitting(&request.refinement)
        .unwrap()
        .1
        .step_simulations();
    let mut rows = Vec::new();
    let mut labels = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        let record = issue(request, entry.occurrence().clone(), index, output);
        labels.push(ItemLabel::of(record.value()));
        rows.push(StepRecordResult::from_terminal(record).expect("native simulation custody"));
    }
    (rows, labels)
}

pub(crate) fn hypotheses(
    request: &fsl_eval::smt::RefinementCertificateRequest<'_>,
    output: &mut OutputAdmission,
) -> Vec<TerminalRecord> {
    let entries = request
        .package
        .checker_record()
        .refinement_emitting(&request.refinement)
        .unwrap()
        .1
        .step_simulations();
    entries[0]
        .record()
        .hypotheses
        .iter()
        .enumerate()
        .map(|(index, node)| {
            let clause = request
                .package
                .checked()
                .state_clauses()
                .iter()
                .find(|clause| clause.identity() == node)
                .unwrap();
            issue(
                request,
                OccurrenceKey::new(clause.identity().clone(), clause.claim().clone()),
                entries.len() + index,
                output,
            )
        })
        .collect()
}
