// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-146 "Routing and settlement" (ADR-020 RE-2): the settlement of a
//! refinement's per-step simulation records from the SMT backend that
//! decided them, and of the refinement's safety half from those records and
//! its hypothesis items (FSpec FR-468 "Settlement").
//!
//! The records route by kind to an `operation-contract` backend, which runs
//! outside the core; [`settle_step_simulations`] is the core's map of what
//! that backend returned. Each record's result becomes a verdict, the
//! backend's one certificate for the refinement is checked by FR-314's
//! `check_refinement_smt_proof` against the queries FR-315 encodes, and a
//! record settles `Proved{Inductive{1}}` `Certified` only when that check
//! returns `Verified`. A counterexample to the `Initial` record settles the
//! half `refuted` only through FR-145's replay.

use super::step_safety::{
    certify_step_records, settle_step_records, InitialRefinementReplay, StepCertificationError,
    StepSafety,
};
use super::step_settle::StepSimulationSettlement;
use crate::TerminalRecord;
use fsl_eval::context::EvalContext;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::limits::CertificateCheckLimits;
use fsl_replay_base::proof_result::verdict_label::Truth;
use fsl_replay_base::proof_result::{SettlementBasis, TerminalValue};
use fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError;
use fsl_replay_certificate_check::certificate::smt::{
    RefinementSmtCertificate, RefinementSmtRequest,
};
use ix_trace_rs::implements;

pub use super::step_input::{StepRecordResult, StepSimulationRecord};

/// A refinement's per-step simulation records, settled from the SMT backend.
pub struct StepSimulationItem<'a> {
    /// The refinement and its two subjects, for FR-315's queries.
    pub request: &'a RefinementSmtRequest<'a>,
    /// The backend that decided the records.
    pub backend: BackendId,
    /// The `Initial` record's result, then each step row's in declaration order.
    pub records: Vec<StepRecordResult>,
    /// The backend's certificate for the refinement, when it returned one.
    pub certificate: Option<RefinementSmtCertificate>,
    /// Each hypothesis item: the invariant clause's node and its item's
    /// result, in the records' `hypotheses` order (FR-146: every record of a
    /// refinement lists the same clauses, ascending by node key).
    pub hypotheses: Vec<TerminalRecord>,
    /// The certificate checker's budgets.
    pub certificate_limits: CertificateCheckLimits,
    /// Replays a counterexample to the `Initial` record.
    pub replay_initial: Option<InitialRefinementReplay<'a>>,
    /// Original strict read when native rows came from this source's emission.
    pub source_read: Option<&'a fsl_package::AdmittedPackageRead<'a>>,
    /// The same invocation owner retained through preparation and output.
    pub output_owner: OutputAdmission,
}

/// The records and the safety half, settled.
#[derive(Debug)]
pub struct StepSimulationRecords {
    /// One terminal record per per-step simulation record, in `records`
    /// order.
    records: Vec<StepSimulationRecord>,
    /// The live reservation for the retained row array.
    _record_storage: filament_exact::StorageLease,
    /// The original safety half, from an indexed row or hypothesis, or a distinct settlement.
    safety: StepSafety,
    /// The actual native basis of the selected safety settlement.
    safety_basis: SettlementBasis,
    /// The actual native truth of the selected safety settlement.
    safety_truth: Truth,
    /// The one request owner used to fund shared incomplete causes and their
    /// later per-row wire projections.
    output_owner: OutputAdmission,
    /// The invariant issuers retain their own original values and causes.
    hypotheses: Vec<TerminalRecord>,
}

/// The safety half, borrowing its original terminal value from the settled rows.
#[derive(Debug)]
pub struct StepSimulationSafety<'a> {
    /// The original native value of the selected safety settlement.
    pub value: &'a TerminalValue,
    /// Its original native settlement basis.
    pub basis: SettlementBasis,
    /// Its original native truth.
    pub truth: Truth,
}

impl StepSimulationRecords {
    /// The actual invariant records used by this parent's hypothesis join.
    pub fn hypotheses(&self) -> &[TerminalRecord] {
        &self.hypotheses
    }
    /// Read the rows without replacing any original owner or source.
    pub fn records(&self) -> &[StepSimulationRecord] {
        &self.records
    }

    /// Borrow finished rows and their original owner for the higher output
    /// codec, without exposing mutable records or settlement decisions.
    pub fn output_parts(&mut self) -> (&[StepSimulationRecord], &mut OutputAdmission) {
        (&self.records, &mut self.output_owner)
    }
    /// Borrow the selected row's original safety value and native metadata.
    pub fn safety(&self) -> StepSimulationSafety<'_> {
        let value = match &self.safety {
            StepSafety::Record(index) => self.records[*index].value(),
            StepSafety::Hypothesis(index) => self.hypotheses[*index].value(),
            StepSafety::Settlement(settlement) => &settlement.value,
        };
        StepSimulationSafety {
            value,
            basis: self.safety_basis,
            truth: self.safety_truth,
        }
    }

    /// Consume only this parent's original selected safety source. A caller
    /// cannot supply another same-looking row or an index to materialize.
    pub fn into_safety(self) -> StepSimulationSettlement {
        let value = match self.safety {
            StepSafety::Settlement(settlement) => return *settlement,
            StepSafety::Record(index) => self
                .records
                .into_iter()
                .nth(index)
                .expect("the provider selected an original retained row")
                .into_value(),
            StepSafety::Hypothesis(index) => self
                .hypotheses
                .into_iter()
                .nth(index)
                .expect("the provider selected an original stopped hypothesis")
                .into_value(),
        };
        StepSimulationSettlement {
            value,
            basis: self.safety_basis,
            truth: self.safety_truth,
        }
    }
}

/// Why the records could not be settled.
#[derive(Debug)]
pub enum StepSimulationRefusal {
    /// A result does not retain this exact checked query's kind, owner and part.
    Binding {
        /// Position in the original checked query selection.
        position: usize,
    },
    /// The original native certificate query construction failed physically.
    NativeConstruction(fsl_eval::simulation::ExpansionFailure),
    /// Replay materialization or request-owned settlement was refused.
    Settlement(ModelCheckSettlementError),
    /// Certificate checking or owner-funded cause retention was refused.
    Certification(StepCertificationError),
    /// The request names no refinement of its package, or one that writes
    /// no per-step simulation record (a hidden field, a history field or an
    /// `any` row: FR-146).
    NoRecords,
    /// The results are not one per record the refinement writes: the
    /// `Initial` record and one per step row.
    RecordCount {
        /// The records the refinement writes.
        expected: usize,
        /// The results given.
        given: usize,
    },
    /// The hypothesis items are not exactly the invariant clauses the
    /// refinement's records list, in their order.
    Hypotheses,
    /// The backend returned a result FR-468 gives no meaning for an
    /// `operation-contract` obligation (`tested`, `measured` or
    /// `declined`).
    Result {
        /// The record's request index.
        request_index: RequestIndex,
    },
}

/// FR-146: settle `item`'s records and the refinement's safety half under
/// `ctx`, whose bounds the certificate check and the Initial replay run
/// under.
///
/// # Errors
///
/// [`StepSimulationRefusal`] when the request's refinement writes no record,
/// when `item` does not give one result per record the refinement writes or
/// one hypothesis item per clause its records list, or when a record's
/// result has no FR-468 meaning.
#[implements("FR-146-AC-3", "FR-146-AC-8", "FR-289-AC-3", "FR-1051-AC-43")]
pub fn settle_step_simulations(
    item: StepSimulationItem<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<StepSimulationRecords, StepSimulationRefusal> {
    let StepSimulationItem {
        request,
        backend,
        records,
        certificate,
        hypotheses,
        certificate_limits,
        replay_initial,
        source_read,
        output_owner,
    } = item;
    let entries = request
        .package
        .checker_record()
        .refinement_emitting(&request.refinement)
        .map(|(_, facts)| facts.step_simulations())
        .filter(|entries| !entries.is_empty())
        .ok_or(StepSimulationRefusal::NoRecords)?;
    if records.len() != entries.len() {
        return Err(StepSimulationRefusal::RecordCount {
            expected: entries.len(),
            given: records.len(),
        });
    }
    let projection_bytes = records
        .len()
        .saturating_mul(std::mem::size_of::<super::step_input::StepRecordVerdict<'_>>())
        .saturating_add(
            hypotheses
                .len()
                .saturating_mul(std::mem::size_of::<super::step_input::HypothesisVerdict<'_>>()),
        );
    let _projection_storage = ctx
        .bounds()
        .poll()
        .and_then(|()| {
            ctx.builder()
                .reserve(filament_exact::length_amount(projection_bytes))
        })
        .map_err(|stop| StepSimulationRefusal::NativeConstruction(stop.into()))?;
    let mut verdicts = Vec::new();
    verdicts.try_reserve_exact(records.len()).map_err(|_| {
        StepSimulationRefusal::NativeConstruction(
            fsl_eval::simulation::ExpansionFailure::allocation(projection_bytes),
        )
    })?;
    verdicts.extend(records.iter().map(StepRecordResult::project));
    let mut hypothesis_views = Vec::new();
    hypothesis_views
        .try_reserve_exact(hypotheses.len())
        .map_err(|_| {
            StepSimulationRefusal::NativeConstruction(
                fsl_eval::simulation::ExpansionFailure::allocation(projection_bytes),
            )
        })?;
    for record in &hypotheses {
        ctx.bounds()
            .poll()
            .map_err(|stop| StepSimulationRefusal::NativeConstruction(stop.into()))?;
        hypothesis_views
            .push(super::step_input::hypothesis(record).ok_or(StepSimulationRefusal::Hypotheses)?);
    }
    let certification = certify_step_records(
        request,
        certificate.as_ref(),
        &certificate_limits,
        ctx,
        output_owner,
    )
    .map_err(StepSimulationRefusal::Certification)?;
    let settled = settle_step_records(
        &verdicts,
        certification,
        &hypothesis_views,
        source_read,
        replay_initial,
        ctx,
    )?;
    drop(verdicts);
    drop(hypothesis_views);
    drop(_projection_storage);
    let super::step_safety::StepRecordsSettlement {
        records: settlements,
        safety,
        output_owner,
        safety_basis,
        safety_truth,
        storage: _settlement_storage,
    } = settled;
    let record_bytes = records
        .len()
        .saturating_mul(std::mem::size_of::<StepSimulationRecord>());
    let record_storage = ctx
        .builder()
        .reserve(filament_exact::length_amount(record_bytes))
        .map_err(|stop| StepSimulationRefusal::NativeConstruction(stop.into()))?;
    let mut output = Vec::new();
    output.try_reserve_exact(records.len()).map_err(|_| {
        StepSimulationRefusal::NativeConstruction(
            fsl_eval::simulation::ExpansionFailure::allocation(record_bytes),
        )
    })?;
    for (original, decision) in records.into_iter().zip(settlements) {
        output.push(original.materialize(decision.into_generated(), &backend));
    }
    Ok(StepSimulationRecords {
        records: output,
        _record_storage: record_storage,
        safety,
        safety_basis,
        safety_truth,
        output_owner,
        hypotheses,
    })
}
