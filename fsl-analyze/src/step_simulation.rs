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

use filament_exact::{Cancel, NodeKey};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::{
    certify_step_records, settle_step_records, CertificateCheckLimits, RefinementSmtCertificate,
    RefinementTraceSettlement, ReplayRefusal, StepCertificationError, StepRecordVerdict,
    StepSafety, StepSimulationSettlement, TerminalRecord, TerminalValue,
};

/// One per-step simulation record as the routing settled it: its request
/// index and the FR-331 result its candidate backend returned, `None` when
/// no candidate settled it (V-8).
#[derive(Debug)]
pub struct StepRecordResult {
    /// The record's request index.
    pub request_index: RequestIndex,
    /// The backend's result for it.
    pub result: Option<TerminalValue>,
}

/// The replay of a counterexample to the `Initial` record (FR-145), which
/// in production is `replay_refinement_trace` over the counterexample's
/// initial state.
pub type InitialReplayFn<'a> =
    dyn FnOnce() -> Result<RefinementTraceSettlement, ReplayRefusal> + 'a;

/// A refinement's per-step simulation records, settled from the SMT backend.
pub struct StepSimulationItem<'a> {
    /// The refinement and its two subjects, for FR-315's queries.
    pub request: &'a fsl_replay::RefinementSmtRequest<'a>,
    /// The backend that decided the records.
    pub backend: BackendId,
    /// The `Initial` record's result, then each step row's in declaration order.
    pub records: Vec<StepRecordResult>,
    /// The backend's certificate for the refinement, when it returned one.
    pub certificate: Option<RefinementSmtCertificate>,
    /// Each hypothesis item: the invariant clause's node and its item's
    /// result, in the records' `hypotheses` order (FR-146: every record of a
    /// refinement lists the same clauses, ascending by node key).
    pub hypotheses: Vec<(NodeKey, TerminalValue)>,
    /// The certificate checker's budgets.
    pub certificate_limits: CertificateCheckLimits,
    /// Replays a counterexample to the `Initial` record.
    pub replay_initial: Box<InitialReplayFn<'a>>,
}

/// The records and the safety half, settled.
#[derive(Debug)]
pub struct StepSimulationRecords {
    /// One terminal record per per-step simulation record, in `records`
    /// order.
    pub records: Vec<TerminalRecord>,
    /// The original safety half, either an indexed row or its distinct settlement.
    safety: StepSafety,
    /// The actual native basis of the selected safety settlement.
    safety_basis: fsl_replay::SettlementBasis,
    /// The actual native truth of the selected safety settlement.
    safety_truth: fsl_replay::Truth,
    /// The one request owner used to fund shared incomplete causes and their
    /// later per-row wire projections.
    output_owner: OutputAdmission,
}

/// The safety half, borrowing its original terminal value from the settled rows.
#[derive(Debug)]
pub struct StepSimulationSafety<'a> {
    /// The original native value of the selected safety settlement.
    pub value: &'a TerminalValue,
    /// Its original native settlement basis.
    pub basis: fsl_replay::SettlementBasis,
    /// Its original native truth.
    pub truth: fsl_replay::Truth,
}

impl StepSimulationRecords {
    /// Borrow the selected row's original safety value and native metadata.
    pub fn safety(&self) -> StepSimulationSafety<'_> {
        let value = match &self.safety {
            StepSafety::Record(index) => self.records[*index].value(),
            StepSafety::Settlement(settlement) => &settlement.value,
        };
        StepSimulationSafety {
            value,
            basis: self.safety_basis,
            truth: self.safety_truth,
        }
    }

    /// Convert the settled terminal records into the existing FR-331 item
    /// wire values, charging each row to the same originating request owner.
    pub fn into_outcome_items(
        mut self,
    ) -> Result<(Vec<serde_json::Value>, StepSimulationSettlement), fsl_replay::CauseCodecError>
    {
        let items = self
            .records
            .iter()
            .map(|record| {
                fsl_replay::OutcomeItem::wire_from_terminal_using(record, &mut self.output_owner)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let safety = match self.safety {
            StepSafety::Settlement(settlement) => settlement,
            StepSafety::Record(index) => StepSimulationSettlement {
                value: self
                    .records
                    .into_iter()
                    .nth(index)
                    .expect("the provider selected an original retained row")
                    .into_value(),
                basis: self.safety_basis,
                truth: self.safety_truth,
            },
        };
        Ok((items, safety))
    }
}

/// Why the records could not be settled.
#[derive(Debug)]
pub enum StepSimulationRefusal {
    /// The original native certificate query construction failed physically.
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// Replay materialization or request-owned settlement was refused.
    Settlement(fsl_replay::ModelCheckSettlementError),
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
/// `cancel`, which stops only the certificate check.
///
/// # Errors
///
/// [`StepSimulationRefusal`] when the request's refinement writes no record,
/// when `item` does not give one result per record the refinement writes or
/// one hypothesis item per clause its records list, or when a record's
/// result has no FR-468 meaning.
pub fn settle_step_simulations(
    item: StepSimulationItem<'_>,
    cancel: &Cancel,
) -> Result<StepSimulationRecords, StepSimulationRefusal> {
    let StepSimulationItem {
        request,
        backend,
        mut records,
        certificate,
        hypotheses,
        certificate_limits,
        replay_initial,
    } = item;
    let entries = request
        .package
        .graph()
        .refinements()
        .iter()
        .find(|refinement| {
            refinement
                .v2_emission()
                .is_ok_and(|emission| emission.identity == request.refinement)
        })
        .map(|refinement| refinement.step_simulations())
        .filter(|entries| !entries.is_empty())
        .ok_or(StepSimulationRefusal::NoRecords)?;
    if records.len() != entries.len() {
        return Err(StepSimulationRefusal::RecordCount {
            expected: entries.len(),
            given: records.len(),
        });
    }
    let clauses: Vec<_> = hypotheses
        .iter()
        .map(|(clause, _)| clause.clone())
        .collect();
    if entries
        .iter()
        .any(|entry| entry.record().hypotheses != clauses)
    {
        return Err(StepSimulationRefusal::Hypotheses);
    }
    let rows = entries.len() - 1;
    let output_owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: request.concrete_limits.meter.work_units,
        output_bytes: request.concrete_limits.emit.output_bytes,
    });
    let verdicts = records
        .iter_mut()
        .map(|record| match record.result.take() {
            None => Ok(StepRecordVerdict::NoCandidate),
            Some(value) => {
                StepRecordVerdict::of_backend(value).ok_or(StepSimulationRefusal::Result {
                    request_index: record.request_index,
                })
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    let certification = certify_step_records(
        request,
        certificate.as_ref(),
        rows,
        &certificate_limits,
        cancel,
        output_owner,
    )
    .map_err(StepSimulationRefusal::Certification)?;
    let settled = settle_step_records(verdicts, certification, &hypotheses, replay_initial)
        .map_err(StepSimulationRefusal::Settlement)?;
    let safety_basis = settled.safety().basis;
    let safety_truth = settled.safety().truth;
    let fsl_replay::StepRecordsSettlement {
        records: settlements,
        safety,
        output_owner,
    } = settled;
    Ok(StepSimulationRecords {
        records: settlements
            .into_iter()
            .zip(&records)
            .map(|(settlement, record)| {
                settlement.into_terminal(record.request_index, backend.clone())
            })
            .collect(),
        safety,
        safety_basis,
        safety_truth,
        output_owner,
    })
}
