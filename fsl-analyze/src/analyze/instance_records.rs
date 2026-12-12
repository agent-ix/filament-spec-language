// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-621 item reporting for claims with no admitted instance.

use fsl_replay::{
    Execution, InconclusiveCause, ResultLabel, RunStats, SettlementBasis, StateGraphMethod,
    StateGraphRecord, TerminalValue, Truth, EXPLICIT_STATE,
};
use ix_trace_rs::implements;

use super::items::BROKEN;
use super::{EngineReport, GraphReport, Refusal};

pub(crate) use fsl_engine_kernel::instance_records::combine_instance_records as decisive;

/// The report of an item with no instance to decide, which settles
/// inconclusive with `cause` and is never a fault (FR-621).
#[implements("FR-181-AC-11", "FSpec-FR-396-AC-14")]
pub(super) fn undecided(
    cause: InconclusiveCause,
    method: &StateGraphMethod,
    witness_samples: u64,
) -> EngineReport {
    let record = StateGraphRecord {
        value: TerminalValue::Inconclusive(cause),
        state_constraint: method.state_constraint,
        label: ResultLabel::Inconclusive,
        basis: SettlementBasis::Unsettled,
        execution: Execution::Completed,
        truth: Truth::Pending,
        method: EXPLICIT_STATE,
        max_depth: method.max_depth,
        limits: method.limits.used(),
        limit_reached: None,
        seed: method.seed,
        witness_samples,
        walks_stopped: 0,
        end: None,
        undefined: None,
    };
    EngineReport::StateGraph(Box::new(GraphReport {
        backend_instance: None,
        backend_counterexample: None,
        backend_evidence: None,
        record,
        instance: None,
        exploration: RunStats::default(),
        counterexample: None,
        evidence: None,
        certificate_document: None,
        checker: None,
    }))
}

/// The report of a single-existential item over its instances' `reports`, in
/// instance order: that of the instance [`decisive`] chooses. FSpec FR-393
/// `ItemEvidence`: a proved item's `evidence` is the array of every instance's
/// `witness` arm in that order; any other item keeps its one report's value,
/// so a refuted item holds one counterexample and no array.
#[implements("FSpec-FR-396-AC-12", "FSpec-FR-396-AC-13", "FR-181-AC-11")]
pub(super) fn single_existential_item(mut reports: Vec<GraphReport>) -> EngineReport {
    let records: Vec<_> = reports.iter().map(|report| &report.record).collect();
    let chosen = decisive(&records);
    let proved = records
        .get(chosen)
        .is_some_and(|record| matches!(record.value.native_value(), TerminalValue::Proved { .. }));
    if proved {
        // Every proof of an instance replayed a witness.
        let Some(arms) = reports
            .iter_mut()
            .map(|report| report.evidence.take())
            .collect::<Option<Vec<_>>>()
        else {
            return EngineReport::Refused(Refusal::Failed(BROKEN));
        };
        if let Some(report) = reports.get_mut(chosen) {
            report.evidence = Some(serde_json::Value::Array(arms));
        }
    }
    match reports.into_iter().nth(chosen) {
        Some(report) => EngineReport::StateGraph(Box::new(report)),
        None => EngineReport::Refused(Refusal::Failed(BROKEN)),
    }
}
