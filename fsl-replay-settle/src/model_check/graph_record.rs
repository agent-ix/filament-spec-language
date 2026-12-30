// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native state-graph records issued only by their owning settlement.

use std::sync::Arc;

use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::proof_result::state_graph_record::{GraphUndefined, RunEnd};
use fsl_replay_base::proof_result::transfer_context::TransferContextInput;
use fsl_replay_base::proof_result::verdict_label::{Execution, ResultLabel, Truth};
use fsl_replay_base::proof_result::{InconclusiveCause, SettlementBasis, TerminalValue};
use fsl_replay_base::result::terminal_data::{IncompleteCause, ModelCheckLimit};
use ix_trace_rs::implements;

use super::graph_settle::{record_of, StateGraphMethod};
use super::settle::row_inconclusive;

/// One closed state-graph item's original native settlement and metadata.
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::model_check::graph_settle::{StateGraphRecord, StateGraphMethod};
/// use fsl_replay_base::proof_result::{ProofBasis, Certification};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn supplied(method: &StateGraphMethod) {
///     let _ = StateGraphRecord::proved(ProofBasis::Exhaustive, Certification::Certified, method, 1);
/// }
/// ```
///
/// ```compile_fail,E0616
/// use fsl_replay_settle::model_check::graph_settle::StateGraphRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn relabel(mut record: StateGraphRecord) { record.value = TerminalValue::Refuted; }
/// ```
///
/// ```compile_fail,E0451
/// use fsl_replay_settle::model_check::graph_settle::StateGraphRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn shared(original: StateGraphRecord) -> StateGraphRecord {
///     StateGraphRecord { value: TerminalValue::Shared(std::sync::Arc::new(TerminalValue::Refuted)), ..original }
/// }
/// ```
///
/// ```
/// use fsl_replay_settle::model_check::graph_settle::StateGraphRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn observe(record: &StateGraphRecord) -> &TerminalValue { record.value() }
/// ```
#[derive(Debug)]
#[implements("FR-289-AC-3")]
pub struct StateGraphRecord {
    pub(crate) value: TerminalValue,
    pub(crate) state_constraint: bool,
    pub(crate) label: ResultLabel,
    pub(crate) basis: SettlementBasis,
    pub(crate) execution: Execution,
    pub(crate) truth: Truth,
    pub(crate) method: &'static str,
    pub(crate) max_depth: Option<u64>,
    pub(crate) limits: [(ModelCheckLimit, u64); 3],
    pub(crate) seed: u64,
    pub(crate) witness_samples: u64,
    pub(crate) walks_stopped: u64,
    pub(crate) end: Option<RunEnd>,
    pub(crate) undefined: Option<GraphUndefined>,
    pub(crate) independently_checked: bool,
    pub(crate) replay_reproduced: bool,
    pub(crate) transfer_context: Option<Arc<TransferContextInput>>,
}

impl StateGraphRecord {
    /// A run that admitted no decisive instance. This cannot issue a refutation.
    #[implements("FR-289-AC-3")]
    pub fn inconclusive(
        cause: InconclusiveCause,
        method: &StateGraphMethod,
        witness_samples: u64,
    ) -> Self {
        let mut record = record_of(row_inconclusive(cause), 0, method, None, None);
        record.witness_samples = witness_samples;
        record
    }

    /// The unchanged terminal value.
    #[implements("FR-289-AC-3")]
    pub fn value(&self) -> &TerminalValue {
        &self.value
    }
    /// Whether the original run used its state constraint.
    pub fn state_constraint(&self) -> bool {
        self.state_constraint
    }
    /// The result label.
    pub fn label(&self) -> ResultLabel {
        self.label
    }
    /// The settlement basis.
    pub fn basis(&self) -> SettlementBasis {
        self.basis
    }
    /// Whether the independent check returned a verdict.
    pub fn independently_checked(&self) -> bool {
        self.independently_checked
    }
    /// Whether replay reproduced the original evidence.
    pub fn replay_reproduced(&self) -> bool {
        self.replay_reproduced
    }
    /// The execution status.
    pub fn execution(&self) -> Execution {
        self.execution
    }
    /// The truth status.
    pub fn truth(&self) -> Truth {
        self.truth
    }
    /// The actual run method.
    pub fn method(&self) -> &'static str {
        self.method
    }
    /// Identify an already settled result whose producer used the exact
    /// symbolic bounded Possible method.
    #[must_use]
    #[implements("FR-628-AC-6")]
    pub fn with_symbolic_possible_method(mut self) -> Self {
        self.method = fsl_replay_base::model_check::state_graph::SYMBOLIC_POSSIBLE_METHOD;
        self
    }
    /// The actual search horizon.
    pub fn max_depth(&self) -> Option<u64> {
        self.max_depth
    }
    /// The run's original numeric limits.
    pub fn limits(&self) -> &[(ModelCheckLimit, u64); 3] {
        &self.limits
    }
    /// The common stop record, when the run stopped at a bound, deadline or cancellation.
    pub fn stop(&self) -> Option<&StopRecord> {
        if let TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) = &self.value {
            return Some(stop);
        }
        // A record whose well-definedness went unchecked keeps its verdict
        // value and states the stop on the run's end.
        match &self.end {
            Some(RunEnd::Stopped(stop)) => Some(stop),
            Some(RunEnd::StoppedShared { stop }) => Some(stop.as_ref().as_ref()),
            _ => None,
        }
    }
    /// The original phase-zero seed.
    pub fn seed(&self) -> u64 {
        self.seed
    }
    /// The original phase-zero walks per initial state.
    pub fn witness_samples(&self) -> u64 {
        self.witness_samples
    }
    /// The original stopped-walk count.
    pub fn walks_stopped(&self) -> u64 {
        self.walks_stopped
    }
    /// The unchanged native run end.
    pub fn end(&self) -> Option<&RunEnd> {
        self.end.as_ref()
    }
    /// The independently reproduced undefined reading.
    pub fn undefined(&self) -> Option<&GraphUndefined> {
        self.undefined.as_ref()
    }

    /// Retain this closed record's original value and checked context for its
    /// terminal row. Return the same record and native denial on refusal.
    #[implements("FR-289-AC-3", "FSpec-FR-331-AC-87", "FR-1030-AC-13")]
    pub fn retain_terminal(
        mut self,
        index: RequestIndex,
        backend: BackendId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(crate::TerminalRecord, Self), Box<(Self, filament_exact::Stop)>> {
        match self.value.try_split_for_retention(bounds, storage) {
            Ok((native, terminal)) => {
                self.value = native;
                let terminal = crate::settling::checked_record_value(index, backend, terminal);
                let terminal = crate::settling::retain_transfer_context(
                    terminal,
                    self.transfer_context.clone(),
                );
                Ok((terminal, self))
            }
            Err((original, failure)) => {
                self.value = original;
                Err(Box::new((self, failure)))
            }
        }
    }
}

impl fsl_replay_base::instance_records::InstanceRecord for StateGraphRecord {
    fn terminal_value(&self) -> &TerminalValue {
        &self.value
    }
    #[implements("FR-621-AC-25")]
    fn state_constraint(&self) -> bool {
        self.state_constraint
    }
}
