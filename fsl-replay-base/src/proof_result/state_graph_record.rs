// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rank-0 state-graph result data shared by engine settlement and envelopes.

use std::sync::Arc;

use filament_checked::model::state_graph::PredicateRole;
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_eval::simulation::StateKey;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use ix_trace_rs::implements;

use crate::proof_result::verdict_label::{Execution, ResultLabel, Truth};
use crate::proof_result::{SettlementBasis, TerminalValue};
use crate::result::terminal_data::IncompleteCause;
use crate::result::terminal_data::{ModelCheckLimit, ReachedLimit};

/// How an exploration ended (FR-167).
#[derive(Debug)]
pub enum RunEnd {
    /// The frontier emptied.
    Completed,
    /// A limit or a cancellation stopped the run.
    Stopped {
        /// `ResourceExhausted` for a limit, `Cancelled` for a cancellation.
        cause: IncompleteCause,
        /// The limit reached; `None` for a cancellation or a stop no named
        /// limit caused.
        limit: Option<ReachedLimit>,
    },
    /// The same original stop retained by sibling instances and terminal rows.
    StoppedShared {
        /// The original cause in request-admitted storage.
        cause: Arc<IncompleteCause>,
        /// The limit reached, if the stop names one.
        limit: Option<ReachedLimit>,
    },
}

impl RunEnd {
    /// Admit one original stop for sharing, retaining an already shared handle
    /// without allocating or charging the request again. Completed ends stay inline.
    ///
    /// # Errors
    /// Returns the untouched native end and the actual admission failure.
    #[implements("FR-169-AC-8", "FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Admission denial returns the original native end without allocation"
    )]
    pub fn try_into_shared(
        self,
        output: &mut OutputAdmission,
    ) -> Result<Self, (Self, OutputAdmissionFailure)> {
        let Self::Stopped { cause, limit } = self else {
            return Ok(self);
        };
        let bytes = Self::shared_stop_bytes();
        if let Err(failure) = output.admit_output_materialization(bytes) {
            return Err((Self::Stopped { cause, limit }, failure));
        }
        Ok(Self::StoppedShared {
            cause: Arc::new(cause),
            limit,
        })
    }

    #[implements("FSpec-FR-331-AC-87")]
    pub(crate) fn shared_stop_bytes() -> usize {
        std::alloc::Layout::new::<(
            std::sync::atomic::AtomicUsize,
            std::sync::atomic::AtomicUsize,
        )>()
        .extend(std::alloc::Layout::new::<IncompleteCause>())
        .expect("Arc header and native incomplete cause fit address space")
        .0
        .pad_to_align()
        .size()
    }
}

/// FSpec FR-391's `where` and `cause` of an undefined evaluation of a claim
/// predicate or of one of the subject's expressions (ADR-022 GV-7).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GraphUndefined {
    /// The claim predicate that has no value; absent for an undefined
    /// transition guard, terminal predicate, or state constraint (FR-170).
    pub predicate: Option<PredicateRole>,
    /// The transition whose guard has no value, when this names a guard.
    pub transition: Option<filament_semantic_value::model_transition::ModelTransition>,
    /// The `filament.simulation.state-key/v1` state key of the node.
    pub state_key: StateKey,
    /// The expression with no value, when the evaluator located it.
    pub locus: Option<Location>,
    /// The catalogued reason.
    pub cause: UndefinedCause,
}

impl GraphUndefined {
    /// Whether `found` is this evaluation's cause. FSpec FR-391 writes a cause
    /// as its catalogued reason only, so two causes agree when their reasons
    /// do; a family record's `fields` are not on the wire.
    #[must_use]
    pub fn has_cause(&self, found: &UndefinedCause) -> bool {
        crate::shared_wire::diagnostic::undefined_reason(&self.cause)
            == crate::shared_wire::diagnostic::undefined_reason(found)
    }
}

/// One state-graph item instance's terminal record (FR-169 Outputs).
#[derive(Debug)]
pub struct StateGraphRecord {
    /// The terminal value.
    pub value: TerminalValue,
    /// Whether the run applied the state constraint selected in its request
    /// (FR-621-AC-25(k); the request member is specified by FR-160).
    pub state_constraint: bool,
    /// Its FSpec FR-360 label.
    pub label: ResultLabel,
    /// Its FSpec FR-243 basis.
    pub basis: SettlementBasis,
    /// The execution status.
    pub execution: Execution,
    /// The truth.
    pub truth: Truth,
    /// The settlement method: [`EXPLICIT_STATE`](crate::model_check::settle::EXPLICIT_STATE).
    pub method: &'static str,
    /// The search horizon, a method parameter and never a limit (FSpec
    /// FR-392).
    pub max_depth: Option<u64>,
    /// Each limit of the run with the value it used.
    pub limits: [(ModelCheckLimit, u64); 3],
    /// The limit the run, its replay or the certificate check reached.
    pub limit_reached: Option<ReachedLimit>,
    /// Phase 0's seed.
    pub seed: u64,
    /// Phase 0's walks per initial state.
    pub witness_samples: u64,
    /// The phase 0 walks `max_walk_steps` stopped (FR-166).
    pub walks_stopped: u64,
    /// How the run ended, which a `WellDefinednessUnchecked` record states.
    pub end: Option<RunEnd>,
    /// Where and why a claim predicate has no value, which a refuted
    /// `Undefined` record states (ADR-022 GV-7).
    pub undefined: Option<GraphUndefined>,
}
