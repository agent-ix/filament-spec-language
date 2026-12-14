// SPDX-License-Identifier: AGPL-3.0-or-later
//! Readable observations and checker-owned replay results.

use filament_checked::model::terminal::TerminalKeys;
use fsl_replay_base::model_check::replay::vocabulary::ModelTraceValue;
use fsl_replay_base::result::terminal_data::ReachedLimit;
use fsl_replay_base::result::wire::fairness::StrongFairnessHint;
use fsl_replay_base::result::DisagreementCause;
use ix_trace_rs::implements;

/// FR-128's settlement of a model counterexample's replay.
#[derive(Debug)]
pub enum ModelTraceObservation {
    /// `reproduced-with-evaluated-witness`.
    Reproduced {
        /// The evaluated value.
        value: ModelTraceValue,
        /// The counterexample's trace position.
        trace_position: Option<u64>,
    },
    /// `inconclusive`: the replay disagrees with the engine
    /// (`Verdicts`) or completed no value (`NoValue`).
    Inconclusive(DisagreementCause),
    /// Replay stopped on a semantic family incomplete result.
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
    /// The original semantic family stop already retained by its source owner.
    FamilyIncompleteShared(std::sync::Arc<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// A limit stopped the replay before it settled (FR-183 "WitnessExhausted"
    /// names `max_witness_set`): no result, which FR-182 settles V-7.
    Stopped {
        /// The limit and its value.
        reached: ReachedLimit,
        /// The count a counted budget reached, one past its value (FR-184).
        count: Option<u64>,
    },
}

/// A replay settlement constructed only by the independent checker.
///
/// An observation is readable but cannot be promoted to a checker settlement.
///
/// ```compile_fail,E0624
/// use fsl_replay_certificate_check::model_check::replay::{
///     ModelTraceObservation, ModelTraceSettlement, ModelTraceValue,
/// };
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-41")]
/// fn promote_observation() {
///     let _ = ModelTraceSettlement::new(ModelTraceObservation::Reproduced {
///         value: ModelTraceValue::Truth(false),
///         trace_position: None,
///     });
/// }
/// ```
#[derive(Debug)]
pub struct ModelTraceSettlement {
    observation: ModelTraceObservation,
}

impl ModelTraceSettlement {
    #[implements("FR-1051-AC-41")]
    pub(crate) fn new(observation: ModelTraceObservation) -> Self {
        Self { observation }
    }

    /// Inspect the completed replay without acquiring construction authority.
    #[implements("FR-1051-AC-41")]
    pub fn observation(&self) -> &ModelTraceObservation {
        &self.observation
    }

    /// Consume the checker settlement into its readable observation.
    #[implements("FR-1051-AC-41")]
    pub fn into_observation(self) -> ModelTraceObservation {
        self.observation
    }
}

/// The checker-owned result of a model or protocol replay.
///
/// ```compile_fail,E0451
/// use fsl_replay_certificate_check::model_check::replay::{
///     ModelTraceObservation, ModelTraceReplayResult, ModelTraceValue,
/// };
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-41")]
/// fn construct_result() {
///     let _ = ModelTraceReplayResult {
///         settlement: ModelTraceObservation::Reproduced {
///             value: ModelTraceValue::Truth(false),
///             trace_position: None,
///         },
///         hints: Vec::new(),
///         terminals: Default::default(),
///     };
/// }
/// ```
///
/// A consumer also cannot overwrite the checker's recorded observation.
///
/// ```compile_fail,E0616
/// use fsl_replay_certificate_check::model_check::replay::{
///     ModelTraceReplayResult, ModelTraceObservation,
/// };
/// use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-41")]
/// fn replace_result(mut result: ModelTraceReplayResult) {
///     result.settlement = ModelTraceObservation::Stopped {
///         reached: ReachedLimit { limit: ModelCheckLimit::MaxStates, value: 2 },
///         count: None,
///     };
/// }
/// ```
#[derive(Debug)]
pub struct ModelTraceReplayResult {
    pub(crate) settlement: ModelTraceObservation,
    pub(crate) hints: Vec<StrongFairnessHint>,
    pub(crate) terminals: TerminalKeys,
}

impl ModelTraceReplayResult {
    /// Inspect the settlement observation.
    #[implements("FR-1051-AC-41")]
    pub fn settlement(&self) -> &ModelTraceObservation {
        &self.settlement
    }

    /// The strong fairness hints in canonical operation order.
    #[implements("FR-1051-AC-41")]
    #[cfg(any(test, feature = "test-support"))]
    pub fn hints(&self) -> &[StrongFairnessHint] {
        &self.hints
    }

    /// Terminal identities under which replay classified the final state.
    #[implements("FR-1051-AC-41")]
    pub fn terminals(&self) -> &TerminalKeys {
        &self.terminals
    }

    /// Consume the result into observations without construction authority.
    #[implements("FR-1051-AC-41")]
    pub fn into_observations(
        self,
    ) -> (ModelTraceObservation, Vec<StrongFairnessHint>, TerminalKeys) {
        (self.settlement, self.hints, self.terminals)
    }
}
