// SPDX-License-Identifier: AGPL-3.0-or-later
//! The refinement rows, objects and failure forms a counterexample or proof
//! result names, and the settlement of their replay; the checker that finds
//! them is `refinement`.

use crate::model_check::counterexample::{MappingRowRef, ObjectKey, RefinementFailure};
use crate::proof_result::assumption_witness::ProtocolAssumptionWitness;
use crate::result::terminal_data::ReachedLimit;
use crate::result::DisagreementCause;
use filament_checked::key::DeclarationKey;
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

/// FR-145's settlement of a refinement counterexample's replay.
#[derive(Debug)]
pub enum RefinementTraceSettlement {
    /// `reproduced-with-evaluated-witness`: replay reached the recorded
    /// failure.
    Reproduced {
        /// The failure it reproduced.
        failure: RefinementFailure,
        /// The abstract state each position maps to, from position 0 to the
        /// failing position, the failing one included when it maps.
        mapped: Vec<ModelState>,
    },
    /// `inconclusive`, `ReplayParity`: replay disagrees with the engine.
    Inconclusive(DisagreementCause),
    /// A run budget stopped the replay: V-7 with the limit and its value
    /// (FR-145-AC-6), never `ReplayParity`.
    Stopped(ReachedLimit),
}

/// The original inconclusive replay shared with its native report.
/// Cloning this handle never copies the settlement or its disagreement.
#[derive(Clone, Debug)]
pub struct RetainedRefinementReplayParity {
    original: super::SharedOutput<RefinementTraceSettlement>,
}

impl RetainedRefinementReplayParity {
    /// Borrow the disagreement from the checked original settlement.
    #[implements("FR-630-AC-14")]
    pub fn cause(&self) -> &DisagreementCause {
        match self.original.as_ref().as_ref() {
            RefinementTraceSettlement::Inconclusive(cause) => cause,
            _ => unreachable!("the retained source was checked before construction"),
        }
    }
}

/// Internal operations on [`RetainedRefinementReplayParity`] used by higher replay layers.
#[doc(hidden)]
pub trait RetainedRefinementReplayParityExt: Sized {
    /// Check an already shared source without allocating. The source owner
    /// must admit its storage before creating the Arc. This constructor does
    /// not allocate or charge an owner. Other variants are returned unchanged
    /// rather than reclassified as replay parity.
    fn new(
        original: super::SharedOutput<RefinementTraceSettlement>,
    ) -> Result<Self, super::SharedOutput<RefinementTraceSettlement>>;
}

impl RetainedRefinementReplayParityExt for RetainedRefinementReplayParity {
    #[implements("FR-630-AC-14")]
    fn new(
        original: super::SharedOutput<RefinementTraceSettlement>,
    ) -> Result<Self, super::SharedOutput<RefinementTraceSettlement>> {
        if matches!(
            original.as_ref().as_ref(),
            RefinementTraceSettlement::Inconclusive(_)
        ) {
            Ok(Self { original })
        } else {
            Err(original)
        }
    }
}

/// Why a row evaluation gave no value and no refutation (ADR-020 RE-4).
#[derive(Debug)]
pub enum EvalFailure {
    /// The evaluator refused the row or ran out of meter.
    Evaluation(Box<ClauseOutcome>),
    /// No object row names the concrete object's most-specific type.
    UnmappedType(DeclarationKey),
    /// A history update's value lies outside the field's declared type
    /// (FR-138).
    OutOfType,
}

/// A mapping row that is refused or incomplete (FR-140 `MappingUndetermined`).
#[derive(Debug)]
pub struct MappingUndetermined {
    /// The row the mapping could not evaluate.
    pub row: MappingRowRef,
    /// The concrete object it was evaluated for.
    pub object: Option<ObjectKey>,
    /// Why.
    pub cause: EvalFailure,
}

/// Why a step check is undetermined (ADR-020 RE-4).
#[derive(Debug)]
pub enum Undetermined {
    /// A mapping row or step-row argument was refused or incomplete.
    Mapping(Box<MappingUndetermined>),
    /// A contract conjunction of the abstract model could not be decided.
    UndecidedSuccessor,
    /// FR-148 could not establish its environment-assumption relation.
    ProtocolAssumptionNotEstablished(Box<ProtocolAssumptionWitness>),
}
