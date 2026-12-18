// SPDX-License-Identifier: AGPL-3.0-or-later
//! The values `check_initial` and `check_step` return (FR-141): the steps a
//! passing check took, the protocol paths they hold and the verdict. The
//! checks that build them stay at the certificate rank. The impls here walk
//! the stored shape or read it; none decides a verdict.

use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;

use crate::certificate::simulation::vocabulary::{ProtocolCandidate, ProtocolTrace, Taken};
use crate::model_check::counterexample::RefinementFailure;
use crate::model_check::counterexample::UndefinedEvaluation;
use crate::proof_result::refinement_values::Undetermined;
use crate::refinement::step::vocabulary::RefinementPosition;
use crate::result::terminal_data::ReachedLimit;

/// What `check_step` returns: the verdict and the number of abstract
/// transition identities it judged or expanded, which FR-142 adds to the
/// run's `max_transitions`.
#[derive(Debug)]
pub struct StepResult {
    /// The verdict.
    pub verdict: StepVerdict,
    /// The abstract transitions judged or expanded.
    pub abstract_successors: u64,
}

/// What deciding one concrete initial state or step gave (FR-141).
#[derive(Debug)]
pub enum StepVerdict {
    /// The request was cancelled at a nested admission checkpoint.
    Cancelled(filament_exact::CancelCause),
    /// Original physical native construction failure, with its requested
    /// bytes and no configured limit or refinement verdict.
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// The initial state or step is an abstract one.
    Passes {
        /// The position after it.
        post: Box<RefinementPosition>,
        /// Which abstract steps it took.
        taken: Box<Taken>,
    },
    /// The refinement does not hold at it.
    Fails(Box<RefinementFailure>),
    /// A mapping row or step-row argument evaluated undefined: the
    /// refinement is refuted here (ADR-020 RE-5).
    Undefined(Box<UndefinedEvaluation>),
    /// The check could not decide.
    Undetermined(Undetermined),
    /// A protocol transition's checked contract was undetermined while
    /// closing an admitted protocol step; retain the candidate-specific
    /// trace so the product can build a paired relation witness.
    ProtocolContractUndetermined {
        /// The candidate whose successor contract could not be evaluated.
        candidate: Box<ProtocolCandidate>,
        /// The operation transition whose checked contract was undetermined.
        transition: ModelTransition,
        /// The exact checked contract clause that was undefined.
        clause: String,
        /// The candidate-specific path from the product's protocol candidate.
        trace: Box<ProtocolTrace>,
    },
    /// A run budget stopped the check: the evaluation meter, the candidate
    /// bound, or a result domain too large to order. It is no fault of FSL
    /// and no verdict; the run stops (FR-142).
    Stopped(ReachedLimit),
    /// An internal fault of the evaluator, or of the calling engine code
    /// that passed a system that is not the refinement's own. It is not a
    /// verdict: the item settles `failed` (FSpec FR-383).
    Fault(InternalFault),
}
