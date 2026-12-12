// SPDX-License-Identifier: AGPL-3.0-or-later
//! The refinement rows, objects and failure forms a counterexample or proof
//! result names, and the settlement of their replay; the checker that finds
//! them is `refinement`.

use crate::proof_result::assumption_witness::ProtocolAssumptionWitness;
use crate::result::terminal_data::ReachedLimit;
use crate::result::DisagreementCause;
use filament_checked::key::DeclarationKey;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::fairness::FairnessConstraint;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::Value as JsonValue;

/// An object of a population, by the population and the object's key.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ObjectKey {
    /// The object's population.
    pub population: DeclarationKey,
    /// The object's key in that population.
    pub key: String,
}

/// The mapping row a failure is about (FR-140 `MappingRowRef`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MappingRowRef {
    /// A visible field row of an object row.
    Field {
        /// The abstract object type the row is of.
        object_type: DeclarationKey,
        /// The abstract field the row defines.
        field: DeclarationKey,
    },
    /// The object map itself: the object row of a concrete object's
    /// most-specific type, which names the abstract type it maps to.
    Object {
        /// The concrete most-specific type.
        concrete_type: DeclarationKey,
    },
    /// An expression of a `step` row, evaluated over the concrete pre-state.
    Argument {
        /// The concrete operation the row is for.
        operation: DeclarationKey,
        /// The expression.
        argument: StepArgument,
    },
    /// The update of a history field by one concrete operation (FR-138).
    History {
        /// The concrete object type the field is added to.
        object_type: DeclarationKey,
        /// The history field.
        field: String,
        /// The concrete operation whose update it is.
        operation: DeclarationKey,
    },
}

/// Which expression of an abstract-operation `step` row.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StepArgument {
    /// The receiver.
    Receiver,
    /// The abstract parameter at this zero-based position; a `_` argument
    /// has no expression.
    Parameter(usize),
}

/// The first check that rejected an abstract transition identity (RS-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StepRejection {
    /// The named effective precondition is false at the pre-state.
    Precondition {
        /// The first false clause, by ascending name.
        clause: String,
    },
    /// The frame decision refuses the pair of states.
    Frame {
        /// The refusal's catalog code.
        code: CatalogCode,
    },
    /// No result makes the effective postcondition true.
    Postcondition,
}

/// A refinement counterexample's failure (ADR-020 RC-1).
///
/// The first five are safety failures, a finite prefix ending at the failing
/// step; `Divergence` and `AbstractUnfair` are liveness failures, a lasso
/// that is fair under `F_C` (FR-143).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RefinementFailure {
    /// RS-2: the concrete initial state maps to no abstract initial state.
    InitialNotAbstract {
        /// The index of the initial state in the concrete subject's list.
        initial: usize,
    },
    /// RS-3: a `stutter` step changed the mapped state.
    StutterChanged {
        /// The position of the step's post-state.
        position: u64,
    },
    /// RS-4: the abstract transition identity the step row names was
    /// rejected.
    AbstractStepRejected {
        /// The position of the step's post-state.
        position: u64,
        /// The first rejected identity in canonical order.
        transition: ModelTransition,
        /// The first check that rejected it.
        cause: StepRejection,
    },
    /// RS-5: no stutter and no abstract transition matches the step, or the
    /// candidate set after it is empty.
    NoAbstractMatch {
        /// The position of the step's post-state.
        position: u64,
    },
    /// FR-900: no auxiliary-clock valuation satisfies the mapped
    /// abstract operation's guard.
    AbstractClockGuard {
        /// The position of the concrete step's post-state.
        position: u64,
        /// The abstract operation whose clock guard is false.
        operation: String,
    },
    /// FR-900: the mapped abstract state leaves a time invariant during a
    /// concrete delay.
    AbstractTimeInvariant {
        /// The concrete step whose delay crosses the invariant boundary.
        position: u64,
        /// The abstract model whose mapped state violates the invariant.
        model: String,
    },
    /// A mapping row or step-row argument evaluated undefined (RE-5;
    /// FSpec FR-379's seventh kind).
    Undefined {
        /// The position of the step's post-state; 0 for an initial state.
        position: u64,
        /// The row.
        row: MappingRowRef,
    },
    /// A contract conjunction of the concrete or the abstract model has no
    /// value at a reachable state (ADR-018 UE-6, ADR-020 RE-5): the
    /// refinement is refuted, not undecided.
    UndefinedContract {
        /// The position of the state whose conjunction has no value, or of
        /// the step's post-state when the abstract guard is the one.
        position: u64,
        /// The `pre` or `post` clause's name.
        clause: String,
    },
    /// RS-7: an `F_A` constraint is enabled at every mapped state of a lasso
    /// whose loop has only `stutter` steps, the concrete terminal stutter
    /// included, and no step of it takes the constraint.
    Divergence {
        /// The violated constraint of `F_A`, absent for protocol
        /// observable-divergence checks that are independent of fairness.
        constraint: Option<FairnessConstraint>,
        /// The visible abstract protocol step class enabled throughout an
        /// observable-divergence loop, when this is a protocol failure.
        protocol_class: Option<String>,
    },
    /// An `F_A` constraint is enabled at every mapped state of a lasso whose
    /// loop takes abstract steps, and no step of it takes the constraint.
    AbstractUnfair {
        /// The violated constraint of `F_A`.
        constraint: FairnessConstraint,
    },
    /// The hidden candidate graph has no run satisfying this abstract
    /// fairness constraint along the concrete lasso (FR-899).
    HiddenUnfair {
        /// The first violated constraint of `F_A` in source order.
        constraint: FairnessConstraint,
    },
    /// FR-379: a concrete protocol refinement refuses a label that every
    /// stable abstract candidate enables.
    RefusalNotPermitted {
        /// The position of the state, equal to the concrete prefix length.
        position: u64,
        /// The canonical visible label refused by the concrete state.
        label: ObservationLabel,
    },
    /// FR-379: concrete and abstract terminal success disagree.
    TerminalSuccessMismatch {
        /// The position of the state, equal to the concrete prefix length.
        position: u64,
        /// Which side alone marks terminal success.
        direction: TerminalSuccessDirection,
    },
}

/// FR-379's full observation label for protocol refinement refusal checks.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ObservationLabel {
    /// The alias-free FR-432 spelling of the protocol step class.
    pub step: String,
    /// The complete binder record in effective field order.
    pub binder: Vec<ObservationField>,
}

/// One field/value entry in an [`ObservationLabel`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ObservationField {
    /// The checked field name.
    pub field: String,
    /// The full typed value in FR-181's canonical representation.
    pub value: JsonValue,
}

/// Which side alone has terminal success at a product state.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TerminalSuccessDirection {
    /// The concrete model is terminal success; no abstract candidate is.
    ConcreteOnly,
    /// Every abstract candidate is terminal success; concrete is not.
    AbstractOnly,
}

impl RefinementFailure {
    /// The position the failure is at: 0 for a failed initial state, and
    /// `None` for a liveness failure, which is a lasso and no one position.
    pub fn position(&self) -> Option<u64> {
        match self {
            Self::InitialNotAbstract { .. } => Some(0),
            Self::StutterChanged { position }
            | Self::AbstractStepRejected { position, .. }
            | Self::NoAbstractMatch { position }
            | Self::AbstractClockGuard { position, .. }
            | Self::AbstractTimeInvariant { position, .. }
            | Self::Undefined { position, .. }
            | Self::UndefinedContract { position, .. }
            | Self::RefusalNotPermitted { position, .. }
            | Self::TerminalSuccessMismatch { position, .. } => Some(*position),
            Self::Divergence { .. } | Self::AbstractUnfair { .. } | Self::HiddenUnfair { .. } => {
                None
            }
        }
    }
}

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
    original: std::sync::Arc<RefinementTraceSettlement>,
}

impl RetainedRefinementReplayParity {
    /// Borrow the disagreement from the checked original settlement.
    #[implements("FR-630-AC-14")]
    pub fn cause(&self) -> &DisagreementCause {
        match self.original.as_ref() {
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
        original: std::sync::Arc<RefinementTraceSettlement>,
    ) -> Result<Self, std::sync::Arc<RefinementTraceSettlement>>;
}

impl RetainedRefinementReplayParityExt for RetainedRefinementReplayParity {
    #[implements("FR-630-AC-14")]
    fn new(
        original: std::sync::Arc<RefinementTraceSettlement>,
    ) -> Result<Self, std::sync::Arc<RefinementTraceSettlement>> {
        if matches!(
            original.as_ref(),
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
