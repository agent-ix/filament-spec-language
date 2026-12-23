// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-176 (ADR-023 HC-1): the seams through which the self-composition
//! product reads a hyper clause's letters and its `match` block.
//!
//! The product reads a hyper clause's `holds` atoms and `match` conjuncts
//! through these two traits, as a temporal clause's atoms are read through
//! [`crate::model_subject::ModelLetters`]. [`super::CheckedHyperLetters`] and
//! [`super::CheckedStepMatch`] are the production implementations: the
//! caller's seam to the one clause evaluator (FR-107), over the nodes S3
//! lowered (FR-487).

use filament_exact::{ObjectReference, Stop};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;

use filament_checked::model::temporal::FormulaNodeId;
use fsl_semantics::model::key::PopulationKey;

use crate::context::EvalContext;
use crate::model_subject::{AtomStop, ModelInstance};
use crate::simulation::model::ClauseOutcome;
use crate::simulation::model::ModelSimState;
use crate::temporal::{AtomReading, UndefinedCause};

/// One object parameter of the clause bound to a key of its population's
/// universe (ADR-023 HS-3): within an instance, `parameter` denotes the object
/// with that key in every trace of its alias.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParameterBinding {
    /// The parameter's name.
    pub parameter: String,
    /// The population and key it is bound to.
    pub instance: ModelInstance,
}

/// The step a component took into a joint position: the label a `match`
/// conjunct reads (ADR-023 HS-5).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StepLabel<'a> {
    /// An operation of the component's model: `t.step.op`, `t.step.receiver`
    /// and `t.step.O.p` read its identity.
    Operation(&'a ModelTransition),
    /// The stutter step of a terminal component (ADR-018 SM-4).
    Stutter,
    /// No step: the component's closed finite trace (FR-173 "Event-position
    /// form") has ended before this joint step. A `match` conjunct that reads
    /// such a component is not evaluated there.
    Ended,
}

/// Reads the `holds` atoms of a hyper clause's body at a joint position
/// (ADR-023 HM-4).
pub trait HyperLetters {
    /// Trace components read by a package atom over a closed tuple. Each
    /// atom names its own reads, so a different trace ending does not make
    /// this atom false.
    fn package_atom_components(&self, _atom: FormulaNodeId) -> Option<&[usize]> {
        None
    }

    /// The `holds` atom `atom` for `instance` at the joint position whose
    /// component states are `states`, one per trace variable in quantifier
    /// order, over `ctx`. A member `e @ t` reads component `t`'s state
    /// (ADR-023 HS-4). An atom that gives no reading is an [`AtomStop`], as
    /// [`crate::model_subject::ModelLetters::atom`] gives it: a kernel stop is
    /// `AtomStop::Stopped`, never a reading.
    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &[ParameterBinding],
        states: &[&ModelSimState],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop>;
}

/// What a `match` block's universal conjuncts say of one joint step.
#[derive(Debug)]
pub enum MatchReading {
    /// Every conjunct holds: the joint step is matched.
    Holds,
    /// Some conjunct is false: the joint step is not matched.
    Fails,
    /// A conjunct has no value at the joint step (ADR-023 HV-8).
    Undefined {
        /// The index of the conjunct among the clause's universal conjuncts
        /// for a `universal` reading, its existential conjuncts for an
        /// `existential` one.
        conjunct: usize,
        /// Why it has no value.
        cause: UndefinedCause,
    },
    /// A conjunct was refused at the joint step.
    Refused {
        /// The index of the conjunct, as for `Undefined`.
        conjunct: usize,
        /// How the evaluation was refused.
        outcome: ClauseOutcome,
    },
    /// The evaluator broke an invariant while reading a conjunct: the labels
    /// or the conjunct are not the product's own. The run stops as a fault.
    Fault(InternalFault),
}

/// A conjunct whose evaluation the kernel stopped (FR-487).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MatchIncomplete {
    /// The index of the conjunct, as for [`MatchReading::Undefined`].
    pub conjunct: usize,
    /// The kernel stop, a value limit, a storage limit or a cancellation.
    pub stop: fsl_foundation::stop_record::StopRecord,
}

/// One atom slot's binding (FR-487 "Evaluating an atom").
#[derive(Debug)]
pub enum HyperSlot {
    /// The parameter's object in the slot's component.
    Bound(filament_exact::Value),
    /// The instance key names no object of the slot's component's state
    /// (FR-125 Instancing): `key` is its reference and `population` the
    /// population it is drawn from.
    Absent {
        /// The reference of the parameter's type under the instance's key.
        key: ObjectReference,
        /// The population the key is drawn from.
        population: PopulationKey,
    },
}

/// Which part of a `match` block a conjunct belongs to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MatchPart {
    /// The universal prefix of the match block.
    Universal,
    /// Every component's existential part of the match block.
    Existential,
}

/// Reads a hyper clause's `match` block over a joint step: its universal part
/// `μ_U` (ADR-023 HC-1) and, for an HP-3 clause, its existential part `μ_E`
/// (ADR-023 HC-2).
pub trait StepMatch {
    /// `μ_U` for `instance` over `steps`, the labels of the universal
    /// components' steps into the joint position, one per universal trace
    /// variable in quantifier order. `μ` reads no state (ADR-023 HS-5). A
    /// kernel stop is `Err(MatchIncomplete)`, which the product reads as a
    /// conjunct that is incomplete there.
    fn universal(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, MatchIncomplete>;

    /// `μ_E` for `instance` over `steps`, the labels of every component's
    /// step into the joint position, one per trace variable in quantifier
    /// order: the universal components' first, then the existential ones'.
    /// An `Undefined` reading names its conjunct among the clause's
    /// existential conjuncts. A kernel stop is `Err(MatchIncomplete)`.
    fn existential(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, MatchIncomplete>;
}
