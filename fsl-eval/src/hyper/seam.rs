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

use filament_exact::{Incomplete, Meter, ObjectReference};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;

use fsl_semantics::check::FormulaNodeId;
use ix_trace_rs::implements;

use crate::model_subject::{AtomStop, ModelInstance};
use crate::simulation::model::ModelSimState;
use crate::simulation::model::{ClauseOutcome, ModelSystem, NoClaimInstances};
use crate::temporal::{AtomReading, UndefinedCause};

/// One object parameter of a hyper clause with the system of its alias.
pub struct ParameterRequest<'a, 'm> {
    /// The parameter's name.
    pub name: &'a str,
    /// The parameter's object type.
    pub object: &'a filament_exact::EffectiveId,
    /// The model system of the parameter's alias.
    pub system: &'a ModelSystem<'m>,
}

/// FR-125 "Instancing" over a clause's object parameters (ADR-023 HS-3): the
/// product of the parameters' admitted instances, the first parameter
/// varying slowest, or the first outcome in FR-125's order across all
/// parameters. A required bound of any parameter comes first, then a subject
/// with no initial state, then a conflicting identity, then no instance when
/// any parameter has none.
///
/// # Errors
///
/// [`NoClaimInstances`] naming the first outcome in that order.
#[implements("FR-125-AC-13", "FR-125-AC-21", "FR-125-AC-23")]
pub fn claim_instance_tuples(
    subjects: &[&ModelSystem<'_>],
    parameters: &[ParameterRequest<'_, '_>],
) -> Result<Vec<Vec<ParameterBinding>>, NoClaimInstances> {
    for parameter in parameters {
        parameter
            .system
            .check_parameter_bound(parameter.object)
            .map_err(NoClaimInstances::NotSimulated)?;
    }
    if subjects.iter().any(|subject| !subject.has_initial_state()) {
        return Err(NoClaimInstances::NoInitialState);
    }
    if let Some(conflict) = parameters
        .iter()
        .find_map(|parameter| parameter.system.identity_conflict(parameter.object))
    {
        return Err(NoClaimInstances::NotSimulated(
            crate::simulation::NotSimulated::ConflictingIdentity(Box::new(conflict)),
        ));
    }
    let mut lists = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let list = parameter
            .system
            .instances(&filament_exact::ValueType::Reference(
                parameter.object.clone(),
            ))
            .map_err(NoClaimInstances::NotSimulated)?
            .into_iter()
            .map(|instance| ParameterBinding {
                parameter: parameter.name.to_owned(),
                instance,
            })
            .collect::<Vec<_>>();
        if list.is_empty() {
            return Err(NoClaimInstances::NoInstance);
        }
        lists.push(list);
    }
    Ok(super::cartesian(&lists))
}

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
    /// The `holds` atom `atom` for `instance` at the joint position whose
    /// component states are `states`, one per trace variable in quantifier
    /// order, charging `meter`. A member `e @ t` reads component `t`'s state
    /// (ADR-023 HS-4). An atom that gives no reading is an [`AtomStop`], as
    /// [`crate::model_subject::ModelLetters::atom`] gives it: an exhausted
    /// meter is `AtomStop::Incomplete`, never a reading.
    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &[ParameterBinding],
        states: &[&ModelSimState],
        meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop>;
}

/// What a `match` block's universal conjuncts say of one joint step.
#[derive(Clone, Debug, Eq, PartialEq)]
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

/// A conjunct whose evaluation exhausted the meter (FR-487).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MatchIncomplete {
    /// The index of the conjunct, as for [`MatchReading::Undefined`].
    pub conjunct: usize,
    /// The exhausted meter.
    pub incomplete: Incomplete,
}

/// One atom slot's binding (FR-487 "Evaluating an atom").
#[derive(Clone, Debug)]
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
        population: String,
    },
}

/// Which part of a `match` block a conjunct belongs to.
pub use fsl_semantics::check::MatchPart;

/// Reads a hyper clause's `match` block over a joint step: its universal part
/// `μ_U` (ADR-023 HC-1) and, for an HP-3 clause, its existential part `μ_E`
/// (ADR-023 HC-2).
pub trait StepMatch {
    /// `μ_U` for `instance` over `steps`, the labels of the universal
    /// components' steps into the joint position, one per universal trace
    /// variable in quantifier order. `μ` reads no state (ADR-023 HS-5). An
    /// exhausted meter is `Err(MatchIncomplete)`, which the product reads as a
    /// conjunct that is incomplete there.
    fn universal(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete>;

    /// `μ_E` for `instance` over `steps`, the labels of every component's
    /// step into the joint position, one per trace variable in quantifier
    /// order: the universal components' first, then the existential ones'.
    /// An `Undefined` reading names its conjunct among the clause's
    /// existential conjuncts. An exhausted meter is `Err(MatchIncomplete)`.
    fn existential(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete>;
}
