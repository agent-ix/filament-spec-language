// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-176 (ADR-023 HC-1): the self-composition product as a FR-101
//! [`TransitionSystem`].
//!
//! A product state is the tuple of the components' model states, one per
//! trace variable in quantifier order, with the state of the generalized
//! Büchi automaton of the negated body after it read the joint position. Its
//! key is the components' FR-101 state keys in quantifier order and the
//! automaton state's index. The initial states are every tuple of initial
//! states, each component from its own subject's list, with the automaton
//! reading joint position 0: the same subject twice gives every ordered pair,
//! a state's pair with itself included.
//!
//! A successor is a tuple of component steps, each an FR-120 transition
//! enabled at its component or, at a terminal component, the stutter step
//! (ADR-023 HM-5), on which `μ_U` holds. A joint step's identity is the tuple
//! of the components' identities ([`HyperTransition`]); each joint post-state
//! and each automaton successor on its letter is a successor. A joint step on
//! which `μ_U` is undefined is no successor: it is recorded as a finding for
//! the engine, which ends the run there (ADR-023 HV-8).
//!
//! A position's letter is read when the product state for it is created,
//! before the automaton steps on it (ADR-018 UE-4). A letter with an atom that
//! has no value makes the state [`Property::Undefined`]; no step follows it. A
//! position at which the automaton has no move makes the state
//! [`Property::Dead`], which keeps reading letters and never accepts, so a
//! letter or a contract that is undefined later on the same joint behaviour is
//! still found (ADR-018 UE-1).
//!
//! The expansion records why it stops in [`HyperProductHalt`], which [`HyperProduct::take_halt`]
//! hands to the caller, as the `fsl-engine-explicit` liveness product does: a
//! `TransitionSystem` stop carries a catalog code only.

use std::cell::{Cell, Ref, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use filament_canonical::{Encode, Sink, Writer};
use filament_checked::model::temporal::{CheckedFormula, FormulaNodeId, TemporalProfile};
use filament_exact::{CancelCause, Stop};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use crate::automaton::{
    translate_itself, translate_negation, AtomSymmetry, AutomatonError, AutomatonStateKey,
    PropertyAutomaton, StateId,
};
use crate::context::EvalContext;
use crate::hyper::copy_swap::{CopySwap, CopySwapInputs};
use crate::hyper::joint::{cartesian, Joint, Matched, Options, Reading, Seams};
use crate::hyper::seam::{HyperLetters, ParameterBinding, StepLabel, StepMatch};
use crate::hyper::witness::{Partner, WitnessMember, WitnessSet};
use crate::simulation::model::{
    ModelFinding, ModelKey, ModelRestoreError, ModelSimState, ModelSystem,
};
use crate::simulation::{
    ConstraintValue, Expansion, ExpansionFailure, InitialStream, OfferedReductions, Permutation,
    Plain, StateKey, SymmetryGroup, TransitionSystem,
};
use crate::temporal::UndefinedCause;
use fsl_foundation::diagnostic::EncodingRefusal;

/// The property component of a product state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Property {
    /// The automaton state after reading the joint position.
    After(StateId),
    /// The automaton had no move on the joint position's letter, on any run:
    /// no violation passes through here, but later positions are still read.
    Dead,
    /// An atom of the joint position's letter has no value.
    Undefined {
        /// The first such atom, in the automaton's atom order.
        atom: FormulaNodeId,
        /// Why it has no value.
        cause: UndefinedCause,
        /// For an HP-3 product, the existential tuple whose joint position
        /// the letter was read at: how it was reached. `None` for HP-2.
        partner: Option<Rc<Partner>>,
    },
    /// HP-3: the witness set `X` of the universal tuple (ADR-023 HC-2).
    Witnesses(WitnessSet),
    /// HP-6: the body's safety monitor is in its rejecting state, so the
    /// joint projected prefix is a bad prefix (ADR-023 PA-4). No move follows.
    Rejected,
    /// HP-6: a visible move led here, and `μ_U` has no value on it (ADR-023
    /// HV-8); the state's components are the move's post-states. No move
    /// follows.
    MatchUndefined {
        /// The index of the conjunct among the clause's universal conjuncts.
        conjunct: usize,
        /// Why it has no value.
        cause: UndefinedCause,
    },
}

/// A product state: the components' model states and the property state.
#[derive(Clone)]
pub struct HyperState {
    /// One model state per trace variable, in quantifier order.
    pub components: Vec<ModelSimState>,
    /// Where the automaton is after reading this joint position.
    pub property: Property,
    /// The typed canonical key of an `After` state, captured when the
    /// automaton transition creates it. Hyper-product state-key calls then
    /// need no interior-mutability borrow of the automaton.
    property_key: Option<Rc<PropertyKey>>,
    /// See [`Self::has_unknown_successors`].
    unknown_successors: bool,
}

/// Compact data retained by EN-1 after releasing a product state's live model
/// components. The witness/property payload remains exact, including partner
/// provenance needed for counterexample reconstruction. The property key is
/// not retained: `restore` derives it again from the product's
/// automaton.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HyperReconstruction {
    components: Vec<ModelComponentReconstruction>,
    property: PropertyReconstruction,
    unknown_successors: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PropertyReconstruction {
    State(Property),
    Witnesses(Vec<WitnessMemberReconstruction>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct WitnessMemberReconstruction {
    components: Vec<ModelComponentReconstruction>,
    automaton: StateId,
    partner: Rc<Partner>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ModelComponentReconstruction {
    Packed(crate::simulation::PackedPayload),
    CanonicalKey(Vec<u8>),
}

/// Why a product state's reconstruction data could not be captured or
/// restored.
#[derive(Debug, thiserror::Error)]
pub enum HyperReconstructionError {
    /// A component's canonical state key could not be written.
    #[error(transparent)]
    Encoding(#[from] filament_canonical::Error),
    /// A component's retained payload or key could not be restored.
    #[error(transparent)]
    Restore(#[from] ModelRestoreError),
    /// Packing or unpacking a component state stopped under the product's
    /// bounds; the stop is carried as the expansion reports it.
    #[error("component state reconstruction stopped: {0:?}")]
    Stopped(ExpansionFailure),
}

#[implements("FR-101-AC-21")]
fn capture_component(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    ctx: &EvalContext<'_>,
) -> Result<ModelComponentReconstruction, HyperReconstructionError> {
    if let Some(payload) = system
        .packed_state(state, ctx)
        .map_err(HyperReconstructionError::Stopped)?
    {
        return Ok(ModelComponentReconstruction::Packed(payload));
    }
    Ok(filament_canonical::to_vec(
        &system.key(state),
        filament_canonical::Limits::new(IdentityLimits::default().input_bytes),
    )
    .map(ModelComponentReconstruction::CanonicalKey)?)
}

#[implements("FR-101-AC-21")]
fn restore_component(
    system: &ModelSystem<'_>,
    reconstruction: &ModelComponentReconstruction,
    ctx: &EvalContext<'_>,
) -> Result<ModelSimState, HyperReconstructionError> {
    match reconstruction {
        ModelComponentReconstruction::Packed(payload) => system
            .restore_packed_state(payload, ctx)
            .ok_or(ModelRestoreError::Malformed(
                "retained model payload is not recognized by its system",
            ))?
            .map_err(HyperReconstructionError::Stopped),
        ModelComponentReconstruction::CanonicalKey(key) => {
            Ok(system.restore_state_key_for_reconstruction(key, IdentityLimits::default(), ctx)?)
        }
    }
}

impl HyperReconstruction {
    #[implements("FR-101-AC-21")]
    pub(super) fn capture(
        systems: &[&ModelSystem<'_>],
        state: &HyperState,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, HyperReconstructionError> {
        let components = systems
            .iter()
            .zip(&state.components)
            .map(|(system, component)| capture_component(system, component, ctx))
            .collect::<Result<Vec<_>, _>>()?;
        let property = match &state.property {
            Property::Witnesses(witnesses) => {
                let existential = systems.iter().skip(state.components.len());
                let members = witnesses
                    .members()
                    .iter()
                    .map(|member| {
                        let components = existential
                            .clone()
                            .zip(member.states())
                            .map(|(system, component)| capture_component(system, component, ctx))
                            .collect::<Result<Vec<_>, _>>()?;
                        Ok(WitnessMemberReconstruction {
                            components,
                            automaton: member.automaton(),
                            partner: Rc::clone(member.partner()),
                        })
                    })
                    .collect::<Result<Vec<_>, HyperReconstructionError>>()?;
                PropertyReconstruction::Witnesses(members)
            }
            property => PropertyReconstruction::State(property.clone()),
        };
        Ok(Self {
            components,
            property,
            unknown_successors: state.unknown_successors,
        })
    }

    /// The state [`Self::capture`] read, keyed as it was admitted: its
    /// certificate member key (FR-163) is the same before and after.
    #[implements("FR-101-AC-21")]
    pub(super) fn restore(
        &self,
        systems: &[&ModelSystem<'_>],
        automaton: &PropertyAutomaton,
        ctx: &EvalContext<'_>,
    ) -> Result<HyperState, HyperReconstructionError> {
        let components = systems
            .iter()
            .zip(&self.components)
            .map(|(system, reconstruction)| restore_component(system, reconstruction, ctx))
            .collect::<Result<Vec<_>, _>>()?;
        let property = match &self.property {
            PropertyReconstruction::State(property) => property.clone(),
            PropertyReconstruction::Witnesses(records) => {
                let existential = systems.iter().skip(self.components.len());
                let members = records
                    .iter()
                    .map(|record| {
                        let states = existential
                            .clone()
                            .zip(&record.components)
                            .map(|(system, reconstruction)| {
                                restore_component(system, reconstruction, ctx)
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        Ok(WitnessMember::restored(
                            states,
                            record.automaton,
                            Rc::clone(&record.partner),
                        ))
                    })
                    .collect::<Result<Vec<_>, HyperReconstructionError>>()?;
                Property::Witnesses(WitnessSet::restored(members))
            }
        };
        let state = HyperState {
            components,
            property,
            property_key: None,
            unknown_successors: self.unknown_successors,
        };
        let key = HyperKey::property_key(systems, &state, automaton);
        Ok(state.with_property_key(key))
    }
}

impl HyperState {
    /// Creates a product state whose automaton key will be supplied by its
    /// product when the state is admitted.
    pub fn new(components: Vec<ModelSimState>, property: Property) -> Self {
        Self {
            components,
            property,
            property_key: None,
            unknown_successors: false,
        }
    }

    /// Whether this is a state the body automaton has no run from whose model
    /// state has a contract conjunction with no value, or a refused one, so
    /// what it enables is unknown. The product reads it when it creates the
    /// state, so asking expands nothing. Only a product of the body itself
    /// ([`BodySense::Itself`]) reads it; `false` for every other state.
    #[must_use]
    #[implements("FR-181-AC-13")]
    pub fn has_unknown_successors(&self) -> bool {
        self.unknown_successors
    }

    /// `self` with the reading `of` has, for the same joint model state under
    /// another naming.
    pub(super) fn with_reading_of(mut self, of: &Self) -> Self {
        self.unknown_successors = of.unknown_successors;
        self
    }

    pub(super) fn with_property_key(mut self, key: PropertyKey) -> Self {
        self.property_key = Some(Rc::new(key));
        self
    }
}

/// One component's part of a joint step.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ComponentStep {
    /// An FR-120 transition enabled at the component.
    Model(ModelTransition),
    /// The stutter step of a terminal component (ADR-018 SM-4), with no model
    /// operation.
    Stutter,
    /// HP-6: the component does not move in a skip move (ADR-023 PA-4).
    Stay,
}

impl Encode for ComponentStep {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        match self {
            Self::Model(identity) => {
                writer.string("model")?;
                identity.encode_into(writer)?;
            }
            Self::Stutter => writer.string("terminal-stutter")?,
            Self::Stay => writer.string("stay")?,
        }
        writer.end_array()
    }
}

/// A joint step's identity: the tuple of the components' step identities in
/// quantifier order (ADR-023 HC-1).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct HyperTransition(pub Vec<ComponentStep>);

impl HyperTransition {
    /// The labels `match` conjuncts read for this step; `None` when a
    /// component does not move, which `μ` never reads (a skip move of an
    /// HP-6 product).
    pub fn labels(&self) -> Option<Vec<StepLabel<'_>>> {
        self.0
            .iter()
            .map(|step| match step {
                ComponentStep::Model(transition) => Some(StepLabel::Operation(transition)),
                ComponentStep::Stutter => Some(StepLabel::Stutter),
                ComponentStep::Stay => None,
            })
            .collect()
    }
}

impl Encode for HyperTransition {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        for step in &self.0 {
            step.encode_into(writer)?;
        }
        writer.end_array()
    }
}

/// A product state's canonical key: the components' state keys in quantifier
/// order and the property state.
pub struct HyperKey {
    components: Vec<ModelKey>,
    property: Rc<PropertyKey>,
}

pub(super) enum PropertyKey {
    After(Result<AutomatonStateKey, AutomatonError>),
    Dead,
    Undefined,
    Rejected,
    MatchUndefined,
    Witnesses(Vec<(Vec<ModelKey>, Result<AutomatonStateKey, AutomatonError>)>),
}

impl HyperKey {
    pub(super) fn property_key(
        systems: &[&ModelSystem<'_>],
        state: &HyperState,
        automaton: &PropertyAutomaton,
    ) -> PropertyKey {
        let state_key = |state| automaton.state_key(state, IdentityLimits::default().input_bytes);
        match &state.property {
            Property::After(state) => PropertyKey::After(state_key(*state)),
            Property::Dead => PropertyKey::Dead,
            Property::Undefined { .. } => PropertyKey::Undefined,
            Property::Rejected => PropertyKey::Rejected,
            Property::MatchUndefined { .. } => PropertyKey::MatchUndefined,
            Property::Witnesses(set) => {
                let offset = state.components.len();
                let mut members = Vec::with_capacity(set.members().len());
                for member in set.members() {
                    let keys: Vec<ModelKey> = member
                        .states()
                        .iter()
                        .enumerate()
                        .filter_map(|(index, held)| {
                            systems.get(offset + index).map(|system| system.key(held))
                        })
                        .collect();
                    members.push((keys, state_key(member.automaton())));
                }
                PropertyKey::Witnesses(members)
            }
        }
    }

    pub(super) fn automaton_error(&self) -> Option<AutomatonError> {
        match self.property.as_ref() {
            PropertyKey::After(Err(error)) => Some(*error),
            PropertyKey::Witnesses(members) => members
                .iter()
                .find_map(|(_, key)| key.as_ref().err().copied()),
            PropertyKey::After(Ok(_))
            | PropertyKey::Dead
            | PropertyKey::Undefined
            | PropertyKey::Rejected
            | PropertyKey::MatchUndefined => None,
        }
    }
}

impl HyperKey {
    /// The key of `state`, whose components are over `systems` in quantifier
    /// order.
    pub(super) fn of(
        systems: &[&ModelSystem<'_>],
        state: &HyperState,
        automaton: Option<&PropertyAutomaton>,
    ) -> Self {
        let state_key = |state| {
            automaton.map_or_else(
                || Err(AutomatonError::UnknownState { state }),
                |automaton| automaton.state_key(state, IdentityLimits::default().input_bytes),
            )
        };
        let property = state.property_key.clone().unwrap_or_else(|| {
            Rc::new(match &state.property {
                Property::After(at) => PropertyKey::After(state_key(*at)),
                Property::Dead => PropertyKey::Dead,
                Property::Undefined { .. } => PropertyKey::Undefined,
                Property::Rejected => PropertyKey::Rejected,
                Property::MatchUndefined { .. } => PropertyKey::MatchUndefined,
                Property::Witnesses(set) => {
                    let offset = state.components.len();
                    PropertyKey::Witnesses(
                        set.members()
                            .iter()
                            .map(|member| {
                                let keys = member
                                    .states()
                                    .iter()
                                    .enumerate()
                                    .filter_map(|(index, held)| {
                                        systems.get(offset + index).map(|system| system.key(held))
                                    })
                                    .collect();
                                (keys, state_key(member.automaton()))
                            })
                            .collect(),
                    )
                }
            })
        });
        Self {
            components: systems
                .iter()
                .zip(&state.components)
                .map(|(system, component)| system.key(component))
                .collect(),
            property,
        }
    }
}

impl Encode for HyperKey {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        writer.begin_array()?;
        for component in &self.components {
            component.encode_into(writer)?;
        }
        writer.end_array()?;
        writer.begin_array()?;
        match self.property.as_ref() {
            PropertyKey::After(index) => {
                writer.string("after")?;
                encode_property_state_key(index, writer)?;
            }
            PropertyKey::Dead => writer.string("dead")?,
            PropertyKey::Undefined => writer.string("undefined")?,
            PropertyKey::Rejected => writer.string("rejected")?,
            PropertyKey::MatchUndefined => writer.string("match-undefined")?,
            PropertyKey::Witnesses(members) => {
                writer.string("witnesses")?;
                for (components, automaton) in members {
                    writer.begin_array()?;
                    for component in components {
                        component.encode_into(writer)?;
                    }
                    encode_property_state_key(automaton, writer)?;
                    writer.end_array()?;
                }
            }
        }
        writer.end_array()?;
        writer.end_array()
    }
}

fn encode_property_state_key<S: Sink + ?Sized>(
    key: &Result<AutomatonStateKey, AutomatonError>,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_canonical::Error> {
    let key = key.as_ref().map_err(|error| match error {
        AutomatonError::UnknownState { .. } => filament_canonical::Error::Internal {
            invariant: "hyper-product-key-refers-to-unreached-automaton-state",
        },
        _ => filament_canonical::Error::Internal {
            invariant: "hyper-product-automaton-key-encoding-failed",
        },
    })?;
    let text =
        std::str::from_utf8(key.as_bytes()).map_err(|_| filament_canonical::Error::Internal {
            invariant: "automaton-state-key-is-canonical-utf8",
        })?;
    writer.string(text)
}

#[cfg(test)]
mod key_error_tests {
    use std::rc::Rc;

    use super::{HyperKey, PropertyKey};
    use crate::automaton::AutomatonError;

    #[test]
    fn hyper_key_carries_the_typed_automaton_key_failure() {
        let error = AutomatonError::KeyEncodingLimit { limit: 7 };
        let key = HyperKey {
            components: Vec::new(),
            property: Rc::new(PropertyKey::After(Err(error))),
        };

        assert_eq!(key.automaton_error(), Some(error));
    }
}

/// What an expansion found beside its successors.
#[derive(Clone, Debug)]
pub enum HyperFinding {
    /// A contract conjunction the component's expansion evaluated undefined
    /// or refused.
    Contract {
        /// The component, by its index in quantifier order.
        component: usize,
        /// The component's finding.
        finding: ModelFinding,
    },
    /// The transition identities the component's model state enables
    /// (ADR-018 FA-2): read from the component's own successor relation,
    /// whatever `μ_U` leaves of the joint steps.
    Enabled {
        /// The component, by its index in quantifier order.
        component: usize,
        /// Its enabled identities, ascending and without repeats.
        transitions: Vec<ModelTransition>,
    },
    /// `μ_U` has no value on a joint step (ADR-023 HV-8). The step is no
    /// successor.
    MatchUndefined {
        /// The joint step.
        step: HyperTransition,
        /// The state key of each component's post-state, in quantifier order.
        posts: Vec<crate::simulation::StateKey>,
        /// The index of the conjunct that has no value.
        conjunct: usize,
        /// Why it has no value.
        cause: UndefinedCause,
    },
    /// `μ_U` or `μ_E` was refused or incomplete on a joint step: the
    /// successor relation is not exactly known.
    MatchRefused,
    /// HP-3: `μ_E` has no value on a joint step of a witness set's member
    /// against a universal step (ADR-023 HV-8). The step is no successor.
    ExistentialMatchUndefined {
        /// The joint step, every component's.
        step: HyperTransition,
        /// The state key of each component's post-state, in quantifier order.
        posts: Vec<crate::simulation::StateKey>,
        /// The index of the conjunct among the existential conjuncts.
        conjunct: usize,
        /// Why it has no value.
        cause: UndefinedCause,
        /// How the member's existential tuple was reached.
        partner: Rc<Partner>,
    },
    /// HP-3: a contract conjunction an existential member's expansion
    /// evaluated undefined or refused. FR-177 states no verdict for it, so the
    /// successor relation of the member is not exactly known.
    MemberContract,
    /// HP-3: a contract conjunction an existential member's expansion evaluated
    /// undefined, with the member's tuple (ADR-018 UE-6). The member's steps
    /// are not exactly known either, so a [`Self::MemberContract`] is recorded
    /// beside it.
    MemberUndefined {
        /// The existential component, by its index in quantifier order.
        component: usize,
        /// The undefined conjunction.
        contract: crate::simulation::model::UndefinedContract,
        /// How the member's existential tuple was reached.
        partner: Rc<Partner>,
    },
}

impl HyperFinding {
    /// Whether this finding is a component's contract conjunction with no
    /// value or refused, so what its state enables is unknown (ADR-022 GM-6).
    #[must_use]
    pub fn leaves_successors_unknown(&self) -> bool {
        matches!(self, Self::Contract { finding, .. }
            if finding.undefined_contract().is_some() || finding.is_refused_contract())
    }
}

/// Why a product's exploration ended before its frontier emptied.
#[derive(Debug)]
pub enum HyperProductHalt {
    /// A component's expansion stopped.
    Expansion {
        /// The component, by its index in quantifier order.
        component: usize,
        /// Why its expansion stopped.
        stop: ExpansionFailure,
    },
    /// The kernel stopped an atom's evaluation: a value limit, a storage
    /// limit or a physical failure. A cancellation is [`Self::Cancelled`].
    Stopped(fsl_foundation::stop_record::StopRecord),
    /// The selected state constraint has no value at a component state.
    ConstraintUndefined(UndefinedCause),
    /// A constraint evaluation returned a semantic incomplete cause.
    ConstraintFamilyIncomplete(Box<crate::semantic_incomplete::SemanticIncomplete>),
    /// An atom gave no reading but a kernel stop: it was refused, its
    /// state cannot be observed or the evaluator faulted (FR-487).
    Atom(crate::model_subject::AtomStop),
    /// HP-3: a witness set would hold more members than `max_witness_set`
    /// (FR-184); the count is the size it would have reached.
    WitnessSet(u64),
    /// The caller cancelled the run.
    Cancelled(CancelCause),
    /// The automaton reached `max_automaton_states`.
    Automaton(u64),
    /// A reached property state could not be encoded. The retained graph's
    /// generic key API reports the canonical-writer failure; callers recover
    /// this original typed automaton cause from the product before settling.
    AutomatonKey(AutomatonError),
    /// A state or transition identity has no canonical encoding.
    Encoding(EncodingRefusal),
    /// An invariant of the product broke.
    Fault(InternalFault),
}

impl From<Stop> for HyperProductHalt {
    /// A cancellation keeps its cause; any other stop is carried canonically.
    fn from(stop: Stop) -> Self {
        match crate::simulation::expansion::ExpansionFailure::from_stop(stop) {
            crate::simulation::expansion::ExpansionFailure::Stopped(record) => Self::from(record),
            crate::simulation::expansion::ExpansionFailure::Allocation { requested_bytes } => {
                Self::Encoding(EncodingRefusal::Allocation {
                    requested: requested_bytes,
                })
            }
            crate::simulation::expansion::ExpansionFailure::Fault(_) => {
                Self::Fault(InternalFault::new("hyper-product", "kernel-stop-is-a-stop"))
            }
        }
    }
}

impl From<fsl_foundation::stop_record::StopRecord> for HyperProductHalt {
    fn from(record: fsl_foundation::stop_record::StopRecord) -> Self {
        match record.cause {
            fsl_foundation::stop_record::StopCause::Cancelled => {
                Self::Cancelled(CancelCause::Requested)
            }
            fsl_foundation::stop_record::StopCause::Deadline => {
                Self::Cancelled(CancelCause::Deadline)
            }
            _ => Self::Stopped(record),
        }
    }
}

/// Which automaton of the body a [`HyperProduct`] follows.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BodySense {
    /// The negated body: a fair accepting cycle is a counterexample to a
    /// universal claim (HP-2).
    Negated,
    /// The body itself: a fair accepting cycle is a witness for a
    /// possibility claim (HP-5, ADR-023 SE-3).
    Itself,
}

/// What [`HyperProduct::new`] reads.
pub struct HyperInputs<'r, 's> {
    /// The `ModelSystem` of each trace variable's subject, in quantifier
    /// order; two variables of one alias name the same system.
    pub systems: Vec<&'r ModelSystem<'s>>,
    /// The clause instance: each object parameter's key.
    pub instance: &'r [ParameterBinding],
    /// The body's formula and its profile.
    pub body: &'r CheckedFormula,
    /// The profile the body was checked under.
    pub profile: TemporalProfile,
    /// Whether the product follows the negated body or the body itself.
    pub sense: BodySense,
    /// The seam to the body's atoms.
    pub letters: &'r dyn HyperLetters,
    /// The seam to `μ_U`; `None` when the clause has no universal conjunct.
    pub matcher: Option<&'r dyn StepMatch>,
    /// FR-184's `max_automaton_states`.
    pub max_automaton_states: u64,
    /// The clause's copy group when the product canonicalises under it
    /// (FR-174): the body's automaton is then built in normal form. Only a
    /// product of the [`BodySense::Negated`] body canonicalises: a possibility
    /// claim has one trace variable, so no copies to swap.
    pub copy_swap: Option<CopySwapInputs<'r>>,
    /// The generators of the key symmetry the product canonicalises under,
    /// acting on every component alike (FR-174 "Key symmetry"); empty when no
    /// symmetry is selected. Each moves keys of one population and fixes the
    /// clause's object parameters.
    pub key_generators: Vec<Permutation>,
    /// The state constraint that cuts the product (FR-174 "State
    /// constraint"): a successor with a component at which it is false is
    /// stored nowhere, and its predecessor is a boundary state. Only a
    /// product of the [`BodySense::Negated`] body takes one.
    pub constraint: Option<&'r str>,
}

/// Where the automaton is before a joint position is read.
#[derive(Clone, Copy)]
enum Before {
    Start,
    At(StateId),
    Dead,
}

/// The self-composition of a hyper clause's subjects as a
/// [`TransitionSystem`] (ADR-023 HC-1). It holds no context: every atom and
/// `μ_U` evaluation and every component expansion runs under the context its
/// caller passes.
pub struct HyperProduct<'r, 's> {
    pub(super) joint: Joint<'r, 's>,
    pub(super) automaton: RefCell<PropertyAutomaton>,
    pub(super) copy_swap: Option<CopySwap>,
    pub(super) key_generators: Vec<Permutation>,
    constraint: Option<&'r str>,
    boundary: Cell<u64>,
    start: StateId,
    initial: Vec<HyperState>,
    /// [`HyperState::has_unknown_successors`] of each joint model state a
    /// state with no run was created at.
    no_run_contracts: RefCell<BTreeMap<Vec<StateKey>, bool>>,
    /// The body itself is translated, so a state with no run decides whether
    /// a part is closed and its contracts are read.
    reads_no_run: bool,
}

impl<'r, 's> HyperProduct<'r, 's> {
    /// Compact reconstruction metadata for an admitted product state, its
    /// components packed under `ctx`.
    pub fn reconstruction_data(
        &self,
        state: &HyperState,
        ctx: &EvalContext<'_>,
    ) -> Result<HyperReconstruction, HyperReconstructionError> {
        HyperReconstruction::capture(&self.joint.systems, state, ctx)
    }

    /// Restore an admitted product state under `ctx` without evaluating model
    /// successors or matching seams again.
    pub fn restore_reconstruction(
        &self,
        reconstruction: &HyperReconstruction,
        ctx: &EvalContext<'_>,
    ) -> Result<HyperState, HyperReconstructionError> {
        reconstruction.restore(&self.joint.systems, &self.automaton(), ctx)
    }

    pub(super) fn property_key(&self, property: &Property) -> PropertyKey {
        let state = HyperState::new(Vec::new(), property.clone());
        HyperKey::property_key(&self.joint.systems, &state, &self.automaton.borrow())
    }
    /// Translate the body, negated or itself as `inputs.sense` says, under
    /// the cancellation of `ctx`, and bind the product to its inputs. The
    /// initial states are read by [`Self::start`].
    ///
    /// # Errors
    ///
    /// [`AutomatonError`] when the body has no property automaton, or
    /// `max_automaton_states` admits no state.
    pub fn new(inputs: HyperInputs<'r, 's>, ctx: &EvalContext<'_>) -> Result<Self, AutomatonError> {
        let generators: Vec<Vec<usize>> = inputs
            .copy_swap
            .iter()
            .flat_map(|swap| swap.group.generators().iter().map(|g| g.atoms().to_vec()))
            .collect();
        let symmetry = inputs.copy_swap.as_ref().map(|_| AtomSymmetry {
            generators: &generators,
        });
        let reads_no_run = matches!(inputs.sense, BodySense::Itself);
        let mut automaton = match inputs.sense {
            BodySense::Negated => translate_negation(
                inputs.body,
                inputs.profile,
                inputs.max_automaton_states,
                symmetry.as_ref(),
                ctx.bounds().cancel().clone(),
            )?,
            BodySense::Itself => translate_itself(
                inputs.body,
                inputs.profile,
                inputs.max_automaton_states,
                ctx.bounds().cancel().clone(),
            )?,
        };
        let start = automaton.initial()?;
        let symmetric = automaton.is_symmetric();
        Ok(Self {
            joint: Joint::new(
                inputs.systems,
                inputs.instance,
                Seams {
                    letters: inputs.letters,
                    universal: inputs.matcher,
                    existential: None,
                },
                automaton.atoms().to_vec(),
            ),
            automaton: RefCell::new(automaton),
            copy_swap: inputs
                .copy_swap
                .as_ref()
                .filter(|_| symmetric)
                .map(CopySwap::new),
            key_generators: inputs.key_generators,
            constraint: inputs.constraint,
            boundary: Cell::new(0),
            start,
            initial: Vec::new(),
            no_run_contracts: RefCell::new(BTreeMap::new()),
            reads_no_run,
        })
    }

    /// Read the initial product states under `ctx`: every tuple of initial
    /// states, each component from its own subject's list, with the automaton
    /// reading joint position 0.
    ///
    /// # Errors
    ///
    /// The stop the exploration engine takes; [`Self::take_halt`] says why.
    pub fn start(&mut self, ctx: &mut EvalContext<'_>) -> Result<(), ExpansionFailure> {
        let lists: Vec<Vec<ModelSimState>> = self
            .joint
            .systems
            .iter()
            .enumerate()
            .map(|(component, system)| {
                system.try_initial(ctx).map_err(|stop| {
                    self.joint
                        .record(HyperProductHalt::Expansion { component, stop })
                })
            })
            .collect::<Result<_, _>>()?;
        let mut initial = Vec::new();
        for components in cartesian(&lists) {
            if self.cut(&components, ctx)? {
                self.boundary.set(self.boundary.get().saturating_add(1));
                continue;
            }
            let reading = self.joint.reading(&components, ctx)?;
            for property in self.step(Before::Start, &reading)? {
                initial.push(self.created(components.clone(), property, ctx)?);
            }
        }
        self.initial = initial;
        Ok(())
    }

    /// Why the exploration stopped, once; `None` when it did not stop here.
    pub fn take_halt(&self) -> Option<HyperProductHalt> {
        self.joint.take_halt()
    }

    /// Whether the product canonicalises under the clause's copy group.
    pub fn swaps_copies(&self) -> bool {
        self.copy_swap.is_some()
    }

    /// The product states the state constraint cut a successor at (FR-174
    /// "State constraint"): a run with any is not a proof.
    pub fn boundary_states(&self) -> u64 {
        self.boundary.get()
    }

    /// Whether the state constraint, read under `ctx`, is false at some
    /// component of `components`; always `false` with none selected.
    fn cut(
        &self,
        components: &[ModelSimState],
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let Some(name) = self.constraint else {
            return Ok(false);
        };
        let mut cut = false;
        for (component, (system, state)) in self.joint.systems.iter().zip(components).enumerate() {
            let value = system.constraint_value(state, name, ctx).map_err(|stop| {
                self.joint
                    .record(HyperProductHalt::Expansion { component, stop })
            })?;
            match value {
                ConstraintValue::Holds => {}
                ConstraintValue::Boundary => cut = true,
                ConstraintValue::Undefined { cause, .. } => {
                    return Err(self
                        .joint
                        .record(HyperProductHalt::ConstraintUndefined(cause)))
                }
                ConstraintValue::FamilyIncomplete(cause) => {
                    return Err(self
                        .joint
                        .record(HyperProductHalt::ConstraintFamilyIncomplete(cause)))
                }
            }
        }
        Ok(cut)
    }

    /// The automaton of the body (negated or itself): its acceptance sets and
    /// the states it has reached.
    pub fn automaton(&self) -> Ref<'_, PropertyAutomaton> {
        self.automaton.borrow()
    }

    /// The `ModelSystem` of each trace variable, in quantifier order.
    pub fn systems(&self) -> &[&'r ModelSystem<'s>] {
        &self.joint.systems
    }

    /// The product state of `components` at `property`, with its property key
    /// and, when the body automaton has no run from it, whether its model
    /// state leaves what it enables unknown.
    #[implements("FR-181-AC-13")]
    fn created(
        &self,
        components: Vec<ModelSimState>,
        property: Property,
        ctx: &mut EvalContext<'_>,
    ) -> Result<HyperState, ExpansionFailure> {
        let unknown_successors = self.reads_no_run
            && matches!(property, Property::Dead)
            && self.unknown_successors(&components, ctx)?;
        Ok(HyperState {
            property_key: Some(Rc::new(self.property_key(&property))),
            components,
            property,
            unknown_successors,
        })
    }

    /// Whether a contract conjunction of some component of `components` has no
    /// value or is refused, read under `ctx` once for each joint model state.
    fn unknown_successors(
        &self,
        components: &[ModelSimState],
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let keys = self.joint.state_keys(components, ctx)?;
        if let Some(known) = self.no_run_contracts.borrow().get(&keys) {
            return Ok(*known);
        }
        let mut unknown = false;
        for (component, model) in components.iter().enumerate() {
            self.joint.poll(ctx)?;
            unknown |= self
                .joint
                .stepping(component, model, ctx)?
                .contracts
                .into_iter()
                .any(|finding| {
                    HyperFinding::Contract { component, finding }.leaves_successors_unknown()
                });
        }
        self.no_run_contracts.borrow_mut().insert(keys, unknown);
        Ok(unknown)
    }

    /// The property states a joint position reads into, from `before`.
    fn step(&self, before: Before, reading: &Reading) -> Result<Vec<Property>, ExpansionFailure> {
        let letter = match reading {
            Reading::Undefined { atom, cause } => {
                return Ok(vec![Property::Undefined {
                    atom: *atom,
                    cause: cause.clone(),
                    partner: None,
                }])
            }
            Reading::Defined(letter) => *letter,
        };
        let from = match before {
            Before::Dead => return Ok(vec![Property::Dead]),
            Before::Start => self.start,
            Before::At(state) => state,
        };
        let targets = self
            .automaton
            .borrow_mut()
            .successors(from, letter)
            .map_err(|error| match error {
                AutomatonError::StateLimit { limit } => {
                    self.joint.record(HyperProductHalt::Automaton(limit))
                }
                AutomatonError::Cancelled(cause) => {
                    self.joint.record(HyperProductHalt::Cancelled(cause))
                }
                _ => self
                    .joint
                    .record(HyperProductHalt::Fault(InternalFault::new(
                        "hyper-product",
                        "a-reached-automaton-state-expands",
                    ))),
            })?;
        Ok(if targets.is_empty() {
            vec![Property::Dead]
        } else {
            targets.into_iter().map(Property::After).collect()
        })
    }
}

impl TransitionSystem for HyperProduct<'_, '_> {
    type State = HyperState;
    type TransitionId = HyperTransition;
    type Key = HyperKey;
    type Finding = HyperFinding;

    type InitialError = std::convert::Infallible;

    fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
        Plain(self.initial.iter().cloned().map(Ok))
    }

    fn key(&self, state: &HyperState) -> HyperKey {
        let key = HyperKey::of(&self.joint.systems, state, None);
        if let Some(error) = key.automaton_error() {
            self.joint.record(HyperProductHalt::AutomatonKey(error));
        }
        key
    }

    fn offered_reductions(&self) -> OfferedReductions {
        OfferedReductions {
            symmetry: self.copy_swap.is_some() || !self.key_generators.is_empty(),
            constraint: self.constraint.is_some(),
            ..OfferedReductions::NONE
        }
    }

    fn canonical(
        &self,
        state: &HyperState,
        _group: &SymmetryGroup,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<(HyperState, Permutation), ExpansionFailure>> {
        if self.copy_swap.is_none() && self.key_generators.is_empty() {
            return None;
        }
        Some(self.canonicalise(state, ctx.bounds(), ctx.builder()))
    }

    fn successors(
        &self,
        state: &HyperState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<HyperTransition, HyperState, HyperFinding>, ExpansionFailure> {
        self.joint.poll(ctx)?;
        let before = match &state.property {
            // The first phase ends at this state; nothing follows it.
            Property::Undefined { .. } => {
                return Ok(Expansion {
                    successors: Vec::new(),
                    findings: Vec::new(),
                })
            }
            Property::Dead => Before::Dead,
            Property::After(at) => Before::At(*at),
            Property::Witnesses(_) | Property::Rejected | Property::MatchUndefined { .. } => {
                return Err(self
                    .joint
                    .record(HyperProductHalt::Fault(InternalFault::new(
                        "hyper-product",
                        "a-self-composition-state-has-no-witness-set",
                    ))))
            }
        };
        let mut findings = Vec::new();
        let mut options: Vec<Options> = Vec::with_capacity(state.components.len());
        for (component, model) in state.components.iter().enumerate() {
            let stepping = self.joint.stepping(component, model, ctx)?;
            findings.extend(
                stepping
                    .contracts
                    .into_iter()
                    .map(|finding| HyperFinding::Contract { component, finding }),
            );
            findings.push(HyperFinding::Enabled {
                component,
                transitions: stepping.enabled,
            });
            options.push(stepping.options);
        }
        // The joint steps in the canonical order of their identities, so the
        // first undefined `μ_U` is the first in canonical order (FR-176-AC-4).
        let mut successors = Vec::new();
        let mut cut = false;
        for (step, posts) in self.joint.joint_steps(&options, ctx)? {
            match self.joint.matched_universal(&step, ctx)? {
                Matched::Fails => continue,
                Matched::Holds => {}
                Matched::Undefined { conjunct, cause } => {
                    findings.push(HyperFinding::MatchUndefined {
                        posts: self.joint.state_keys(&posts, ctx)?,
                        step,
                        conjunct,
                        cause,
                    });
                    continue;
                }
                Matched::Refused => {
                    findings.push(HyperFinding::MatchRefused);
                    continue;
                }
            }
            if self.cut(&posts, ctx)? {
                cut = true;
                continue;
            }
            let reading = self.joint.reading(&posts, ctx)?;
            for property in self.step(before, &reading)? {
                successors.push((step.clone(), self.created(posts.clone(), property, ctx)?));
            }
        }
        if cut {
            self.boundary.set(self.boundary.get().saturating_add(1));
        }
        Ok(Expansion {
            successors,
            findings,
        })
    }
}
