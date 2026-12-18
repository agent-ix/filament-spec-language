// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-177 (ADR-023 HC-2; ADR-020 AX-2; ADR-011 §6.1 layer 5): the witness-set
//! product of a forall-exists safety hyperproperty (HP-3), which `fsl-engine-explicit`'s
//! EN-1 explores and the layer-6 checkers (FR-163, FR-183) recompute with the
//! same code (ADR-018 LA-2).
//!
//! A product state is the tuple of the universal components' model states with
//! the set `X` of the (existential tuple, safety automaton state) pairs still
//! consistent with the universal run so far ([`WitnessSet`]). The safety
//! automaton is the automaton of the body itself with every state of empty
//! language removed ([`Monitor::viable_successors`]); no Büchi complementation
//! is needed. The initial states are each initial universal tuple with `X_0`,
//! every (initial existential tuple, automaton state reached by reading joint
//! position 0). A successor is a universal joint step on which `μ_U` holds;
//! its `X'` holds every (existential post-tuple, automaton successor) reached
//! from a member of `X` by an existential joint step on which `μ_E` holds
//! against that universal step, the automaton reading the joint post-position.
//! An empty `X` is absorbing. `X` is stored as the sequence of its members
//! sorted by their identity, so equal sets coalesce.
//!
//! Each member remembers how its existential tuple was reached ([`Partner`]),
//! so a counterexample that ends at an undefined evaluation can name one path
//! per existential variable. The partner is not part of a member's identity:
//! the state a product keeps for a key is the one first discovered, whose
//! members' partners are the paths to it.
//!
//! A letter with an atom that has no value at a member's joint position makes
//! the state it is read into [`Property::Undefined`], carrying the member's
//! partner; no step follows it. The expansion records why it stops in
//! [`HyperProductHalt`], as [`HyperProduct`](crate::hyper::HyperProduct) does, a witness
//! set that would pass `max_witness_set` (FR-184) included.

use std::cell::{Ref, RefCell};
use std::rc::Rc;

use filament_checked::model::temporal::{CheckedFormula, FormulaNodeId, TemporalProfile};
use filament_exact::{Cancel, Meter, ScalarLimits};
use filament_semantic_value::catalog::InternalFault;

use crate::automaton::{
    translate_body, AutomatonError, Letter, Monitor, PropertyAutomaton, StateId,
};
use crate::hyper::joint::{cartesian_iter, Joint, Matched, Options, Reading, Seams};
use crate::hyper::product::{
    ComponentStep, HyperFinding, HyperKey, HyperProductHalt, HyperState, HyperTransition, Property,
};
use crate::hyper::seam::{HyperLetters, ParameterBinding, StepMatch};
use crate::simulation::model::{ModelRestoreError, ModelSimState, ModelSystem};
use crate::simulation::{Expansion, ExpansionStop, IdentityMap, StateKey, TransitionSystem};
use crate::temporal::UndefinedCause;

/// How an existential tuple was reached: the existential half of one joint
/// behaviour.
#[derive(Debug, Eq, PartialEq)]
pub enum Partner {
    /// An initial tuple.
    Initial {
        /// The index of each existential component's initial state among its
        /// subject's initial states, in quantifier order.
        indices: Vec<u32>,
        /// The state key of each existential component's state.
        state_keys: Vec<crate::simulation::StateKey>,
    },
    /// A tuple reached from another by an existential joint step.
    Step {
        /// The tuple the step left.
        before: Rc<Partner>,
        /// The existential components' steps, in quantifier order.
        step: Vec<ComponentStep>,
        /// The state key of each existential component's post-state.
        posts: Vec<crate::simulation::StateKey>,
    },
}

impl Partner {
    /// The state key of each existential component's state, in quantifier order.
    pub fn state_keys(&self) -> &[crate::simulation::StateKey] {
        match self {
            Self::Initial { state_keys, .. } => state_keys,
            Self::Step { posts, .. } => posts,
        }
    }

    /// The initial indices the path starts from and its steps in order, each
    /// with the state keys of the existential post-states.
    pub fn path(&self) -> (&[u32], Vec<PartnerStep<'_>>) {
        let mut steps = Vec::new();
        let mut cursor = self;
        loop {
            match cursor {
                Self::Initial { indices, .. } => {
                    steps.reverse();
                    return (indices, steps);
                }
                Self::Step {
                    before,
                    step,
                    posts,
                } => {
                    steps.push((step.as_slice(), posts.as_slice()));
                    cursor = before;
                }
            }
        }
    }
}

/// One step of a [`Partner`]'s path: the existential components' steps and
/// the state key of each one's post-state.
pub type PartnerStep<'a> = (&'a [ComponentStep], &'a [crate::simulation::StateKey]);

/// One member of a witness set: an existential tuple of model states and the
/// safety automaton state it is in.
#[derive(Clone, Debug)]
pub struct WitnessMember {
    states: Vec<ModelSimState>,
    automaton: StateId,
    partner: Rc<Partner>,
}

impl WitnessMember {
    pub(super) fn restored(
        states: Vec<ModelSimState>,
        automaton: StateId,
        partner: Rc<Partner>,
    ) -> Self {
        Self {
            states,
            automaton,
            partner,
        }
    }

    /// The existential components' model states, in quantifier order.
    pub fn states(&self) -> &[ModelSimState] {
        &self.states
    }

    /// The safety automaton state.
    pub fn automaton(&self) -> StateId {
        self.automaton
    }

    /// How the existential tuple was reached.
    pub fn partner(&self) -> &Rc<Partner> {
        &self.partner
    }

    fn identity(&self) -> (&[crate::simulation::StateKey], usize) {
        (self.partner.state_keys(), self.automaton.index())
    }
}

/// A witness set `X`: its members sorted by identity.
#[derive(Clone, Debug)]
pub struct WitnessSet {
    members: Vec<WitnessMember>,
}

impl WitnessSet {
    pub(super) fn restored(members: Vec<WitnessMember>) -> Self {
        Self { members }
    }

    /// The members, sorted.
    pub fn members(&self) -> &[WitnessMember] {
        &self.members
    }

    /// Whether no member is left.
    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }
}

impl PartialEq for WitnessSet {
    fn eq(&self, other: &Self) -> bool {
        self.members.len() == other.members.len()
            && self
                .members
                .iter()
                .zip(&other.members)
                .all(|(left, right)| left.identity() == right.identity())
    }
}

impl Eq for WitnessSet {}

/// What [`WitnessProduct::new`] reads.
pub struct WitnessInputs<'r, 's> {
    /// The `ModelSystem` of each trace variable's subject, in quantifier
    /// order: the universal variables', then the existential ones'.
    pub systems: Vec<&'r ModelSystem<'s>>,
    /// How many of the leading variables are universal.
    pub universal: usize,
    /// The clause instance: each object parameter's key.
    pub instance: &'r [ParameterBinding],
    /// The body's formula, which must be in the safety fragment.
    pub body: &'r CheckedFormula,
    /// The profile the body was checked under.
    pub profile: TemporalProfile,
    /// The seam to the body's atoms.
    pub letters: &'r dyn HyperLetters,
    /// The seam to `μ_U`; `None` when the clause has no universal conjunct.
    pub universal_match: Option<&'r dyn StepMatch>,
    /// The seam to `μ_E`; `None` when the clause has no existential conjunct.
    pub existential_match: Option<&'r dyn StepMatch>,
    /// FR-126's `max_automaton_states`.
    pub max_automaton_states: u64,
    /// FR-184's `max_witness_set`.
    pub max_witness_set: u64,
    /// The budget of each atom or `μ` evaluation.
    pub meter: ScalarLimits,
    /// The request owner charged once for each canonical tuple generated.
    pub work_admission: &'r dyn super::joint::HyperWorkAdmission,
    /// The run's cancellation handle.
    pub cancel: &'r Cancel,
}

/// The members a successor's `X'` has collected, by identity.
#[derive(Default)]
struct Collected(IdentityMap<(Vec<StateKey>, usize), WitnessMember>);

impl Collected {
    fn new() -> Self {
        Self::default()
    }

    fn len(&self) -> usize {
        self.0.len()
    }

    fn contains(&self, member: &WitnessMember) -> bool {
        self.0.contains_key(&owned_identity(member))
    }

    fn insert(&mut self, member: WitnessMember) {
        self.0.insert(owned_identity(&member), member);
    }

    fn into_ordered_members(self) -> Vec<WitnessMember> {
        self.0.into_values().collect()
    }
}

fn owned_identity(member: &WitnessMember) -> (Vec<StateKey>, usize) {
    let (keys, automaton) = member.identity();
    (keys.to_vec(), automaton)
}

/// The existential joint steps of one member in canonical order, each with the
/// existential components' post-states; `None` when a contract conjunction of
/// the member's expansion is undefined or refused, so its steps are not
/// exactly known.
type Expanded = Option<Vec<(HyperTransition, Vec<ModelSimState>)>>;

/// The first atom of a joint post-position's letter that has no value, why,
/// and the partner whose position it was read at.
type Unread = (FormulaNodeId, UndefinedCause, Rc<Partner>);

/// The witness-set product of a hyper clause's subjects as a
/// [`TransitionSystem`] (ADR-023 HC-2).
pub struct WitnessProduct<'r, 's> {
    joint: Joint<'r, 's>,
    universal: usize,
    monitor: RefCell<Monitor<PropertyAutomaton>>,
    max_witness_set: u64,
    initial: Vec<HyperState>,
}

impl<'r, 's> WitnessProduct<'r, 's> {
    /// Compact reconstruction metadata for an admitted product state.
    pub fn reconstruction_data(
        &self,
        state: &HyperState,
    ) -> Result<super::HyperReconstruction, filament_canonical::Error> {
        super::HyperReconstruction::capture(&self.joint.systems, state)
    }

    /// Restore an admitted product state without evaluating model successors
    /// or matching seams again.
    pub fn restore_reconstruction(
        &self,
        reconstruction: &super::HyperReconstruction,
    ) -> Result<HyperState, ModelRestoreError> {
        reconstruction.restore(&self.joint.systems, &self.automaton())
    }

    /// Translate the body to its safety automaton and bind the product to its
    /// inputs. The initial states are read by [`Self::start`].
    ///
    /// # Errors
    ///
    /// [`AutomatonError`] when the body has no safety automaton, or
    /// `max_automaton_states` admits no state.
    pub fn new(inputs: WitnessInputs<'r, 's>) -> Result<Self, AutomatonError> {
        let automaton = translate_body(
            inputs.body,
            inputs.profile,
            inputs.max_automaton_states,
            Meter::new(inputs.meter).with_cancel(inputs.cancel.clone()),
        )?;
        let atoms = automaton.atoms().to_vec();
        let monitor = Monitor::bad_prefix(automaton, inputs.max_automaton_states)?;
        Ok(Self {
            joint: Joint::new(
                inputs.systems,
                inputs.instance,
                Seams {
                    letters: inputs.letters,
                    universal: inputs.universal_match,
                    existential: inputs.existential_match,
                },
                atoms,
                inputs.meter,
                inputs.work_admission,
                inputs.cancel,
            ),
            universal: inputs.universal,
            monitor: RefCell::new(monitor),
            max_witness_set: inputs.max_witness_set,
            initial: Vec::new(),
        })
    }

    /// Read the initial product states: every tuple of initial universal
    /// states with `X_0`, the existential tuples the safety automaton accepts
    /// at joint position 0.
    ///
    /// # Errors
    ///
    /// The stop the exploration engine takes; [`Self::take_halt`] says why.
    pub fn start(&mut self) -> Result<(), ExpansionStop> {
        let (universal, existential) = self.joint.systems.split_at(self.universal);
        let universal: Vec<Vec<ModelSimState>> = universal
            .iter()
            .enumerate()
            .map(|(component, system)| {
                system.try_initial().map_err(|stop| {
                    self.joint
                        .record(HyperProductHalt::Expansion { component, stop })
                })
            })
            .collect::<Result<_, _>>()?;
        let mut numbered: Vec<Vec<(u32, ModelSimState)>> = Vec::with_capacity(existential.len());
        for (component, system) in existential.iter().enumerate() {
            let mut states = Vec::new();
            for (index, state) in system
                .try_initial()
                .map_err(|stop| {
                    self.joint.record(HyperProductHalt::Expansion {
                        component: self.universal + component,
                        stop,
                    })
                })?
                .into_iter()
                .enumerate()
            {
                let index = u32::try_from(index).map_err(|_| {
                    self.joint
                        .record(HyperProductHalt::Fault(InternalFault::new(
                            "witness-product",
                            "an-initial-state-index-fits-u32",
                        )))
                })?;
                states.push((index, state));
            }
            numbered.push(states);
        }
        let existential = numbered;
        let mut initial = Vec::new();
        let mut universal_tuples = cartesian_iter(&universal);
        while let Some(components) = universal_tuples.try_next_with_retained(
            || self.joint.admit_joint_tuple(),
            || self.joint.admit_tuple_staging(universal.len()),
        )? {
            let mut members = Collected::new();
            let mut undefined = None;
            let mut existential_tuples = cartesian_iter(&existential);
            while let Some(tuple) =
                existential_tuples.try_next_with_retained(
                    || self.joint.admit_joint_tuple(),
                    || self.joint.admit_tuple_staging(existential.len()),
                )?
            {
                let (indices, states): (Vec<u32>, Vec<ModelSimState>) = tuple.into_iter().unzip();
                let mut joint = components.clone();
                joint.extend(states.iter().cloned());
                let state_keys = self.joint.state_keys(&joint)?;
                let partner = Rc::new(Partner::Initial {
                    indices,
                    state_keys: state_keys[self.universal..].to_vec(),
                });
                let letter = match self.joint.reading(&joint)? {
                    Reading::Defined(letter) => letter,
                    Reading::Undefined { atom, cause } => {
                        undefined.get_or_insert((atom, cause, partner));
                        continue;
                    }
                };
                let Some(start) = self.monitor_viable_initial()? else {
                    continue;
                };
                for automaton in self.viable_successors(start, letter)? {
                    self.admit(
                        &mut members,
                        WitnessMember {
                            states: states.clone(),
                            automaton,
                            partner: partner.clone(),
                        },
                    )?;
                }
            }
            let property = match undefined {
                Some((atom, cause, partner)) => Property::Undefined {
                    atom,
                    cause,
                    partner: Some(partner),
                },
                None => Property::Witnesses(WitnessSet {
                    members: members.into_ordered_members(),
                }),
            };
            let property_bytes = match &property {
                Property::Witnesses(witnesses) => u64::try_from(
                    witnesses
                        .members()
                        .len()
                        .saturating_mul(std::mem::size_of::<WitnessMember>()),
                )
                .unwrap_or(u64::MAX)
                .saturating_add(
                    u64::try_from(std::mem::size_of::<Property>()).unwrap_or(u64::MAX),
                ),
                _ => u64::try_from(std::mem::size_of::<Property>()).unwrap_or(u64::MAX),
            };
            self.joint
                .admit_initial_candidate(&components, property_bytes)?;
            let state = HyperState::new(components, property);
            let key = HyperKey::property_key(&self.joint.systems, &state, &self.automaton());
            initial.push(state.with_property_key(key));
        }
        self.initial = initial;
        Ok(())
    }

    /// Why the exploration stopped, once; `None` when it did not stop here.
    pub fn take_halt(&self) -> Option<HyperProductHalt> {
        self.joint.take_halt()
    }

    /// The safety automaton: the states it has reached.
    pub fn automaton(&self) -> Ref<'_, PropertyAutomaton> {
        Ref::map(self.monitor.borrow(), Monitor::automaton)
    }

    fn monitor_viable_initial(&self) -> Result<Option<StateId>, ExpansionStop> {
        self.monitor
            .borrow_mut()
            .viable_initial()
            .map_err(|error| self.automaton_stop(error))
    }

    fn viable_successors(
        &self,
        from: StateId,
        letter: Letter,
    ) -> Result<Vec<StateId>, ExpansionStop> {
        self.monitor
            .borrow_mut()
            .viable_successors(from, letter)
            .map_err(|error| self.automaton_stop(error))
    }

    fn automaton_stop(&self, error: AutomatonError) -> ExpansionStop {
        self.joint.record(match error {
            AutomatonError::StateLimit { limit } => HyperProductHalt::Automaton(limit),
            AutomatonError::Cancelled(cause) => HyperProductHalt::Cancelled(cause),
            AutomatonError::Work { limit_kind, .. } => HyperProductHalt::Meter(limit_kind),
            _ => HyperProductHalt::Fault(InternalFault::new(
                "witness-product",
                "a-reached-automaton-state-expands",
            )),
        })
    }

    /// Add `member` to `collected` unless its identity is already there,
    /// stopping the run when the set would pass `max_witness_set` (FR-184).
    fn admit(&self, collected: &mut Collected, member: WitnessMember) -> Result<(), ExpansionStop> {
        if collected.contains(&member) {
            return Ok(());
        }
        let count = u64::try_from(collected.len())
            .ok()
            .and_then(|held| held.checked_add(1))
            .ok_or_else(|| {
                self.joint
                    .record(HyperProductHalt::Fault(InternalFault::new(
                        "witness-product",
                        "a-witness-set-counts",
                    )))
            })?;
        if count > self.max_witness_set {
            return Err(self.joint.record(HyperProductHalt::WitnessSet(count)));
        }
        let retained_bytes = member.partner.state_keys().iter().fold(
            u64::try_from(std::mem::size_of::<WitnessMember>()).unwrap_or(u64::MAX),
            |total, key| {
                total
                    .saturating_add(u64::try_from(key.as_bytes().len()).unwrap_or(u64::MAX))
                    .saturating_add(
                        u64::try_from(std::mem::size_of::<ModelSimState>())
                            .unwrap_or(u64::MAX),
                    )
            },
        );
        self.joint.admit_candidate_retention(retained_bytes)?;
        collected.insert(member);
        Ok(())
    }

    /// The existential joint steps of `member`, expanded once for all the
    /// universal steps of a state.
    fn expand(
        &self,
        member: &WitnessMember,
        findings: &mut Vec<HyperFinding>,
    ) -> Result<Expanded, ExpansionStop> {
        let mut options: Vec<Options> = Vec::with_capacity(member.states.len());
        let mut unknown = false;
        for (offset, model) in member.states.iter().enumerate() {
            let stepping = self.joint.stepping(self.universal + offset, model)?;
            for contract in &stepping.contracts {
                unknown = true;
                if let Some(contract) = contract.undefined_contract() {
                    findings.push(HyperFinding::MemberUndefined {
                        component: self.universal + offset,
                        contract,
                        partner: member.partner.clone(),
                    });
                }
            }
            options.push(stepping.options);
        }
        if unknown {
            return Ok(None);
        }
        self.joint.joint_steps(&options).map(Some)
    }

    /// `X'` for the universal joint step `step` with post-states `posts`: the
    /// members of `members` carried over every existential joint step on which
    /// `μ_E` holds, with the findings the evaluation made on the way.
    fn carry(
        &self,
        members: &WitnessSet,
        step: &HyperTransition,
        posts: &[ModelSimState],
        expansions: &mut [Option<Expanded>],
        findings: &mut Vec<HyperFinding>,
    ) -> Result<(Collected, Option<Unread>), ExpansionStop> {
        let mut next = Collected::new();
        let mut undefined = None;
        for (index, member) in members.members().iter().enumerate() {
            let Some(slot) = expansions.get_mut(index) else {
                return Err(self
                    .joint
                    .record(HyperProductHalt::Fault(InternalFault::new(
                        "witness-product",
                        "a-member-has-an-expansion-slot",
                    ))));
            };
            if slot.is_none() {
                let expanded = self.expand(member, findings)?;
                if expanded.is_none() {
                    findings.push(HyperFinding::MemberContract);
                }
                *slot = Some(expanded);
            }
            let Some(Some(steps)) = slot.as_ref() else {
                continue;
            };
            for (existential, eposts) in steps {
                let mut taken = step.0.clone();
                taken.extend(existential.0.iter().cloned());
                let joint_step = HyperTransition(taken);
                let mut joint_posts = posts.to_vec();
                joint_posts.extend(eposts.iter().cloned());
                match self.joint.matched_existential(&joint_step)? {
                    Matched::Holds => {}
                    Matched::Fails => continue,
                    Matched::Undefined { conjunct, cause } => {
                        findings.push(HyperFinding::ExistentialMatchUndefined {
                            posts: self.joint.state_keys(&joint_posts)?,
                            step: joint_step,
                            conjunct,
                            cause,
                            partner: member.partner.clone(),
                        });
                        continue;
                    }
                    Matched::Refused => {
                        findings.push(HyperFinding::MatchRefused);
                        continue;
                    }
                }
                let state_keys = self.joint.state_keys(&joint_posts)?;
                let partner = Rc::new(Partner::Step {
                    before: member.partner.clone(),
                    step: existential.0.clone(),
                    posts: state_keys[self.universal..].to_vec(),
                });
                let letter = match self.joint.reading(&joint_posts)? {
                    Reading::Defined(letter) => letter,
                    Reading::Undefined { atom, cause } => {
                        undefined.get_or_insert((atom, cause, partner));
                        continue;
                    }
                };
                for automaton in self.viable_successors(member.automaton, letter)? {
                    self.admit(
                        &mut next,
                        WitnessMember {
                            states: eposts.clone(),
                            automaton,
                            partner: partner.clone(),
                        },
                    )?;
                }
            }
        }
        Ok((next, undefined))
    }
}

impl TransitionSystem for WitnessProduct<'_, '_> {
    type State = HyperState;
    type TransitionId = HyperTransition;
    type Key = HyperKey;
    type Finding = HyperFinding;

    type InitialError = std::convert::Infallible;

    fn initial_iter(&self) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
        self.initial.iter().cloned().map(Ok)
    }

    fn key(&self, state: &HyperState) -> HyperKey {
        let key = HyperKey::of(&self.joint.systems, state, None);
        if let Some(error) = key.automaton_error() {
            self.joint.record(HyperProductHalt::AutomatonKey(error));
        }
        key
    }

    fn successors(
        &self,
        state: &HyperState,
    ) -> Result<Expansion<HyperTransition, HyperState, HyperFinding>, ExpansionStop> {
        self.joint.poll()?;
        let members = match &state.property {
            // The first phase ends at this state; nothing follows it.
            Property::Undefined { .. } => {
                return Ok(Expansion {
                    successors: Vec::new(),
                    findings: Vec::new(),
                })
            }
            Property::Witnesses(members) => members,
            Property::After(_)
            | Property::Dead
            | Property::Rejected
            | Property::MatchUndefined { .. } => {
                return Err(self
                    .joint
                    .record(HyperProductHalt::Fault(InternalFault::new(
                        "witness-product",
                        "a-witness-state-has-a-witness-set",
                    ))))
            }
        };
        let mut findings = Vec::new();
        let mut options: Vec<Options> = Vec::with_capacity(state.components.len());
        for (component, model) in state.components.iter().enumerate() {
            let stepping = self.joint.stepping(component, model)?;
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
        let mut successors = Vec::new();
        let mut expansions: Vec<Option<Expanded>> = vec![None; members.members().len()];
        for (step, posts) in self.joint.joint_steps(&options)? {
            match self.joint.matched_universal(&step)? {
                Matched::Holds => {}
                Matched::Fails => continue,
                Matched::Undefined { conjunct, cause } => {
                    findings.push(HyperFinding::MatchUndefined {
                        posts: self.joint.state_keys(&posts)?,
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
            let (next, undefined) =
                self.carry(members, &step, &posts, &mut expansions, &mut findings)?;
            let next_state = HyperState::new(
                posts.clone(),
                Property::Witnesses(WitnessSet {
                    members: next.into_ordered_members(),
                }),
            );
            let key = HyperKey::property_key(&self.joint.systems, &next_state, &self.automaton());
            successors.push((step.clone(), next_state.with_property_key(key)));
            if let Some((atom, cause, partner)) = undefined {
                let next_state = HyperState::new(
                    posts,
                    Property::Undefined {
                        atom,
                        cause,
                        partner: Some(partner),
                    },
                );
                let key =
                    HyperKey::property_key(&self.joint.systems, &next_state, &self.automaton());
                successors.push((step, next_state.with_property_key(key)));
            }
        }
        Ok(Expansion {
            successors,
            findings,
        })
    }
}

#[cfg(test)]
mod collected_tests {
    use super::*;
    use ix_trace_rs::trace;

    fn member(key: &[u8]) -> WitnessMember {
        WitnessMember::restored(
            Vec::new(),
            StateId(0),
            Rc::new(Partner::Initial {
                indices: Vec::new(),
                state_keys: vec![crate::simulation::StateKey::from_canonical_bytes(
                    key.to_vec(),
                )],
            }),
        )
    }

    #[test]
    #[trace("FR-184-AC-2")]
    fn collected_distinguishes_and_orders_full_identities() {
        let first = member(b"a");
        let second = member(b"b");
        let mut collected = Collected::new();
        assert!(!collected.contains(&first));
        collected.insert(first.clone());
        assert!(collected.contains(&first));
        assert!(!collected.contains(&second));
        collected.insert(second.clone());
        assert_eq!(collected.len(), 2);
        let ordered = collected.into_ordered_members();
        assert_eq!(ordered[0].identity(), first.identity());
        assert_eq!(ordered[1].identity(), second.identity());
    }
}
