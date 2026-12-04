// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned viable witness-set transition relation.

use super::super::automaton::Automaton;
use super::joint::{cartesian, Joint, Matched, Options, Reading, Seams};
use super::{key, reader::Reader};
use crate::certificate::automaton::PropertyAutomaton;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, ScalarLimits};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::automaton::{AutomatonError, Letter, StateId};
use fsl_eval::hyper::{
    Halt, HyperFinding, HyperKey, HyperState, HyperTransition, ParameterBinding, Partner, Property,
    WitnessMember, WitnessSet,
};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::{Expansion, ExpansionStop, StateKey, TransitionSystem};
use fsl_eval::temporal::UndefinedCause;
use fsl_semantics::check::CheckedHyperClause;
use std::cell::{Ref, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

type Collected = BTreeMap<(Vec<StateKey>, usize), WitnessMember>;
type Expanded = Option<Vec<(HyperTransition, Vec<ModelSimState>)>>;
type Unread = (FormulaNodeId, UndefinedCause, Rc<Partner>);

pub(super) struct Witness<'r, 's> {
    joint: Joint<'r, 's>,
    universal: usize,
    automaton: RefCell<Automaton<'r>>,
    max_witness_set: u64,
    initial: Vec<HyperState>,
}

impl<'r, 's> Witness<'r, 's> {
    pub(super) fn new(
        clause: &CheckedHyperClause,
        systems: Vec<&'r ModelSystem<'s>>,
        instance: &'r [ParameterBinding],
        reader: &'r Reader<'r, 's>,
        max_states: u64,
        max_witness_set: u64,
        meter: ScalarLimits,
        cancel: &'r Cancel,
    ) -> Result<Self, AutomatonError> {
        let automaton = Automaton::new(clause, max_states, None, cancel)?;
        let atoms = automaton.atoms().to_vec();
        let checked = clause.evaluator_view();
        let universal = checked
            .quantifiers()
            .iter()
            .filter(|q| q.kind() == filament_checked::model::hyper::QuantifierKind::Forall)
            .count();
        Ok(Self {
            joint: Joint::new(
                systems,
                instance,
                Seams {
                    reader,
                    universal: !checked.mu_universal().is_empty(),
                    existential: !checked.mu_existential().is_empty(),
                },
                atoms,
                meter,
                cancel,
            ),
            universal,
            automaton: RefCell::new(automaton),
            max_witness_set,
            initial: Vec::new(),
        })
    }

    pub(super) fn initial_states(&self) -> &[HyperState] {
        &self.initial
    }
    pub(super) fn model_systems(&self) -> &[&'r ModelSystem<'s>] {
        &self.joint.systems
    }

    pub(super) fn restore(
        &self,
        record: &fsl_eval::hyper::HyperReconstruction,
    ) -> Result<HyperState, fsl_eval::simulation::model::ModelRestoreError> {
        super::reconstruction::restore(record, &self.joint.systems, &self.automaton.borrow())
    }

    pub(super) fn automaton(&self) -> Ref<'_, PropertyAutomaton> {
        Ref::map(self.automaton.borrow(), Automaton::engine)
    }

    pub(super) fn start(&mut self) -> Result<(), ExpansionStop> {
        let (universal, existential) = self.joint.systems.split_at(self.universal);
        let universal: Vec<Vec<ModelSimState>> =
            universal.iter().map(|system| system.initial()).collect();
        let mut numbered: Vec<Vec<(u32, ModelSimState)>> = Vec::with_capacity(existential.len());
        for system in existential {
            let mut states = Vec::new();
            for (index, state) in system.initial().into_iter().enumerate() {
                let index = u32::try_from(index).map_err(|_| {
                    self.joint.record(Halt::Fault(InternalFault::new(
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
        for components in cartesian(&universal) {
            let mut members = Collected::new();
            let mut undefined = None;
            for tuple in cartesian(&existential) {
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
                    members: members.into_values().collect(),
                }),
            };
            let state = key::state(
                components,
                property,
                false,
                &self.joint.systems,
                &self.automaton.borrow(),
            );
            self.joint.check_halt()?;
            initial.push(state);
        }
        self.initial = initial;
        Ok(())
    }

    pub(super) fn check_halt(&self) -> Result<(), ExpansionStop> {
        self.joint.check_halt()
    }

    pub(super) fn take_halt(&self) -> Option<super::EngineHalt> {
        self.joint.take_halt()
    }

    fn monitor_viable_initial(&self) -> Result<Option<StateId>, ExpansionStop> {
        self.automaton
            .borrow_mut()
            .initial()
            .map_err(|error| self.automaton_stop(error))
    }

    fn viable_successors(
        &self,
        from: StateId,
        letter: Letter,
    ) -> Result<Vec<StateId>, ExpansionStop> {
        self.automaton
            .borrow_mut()
            .next(from, letter)
            .map_err(|error| self.automaton_stop(error))
    }

    fn automaton_stop(&self, error: AutomatonError) -> ExpansionStop {
        self.joint.record(match error {
            AutomatonError::StateLimit { limit } => Halt::Automaton(limit),
            _ => Halt::Fault(InternalFault::new(
                "witness-product",
                "a-reached-automaton-state-expands",
            )),
        })
    }

    fn admit(&self, collected: &mut Collected, member: WitnessMember) -> Result<(), ExpansionStop> {
        let identity = (
            key::partner_keys(&member.partner).to_vec(),
            member.automaton.0,
        );
        if collected.contains_key(&identity) {
            return Ok(());
        }
        let count = u64::try_from(collected.len())
            .ok()
            .and_then(|held| held.checked_add(1))
            .ok_or_else(|| {
                self.joint.record(Halt::Fault(InternalFault::new(
                    "witness-product",
                    "a-witness-set-counts",
                )))
            })?;
        if count > self.max_witness_set {
            return Err(self.joint.record(Halt::WitnessSet(count)));
        }
        self.joint.check_halt()?;
        collected.insert(identity, member);
        Ok(())
    }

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
        for (index, member) in members.members.iter().enumerate() {
            let Some(slot) = expansions.get_mut(index) else {
                return Err(self.joint.record(Halt::Fault(InternalFault::new(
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

impl TransitionSystem for Witness<'_, '_> {
    type State = HyperState;
    type TransitionId = HyperTransition;
    type Key = HyperKey;
    type Finding = HyperFinding;

    type InitialError = std::convert::Infallible;

    fn initial_iter(&self) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
        self.initial.iter().cloned().map(Ok)
    }

    fn key(&self, state: &HyperState) -> HyperKey {
        let key = key::of(&self.joint.systems, state, &self.automaton.borrow());
        if let Some(error) = key::automaton_error(&key) {
            self.joint.record(Halt::AutomatonKey(error));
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
                return Err(self.joint.record(Halt::Fault(InternalFault::new(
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
        let mut expansions: Vec<Option<Expanded>> = vec![None; members.members.len()];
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
            let next_state = key::state(
                posts.clone(),
                Property::Witnesses(WitnessSet {
                    members: next.into_values().collect(),
                }),
                false,
                &self.joint.systems,
                &self.automaton.borrow(),
            );
            self.joint.check_halt()?;
            successors.push((step.clone(), next_state));
            if let Some((atom, cause, partner)) = undefined {
                let next_state = key::state(
                    posts,
                    Property::Undefined {
                        atom,
                        cause,
                        partner: Some(partner),
                    },
                    false,
                    &self.joint.systems,
                    &self.automaton.borrow(),
                );
                self.joint.check_halt()?;
                successors.push((step, next_state));
            }
        }
        Ok(Expansion {
            successors,
            findings,
        })
    }
}
