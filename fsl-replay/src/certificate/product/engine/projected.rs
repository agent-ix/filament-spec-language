// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned projected skip/visible transition relation.

use super::super::automaton::Automaton;
use super::joint::{cartesian, Joint, Matched, Options, Reading, Seams};
use super::{key, reader::Reader};
use crate::certificate::automaton::PropertyAutomaton;
use filament_exact::{Cancel, ScalarLimits};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::{AutomatonError, StateId};
use fsl_eval::hyper::{
    ComponentStep, Halt, HyperFinding, HyperKey, HyperState, HyperTransition, ParameterBinding,
    Property,
};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::{Expansion, ExpansionStop, TransitionSystem};
use fsl_semantics::check::CheckedHyperClause;
use std::cell::{Ref, RefCell};
use std::collections::BTreeSet;

pub(super) struct Projected<'r, 's> {
    joint: Joint<'r, 's>,
    automaton: RefCell<Automaton<'r>>,
    skips: Vec<BTreeSet<String>>,
    initial: Vec<HyperState>,
}

impl<'r, 's> Projected<'r, 's> {
    pub(super) fn new(
        clause: &CheckedHyperClause,
        systems: Vec<&'r ModelSystem<'s>>,
        instance: &'r [ParameterBinding],
        reader: &'r Reader<'r, 's>,
        max_states: u64,
        meter: ScalarLimits,
        cancel: &'r Cancel,
    ) -> Result<Self, AutomatonError> {
        let automaton = Automaton::new(clause, max_states, None, cancel)?;
        let checked = clause.evaluator_view();
        let atoms = automaton.atoms().to_vec();
        let skips = systems
            .iter()
            .map(|system| {
                checked
                    .align_skip()
                    .iter()
                    .filter_map(|key| system.operation_text_of(key))
                    .map(str::to_owned)
                    .collect()
            })
            .collect();
        Ok(Self {
            joint: Joint::new(
                systems,
                instance,
                Seams {
                    reader,
                    universal: !checked.mu_universal().is_empty(),
                    existential: false,
                },
                atoms,
                meter,
                cancel,
            ),
            automaton: RefCell::new(automaton),
            skips,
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

    fn read(&self, from: Option<StateId>, reading: &Reading) -> Result<Property, ExpansionStop> {
        let letter = match reading {
            Reading::Undefined { atom, cause } => {
                return Ok(Property::Undefined {
                    atom: *atom,
                    cause: cause.clone(),
                    partner: None,
                })
            }
            Reading::Defined(letter) => *letter,
        };
        let mut automaton = self.automaton.borrow_mut();
        let from = match from {
            Some(from) => from,
            None => automaton
                .initial()
                .map_err(|error| self.stop(error))?
                .ok_or_else(|| {
                    self.joint.record(Halt::Fault(InternalFault::new(
                        "projected-product",
                        "a-projected-monitor-has-an-initial-state",
                    )))
                })?,
        };
        let mut next = automaton
            .next(from, letter)
            .map_err(|error| self.stop(error))?;
        if next.len() != 1 {
            return Err(self.joint.record(Halt::Fault(InternalFault::new(
                "projected-product",
                "a-projected-monitor-step-has-one-target",
            ))));
        }
        let next = next.pop().ok_or_else(|| {
            self.joint.record(Halt::Fault(InternalFault::new(
                "projected-product",
                "a-projected-monitor-step-has-one-target",
            )))
        })?;
        if automaton
            .projected_rejects(next)
            .map_err(|error| self.stop(error))?
        {
            Ok(Property::Rejected)
        } else {
            Ok(Property::After(next))
        }
    }

    pub(super) fn start(&mut self) -> Result<(), ExpansionStop> {
        let lists: Vec<Vec<ModelSimState>> = self
            .joint
            .systems
            .iter()
            .map(|system| system.initial())
            .collect();
        let mut initial = Vec::new();
        for components in cartesian(&lists) {
            let reading = self.joint.reading(&components)?;
            let property = self.read(None, &reading)?;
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

    pub(super) fn skipped(&self, component: usize, transition: &ModelTransition) -> bool {
        self.skips
            .get(component)
            .is_some_and(|skips| skips.contains(transition.operation()))
    }

    fn stop(&self, error: AutomatonError) -> ExpansionStop {
        self.joint.record(match error {
            AutomatonError::StateLimit { limit } => Halt::Automaton(limit),
            _ => Halt::Fault(InternalFault::new(
                "projected-product",
                "a-reached-monitor-state-steps",
            )),
        })
    }
}

impl TransitionSystem for Projected<'_, '_> {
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
        let monitor = match &state.property {
            // The first phase ends at this state; nothing follows it.
            Property::Undefined { .. } | Property::Rejected | Property::MatchUndefined { .. } => {
                return Ok(Expansion {
                    successors: Vec::new(),
                    findings: Vec::new(),
                })
            }
            Property::After(at) => *at,
            Property::Dead | Property::Witnesses(_) => {
                return Err(self.joint.record(Halt::Fault(InternalFault::new(
                    "projected-product",
                    "a-projected-state-has-a-monitor-state",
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
            // A terminal component's stutter step is no step of a projected
            // path (ADR-023 PA-3).
            options.push(
                stepping
                    .options
                    .into_iter()
                    .filter(|(step, _)| matches!(step, ComponentStep::Model(_)))
                    .collect(),
            );
        }
        let mut successors = Vec::new();
        // The skip moves: one component steps, the others and the monitor stay.
        for (component, moves) in options.iter().enumerate() {
            for (step, post) in moves {
                let ComponentStep::Model(transition) = step else {
                    continue;
                };
                if !self.skipped(component, transition) {
                    continue;
                }
                let mut components = state.components.clone();
                components[component] = post.clone();
                let mut joint = vec![ComponentStep::Stay; components.len()];
                joint[component] = step.clone();
                let next = key::state(
                    components,
                    state.property.clone(),
                    false,
                    &self.joint.systems,
                    &self.automaton.borrow(),
                );
                self.joint.check_halt()?;
                successors.push((HyperTransition(joint), next));
            }
        }
        // The visible moves: every component takes a visible step together.
        let visible: Vec<Options> = options
            .iter()
            .enumerate()
            .map(|(component, moves)| {
                moves
                    .iter()
                    .filter(|(step, _)| {
                        matches!(step, ComponentStep::Model(transition)
                            if !self.skipped(component, transition))
                    })
                    .cloned()
                    .collect()
            })
            .collect();
        for (step, posts) in self.joint.joint_steps(&visible)? {
            let property = match self.joint.matched_universal(&step)? {
                Matched::Fails => continue,
                Matched::Holds => {
                    let reading = self.joint.reading(&posts)?;
                    self.read(Some(monitor), &reading)?
                }
                Matched::Undefined { conjunct, cause } => {
                    Property::MatchUndefined { conjunct, cause }
                }
                Matched::Refused => {
                    findings.push(HyperFinding::MatchRefused);
                    continue;
                }
            };
            let next = key::state(
                posts,
                property,
                false,
                &self.joint.systems,
                &self.automaton.borrow(),
            );
            self.joint.check_halt()?;
            successors.push((step, next));
        }
        Ok(Expansion {
            successors,
            findings,
        })
    }
}
