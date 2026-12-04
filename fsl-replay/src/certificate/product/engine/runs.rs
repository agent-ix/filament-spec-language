// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned lockstep product of the negated body or the body itself.

use super::super::automaton::Automaton;
use super::joint::{cartesian, Joint, Matched, Options, Reading, Seams};
use super::reader::Reader;
use super::{copy::CopyAction, key};
use crate::certificate::automaton::PropertyAutomaton;
use filament_exact::{Cancel, ScalarLimits};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::automaton::{AutomatonError, StateId};
use fsl_eval::hyper::{
    Halt, HyperFinding, HyperKey, HyperState, HyperTransition, ParameterBinding, Property,
    PropertyKey,
};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::{
    ConstraintValue, Expansion, ExpansionStop, OfferedReductions, Permutation, StateKey,
    SymmetryGroup, TransitionSystem,
};
use fsl_semantics::check::{CheckedHyperClause, HyperForm};
use std::cell::{Cell, Ref, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

#[derive(Clone, Copy)]
enum Before {
    Start,
    At(StateId),
    Dead,
}

pub(super) struct Runs<'r, 's> {
    pub(super) joint: Joint<'r, 's>,
    pub(super) automaton: RefCell<Automaton<'r>>,
    pub(super) copy_swap: Option<CopyAction>,
    pub(super) key_generators: Vec<Permutation>,
    constraint: Option<&'r str>,
    boundary: Cell<u64>,
    start: StateId,
    initial: Vec<HyperState>,
    no_run_contracts: RefCell<BTreeMap<Vec<StateKey>, bool>>,
    reads_no_run: bool,
}

impl<'r, 's> Runs<'r, 's> {
    pub(super) fn new(
        clause: &CheckedHyperClause,
        systems: Vec<&'r ModelSystem<'s>>,
        instance: &'r [ParameterBinding],
        reader: &'r Reader<'r, 's>,
        max_states: u64,
        meter: ScalarLimits,
        cancel: &'r Cancel,
        copy_swap: Option<CopyAction>,
        key_generators: Vec<Permutation>,
        constraint: Option<&'r str>,
    ) -> Result<Self, AutomatonError> {
        let generators: Vec<Vec<usize>> = copy_swap
            .iter()
            .flat_map(|copy| {
                copy.generators
                    .iter()
                    .map(|generator| generator.atoms().to_vec())
            })
            .collect();
        let mut automaton = Automaton::new(
            clause,
            max_states,
            copy_swap.as_ref().map(|_| generators.as_slice()),
            cancel,
        )?;
        let start = automaton.initial()?.ok_or(AutomatonError::Invariant {
            invariant: "a-run-product-has-its-initial-automaton-state",
        })?;
        let symmetric = automaton.is_symmetric();
        let atoms = automaton.atoms().to_vec();
        let checked = clause.evaluator_view();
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
            copy_swap: copy_swap.filter(|_| symmetric),
            key_generators,
            constraint,
            boundary: Cell::new(0),
            start,
            initial: Vec::new(),
            no_run_contracts: RefCell::new(BTreeMap::new()),
            reads_no_run: matches!(clause.form(), Some(HyperForm::SingleExistential)),
        })
    }

    pub(super) fn initial_states(&self) -> &[HyperState] {
        &self.initial
    }
    pub(super) fn model_systems(&self) -> &[&'r ModelSystem<'s>] {
        &self.joint.systems
    }

    pub(super) fn automaton(&self) -> Ref<'_, PropertyAutomaton> {
        Ref::map(self.automaton.borrow(), Automaton::engine)
    }

    pub(super) fn systems(&self) -> &[&'r ModelSystem<'s>] {
        &self.joint.systems
    }

    pub(super) fn property_key(&self, property: &Property) -> PropertyKey {
        let state = HyperState {
            components: Vec::new(),
            property: property.clone(),
            property_key: None,
            unknown_successors: false,
        };
        key::property(&self.joint.systems, &state, &self.automaton.borrow())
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
            if self.cut(&components)? {
                self.boundary.set(self.boundary.get().saturating_add(1));
                continue;
            }
            let reading = self.joint.reading(&components)?;
            for property in self.step(Before::Start, &reading)? {
                let state = self.created(components.clone(), property)?;
                self.joint.check_halt()?;
                initial.push(state);
            }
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

    pub(super) fn swaps_copies(&self) -> bool {
        self.copy_swap.is_some()
    }

    pub(super) fn boundary_states(&self) -> u64 {
        self.boundary.get()
    }

    fn cut(&self, components: &[ModelSimState]) -> Result<bool, ExpansionStop> {
        let Some(name) = self.constraint else {
            return Ok(false);
        };
        let mut cut = false;
        for (component, (system, state)) in self.joint.systems.iter().zip(components).enumerate() {
            match system
                .constraint_value(state, name)
                .map_err(|stop| self.joint.record(Halt::Expansion { component, stop }))?
            {
                ConstraintValue::Holds => {}
                ConstraintValue::Boundary => cut = true,
                ConstraintValue::Undefined { cause, .. } => {
                    return Err(self.joint.record(Halt::ConstraintUndefined(cause)))
                }
                ConstraintValue::FamilyIncomplete(cause) => {
                    return Err(self.joint.record(Halt::ConstraintFamilyIncomplete(cause)))
                }
            }
        }
        Ok(cut)
    }

    fn created(
        &self,
        components: Vec<ModelSimState>,
        property: Property,
    ) -> Result<HyperState, ExpansionStop> {
        let unknown_successors = self.reads_no_run
            && matches!(property, Property::Dead)
            && self.unknown_successors(&components)?;
        self.joint.check_halt()?;
        let property_key = self.property_key(&property);
        self.joint.check_halt()?;
        Ok(HyperState {
            property_key: Some(Rc::new(property_key)),
            components,
            property,
            unknown_successors,
        })
    }

    fn unknown_successors(&self, components: &[ModelSimState]) -> Result<bool, ExpansionStop> {
        let keys = self.joint.state_keys(components)?;
        if let Some(known) = self.no_run_contracts.borrow().get(&keys) {
            return Ok(*known);
        }
        let mut unknown = false;
        for (component, model) in components.iter().enumerate() {
            self.joint.poll()?;
            unknown |= self
                .joint
                .stepping(component, model)?
                .contracts
                .into_iter()
                .any(|finding| {
                    finding.undefined_contract().is_some() || finding.is_refused_contract()
                });
        }
        self.no_run_contracts.borrow_mut().insert(keys, unknown);
        Ok(unknown)
    }

    fn step(&self, before: Before, reading: &Reading) -> Result<Vec<Property>, ExpansionStop> {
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
        let targets =
            self.automaton
                .borrow_mut()
                .next(from, letter)
                .map_err(|error| match error {
                    AutomatonError::StateLimit { limit } => {
                        self.joint.record(Halt::Automaton(limit))
                    }
                    _ => self.joint.record(Halt::Fault(InternalFault::new(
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

impl TransitionSystem for Runs<'_, '_> {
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
    ) -> Option<Result<(HyperState, Permutation), ExpansionStop>> {
        if self.copy_swap.is_none() && self.key_generators.is_empty() {
            return None;
        }
        Some(self.canonicalise(state))
    }

    fn successors(
        &self,
        state: &HyperState,
    ) -> Result<Expansion<HyperTransition, HyperState, HyperFinding>, ExpansionStop> {
        self.joint.poll()?;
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
                return Err(self.joint.record(Halt::Fault(InternalFault::new(
                    "hyper-product",
                    "a-self-composition-state-has-no-witness-set",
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
        // The joint steps in the canonical order of their identities, so the
        // first undefined `μ_U` is the first in canonical order (FR-176-AC-4).
        let mut successors = Vec::new();
        let mut cut = false;
        for (step, posts) in self.joint.joint_steps(&options)? {
            match self.joint.matched_universal(&step)? {
                Matched::Fails => continue,
                Matched::Holds => {}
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
            if self.cut(&posts)? {
                cut = true;
                continue;
            }
            let reading = self.joint.reading(&posts)?;
            for property in self.step(before, &reading)? {
                self.joint.check_halt()?;
                successors.push((step.clone(), self.created(posts.clone(), property)?));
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
