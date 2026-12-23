// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-176, FR-177 (ADR-023 HC-1, HC-2): what the self-composition product and
//! the witness-set product share: the components' systems, the cache of joint
//! letters, the seams to the clause evaluator, the joint steps in canonical
//! order and the record of why an exploration stopped.

use std::cell::RefCell;
use std::collections::BTreeMap;

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::Stop;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use crate::automaton::{Atom, Letter};
use crate::context::EvalContext;
use crate::hyper::product::{ComponentStep, HyperProductHalt, HyperTransition};
use crate::hyper::seam::{
    HyperLetters, MatchIncomplete, MatchReading, ParameterBinding, StepLabel, StepMatch,
};
use crate::model_subject::AtomStop;
use crate::simulation::model::{ModelFinding, ModelSimState, ModelSystem};
use crate::simulation::{ExpansionFailure, TransitionSystem};
use crate::temporal::{AtomReading, UndefinedCause};
use fsl_foundation::diagnostic::EncodingRefusal;

/// `resource_exhausted`/`insufficient-next-charge`, the code of an expansion
/// that stopped; [`HyperProductHalt`] records which stop it was.
const STOPPED: CatalogCode = CatalogCode::new("resource_exhausted", "insufficient-next-charge");

/// One joint position's letter, or the first atom that has no value there.
#[derive(Clone, Debug)]
pub(super) enum Reading {
    Defined(Letter),
    Undefined {
        atom: FormulaNodeId,
        cause: UndefinedCause,
    },
}

/// What `μ` made of one joint step.
pub(super) enum Matched {
    Holds,
    Fails,
    Undefined {
        conjunct: usize,
        cause: UndefinedCause,
    },
    Refused,
}

/// A component's step options out of its expansion: each enabled transition
/// and its post-state, or the stutter step at a terminal component.
pub(super) type Options = Vec<(ComponentStep, ModelSimState)>;

/// One component's expansion, as a product reads it.
pub(super) struct Stepping {
    /// The component's step options.
    pub(super) options: Options,
    /// The transition identities its model state enables (ADR-018 FA-2),
    /// ascending and without repeats.
    pub(super) enabled: Vec<ModelTransition>,
    /// The contract conjunctions its expansion evaluated undefined or
    /// refused.
    pub(super) contracts: Vec<ModelFinding>,
}

/// The seams a product reads a joint position through.
pub(super) struct Seams<'r> {
    /// The body's atoms.
    pub(super) letters: &'r dyn HyperLetters,
    /// `μ_U`, when the clause has a universal conjunct.
    pub(super) universal: Option<&'r dyn StepMatch>,
    /// `μ_E`, when the clause has an existential conjunct.
    pub(super) existential: Option<&'r dyn StepMatch>,
}

/// The components' systems and the seams a product reads a joint position
/// through. It holds no context: each read runs under the context of the
/// [`TransitionSystem`] call that asks for it.
pub(super) struct Joint<'r, 's> {
    pub(super) systems: Vec<&'r ModelSystem<'s>>,
    instance: &'r [ParameterBinding],
    seams: Seams<'r>,
    atoms: Vec<FormulaNodeId>,
    readings: RefCell<BTreeMap<Vec<crate::simulation::StateKey>, Reading>>,
    halt: RefCell<Option<HyperProductHalt>>,
}

impl<'r, 's> Joint<'r, 's> {
    pub(super) fn new(
        systems: Vec<&'r ModelSystem<'s>>,
        instance: &'r [ParameterBinding],
        seams: Seams<'r>,
        atoms: Vec<FormulaNodeId>,
    ) -> Self {
        Self {
            systems,
            instance,
            seams,
            atoms,
            readings: RefCell::new(BTreeMap::new()),
            halt: RefCell::new(None),
        }
    }

    /// Why the exploration stopped, once; `None` when it did not stop here.
    pub(super) fn take_halt(&self) -> Option<HyperProductHalt> {
        self.halt.borrow_mut().take()
    }

    /// Record why the run stops, keeping the first reason, and return the stop
    /// the exploration engine takes.
    pub(super) fn record(&self, halt: HyperProductHalt) -> ExpansionFailure {
        let mut slot = self.halt.borrow_mut();
        if slot.is_none() {
            *slot = Some(halt);
        }
        if let Some(HyperProductHalt::Encoding(EncodingRefusal::Allocation { requested })) =
            slot.as_ref()
        {
            return ExpansionFailure::allocation(*requested);
        }
        if let Some(HyperProductHalt::Atom(AtomStop::Unobservable(stop))) = slot.as_ref() {
            if matches!(
                stop,
                ExpansionFailure::Allocation { .. } | ExpansionFailure::Stopped(_)
            ) {
                return stop.clone();
            }
        }
        if let Some(HyperProductHalt::Atom(AtomStop::Refused(outcome))) = slot.as_ref() {
            if let Some(stop) = outcome.allocation_stop() {
                return stop;
            }
        }
        if let Some(HyperProductHalt::Expansion { stop, .. }) = slot.as_ref() {
            if matches!(
                stop,
                ExpansionFailure::Allocation { .. } | ExpansionFailure::Stopped(_)
            ) {
                return stop.clone();
            }
        }
        ExpansionFailure::Fault(STOPPED)
    }

    /// Whether `ctx`'s bounds still admit work; a stop is recorded and
    /// carried.
    pub(super) fn poll(&self, ctx: &EvalContext<'_>) -> Result<(), ExpansionFailure> {
        ctx.bounds()
            .poll()
            .map_err(|stop| self.record(HyperProductHalt::from(stop)))
    }

    /// The FR-101 state key of each component, encoded under `ctx`.
    pub(super) fn state_keys(
        &self,
        components: &[ModelSimState],
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<crate::simulation::StateKey>, ExpansionFailure> {
        self.systems
            .iter()
            .zip(components)
            .enumerate()
            .map(|(component, (system, state))| {
                let keyed = system.state_key(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    ctx,
                );
                keyed
                    .map(|(bytes, _)| crate::simulation::StateKey::from_canonical_bytes(bytes))
                    .map_err(|error| {
                        self.record(match error {
                            crate::simulation::StateKeyError::Encoding(refusal) => {
                                HyperProductHalt::Encoding(refusal)
                            }
                            crate::simulation::StateKeyError::Stopped(stop) => {
                                HyperProductHalt::from(stop)
                            }
                            crate::simulation::StateKeyError::NotAStop(stop) => {
                                HyperProductHalt::Expansion {
                                    component,
                                    stop: crate::simulation::ExpansionFailure::from_stop(stop.0),
                                }
                            }
                        })
                    })
            })
            .collect()
    }

    /// The letter of the joint position `components`, read once per tuple of
    /// model states, its atoms evaluated under `ctx`.
    #[implements("FR-090-AC-27")]
    pub(super) fn reading(
        &self,
        components: &[ModelSimState],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Reading, ExpansionFailure> {
        let state_keys = self.state_keys(components, ctx)?;
        if let Some(known) = self.readings.borrow().get(&state_keys) {
            return Ok(known.clone());
        }
        let states: Vec<&ModelSimState> = components.iter().collect();
        let mut letter = Letter::default();
        let mut reading = None;
        for (index, atom) in self.atoms.iter().enumerate() {
            self.poll(ctx)?;
            let value = self
                .seams
                .letters
                .atom(*atom, self.instance, &states, ctx)
                .map_err(|stop| match stop {
                    AtomStop::Stopped(stop) => self.record(HyperProductHalt::from(stop)),
                    other => self.record(HyperProductHalt::Atom(other)),
                })?;
            match value {
                AtomReading::True => {
                    let atom = Atom::new(index).map_err(|_| {
                        self.record(HyperProductHalt::Fault(InternalFault::new(
                            "hyper-product",
                            "atom-in-range",
                        )))
                    })?;
                    letter = letter.with(atom);
                }
                AtomReading::False => {}
                AtomReading::Undefined(cause) => {
                    reading = Some(Reading::Undefined { atom: *atom, cause });
                    break;
                }
            }
        }
        let reading = reading.unwrap_or(Reading::Defined(letter));
        self.readings
            .borrow_mut()
            .insert(state_keys, reading.clone());
        Ok(reading)
    }

    /// `μ_U` over the universal components' step `step`, evaluated under
    /// `ctx`.
    pub(super) fn matched_universal(
        &self,
        step: &HyperTransition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Matched, ExpansionFailure> {
        let Some(matcher) = self.seams.universal else {
            return Ok(Matched::Holds);
        };
        self.poll(ctx)?;
        let labels = self.labels(step)?;
        let reading = matcher.universal(self.instance, &labels, ctx);
        self.read(reading)
    }

    /// `μ_E` over the joint step `step` of every component, evaluated under
    /// `ctx`.
    pub(super) fn matched_existential(
        &self,
        step: &HyperTransition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Matched, ExpansionFailure> {
        let Some(matcher) = self.seams.existential else {
            return Ok(Matched::Holds);
        };
        self.poll(ctx)?;
        let labels = self.labels(step)?;
        let reading = matcher.existential(self.instance, &labels, ctx);
        self.read(reading)
    }

    /// What `μ` made of a reading; a broken evaluator invariant stops the run
    /// as a fault.
    fn read(
        &self,
        reading: Result<MatchReading, MatchIncomplete>,
    ) -> Result<Matched, ExpansionFailure> {
        Ok(match reading {
            Ok(MatchReading::Holds) => Matched::Holds,
            Ok(MatchReading::Fails) => Matched::Fails,
            Ok(MatchReading::Undefined { conjunct, cause }) => {
                Matched::Undefined { conjunct, cause }
            }
            Ok(MatchReading::Fault(fault)) => {
                return Err(self.record(HyperProductHalt::Fault(fault)))
            }
            Ok(MatchReading::Refused {
                outcome: outcome @ crate::simulation::model::ClauseOutcome::Allocation { .. },
                ..
            }) => {
                return Err(
                    self.record(HyperProductHalt::Atom(AtomStop::Refused(Box::new(outcome))))
                )
            }
            Err(MatchIncomplete { stop, .. })
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled =>
            {
                return Err(self.record(HyperProductHalt::from(stop)))
            }
            Ok(MatchReading::Refused { .. }) | Err(_) => Matched::Refused,
        })
    }

    /// The labels `μ` reads for `step`, which moves every component.
    fn labels<'a>(
        &self,
        step: &'a HyperTransition,
    ) -> Result<Vec<StepLabel<'a>>, ExpansionFailure> {
        step.labels().ok_or_else(|| {
            self.record(HyperProductHalt::Fault(InternalFault::new(
                "hyper-product",
                "a-matched-step-moves-every-component",
            )))
        })
    }

    /// The expansion of `component` at `model` under `ctx`, with the stutter
    /// step at a terminal state (ADR-023 HM-5).
    pub(super) fn stepping(
        &self,
        component: usize,
        model: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Stepping, ExpansionFailure> {
        let system = self.systems.get(component).ok_or_else(|| {
            self.record(HyperProductHalt::Fault(InternalFault::new(
                "hyper-product",
                "a-component-has-a-system",
            )))
        })?;
        let expansion = system.successors(model, ctx).inspect_err(|stop| {
            self.record(HyperProductHalt::Expansion {
                component,
                stop: stop.clone(),
            });
        })?;
        let contracts = expansion
            .findings
            .into_iter()
            .filter(|finding| {
                finding.undefined_contract().is_some() || finding.is_refused_contract()
            })
            .collect();
        let mut enabled: Vec<ModelTransition> = expansion
            .successors
            .iter()
            .map(|(transition, _)| transition.clone())
            .collect();
        super::pollable_sort_by(
            &mut enabled,
            |left, right| Ok::<_, ExpansionFailure>(left.cmp(right)),
            || self.poll(ctx),
        )?;
        let mut distinct = Vec::with_capacity(enabled.len());
        for transition in enabled {
            self.poll(ctx)?;
            if distinct.last() != Some(&transition) {
                distinct.push(transition);
            }
        }
        let enabled = distinct;
        let options = if expansion.successors.is_empty() {
            vec![(ComponentStep::Stutter, model.clone())]
        } else {
            expansion
                .successors
                .into_iter()
                .map(|(transition, post)| (ComponentStep::Model(transition), post))
                .collect()
        };
        Ok(Stepping {
            options,
            enabled,
            contracts,
        })
    }

    /// The joint steps over `options`, one option of each component, in the
    /// canonical order of their identities, each with the components'
    /// post-states.
    pub(super) fn joint_steps(
        &self,
        options: &[Options],
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(HyperTransition, Vec<ModelSimState>)>, ExpansionFailure> {
        let mut candidates: Vec<(Vec<u8>, HyperTransition, Vec<ModelSimState>)> = Vec::new();
        for choice in cartesian(options) {
            self.poll(ctx)?;
            let (steps, posts): (Vec<ComponentStep>, Vec<ModelSimState>) =
                choice.into_iter().unzip();
            let step = HyperTransition(steps);
            let order = self.order(&step)?;
            candidates.push((order, step, posts));
        }
        super::pollable_sort_by(
            &mut candidates,
            |left, right| Ok::<_, ExpansionFailure>(left.0.cmp(&right.0)),
            || self.poll(ctx),
        )?;
        self.poll(ctx)?;
        let mut ordered = Vec::with_capacity(candidates.len());
        for (_, step, posts) in candidates {
            self.poll(ctx)?;
            ordered.push((step, posts));
        }
        Ok(ordered)
    }

    /// The canonical encoding that orders a joint step among its siblings.
    fn order(&self, step: &HyperTransition) -> Result<Vec<u8>, ExpansionFailure> {
        let identity = IdentityLimits::default();
        filament_canonical::to_vec(step, filament_canonical::Limits::new(identity.input_bytes))
            .map_err(|error| {
                self.record(HyperProductHalt::Encoding(EncodingRefusal::of(
                    &error, identity,
                )))
            })
    }
}

/// Every tuple that takes one element of each list, in the order of the
/// lists: the last list varies fastest. No list gives no tuple but the empty
/// one; an empty list gives none.
pub fn cartesian<T: Clone>(lists: &[Vec<T>]) -> Vec<Vec<T>> {
    lists.iter().fold(vec![Vec::new()], |tuples, list| {
        tuples
            .into_iter()
            .flat_map(|tuple| {
                list.iter().map(move |element| {
                    let mut next = tuple.clone();
                    next.push(element.clone());
                    next
                })
            })
            .collect()
    })
}
