// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned joint stepping, atom caching and match decisions.
//!
//! Products share the original component systems, the cache of joint letters,
//! independent body readers, canonical joint-step ordering and the first stop.

use std::cell::RefCell;
use std::collections::BTreeMap;

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, Meter, ScalarLimits};
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;

use super::reader::Reader;
use super::EngineHalt;
use crate::certificate::resources::CheckerResourceRefusal;
use fsl_eval::automaton::Letter;
use fsl_eval::hyper::{ComponentStep, Halt, HyperTransition};
use fsl_eval::hyper::{MatchIncomplete, MatchReading, ParameterBinding, StepLabel};
use fsl_eval::model_subject::AtomStop;
use fsl_eval::simulation::model::{ModelFinding, ModelSimState, ModelSystem};
use fsl_eval::simulation::{EncodingRefusal, ExpansionStop, TransitionSystem};
use fsl_eval::temporal::{AtomReading, UndefinedCause};

/// `resource_exhausted`/`insufficient-next-charge`, the code of an expansion
/// that stopped; [`Halt`] records which budget it was.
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
pub(super) struct Seams<'r, 's> {
    pub(super) reader: &'r Reader<'r, 's>,
    pub(super) universal: bool,
    pub(super) existential: bool,
}

/// The components' systems and the seams a product reads a joint position
/// through.
pub(super) struct Joint<'r, 's> {
    pub(super) systems: Vec<&'r ModelSystem<'s>>,
    instance: &'r [ParameterBinding],
    seams: Seams<'r, 's>,
    atoms: Vec<FormulaNodeId>,
    readings: RefCell<BTreeMap<Vec<fsl_eval::simulation::StateKey>, Reading>>,
    meter: ScalarLimits,
    cancel: &'r Cancel,
    halt: RefCell<Option<EngineHalt>>,
}

impl<'r, 's> Joint<'r, 's> {
    pub(super) fn new(
        systems: Vec<&'r ModelSystem<'s>>,
        instance: &'r [ParameterBinding],
        seams: Seams<'r, 's>,
        atoms: Vec<FormulaNodeId>,
        meter: ScalarLimits,
        cancel: &'r Cancel,
    ) -> Self {
        Self {
            systems,
            instance,
            seams,
            atoms,
            readings: RefCell::new(BTreeMap::new()),
            meter,
            cancel,
            halt: RefCell::new(None),
        }
    }

    /// Why the exploration stopped, once; `None` when it did not stop here.
    pub(super) fn take_halt(&self) -> Option<EngineHalt> {
        self.halt.borrow_mut().take()
    }

    /// Record why the run stops, keeping the first reason, and return the stop
    /// the exploration engine takes.
    pub(super) fn record(&self, halt: Halt) -> ExpansionStop {
        self.record_halt(EngineHalt::Semantic(halt))
    }

    pub(super) fn resource(&self, cause: CheckerResourceRefusal) -> ExpansionStop {
        self.record_halt(EngineHalt::Resources(cause))
    }

    pub(super) fn record_halt(&self, halt: EngineHalt) -> ExpansionStop {
        let mut slot = self.halt.borrow_mut();
        if slot.is_none() {
            *slot = Some(halt);
        }
        ExpansionStop {
            cause: STOPPED,
            limit: None,
        }
    }

    pub(super) fn poll(&self) -> Result<(), ExpansionStop> {
        if self.cancel.poll() {
            if let Some(source) = self.cancel.cause() {
                return Err(self.record(Halt::Cancelled(source)));
            }
        }
        self.check_halt()
    }

    pub(super) fn check_halt(&self) -> Result<(), ExpansionStop> {
        if self.halt.borrow().is_some() {
            Err(ExpansionStop {
                cause: STOPPED,
                limit: None,
            })
        } else {
            Ok(())
        }
    }

    /// The FR-101 state key of each component.
    pub(super) fn state_keys(
        &self,
        components: &[ModelSimState],
    ) -> Result<Vec<fsl_eval::simulation::StateKey>, ExpansionStop> {
        self.systems
            .iter()
            .zip(components)
            .map(|(system, state)| {
                system
                    .state_key(
                        state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                    )
                    .map(|(bytes, _)| fsl_eval::simulation::StateKey::from_canonical_bytes(bytes))
                    .map_err(|refusal| self.record(Halt::Encoding(refusal)))
            })
            .collect()
    }

    /// The letter of the joint position `components`, read once per tuple of
    /// model states.
    pub(super) fn reading(&self, components: &[ModelSimState]) -> Result<Reading, ExpansionStop> {
        let state_keys = self.state_keys(components)?;
        if let Some(known) = self.readings.borrow().get(&state_keys) {
            return Ok(known.clone());
        }
        let states: Vec<&ModelSimState> = components.iter().collect();
        let mut letter = Letter::default();
        let mut reading = None;
        for (index, atom) in self.atoms.iter().enumerate() {
            self.poll()?;
            let mut meter = Meter::new(self.meter);
            let value = self
                .seams
                .reader
                .atom(*atom, self.instance, &states, &mut meter)
                .map_err(|stop| match stop {
                    AtomStop::Incomplete(incomplete) => {
                        self.record(Halt::Meter(incomplete.limit_kind))
                    }
                    other => self.record(Halt::Atom(other)),
                })?;
            match value {
                AtomReading::True => {
                    let mask = 1_u64
                        .checked_shl(u32::try_from(index).unwrap_or(u32::MAX))
                        .ok_or_else(|| {
                            self.record(Halt::Fault(InternalFault::new(
                                "hyper-product",
                                "atom-in-range",
                            )))
                        })?;
                    letter = Letter::from_bits(letter.bits() | mask);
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

    /// `μ_U` over the universal components' step `step`.
    pub(super) fn matched_universal(
        &self,
        step: &HyperTransition,
    ) -> Result<Matched, ExpansionStop> {
        if !self.seams.universal {
            return Ok(Matched::Holds);
        };
        self.poll()?;
        let labels = self.labels(step)?;
        let mut meter = Meter::new(self.meter);
        self.read(
            self.seams
                .reader
                .universal(self.instance, &labels, &mut meter),
        )
    }

    /// `μ_E` over the joint step `step` of every component.
    pub(super) fn matched_existential(
        &self,
        step: &HyperTransition,
    ) -> Result<Matched, ExpansionStop> {
        if !self.seams.existential {
            return Ok(Matched::Holds);
        };
        self.poll()?;
        let labels = self.labels(step)?;
        let mut meter = Meter::new(self.meter);
        self.read(
            self.seams
                .reader
                .existential(self.instance, &labels, &mut meter),
        )
    }

    /// What `μ` made of a reading; a broken evaluator invariant stops the run
    /// as a fault.
    fn read(
        &self,
        reading: Result<MatchReading, MatchIncomplete>,
    ) -> Result<Matched, ExpansionStop> {
        Ok(match reading {
            Ok(MatchReading::Holds) => Matched::Holds,
            Ok(MatchReading::Fails) => Matched::Fails,
            Ok(MatchReading::Undefined { conjunct, cause }) => {
                Matched::Undefined { conjunct, cause }
            }
            Ok(MatchReading::Fault(fault)) => return Err(self.record(Halt::Fault(fault))),
            Ok(MatchReading::Refused { .. }) | Err(_) => Matched::Refused,
        })
    }

    /// The labels `μ` reads for `step`, which moves every component.
    fn labels<'a>(&self, step: &'a HyperTransition) -> Result<Vec<StepLabel<'a>>, ExpansionStop> {
        step.0
            .iter()
            .map(|part| match part {
                ComponentStep::Model(transition) => Ok(StepLabel::Operation(transition)),
                ComponentStep::Stutter => Ok(StepLabel::Stutter),
                ComponentStep::Stay => Err(self.record(Halt::Fault(InternalFault::new(
                    "hyper-product",
                    "a-matched-step-moves-every-component",
                )))),
            })
            .collect()
    }

    /// The expansion of `component` at `model`, with the stutter step at a
    /// terminal state (ADR-023 HM-5).
    pub(super) fn stepping(
        &self,
        component: usize,
        model: &ModelSimState,
    ) -> Result<Stepping, ExpansionStop> {
        let system = self.systems.get(component).ok_or_else(|| {
            self.record(Halt::Fault(InternalFault::new(
                "hyper-product",
                "a-component-has-a-system",
            )))
        })?;
        let expansion = system.successors(model).inspect_err(|&stop| {
            self.record(Halt::Expansion { component, stop });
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
        enabled.sort();
        enabled.dedup();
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
    ) -> Result<Vec<(HyperTransition, Vec<ModelSimState>)>, ExpansionStop> {
        let mut candidates: Vec<(Vec<u8>, HyperTransition, Vec<ModelSimState>)> = Vec::new();
        for choice in cartesian(options) {
            let (steps, posts): (Vec<ComponentStep>, Vec<ModelSimState>) =
                choice.into_iter().unzip();
            let step = HyperTransition(steps);
            let order = self.order(&step)?;
            candidates.push((order, step, posts));
        }
        candidates.sort_by(|left, right| left.0.cmp(&right.0));
        Ok(candidates
            .into_iter()
            .map(|(_, step, posts)| (step, posts))
            .collect())
    }

    /// The canonical encoding that orders a joint step among its siblings.
    fn order(&self, step: &HyperTransition) -> Result<Vec<u8>, ExpansionStop> {
        let identity = IdentityLimits::default();
        quire_canonical::to_vec(step, quire_canonical::Limits::new(identity.input_bytes))
            .map_err(|error| self.record(Halt::Encoding(EncodingRefusal::of(&error, identity))))
    }
}

/// Every tuple that takes one element of each list, in the order of the
/// lists: the last list varies fastest. No list gives no tuple but the empty
/// one; an empty list gives none.
pub(super) fn cartesian<T: Clone>(lists: &[Vec<T>]) -> Vec<Vec<T>> {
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
