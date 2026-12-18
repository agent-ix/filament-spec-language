// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-176, FR-177 (ADR-023 HC-1, HC-2): what the self-composition product and
//! the witness-set product share: the components' systems, the cache of joint
//! letters, the seams to the clause evaluator, the joint steps in canonical
//! order and the record of why an exploration stopped.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, Meter, ScalarLimits};
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use crate::automaton::{Atom, Letter};
use crate::hyper::product::{ComponentStep, HyperProductHalt, HyperTransition};
use crate::hyper::seam::{
    HyperLetters, MatchIncomplete, MatchReading, ParameterBinding, StepLabel, StepMatch,
};
use crate::model_subject::AtomStop;
use crate::simulation::model::{ModelFinding, ModelSimState, ModelSystem};
use crate::simulation::{AccountingPolicy, ExpansionStop, TransitionSystem};
use fsl_foundation::diagnostic::EncodingRefusal;
use crate::temporal::{AtomReading, UndefinedCause};

/// `resource_exhausted`/`insufficient-next-charge`, the code of an expansion
/// that stopped; [`HyperProductHalt`] records which budget it was.
const STOPPED: CatalogCode = CatalogCode::new("resource_exhausted", "insufficient-next-charge");

fn first_by_identity<T, K: Ord>(items: impl IntoIterator<Item = (T, K)>) -> Vec<T> {
    let mut seen = BTreeSet::new();
    items
        .into_iter()
        .filter_map(|(item, identity)| seen.insert(identity).then_some(item))
        .collect()
}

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
/// through.
pub(super) struct Joint<'r, 's> {
    pub(super) systems: Vec<&'r ModelSystem<'s>>,
    instance: &'r [ParameterBinding],
    seams: Seams<'r>,
    atoms: Vec<FormulaNodeId>,
    readings: RefCell<BTreeMap<Vec<crate::simulation::StateKey>, Reading>>,
    meter: ScalarLimits,
    cancel: &'r Cancel,
    halt: RefCell<Option<HyperProductHalt>>,
}

impl<'r, 's> Joint<'r, 's> {
    pub(super) fn new(
        systems: Vec<&'r ModelSystem<'s>>,
        instance: &'r [ParameterBinding],
        seams: Seams<'r>,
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
    pub(super) fn take_halt(&self) -> Option<HyperProductHalt> {
        self.halt.borrow_mut().take()
    }

    /// Record why the run stops, keeping the first reason, and return the stop
    /// the exploration engine takes.
    pub(super) fn record(&self, halt: HyperProductHalt) -> ExpansionStop {
        let mut slot = self.halt.borrow_mut();
        if slot.is_none() {
            *slot = Some(halt);
        }
        if let Some(HyperProductHalt::Encoding(EncodingRefusal::Allocation { requested })) =
            slot.as_ref()
        {
            return ExpansionStop::allocation(*requested);
        }
        if let Some(HyperProductHalt::Atom(AtomStop::Unobservable(stop))) = slot.as_ref() {
            if stop.allocation_requested.is_some() || stop.is_internal_failure() {
                return *stop;
            }
        }
        if let Some(HyperProductHalt::Atom(AtomStop::Refused(outcome))) = slot.as_ref() {
            if let Some(stop) = outcome.allocation_stop() {
                return stop;
            }
        }
        if let Some(HyperProductHalt::Expansion { stop, .. }) = slot.as_ref() {
            if stop.allocation_requested.is_some() {
                return *stop;
            }
        }
        ExpansionStop {
            allocation_requested: None,
            cause: STOPPED,
            limit: None,
        }
    }

    pub(super) fn poll(&self) -> Result<(), ExpansionStop> {
        if self.cancel.poll() {
            if let Some(source) = self.cancel.cause() {
                return Err(self.record(HyperProductHalt::Cancelled(source)));
            }
        }
        Ok(())
    }

    /// The FR-101 state key of each component.
    pub(super) fn state_keys(
        &self,
        components: &[ModelSimState],
    ) -> Result<Vec<crate::simulation::StateKey>, ExpansionStop> {
        self.systems
            .iter()
            .zip(components)
            .map(|(system, state)| {
                system
                    .state_key(
                        state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                    )
                    .map(|(bytes, _)| crate::simulation::StateKey::from_canonical_bytes(bytes))
                    .map_err(|refusal| self.record(HyperProductHalt::Encoding(refusal)))
            })
            .collect()
    }

    /// The letter of the joint position `components`, read once per tuple of
    /// model states.
    #[implements("FR-090-AC-27")]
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
                .letters
                .atom(*atom, self.instance, &states, &mut meter)
                .map_err(|stop| match stop {
                    AtomStop::Incomplete(incomplete) => {
                        self.record(HyperProductHalt::Meter(incomplete.limit_kind))
                    }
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

    /// `μ_U` over the universal components' step `step`.
    pub(super) fn matched_universal(
        &self,
        step: &HyperTransition,
    ) -> Result<Matched, ExpansionStop> {
        let Some(matcher) = self.seams.universal else {
            return Ok(Matched::Holds);
        };
        self.poll()?;
        let labels = self.labels(step)?;
        let mut meter = Meter::new(self.meter);
        self.read(matcher.universal(self.instance, &labels, &mut meter))
    }

    /// `μ_E` over the joint step `step` of every component.
    pub(super) fn matched_existential(
        &self,
        step: &HyperTransition,
    ) -> Result<Matched, ExpansionStop> {
        let Some(matcher) = self.seams.existential else {
            return Ok(Matched::Holds);
        };
        self.poll()?;
        let labels = self.labels(step)?;
        let mut meter = Meter::new(self.meter);
        self.read(matcher.existential(self.instance, &labels, &mut meter))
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
            Ok(MatchReading::Refused { .. }) | Err(_) => Matched::Refused,
        })
    }

    /// The labels `μ` reads for `step`, which moves every component.
    fn labels<'a>(&self, step: &'a HyperTransition) -> Result<Vec<StepLabel<'a>>, ExpansionStop> {
        step.labels().ok_or_else(|| {
            self.record(HyperProductHalt::Fault(InternalFault::new(
                "hyper-product",
                "a-matched-step-moves-every-component",
            )))
        })
    }

    /// The expansion of `component` at `model`, with the stutter step at a
    /// terminal state (ADR-023 HM-5).
    pub(super) fn stepping(
        &self,
        component: usize,
        model: &ModelSimState,
    ) -> Result<Stepping, ExpansionStop> {
        let system = self.systems.get(component).ok_or_else(|| {
            self.record(HyperProductHalt::Fault(InternalFault::new(
                "hyper-product",
                "a-component-has-a-system",
            )))
        })?;
        let expansion = system.successors(model).inspect_err(|&stop| {
            self.record(HyperProductHalt::Expansion { component, stop });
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
        let mut candidates: Vec<(
            Vec<u8>,
            HyperTransition,
            Vec<ModelSimState>,
            (Vec<u8>, Vec<Vec<u8>>),
        )> = Vec::new();
        let successor = self
            .systems
            .first()
            .is_some_and(|system| system.accounting_policy() == AccountingPolicy::V2);
        for choice in cartesian_iter(options) {
            let (steps, posts): (Vec<ComponentStep>, Vec<ModelSimState>) =
                choice.into_iter().unzip();
            let step = HyperTransition(steps);
            let order = self.order(&step)?;
            let mut identity = Vec::with_capacity(posts.len());
            if successor {
                for (system, post) in self.systems.iter().zip(&posts) {
                    let key = system.canonical_state_key(post).map_err(|_| {
                        self.record(HyperProductHalt::Fault(InternalFault::new(
                            "hyper-product",
                            "a-joint-successor-has-a-canonical-key",
                        )))
                    })?;
                    identity.push(key.as_bytes().to_vec());
                }
            }
            candidates.push((order.clone(), step, posts, (order, identity)));
        }
        if successor {
            // Successor policy ranks ties by the tuple of canonical post-state
            // keys after transition identity. The legacy stable sort on only
            // `order` intentionally remains unchanged below.
            candidates.sort_by(|left, right| left.3.cmp(&right.3));
            candidates = first_by_identity(
                candidates
                    .into_iter()
                    .map(|candidate| {
                        let identity = candidate.3.clone();
                        (candidate, identity)
                    }),
            );
        } else {
            candidates.sort_by(|left, right| left.0.cmp(&right.0));
        }
        Ok(candidates
            .into_iter()
            .map(|(_, step, posts, _)| (step, posts))
            .collect())
    }

    /// The canonical encoding that orders a joint step among its siblings.
    fn order(&self, step: &HyperTransition) -> Result<Vec<u8>, ExpansionStop> {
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
    cartesian_iter(lists).collect()
}

/// Lazily visit every tuple. Product callers can now perform admission and
/// limit checks as each tuple is consumed instead of allocating the complete
/// Cartesian set as an intermediate value.
pub(super) fn cartesian_iter<T: Clone>(lists: &[Vec<T>]) -> CartesianIter<'_, T> {
    CartesianIter {
        lists,
        indices: vec![0; lists.len()],
        first: true,
        done: lists.iter().any(Vec::is_empty),
    }
}

pub(super) struct CartesianIter<'a, T> {
    lists: &'a [Vec<T>],
    indices: Vec<usize>,
    first: bool,
    done: bool,
}

impl<T: Clone> Iterator for CartesianIter<'_, T> {
    type Item = Vec<T>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.done {
            return None;
        }
        if !self.first {
            let mut cursor = self.indices.len();
            loop {
                if cursor == 0 {
                    self.done = true;
                    return None;
                }
                cursor -= 1;
                self.indices[cursor] += 1;
                if self.indices[cursor] < self.lists[cursor].len() {
                    break;
                }
                self.indices[cursor] = 0;
            }
        }
        self.first = false;
        Some(
            self.lists
                .iter()
                .zip(&self.indices)
                .map(|(list, index)| list[*index].clone())
                .collect(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::first_by_identity;

    #[test]
    fn successor_product_keeps_the_first_exact_transition_and_state_tuple() {
        let kept = first_by_identity([
            ("first", (b"step".to_vec(), vec![b"state".to_vec()])),
            ("repeat", (b"step".to_vec(), vec![b"state".to_vec()])),
            ("different-state", (b"step".to_vec(), vec![b"other".to_vec()])),
        ]);
        assert_eq!(kept, ["first", "different-state"]);
    }
}
