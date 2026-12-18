// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-176, FR-177 (ADR-023 HC-1, HC-2): what the self-composition product and
//! the witness-set product share: the components' systems, the cache of joint
//! letters, the seams to the clause evaluator, the joint steps in canonical
//! order and the record of why an exploration stopped.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, CancelCause, Meter, ScalarLimits};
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
use crate::simulation::{ExpansionStop, TransitionSystem};
use crate::temporal::{AtomReading, UndefinedCause};
use fsl_foundation::diagnostic::EncodingRefusal;

/// `resource_exhausted`/`insufficient-next-charge`, the code of an expansion
/// that stopped; [`HyperProductHalt`] records which budget it was.
const STOPPED: CatalogCode = CatalogCode::new("resource_exhausted", "insufficient-next-charge");

/// Stable logical metadata charged per retained record, independent of the
/// native Rust layout on the current target.
pub(super) const LOGICAL_RECORD_METADATA_BYTES: u64 = 8;

/// Typed denial from the shared product work and retained-state owner.
#[derive(Clone, Debug)]
pub enum HyperAdmissionFailure {
    /// The shared W owner refused another canonical tuple.
    Work(u64),
    /// The request R ledger refused another retained candidate.
    Retained(u64),
    /// The request was cancelled while admitting retained state.
    Cancelled(CancelCause),
    /// The owner reported an internal accounting fault.
    Fault(InternalFault),
}

/// Request-owned coarse work admission for canonical product tuples.
pub trait HyperWorkAdmission {
    /// Admit one tuple before generating it.
    fn admit_tuple(&self) -> Result<(), HyperAdmissionFailure>;

    /// Admit candidate identity and evidence bytes before the candidate is
    /// retained for canonical ordering. Direct callers may be unbounded.
    fn admit_retained(&self, _bytes: u64) -> Result<(), HyperAdmissionFailure> {
        Ok(())
    }
}

/// Unbounded work admission for direct product callers without a request owner.
pub struct UnlimitedHyperWorkAdmission;

impl HyperWorkAdmission for UnlimitedHyperWorkAdmission {
    fn admit_tuple(&self) -> Result<(), HyperAdmissionFailure> {
        Ok(())
    }
}

pub static UNLIMITED_HYPER_WORK_ADMISSION: UnlimitedHyperWorkAdmission =
    UnlimitedHyperWorkAdmission;

/// Adapter from the settlement request's W/S owner and optional R ledger.
pub struct OutputHyperWorkAdmission<'a> {
    output: RefCell<&'a mut fsl_foundation::budget::OutputAdmission>,
    retained: Option<&'a fsl_foundation::budget::Budget>,
}

impl<'a> OutputHyperWorkAdmission<'a> {
    /// Borrow the request's shared output owner for product exploration.
    pub fn new(owner: &'a mut fsl_foundation::budget::OutputAdmission) -> Self {
        Self {
            output: RefCell::new(owner),
            retained: None,
        }
    }

    /// Borrow the request's W/S owner and retained-working-state R ledger.
    pub fn with_retained(
        owner: &'a mut fsl_foundation::budget::OutputAdmission,
        retained: &'a fsl_foundation::budget::Budget,
    ) -> Self {
        Self {
            output: RefCell::new(owner),
            retained: Some(retained),
        }
    }

    /// Borrow the W/S owner and use the R ledger when the request supplied one.
    pub fn with_optional_retained(
        owner: &'a mut fsl_foundation::budget::OutputAdmission,
        retained: Option<&'a fsl_foundation::budget::Budget>,
    ) -> Self {
        Self {
            output: RefCell::new(owner),
            retained,
        }
    }
}

impl HyperWorkAdmission for OutputHyperWorkAdmission<'_> {
    fn admit_tuple(&self) -> Result<(), HyperAdmissionFailure> {
        self.output
            .borrow_mut()
            .admit_work(1)
            .map_err(|failure| match failure {
                fsl_foundation::budget::OutputAdmissionFailure::Work { limit, .. } => {
                    HyperAdmissionFailure::Work(limit)
                }
                fsl_foundation::budget::OutputAdmissionFailure::OutputBytes { .. } => {
                    HyperAdmissionFailure::Fault(InternalFault::new(
                        "hyper-admission",
                        "tuple-work-cannot-fail-output-bytes",
                    ))
                }
            })
    }

    fn admit_retained(&self, bytes: u64) -> Result<(), HyperAdmissionFailure> {
        let Some(retained) = self.retained else {
            return Ok(());
        };
        retained
            .charge(fsl_foundation::Setting::AnalysisRetainedBytes, bytes)
            .map_err(|stop| match stop {
                fsl_foundation::budget::BudgetStop::Limit(limit) => {
                    HyperAdmissionFailure::Retained(limit.configured_bound())
                }
                fsl_foundation::budget::BudgetStop::Cancelled(source) => {
                    HyperAdmissionFailure::Cancelled(source)
                }
                fsl_foundation::budget::BudgetStop::Accounting(_) => HyperAdmissionFailure::Fault(
                    InternalFault::new("hyper-admission", "retained-accounting-failed"),
                ),
                fsl_foundation::budget::BudgetStop::NotHeld(_) => HyperAdmissionFailure::Fault(
                    InternalFault::new("hyper-admission", "retained-setting-not-held"),
                ),
            })
    }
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
    output_owner: &'r dyn HyperWorkAdmission,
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
        output_owner: &'r dyn HyperWorkAdmission,
        cancel: &'r Cancel,
    ) -> Self {
        Self {
            systems,
            instance,
            seams,
            atoms,
            readings: RefCell::new(BTreeMap::new()),
            meter,
            output_owner,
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
        if let Some(HyperProductHalt::RuntimeInvariant(cause)) = slot.as_ref() {
            return ExpansionStop {
                cause: *cause,
                limit: None,
                allocation_requested: None,
            };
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

    fn record_admission_failure(&self, failure: HyperAdmissionFailure) -> ExpansionStop {
        self.record(match failure {
            HyperAdmissionFailure::Work(limit) => HyperProductHalt::Work(limit),
            HyperAdmissionFailure::Retained(limit) => HyperProductHalt::Retained(limit),
            HyperAdmissionFailure::Cancelled(source) => HyperProductHalt::Cancelled(source),
            HyperAdmissionFailure::Fault(fault) => HyperProductHalt::Fault(fault),
        })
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

    /// Charge the first retained product state before it clones component or
    /// property payloads into the initial graph.
    pub(super) fn admit_initial_candidate(
        &self,
        components: &[ModelSimState],
        property_bytes: u64,
    ) -> Result<(), ExpansionStop> {
        let keys = self.state_keys(components)?;
        let bytes = keys
            .iter()
            .fold(property_bytes, |total, key| {
                total
                    .saturating_add(u64::try_from(key.as_bytes().len()).unwrap_or(u64::MAX))
                    .saturating_add(LOGICAL_RECORD_METADATA_BYTES)
            })
            .saturating_add(LOGICAL_RECORD_METADATA_BYTES);
        self.output_owner
            .admit_retained(bytes)
            .map_err(|failure| self.record_admission_failure(failure))
    }

    pub(super) fn admit_candidate_retention(&self, bytes: u64) -> Result<(), ExpansionStop> {
        self.output_owner
            .admit_retained(bytes)
            .map_err(|failure| self.record_admission_failure(failure))
    }

    /// Charge transient state-tuple staging before the Cartesian iterator
    /// clones component states into a tuple.
    pub(super) fn admit_tuple_staging(&self, components: usize) -> Result<(), ExpansionStop> {
        let bytes = LOGICAL_RECORD_METADATA_BYTES
            .saturating_mul(u64::try_from(components).unwrap_or(u64::MAX));
        self.admit_candidate_retention(bytes)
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
            Ok(MatchReading::RuntimeInvariant(cause)) => {
                return Err(self.record(HyperProductHalt::RuntimeInvariant(cause)))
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
        type Post = (Vec<u8>, ModelSimState);
        type StepGroup = (Vec<u8>, ComponentStep, Vec<Post>);

        // Group equal transition identities first. That lets the outer
        // product stream transition tuples in canonical order, then stream
        // each tuple's post-state identities in canonical order.
        let mut groups: Vec<Vec<StepGroup>> = Vec::with_capacity(options.len());
        for (system, component_options) in self.systems.iter().zip(options) {
            let mut component_groups: BTreeMap<Vec<u8>, (ComponentStep, Vec<Post>)> =
                BTreeMap::new();
            for (transition, post) in component_options {
                self.poll()?;
                let order = self.order(&HyperTransition(vec![transition.clone()]))?;
                let key = system
                    .canonical_state_key(post)
                    .map_err(|refusal| self.record(HyperProductHalt::Encoding(refusal)))?;
                let key_bytes = u64::try_from(key.as_bytes().len())
                    .unwrap_or(u64::MAX)
                    .saturating_add(LOGICAL_RECORD_METADATA_BYTES);
                self.output_owner
                    .admit_retained(key_bytes)
                    .map_err(|failure| self.record_admission_failure(failure))?;
                if !component_groups.contains_key(&order) {
                    self.output_owner
                        .admit_retained(
                            u64::try_from(order.len())
                                .unwrap_or(u64::MAX)
                                .saturating_add(LOGICAL_RECORD_METADATA_BYTES),
                        )
                        .map_err(|failure| self.record_admission_failure(failure))?;
                }
                component_groups
                    .entry(order.clone())
                    .or_insert_with(|| (transition.clone(), Vec::new()))
                    .1
                    .push((key.as_bytes().to_vec(), post.clone()));
            }
            groups.push(
                component_groups
                    .into_iter()
                    .map(|(order, (transition, mut posts))| {
                        posts.sort_by(|left, right| left.0.cmp(&right.0));
                        posts.dedup_by(|left, right| left.0 == right.0);
                        (order, transition, posts)
                    })
                    .collect(),
            );
        }

        let group_indices: Vec<Vec<usize>> = groups
            .iter()
            .map(|component| (0..component.len()).collect())
            .collect();
        let mut seen = BTreeSet::new();
        let mut candidates = Vec::new();
        let mut group_tuples = cartesian_iter(&group_indices);
        while let Some(selected_groups) = group_tuples.try_next(|| self.poll())? {
            let step = HyperTransition(
                groups
                    .iter()
                    .zip(&selected_groups)
                    .map(|(component, selected)| component[*selected].1.clone())
                    .collect(),
            );
            let transition_order = self.order(&step)?;
            let post_indices: Vec<Vec<usize>> = groups
                .iter()
                .zip(&selected_groups)
                .map(|(component, selected)| (0..component[*selected].2.len()).collect())
                .collect();
            let mut post_tuples = cartesian_iter(&post_indices);
            while let Some(selected_posts) = post_tuples.try_next(|| self.admit_joint_tuple())? {
                let candidate_bytes = groups
                    .iter()
                    .zip(&selected_groups)
                    .zip(&selected_posts)
                    .fold(
                        u64::try_from(transition_order.len())
                            .unwrap_or(u64::MAX)
                            .saturating_mul(2),
                        |total, ((component, group), post)| {
                            total
                                .saturating_add(
                                    u64::try_from(component[*group].2[*post].0.len())
                                        .unwrap_or(u64::MAX),
                                )
                                .saturating_add(
                                    u64::try_from(component[*group].2[*post].0.len())
                                        .unwrap_or(u64::MAX),
                                )
                        },
                    )
                    .saturating_add(
                        u64::try_from(selected_posts.len())
                            .unwrap_or(u64::MAX)
                            .saturating_mul(LOGICAL_RECORD_METADATA_BYTES),
                    );
                self.output_owner
                    .admit_retained(candidate_bytes)
                    .map_err(|failure| self.record_admission_failure(failure))?;
                let identity: Vec<Vec<u8>> = groups
                    .iter()
                    .zip(&selected_groups)
                    .zip(&selected_posts)
                    .map(|((component, group), post)| component[*group].2[*post].0.clone())
                    .collect();
                let identity_key = (transition_order.clone(), identity.clone());
                if seen.contains(&identity_key) {
                    continue;
                }
                let posts = groups
                    .iter()
                    .zip(&selected_groups)
                    .zip(&selected_posts)
                    .map(|((component, group), post)| component[*group].2[*post].1.clone())
                    .collect();
                seen.insert(identity_key);
                candidates.push((step.clone(), posts));
            }
        }
        Ok(candidates)
    }

    pub(super) fn admit_joint_tuple(&self) -> Result<(), ExpansionStop> {
        self.poll()?;
        self.output_owner
            .admit_tuple()
            .map_err(|failure| self.record_admission_failure(failure))
    }

    /// Admit each initial component key before the product stores the full
    /// initial candidate lists. These keys are retained working state (R).
    pub(super) fn admit_initial_component(
        &self,
        system: &crate::simulation::model::ModelSystem<'_>,
        state: &ModelSimState,
    ) -> Result<(), ExpansionStop> {
        let (key, _) = system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|refusal| self.record(HyperProductHalt::Encoding(refusal)))?;
        let bytes = u64::try_from(key.len())
            .unwrap_or(u64::MAX)
            .saturating_mul(2);
        self.output_owner
            .admit_retained(bytes)
            .map_err(|failure| self.record_admission_failure(failure))
    }

    /// Pull initial states incrementally, admitting each canonical key before
    /// it is retained in the component list.
    pub(super) fn initial_component_list(
        &self,
        system: &ModelSystem<'_>,
        component: usize,
    ) -> Result<Vec<ModelSimState>, ExpansionStop> {
        let mut list = Vec::new();
        let mut initial = system.initial_candidates_for_admission();
        loop {
            let Some(candidate) = initial.next() else {
                break;
            };
            self.admit_joint_tuple()?;
            let candidate = candidate.map_err(|refusal| match refusal {
                crate::simulation::subject::InitialStateRefusal::Encoding(refusal) => {
                    self.record(HyperProductHalt::Encoding(refusal))
                }
                crate::simulation::subject::InitialStateRefusal::Expansion(stop) => {
                    self.record(HyperProductHalt::Expansion { component, stop })
                }
                crate::simulation::subject::InitialStateRefusal::OverBudget(_)
                | crate::simulation::subject::InitialStateRefusal::Construction(_) => {
                    self.record(HyperProductHalt::Fault(InternalFault::new(
                        "hyper-product",
                        "model-initial-candidate-is-admitted",
                    )))
                }
            })?;
            let state = candidate.materialize().map_err(|refusal| match refusal {
                crate::simulation::subject::InitialStateRefusal::Encoding(refusal) => {
                    self.record(HyperProductHalt::Encoding(refusal))
                }
                crate::simulation::subject::InitialStateRefusal::Expansion(stop) => {
                    self.record(HyperProductHalt::Expansion { component, stop })
                }
                crate::simulation::subject::InitialStateRefusal::OverBudget(_)
                | crate::simulation::subject::InitialStateRefusal::Construction(_) => {
                    self.record(HyperProductHalt::Fault(InternalFault::new(
                        "hyper-product",
                        "model-initial-candidate-materializes",
                    )))
                }
            })?;
            self.admit_initial_component(system, &state)?;
            list.push(state);
        }
        Ok(list)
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

impl<T: Clone> CartesianIter<'_, T> {
    pub(super) fn try_next(
        &mut self,
        before: impl FnOnce() -> Result<(), ExpansionStop>,
    ) -> Result<Option<Vec<T>>, ExpansionStop> {
        let has_next = !self.done
            && (self.first
                || self
                    .indices
                    .iter()
                    .enumerate()
                    .rev()
                    .any(|(index, value)| value.saturating_add(1) < self.lists[index].len()));
        if !has_next {
            self.done = true;
            return Ok(None);
        }
        before()?;
        Ok(self.next())
    }

    /// Charge transient tuple staging before `next` clones component values.
    pub(super) fn try_next_with_retained(
        &mut self,
        before: impl FnOnce() -> Result<(), ExpansionStop>,
        retain: impl FnOnce() -> Result<(), ExpansionStop>,
    ) -> Result<Option<Vec<T>>, ExpansionStop> {
        let has_next = !self.done
            && (self.first
                || self
                    .indices
                    .iter()
                    .enumerate()
                    .rev()
                    .any(|(index, value)| value.saturating_add(1) < self.lists[index].len()));
        if !has_next {
            self.done = true;
            return Ok(None);
        }
        before()?;
        retain()?;
        Ok(self.next())
    }
}

#[cfg(test)]
mod cartesian_admission_tests {
    use super::cartesian_iter;

    #[test]
    fn exact_fit_does_not_charge_an_exhaustion_probe() {
        let lists = [vec![1, 2]];
        let mut tuples = cartesian_iter(&lists);
        let mut grants = 0;
        assert!(matches!(
            tuples.try_next(|| -> Result<(), super::ExpansionStop> {
                grants += 1;
                Ok(())
            }),
            Ok(Some(tuple)) if tuple == vec![1]
        ));
        assert!(matches!(
            tuples.try_next(|| -> Result<(), super::ExpansionStop> {
                grants += 1;
                Ok(())
            }),
            Ok(Some(tuple)) if tuple == vec![2]
        ));
        assert!(matches!(
            tuples.try_next(|| -> Result<(), super::ExpansionStop> { panic!("no tuple remains") }),
            Ok(None)
        ));
        assert_eq!(grants, 2);
    }

    #[test]
    fn empty_cartesian_product_does_not_request_work() {
        let lists: [Vec<u8>; 1] = [Vec::new()];
        let mut tuples = cartesian_iter(&lists);
        assert!(matches!(
            tuples.try_next(|| -> Result<(), super::ExpansionStop> { panic!("no tuple exists") }),
            Ok(None)
        ));
    }
}
