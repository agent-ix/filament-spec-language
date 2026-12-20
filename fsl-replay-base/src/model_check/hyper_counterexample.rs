// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-183 Inputs (ADR-023 HX-1): a hyper counterexample, the payload of a
//! `WitnessEnvelope<HyperCounterexample>`, mirroring FSpec FR-400 member for
//! member.
//!
//! This is the `lockstep` (HP-2), `witness-exhausted` (HP-3), `projected`
//! (HP-6) and `undefined` arms that FR-176's, FR-177's and FR-178's EN-1
//! engines return. The `step-tuple` arm joins with the engine that returns it
//! (FR-179).

use filament_checked::model::temporal::FormulaNodeId;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::StateKey;
use fsl_eval::temporal::UndefinedCause;

use crate::model_check::counterexample::ModelStep;
use crate::witness_payload::FamilyPayload;

/// One step of a hyper trace: a model step, or the stutter marker of a
/// terminal component (FSpec FR-400 `HyperStep`).
#[derive(Debug, Eq, PartialEq)]
#[allow(
    clippy::large_enum_variant,
    reason = "almost every step of a hyper trace is a model step; boxing it would allocate per step"
)]
pub enum HyperStep {
    /// An FR-120 transition identity with its post-state's state key.
    Model(ModelStep),
    /// The terminal stutter step. Its post-state is its pre-state.
    TerminalStutter,
}

/// Whether a step of a `Projected` counterexample's trace is skipped or
/// visible (ADR-023 PA-2).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StepMark {
    /// The step's operation is in the clause's `align skip` list.
    Skipped,
    /// The step's operation is not.
    Visible,
}

/// One trace of a tuple: the behaviour of one trace variable (FSpec FR-400
/// `HyperTrace`).
#[derive(Debug, Eq, PartialEq)]
pub struct HyperTrace {
    /// The trace variable.
    pub variable: String,
    /// Its subject's model alias.
    pub alias: String,
    /// The index of its first state among the subject's initial states, in
    /// the subject's order.
    pub initial: u32,
    /// Its steps, in order.
    pub steps: Vec<HyperStep>,
    /// Canonical operation results aligned with `steps`, when a relation
    /// witness must distinguish result-bearing edges that share a post-state.
    /// Empty for counterexamples whose meaning does not read operation results.
    pub results: Vec<Option<String>>,
    /// For a `Projected` counterexample, the mark of each step, in step
    /// order; empty for every other kind.
    pub marks: Vec<StepMark>,
}

/// The expression of a hyper clause that has no value (FSpec FR-400
/// `UndefinedEvaluation` `where.locus`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HyperLocus {
    /// A model relation's body over a tuple of reachable transitions.
    RelationBody,
    /// A `holds` atom of the clause's body.
    Atom(FormulaNodeId),
    /// A universal conjunct of the clause's `match` block, by its index.
    Match {
        /// The conjunct's index among the clause's universal conjuncts.
        conjunct: usize,
    },
    /// A conjunct of the clause's `match` block that reads an existential
    /// variable, by its index among those conjuncts.
    ExistentialMatch {
        /// The conjunct's index among the clause's existential conjuncts.
        conjunct: usize,
    },
    /// A `pre` or `post` clause of an application's contract conjunction,
    /// by its name; it reads one component's state.
    Contract(String),
}

/// FSpec FR-400's `UndefinedEvaluation`: where a hyper evaluation was
/// undefined, and why. A hyper evaluation point is one joint position over
/// several components, so it names every component's state there; a contract
/// reads one component's state and names that component alone.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HyperUndefined {
    /// The joint position.
    pub position: u64,
    /// The `filament.simulation.state-key/v1` state key of each named component's
    /// state at `position`, in quantifier order.
    pub state_keys: Vec<StateKey>,
    /// The trace variables the evaluation reads with their aliases, in the
    /// same order.
    pub variables: Vec<(String, String)>,
    /// The expression that has no value.
    pub locus: HyperLocus,
    /// For a contract's guard only: the transition identity it guards.
    pub transition: Option<ModelTransition>,
    /// Why the expression has no value.
    pub cause: UndefinedCause,
}

impl From<fsl_eval::hyper::ClosedLocus> for HyperLocus {
    fn from(locus: fsl_eval::hyper::ClosedLocus) -> Self {
        match locus {
            fsl_eval::hyper::ClosedLocus::Atom(atom) => {
                Self::Atom(FormulaNodeId::from_arena_index(atom.index()))
            }
            fsl_eval::hyper::ClosedLocus::Match { conjunct } => Self::Match { conjunct },
            fsl_eval::hyper::ClosedLocus::ExistentialMatch { conjunct } => {
                Self::ExistentialMatch { conjunct }
            }
            fsl_eval::hyper::ClosedLocus::Contract(clause) => Self::Contract(clause),
        }
    }
}

impl HyperUndefined {
    /// The evaluation `found` spells over a tuple of closed executions, with
    /// the state keys and variables of the components it reads, in the one
    /// shape the producer builds and the replay recomputes.
    #[must_use]
    pub fn of_closed(
        found: fsl_eval::hyper::ClosedUndefined,
        state_keys: Vec<StateKey>,
        variables: Vec<(String, String)>,
    ) -> Self {
        Self {
            position: found.position,
            state_keys,
            variables,
            locus: found.locus.into(),
            transition: found.transition,
            cause: found.cause,
        }
    }
}

/// What a hyper counterexample refutes (FSpec FR-400 `kind`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HyperCounterexampleKind {
    /// HP-2: a fair tuple of universal lassos, matched at every joint step,
    /// on which the body is false.
    Lockstep {
        /// The joint position at which every component's loop re-enters.
        loop_entry: u64,
    },
    /// HP-3: a fair universal lasso on which no existential tuple stays
    /// matched; its traces are the universal variables' alone.
    WitnessExhausted {
        /// The joint position at which every component's loop re-enters.
        loop_entry: u64,
        /// The first joint position at which the witness set is empty.
        position: u64,
    },
    /// HP-6: one finite trace per variable to a rejecting state of the body's
    /// safety monitor, each step marked skipped or visible. Every trace has
    /// the same number of visible steps; the total lengths are free, and
    /// differ when a trace takes skipped steps (ADR-023 PA-6). There is no
    /// loop, and `trace_position` is the projected position the visible steps
    /// reach.
    Projected,
    /// Event-position HP-2, HP-3 or HP-6 (FR-173 "Event-position form"): one
    /// closed finite execution per trace variable (the universal variables alone
    /// for an HP-3 clause), none a lasso and none stutter-extended, each ending
    /// at a terminal state or covering the body's horizon. For HP-2 the body is
    /// false on the matched tuple; for HP-3 no matched existential tuple of
    /// closed executions satisfies it; for HP-6 (two traces under `align skip`)
    /// the body is false on the traces' projections, and the traces carry skip
    /// marks that say which steps the projection drops. FR-173-AC-6 calls the
    /// HP-6 form a "projected counterexample"; the difference is naming only.
    /// The traces may differ in step count, and `trace_position` is the joint
    /// position at which the body is false (HP-2, HP-6) or the last candidate is
    /// lost (HP-3).
    Closed,
    /// HP-1: a tuple of reachable transitions refutes a model relation.
    StepTuple,
    /// Any form: the traces are finite paths to the state an undefined
    /// evaluation reads, one per trace variable (ADR-023 HV-8).
    Undefined(HyperUndefined),
}

/// FR-183's `HyperCounterexample`.
#[derive(Debug, Eq, PartialEq)]
pub struct HyperCounterexample {
    /// What it refutes.
    pub kind: HyperCounterexampleKind,
    /// The clause instance: each object parameter and the universe key it is
    /// bound to, in declaration order; empty for a clause with no object
    /// parameter.
    pub instance: Vec<(String, String)>,
    /// One trace per trace variable, in quantifier order.
    pub traces: Vec<HyperTrace>,
    /// The failing joint position (ADR-014 TR-2).
    pub trace_position: u64,
}

/// A candidate non-vacuity witness for FR-182's HP-2 induction settlement
/// (FR-183). It contains only the universal traces, in quantifier order.
#[derive(Debug, Eq, PartialEq)]
pub struct MatchWitness {
    /// The clause instance, in object-parameter order.
    pub instance: Vec<(String, String)>,
    /// One fair trace per universal variable, in quantifier order.
    pub traces: Vec<HyperTrace>,
    /// The common loop entry.
    pub loop_entry: u64,
}

impl MatchWitness {
    /// Structural byte count for FR-183's replay input bound.
    pub fn measured_bytes(&self) -> usize {
        let trace_bytes = self.traces.iter().fold(0usize, |bytes, trace| {
            bytes
                .saturating_add(std::mem::size_of::<HyperTrace>())
                .saturating_add(trace.variable.len())
                .saturating_add(trace.alias.len())
                .saturating_add(
                    trace
                        .steps
                        .len()
                        .saturating_mul(std::mem::size_of::<HyperStep>()),
                )
                .saturating_add(
                    trace
                        .marks
                        .len()
                        .saturating_mul(std::mem::size_of::<StepMark>()),
                )
                .saturating_add(
                    trace
                        .results
                        .len()
                        .saturating_mul(std::mem::size_of::<Option<String>>()),
                )
                .saturating_add(
                    trace
                        .results
                        .iter()
                        .filter_map(Option::as_ref)
                        .map(String::len)
                        .sum::<usize>(),
                )
        });
        let instance_bytes = self
            .instance
            .iter()
            .fold(0usize, |bytes, (parameter, key)| {
                bytes
                    .saturating_add(parameter.len())
                    .saturating_add(key.len())
            });
        std::mem::size_of_val(self)
            .saturating_add(trace_bytes)
            .saturating_add(instance_bytes)
    }
}

impl FamilyPayload for HyperCounterexample {
    /// The inline size plus each trace's steps and the strings it holds.
    fn measured_bytes(&self) -> usize {
        let traces: usize = self
            .traces
            .iter()
            .map(|trace| {
                std::mem::size_of::<HyperTrace>()
                    .saturating_add(trace.variable.len())
                    .saturating_add(trace.alias.len())
                    .saturating_add(
                        trace
                            .steps
                            .len()
                            .saturating_mul(std::mem::size_of::<HyperStep>()),
                    )
                    .saturating_add(
                        trace
                            .marks
                            .len()
                            .saturating_mul(std::mem::size_of::<StepMark>()),
                    )
                    .saturating_add(
                        trace
                            .results
                            .len()
                            .saturating_mul(std::mem::size_of::<Option<String>>()),
                    )
                    .saturating_add(
                        trace
                            .results
                            .iter()
                            .filter_map(Option::as_ref)
                            .map(String::len)
                            .sum::<usize>(),
                    )
            })
            .sum();
        let instance: usize = self
            .instance
            .iter()
            .map(|(parameter, key)| parameter.len().saturating_add(key.len()))
            .sum();
        std::mem::size_of_val(self)
            .saturating_add(traces)
            .saturating_add(instance)
    }
}

impl HyperCounterexample {
    /// A bounded copy of the counterexample: the trace list is reserved
    /// before it grows and each trace is copied as [`HyperTrace::copy_within`]
    /// copies it.
    ///
    /// # Errors
    ///
    /// The kernel stop of a value copy or a reservation.
    pub fn copy_within(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let mut traces = Vec::new();
        traces.try_reserve_exact(self.traces.len()).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::from_size(
                    (self.traces.len() as u128)
                        .saturating_mul(std::mem::size_of::<HyperTrace>() as u128),
                ),
            })
        })?;
        for trace in &self.traces {
            bounds.poll()?;
            traces.push(trace.copy_within(bounds, storage)?);
        }
        Ok(Self {
            kind: self.kind.clone(),
            instance: self.instance.clone(),
            traces,
            trace_position: self.trace_position,
        })
    }

    /// The number of steps every trace of a `Lockstep` counterexample has,
    /// and of an `Undefined` one's paths in lockstep. A `Projected`
    /// counterexample's traces may differ in step count.
    pub fn steps(&self) -> usize {
        self.traces.first().map_or(0, |trace| trace.steps.len())
    }

    /// Whether the marks agree with the kind (FSpec FR-400): a `Projected`
    /// counterexample marks every step of every trace, and any other kind
    /// marks none.
    pub fn marks_match_kind(&self) -> bool {
        self.traces.iter().all(|trace| match self.kind {
            HyperCounterexampleKind::Projected => trace.marks.len() == trace.steps.len(),
            // A closed counterexample of an `align skip` clause marks every step;
            // the replay checks that against the clause.
            // An undefined evaluation of a closed tuple of an `align skip`
            // clause marks them alike; the replay checks the lasso kinds.
            HyperCounterexampleKind::Closed | HyperCounterexampleKind::Undefined(_) => {
                trace.marks.is_empty() || trace.marks.len() == trace.steps.len()
            }
            _ => trace.marks.is_empty(),
        })
    }
}

impl HyperTrace {
    /// A bounded copy of the trace: each step's exact delay is copied under
    /// the caller's value limits and storage, and the step list is reserved
    /// before it grows.
    ///
    /// # Errors
    ///
    /// The kernel stop of a value copy or a reservation.
    pub fn copy_within(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let mut steps = Vec::new();
        steps.try_reserve_exact(self.steps.len()).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::from_size(
                    (self.steps.len() as u128)
                        .saturating_mul(std::mem::size_of::<HyperStep>() as u128),
                ),
            })
        })?;
        for step in &self.steps {
            bounds.poll()?;
            steps.push(match step {
                HyperStep::Model(step) => HyperStep::Model(step.copy_within(bounds, storage)?),
                HyperStep::TerminalStutter => HyperStep::TerminalStutter,
            });
        }
        Ok(Self {
            variable: self.variable.clone(),
            alias: self.alias.clone(),
            initial: self.initial,
            steps,
            results: self.results.clone(),
            marks: self.marks.clone(),
        })
    }
}
