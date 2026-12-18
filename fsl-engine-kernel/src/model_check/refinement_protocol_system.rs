// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-148: a memory-model-independent handle over the abstract
//! `ProtocolSystem`. Its state variant is fixed when the system is opened,
//! so candidate protocol states keep the selected memory component and
//! canonical protocol identity during refinement exploration and replay.

use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::{ModelFinding, ModelSimState, ModelSystem};
use fsl_eval::simulation::protocol::{
    MemoryModel, ProtocolFairness, ProtocolFairnessError, ProtocolInitialAdmissionError,
    ProtocolRefusal, ProtocolState, ProtocolSystem, ProtocolTransition, Sc, SubjectMemory,
};
use fsl_eval::simulation::{Cut, Expansion, ExpansionStop, SubjectSystem, TransitionSystem};
use fsl_foundation::budget::Budget;
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_foundation::{Setting, SettingLimits};
use ix_trace_rs::implements;

use fsl_replay_base::certificate::simulation::vocabulary::ProtocolCandidate;
use fsl_replay_base::refinement::protocol_system::vocabulary::{
    AbstractProtocolSystem as AbstractProtocolSystemData, ProtocolSystemKind, ReplayTransitions,
};
use fsl_replay_base::refinement::vocabulary::{
    ProtocolAssumptionFairness, RequiredTemporalFairness,
};

/// Producer-owned protocol execution over the one native storage type.
pub struct AbstractProtocolSystem<'a>(pub AbstractProtocolSystemData<'a>);

/// At most one caller value, for `analysis.retained_bytes`: every other row,
/// and that one when unset, takes its published default.
struct RetainedCaller(Option<u64>);

impl SettingLimits for RetainedCaller {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        self.0
            .map(|bound| (Setting::AnalysisRetainedBytes, bound))
            .into_iter()
            .collect()
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        if setting == Setting::AnalysisRetainedBytes {
            self.0 = Some(bound);
            return true;
        }
        false
    }
}

fn fresh_retained(bound: Option<u64>) -> Budget {
    Budget::from_settings(
        &RetainedCaller(bound),
        filament_exact::ScalarLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
            work_units: 0,
            result_units: u64::MAX,
            projection_bytes: u64::MAX,
        },
        &filament_exact::Cancel::new(),
    )
}

#[implements("FR-255-AC-47")]
fn fresh_replay_transitions() -> ReplayTransitions {
    ReplayTransitions {
        max: std::cell::Cell::new(
            Setting::ModelCheckMaxTransitions
                .default_bound()
                .unwrap_or(0),
        ),
        consumed: std::cell::Cell::new(0),
        retained: std::cell::RefCell::new(fresh_retained(None)),
    }
}

/// A bounded expansion of a protocol candidate with its terminal class.
type ExpandedAndClassified = (
    Expansion<ProtocolTransition, ProtocolCandidate, ModelFinding>,
    fsl_eval::simulation::model::TerminalClass,
);

impl<'a> AbstractProtocolSystem<'a> {
    /// Open a genuine admitted-package protocol while its subject remains live.
    #[implements("FR-630-AC-13")]
    pub fn new_package(
        model: ModelSystem<'a>,
        subject: &'a ProtocolSubject<'a>,
    ) -> Result<Self, ProtocolRefusal> {
        let bound = fsl_eval::simulation::protocol::live_instance_bound(None);
        let inner = match SubjectMemory::of(&subject.memory, None, None) {
            SubjectMemory::Sc => ProtocolSystemKind::Sc(
                ProtocolSystem::new_package(model, subject, Sc)?.with_max_live_instances(bound),
            ),
            SubjectMemory::Tso(memory) => ProtocolSystemKind::Tso(
                ProtocolSystem::new_package(model, subject, memory)?.with_max_live_instances(bound),
            ),
            SubjectMemory::Ra(memory) => ProtocolSystemKind::Ra(
                ProtocolSystem::new_package(model, subject, memory)?.with_max_live_instances(bound),
            ),
        };
        Ok(Self(AbstractProtocolSystemData {
            inner,
            required_temporal_fairness: Vec::new(),
            replay_transitions: fresh_replay_transitions(),
            protocol: subject.protocol.clone(),
            memory: subject.memory.clone(),
        }))
    }

    /// Open the selected protocol system using the model and bindings already
    /// admitted for the refinement's abstract subject.
    #[implements("FR-148-AC-1")]
    pub fn new(
        model: ModelSystem<'a>,
        subject: &ProtocolSubject<'a>,
    ) -> Result<Self, ProtocolRefusal> {
        let evaluator = subject.model.simulation.input.evaluator;
        let checked_protocol = evaluator.protocol(&subject.protocol).ok_or_else(|| {
            ProtocolRefusal::UnknownProtocol {
                protocol: subject.protocol.clone(),
            }
        })?;
        let package = subject
            .model
            .simulation
            .source_package()
            .ok_or(ProtocolRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "protocol-refinement",
                    "the-refinement-reads-source-forms",
                ),
            ))?;
        let mut required_temporal_fairness = Vec::new();
        for requirement in checked_protocol.requirements() {
            let Some(clause) = package
                .checked()
                .temporal_clauses()
                .get(requirement.temporal())
            else {
                return Err(ProtocolRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "protocol-refinement",
                        "a-checked-temporal-requirement-has-a-clause",
                    ),
                ));
            };
            required_temporal_fairness.extend(clause.clause().fairness().iter().cloned().map(
                |constraint| RequiredTemporalFairness {
                    clause: clause.identity().clone(),
                    constraint,
                },
            ));
        }
        let bound = fsl_eval::simulation::protocol::live_instance_bound(None);
        let inner = match SubjectMemory::of(&subject.memory, None, None) {
            SubjectMemory::Sc => ProtocolSystemKind::Sc(
                ProtocolSystem::new(model, subject, Sc)?.with_max_live_instances(bound),
            ),
            SubjectMemory::Tso(memory) => ProtocolSystemKind::Tso(
                ProtocolSystem::new(model, subject, memory)?.with_max_live_instances(bound),
            ),
            SubjectMemory::Ra(memory) => ProtocolSystemKind::Ra(
                ProtocolSystem::new(model, subject, memory)?.with_max_live_instances(bound),
            ),
        };
        Ok(Self(AbstractProtocolSystemData {
            inner,
            required_temporal_fairness,
            replay_transitions: fresh_replay_transitions(),
            protocol: subject.protocol.clone(),
            memory: subject.memory.clone(),
        }))
    }

    /// The abstract model shared with the ordinary refinement mapper.
    pub fn model(&self) -> &ModelSystem<'a> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.model(),
            ProtocolSystemKind::Tso(system) => system.model(),
            ProtocolSystemKind::Ra(system) => system.model(),
        }
    }

    /// Number of initial model candidates materialized by this protocol
    /// system during the current test-support run.
    #[cfg(feature = "test-support")]
    pub fn generated_model_initial_states(&self) -> u64 {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.generated_model_initial_states(),
            ProtocolSystemKind::Tso(system) => system.generated_model_initial_states(),
            ProtocolSystemKind::Ra(system) => system.generated_model_initial_states(),
        }
    }

    /// Number of protocol roots constructed by this system during the
    /// current test-support run.
    #[cfg(feature = "test-support")]
    pub fn constructed_protocol_initial_states(&self) -> u64 {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.constructed_protocol_initial_states(),
            ProtocolSystemKind::Tso(system) => system.constructed_protocol_initial_states(),
            ProtocolSystemKind::Ra(system) => system.constructed_protocol_initial_states(),
        }
    }

    /// Initial states of the abstract protocol, settled one at a time.
    pub fn initial(
        &self,
    ) -> Box<dyn Iterator<Item = Result<ProtocolCandidate, ProtocolRefusal>> + '_> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => Box::new(
                system
                    .initial_iter()
                    .map(|state| state.map(ProtocolCandidate::Sc)),
            ),
            ProtocolSystemKind::Tso(system) => Box::new(
                system
                    .initial_iter()
                    .map(|state| state.map(ProtocolCandidate::Tso)),
            ),
            ProtocolSystemKind::Ra(system) => Box::new(
                system
                    .initial_iter()
                    .map(|state| state.map(ProtocolCandidate::Ra)),
            ),
        }
    }

    /// Initial protocol roots with request-owned work before model and root
    /// construction.
    pub fn initial_with_admission<'s, E: 's>(
        &'s self,
        admit: impl FnMut() -> Result<(), E> + 's,
    ) -> Box<dyn Iterator<Item = Result<ProtocolCandidate, ProtocolInitialAdmissionError<E>>> + 's>
    {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => Box::new(
                system
                    .initial_with_admission(admit)
                    .map(|state| state.map(ProtocolCandidate::Sc)),
            ),
            ProtocolSystemKind::Tso(system) => Box::new(
                system
                    .initial_with_admission(admit)
                    .map(|state| state.map(ProtocolCandidate::Tso)),
            ),
            ProtocolSystemKind::Ra(system) => Box::new(
                system
                    .initial_with_admission(admit)
                    .map(|state| state.map(ProtocolCandidate::Ra)),
            ),
        }
    }

    /// The model state embedded in one protocol candidate.
    pub fn model_state<'s>(&self, state: &'s ProtocolCandidate) -> Option<&'s ModelSimState> {
        match (&self.0.inner, state) {
            (ProtocolSystemKind::Sc(_), ProtocolCandidate::Sc(state)) => Some(state.model()),
            (ProtocolSystemKind::Tso(_), ProtocolCandidate::Tso(state)) => Some(state.model()),
            (ProtocolSystemKind::Ra(_), ProtocolCandidate::Ra(state)) => Some(state.model()),
            _ => None,
        }
    }

    /// The checked binder names of a step node, in the same order as its
    /// emitted record. Scalar binders use a one-field observation record.
    #[implements("FR-630-AC-13")]
    pub fn binder_names(&self, transition: &ProtocolTransition) -> Option<Vec<String>> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.transition_binder_names(transition),
            ProtocolSystemKind::Tso(system) => system.transition_binder_names(transition),
            ProtocolSystemKind::Ra(system) => system.transition_binder_names(transition),
        }
    }

    #[implements("FR-630-AC-13")]
    /// Return the checked protocol's declared name.
    pub fn protocol_name(&self) -> &str {
        &self.0.protocol
    }

    /// The declared types of the binders of the step node a row spells
    /// `node`, in the order of its record: the type of the field each
    /// node-row argument fills (FR-141-AC-15). `node` is a full control path
    /// when it has a `/`, else the node's own name, which must name exactly
    /// one control; otherwise no types are returned.
    pub fn node_binder_types(&self, node: &str) -> Vec<filament_exact::ValueType> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.protocol_node_binder_types(node),
            ProtocolSystemKind::Tso(system) => system.protocol_node_binder_types(node),
            ProtocolSystemKind::Ra(system) => system.protocol_node_binder_types(node),
        }
    }

    /// FR-148's specification environment assumptions: the protocol's
    /// derived scheduler and memory fairness members. Authored protocol
    /// constraints are supplied by the checked request when present.
    pub fn environment_fairness(&self) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
        self.fairness_set(&[])
    }

    /// Resolve the concrete operation assumptions and environment members.
    ///
    /// # Errors
    /// Returns the selected system's refusal for an unresolved operation.
    #[implements("FR-137-AC-3")]
    pub fn fairness_set(
        &self,
        constraints: &[filament_semantic_value::fairness::FairnessConstraint],
    ) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.fairness_set(constraints),
            ProtocolSystemKind::Tso(system) => system.fairness_set(constraints),
            ProtocolSystemKind::Ra(system) => system.fairness_set(constraints),
        }
    }

    /// FR-148's specification assumptions, including only operation-class
    /// fairness rows on clauses directly required by the selected protocol.
    #[implements("FR-148-AC-8")]
    pub fn assumption_fairness(
        &self,
    ) -> Result<Vec<ProtocolAssumptionFairness>, ProtocolFairnessError> {
        let mut members: Vec<_> = self
            .environment_fairness()?
            .into_iter()
            .map(|fairness| ProtocolAssumptionFairness {
                fairness,
                required_temporal: None,
            })
            .collect();
        for source in &self.0.required_temporal_fairness {
            let authored = match &self.0.inner {
                ProtocolSystemKind::Sc(system) => {
                    system.fairness_set(std::slice::from_ref(&source.constraint))?
                }
                ProtocolSystemKind::Tso(system) => {
                    system.fairness_set(std::slice::from_ref(&source.constraint))?
                }
                ProtocolSystemKind::Ra(system) => {
                    system.fairness_set(std::slice::from_ref(&source.constraint))?
                }
            };
            let Some(fairness) = authored.into_iter().find(|fairness| {
                fairness.origin() == fsl_eval::simulation::protocol::FairnessOrigin::Authored
            }) else {
                return Err(ProtocolFairnessError::UnknownOperation {
                    name: source.constraint.operation().name().to_owned(),
                });
            };
            members.push(ProtocolAssumptionFairness {
                fairness,
                required_temporal: Some(source.clone()),
            });
        }
        Ok(members)
    }

    /// One bounded expansion and its terminal classification for an
    /// admitted protocol candidate.
    pub fn successors_and_terminal(
        &self,
        state: &ProtocolCandidate,
    ) -> Result<Option<ExpandedAndClassified>, ExpansionStop> {
        self.successors_cut_and_terminal(state)
            .map(|result| result.map(|(expanded, _)| expanded))
    }

    /// [`Self::successors_and_terminal`] with what a method bound (the
    /// memory bound, the live-instance bound) left of the state unexpanded.
    pub fn successors_cut_and_terminal(
        &self,
        state: &ProtocolCandidate,
    ) -> Result<Option<(ExpandedAndClassified, Cut)>, ExpansionStop> {
        fn wrap<M: MemoryModel>(
            system: &ProtocolSystem<'_, M>,
            state: &ProtocolState<M>,
            candidate: fn(ProtocolState<M>) -> ProtocolCandidate,
        ) -> Result<Option<(ExpandedAndClassified, Cut)>, ExpansionStop> {
            let (expansion, cut) = system.successors_bounded(state)?;
            let terminal = SubjectSystem::terminal_class(system, state, &expansion, cut.clone())?;
            Ok(Some((
                (
                    Expansion {
                        successors: expansion
                            .successors
                            .into_iter()
                            .map(|(transition, state)| (transition, candidate(state)))
                            .collect(),
                        findings: expansion.findings,
                    },
                    terminal,
                ),
                cut,
            )))
        }
        match (&self.0.inner, state) {
            (ProtocolSystemKind::Sc(system), ProtocolCandidate::Sc(state)) => {
                wrap(system, state, ProtocolCandidate::Sc)
            }
            (ProtocolSystemKind::Tso(system), ProtocolCandidate::Tso(state)) => {
                wrap(system, state, ProtocolCandidate::Tso)
            }
            (ProtocolSystemKind::Ra(system), ProtocolCandidate::Ra(state)) => {
                wrap(system, state, ProtocolCandidate::Ra)
            }
            _ => Ok(None),
        }
    }

    /// The protocol transition's complete binder record as FR-181's typed
    /// canonical bytes; `None` for a transition with no record binder.
    pub fn binder_record_bytes(
        &self,
        transition: &ProtocolTransition,
    ) -> Result<Option<Vec<u8>>, ExpansionStop> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.binder_record_bytes(transition),
            ProtocolSystemKind::Tso(system) => system.binder_record_bytes(transition),
            ProtocolSystemKind::Ra(system) => system.binder_record_bytes(transition),
        }
    }

    /// The protocol transition's complete binder record in its admitted
    /// typed canonical JSON form.
    pub fn binder_record_json(
        &self,
        transition: &ProtocolTransition,
    ) -> Result<Option<serde_json::Value>, ExpansionStop> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.binder_record_json(transition),
            ProtocolSystemKind::Tso(system) => system.binder_record_json(transition),
            ProtocolSystemKind::Ra(system) => system.binder_record_json(transition),
        }
    }

    /// The full canonical key of one state, including protocol control and
    /// memory-model components.
    pub fn state_key(
        &self,
        state: &ProtocolCandidate,
    ) -> Result<(Vec<u8>, fsl_eval::simulation::StateKey), EncodingRefusal> {
        match (&self.0.inner, state) {
            (ProtocolSystemKind::Sc(system), ProtocolCandidate::Sc(state)) => {
                system.state_key(state)
            }
            (ProtocolSystemKind::Tso(system), ProtocolCandidate::Tso(state)) => {
                system.state_key(state)
            }
            (ProtocolSystemKind::Ra(system), ProtocolCandidate::Ra(state)) => {
                system.state_key(state)
            }
            _ => Err(EncodingRefusal::NoEncoding(
                "protocol candidate belongs to its admitted system".to_owned(),
            )),
        }
    }

    /// Cycle key for the channel-only observer. Systems opened here have
    /// no message, delivery or effect identity reads.
    #[implements("FR-578-AC-8", "FR-578-AC-9", "FR-578-AC-10")]
    pub fn loop_state_key(
        &self,
        state: &ProtocolCandidate,
    ) -> Result<fsl_eval::simulation::StateKey, EncodingRefusal> {
        match (&self.0.inner, state) {
            (ProtocolSystemKind::Sc(system), ProtocolCandidate::Sc(state)) => {
                system.loop_state_key(state)
            }
            (ProtocolSystemKind::Tso(system), ProtocolCandidate::Tso(state)) => {
                system.loop_state_key(state)
            }
            (ProtocolSystemKind::Ra(system), ProtocolCandidate::Ra(state)) => {
                system.loop_state_key(state)
            }
            _ => Err(EncodingRefusal::NoEncoding(
                "protocol candidate belongs to its admitted system".to_owned(),
            )),
        }
    }

    /// Canonical identity bytes of one abstract protocol transition.
    pub fn transition_key(
        &self,
        transition: &ProtocolTransition,
    ) -> Result<Vec<u8>, EncodingRefusal> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.transition_key(transition),
            ProtocolSystemKind::Tso(system) => system.transition_key(transition),
            ProtocolSystemKind::Ra(system) => system.transition_key(transition),
        }
    }

    /// Expand one candidate, preserving the transition IDs supplied by the
    /// admitted system.
    pub fn successors(
        &self,
        state: &ProtocolCandidate,
    ) -> Result<Expansion<ProtocolTransition, ProtocolCandidate, ModelFinding>, ExpansionStop> {
        match (&self.0.inner, state) {
            (ProtocolSystemKind::Sc(system), ProtocolCandidate::Sc(state)) => {
                let expansion = system.successors(state)?;
                Ok(Expansion {
                    successors: expansion
                        .successors
                        .into_iter()
                        .map(|(transition, state)| (transition, ProtocolCandidate::Sc(state)))
                        .collect(),
                    findings: expansion.findings,
                })
            }
            (ProtocolSystemKind::Tso(system), ProtocolCandidate::Tso(state)) => {
                let expansion = system.successors(state)?;
                Ok(Expansion {
                    successors: expansion
                        .successors
                        .into_iter()
                        .map(|(transition, state)| (transition, ProtocolCandidate::Tso(state)))
                        .collect(),
                    findings: expansion.findings,
                })
            }
            (ProtocolSystemKind::Ra(system), ProtocolCandidate::Ra(state)) => {
                let expansion = system.successors(state)?;
                Ok(Expansion {
                    successors: expansion
                        .successors
                        .into_iter()
                        .map(|(transition, state)| (transition, ProtocolCandidate::Ra(state)))
                        .collect(),
                    findings: expansion.findings,
                })
            }
            _ => Err(
                ProtocolRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
                    "refinement-protocol",
                    "candidate-belongs-to-admitted-system",
                ))
                .into(),
            ),
        }
    }
}
