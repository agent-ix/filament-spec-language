// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-148: a memory-model-independent handle over the abstract
//! `ProtocolSystem`. Its state variant is fixed when the system is opened,
//! so candidate protocol states keep the selected memory component and
//! canonical protocol identity during refinement exploration and replay.

use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::{ModelFinding, ModelSimState, ModelSystem};
use fsl_eval::simulation::protocol::{
    MemoryModel, ProtocolFairness, ProtocolFairnessError, ProtocolRefusal, ProtocolState,
    ProtocolSystem, ProtocolTransition, Sc, SubjectMemory,
};
use fsl_eval::simulation::{
    Cut, EncodingRefusal, Expansion, ExpansionStop, SubjectSystem, TransitionSystem,
};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::{Setting, SettingLimits};
use ix_trace_rs::implements;

use fsl_replay::{ModelCheckLimit, ReachedLimit};

use fsl_replay::refinement_data::{
    AbstractProtocolSystemData, ProtocolSystemKind, ReplayStop, ReplayTransitions,
};
pub(super) use fsl_replay::{
    ProtocolAssumptionFairness, ProtocolCandidate, RequiredTemporalFairness,
};

/// Producer-owned protocol execution over the one native storage type.
pub(crate) struct AbstractProtocolSystem<'a>(pub AbstractProtocolSystemData<'a>);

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
    pub(super) fn new_package(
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
    pub(crate) fn new(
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

    /// Bound the protocol closures one replay runs over this system to
    /// `max_transitions` in total, counting from none consumed (FR-255-AC-30).
    pub(crate) fn bound_replay_transitions(&self, max_transitions: u64) {
        self.0.replay_transitions.max.set(max_transitions);
        self.0.replay_transitions.consumed.set(0);
        *self.0.replay_transitions.retained.borrow_mut() = fresh_retained(None);
    }

    /// Charge the retained bytes of this replay's closures to the caller's
    /// item allowance `retained` instead of a fresh one: a clone shares its
    /// counters, so the check and the replay spend one allowance
    /// (FR-255-AC-28). Call after [`Self::bound_replay_transitions`].
    #[implements("FR-255-AC-47")]
    pub(crate) fn share_replay_retained(&self, retained: &Budget) {
        *self.0.replay_transitions.retained.borrow_mut() = retained.clone();
    }

    /// Bound the bytes the closure paths of one replay retain to `bytes`
    /// (`analysis.retained_bytes`), counting from none used. Call after
    /// [`Self::bound_replay_transitions`], which restores the default.
    #[implements("FR-255-AC-47")]
    pub(crate) fn bound_replay_retained(&self, bytes: u64) {
        *self.0.replay_transitions.retained.borrow_mut() = fresh_retained(Some(bytes));
    }

    /// The `analysis.retained_bytes` allowance the closure paths of this
    /// replay are charged to. Clones share its total.
    #[must_use]
    pub(crate) fn replay_retained(&self) -> Budget {
        self.0.replay_transitions.retained.borrow().clone()
    }

    /// Charge `expanded` transitions and `bytes` of retained closure state
    /// to the replay's allowance before they are stored.
    ///
    /// # Errors
    ///
    /// The limit reached: `max_transitions` or `analysis.retained_bytes`.
    #[implements("FR-255-AC-47")]
    pub(crate) fn charge_replay(&self, expanded: u64, bytes: u64) -> Result<(), ReplayStop> {
        let (max, consumed) = self.replay_transitions();
        let total = consumed.saturating_add(expanded);
        if total > max {
            return Err(ReplayStop::Limit(ReachedLimit {
                limit: ModelCheckLimit::MaxTransitions,
                value: max,
            }));
        }
        match self
            .replay_retained()
            .charge(Setting::AnalysisRetainedBytes, bytes)
        {
            Ok(()) => {
                self.0.replay_transitions.consumed.set(total);
                Ok(())
            }
            Err(BudgetStop::Limit(limit)) => Err(ReplayStop::Limit(ReachedLimit {
                limit: ModelCheckLimit::AnalysisRetainedBytes,
                value: limit.configured_bound(),
            })),
            Err(BudgetStop::Cancelled(_)) => Err(ReplayStop::Cancelled),
            Err(BudgetStop::Accounting(_)) => Err(ReplayStop::Fault),
        }
    }

    /// The total transition allowance of the replay and what it has used.
    #[must_use]
    pub(crate) fn replay_transitions(&self) -> (u64, u64) {
        (
            self.0.replay_transitions.max.get(),
            self.0.replay_transitions.consumed.get(),
        )
    }

    /// Record `expanded` more transitions as used by the replay.
    pub(super) fn charge_replay_transitions(&self, expanded: u64) {
        let used = &self.0.replay_transitions.consumed;
        used.set(used.get().saturating_add(expanded));
    }

    /// The abstract model shared with the ordinary refinement mapper.
    pub(crate) fn model(&self) -> &ModelSystem<'a> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.model(),
            ProtocolSystemKind::Tso(system) => system.model(),
            ProtocolSystemKind::Ra(system) => system.model(),
        }
    }

    /// Initial states of the abstract protocol, settled one at a time.
    pub(crate) fn initial(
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

    /// The model state embedded in one protocol candidate.
    pub(crate) fn model_state<'s>(
        &self,
        state: &'s ProtocolCandidate,
    ) -> Option<&'s ModelSimState> {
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
    pub(crate) fn binder_names(&self, transition: &ProtocolTransition) -> Option<Vec<String>> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.transition_binder_names(transition),
            ProtocolSystemKind::Tso(system) => system.transition_binder_names(transition),
            ProtocolSystemKind::Ra(system) => system.transition_binder_names(transition),
        }
    }

    #[implements("FR-630-AC-13")]
    pub(crate) fn protocol_name(&self) -> &str {
        &self.0.protocol
    }

    /// The declared types of the binders of the step node a row spells
    /// `node`, in the order of its record: the type of the field each
    /// node-row argument fills (FR-141-AC-15). `node` is a full control path
    /// when it has a `/`, else the node's own name, which must name exactly
    /// one control; otherwise no types are returned.
    pub(crate) fn node_binder_types(&self, node: &str) -> Vec<filament_exact::ValueType> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.protocol_node_binder_types(node),
            ProtocolSystemKind::Tso(system) => system.protocol_node_binder_types(node),
            ProtocolSystemKind::Ra(system) => system.protocol_node_binder_types(node),
        }
    }

    /// FR-148's specification environment assumptions: the protocol's
    /// derived scheduler and memory fairness members. Authored protocol
    /// constraints are supplied by the checked request when present.
    pub(crate) fn environment_fairness(
        &self,
    ) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
        match &self.0.inner {
            ProtocolSystemKind::Sc(system) => system.fairness_set(&[]),
            ProtocolSystemKind::Tso(system) => system.fairness_set(&[]),
            ProtocolSystemKind::Ra(system) => system.fairness_set(&[]),
        }
    }

    /// FR-148's specification assumptions, including only operation-class
    /// fairness rows on clauses directly required by the selected protocol.
    #[implements("FR-148-AC-8")]
    pub(crate) fn assumption_fairness(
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

    /// The checked operation-fairness rows from directly required temporal
    /// clauses, with each row's exact clause identity.
    pub(crate) fn required_temporal_fairness(&self) -> &[RequiredTemporalFairness] {
        &self.0.required_temporal_fairness
    }

    /// FR-148/FR-379: classify one admitted protocol candidate with its
    /// checked terminal declaration.
    pub(crate) fn terminal_class(
        &self,
        state: &ProtocolCandidate,
    ) -> Result<Option<fsl_eval::simulation::model::TerminalClass>, ExpansionStop> {
        self.successors_and_terminal(state)
            .map(|result| result.map(|(_, terminal)| terminal))
    }

    /// One bounded expansion and its terminal classification for an
    /// admitted protocol candidate.
    pub(crate) fn successors_and_terminal(
        &self,
        state: &ProtocolCandidate,
    ) -> Result<Option<ExpandedAndClassified>, ExpansionStop> {
        self.successors_cut_and_terminal(state)
            .map(|result| result.map(|(expanded, _)| expanded))
    }

    /// [`Self::successors_and_terminal`] with what a method bound (the
    /// memory bound, the live-instance bound) left of the state unexpanded.
    pub(crate) fn successors_cut_and_terminal(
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
    pub(crate) fn binder_record_bytes(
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
    pub(crate) fn binder_record_json(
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
    pub(crate) fn state_key(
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

    /// Canonical identity bytes of one abstract protocol transition.
    pub(crate) fn transition_key(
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
    pub(crate) fn successors(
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
