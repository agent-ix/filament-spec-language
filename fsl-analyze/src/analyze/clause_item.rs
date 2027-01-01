// SPDX-License-Identifier: AGPL-3.0-or-later
//! The EN-1 item over an authored temporal clause, built from bytes
//! (FR-281, QSL-1819): the checked package, the request's subject binding,
//! the clause's identity and the caller's budgets are everything it needs.
//! No closure, letters or verdict is supplied by the caller: the letters are
//! the production `ClauseLetters` of the admitted `ModelSystem`, and a
//! counterexample replays through `replay_model_trace` over the same source.
//!
//! Owner design: [`ClauseSubject`] holds only borrows of the caller's inputs
//! (`'a`) and the validated clause identity, so the [`AnalyzeItem<'a>`] it
//! makes outlives it. The `ModelSystem` and the `ClauseLetters` borrowing it
//! are built inside the item's work, where they live exactly as long as the
//! run, its settlement and its replay.
//!
//! The replay request names the clause as FR-128 records: a `state_clause`
//! target of the clause's declared name, the clause node's obligation
//! identity, this engine as backend and the canonical [`CLAUSE_TRANSCRIPT`].

use crate::source_acquisition::acquire_clock_selections;
use filament_checked::model::capability::Capability;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::Identifier;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelLetters, ModelSubject, ProtocolSubject};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PackageModelInput,
    ReferenceBudget,
};
use fsl_eval::simulation::protocol::PackageProtocolProgram;
#[cfg(test)]
use fsl_eval::simulation::protocol::ProtocolTransition;
use fsl_eval::simulation::ExplorationLimits;
use fsl_foundation::RequestIndex;
use fsl_package::{CheckedPackage, ObligationIdentity};
use fsl_replay::{
    replay_model_subject, replay_model_trace_with_temporal_selections, CertificateRequest,
    EnvelopeSource, ModelCheckItem, ModelCheckLimits, ModelSubjectTarget, ModelTraceReplayResult,
    ModelTraceSubject, PackageReadRefusal, ProtocolTraceSubject, QualifiedName, ReplayPackage,
    ReplayRefusal, ReplayRequestWire, ReplaySource, ReplayTargetMembers, RequestTargetWire,
    StateEnvironment, TemporalCounterexample, Witness, WitnessEnvelope, WitnessPacket,
};
use fsl_route::Mode;

use ix_trace_rs::implements;

use super::items::{admission, settle_model_item, ModelItem, ProtocolItem, BROKEN, CLAUSE_FAMILY};
use super::request::ProtocolBinding;
use super::{AnalyzeItem, AnalyzeLimits, EngineReport, Refusal, SubjectBinding, TemporalItem};
use crate::analyze::derived_item::NoLetters;
use crate::analyze::protocol_item::over_instance;
use crate::model_check::{manifest as en1, ModelCheckRequest, ProtocolCheckRequest};

pub mod temporal_mutation;

/// The replay source an EN-1 authored-clause counterexample carries: a
/// witness transcript with no values, since the clause's lasso is the
/// envelope's payload (FR-128).
pub const CLAUSE_TRANSCRIPT: &str = "<<<assertion|model_check|clause|>>>";

/// The default ceiling on the successor candidates one expansion enumerates.
pub(super) const DEFAULT_MAX_CANDIDATES: u64 = 1_000_000;

/// The budgets of one authored-clause run.
#[derive(Clone, Copy, Debug)]
pub struct ClauseExplorationLimits {
    /// FR-101's `max_states` and `max_transitions`.
    pub limits: ExplorationLimits,
    /// The search horizon `k`; `None` sets none.
    pub max_depth: Option<usize>,
    /// The most successor candidates one expansion enumerates.
    pub max_candidates: u64,
}

impl Default for ClauseExplorationLimits {
    fn default() -> Self {
        Self {
            limits: ExplorationLimits::default(),
            max_depth: None,
            max_candidates: DEFAULT_MAX_CANDIDATES,
        }
    }
}

/// A negotiated temporal form already carries its effective item profile.
/// Caller settings supply the identity allowance only when that form is absent.
#[implements("FR-255-AC-49", "FR-259-AC-6", "FR-259-AC-7")]
fn effective_identity_limits(
    temporal: Option<&TemporalItem>,
    limits: &AnalyzeLimits,
) -> filament_semantic_value::identity_limits::IdentityLimits {
    temporal.map_or_else(
        || super::reference_output::identity_limits(limits),
        |form| form.limits.identity,
    )
}

#[implements("FR-255-AC-49", "FR-259-AC-6", "FR-259-AC-7")]
fn owned_model<'a>(
    simulation: ModelSimulationRequest<'a>,
    temporal: Option<&TemporalItem>,
    limits: &AnalyzeLimits,
    exec: &mut EvalContext<'_>,
) -> Result<ModelSystem<'a>, fsl_semantics::model::observation::AdmissionFailure> {
    ModelSystem::new(simulation, exec)
        .map(|system| system.with_identity_limits(effective_identity_limits(temporal, limits)))
}

/// The refusal of clause letters the route could not prepare: the kernel
/// stop that ended preparing them, or a broken engine.
fn letters_refusal(refusal: fsl_eval::simulation::model::LettersRefusal) -> Refusal {
    match refusal {
        fsl_eval::simulation::model::LettersRefusal::Stopped(stop) => {
            super::items::kernel_stop_refusal(stop)
        }
        _ => Refusal::Failed(BROKEN),
    }
}

/// Why no clause item was made.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ClauseItemRefusal {
    /// Exact clause-use form projection retains the original refusal.
    #[error(transparent)]
    Use(fsl_package::BareClauseFormRefusal),
    /// The package reference execution needed by this clause is unavailable.
    #[error("the package reference execution is unavailable")]
    BudgetUnavailable,
    /// Bounded package reading stopped before producing a clause.
    #[error("the bounded clause read stopped: {0:?}")]
    Stopped(filament_exact::Stop),
    /// Package-form reading retained the canonical stop or native failure.
    #[error("the package clause read failed: {0:?}")]
    Native(fsl_eval::simulation::ExpansionFailure),
    /// The selected package clause retains the builder's exact refusal.
    #[error(transparent)]
    Build(fsl_semantics::source::PackageClauseRefusal),
    /// The package holds no temporal clause at the key (node and claim
    /// occurrence).
    #[error("the package holds no temporal clause at the given occurrence")]
    UnknownClause,
    /// The clause's declared name is no identifier, so no `state_clause`
    /// target can name it.
    #[error("the clause's declared name is not an identifier")]
    UnnamedClause,
    /// On the package route (FR-940): the clause carries a fact its package
    /// form does not read yet (a fairness set, an interval, an aggregate
    /// atom, a shared formula node, a profile other than the infinite-trace
    /// one or a capture), at the node that carries it.
    #[error(
        "unsupported_construct/not-yet-implemented: the clause's package form does not read its {fact} at {node:?} yet"
    )]
    Pending {
        /// The fact not read yet.
        fact: &'static str,
        /// The node that carries it.
        node: fsl_package::CheckedNodeId,
    },
}

impl From<fsl_eval::simulation::model::PendingClauseForm> for ClauseItemRefusal {
    fn from(refusal: fsl_eval::simulation::model::PendingClauseForm) -> Self {
        use fsl_eval::simulation::model::PendingClauseForm;
        match refusal {
            PendingClauseForm::Read(fsl_package::BareClauseRefusal::Pending { fact, node }) => {
                Self::Pending { fact, node }
            }
            PendingClauseForm::Read(fsl_package::BareClauseRefusal::Selection(_)) => {
                Self::UnknownClause
            }
            PendingClauseForm::Read(fsl_package::BareClauseRefusal::Stopped(stop)) => {
                Self::Stopped(stop)
            }
            PendingClauseForm::Stopped(stop) => {
                Self::Native(fsl_eval::simulation::ExpansionFailure::Stopped(stop))
            }
            PendingClauseForm::Allocation { requested_bytes } => {
                Self::Native(fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes })
            }
            PendingClauseForm::Fault(code) => {
                Self::Native(fsl_eval::simulation::ExpansionFailure::Fault(code))
            }
            PendingClauseForm::Build(refusal) => Self::Build(refusal),
            PendingClauseForm::Use(refusal) => Self::Use(refusal),
            PendingClauseForm::ReferenceExecutionUnavailable => Self::BudgetUnavailable,
        }
    }
}

/// The inputs of one authored-clause item.
pub struct ClauseSubject<'a> {
    package: &'a CheckedPackage,
    input: ModelCheckInput<'a>,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a super::SourceProvision,
    node: &'a CheckedTemporalClauseNode,
    run: ClauseExplorationLimits,
    proof_bounds: std::sync::Arc<Vec<fsl_foundation::bound::ProofBound>>,
    temporal: Option<super::TemporalItem>,
    /// The run's clock selections of the declarations over a model subject,
    /// which the checker's S4 emit reads (FR-640).
    selections: Vec<fsl_package::TemporalClockSelection>,
}

impl<'a> ClauseSubject<'a> {
    /// The subject of the clause at `key` (its node and `claim` occurrence)
    /// of `package`. `provision` is the source bytes `package` was checked from,
    /// which replay recompiles. A source reference carries no digest, so
    /// its bytes are not compared with the package here: bytes of another unit
    /// make the replay of a counterexample refuse (never settle `refuted`),
    /// not the construction.
    ///
    /// # Errors
    ///
    /// [`ClauseItemRefusal`] when the package holds no such named clause.
    pub fn new(
        analysis: &super::RunInput<'a>,
        binding: SubjectBinding<'a>,
        limits: AnalyzeLimits,
        provision: &'a super::SourceProvision,
        key: &OccurrenceKey,
        run: ClauseExplorationLimits,
    ) -> Result<Self, ClauseItemRefusal> {
        Self::from_provision(analysis, binding, limits, provision, key, run, Vec::new())
    }

    /// Build a clause subject over the operation's complete source provision
    /// and the item's explicit proof-bound substitution.
    pub fn from_provision(
        analysis: &super::RunInput<'a>,
        binding: SubjectBinding<'a>,
        limits: AnalyzeLimits,
        provision: &'a super::SourceProvision,
        key: &OccurrenceKey,
        run: ClauseExplorationLimits,
        proof_bounds: Vec<fsl_foundation::bound::ProofBound>,
    ) -> Result<Self, ClauseItemRefusal> {
        let (package, input) = (analysis.package, &analysis.model);
        let node = package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.identity() == key.node() && node.claim() == key.origin())
            .ok_or(ClauseItemRefusal::UnknownClause)?;
        Ok(Self {
            package,
            input: input.clone(),
            binding,
            limits,
            provision,
            node,
            run,
            proof_bounds: std::sync::Arc::new(proof_bounds),
            temporal: None,
            selections: clock_selections(package, provision),
        })
    }

    /// The subject with the request item's settings `temporal`, whose
    /// `stutter_closure` is the authority for replaying a closure lasso.
    pub fn configured(mut self, temporal: super::TemporalItem) -> Self {
        self.temporal = Some(temporal);
        self
    }

    /// The `temporal-satisfaction` item that runs the clause on EN-1 and
    /// settles it by `settle_model_check` (FR-127), replaying a
    /// counterexample through the production `replay_model_trace`.
    #[implements("FR-1051-AC-4")]
    #[implements("FR-255-AC-49", "FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-621-AC-37")]
    #[implements("FR-1030-AC-13")]
    pub fn item(self, index: RequestIndex) -> AnalyzeItem<'a> {
        self.item_with_evidence_mode(index, fsl_foundation::evidence::EvidenceMode::Off)
    }

    pub(crate) fn item_with_evidence_mode(
        self,
        index: RequestIndex,
        evidence_mode: fsl_foundation::evidence::EvidenceMode,
    ) -> AnalyzeItem<'a> {
        let claim = OccurrenceKey::new(self.node.identity().clone(), self.node.claim().clone());
        let subject = self;
        let output_claim = claim.clone();
        AnalyzeItem::new_with_observed_work(
            index,
            Capability::TemporalSatisfaction,
            CLAUSE_FAMILY,
            Mode::Bounded,
            en1::BACKEND_ID,
            move |cancel, engine, _claim, _diagnostic, output_owner, phases| {
                let stutter_closure = selects_stutter_closure(subject.temporal.as_ref());
                if let Some(temporal) = &subject.temporal {
                    if temporal.item_kind != fsl_route::request::ItemKind::Formula
                        || temporal.abstract_subject.is_some()
                        || (stutter_closure
                            && subject.node.clause().property_form()
                                != Some(PropertyForm::Liveness))
                        || temporal.fairness != subject.node.clause().fairness()
                    {
                        return Ok(EngineReport::Refused(Refusal::Unsupported(
                            super::items::NOT_YET,
                        )));
                    }
                }
                let root = subject.limits.route_root(cancel);
                let mut exec = root.exec();
                let system = match owned_model(
                    subject.simulation(),
                    subject.temporal.as_ref(),
                    &subject.limits,
                    &mut exec,
                ) {
                    Ok(system) => match system.with_proof_bounds(
                        &subject.proof_bounds,
                        exec.bounds(),
                        exec.builder(),
                    ) {
                        Ok(system) => system,
                        Err(stop) => {
                            return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                                stop,
                            )));
                        }
                    },
                    Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                };
                let letters = match system.clause_letters_with_identity(
                    subject.node,
                    system.identity_limits(),
                    &exec,
                ) {
                    Ok(letters) => letters,
                    Err(refusal) => return Ok(EngineReport::Refused(letters_refusal(refusal))),
                };
                let item = || ModelCheckItem::Clause {
                    clause: subject.node.clause(),
                    letters: &letters,
                };
                let model_subject = match subject.model_subject(&exec) {
                    Ok(subject) => subject,
                    Err(stop) => {
                        return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                            stop,
                        )));
                    }
                };
                let search = subject.limits.effective_model_check_search();
                // An inexact search may propose a counterexample that needs validation.
                let prepare_replay = evidence_mode.is_checked() || search.fingerprint.is_some();
                let claim = fsl_replay::node_occurrence(subject.node);
                let certificate_claim = prepare_replay.then_some(&claim);
                let certificate = if let Some(certificate_claim) = certificate_claim.as_ref() {
                    let mut certificate_subject =
                        match super::checked_model_subject(&model_subject, &exec) {
                            Ok(Some(subject)) => subject,
                            Ok(None) => {
                                return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)))
                            }
                            Err(stop) => {
                                return Ok(EngineReport::Refused(
                                    super::items::kernel_stop_refusal(stop),
                                ))
                            }
                        };
                    certificate_subject.binding.universe_selectors =
                        subject.binding.universe_selectors.clone();
                    Some(CertificateRequest {
                        temporal_clock_selections: &subject.selections,
                        subject: certificate_subject,
                        package_provision: Ok(None),
                        item: fsl_replay::CheckItem::Clause {
                            claim: certificate_claim,
                        },
                        smt_encoding: subject
                            .temporal
                            .as_ref()
                            .and_then(|temporal| temporal.smt_encoding)
                            .unwrap_or_default(),
                    })
                } else {
                    None
                };
                let report = settle_model_item(
                    index,
                    ModelItem {
                        clocks: subject.settlement_clocks(),
                        evidence_mode,
                        request: ModelCheckRequest {
                            native_execution_limits: subject.limits.engines.native_execution_limits(),
                            fingerprint: search.fingerprint,
                            spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
                            workers: 1,
                            temporal_clock_selections: &subject.selections,
                            subject: model_subject,
                            item: item(),
                            max_depth: subject.run.max_depth,
                            limits: subject
                                .temporal
                                .as_ref()
                                .map(|temporal| temporal.limits)
                                .unwrap_or(ModelCheckLimits {
                                    limits: subject.run.limits,
                                    identity: effective_identity_limits(
                                        subject.temporal.as_ref(),
                                        &subject.limits,
                                    ),
                                    ..ModelCheckLimits::default()
                                }),
                            reductions: subject
                                .temporal
                                .as_ref()
                                .map(|temporal| temporal.reductions.clone())
                                .unwrap_or_default(),
                            smt_encoding: subject
                                .temporal
                                .as_ref()
                                .and_then(|temporal| temporal.smt_encoding)
                                .unwrap_or_default(),
                            smt_run: Default::default(),
                        },
                        stutter_closure,
                        certificate,
                        engines: subject.limits.engines,
                        value: subject.limits.value,
                        replay: prepare_replay.then(|| {
                            subject.settlement_replay_data(
                                en1::BACKEND_ID,
                                exec.bounds(),
                                exec.builder(),
                            )
                        }),
                    },
                    engine,
                    output_owner,
                    cancel,
                    Some(Some(&claim)),
                    phases,
                )?;
                Ok(report.map_report(|report| match report {
                    EngineReport::Model(model) => {
                        let over = match model
                            .counterexample()
                            .or_else(|| model.finding())
                            .and_then(|found| found.over_binding.as_ref())
                        {
                            Some(instance) => match letters.instance_reference(instance, &exec) {
                                Ok(over) => over,
                                Err(stop) => {
                                    return EngineReport::Refused(
                                        super::items::kernel_stop_refusal(stop),
                                    );
                                }
                            },
                            None => None,
                        };
                        super::reference_output::clause(
                            &system,
                            model,
                            over,
                            None,
                            Some(&output_claim),
                            &exec,
                        )
                    }
                    other => other,
                }))
            },
        )
        .claimed(claim)
    }

    /// Replays `payload`, a counterexample of this clause, through
    /// `replay_model_trace` over the same source and subject binding:
    /// the replay `item` settles `refuted` by, run again for a caller that
    /// holds the record's counterexample.
    ///
    /// # Errors
    ///
    /// [`ReplayRefusal`] as `replay_model_trace` refuses it.
    #[implements("FR-128-AC-13")]
    #[implements("FR-128-AC-20")]
    #[implements("FR-255-AC-49", "FR-259-AC-6", "FR-259-AC-7")]
    pub fn replay_counterexample(
        &self,
        payload: &TemporalCounterexample,
        cancel: &filament_exact::Cancel,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        self.replay(payload, cancel, output_owner)
    }

    fn simulation(&self) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: self
                .input
                .clone()
                .with_session_limits(self.limits.evaluation),
            packages: self.binding.packages,
            snapshots: self.binding.snapshots,
            initial: self.binding.initial.clone(),
            universes: self.binding.universes.clone(),
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: self.limits.subject.normalization,
                observation: self.limits.subject.observation,
                expansion: ExpansionLimits {
                    max_candidates: self.run.max_candidates,
                },
                emit: self.limits.subject.emit,
            },
        }
    }

    pub(crate) fn model_subject(
        &self,
        exec: &EvalContext<'_>,
    ) -> Result<fsl_eval::model_subject::ModelSubject<'a>, filament_exact::Stop> {
        let proof_bounds = self
            .proof_bounds
            .iter()
            .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(fsl_eval::model_subject::ModelSubject {
            simulation: self.simulation(),
            proof_bounds,
        })
    }

    pub(crate) fn temporal_clock_selections(&self) -> &[fsl_package::TemporalClockSelection] {
        &self.selections
    }
    fn settlement_clocks(&self) -> fsl_replay::SettlementClockSelection {
        let record = self.package.checker_record();
        let facts = record.temporal_clause_facts_of(self.node);
        let region = record
            .checked()
            .occurrences()
            .resolve(self.node.identity(), self.node.claim())
            .and_then(|location| record.region(location));
        fsl_replay::SettlementClockSelection::Configured(
            self.selections
                .iter()
                .filter(|row| {
                    facts.is_some_and(|facts| facts.span() == row.declaration_span)
                        && region
                            .as_ref()
                            .is_some_and(|region| region.source() == &row.source)
                })
                .cloned()
                .collect(),
        )
    }

    fn settlement_replay_data(
        &self,
        backend: &str,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<fsl_replay::TraceReplayData<'a>, ReplayRefusal> {
        let name = clause_name(self.node, bounds, storage).map_err(clause_refusal)?;
        trace_replay_data(
            fsl_replay::TraceReplayRoute::Source {
                bytes: self.provision.wire_entries(),
                dependencies: crate::source_acquisition::dependency_wires(self.package),
                emission_selections: acquire_clock_selections(self.package, self.provision),
            },
            &self.binding,
            &self.limits,
            ReplayShape {
                target: RequestTargetWire::state_clause(name.clone()),
                members: ReplayTargetMembers::state_clause(name),
                node: self.node.identity().clone(),
                occurrence: OccurrenceKey::new(
                    self.node.identity().clone(),
                    self.node.claim().clone(),
                ),
                transcript: CLAUSE_TRANSCRIPT,
            },
            backend,
            None,
            None,
        )
    }

    /// Send a solver's candidate through the same original source replay and
    /// clause-owned witness projection as a native exploration counterexample.
    #[implements("FR-950-AC-6", "FR-128-AC-20")]
    pub(crate) fn settle_linked_counterexample(
        &self,
        certificate: &CertificateRequest<'_>,
        limits: &fsl_replay::ModelCheckLimits,
        candidate: Box<TemporalCounterexample>,
        (backend, method): (&str, fsl_replay::SmtMethod),
        output: &mut fsl_foundation::budget::OutputAdmission,
        exec: &mut EvalContext<'_>,
    ) -> Result<EngineReport, super::AnalyzeRefusal> {
        let replay = self.settlement_replay_data(backend, exec.bounds(), exec.builder());
        let request = fsl_replay::ModelSettlementRequest {
            certificate,
            limits,
            clocks: self.settlement_clocks(),
            reading: None,
            replay,
        };
        let outcome = fsl_replay::ModelCheckOutcome::Violated {
            counterexample: candidate,
            stats: fsl_replay::RunStats::default(),
        };
        let record = match fsl_replay::settle_model_check(outcome, request, output, exec) {
            Ok(record) => record,
            Err(error) => {
                return super::items::model_settlement_refusal(error).map(EngineReport::Refused)
            }
        };
        let mut record = match record.into_canonical() {
            Ok(record) => record,
            Err(error) => return Ok(EngineReport::Refused(Refusal::Identity(error))),
        };
        record.method = method.as_str().to_owned();
        let system = if record.counterexample().is_some() {
            match ModelSystem::new(self.simulation(), exec) {
                Ok(system) => Some(system),
                Err(refusal) => {
                    return Ok(EngineReport::Refused(super::items::admission(&refusal)))
                }
            }
        } else {
            None
        };
        let claim = OccurrenceKey::new(self.node.identity().clone(), self.node.claim().clone());
        Ok(super::items::clause_report(
            record,
            system.as_ref(),
            Some(self.node.clause()),
            Some(&claim),
            exec,
        ))
    }
    /// FR-128's replay of `payload` over the same source and subject.
    #[implements("FR-621-AC-31", "FR-128-AC-18")]
    #[implements("FR-128-AC-20")]
    #[implements("FR-255-AC-49", "FR-259-AC-6", "FR-259-AC-7")]
    fn replay(
        &self,
        payload: &TemporalCounterexample,
        cancel: &filament_exact::Cancel,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        poll_replay_cancel(cancel)?;
        let fault =
            |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
        let root = self.limits.route_root(cancel);
        let exec = root.exec();
        let name = clause_name(self.node, exec.bounds(), exec.builder()).map_err(clause_refusal)?;
        let identity = self.node.identity().clone();
        let inputs = ReplayInputs {
            cancel,
            reference_budget: replay_budget(&self.input),
            backend: en1::BACKEND_ID,
            package: self.package,
            binding: &self.binding,
            limits: &self.limits,
            provision: self.provision,
            max_candidates: self.run.max_candidates,
            timed: None,
            stutter_closure: selects_stutter_closure(self.temporal.as_ref()),
            invocation: None,
            source_observation: None,
        };
        let shape = ReplayShape {
            target: RequestTargetWire::state_clause(name.clone()),
            members: ReplayTargetMembers::state_clause(name),
            node: identity,
            occurrence: OccurrenceKey::new(self.node.identity().clone(), self.node.claim().clone()),
            transcript: CLAUSE_TRANSCRIPT,
        };
        let retained = if self.input.source_read.is_none() {
            retained_replay_envelope(&inputs, &shape, payload)?
        } else {
            None
        };
        let envelope = match retained {
            Some(envelope) => envelope,
            None if clause_has_reference_literal(self.package.checker_record(), self.node) => {
                replay_wire(&inputs, shape, payload)?.1
            }
            None => return replay_over(&inputs, shape, payload),
        };
        let root = self.limits.route_root(inputs.cancel);
        let mut exec = root.exec();
        let proof_bounds = self
            .proof_bounds
            .iter()
            .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|stop| replay_stop(stop, &exec))?;
        let subject = fsl_replay::checked_subject(&self.simulation(), proof_bounds)
            .ok_or_else(|| fault("checked-source-subject"))?;
        fsl_replay::replay_checked_source_model_trace(
            &subject,
            &envelope,
            inputs.stutter_closure,
            effective_identity_limits(self.temporal.as_ref(), &self.limits),
            &mut exec,
        )
    }
}

/// Whether the item selects `stutter_closure` (FSpec FR-368): the authority
/// for closure-stutter replay, read from the admitted item and never from a
/// counterexample.
pub(super) fn selects_stutter_closure(temporal: Option<&super::TemporalItem>) -> bool {
    temporal.is_some_and(|temporal| temporal.stutter_closure == Some(true))
}

fn clause_has_reference_literal(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    node: &CheckedTemporalClauseNode,
) -> bool {
    let contains = |root: filament_checked::CheckedNode<'_>| {
        let mut visited_functions = std::collections::BTreeSet::new();
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            if let filament_checked::NodeKind::Call { function, .. } = node.kind() {
                if visited_functions.insert(*function) {
                    if let Some(function) = graph.checked().functions().function_state(*function) {
                        pending.push(function.body());
                    }
                }
            }
            if matches!(
                node.kind(),
                filament_checked::NodeKind::ReferenceLiteral { .. }
            ) {
                return true;
            }
            pending.extend(node.children());
        }
        false
    };
    let conditions = node
        .conditions()
        .values()
        .any(|(body, _)| contains(body.root()));
    let aggregates = node.aggregates().values().any(|conditions| {
        let read = conditions.read();
        [read.value, read.filter, read.predicate]
            .into_iter()
            .flatten()
            .chain([read.threshold])
            .any(|(root, _)| contains(root))
    });
    conditions
        || aggregates
        || node.guard().is_some_and(|(body, _)| contains(body.root()))
        || node
            .captures()
            .iter()
            .any(|(body, _)| contains(body.root()))
}

/// What a replay of an EN-1 counterexample reads of the run: the checked
/// package, the subject binding, the shared limits, the source bytes and the
/// expansion ceiling.
pub(super) struct ReplayInputs<'r, 'a> {
    pub(super) cancel: &'r filament_exact::Cancel,
    pub(super) reference_budget: Option<ReferenceBudget>,
    pub(super) package: &'a CheckedPackage,
    pub(super) binding: &'r SubjectBinding<'a>,
    pub(super) limits: &'r AnalyzeLimits,
    pub(super) provision: &'r super::SourceProvision,
    pub(super) max_candidates: u64,
    /// FR-237: the timed reading the counterexample was found under.
    pub(super) timed: Option<fsl_replay::TimedReplay>,
    /// The item's selected `stutter_closure`: the authority for replaying a
    /// closure-stutter lasso (FSpec FR-364 "Closure stutter").
    pub(super) stutter_closure: bool,
    /// The engine whose run the counterexample came from, which the replay
    /// request and envelope name.
    pub(super) backend: &'static str,
    /// The explicit caller-selected invocation identity for function replay.
    pub(super) invocation: Option<&'r filament_semantic_value::value_path::InvocationDocumentRef>,
    /// The independently caller-selected source observation for function replay.
    pub(super) source_observation: Option<&'r fsl_semantics::model::observation::DocumentRef>,
}

/// Retain the caller's original resource handle without copying its ledger.
#[implements("FR-531-AC-69")]
pub(crate) fn replay_budget(input: &ModelCheckInput<'_>) -> Option<ReferenceBudget> {
    input
        .reference_budget()
        .map(|(budget, identity)| (std::sync::Arc::clone(budget), identity))
}

/// Stop the original invocation before constructing its replay inputs.
#[implements("FR-128-AC-20")]
pub(super) fn poll_replay_cancel(cancel: &filament_exact::Cancel) -> Result<(), ReplayRefusal> {
    if let Some(cause) = cancel.tripped() {
        return Err(ReplayRefusal::ValueMaterialization(
            filament_exact::Stop::Cancelled { cause },
        ));
    }
    if cancel.poll() {
        return Err(match cancel.tripped() {
            Some(cause) => {
                ReplayRefusal::ValueMaterialization(filament_exact::Stop::Cancelled { cause })
            }
            None => ReplayRefusal::Fault(InternalFault::new(
                "analyze",
                "cancellation-has-its-original-cause",
            )),
        });
    }
    Ok(())
}

/// How a counterexample names its item (FR-128 Inputs): the replay target,
/// the item's node and occurrence, and the witness transcript.
pub(crate) struct ReplayShape {
    pub(crate) target: RequestTargetWire,
    pub(crate) members: ReplayTargetMembers,
    pub(crate) node: filament_exact::NodeKey,
    pub(crate) occurrence: OccurrenceKey,
    pub(crate) transcript: &'static str,
}

/// Assemble transport metadata without executing replay or copying a candidate.
pub(crate) fn trace_replay_data<'a>(
    route: fsl_replay::TraceReplayRoute<'a>,
    binding: &SubjectBinding<'_>,
    limits: &AnalyzeLimits,
    shape: ReplayShape,
    backend: &str,
    invocation: Option<&filament_semantic_value::value_path::InvocationDocumentRef>,
    observation: Option<&fsl_semantics::model::observation::DocumentRef>,
) -> Result<fsl_replay::TraceReplayData<'a>, ReplayRefusal> {
    let witness = Witness::parse(shape.transcript)
        .map_err(|_| ReplayRefusal::Fault(InternalFault::new("analyze", "replay-transcript")))?;
    let mut excluded_documents = Vec::new();
    for (name, bytes) in binding.snapshots {
        if super::document::effect_decision::is_receipt(bytes)
            .map_err(super::document::effect_decision::ReceiptError::into_replay_error)?
        {
            excluded_documents.push(name.clone());
        }
    }
    let is_model = ModelSubjectTarget::from_occurrence(&shape.occurrence).is_some();
    let is_function = !is_model && shape.members.function.is_some();
    let identity = if is_model {
        let model = fsl_package::ModelIdentity::new(shape.node.package().to_owned());
        let ordinal = u32::try_from(shape.occurrence.origin().ordinal()).map_err(|_| {
            ReplayRefusal::Fault(InternalFault::new(
                "analyze",
                "model-subject-obligation-ordinal",
            ))
        })?;
        ObligationIdentity::new(shape.node.clone(), Some(model), ordinal)
    } else {
        ObligationIdentity::new(shape.node.clone(), None, 0)
    };
    Ok(fsl_replay::TraceReplayData {
        route,
        packet: WitnessPacket {
            obligation_identity: Some(identity),
            occurrence_key: Some(shape.occurrence),
            clause_node: Some(shape.node),
            replay_target: if is_model {
                Default::default()
            } else {
                shape.members
            },
            profile_selections: Some(Vec::new()),
            run_limits: Some(limits.value),
            declared_domains: Some(Vec::new()),
            backend: Some(backend.to_owned()),
            trace_position: Some(None),
            source: Some(if is_model {
                EnvelopeSource::ModelTrace
            } else {
                EnvelopeSource::Witness(witness)
            }),
            family_payload: Some(fsl_replay::NoPayload),
        },
        target: if is_model {
            RequestTargetWire::default()
        } else {
            shape.target
        },
        limits: limits.replay,
        stage_limits: limits.replay_stage_limits(),
        invocation: is_function.then(|| invocation.cloned()).flatten(),
        observation: if is_function {
            observation.map(
                |source| filament_semantic_value::value_path::ObservationIdentity {
                    authority: source.authority.clone(),
                    identity: source.identity.clone(),
                },
            )
        } else {
            None
        },
        excluded_documents,
        terminals: None,
    })
}

/// Preserve the source acquisition as data for settlement's independent replay.
pub(crate) fn source_replay_data<'a>(
    inputs: &ReplayInputs<'_, '_>,
    shape: ReplayShape,
) -> Result<fsl_replay::TraceReplayData<'a>, ReplayRefusal> {
    trace_replay_data(
        fsl_replay::TraceReplayRoute::Source {
            bytes: inputs.provision.wire_entries(),
            dependencies: crate::source_acquisition::dependency_wires(inputs.package),
            emission_selections: acquire_clock_selections(inputs.package, inputs.provision),
        },
        inputs.binding,
        inputs.limits,
        shape,
        inputs.backend,
        inputs.invocation,
        inputs.source_observation,
    )
}

/// FR-128's replay of `payload` over the same source and subject, for the
/// item `shape` names.
#[implements("FR-128-AC-13")]
#[implements("FR-128-AC-20", "FR-071-AC-34")]
pub(super) fn replay_over(
    inputs: &ReplayInputs<'_, '_>,
    shape: ReplayShape,
    payload: &TemporalCounterexample,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    poll_replay_cancel(inputs.cancel)?;
    if shape.members.function.is_some()
        && ModelSubjectTarget::from_occurrence(&shape.occurrence).is_some()
    {
        let fault =
            |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
        let emission = crate::provider::emit_selected(
            inputs.package,
            &clock_selections(inputs.package, inputs.provision),
            inputs.limits.subject.emit,
        )
        .map_err(|_| fault("package-emission"))?;
        let package = read_package(emission.package().bytes(), inputs.limits)?;
        let (wire, target, envelope, _documents_storage) = request_and_envelope_model_subject(
            WireParts {
                package,
                dependencies: crate::source_acquisition::dependency_wires(inputs.package),
                binding: inputs.binding,
                limits: inputs.limits,
                byte_provision: inputs.provision.wire_entries(),
                backend: inputs.backend,
                invocation: inputs.invocation,
                source_observation: inputs.source_observation,
                cancel: inputs.cancel,
            },
            &shape.occurrence,
            payload,
        )?;
        return replay_model_subject(
            wire,
            inputs.binding.packages,
            fsl_replay::ModelSubjectReplayEvidence {
                target,
                subject: &ModelTraceSubject {
                    timed: inputs.timed.clone(),
                    initial: inputs.binding.initial.clone(),
                    universes: inputs.binding.universes.clone(),
                    expansion: ExpansionLimits {
                        max_candidates: inputs.max_candidates,
                    },
                    stutter_closure: inputs.stutter_closure,
                },
                envelope: &envelope,
            },
            inputs.reference_budget.clone(),
            inputs.limits.replay,
            inputs.cancel,
        );
    }
    let (wire, envelope, _documents_storage) = replay_wire(inputs, shape, payload)?;
    replay_model_trace_with_temporal_selections(
        wire,
        inputs.binding.packages,
        fsl_replay::ModelTraceEvidence {
            subject: &ModelTraceSubject {
                timed: inputs.timed.clone(),
                initial: inputs.binding.initial.clone(),
                universes: inputs.binding.universes.clone(),
                expansion: ExpansionLimits {
                    max_candidates: inputs.max_candidates,
                },
                stutter_closure: inputs.stutter_closure,
            },
            envelope: &envelope,
        },
        inputs.reference_budget.clone(),
        &clock_selections(inputs.package, inputs.provision),
        inputs.limits.replay,
        inputs.cancel,
    )
}

/// The refusal of a witness envelope the replay could not reconstruct: the
/// run's `replay.input_bytes` bound is the replay refusal of that item, any
/// other failure the internal fault `fallback`.
fn envelope_refusal(error: fsl_replay::WitnessRefusal, fallback: ReplayRefusal) -> ReplayRefusal {
    match error {
        fsl_replay::WitnessRefusal::BoundExceeded(bound) => {
            ReplayRefusal::Request(fsl_replay::ReplayRequestRefusal::BoundExceeded(bound))
        }
        _ => fallback,
    }
}

/// The replay's read of the package `bytes` under the run's
/// `replay.input_bytes` (FR-940-AC-22): bytes over the bound refuse as the
/// replay request's `stage_limit_exceeded`/`input-bytes-exceeded`, which
/// settles the item `inconclusive` `replay_refused`. A read that fails otherwise is the
/// replay refusal of that item alone: `resource_exhausted` for an allocation
/// it cannot make, `invalid_package` for bytes that are no package document.
pub(crate) fn read_package(
    bytes: &[u8],
    limits: &AnalyzeLimits,
) -> Result<ReplayPackage, ReplayRefusal> {
    let bound = limits.replay.input_bytes;
    let actual = bytes.len() as u128;
    if actual > u128::from(bound) {
        return Err(ReplayRefusal::Request(
            fsl_replay::ReplayRequestRefusal::BoundExceeded(fsl_replay::BoundExceeded {
                bound,
                actual,
            }),
        ));
    }
    ReplayPackage::read(bytes, bound).map_err(|error| {
        ReplayRefusal::PackageRead(match error {
            filament_canonical::ReadError::Allocation { .. } => PackageReadRefusal::Allocation,
            _ => PackageReadRefusal::Malformed,
        })
    })
}

/// The clock selections of the declarations of `package` over a model
/// subject, which the model's binding and the declaration's profile derive
/// (FR-640): every S4 emit of the source route reads them, as the compile
/// does, so an event-position clause is emitted with its clock. A declaration
/// whose traces need different configurations derives none, and its emit
/// then refuses as it names.
pub(super) fn model_selections(
    package: &CheckedPackage,
) -> Vec<fsl_package::TemporalClockSelection> {
    fsl_replay::spine::request_model_selections(package).unwrap_or_default()
}

/// Select the generated model-root occurrence for an internal model-derived replay.
#[implements("FR-071-AC-34")]
///
/// # Errors
///
/// The kernel stop that ended forming the model root's key or occurrence.
pub(crate) fn selected_model_subject_occurrence(
    input: &ModelCheckInput<'_>,
    package: &str,
    exec: &EvalContext<'_>,
) -> Result<Option<OccurrenceKey>, filament_exact::Stop> {
    let Some(selection) = input
        .model_selections
        .iter()
        .find(|selection| selection.identity == package)
    else {
        return Ok(None);
    };
    let root = fsl_semantics::check::model_root_key(selection, exec.bounds(), exec.builder())?;
    OccurrenceKey::generated(root, exec.bounds(), exec.builder()).map(Some)
}

/// The replay refusal of a kernel `stop` met while preparing a replay: its
/// portable record, or the native construction failure a stop that is no
/// bound stop is.
pub(super) fn replay_stop(
    stop: impl Into<fsl_eval::simulation::ExpansionFailure>,
    _exec: &EvalContext<'_>,
) -> ReplayRefusal {
    match stop.into() {
        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
            ReplayRefusal::Stopped(Box::new(record))
        }
        failure => ReplayRefusal::NativeExpansion(failure),
    }
}

/// The emission refusal a replay met, if any.
pub(super) type UnavailableEmission =
    std::cell::RefCell<Option<Box<fsl_package_base::EmitRefusal>>>;

/// The replay's fault for an emission the emitter refused. A refusal that
/// is an emit limit (`stage_limit_exceeded`) or a missing temporal
/// clock selection is kept in `unavailable`: the item then settles the FR-621
/// unavailable-graph disposition with that original refusal. Any other
/// refusal is the replay's fault.
#[implements("FR-255-AC-1")]
#[implements("FR-621-AC-31")]
pub(super) fn emission_fault(
    refusal: fsl_package_base::EmitRefusal,
    unavailable: &UnavailableEmission,
) -> ReplayRefusal {
    use fsl_package_base::EmitRefusal;
    if refusal.code() == fsl_foundation::Code::StageLimitExceeded
        || matches!(
            refusal,
            EmitRefusal::MissingTemporalClockSelection { .. } | EmitRefusal::ClockSelection(_)
        )
    {
        unavailable.replace(Some(Box::new(refusal)));
    }
    ReplayRefusal::Fault(InternalFault::new("analyze", "package-emission"))
}

/// `provision` when its root emission is complete; otherwise the replay's
/// fault, keeping the emitter's typed refusal as [`emission_fault`] does.
#[implements("FR-255-AC-1")]
#[implements("FR-621-AC-31")]
pub(super) fn complete_provision(
    provision: Result<fsl_package_base::PackageProvision, fsl_package::ImportViewRefusal>,
    unavailable: &UnavailableEmission,
) -> Result<fsl_package_base::PackageProvision, ReplayRefusal> {
    use fsl_package_base::AnalysisEmission;
    let refusal = match provision {
        Ok(provision) if matches!(provision.emission, AnalysisEmission::Complete(_)) => {
            return Ok(provision)
        }
        Ok(provision) => match provision.emission {
            AnalysisEmission::GraphOnly { refusal, .. } | AnalysisEmission::Refused(refusal) => {
                Some(refusal)
            }
            AnalysisEmission::Complete(_) => None,
        },
        Err(fsl_package::ImportViewRefusal::RootEmission { refusal }) => Some(*refusal),
        Err(fsl_package::ImportViewRefusal::Emission { refusal, .. }) => refusal.map(|r| *r),
        Err(_) => None,
    };
    Err(refusal.map_or_else(
        || ReplayRefusal::Fault(InternalFault::new("analyze", "package-emission")),
        |refusal| emission_fault(refusal, unavailable),
    ))
}

/// Legacy emission acquisition for callers outside the settlement boundary.
pub(crate) fn clock_selections(
    package: &CheckedPackage,
    provision: &super::SourceProvision,
) -> Vec<fsl_package::TemporalClockSelection> {
    let mut selections = provision.temporal_selections().to_vec();
    for derived in model_selections(package) {
        if !selections.iter().any(|held| {
            let (_, _, held_source, held_span, held_trace) =
                fsl_package_base::internal::temporal_clock_selection_fields(held);
            let (_, _, derived_source, derived_span, derived_trace) =
                fsl_package_base::internal::temporal_clock_selection_fields(&derived);
            held_source == derived_source
                && held_span == derived_span
                && held_trace == derived_trace
        }) {
            selections.push(derived);
        }
    }
    selections
}

/// FR-128's replay request and witness envelope for `payload`, the
/// counterexample of the item `shape` names.
pub(super) fn replay_wire<'p, T: fsl_eval::simulation::SubjectTransition>(
    inputs: &ReplayInputs<'_, '_>,
    shape: ReplayShape,
    payload: &'p TemporalCounterexample<T>,
) -> Result<
    (
        ReplayRequestWire,
        WitnessEnvelope<&'p TemporalCounterexample<T>>,
        filament_exact::StorageLease,
    ),
    ReplayRefusal,
> {
    let emission = crate::provider::emit_selected(
        inputs.package,
        &clock_selections(inputs.package, inputs.provision),
        inputs.limits.subject.emit,
    )
    .map_err(|_| ReplayRefusal::Fault(InternalFault::new("analyze", "package-emission")))?;
    replay_wire_over(inputs, &emission, shape, payload)
}

/// [`replay_wire`] over an `emission` the caller already made, so a caller
/// that keeps the emitter's typed refusal makes the emission itself.
pub(super) fn replay_wire_over<'p, T: fsl_eval::simulation::SubjectTransition>(
    inputs: &ReplayInputs<'_, '_>,
    emission: &fsl_package_base::Emission,
    shape: ReplayShape,
    payload: &'p TemporalCounterexample<T>,
) -> Result<
    (
        ReplayRequestWire,
        WitnessEnvelope<&'p TemporalCounterexample<T>>,
        filament_exact::StorageLease,
    ),
    ReplayRefusal,
> {
    let package = read_package(emission.package().bytes(), inputs.limits)?;
    request_and_envelope(
        WireParts {
            package,
            dependencies: crate::source_acquisition::dependency_wires(inputs.package),
            binding: inputs.binding,
            limits: inputs.limits,
            byte_provision: inputs.provision.wire_entries(),
            backend: inputs.backend,
            invocation: inputs.invocation,
            source_observation: inputs.source_observation,
            cancel: inputs.cancel,
        },
        shape,
        payload,
    )
}

/// What a replay request is written over besides its item: the package, its
/// dependency entries, the subject, the shared limits, the byte provision
/// and the backend.
pub(crate) struct WireParts<'r, 'a> {
    pub(crate) package: ReplayPackage,
    pub(crate) dependencies: Vec<fsl_replay::DependencyEntryWire>,
    pub(crate) binding: &'r SubjectBinding<'a>,
    pub(crate) limits: &'r AnalyzeLimits,
    pub(crate) byte_provision: Vec<(String, String, Vec<u8>)>,
    pub(crate) backend: &'static str,
    pub(crate) invocation: Option<&'r filament_semantic_value::value_path::InvocationDocumentRef>,
    pub(crate) source_observation: Option<&'r fsl_semantics::model::observation::DocumentRef>,
    pub(crate) cancel: &'r filament_exact::Cancel,
}

/// FR-128's replay request over `package` and the witness envelope of
/// `payload`, the counterexample of the item `shape` names, with the
/// subject's documents and `byte_provision`: the source entries on the
/// source route, none on the package route (FR-850).
#[implements(
    "FR-621-AC-31",
    "FR-128-AC-18",
    "FR-620-AC-17",
    "FR-620-AC-22",
    "FSpec-FR-323-AC-50",
    "FSpec-FR-207-AC-13",
    "FR-071-AC-33"
)]
pub(crate) fn request_and_envelope<'p, T: fsl_eval::simulation::SubjectTransition>(
    parts: WireParts<'_, '_>,
    shape: ReplayShape,
    payload: &'p TemporalCounterexample<T>,
) -> Result<
    (
        ReplayRequestWire,
        WitnessEnvelope<&'p TemporalCounterexample<T>>,
        filament_exact::StorageLease,
    ),
    ReplayRefusal,
> {
    let WireParts {
        package,
        dependencies,
        binding,
        limits,
        byte_provision,
        backend,
        invocation,
        source_observation,
        cancel,
    } = parts;
    let root = limits.route_root(cancel);
    let exec = root.exec();
    let (documents, documents_storage) = super::replay_documents(binding, &exec)?;
    let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
    let transcript = || Witness::parse(shape.transcript).map_err(|_| fault("transcript"));
    let wire = ReplayRequestWire {
        certificate: None,
        package,
        profile_selections: Vec::new(),
        dependencies,
        replay_target: shape.target.clone(),
        source: ReplaySource::Witness(transcript()?).into(),
        invocation: shape
            .members
            .function
            .is_some()
            .then(|| invocation.cloned())
            .flatten(),
        observation: shape
            .members
            .function
            .as_ref()
            .and(source_observation)
            .map(
                |source| filament_semantic_value::value_path::ObservationIdentity {
                    authority: source.authority.clone(),
                    identity: source.identity.clone(),
                },
            ),
        source_invocation: shape
            .members
            .function
            .is_some()
            .then(|| invocation.cloned())
            .flatten(),
        obligation_identity: ObligationIdentity::new(shape.node.clone(), None, 0),
        backend: backend.to_owned(),
        state_environment: StateEnvironment::new(Vec::new()),
        value_limits: limits.value,
        stage_limits: limits.replay_stage_limits(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision,
        documents,
    };
    let envelope = replay_envelope(&shape, payload, limits, backend, &exec)?;
    Ok((wire, envelope, documents_storage))
}

/// FR-071-AC-34: construct the in-process request and envelope for a
/// model-derived item, preserving its model-owned obligation identity and
/// occurrence without creating an FR-323 target or invocation.
#[implements("FR-071-AC-34", "FR-128-AC-19")]
pub(crate) fn request_and_envelope_model_subject<'p, T: fsl_eval::simulation::SubjectTransition>(
    parts: WireParts<'_, '_>,
    occurrence: &OccurrenceKey,
    payload: &'p TemporalCounterexample<T>,
) -> Result<
    (
        ReplayRequestWire,
        ModelSubjectTarget,
        WitnessEnvelope<&'p TemporalCounterexample<T>>,
        filament_exact::StorageLease,
    ),
    ReplayRefusal,
> {
    let WireParts {
        package,
        dependencies,
        binding,
        limits,
        byte_provision,
        backend,
        invocation: _,
        source_observation: _,
        cancel,
    } = parts;
    let root = limits.route_root(cancel);
    let exec = root.exec();
    let (documents, documents_storage) = super::replay_documents(binding, &exec)?;
    let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
    let target = ModelSubjectTarget::from_occurrence(occurrence)
        .ok_or_else(|| fault("model-subject-occurrence"))?;
    let model = fsl_package::ModelIdentity::new(occurrence.node().package().to_owned());
    let ordinal = u32::try_from(occurrence.origin().ordinal())
        .map_err(|_| fault("model-subject-obligation-ordinal"))?;
    let identity = ObligationIdentity::new(occurrence.node().clone(), Some(model), ordinal);
    let wire = ReplayRequestWire {
        certificate: None,
        package,
        profile_selections: Vec::new(),
        dependencies,
        replay_target: RequestTargetWire::default(),
        source: ReplaySource::ModelTrace.into(),
        invocation: None,
        observation: None,
        source_invocation: None,
        obligation_identity: identity.clone(),
        backend: backend.to_owned(),
        state_environment: StateEnvironment::new(Vec::new()),
        value_limits: limits.value,
        stage_limits: limits.replay_stage_limits(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision,
        documents,
    };
    let envelope = WitnessEnvelope::reconstruct_model_subject(
        WitnessPacket {
            obligation_identity: Some(identity),
            occurrence_key: Some(occurrence.clone()),
            clause_node: Some(occurrence.node().clone()),
            replay_target: ReplayTargetMembers::default(),
            profile_selections: Some(Vec::new()),
            run_limits: Some(limits.value),
            declared_domains: Some(Vec::new()),
            backend: Some(backend.to_owned()),
            trace_position: Some(None),
            source: Some(EnvelopeSource::ModelTrace),
            family_payload: Some(payload),
        },
        limits.replay,
        target.clone(),
        exec.bounds(),
        exec.builder(),
    )
    .map_err(|error| envelope_refusal(error, fault("model-subject-envelope")))?;
    Ok((wire, target, envelope, documents_storage))
}

/// The same bounded envelope for byte-request and retained source replay.
#[implements("FR-621-AC-31", "FR-128-AC-18")]
fn replay_envelope<'p, T: fsl_eval::simulation::SubjectTransition>(
    shape: &ReplayShape,
    payload: &'p TemporalCounterexample<T>,
    limits: &AnalyzeLimits,
    backend: &'static str,
    exec: &EvalContext<'_>,
) -> Result<WitnessEnvelope<&'p TemporalCounterexample<T>>, ReplayRefusal> {
    let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
    let transcript = || Witness::parse(shape.transcript).map_err(|_| fault("transcript"));
    let envelope = WitnessEnvelope::reconstruct(
        WitnessPacket {
            obligation_identity: Some(ObligationIdentity::new(shape.node.clone(), None, 0)),
            occurrence_key: Some(shape.occurrence.clone()),
            clause_node: Some(shape.node.clone()),
            replay_target: shape.members.clone(),
            profile_selections: Some(Vec::new()),
            run_limits: Some(limits.value),
            declared_domains: Some(Vec::new()),
            backend: Some(backend.to_owned()),
            trace_position: Some(None),
            source: Some(EnvelopeSource::Witness(transcript()?)),
            family_payload: Some(payload),
        },
        limits.replay,
        exec.bounds(),
        exec.builder(),
    )
    .map_err(|error| envelope_refusal(error, fault("envelope")))?;
    Ok(envelope)
}

/// A complete retained declaration can replay from its immutable source;
/// it supplies no package bytes or admitted evaluation facts.
#[implements("FR-621-AC-31", "FR-128-AC-18")]
fn retained_replay_envelope<'p>(
    inputs: &ReplayInputs<'_, '_>,
    shape: &ReplayShape,
    payload: &'p TemporalCounterexample,
) -> Result<Option<WitnessEnvelope<&'p TemporalCounterexample>>, ReplayRefusal> {
    let fsl_package::AnalysisEmission::GraphOnly { graph, .. } =
        crate::provider::emit_selected_for_analysis(
            inputs.package,
            &clock_selections(inputs.package, inputs.provision),
            inputs.limits.subject.emit,
            inputs.cancel,
        )
    else {
        return Ok(None);
    };
    match graph.identity(
        fsl_package::EmissionIdentityKind::Temporal,
        &shape.occurrence,
    ) {
        Ok(Some(_)) => {
            let root = inputs.limits.route_root(inputs.cancel);
            let exec = root.exec();
            replay_envelope(shape, payload, inputs.limits, inputs.backend, &exec).map(Some)
        }
        Ok(None) | Err(_) => Ok(None),
    }
}

/// The `state_clause` target of a temporal clause: its declared name.
pub(super) fn clause_name(
    node: &CheckedTemporalClauseNode,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<QualifiedName, ClauseItemRefusal> {
    let segment = Identifier::construct(node.clause().name().to_owned(), bounds, storage).map_err(
        |stop| match stop {
            filament_exact::Stop::Semantic(filament_exact::SemanticStop::InvalidIdentifier) => {
                ClauseItemRefusal::UnnamedClause
            }
            stop => ClauseItemRefusal::Stopped(stop),
        },
    )?;
    QualifiedName::new(vec![segment]).map_err(|_| ClauseItemRefusal::UnnamedClause)
}

fn clause_refusal(refusal: ClauseItemRefusal) -> ReplayRefusal {
    match refusal {
        ClauseItemRefusal::Stopped(stop) => ReplayRefusal::ValueMaterialization(stop),
        ClauseItemRefusal::Native(fsl_eval::simulation::ExpansionFailure::Stopped(record)) => {
            ReplayRefusal::Stopped(Box::new(record))
        }
        ClauseItemRefusal::Native(failure) => ReplayRefusal::NativeExpansion(failure),
        _ => ReplayRefusal::Fault(InternalFault::new("analyze", "clause-name")),
    }
}

/// FR-850, FR-940: the inputs of one authored-clause item on the package
/// route. The clause is its package form, read from the `BarePackage` by its
/// node key ([`fsl_eval::simulation::model::PackageModelInput::temporal_clause`]),
/// the model system is built from the package route's model-check input,
/// and a counterexample replays from the package bytes and the handoff
/// supply ([`fsl_replay::replay_model_trace_from_package`]), never from a
/// source provision.
pub struct PackageClauseSubject<'a> {
    input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    source_clause: filament_checked::model::temporal::CheckedTemporalClause,
    facts: fsl_semantics::source::TemporalClauseFacts,
    key: filament_exact::NodeKey,
    occurrence: OccurrenceKey,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    run: ClauseExplorationLimits,
    proof_bounds: std::sync::Arc<Vec<fsl_foundation::bound::ProofBound>>,
    temporal: Option<super::TemporalItem>,
    package_bytes: &'a [u8],
    supply: fsl_replay::HandoffSupply<'a>,
    invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
}

impl<'a> PackageClauseSubject<'a> {
    /// The subject of the clause declared at the `claim` occurrence `claim`
    /// (its node key and occurrence) over `package`,
    /// the package route's model-check input, whose admitted bytes are
    /// `package_bytes` and whose handoff supply is `supply`.
    ///
    /// # Errors
    ///
    /// [`ClauseItemRefusal::Pending`] when the clause carries a fact its
    /// package form does not read yet, naming the fact and its node;
    /// [`ClauseItemRefusal::UnknownClause`] when the package holds no such
    /// clause; [`ClauseItemRefusal::UnnamedClause`] when its name is no
    /// identifier.
    pub fn new(
        package: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
        package_bytes: &'a [u8],
        supply: fsl_replay::HandoffSupply<'a>,
        binding: SubjectBinding<'a>,
        limits: AnalyzeLimits,
        claim: &OccurrenceKey,
        run: ClauseExplorationLimits,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ClauseItemRefusal> {
        Self::new_with_invocation(
            super::PackageItemInputs {
                input: package,
                package_bytes,
                supply,
                binding,
                limits,
                invocation: None,
                source_observation: None,
            },
            claim,
            run,
            bounds,
            storage,
        )
    }

    /// The package clause subject with the run's caller-selected invocation
    /// identity for a function-target protocol replay.
    #[implements("FR-620-AC-17")]
    #[implements("FR-1039-AC-20")]
    pub fn new_with_invocation(
        inputs: super::PackageItemInputs<'a>,
        claim: &OccurrenceKey,
        run: ClauseExplorationLimits,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ClauseItemRefusal> {
        let super::PackageItemInputs {
            input: package,
            package_bytes,
            supply,
            binding,
            limits,
            invocation,
            source_observation,
        } = inputs;
        let key = claim.node();
        let input = package.input();
        input
            .admitted_package()
            .ok_or(ClauseItemRefusal::UnknownClause)?;
        let positions = filament_semantic_value::checking::CheckingLimits::default().nodes();
        let (source_clause, facts) = if run.max_depth.is_some() {
            package.temporal_run_clause_with_source(claim, positions, bounds, storage)
        } else {
            package.temporal_clause_with_source(claim, positions, bounds, storage)
        }
        .map_err(ClauseItemRefusal::from)?;
        let identity = fsl_replay::ClauseIdentity::of_admitted(
            package.package(),
            &source_clause,
            bounds,
            storage,
        )
        .map_err(|_| ClauseItemRefusal::UnknownClause)?;
        named(source_clause.name(), bounds, storage)?;
        Ok(Self {
            input,
            source_clause,
            facts,
            key: key.clone(),
            occurrence: identity.occurrence().clone(),
            binding,
            limits,
            run,
            proof_bounds: std::sync::Arc::new(Vec::new()),
            temporal: None,
            package_bytes,
            supply,
            invocation,
            source_observation,
        })
    }

    /// The package form of the clause the item checks.
    pub fn clause(&self) -> &filament_checked::model::temporal::CheckedTemporalClause {
        &self.source_clause
    }

    /// The FSL-only facts the checker keeps beside the clause.
    pub(crate) fn facts(&self) -> &fsl_semantics::source::TemporalClauseFacts {
        &self.facts
    }

    /// The clause's claim occurrence, read from its `temporal_clause_names`
    /// row.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// The subject with the request item's settings `temporal` and its
    /// explicit proof bounds, which the item runs under as
    /// [`ClauseSubject`]'s configured item does.
    pub fn configured(mut self, mut temporal: super::TemporalItem) -> Self {
        self.proof_bounds = std::sync::Arc::new(std::mem::take(&mut temporal.proof_bounds));
        self.temporal = Some(temporal);
        self
    }

    /// Run this authored clause over its package protocol form when the
    /// request's subject selects a protocol.
    pub(super) fn protocol_item(
        self,
        index: RequestIndex,
        protocol: ProtocolBinding,
        evidence_mode: fsl_foundation::evidence::EvidenceMode,
    ) -> AnalyzeItem<'a> {
        PackageProtocolWork {
            input: self.input,
            clause: Some(self.source_clause),
            key: self.key,
            occurrence: self.occurrence,
            binding: self.binding,
            limits: self.limits,
            form: PackageProtocolForm::Owned(self.temporal.unwrap_or_default()),
            package_bytes: self.package_bytes,
            supply: self.supply,
            protocol,
            evidence_mode,
            invocation: self.invocation,
            source_observation: self.source_observation,
        }
        .item(index)
    }

    /// The native EN-6 item over the package clause and its admitted model time.
    #[implements("FR-632-AC-1", "FR-940-AC-6", "FR-850-AC-2")]
    pub(super) fn zone_item(
        self,
        index: RequestIndex,
        evidence_mode: fsl_foundation::evidence::EvidenceMode,
    ) -> AnalyzeItem<'a> {
        use super::items::{settle_zone_item_with_claim, TimedEvidence, TimedItem};
        use super::timed_item::{certificate_limits, subject_refusal, zone_bounds, zone_limits};
        use crate::zone_check::{manifest as en6, ZoneCheckItem, ZoneCheckRequest};
        use fsl_eval::simulation::model::{TimedSystem, DEFAULT_MAX_CLOCKS};
        use fsl_route::deadlock::{ItemObligation, ObligationKind};
        use fsl_route::reductions::ObligationReductions;

        let claim = self.occurrence.clone();
        let request_index = index;
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            CLAUSE_FAMILY,
            Mode::Bounded,
            en6::BACKEND_ID,
            move |cancel, _engine, request_claim, _diagnostic, output_owner| {
                let subject = &self;
                let root = subject.limits.route_root(cancel);
                let mut exec = root.exec();
                let Some(binding) = subject.facts.time_binding() else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                };
                let form = match subject
                    .temporal
                    .as_ref()
                    .map(|temporal| temporal.checked_copy(exec.bounds(), exec.builder()))
                    .transpose()
                {
                    Ok(form) => form.unwrap_or_default(),
                    Err(stop) => {
                        return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                            stop,
                        )))
                    }
                };
                let simulation = subject.simulation();
                let system = match owned_model(
                    simulation.clone(),
                    Some(&form),
                    &subject.limits,
                    &mut exec,
                ) {
                    Ok(system) => match system.with_proof_bounds(
                        &subject.proof_bounds,
                        exec.bounds(),
                        exec.builder(),
                    ) {
                        Ok(system) => system,
                        Err(stop) => {
                            return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                                stop,
                            )));
                        }
                    },
                    Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                };
                let max_clocks = form.max_clocks.unwrap_or(DEFAULT_MAX_CLOCKS);
                let timed =
                    match TimedSystem::with_max_clocks(&system, binding.model(), max_clocks, &exec)
                    {
                        Ok(timed) => timed,
                        Err(refusal) => {
                            return Ok(EngineReport::Refused(subject_refusal(&refusal)))
                        }
                    };
                let letters = match system.package_clause_letters_for_use_with_identity(
                    &subject.source_clause,
                    &subject.occurrence,
                    system.identity_limits(),
                    &exec,
                ) {
                    Ok(letters) => letters,
                    Err(refusal) => return Ok(EngineReport::Refused(letters_refusal(refusal))),
                };
                let bounds = zone_bounds(&form, subject.limits.engines);
                let evidence = if evidence_mode.is_checked() {
                    let Some(certificate_subject) =
                        fsl_replay::checked_subject(&simulation, Vec::new())
                    else {
                        return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                    };
                    Some(TimedEvidence {
                        certificate: fsl_replay::ZoneCertificateRequest {
                            identity: system.identity_limits(),
                            subject: certificate_subject,
                            package_provision: Ok(None),
                            model: binding.model(),
                            max_clocks,
                            item: fsl_replay::CertifiedItem::Clause {
                                claim: subject.occurrence.clone(),
                            },
                        },
                        certificate_limits: certificate_limits(&bounds),
                        replay: subject.settlement_replay_data(
                            subject.replay_timing(),
                            exec.bounds(),
                            exec.builder(),
                        ),
                    })
                } else {
                    None
                };
                let report = settle_zone_item_with_claim(
                    request_index,
                    TimedItem {
                        value: subject.limits.value,
                        exploration: ExplorationLimits::default(),
                        request: ZoneCheckRequest {
                            subject: &timed,
                            item: ZoneCheckItem::Clause {
                                clause: &subject.source_clause,
                                letters: &letters,
                            },
                            obligation: ItemObligation {
                                subject: serde_json::Value::Null,
                                kind: ObligationKind::Authored(subject.occurrence.clone()),
                                reductions: ObligationReductions::default(),
                            },
                            limits: zone_limits(&bounds),
                            reductions: &form.reductions,
                        },
                        evidence,
                    },
                    output_owner,
                    cancel,
                    request_claim,
                )?;
                Ok(match letters.take_use_failure() {
                    Some(failure) => {
                        super::reference_output::consuming_use(report, failure, &subject.occurrence)
                    }
                    None => report,
                })
            },
        )
        .claimed(claim)
    }

    /// The `temporal-satisfaction` item that runs the package-form clause
    /// on EN-1 and settles it as [`ClauseSubject::item`] settles the source
    /// form, replaying a counterexample from the package bytes.
    #[implements("FR-1051-AC-4")]
    #[implements("FR-255-AC-49", "FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-621-AC-37")]
    #[implements("FR-1030-AC-13")]
    pub fn item(self, index: RequestIndex) -> AnalyzeItem<'a> {
        self.item_with_evidence_mode(index, fsl_foundation::evidence::EvidenceMode::Off)
    }

    pub(crate) fn item_with_evidence_mode(
        self,
        index: RequestIndex,
        evidence_mode: fsl_foundation::evidence::EvidenceMode,
    ) -> AnalyzeItem<'a> {
        let claim = self.occurrence.clone();
        let output_claim = claim.clone();
        AnalyzeItem::new_with_observed_work(
            index,
            Capability::TemporalSatisfaction,
            CLAUSE_FAMILY,
            Mode::Bounded,
            en1::BACKEND_ID,
            move |cancel, engine, _claim, _diagnostic, output_owner, phases| {
                let subject = &self;
                let stutter_closure = selects_stutter_closure(subject.temporal.as_ref());
                if let Some(temporal) = &subject.temporal {
                    if temporal.item_kind != fsl_route::request::ItemKind::Formula
                        || temporal.abstract_subject.is_some()
                        || (stutter_closure
                            && subject.source_clause.property_form()
                                != Some(PropertyForm::Liveness))
                        || temporal.fairness != subject.source_clause.fairness()
                    {
                        return Ok(EngineReport::Refused(Refusal::Unsupported(
                            super::items::NOT_YET,
                        )));
                    }
                }
                let root = subject.limits.route_root(cancel);
                let mut exec = root.exec();
                let system = match owned_model(
                    subject.simulation(),
                    subject.temporal.as_ref(),
                    &subject.limits,
                    &mut exec,
                ) {
                    Ok(system) => match system.with_proof_bounds(
                        &subject.proof_bounds,
                        exec.bounds(),
                        exec.builder(),
                    ) {
                        Ok(system) => system,
                        Err(stop) => {
                            return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                                stop,
                            )));
                        }
                    },
                    Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                };
                let letters = match system.package_clause_letters_for_use_with_identity(
                    &subject.source_clause,
                    &subject.occurrence,
                    system.identity_limits(),
                    &exec,
                ) {
                    Ok(letters) => letters,
                    Err(refusal) => return Ok(EngineReport::Refused(letters_refusal(refusal))),
                };
                let item = || ModelCheckItem::Clause {
                    clause: &subject.source_clause,
                    letters: &letters,
                };
                let model_subject = match subject.model_subject(&exec) {
                    Ok(subject) => subject,
                    Err(stop) => {
                        return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                            stop,
                        )));
                    }
                };
                let search = subject.limits.effective_model_check_search();
                let prepare_replay = evidence_mode.is_checked() || search.fingerprint.is_some();
                let certificate = if prepare_replay {
                    let mut certificate_subject =
                        match super::checked_model_subject(&model_subject, &exec) {
                            Ok(Some(subject)) => subject,
                            Ok(None) => {
                                return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)))
                            }
                            Err(stop) => {
                                return Ok(EngineReport::Refused(
                                    super::items::kernel_stop_refusal(stop),
                                ))
                            }
                        };
                    certificate_subject.binding.universe_selectors =
                        subject.binding.universe_selectors.clone();
                    Some(CertificateRequest {
                        temporal_clock_selections: &[],
                        subject: certificate_subject,
                        package_provision: Ok(None),
                        item: fsl_replay::CheckItem::Clause {
                            claim: &subject.occurrence,
                        },
                        smt_encoding: subject
                            .temporal
                            .as_ref()
                            .and_then(|temporal| temporal.smt_encoding)
                            .unwrap_or_default(),
                    })
                } else {
                    None
                };
                let report = settle_model_item(
                    index,
                    ModelItem {
                        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                        evidence_mode,
                        request: ModelCheckRequest {
                            native_execution_limits: subject.limits.engines.native_execution_limits(),
                            fingerprint: search.fingerprint,
                            spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
                            workers: 1,
                            temporal_clock_selections: &[],
                            subject: model_subject,
                            item: item(),
                            max_depth: subject.run.max_depth,
                            limits: subject
                                .temporal
                                .as_ref()
                                .map(|temporal| temporal.limits)
                                .unwrap_or(ModelCheckLimits {
                                    limits: subject.run.limits,
                                    identity: effective_identity_limits(
                                        subject.temporal.as_ref(),
                                        &subject.limits,
                                    ),
                                    ..ModelCheckLimits::default()
                                }),
                            reductions: subject
                                .temporal
                                .as_ref()
                                .map(|temporal| temporal.reductions.clone())
                                .unwrap_or_default(),
                            smt_encoding: subject
                                .temporal
                                .as_ref()
                                .and_then(|temporal| temporal.smt_encoding)
                                .unwrap_or_default(),
                            smt_run: Default::default(),
                        },
                        stutter_closure,
                        certificate,
                        engines: subject.limits.engines,
                        value: subject.limits.value,
                        replay: prepare_replay.then(|| {
                            subject.settlement_replay_data(None, exec.bounds(), exec.builder())
                        }),
                    },
                    engine,
                    output_owner,
                    cancel,
                    Some(Some(&subject.occurrence)),
                    phases,
                )?;
                let report = match letters.take_use_failure() {
                    Some(failure) => {
                        super::reference_output::consuming_use(report, failure, &subject.occurrence)
                    }
                    None => report,
                };
                Ok(report.map_report(|report| match report {
                    EngineReport::Model(model) => {
                        let over = match model
                            .counterexample()
                            .or_else(|| model.finding())
                            .and_then(|found| found.over_binding.as_ref())
                        {
                            Some(instance) => match letters.instance_reference(instance, &exec) {
                                Ok(over) => over,
                                Err(stop) => {
                                    return EngineReport::Refused(
                                        super::items::kernel_stop_refusal(stop),
                                    );
                                }
                            },
                            None => None,
                        };
                        super::reference_output::clause(
                            &system,
                            model,
                            over,
                            None,
                            Some(&output_claim),
                            &exec,
                        )
                    }
                    other => other,
                }))
            },
        )
        .claimed(claim)
    }

    fn simulation(&self) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: self
                .input
                .clone()
                .with_session_limits(self.limits.evaluation),
            packages: self.binding.packages,
            snapshots: self.binding.snapshots,
            initial: self.binding.initial.clone(),
            universes: self.binding.universes.clone(),
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: self.limits.subject.normalization,
                observation: self.limits.subject.observation,
                expansion: ExpansionLimits {
                    max_candidates: self.run.max_candidates,
                },
                emit: self.limits.subject.emit,
            },
        }
    }

    fn model_subject(
        &self,
        exec: &EvalContext<'_>,
    ) -> Result<fsl_eval::model_subject::ModelSubject<'a>, filament_exact::Stop> {
        let proof_bounds = self
            .proof_bounds
            .iter()
            .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(fsl_eval::model_subject::ModelSubject {
            simulation: self.simulation(),
            proof_bounds,
        })
    }

    /// Replays `payload`, a counterexample of this clause, from the package
    /// bytes and the handoff supply with the checker's own atom readings,
    /// as [`ClauseSubject::replay_counterexample`] does over the
    /// source.
    ///
    /// # Errors
    ///
    /// [`ReplayRefusal`] as `replay_model_trace_from_package` refuses it.
    #[implements("FR-128-AC-13")]
    #[implements("FR-128-AC-20")]
    #[implements("FR-255-AC-49", "FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-940-AC-6", "FR-850-AC-2")]
    pub fn replay_counterexample(
        &self,
        payload: &TemporalCounterexample,
        cancel: &filament_exact::Cancel,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        self.replay_with_timing(payload, self.replay_timing(), cancel, output_owner)
    }

    fn replay_timing(&self) -> Option<fsl_replay::TimedReplay> {
        self.facts
            .time_binding()
            .map(|binding| fsl_replay::TimedReplay {
                model: binding.model().to_owned(),
                exploration: ExplorationLimits::default(),
                max_clocks: self
                    .temporal
                    .as_ref()
                    .and_then(|form| form.max_clocks)
                    .unwrap_or(fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS),
                digital: false,
            })
    }

    fn settlement_replay_data(
        &self,
        timed: Option<fsl_replay::TimedReplay>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<fsl_replay::TraceReplayData<'a>, ReplayRefusal> {
        let name = named(self.source_clause.name(), bounds, storage).map_err(clause_refusal)?;
        let backend = if timed.is_some() {
            crate::zone_check::manifest::BACKEND_ID
        } else {
            en1::BACKEND_ID
        };
        trace_replay_data(
            fsl_replay::TraceReplayRoute::Package {
                bytes: self.package_bytes,
                supply: self.supply,
            },
            &self.binding,
            &self.limits,
            ReplayShape {
                target: RequestTargetWire::state_clause(name.clone()),
                members: ReplayTargetMembers::state_clause(name),
                node: self.key.clone(),
                occurrence: self.occurrence.clone(),
                transcript: CLAUSE_TRANSCRIPT,
            },
            backend,
            self.invocation.as_ref(),
            None,
        )
    }

    #[implements("FR-940-AC-6", "FR-850-AC-2")]
    fn replay_with_timing(
        &self,
        payload: &TemporalCounterexample,
        timed: Option<fsl_replay::TimedReplay>,
        cancel: &filament_exact::Cancel,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        poll_replay_cancel(cancel)?;
        let root = self.limits.route_root(cancel);
        let mut exec = root.exec();
        let fault =
            |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
        let name = named(self.source_clause.name(), exec.bounds(), exec.builder())
            .map_err(clause_refusal)?;
        let package = read_package(self.package_bytes, &self.limits)?;
        let (wire, envelope, _documents_storage) = request_and_envelope(
            WireParts {
                package,
                dependencies: Vec::new(),
                binding: &self.binding,
                limits: &self.limits,
                byte_provision: Vec::new(),
                backend: if timed.is_some() {
                    crate::zone_check::manifest::BACKEND_ID
                } else {
                    en1::BACKEND_ID
                },
                invocation: if timed.is_some() {
                    self.invocation.as_ref()
                } else {
                    None
                },
                source_observation: None,
                cancel,
            },
            ReplayShape {
                target: RequestTargetWire::state_clause(name.clone()),
                members: ReplayTargetMembers::state_clause(name),
                node: self.key.clone(),
                occurrence: self.occurrence.clone(),
                transcript: CLAUSE_TRANSCRIPT,
            },
            payload,
        )?;
        fsl_replay::replay_model_trace_from_package(
            fsl_replay::ReplayRequestInput {
                wire,
                packages: self.binding.packages,
            },
            self.supply,
            &ModelTraceSubject {
                timed,
                initial: self.binding.initial.clone(),
                universes: self.binding.universes.clone(),
                expansion: ExpansionLimits {
                    max_candidates: self.run.max_candidates,
                },
                stutter_closure: selects_stutter_closure(self.temporal.as_ref()),
            },
            &envelope,
            fsl_replay::ReplayControls {
                reference_budget: replay_budget(&self.input),
                replay_limits: self.limits.replay,
                ctx: &mut exec,
            },
        )
    }
}

/// The package-native protocol item over either an authored temporal clause
/// or a derived protocol freedom item.
enum PackageProtocolForm<'a> {
    Borrowed(&'a TemporalItem),
    Owned(TemporalItem),
}

impl core::ops::Deref for PackageProtocolForm<'_> {
    type Target = TemporalItem;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Borrowed(form) => form,
            Self::Owned(form) => form,
        }
    }
}

struct PackageProtocolWork<'a> {
    input: ModelCheckInput<'a>,
    clause: Option<filament_checked::model::temporal::CheckedTemporalClause>,
    key: filament_exact::NodeKey,
    occurrence: OccurrenceKey,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    form: PackageProtocolForm<'a>,
    package_bytes: &'a [u8],
    supply: fsl_replay::HandoffSupply<'a>,
    protocol: ProtocolBinding,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
}

/// FR-850/FR-940: a derived protocol freedom item anchored at the package
/// protocol declaration, with its resolved request form.
pub(super) struct PackageProtocolSelection<'a> {
    /// The declaration occurrence that anchors this item.
    pub(super) claim: &'a OccurrenceKey,
    /// The protocol declaration node used to anchor package replay.
    pub(super) protocol_key: filament_exact::NodeKey,
    /// The requested temporal item and its bounds.
    pub(super) form: &'a TemporalItem,
    /// The resolved protocol subject and memory bindings.
    pub(super) protocol: ProtocolBinding,
    /// This item's position in the request.
    pub(super) index: RequestIndex,
    /// Caller-selected invocation for derived function-target replay.
    pub(super) invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    /// Caller-selected source observation for derived function-target replay.
    pub(super) source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
    /// The request's evidence policy for native EN-1 settlement.
    pub(super) evidence_mode: fsl_foundation::evidence::EvidenceMode,
}

/// FR-850/FR-940: a derived protocol freedom item anchored at the package
/// protocol declaration, to be run and replayed through the package protocol
/// transition system.
pub(super) fn package_protocol_freedom_item<'a>(
    package: &'a PackageModelInput<'a>,
    package_bytes: &'a [u8],
    supply: fsl_replay::HandoffSupply<'a>,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    selection: PackageProtocolSelection<'_>,
    exec: &EvalContext<'_>,
) -> AnalyzeItem<'a> {
    let PackageProtocolSelection {
        claim,
        protocol_key,
        form,
        protocol,
        index,
        invocation,
        source_observation,
        evidence_mode,
    } = selection;
    let form = match form.checked_copy(exec.bounds(), exec.builder()) {
        Ok(form) => form,
        Err(stop) => {
            return AnalyzeItem::new(
                index,
                Capability::TemporalSatisfaction,
                CLAUSE_FAMILY,
                Mode::Bounded,
                en1::BACKEND_ID,
                move |_| EngineReport::Refused(super::items::kernel_stop_refusal(stop)),
            )
            .report_only()
        }
    };
    PackageProtocolWork {
        input: package.input(),
        clause: None,
        key: protocol_key,
        occurrence: claim.clone(),
        binding,
        limits,
        form: PackageProtocolForm::Owned(form),
        package_bytes,
        supply,
        protocol,
        evidence_mode,
        invocation,
        source_observation,
    }
    .item(index)
}

impl<'a> PackageProtocolWork<'a> {
    #[ix_trace_rs::string_edge]
    #[implements("FR-159-AC-2", "FR-159-AC-3")]
    #[implements("FR-1048-AC-4")]
    #[implements("FR-1051-AC-4")]
    #[implements("FR-255-AC-49", "FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-621-AC-37")]
    #[implements("FSpec-FR-520-AC-11")]
    fn item(self, index: RequestIndex) -> AnalyzeItem<'a> {
        let claim = self.occurrence.clone();
        let diagnostic_grant_required = super::diagnostics::protocol_requires_grant(&self.protocol);
        let family = match self.form.item_kind {
            fsl_route::request::ItemKind::Formula => CLAUSE_FAMILY,
            fsl_route::request::ItemKind::DeadlockFreedom
            | fsl_route::request::ItemKind::LoopInvariant
            | fsl_route::request::ItemKind::LoopTermination
            | fsl_route::request::ItemKind::RaceFreedom => {
                Some(filament_checked::model::capability::DeclarationFamily::Protocol)
            }
            _ => None,
        };
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            family,
            Mode::Bounded,
            en1::BACKEND_ID,
            move |cancel, engine, claim, diagnostic, output_owner| {

                let unsupported = || {
                    EngineReport::Refused(Refusal::Unsupported(
                        filament_semantic_value::catalog::CatalogCode::new(
                            "unsupported_construct",
                            "not-yet-implemented",
                        ),
                    ))
                };
                if !matches!(
                    self.form.item_kind,
                    fsl_route::request::ItemKind::Formula
                        | fsl_route::request::ItemKind::DeadlockFreedom
                        | fsl_route::request::ItemKind::LoopInvariant
                        | fsl_route::request::ItemKind::LoopTermination
                        | fsl_route::request::ItemKind::RaceFreedom
                ) {
                    return Ok(unsupported());
                }
                let Some(over) = self
                    .protocol
                    .over
                    .as_ref()
                    .map(|over| over_instance(&self.binding, over))
                else {
                    let mut detail = serde_json::Map::new();
                    detail.insert("member".to_owned(), serde_json::json!("over"));
                    return Ok(EngineReport::Refused(Refusal::declined_with_detail(
                        fsl_replay::ProofRefusalCause::InvalidInput,
                        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                        filament_semantic_value::catalog::CatalogCode::new(
                            "invalid_runtime_input",
                            "missing-member",
                        ),
                        detail,
                    )));
                };
                let root = self.limits.route_root(cancel);
                let mut exec = root.exec();
                let program = match PackageProtocolProgram::new(
                    &self.input,
                    &self.protocol.protocol,
                    &self.protocol.memory,
                    &exec,
                ) {
                    Ok(program) => program,
                    Err(fsl_eval::simulation::protocol::PackageProgramRefusal::Stopped(stop)) => {
                        return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(stop)))
                    }
                    Err(fsl_eval::simulation::protocol::PackageProgramRefusal::Unsupported(
                        operation,
                    )) => {
                        let mut detail = serde_json::Map::new();
                        detail.insert(
                            "fact".to_owned(),
                            serde_json::json!(format!("{operation:?}")),
                        );
                        return Ok(EngineReport::Refused(Refusal::unsupported_with_detail(
                            filament_semantic_value::catalog::CatalogCode::new(
                                "unsupported_construct",
                                "not-yet-implemented",
                            ),
                            detail,
                        )));
                    }
                    Err(fsl_eval::simulation::protocol::PackageProgramRefusal::CorrelationProvenance(cause)) => {
                        let mut detail = serde_json::Map::new();
                        detail.insert("fact".to_owned(), serde_json::json!(cause.as_str()));
                        return Ok(EngineReport::Refused(Refusal::unsupported_with_detail(
                            filament_semantic_value::catalog::CatalogCode::new(
                                "unsupported_construct", "not-yet-implemented",
                            ),
                            detail,
                        )));
                    }
                    Err(fsl_eval::simulation::protocol::PackageProgramRefusal::RepeatProof {
                        node,
                    }) => {
                        let mut detail = serde_json::Map::new();
                        detail.insert("fact".to_owned(), serde_json::json!("repeat-proof"));
                        detail.insert("node".to_owned(), serde_json::json!(node));
                        return Ok(EngineReport::Refused(Refusal::unsupported_with_detail(
                            filament_semantic_value::catalog::CatalogCode::new(
                                "unsupported_construct",
                                "not-yet-implemented",
                            ),
                            detail,
                        )));
                    }
                    Err(fsl_eval::simulation::protocol::PackageProgramRefusal::ParameterType {
                        package,
                        node,
                        failure,
                    }) => {
                        return Ok(EngineReport::Refused(
                            super::items::package_parameter_type_refusal(
                                &package,
                                &node,
                                &failure,
                                exec.bounds(),
                                exec.builder(),
                            ),
                        ));
                    }
                    Err(fsl_eval::simulation::protocol::PackageProgramRefusal::Stopped(stop)) => {
                        return Ok(EngineReport::Refused(
                            super::items::kernel_stop_refusal(stop),
                        ));
                    }
                    Err(_) => {
                        return Ok(EngineReport::Refused(Refusal::Declined(
                            fsl_replay::ProofRefusalCause::InvalidInput,
                            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                            filament_semantic_value::catalog::CatalogCode::new(
                                "invalid_runtime_input",
                                "invalid-value",
                            ),
                        )));
                    }
                };
                let resolved_memory = program.memory.clone();
                let loop_repeat = if matches!(self.form.item_kind, fsl_route::request::ItemKind::LoopInvariant | fsl_route::request::ItemKind::LoopTermination) {
                    let mut repeat = None;
                    if let Some(owner) = self.input.package_owner() {
                        for control in &program.form.controls {
                            if control.operation
                                != fsl_package::protocol_view::ControlOperation::Repeat
                            {
                                continue;
                            }
                            let node = match owner.package().node_key(
                                &control.node.node_id,
                                exec.bounds(),
                                exec.builder(),
                            ) {
                                Ok(node) => node,
                                Err(stop) => {
                                    return Ok(EngineReport::Refused(
                                        super::items::kernel_stop_refusal(stop),
                                    ))
                                }
                            };
                            if node.as_ref() == Some(self.occurrence.node()) {
                                repeat = Some(control.id);
                                break;
                            }
                        }
                    }
                    match repeat {
                        Some(repeat) => Some(repeat),
                        None => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                    }
                } else { None };
                drop(program);
                let simulation = self.simulation();
                let system = match owned_model(
                    simulation.clone(),
                    Some(&self.form),
                    &self.limits,
                    &mut exec,
                ) {
                    Ok(system) => system,
                    Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                };
                let clause_letters = match self.clause.as_ref() {
                    Some(clause) => match system.package_clause_letters_for_use_with_identity(
                        clause,
                        &self.occurrence,
                        system.identity_limits(),
                        &exec,
                    ) {
                        Ok(letters) => Some(letters),
                        Err(refusal) => return Ok(EngineReport::Refused(letters_refusal(refusal))),
                    },
                    None => None,
                };
                let letters: &dyn ModelLetters = match clause_letters.as_ref() {
                    Some(letters) => letters,
                    None => &NoLetters,
                };
                let make_item = || match (self.clause.as_ref(), loop_repeat) {
                    (Some(clause), _) => ModelCheckItem::Clause { clause, letters },
                    (None, Some(repeat)) if self.form.item_kind == fsl_route::request::ItemKind::LoopTermination => ModelCheckItem::LoopTermination { repeat },
                    (None, Some(repeat)) => ModelCheckItem::LoopInvariant { repeat },
                    (None, None) if self.form.item_kind == fsl_route::request::ItemKind::RaceFreedom => {
                        ModelCheckItem::RaceFreedom
                    }
                    (None, None) if self.form.item_kind
                        == fsl_route::request::ItemKind::DeadlockFreedom =>
                    {
                        ModelCheckItem::DeadlockFreedom
                    }
                    (None, None) => ModelCheckItem::DeadlockFreedom,
                };
                let make_subject = || {
                    let proof_bounds = self
                        .form
                        .proof_bounds
                        .iter()
                        .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
                        .collect::<Result<Vec<_>, _>>()?;
                    Ok::<_, filament_exact::Stop>(ProtocolSubject {
                        model: ModelSubject {
                            simulation: self.simulation(),
                            proof_bounds,
                        },
                        protocol: self.protocol.protocol.clone(),
                        over: over.clone(),
                        roles: self.protocol.roles.clone(),
                        capacities: self.protocol.capacities.clone(),
                        memory: resolved_memory.clone(),
                    })
                };
                let run_subject = match make_subject() {
                    Ok(subject) => subject,
                    Err(stop) => {
                        return Ok(EngineReport::Refused(
                            super::items::kernel_stop_refusal(stop),
                        ));
                    }
                };
                let certificate_subject = if self.evidence_mode.is_checked() {
                    match make_subject() {
                        Ok(subject) => Some(subject),
                        Err(stop) => {
                            return Ok(EngineReport::Refused(
                                super::items::kernel_stop_refusal(stop),
                            ));
                        }
                    }
                } else {
                    None
                };
                let search = self.limits.effective_model_check_search();
                let request = ProtocolCheckRequest {
                    fingerprint: search.fingerprint,
                    spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
                    workers: 1,
                    temporal_clock_selections: &[],
                    subject: run_subject,
                    item: make_item(),
                    constraint: self.form.reductions.constraint.as_deref(),
                    max_depth: self.clause.as_ref().and(self.form.max_depth),
                    max_store_buffer: self.form.max_store_buffer,
                    max_messages: self.form.max_messages,
                    ignore_memory_constraints: false,
                    max_live_instances: self.form.max_live_instances,
                    limits: self.form.limits,
                };
                let (certificate, replay) = if let Some(certificate_subject) = certificate_subject {
                    let certificate = match crate::model_check::protocol_certificate_request(
                        certificate_subject,
                        &exec,
                        &[],
                        make_item(),
                        self.form.max_store_buffer,
                        self.form.max_messages,
                        self.form.max_live_instances,
                        Some(&self.occurrence),
                    ) {
                        Ok(Some(certificate)) => certificate,
                        Ok(None) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                        Err(stop) => {
                            return Ok(EngineReport::Refused(
                                super::items::kernel_stop_refusal(stop),
                            ));
                        }
                    };
                    let trace = ProtocolTraceSubject {
                        model: ModelTraceSubject {
                            timed: None,
                            initial: self.binding.initial.clone(),
                            universes: self.binding.universes.clone(),
                            expansion: ExpansionLimits {
                                max_candidates: self.form.max_candidates,
                            },
                            stutter_closure: false,
                        },
                        protocol: self.protocol.protocol.clone(),
                        over,
                        roles: self.protocol.roles.clone(),
                        capacities: self.protocol.capacities.clone(),
                        memory: resolved_memory,
                        max_store_buffer: self.form.max_store_buffer,
                        max_messages: self.form.max_messages,
                        max_live_instances: self.form.max_live_instances,
                    };
                    let replay = self.settlement_replay_data(&trace, cancel);
                    (Some(certificate), Some(replay))
                } else {
                    (None, None)
                };
                let transform = |report| match clause_letters
                    .as_ref()
                    .and_then(|letters| letters.take_use_failure())
                {
                    Some(failure) => {
                        super::reference_output::consuming_use(report, failure, &self.occurrence)
                    }
                    None => report,
                };
                super::items::settle_protocol_item_with_diagnostics(
                    super::items::ProtocolSettlementTarget {
                        index,
                        kind: Capability::TemporalSatisfaction,
                        engine,
                        claim,
                    },
                    ProtocolItem {
                        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                        request,
                        evidence_mode: self.evidence_mode,
                        certificate,
                        engines: self.limits.engines,
                        value: self.limits.value,
                        replay,
                    },
                    super::items::ProtocolSettlementInputs {
                        constraint: None,
                        reductions: &self.form.reductions,
                        owner: output_owner,
                        cancel,
                    },
                    diagnostic,
                    transform,
                )

            },
        )
        .claimed(claim)
        .with_diagnostic_grant_requirement(diagnostic_grant_required)
    }

    fn simulation(&self) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: self
                .input
                .clone()
                .with_session_limits(self.limits.evaluation),
            packages: self.binding.packages,
            snapshots: self.binding.snapshots,
            initial: self.binding.initial.clone(),
            universes: self.binding.universes.clone(),
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: self.limits.subject.normalization,
                observation: self.limits.subject.observation,
                expansion: ExpansionLimits {
                    max_candidates: self.form.max_candidates,
                },
                emit: self.limits.subject.emit,
            },
        }
    }

    #[implements(
        "FR-071-AC-34",
        "FR-941-AC-8",
        "FR-1048-AC-4",
        "FR-620-AC-22",
        "FR-730-AC-2"
    )]
    fn settlement_replay_data(
        &self,
        trace: &ProtocolTraceSubject,
        cancel: &filament_exact::Cancel,
    ) -> Result<fsl_replay::TraceReplayData<'a>, ReplayRefusal> {
        let root = self.limits.route_root(cancel);
        let exec = root.exec();
        let fault = |cause| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
        let shape = match self.clause.as_ref() {
            Some(clause) => {
                let name =
                    named(clause.name(), exec.bounds(), exec.builder()).map_err(clause_refusal)?;
                ReplayShape {
                    target: RequestTargetWire::state_clause(name.clone()),
                    members: ReplayTargetMembers::state_clause(name),
                    node: self.key.clone(),
                    occurrence: self.occurrence.clone(),
                    transcript: CLAUSE_TRANSCRIPT,
                }
            }
            None => {
                let occurrence = selected_model_subject_occurrence(
                    &self.input,
                    &trace.over.population.package,
                    &exec,
                )
                .map_err(|stop| replay_stop(stop, &exec))?
                .ok_or_else(|| fault("model-subject-root"))?;
                ReplayShape {
                    target: RequestTargetWire::default(),
                    members: Default::default(),
                    node: occurrence.node().clone(),
                    occurrence,
                    transcript: CLAUSE_TRANSCRIPT,
                }
            }
        };
        trace_replay_data(
            fsl_replay::TraceReplayRoute::Package {
                bytes: self.package_bytes,
                supply: self.supply,
            },
            &self.binding,
            &self.limits,
            shape,
            en1::BACKEND_ID,
            self.invocation.as_ref(),
            self.source_observation.as_ref(),
        )
    }
}

/// The `state_clause` target of a checked temporal clause: its name.
fn named(
    name: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<QualifiedName, ClauseItemRefusal> {
    let segment =
        Identifier::construct(name.to_owned(), bounds, storage).map_err(|stop| match stop {
            filament_exact::Stop::Semantic(filament_exact::SemanticStop::InvalidIdentifier) => {
                ClauseItemRefusal::UnnamedClause
            }
            stop => ClauseItemRefusal::Stopped(stop),
        })?;
    QualifiedName::new(vec![segment]).map_err(|_| ClauseItemRefusal::UnnamedClause)
}

#[cfg(test)]
mod tests {
    use crate::counter::CounterStarts as _;
    use fsl_foundation::Code;
    use fsl_replay::{InconclusiveCause, TerminalValue};
    use ix_trace_rs::trace;

    use super::*;
    use crate::analyze::DeadlineSupply;

    #[trace("FR-255-AC-49", "FR-259-AC-6", "FR-259-AC-7")]
    #[test]
    fn owned_clause_models_keep_effective_item_identity_limits() {
        use filament_semantic_value::checking::CheckMode;
        use filament_semantic_value::identity_limits::IdentityLimits;
        use fsl_eval::simulation::TransitionSystem;
        use fsl_foundation::diagnostic::EncodingRefusal;
        use fsl_foundation::Setting;

        let document = crate::counter::symmetric_document();
        let package = crate::counter::package_with_mode(
            &document,
            crate::counter::CONTRACT,
            CheckMode::Linked,
        );
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("owned-identity", &[("a", 0)])];
        let subject = crate::counter::subject(&package, &documents, initial, &["a"]);
        let root = crate::test_context::TestRoot::new();
        let mut exec = root.exec();
        let defaults = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let baseline = owned_model(subject.simulation.clone(), None, &defaults, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let state = baseline
            .try_initial(&mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .into_iter()
            .next()
            .expect("one root");
        let expected = baseline
            .encoded_state_key(&state, baseline.identity_limits(), &exec)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let exact = u64::try_from(expected.as_bytes().len()).expect("small counter key");
        let large = IdentityLimits::default().input_bytes + 1;
        for (item_bound, caller_bound, selected) in [
            (Some(0), Some(large), 0),
            (Some(exact - 1), Some(large), exact - 1),
            (Some(exact), Some(0), exact),
            (Some(large), None, large),
            (
                Some(IdentityLimits::default().input_bytes),
                Some(0),
                IdentityLimits::default().input_bytes,
            ),
            (None, Some(exact - 1), exact - 1),
            (None, None, IdentityLimits::default().input_bytes),
        ] {
            let mut limits = defaults.clone();
            if let Some(bound) = caller_bound {
                assert!(limits.engines.set(Setting::IdentityInputBytes, bound));
            }
            let temporal = item_bound.map(|bound| {
                let mut form = TemporalItem::default();
                form.limits.identity.input_bytes = bound;
                form
            });
            let system = owned_model(
                subject.simulation.clone(),
                temporal.as_ref(),
                &limits,
                &mut exec,
            )
            .unwrap_or_else(|error| std::panic::panic_any(error));
            assert_eq!(system.identity_limits().input_bytes, selected);
            let result = system.encoded_state_key(&state, system.identity_limits(), &exec);
            if selected >= exact {
                assert_eq!(
                    result.unwrap_or_else(|error| std::panic::panic_any(error)),
                    expected
                );
            } else {
                let Err(fsl_eval::simulation::StateKeyError::Encoding(EncodingRefusal::Limit(
                    limit,
                ))) = result
                else {
                    panic!("the actual owned state writer must enforce its selected budget");
                };
                assert_eq!(limit.setting(), Setting::IdentityInputBytes);
                assert_eq!(limit.configured_bound(), selected);
                assert!(limit.actual() > u128::from(selected));
                if selected == exact - 1 {
                    assert_eq!(limit.actual(), u128::from(exact));
                }
            }
        }
    }

    /// FR-255-AC-1: a protocol replay whose package emission the output limit
    /// refuses keeps that typed refusal for the item (the unavailable-graph
    /// disposition), not a fault. Run-level graph replacement can mask this
    /// branch, so the replay emission is driven directly.
    #[trace("FR-255-AC-1")]
    #[test]
    fn complete_provision_keeps_the_original_output_limit_typed() {
        use fsl_replay::spine::{check, parse, select, DependencyInput, ParseRequest, SpineLimits};
        let model = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../tests/fixtures/spine-model.semantic-ir.json"
        ));
        let cancel = filament_exact::Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let context = root.exec();
        let packages = fsl_model_intake::package_input(
            [model.as_slice()],
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "acme/orders";
protocol Flow using p over (input: M::Widget) on origin {
    role R on M::Widget;
    run sequence Main {
        event Started by R as (started: Boolean) { true };
    }
    finish End as (outcome: Boolean) { true };
}
"#;
        let source = fsl_foundation::SourceIdentity::new("agent-ix", "replay-limit");
        let spine = SpineLimits::default();
        let parsed = parse(
            &ParseRequest {
                source: &source,
                path: "replay-limit.native",
                bytes: text.as_bytes(),
            },
            spine.source,
            &cancel,
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value();
        let models = select(
            &parsed,
            &packages,
            spine.model,
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value();
        let checked = check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "replay-limit".to_owned(),
                &models,
                &DependencyInput::default(),
                spine,
                context.bounds(),
                context.builder(),
            ),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value();
        let package = checked.package();
        let provision = super::super::SourceProvision::single(
            package.checker_record().source(),
            text.as_bytes(),
        );
        let snapshots = fsl_semantics::model::observation::DocumentProvision::new();
        let binding = SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &packages,
            snapshots: &snapshots,
            initial: vec![],
            universes: vec![],
        };
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        limits.subject.emit = limits.subject.emit.with_output_bytes(10);
        let inputs = ReplayInputs {
            cancel: &cancel,
            reference_budget: None,
            package,
            binding: &binding,
            limits: &limits,
            provision: &provision,
            max_candidates: 1024,
            timed: None,
            backend: en1::BACKEND_ID,
            stutter_closure: false,
            invocation: None,
            source_observation: None,
        };
        let unavailable = UnavailableEmission::default();
        let clock_selections = acquire_clock_selections(inputs.package, inputs.provision)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let fault = match complete_provision(
            crate::provider::package_provision_for_analysis(
                inputs.package,
                &clock_selections,
                inputs.cancel,
                inputs.limits.subject.emit,
            ),
            &unavailable,
        ) {
            Err(fault) => fault,
            Ok(_) => panic!("a ten byte output limit refuses the package emission"),
        };
        match fault {
            ReplayRefusal::Fault(_) => {}
            other => std::panic::panic_any(other),
        }
        let kept = unavailable
            .take()
            .expect("the output limit stays typed for the item");
        let limit = kept.limit().expect("an output limit refusal");
        assert_eq!(limit.setting(), fsl_foundation::Setting::EmitOutputBytes);
        assert_eq!(limit.configured_bound(), 10);
        assert_eq!(limit.actual(), 11);
    }

    /// Read the actual package produced at Source replay's emission seam. An
    /// untimed replay outcome alone cannot detect a substituted clock authority.
    #[trace("TC-2958", "FR-517-AC-33")]
    #[trace(
        "TC-185",
        "FR-071-AC-33",
        "FSpec-FR-323-AC-50",
        "FSpec-FR-207-AC-13",
        "FSpec-FR-323-AC-51",
        "FSpec-FR-207-AC-14"
    )]
    #[test]
    fn replay_wire_preserves_invocation_and_supplied_await_clock_authority() {
        use fsl_replay::spine::{check, parse, select, DependencyInput, ParseRequest, SpineLimits};
        let model = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../tests/fixtures/spine-model.semantic-ir.json"
        ));
        let cancel = filament_exact::Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let context = root.exec();
        let packages = fsl_model_intake::package_input(
            [model.as_slice()],
            context.bounds(),
            context.builder(),
        )
        .expect("the existing Widget model admits");
        let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile p = "filament.protocol.finite-global/v1";
profile t = "filament.temporal.event-position.false-extension/v1";
model M = "acme/orders";
protocol Flow using p over (input: M::Widget) on origin {
    role R on M::Widget;
    run sequence Main {
        event Started by R as (started: Boolean) { true };
        await Wait after Started using t clock "line-clock" within [0,1]
            match event Seen by R as (seen: Boolean) { true };
            then sequence Good {} timeout sequence Late {}
    }
    finish End as (outcome: Boolean) { true };
}
"#;
        let source = fsl_foundation::SourceIdentity::new("agent-ix", "replay-clock-selection");
        let spine = SpineLimits::default();
        let parsed = parse(
            &ParseRequest {
                source: &source,
                path: "replay-clock.native",
                bytes: text.as_bytes(),
            },
            spine.source,
            &cancel,
        )
        .expect("the configured Await source parses")
        .into_value();
        let models = select(
            &parsed,
            &packages,
            spine.model,
            context.bounds(),
            context.builder(),
        )
        .expect("the fixture model is selected")
        .into_value();
        let checked = check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "replay-clock".to_owned(),
                &models,
                &DependencyInput::default(),
                spine,
                context.bounds(),
                context.builder(),
            ),
        )
        .expect("the real source passes checking")
        .into_value();
        let package = checked.package();
        let protocol = package
            .checked()
            .protocol("Flow")
            .expect("the checked protocol");
        let awaited = &protocol.awaits()[0];
        let clock = fsl_package::ClockConfiguration::EventPosition {
            sequence_authority: "caller-events".into(),
        };
        let selection = fsl_package::temporal_clock_selection(
            package.checker_record().source().clone(),
            package
                .checker_record()
                .protocol_facts_of(protocol)
                .expect("the protocol's facts")
                .await_span(0)
                .expect("the await's span"),
            clock.clone(),
        );
        let provision = super::super::SourceProvision::single(
            package.checker_record().source(),
            text.as_bytes(),
        )
        .with_temporal_selections(vec![selection]);
        let snapshots = fsl_semantics::model::observation::DocumentProvision::new();
        let binding = SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &packages,
            snapshots: &snapshots,
            initial: vec![],
            universes: vec![],
        };
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let invocation = filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "agent-ix".to_owned(),
            identity: "ix://test/run".to_owned(),
            revision_namespace: "git".to_owned(),
            revision: "0123456789abcdef0123456789abcdef01234567".to_owned(),
        };
        let source_observation = fsl_semantics::model::observation::DocumentRef {
            authority: "caller-source".to_owned(),
            identity: "pre-call".to_owned(),
        };
        let inputs = ReplayInputs {
            cancel: &cancel,
            reference_budget: None,
            package,
            binding: &binding,
            limits: &limits,
            provision: &provision,
            max_candidates: 1024,
            timed: None,
            backend: en1::BACKEND_ID,
            stutter_closure: false,
            invocation: Some(&invocation),
            source_observation: Some(&source_observation),
        };
        let keys = package
            .checked()
            .protocol_node_keys("Flow")
            .expect("the checked protocol identities");
        let anchor = keys.clause().clone().expect("the protocol clause identity");
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let exec = root.exec();
        let occurrence = OccurrenceKey::declaration(anchor.clone(), exec.bounds(), exec.builder())
            .expect("the declaration occurrence");
        let target = super::super::derived_item::derived_target(exec.bounds(), exec.builder())
            .expect("the derived target admits")
            .expect("the existing derived target");
        // Only the emission is under test here; behavioral replay remains the
        // clocked timeout integration test's assertion over its real witness.
        let payload = TemporalCounterexample::<ProtocolTransition> {
            initial_state: 0,
            prefix: vec![],
            over_binding: None,
            fairness: vec![],
            kind: fsl_replay::CounterexampleKind::Deadlock,
            lasso: None,
            blocked: vec![],
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let (wire, _, _) = replay_wire(
            &inputs,
            ReplayShape {
                target: RequestTargetWire::function(target.clone(), occurrence.clone()),
                members: ReplayTargetMembers::function(target),
                node: anchor.clone(),
                occurrence,
                transcript: "<<<assertion|model_check|deadlock|>>>",
            },
            &payload,
        )
        .expect("the Source replay request emits its actual package");
        assert_eq!(wire.invocation.as_ref(), Some(&invocation));
        assert_eq!(wire.source_invocation.as_ref(), Some(&invocation));
        assert_eq!(
            wire.observation,
            Some(filament_semantic_value::value_path::ObservationIdentity {
                authority: "caller-source".to_owned(),
                identity: "pre-call".to_owned(),
            }),
            "the independently selected source observation reaches function replay"
        );
        let bytes = wire.package.bytes();
        let admitted = fsl_package::admit_checked_package(
            bytes,
            &packages,
            fsl_package::V2ReadLimits::bounded(1 << 24),
        )
        .expect("the strict reader admits the actual replay emission");
        let graph = fsl_package::wire_id::WireGraph::read_package_bytes_bounded(
            bytes,
            context.bounds(),
            context.builder(),
        )
        .expect("the replay package identities");
        let node = graph
            .wire_id(
                keys.nodes()
                    .get(&awaited.node())
                    .expect("the Await's own checked identity"),
            )
            .expect("that Await is in the actual emission");
        let row = admitted
            .temporal_bindings()
            .expect("the emitted clock facts")
            .iter()
            .find(|row| row.declaration == node)
            .expect("the Await's actual emitted binding");
        assert_eq!(row.clock_name.as_ref(), "line-clock");
        let fsl_package::ClockConfiguration::EventPosition { sequence_authority } = &row.clock
        else {
            panic!(
                "Source replay must retain the event-position clock: {:?}",
                row.clock
            );
        };
        assert_eq!(
            sequence_authority.as_ref(),
            "caller-events",
            "the actual replay emission must not substitute a default authority"
        );
        assert!(row.source_unit.is_none() && row.trace.is_none());
    }

    /// FR-940-AC-22 (TC-2958): a replay read of bytes that are no package
    /// document is the replay refusal of that item alone, `invalid_package`,
    /// which settles `inconclusive` `replay_refused` and never the internal
    /// fault; a read the run's `replay.input_bytes` bound refuses is
    /// `stage_limit_exceeded`.
    #[trace("TC-2958", "FR-940-AC-22")]
    #[test]
    fn an_unreadable_replay_package_is_that_items_replay_refusal() {
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let refusal = read_package(b"{not a package", &limits).expect_err("malformed bytes");
        assert!(matches!(
            refusal,
            ReplayRefusal::PackageRead(PackageReadRefusal::Malformed)
        ));
        assert_eq!(refusal.code(), Code::InvalidPackage);
        assert!(matches!(
            TerminalValue::from(&refusal).native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::InvalidPackage))
        ));

        let bounded = AnalyzeLimits {
            replay: fsl_replay::ReplayLimits::default().with_input_bytes(4),
            ..limits
        };
        let refusal = read_package(b"{\"a\":1}", &bounded).expect_err("over the bound");
        assert_eq!(refusal.code(), Code::StageLimitExceeded);
    }
}
