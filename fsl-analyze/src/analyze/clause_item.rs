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

use filament_checked::model::capability::Capability;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::Identifier;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::{ModelLetters, ModelSubject, ProtocolSubject};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PackageModelInput,
    ReferenceBudget,
};
use fsl_eval::simulation::protocol::{PackageProtocolProgram, ProtocolTransition};
use fsl_eval::simulation::ExplorationLimits;
use fsl_foundation::RequestIndex;
use fsl_package::{CheckedPackage, ObligationIdentity};
use fsl_replay::{
    replay_model_subject, replay_model_trace_with_temporal_selections,
    replay_protocol_trace_from_model_subject_package, replay_protocol_trace_from_package,
    CertificateRequest, EnvelopeSource, ModelCheckItem, ModelCheckLimits, ModelSubjectTarget,
    ModelTraceReplayResult, ModelTraceSubject, PackageReadRefusal, ProtocolTraceSubject,
    QualifiedName, ReplayPackage, ReplayRefusal, ReplayRequestWire, ReplaySource,
    ReplayTargetMembers, RequestTargetWire, StateEnvironment, TemporalCounterexample, Witness,
    WitnessEnvelope, WitnessPacket,
};
use fsl_route::Mode;

use ix_trace_rs::implements;

use super::items::{
    admission, settle_model_item, settle_protocol_item, ModelItem, ProtocolItem, BROKEN,
    CLAUSE_FAMILY,
};
use super::request::ProtocolBinding;
use super::{AnalyzeItem, AnalyzeLimits, EngineReport, Refusal, SubjectBinding, TemporalItem};
use crate::analyze::derived_item::{derived_target, NoLetters};
use crate::analyze::protocol_item::over_instance;
use crate::model_check::{manifest as en1, ModelCheckRequest, ProtocolCheckRequest};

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
) -> Result<ModelSystem<'a>, fsl_semantics::model::observation::AdmissionFailure> {
    ModelSystem::new(simulation)
        .map(|system| system.with_identity_limits(effective_identity_limits(temporal, limits)))
}

/// Why no clause item was made.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ClauseItemRefusal {
    /// Exact clause-use form projection retains the original refusal.
    #[error(transparent)]
    Use(fsl_package::BareClauseFormRefusal),
    /// The original native invocation ledger was poisoned.
    #[error("the original native join budget is unavailable")]
    BudgetUnavailable,
    /// The selected package clause retains the builder's exact refusal.
    #[error(transparent)]
    Build(fsl_semantics::check::PackageClauseRefusal),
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
            PendingClauseForm::Build(refusal) => Self::Build(refusal),
            PendingClauseForm::Use(refusal) => Self::Use(refusal),
            PendingClauseForm::BudgetUnavailable => Self::BudgetUnavailable,
        }
    }
}

/// The inputs of one authored-clause item.
#[derive(Clone)]
pub struct ClauseSubject<'a> {
    package: &'a CheckedPackage,
    input: ModelCheckInput<'a>,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a super::SourceProvision,
    node: &'a CheckedTemporalClauseNode,
    run: ClauseExplorationLimits,
    proof_bounds: Vec<fsl_foundation::bound::ProofBound>,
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
        clause_name(node)?;
        Ok(Self {
            package,
            input: input.clone(),
            binding,
            limits,
            provision,
            node,
            run,
            proof_bounds,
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
    pub fn item(&self, index: RequestIndex) -> AnalyzeItem<'a> {
        let subject = self.clone();
        let claim = OccurrenceKey::new(self.node.identity().clone(), self.node.claim().clone());
        let output_claim = claim.clone();
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            CLAUSE_FAMILY,
            Mode::Bounded,
            en1::BACKEND_ID,
            move |cancel, _engine, _claim, _diagnostic, output_owner| {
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
                let system = match owned_model(
                    subject.simulation(),
                    subject.temporal.as_ref(),
                    &subject.limits,
                ) {
                    Ok(system) => system.with_proof_bounds(&subject.proof_bounds),
                    Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                };
                let Ok(letters) =
                    system.clause_letters_with_identity(subject.node, system.identity_limits())
                else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                };
                let item = || ModelCheckItem::Clause {
                    clause: subject.node.clause(),
                    letters: &letters,
                };
                let Some(mut certificate_subject) =
                    super::checked_model_subject(&subject.model_subject())
                else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                };
                certificate_subject.binding.universe_selectors =
                    subject.binding.universe_selectors.clone();
                let package_provision = crate::provider::package_provision_for_analysis(
                    subject.package,
                    &subject.selections,
                    cancel,
                    subject.limits.subject.emit,
                )
                .map(Some);
                let certificate_claim = fsl_replay::node_occurrence(subject.node);
                let report = settle_model_item(
                    index,
                    ModelItem {
                        request: ModelCheckRequest {
                            fingerprint: subject.limits.model_check_search.fingerprint,
                            spill_memory_ceiling_bytes: subject
                                .limits
                                .model_check_search
                                .spill_memory_ceiling_bytes,
                            workers: 1,
                            temporal_clock_selections: &subject.selections,
                            subject: subject.model_subject(),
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
                        certificate: CertificateRequest {
                            temporal_clock_selections: &subject.selections,
                            subject: certificate_subject,
                            package_provision,
                            item: fsl_replay::CheckItem::Clause {
                                claim: &certificate_claim,
                            },
                            smt_encoding: subject
                                .temporal
                                .as_ref()
                                .and_then(|temporal| temporal.smt_encoding)
                                .unwrap_or_default(),
                        },
                        engines: subject.limits.engines,
                        replay: Box::new(|payload, cancel, output_owner| {
                            subject.replay(payload, cancel, output_owner)
                        }),
                    },
                    output_owner,
                    cancel,
                )?;
                Ok(report.map_report(|report| match report {
                    EngineReport::Model(model) => {
                        let over = model
                            .counterexample
                            .as_ref()
                            .and_then(|found| found.over_binding.as_ref())
                            .and_then(|instance| letters.instance_reference(instance));
                        super::reference_output::clause(
                            &system,
                            model,
                            over,
                            None,
                            Some(&output_claim),
                            cancel,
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
            input: self.input.clone(),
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
                meter: self.limits.subject.meter,
                emit: self.limits.subject.emit,
            },
        }
    }

    fn model_subject(&self) -> fsl_eval::model_subject::ModelSubject<'a> {
        fsl_eval::model_subject::ModelSubject {
            simulation: self.simulation(),
            proof_bounds: self.proof_bounds.clone(),
        }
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
        let name = clause_name(self.node).map_err(|_| fault("clause-name"))?;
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
                replay_wire(&inputs, shape, payload, output_owner)?.1
            }
            None => return replay_over(&inputs, shape, payload, output_owner),
        };
        let subject = fsl_replay::checked_subject(&self.simulation(), self.proof_bounds.clone())
            .ok_or_else(|| fault("checked-source-subject"))?;
        fsl_replay::replay_checked_source_model_trace(
            &subject,
            &envelope,
            inputs.stutter_closure,
            effective_identity_limits(self.temporal.as_ref(), &self.limits),
            inputs.cancel,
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
        return Err(ReplayRefusal::Cancelled(cause));
    }
    if cancel.poll() {
        return Err(match cancel.tripped() {
            Some(cause) => ReplayRefusal::Cancelled(cause),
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

/// FR-128's replay of `payload` over the same source and subject, for the
/// item `shape` names.
#[implements("FR-128-AC-13")]
#[implements("FR-128-AC-20", "FR-071-AC-34")]
pub(super) fn replay_over(
    inputs: &ReplayInputs<'_, '_>,
    shape: ReplayShape,
    payload: &TemporalCounterexample,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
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
        let (wire, target, envelope) = request_and_envelope_model_subject(
            WireParts {
                package,
                dependencies: super::request::dependency_wires(inputs.package),
                binding: inputs.binding,
                limits: inputs.limits,
                byte_provision: inputs.provision.wire_entries(),
                backend: inputs.backend,
                invocation: inputs.invocation,
                source_observation: inputs.source_observation,
            },
            &shape.occurrence,
            payload,
            output_owner,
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
    let (wire, envelope) = replay_wire(inputs, shape, payload, output_owner)?;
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
pub(crate) fn selected_model_subject_occurrence(
    input: &ModelCheckInput<'_>,
    package: &str,
) -> Option<OccurrenceKey> {
    input
        .model_selections
        .iter()
        .find(|selection| selection.identity == package)
        .and_then(|selection| fsl_semantics::check::model_root_key(selection).ok())
        .map(|root| {
            OccurrenceKey::new(
                root,
                filament_exact::Origin::new(filament_exact::Role::new("generated"), 0),
            )
        })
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

/// Preserve the checked acquisition's selections, deriving only model-owned rows
/// not already supplied by that acquisition.
pub(super) fn clock_selections(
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
pub(super) fn replay_wire<T: Clone + fsl_eval::simulation::SubjectTransition>(
    inputs: &ReplayInputs<'_, '_>,
    shape: ReplayShape,
    payload: &TemporalCounterexample<T>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<
    (
        ReplayRequestWire,
        WitnessEnvelope<TemporalCounterexample<T>>,
    ),
    ReplayRefusal,
> {
    let emission = crate::provider::emit_selected(
        inputs.package,
        &clock_selections(inputs.package, inputs.provision),
        inputs.limits.subject.emit,
    )
    .map_err(|_| ReplayRefusal::Fault(InternalFault::new("analyze", "package-emission")))?;
    replay_wire_over(inputs, &emission, shape, payload, output_owner)
}

/// [`replay_wire`] over an `emission` the caller already made, so a caller
/// that keeps the emitter's typed refusal makes the emission itself.
pub(super) fn replay_wire_over<T: Clone + fsl_eval::simulation::SubjectTransition>(
    inputs: &ReplayInputs<'_, '_>,
    emission: &fsl_package_base::Emission,
    shape: ReplayShape,
    payload: &TemporalCounterexample<T>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<
    (
        ReplayRequestWire,
        WitnessEnvelope<TemporalCounterexample<T>>,
    ),
    ReplayRefusal,
> {
    let package = read_package(emission.package().bytes(), inputs.limits)?;
    request_and_envelope(
        WireParts {
            package,
            dependencies: super::request::dependency_wires(inputs.package),
            binding: inputs.binding,
            limits: inputs.limits,
            byte_provision: inputs.provision.wire_entries(),
            backend: inputs.backend,
            invocation: inputs.invocation,
            source_observation: inputs.source_observation,
        },
        shape,
        payload,
        output_owner,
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
pub(crate) fn request_and_envelope<T: Clone + fsl_eval::simulation::SubjectTransition>(
    parts: WireParts<'_, '_>,
    shape: ReplayShape,
    payload: &TemporalCounterexample<T>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<
    (
        ReplayRequestWire,
        WitnessEnvelope<TemporalCounterexample<T>>,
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
    } = parts;
    let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
    let transcript = || Witness::parse(shape.transcript).map_err(|_| fault("transcript"));
    let wire = ReplayRequestWire {
        certificate: None,
        package,
        profile_selections: Vec::new(),
        dependencies,
        replay_target: shape.target.clone(),
        source: ReplaySource::Witness(transcript()?),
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
        accounting_limits: limits.subject.meter,
        stage_limits: limits.replay_stage_limits(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision,
        documents: super::replay_documents(binding, output_owner)?,
    };
    let envelope = replay_envelope(&shape, payload, limits, backend)?;
    Ok((wire, envelope))
}

/// FR-071-AC-34: construct the in-process request and envelope for a
/// model-derived item, preserving its model-owned obligation identity and
/// occurrence without creating an FR-323 target or invocation.
#[implements("FR-071-AC-34", "FR-128-AC-19")]
pub(crate) fn request_and_envelope_model_subject<
    T: Clone + fsl_eval::simulation::SubjectTransition,
>(
    parts: WireParts<'_, '_>,
    occurrence: &OccurrenceKey,
    payload: &TemporalCounterexample<T>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<
    (
        ReplayRequestWire,
        ModelSubjectTarget,
        WitnessEnvelope<TemporalCounterexample<T>>,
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
    } = parts;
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
        source: ReplaySource::ModelTrace,
        invocation: None,
        observation: None,
        source_invocation: None,
        obligation_identity: identity.clone(),
        backend: backend.to_owned(),
        state_environment: StateEnvironment::new(Vec::new()),
        accounting_limits: limits.subject.meter,
        stage_limits: limits.replay_stage_limits(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision,
        documents: super::replay_documents(binding, output_owner)?,
    };
    let envelope = WitnessEnvelope::reconstruct_model_subject(
        WitnessPacket {
            obligation_identity: Some(identity),
            occurrence_key: Some(occurrence.clone()),
            clause_node: Some(occurrence.node().clone()),
            replay_target: ReplayTargetMembers::default(),
            profile_selections: Some(Vec::new()),
            run_limits: Some(limits.subject.meter),
            declared_domains: Some(Vec::new()),
            backend: Some(backend.to_owned()),
            trace_position: Some(None),
            source: Some(EnvelopeSource::ModelTrace),
            family_payload: Some(payload.clone()),
        },
        limits.replay,
        target.clone(),
    )
    .map_err(|error| envelope_refusal(error, fault("model-subject-envelope")))?;
    Ok((wire, target, envelope))
}

/// The same bounded envelope for byte-request and retained source replay.
#[implements("FR-621-AC-31", "FR-128-AC-18")]
fn replay_envelope<T: Clone + fsl_eval::simulation::SubjectTransition>(
    shape: &ReplayShape,
    payload: &TemporalCounterexample<T>,
    limits: &AnalyzeLimits,
    backend: &'static str,
) -> Result<WitnessEnvelope<TemporalCounterexample<T>>, ReplayRefusal> {
    let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
    let transcript = || Witness::parse(shape.transcript).map_err(|_| fault("transcript"));
    let envelope = WitnessEnvelope::reconstruct(
        WitnessPacket {
            obligation_identity: Some(ObligationIdentity::new(shape.node.clone(), None, 0)),
            occurrence_key: Some(shape.occurrence.clone()),
            clause_node: Some(shape.node.clone()),
            replay_target: shape.members.clone(),
            profile_selections: Some(Vec::new()),
            run_limits: Some(limits.subject.meter),
            declared_domains: Some(Vec::new()),
            backend: Some(backend.to_owned()),
            trace_position: Some(None),
            source: Some(EnvelopeSource::Witness(transcript()?)),
            family_payload: Some(payload.clone()),
        },
        limits.replay,
    )
    .map_err(|error| envelope_refusal(error, fault("envelope")))?;
    Ok(envelope)
}

/// A complete retained declaration can replay from its immutable source;
/// it supplies no package bytes or admitted evaluation facts.
#[implements("FR-621-AC-31", "FR-128-AC-18")]
fn retained_replay_envelope(
    inputs: &ReplayInputs<'_, '_>,
    shape: &ReplayShape,
    payload: &TemporalCounterexample,
) -> Result<Option<WitnessEnvelope<TemporalCounterexample>>, ReplayRefusal> {
    let fsl_package::AnalysisEmission::GraphOnly { graph, .. } =
        crate::provider::emit_selected_for_analysis(
            inputs.package,
            &clock_selections(inputs.package, inputs.provision),
            inputs.limits.subject.emit,
        )
    else {
        return Ok(None);
    };
    match graph.identity(
        fsl_package::EmissionIdentityKind::Temporal,
        &shape.occurrence,
    ) {
        Ok(Some(_)) => replay_envelope(shape, payload, inputs.limits, inputs.backend).map(Some),
        Ok(None) | Err(_) => Ok(None),
    }
}

/// The `state_clause` target of a temporal clause: its declared name.
pub(super) fn clause_name(
    node: &CheckedTemporalClauseNode,
) -> Result<QualifiedName, ClauseItemRefusal> {
    let segment =
        Identifier::new(node.clause().name()).map_err(|_| ClauseItemRefusal::UnnamedClause)?;
    QualifiedName::new(vec![segment]).map_err(|_| ClauseItemRefusal::UnnamedClause)
}

/// What FR-217's replay of a protocol counterexample reads of the run: the
/// checked package, the subject binding, the shared limits, the source bytes,
/// and the protocol subject the counterexample was found over.
pub(crate) struct ProtocolReplayInputs<'r, 'a> {
    pub(crate) reference_budget: Option<ReferenceBudget>,
    pub(crate) package: &'a CheckedPackage,
    pub(crate) binding: &'r SubjectBinding<'a>,
    pub(crate) limits: &'r AnalyzeLimits,
    pub(crate) provision: &'r super::SourceProvision,
    pub(crate) subject: fsl_replay::ProtocolTraceSubject,
    /// The engine whose run the counterexample came from.
    pub(crate) backend: &'static str,
    /// The explicit caller-selected invocation identity for function replay.
    pub(crate) invocation: Option<&'r filament_semantic_value::value_path::InvocationDocumentRef>,
    /// The independently caller-selected source observation for function replay.
    pub(crate) source_observation: Option<&'r fsl_semantics::model::observation::DocumentRef>,
}

/// FR-217's replay of the protocol counterexample `payload` over the same
/// source and subject, for the item `shape` names: the protocol analogue of
/// [`replay_over`].
#[implements("FR-217-AC-10", "FR-071-AC-34", "FR-941-AC-8")]
#[implements(
    "FR-620-AC-17",
    "FR-620-AC-22",
    "FSpec-FR-323-AC-50",
    "FSpec-FR-207-AC-13"
)]
pub(crate) fn replay_protocol_over(
    inputs: &ProtocolReplayInputs<'_, '_>,
    shape: ReplayShape,
    payload: &TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
    let ReplayShape {
        target,
        members,
        node: identity,
        occurrence,
        transcript: text,
    } = shape;
    let emission = crate::provider::emit_selected(
        inputs.package,
        &clock_selections(inputs.package, inputs.provision),
        inputs.limits.subject.emit,
    )
    .map_err(|_| fault("package-emission"))?;
    let package = read_package(emission.package().bytes(), inputs.limits)?;
    if members.function.is_some() && ModelSubjectTarget::from_occurrence(&occurrence).is_some() {
        let (wire, target, envelope) = request_and_envelope_model_subject(
            WireParts {
                package,
                dependencies: super::request::dependency_wires(inputs.package),
                binding: inputs.binding,
                limits: inputs.limits,
                byte_provision: inputs.provision.wire_entries(),
                backend: inputs.backend,
                invocation: inputs.invocation,
                source_observation: inputs.source_observation,
            },
            &occurrence,
            payload,
            output_owner,
        )?;
        return fsl_replay::replay_protocol_trace_from_model_subject(
            wire,
            inputs.binding.packages,
            target,
            &inputs.subject,
            &envelope,
            inputs.reference_budget.clone(),
            inputs.limits.replay,
        );
    }
    let transcript = || Witness::parse(text).map_err(|_| fault("transcript"));
    let wire = ReplayRequestWire {
        certificate: None,
        package,
        profile_selections: Vec::new(),
        dependencies: super::request::dependency_wires(inputs.package),
        replay_target: target,
        source: ReplaySource::Witness(transcript()?),
        invocation: members
            .function
            .is_some()
            .then(|| inputs.invocation.cloned())
            .flatten(),
        observation: members
            .function
            .as_ref()
            .and(inputs.source_observation)
            .map(
                |source| filament_semantic_value::value_path::ObservationIdentity {
                    authority: source.authority.clone(),
                    identity: source.identity.clone(),
                },
            ),
        source_invocation: members
            .function
            .is_some()
            .then(|| inputs.invocation.cloned())
            .flatten(),
        obligation_identity: ObligationIdentity::new(identity.clone(), None, 0),
        backend: inputs.backend.to_owned(),
        state_environment: StateEnvironment::new(Vec::new()),
        accounting_limits: inputs.limits.subject.meter,
        stage_limits: inputs.limits.replay_stage_limits(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: inputs.provision.wire_entries(),
        documents: super::replay_documents(inputs.binding, output_owner)?,
    };
    let envelope = WitnessEnvelope::reconstruct(
        WitnessPacket {
            obligation_identity: Some(ObligationIdentity::new(identity.clone(), None, 0)),
            occurrence_key: Some(occurrence),
            clause_node: Some(identity),
            replay_target: members,
            profile_selections: Some(Vec::new()),
            run_limits: Some(inputs.limits.subject.meter),
            declared_domains: Some(Vec::new()),
            backend: Some(inputs.backend.to_owned()),
            trace_position: Some(None),
            source: Some(EnvelopeSource::Witness(transcript()?)),
            family_payload: Some(payload.clone()),
        },
        inputs.limits.replay,
    )
    .map_err(|error| envelope_refusal(error, fault("envelope")))?;
    fsl_replay::replay_protocol_trace_with_temporal_selections(
        wire,
        inputs.binding.packages,
        &inputs.subject,
        &envelope,
        inputs.reference_budget.clone(),
        &clock_selections(inputs.package, inputs.provision),
        inputs.limits.replay,
    )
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
    proof_bounds: Vec<fsl_foundation::bound::ProofBound>,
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
        )
    }

    /// The package clause subject with the run's caller-selected invocation
    /// identity for a function-target protocol replay.
    #[implements("FR-620-AC-17")]
    pub fn new_with_invocation(
        inputs: super::PackageItemInputs<'a>,
        claim: &OccurrenceKey,
        run: ClauseExplorationLimits,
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
        let (source_clause, facts) = package
            .temporal_clause_with_source(
                claim,
                filament_semantic_value::checking::CheckingLimits::default().nodes(),
            )
            .map_err(ClauseItemRefusal::from)?;
        let identity = fsl_replay::ClauseIdentity::of_admitted(package.package(), &source_clause)
            .map_err(|_| ClauseItemRefusal::UnknownClause)?;
        named(source_clause.name())?;
        Ok(Self {
            input,
            source_clause,
            facts,
            key: key.clone(),
            occurrence: identity.occurrence().clone(),
            binding,
            limits,
            run,
            proof_bounds: Vec::new(),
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
    pub fn configured(mut self, temporal: super::TemporalItem) -> Self {
        self.proof_bounds.clone_from(&temporal.proof_bounds);
        self.temporal = Some(temporal);
        self
    }

    /// Run this authored clause over its package protocol form when the
    /// request's subject selects a protocol.
    pub(super) fn protocol_item(
        self,
        index: RequestIndex,
        protocol: ProtocolBinding,
    ) -> AnalyzeItem<'a> {
        PackageProtocolWork {
            input: self.input,
            clause: Some(self.source_clause),
            key: self.key,
            occurrence: self.occurrence,
            binding: self.binding,
            limits: self.limits,
            form: self.temporal.unwrap_or_default(),
            package_bytes: self.package_bytes,
            supply: self.supply,
            protocol,
            invocation: self.invocation,
            source_observation: self.source_observation,
        }
        .item(index)
    }

    /// The native EN-6 item over the package clause and its admitted model time.
    #[implements("FR-632-AC-1", "FR-940-AC-6", "FR-850-AC-2")]
    pub(super) fn zone_item(self, index: RequestIndex) -> AnalyzeItem<'a> {
        use super::items::{settle_zone_item_with_claim, TimedItem};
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
                let Some(binding) = subject.facts.time_binding() else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                };
                let form = subject.temporal.clone().unwrap_or_default();
                let simulation = subject.simulation();
                let system = match owned_model(simulation.clone(), Some(&form), &subject.limits) {
                    Ok(system) => system.with_proof_bounds(&subject.proof_bounds),
                    Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                };
                let max_clocks = form.max_clocks.unwrap_or(DEFAULT_MAX_CLOCKS);
                let timed = match TimedSystem::with_max_clocks(&system, binding.model(), max_clocks)
                {
                    Ok(timed) => timed,
                    Err(refusal) => return Ok(EngineReport::Refused(subject_refusal(&refusal))),
                };
                let Ok(letters) = system.package_clause_letters_for_use_with_identity(
                    &subject.source_clause,
                    &subject.occurrence,
                    system.identity_limits(),
                ) else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                };
                let Some(certificate_subject) =
                    fsl_replay::checked_subject(&simulation, Vec::new())
                else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                };
                let report = settle_zone_item_with_claim(
                    request_index,
                    TimedItem {
                        request: ZoneCheckRequest {
                            subject: &timed,
                            item: ZoneCheckItem::Clause {
                                clause: &subject.source_clause,
                                letters: &letters,
                            },
                            obligation: ItemObligation {
                                subject: (),
                                kind: ObligationKind::Authored(subject.occurrence.clone()),
                                reductions: ObligationReductions::default(),
                            },
                            limits: zone_limits(&zone_bounds(&form, subject.limits.engines)),
                            reductions: &form.reductions,
                        },
                        certificate: fsl_replay::ZoneCertificateRequest {
                            subject: certificate_subject,
                            package_provision: Ok(None),
                            model: binding.model(),
                            max_clocks,
                            item: fsl_replay::CertifiedItem::Clause {
                                claim: subject.occurrence.clone(),
                            },
                        },
                        certificate_limits: certificate_limits(&subject.limits.engines),
                        replay: Box::new(|payload, cancel, output_owner| {
                            subject.replay_with_timing(
                                payload,
                                subject.replay_timing(),
                                cancel,
                                output_owner,
                            )
                        }),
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
        let claim = self.occurrence.clone();
        let output_claim = claim.clone();
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            CLAUSE_FAMILY,
            Mode::Bounded,
            en1::BACKEND_ID,
            move |cancel, _engine, _claim, _diagnostic, output_owner| {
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
                let system = match owned_model(
                    subject.simulation(),
                    subject.temporal.as_ref(),
                    &subject.limits,
                ) {
                    Ok(system) => system.with_proof_bounds(&subject.proof_bounds),
                    Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                };
                let Ok(letters) = system.package_clause_letters_for_use_with_identity(
                    &subject.source_clause,
                    &subject.occurrence,
                    system.identity_limits(),
                ) else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                };
                let item = || ModelCheckItem::Clause {
                    clause: &subject.source_clause,
                    letters: &letters,
                };
                let Some(mut certificate_subject) =
                    super::checked_model_subject(&subject.model_subject())
                else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                };
                certificate_subject.binding.universe_selectors =
                    subject.binding.universe_selectors.clone();
                let report = settle_model_item(
                    index,
                    ModelItem {
                        request: ModelCheckRequest {
                            fingerprint: subject.limits.model_check_search.fingerprint,
                            spill_memory_ceiling_bytes: subject
                                .limits
                                .model_check_search
                                .spill_memory_ceiling_bytes,
                            workers: 1,
                            temporal_clock_selections: &[],
                            subject: subject.model_subject(),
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
                        certificate: CertificateRequest {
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
                        },
                        engines: subject.limits.engines,
                        replay: Box::new(|payload, cancel, output_owner| {
                            subject.replay(payload, cancel, output_owner)
                        }),
                    },
                    output_owner,
                    cancel,
                )?;
                let report = match letters.take_use_failure() {
                    Some(failure) => {
                        super::reference_output::consuming_use(report, failure, &subject.occurrence)
                    }
                    None => report,
                };
                Ok(report.map_report(|report| match report {
                    EngineReport::Model(model) => {
                        let over = model
                            .counterexample
                            .as_ref()
                            .and_then(|found| found.over_binding.as_ref())
                            .and_then(|instance| letters.instance_reference(instance));
                        super::reference_output::clause(
                            &system,
                            model,
                            over,
                            None,
                            Some(&output_claim),
                            cancel,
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
            input: self.input.clone(),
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
                meter: self.limits.subject.meter,
                emit: self.limits.subject.emit,
            },
        }
    }

    fn model_subject(&self) -> fsl_eval::model_subject::ModelSubject<'a> {
        fsl_eval::model_subject::ModelSubject {
            simulation: self.simulation(),
            proof_bounds: self.proof_bounds.clone(),
        }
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

    /// FR-128's replay of `payload` over the package bytes and the handoff
    /// supply: the request carries the package and the subject's documents
    /// and no source provision.
    #[implements("FR-128-AC-20")]
    fn replay(
        &self,
        payload: &TemporalCounterexample,
        cancel: &filament_exact::Cancel,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        self.replay_with_timing(payload, None, cancel, output_owner)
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
        let fault =
            |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
        let name = named(self.source_clause.name()).map_err(|_| fault("clause-name"))?;
        let package = read_package(self.package_bytes, &self.limits)?;
        let (wire, envelope) = request_and_envelope(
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
            },
            ReplayShape {
                target: RequestTargetWire::state_clause(name.clone()),
                members: ReplayTargetMembers::state_clause(name),
                node: self.key.clone(),
                occurrence: self.occurrence.clone(),
                transcript: CLAUSE_TRANSCRIPT,
            },
            payload,
            output_owner,
        )?;
        fsl_replay::replay_model_trace_from_package(
            wire,
            self.binding.packages,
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
            replay_budget(&self.input),
            self.limits.replay,
            cancel,
        )
    }
}

/// The package-native protocol item over either an authored temporal clause
/// or a derived protocol freedom item.
struct PackageProtocolWork<'a> {
    input: ModelCheckInput<'a>,
    clause: Option<filament_checked::model::temporal::CheckedTemporalClause>,
    key: filament_exact::NodeKey,
    occurrence: OccurrenceKey,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    form: TemporalItem,
    package_bytes: &'a [u8],
    supply: fsl_replay::HandoffSupply<'a>,
    protocol: ProtocolBinding,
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
) -> AnalyzeItem<'a> {
    let PackageProtocolSelection {
        claim,
        protocol_key,
        form,
        protocol,
        index,
        invocation,
        source_observation,
    } = selection;
    PackageProtocolWork {
        input: package.input(),
        clause: None,
        key: protocol_key,
        occurrence: claim.clone(),
        binding,
        limits,
        form: form.clone(),
        package_bytes,
        supply,
        protocol,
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
                let program = match PackageProtocolProgram::new(
                    &self.input,
                    &self.protocol.protocol,
                    &self.protocol.memory,
                ) {
                    Ok(program) => program,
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
                    Err(fsl_eval::simulation::protocol::PackageProgramRefusal::Correlation {
                        node,
                    }) => {
                        let mut detail = serde_json::Map::new();
                        detail.insert("fact".to_owned(), serde_json::json!("correlation"));
                        detail.insert("node".to_owned(), serde_json::json!(node));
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
                    Err(fsl_eval::simulation::protocol::PackageProgramRefusal::RoleLifetime {
                        node,
                        lifetime,
                    }) => {
                        let mut detail = serde_json::Map::new();
                        detail.insert(
                            "fact".to_owned(),
                            serde_json::json!("replicated-role-lifetime"),
                        );
                        detail.insert("node".to_owned(), serde_json::json!(node));
                        detail.insert("lifetime".to_owned(), serde_json::json!(lifetime));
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
                            super::items::package_parameter_type_refusal(&package, &node, &failure),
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
                    let repeat = self.input.package_owner().and_then(|owner| {
                        program.form.controls.iter().find(|control| {
                            control.operation
                                == fsl_package::protocol_view::ControlOperation::Repeat
                                && owner
                                    .package()
                                    .node_key(&control.node.node_id)
                                    .as_ref()
                                    == Some(self.occurrence.node())
                        })
                    });
                    match repeat.map(|control| control.id) {
                        Some(repeat) => Some(repeat),
                        None => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                    }
                } else { None };
                drop(program);
                let simulation = self.simulation();
                let system = match owned_model(simulation.clone(), Some(&self.form), &self.limits) {
                    Ok(system) => system,
                    Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                };
                let clause_letters = match self.clause.as_ref() {
                    Some(clause) => match system.package_clause_letters_for_use_with_identity(clause, &self.occurrence, system.identity_limits()) {
                        Ok(letters) => Some(letters),
                        Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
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
                let make_subject = || ProtocolSubject {
                    model: ModelSubject {
                        simulation: self.simulation(),
                        proof_bounds: self.form.proof_bounds.clone(),
                    },
                    protocol: self.protocol.protocol.clone(),
                    over: over.clone(),
                    roles: self.protocol.roles.clone(),
                    capacities: self.protocol.capacities.clone(),
                    memory: resolved_memory.clone(),
                };
                let run_subject = make_subject();
                let certificate_subject = make_subject();
                let request = ProtocolCheckRequest {
                    fingerprint: self.limits.model_check_search.fingerprint,
                    spill_memory_ceiling_bytes: self
                        .limits
                        .model_check_search
                        .spill_memory_ceiling_bytes,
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
                let Some(certificate) = crate::model_check::protocol_certificate_request(certificate_subject, &[], make_item(), self.form.max_store_buffer, self.form.max_messages, self.form.max_live_instances, Some(&self.occurrence)) else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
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
                let replay = Box::new(|payload: &TemporalCounterexample<ProtocolTransition>, output_owner: &mut fsl_foundation::budget::OutputAdmission| {
                    self.replay(&trace, payload, loop_repeat, output_owner)
                });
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
                    index,
                    Capability::TemporalSatisfaction,
                    engine,
                    claim,
                    ProtocolItem {
                        request,
                        certificate,
                        engines: self.limits.engines,
                        replay,
                    },
                    None,
                    &self.form.reductions,
                    output_owner,
                    cancel,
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
            input: self.input.clone(),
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
                meter: self.limits.subject.meter,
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
    fn replay(
        &self,
        trace: &ProtocolTraceSubject,
        payload: &TemporalCounterexample<ProtocolTransition>,
        loop_repeat: Option<filament_checked::model::protocol::ProtocolNodeId>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let fault =
            |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
        let package = read_package(self.package_bytes, &self.limits)?;
        if self.clause.is_none()
            && !matches!(payload.kind, fsl_replay::CounterexampleKind::LoopProof(_))
        {
            let occurrence =
                selected_model_subject_occurrence(&self.input, &trace.over.population.package)
                    .ok_or_else(|| fault("model-subject-root"))?;
            let (wire, target, envelope) = request_and_envelope_model_subject(
                WireParts {
                    package,
                    dependencies: Vec::new(),
                    binding: &self.binding,
                    limits: &self.limits,
                    byte_provision: Vec::new(),
                    backend: en1::BACKEND_ID,
                    invocation: self.invocation.as_ref(),
                    source_observation: None,
                },
                &occurrence,
                payload,
                output_owner,
            )?;
            return replay_protocol_trace_from_model_subject_package(
                wire,
                self.binding.packages,
                target,
                self.supply,
                trace,
                &envelope,
                replay_budget(&self.input),
                self.limits.replay,
            );
        }
        let replay_occurrence = match loop_repeat {
            Some(repeat) => OccurrenceKey::new(
                self.key.clone(),
                filament_exact::Origin::new(
                    filament_exact::Role::new("repeat"),
                    u64::try_from(repeat.index())
                        .map_err(|_| fault("package-loop-proof-repeat-ordinal"))?,
                ),
            ),
            None => self.occurrence.clone(),
        };
        let shape = match self.clause.as_ref() {
            Some(clause) => {
                let name = named(clause.name()).map_err(|_| fault("clause-name"))?;
                ReplayShape {
                    target: RequestTargetWire::state_clause(name.clone()),
                    members: ReplayTargetMembers::state_clause(name),
                    node: self.key.clone(),
                    occurrence: replay_occurrence.clone(),
                    transcript: CLAUSE_TRANSCRIPT,
                }
            }
            None => {
                let target = derived_target().ok_or_else(|| fault("derived-target"))?;
                ReplayShape {
                    target: RequestTargetWire::function(target.clone(), replay_occurrence.clone()),
                    members: ReplayTargetMembers::function(target),
                    node: self.key.clone(),
                    occurrence: replay_occurrence.clone(),
                    transcript: if self.form.item_kind == fsl_route::request::ItemKind::RaceFreedom
                    {
                        "<<<assertion|model_check|race|>>>"
                    } else {
                        "<<<assertion|model_check|deadlock|>>>"
                    },
                }
            }
        };
        if matches!(payload.kind, fsl_replay::CounterexampleKind::LoopProof(_)) {
            let model_root = self
                .input
                .package_owner()
                .and_then(|owner| {
                    owner
                        .package()
                        .model_selections()
                        .iter()
                        .find_map(|selection| {
                            let root = fsl_semantics::check::model_root_key(selection).ok()?;
                            self.binding
                                .universes
                                .iter()
                                .any(|universe| {
                                    universe.population.package.as_str() == root.package()
                                })
                                .then_some(root)
                        })
                })
                .ok_or_else(|| fault("package-loop-proof-model-root"))?;
            let model_occurrence = OccurrenceKey::generated(model_root);
            let (wire, target, envelope) = request_and_envelope_model_subject(
                WireParts {
                    package,
                    dependencies: Vec::new(),
                    binding: &self.binding,
                    limits: &self.limits,
                    byte_provision: Vec::new(),
                    backend: en1::BACKEND_ID,
                    invocation: self.invocation.as_ref(),
                    source_observation: self.source_observation.as_ref(),
                },
                &model_occurrence,
                payload,
                output_owner,
            )?;
            return fsl_replay::replay_protocol_model_subject_from_package(
                wire,
                self.binding.packages,
                target,
                &replay_occurrence,
                self.supply,
                trace,
                &envelope,
                replay_budget(&self.input),
                self.limits.replay,
            );
        }
        let (wire, envelope) = request_and_envelope(
            WireParts {
                package,
                dependencies: Vec::new(),
                binding: &self.binding,
                limits: &self.limits,
                byte_provision: Vec::new(),
                backend: en1::BACKEND_ID,
                invocation: self.invocation.as_ref(),
                source_observation: self.source_observation.as_ref(),
            },
            shape,
            payload,
            output_owner,
        )?;
        replay_protocol_trace_from_package(
            wire,
            self.binding.packages,
            self.supply,
            trace,
            &envelope,
            replay_budget(&self.input),
            self.limits.replay,
        )
    }
}

/// The `state_clause` target of a checked temporal clause: its name.
fn named(name: &str) -> Result<QualifiedName, ClauseItemRefusal> {
    let segment = Identifier::new(name).map_err(|_| ClauseItemRefusal::UnnamedClause)?;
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
        let subject = crate::counter::subject(
            &package,
            &documents,
            initial,
            &["a"],
            crate::counter::UNLIMITED,
        );
        let defaults = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let baseline = owned_model(subject.simulation.clone(), None, &defaults)
            .expect("the counter model admits");
        let state = baseline
            .try_initial()
            .expect("the initial states construct")
            .into_iter()
            .next()
            .expect("one root");
        let expected = baseline
            .encoded_state_key(&state, baseline.identity_limits())
            .expect("the complete canonical root");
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
            let system = owned_model(subject.simulation.clone(), temporal.as_ref(), &limits)
                .expect("the owned item model admits");
            assert_eq!(system.identity_limits().input_bytes, selected);
            let result = system.encoded_state_key(&state, system.identity_limits());
            if selected >= exact {
                assert_eq!(result.expect("the complete key fits"), expected);
            } else {
                let Err(EncodingRefusal::Limit(limit)) = result else {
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
    fn protocol_replay_emission_keeps_the_output_limit_typed() {
        use fsl_replay::spine::{check, parse, select, DependencyInput, ParseRequest, SpineLimits};
        let model = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../tests/fixtures/spine-model.semantic-ir.json"
        ));
        let packages = fsl_model_intake::package_input([model.as_slice()])
            .expect("the existing Widget model admits");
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
        let cancel = filament_exact::Cancel::new();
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
        .expect("the source parses")
        .into_value();
        let models = select(&parsed, &packages, spine.model, &cancel)
            .expect("the fixture model is selected")
            .into_value();
        let checked = check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "replay-limit".to_owned(),
                &models,
                &DependencyInput::default(),
                spine,
                &cancel,
            ),
        )
        .expect("the real source passes checking")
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
        let fault = super::super::protocol_item::replay_emission(&inputs, &unavailable)
            .expect_err("a ten byte output limit refuses the package emission");
        assert!(matches!(fault, ReplayRefusal::Fault(_)));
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
        let packages = fsl_model_intake::package_input([model.as_slice()])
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
        let cancel = filament_exact::Cancel::new();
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
        let models = select(&parsed, &packages, spine.model, &cancel)
            .expect("the fixture model is selected")
            .into_value();
        let checked = check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "replay-clock".to_owned(),
                &models,
                &DependencyInput::default(),
                spine,
                &cancel,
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
        let mut replay_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: limits.subject.meter.work_units,
                output_bytes: fsl_package_base::internal::emit_limit_values(&limits.subject.emit).0,
            },
        );
        let output_owner = &mut replay_owner;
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
        let occurrence = OccurrenceKey::declaration(anchor.clone());
        let target =
            super::super::derived_item::derived_target().expect("the existing derived target");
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
        let (wire, _) = replay_wire(
            &inputs,
            ReplayShape {
                target: RequestTargetWire::function(target.clone(), occurrence.clone()),
                members: ReplayTargetMembers::function(target),
                node: anchor.clone(),
                occurrence,
                transcript: "<<<assertion|model_check|deadlock|>>>",
            },
            &payload,
            output_owner,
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
        let graph = fsl_package::wire_id::WireGraph::read_package_bytes(bytes)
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
