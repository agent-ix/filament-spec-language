// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer-owned finite replay settlement over raw engine findings.
pub(crate) use engine::{
    ClaimReport, Claimed, FiniteReplayLimits, FiniteReplayReport, PackageFiniteReplay,
    RefutedClaim, ReplayFault, ReplaySubject, ReplayVerdict, RequiredClause, SuppliedTrace,
    TraceDefect, TraceReadError, UndefinedStep,
};
use filament_checked::model::protocol::CheckedProtocol;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::{Identifier, SemanticStop, Stop};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_engine_protocol::protocol_analysis::finite_replay as engine;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelInstance, ModelLetters, ProtocolSubject};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{live_instance_bound, over_reference, ProtocolTransition};
use fsl_foundation::QualifiedName;
use fsl_package::AnalysisView;
use fsl_replay::outcome::ProtocolWire;
use fsl_replay::shared_wire::StateLocus;
use fsl_replay::{
    CounterexampleKind, ModelCheckItem, ModelCheckOutcome, ModelTraceSubject, ProtocolTraceSubject,
    ReplayTargetMembers, RequestTargetWire, SubjectBinding, TemporalCounterexample, UndefinedLocus,
};
use ix_trace_rs::implements;
use serde_json::Value;

type ProtocolRecord = fsl_replay::ModelCheckRecord<ProtocolTransition>;

/// Read before diagnostic selection so only valid traces require a grant.
/// The trace's bytes are held under the route's storage for as long as the
/// trace.
#[implements("FR-941-AC-14", "FR-941-AC-15", "FR-941-AC-16")]
pub(crate) fn admit_trace(
    exec: &EvalContext<'_>,
    binding: &SubjectBinding<'_>,
    reference: Option<&fsl_semantics::model::observation::DocumentRef>,
) -> Result<SuppliedTrace, TraceReadError> {
    let bytes = reference
        .and_then(|reference| binding.snapshots.get(reference))
        .ok_or_else(|| TraceReadError::Defect(TraceDefect::unreadable()))?;
    SuppliedTrace::read(bytes, exec)
}

/// A kernel stop of the route as a replay fault: a cancellation keeps its own
/// cause, every other stop is carried unchanged.
fn stopped<S>(stop: Stop) -> ReplayFault<S> {
    match stop {
        Stop::Cancelled { cause } => ReplayFault::Cancelled(cause),
        stop => ReplayFault::Kernel(stop),
    }
}

/// The one-segment qualified name of a clause. A spelling that is not an
/// identifier broke the checked clause's invariant; a stop of the route is
/// carried.
fn clause_name<S>(name: &str, exec: &EvalContext<'_>) -> Result<QualifiedName, ReplayFault<S>> {
    let identifier = Identifier::construct(name.to_owned(), exec.bounds(), exec.builder())
        .map_err(|stop| match stop {
            Stop::Semantic(SemanticStop::InvalidIdentifier) => ReplayFault::Broken,
            stop => stopped(stop),
        })?;
    QualifiedName::new(vec![identifier]).map_err(|_| ReplayFault::Broken)
}

/// The generated occurrence of the model root of the selected domain package
/// `package`: `None` when no selection names it or its root key does not
/// build; a stop of the route is carried.
fn model_root_occurrence<S>(
    selections: &[filament_checked::model::domain_package::DomainPackageRef],
    package: &str,
    exec: &EvalContext<'_>,
) -> Result<Option<OccurrenceKey>, ReplayFault<S>> {
    let Some(selection) = selections
        .iter()
        .find(|selection| selection.identity == package)
    else {
        return Ok(None);
    };
    let root = match fsl_semantics::check::model_root_key(selection, exec.bounds(), exec.builder())
    {
        Ok(root) => root,
        Err(Stop::Semantic(_)) => return Ok(None),
        Err(stop) => return Err(stopped(stop)),
    };
    OccurrenceKey::generated(root, exec.bounds(), exec.builder())
        .map(Some)
        .map_err(stopped)
}

pub(crate) enum FiniteReplayAcquisition<'a> {
    Source(&'a super::item::FiniteReplayMaterializer<'a>),
    Package(&'a super::item::PackageFiniteReplayMaterializer<'a>),
}
impl<'a> FiniteReplayAcquisition<'a> {
    fn data(
        &self,
        shape: FiniteReplayShape,
        occurrence: Option<OccurrenceKey>,
    ) -> Result<fsl_replay::TraceReplayData<'a>, fsl_replay::ReplayRefusal> {
        let shape = crate::analyze::ReplayShape {
            target: shape.target,
            members: shape.members,
            node: occurrence
                .as_ref()
                .map_or(shape.node, |key| key.node().clone()),
            occurrence: occurrence.unwrap_or(shape.occurrence),
            transcript: shape.transcript,
        };
        match self {
            Self::Source(source) => crate::analyze::trace_replay_data(
                fsl_replay::TraceReplayRoute::Source {
                    bytes: source.provision.wire_entries(),
                    dependencies: crate::source_acquisition::dependency_wires(source.package),
                    emission_selections: crate::source_acquisition::acquire_clock_selections(
                        source.package,
                        source.provision,
                    ),
                },
                source.binding,
                source.limits,
                shape,
                source.backend,
                source.invocation,
                source.source_observation,
            ),
            Self::Package(package) => crate::analyze::trace_replay_data(
                fsl_replay::TraceReplayRoute::Package {
                    bytes: package.bytes,
                    supply: package.supply,
                },
                package.binding,
                package.limits,
                shape,
                super::manifest::BACKEND_ID,
                package.invocation,
                package.source_observation,
            ),
        }
    }
}
struct NativeEvaluation;
impl engine::FiniteReplayEvaluator for NativeEvaluation {
    type Evaluation = Result<fsl_replay::ProtocolTraceEnd, fsl_replay::ReplayRefusal>;
    type Error = fsl_replay::ModelCheckSettlementError;

    #[implements("FR-941-AC-4", "FR-941-AC-16")]
    fn evaluate<M: fsl_eval::simulation::protocol::MemoryModel>(
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        payload: &fsl_replay::TemporalCounterexample<
            fsl_eval::simulation::protocol::ProtocolTransition,
        >,
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
        letters: &fsl_eval::simulation::model::ClauseLetters<'_, '_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self::Evaluation, fsl_eval::automaton::PolicyStateError> {
        fsl_replay::evaluate_protocol_trace(system, payload, clause, letters, ctx)
    }

    #[implements("FR-941-AC-4")]
    fn finish_evaluation(
        evaluated: Self::Evaluation,
    ) -> Result<
        Result<
            (
                Result<fsl_eval::temporal::TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
                Option<(u64, fsl_replay::UndefinedLocus)>,
            ),
            fsl_eval::simulation::ExpansionStop,
        >,
        engine::FiniteReplayEvaluationError,
    > {
        super::item::finite_replay_evaluation(evaluated)
    }
}
/// The replay transcript a finite-replay counterexample carries: the claim's
/// own, with no values (FR-128).
const TRANSCRIPT: &str = "<<<assertion|model_check|clause|>>>";

/// The replay target and claim identity the analyzer adapter must materialize
/// for a protocol counterexample.
pub(crate) struct FiniteReplayShape {
    pub target: RequestTargetWire,
    pub members: ReplayTargetMembers,
    pub node: filament_exact::NodeKey,
    pub occurrence: OccurrenceKey,
    pub transcript: &'static str,
}

/// FR-941 "Undefined steps": the `where` of the undefined expression the
/// counterexample names, `{position, state_key, locus, node}`.
fn undefined_where(counterexample: &TemporalCounterexample<ProtocolTransition>) -> Option<Value> {
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        return None;
    };
    let site = &evaluation.site;
    let (locus, node) = match &site.locus {
        UndefinedLocus::Protocol(node) => ("protocol", Some(node.clone())),
        UndefinedLocus::Contract(clause) => ("contract", Some(clause.clone())),
        _ => ("expression", None),
    };
    let mut at = serde_json::json!({
        "position": site.position,
        "state_key": StateLocus::from(&site.state_key),
        "locus": locus,
    });
    if let (Some(node), Some(members)) = (node, at.as_object_mut()) {
        members.insert("node".to_owned(), Value::String(node));
    }
    Some(at)
}

/// Everything a finite-replay item needs once its trace has been read.
pub(crate) struct Run<'a, 'b> {
    pub binding: &'b SubjectBinding<'a>,
    pub limits: &'b FiniteReplayLimits,
    pub protocol: &'a CheckedProtocol,
    pub subject: &'b ReplaySubject<'a, 'b>,
}

impl Run<'_, '_> {
    /// Settle `counterexample`, found with the protocol's `over` bound to
    /// `over`, for the required `clause` (`None` for a protocol expression
    /// undefined at a replayed state), as an EN-1 record over the protocol
    /// subject whose replay is FR-217's.
    #[implements("FR-941-AC-4", "FR-941-AC-5")]
    #[implements("FR-1051-AC-42", "FR-1051-AC-43")]
    fn refute(
        &self,
        over: ModelInstance,
        counterexample: TemporalCounterexample<ProtocolTransition>,
        clause: Option<&CheckedTemporalClauseNode>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
        exec: &mut EvalContext<'_>,
        acquisition: &FiniteReplayAcquisition<'_>,
    ) -> Result<RefutedClaim<ProtocolRecord>, ReplayFault<fsl_replay::ModelCheckSettlementError>>
    {
        let subject = self
            .subject
            .subject::<fsl_replay::ModelCheckSettlementError>(over.clone())?;
        let roles: Vec<(String, String)> = subject
            .roles
            .iter()
            .map(|binding| (binding.role.clone(), binding.model.clone()))
            .collect();
        let _trace_subject = ProtocolTraceSubject {
            model: ModelTraceSubject {
                timed: None,
                initial: self.binding.initial.clone(),
                universes: self.binding.universes.clone(),
                expansion: self.limits.subject.expansion,
                stutter_closure: false,
            },
            protocol: self.protocol.name().to_owned(),
            over: over.clone(),
            roles: subject.roles.clone(),
            capacities: Vec::new(),
            memory: subject.memory.clone(),
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
        };
        let model = ModelSystem::new(self.subject.simulation(), exec)
            .map_err(|failure| ReplayFault::Admission(Box::new(failure)))?
            .with_identity_limits(self.limits.model_check.identity);
        let clause_letters = match clause {
            Some(node) => Some(
                model
                    .clause_letters(node, exec)
                    .map_err(ReplayFault::letters)?,
            ),
            None => None,
        };
        let item = match (&clause_letters, clause) {
            (Some(letters), Some(node)) => ModelCheckItem::Clause {
                clause: node.clause(),
                letters,
            },
            _ => ModelCheckItem::DeadlockFreedom,
        };
        let certificate = crate::model_check::protocol_certificate_request(
            self.subject
                .subject::<fsl_replay::ModelCheckSettlementError>(over.clone())?,
            &[],
            item,
            None,
            None,
            None,
            None,
        )
        .ok_or(ReplayFault::Broken)?;
        let shape = match clause {
            Some(node) => {
                let name = clause_name(node.clause().name(), exec)?;
                FiniteReplayShape {
                    target: RequestTargetWire::state_clause(name.clone()),
                    members: ReplayTargetMembers::state_clause(name),
                    node: node.identity().clone(),
                    occurrence: OccurrenceKey::new(node.identity().clone(), node.claim().clone()),
                    transcript: TRANSCRIPT,
                }
            }
            None => {
                let occurrence = model_root_occurrence(
                    &self.subject.input.model_selections,
                    &over.population.package,
                    exec,
                )?
                .ok_or(ReplayFault::Broken)?;
                let target = self
                    .limits
                    .derived_target
                    .clone()
                    .ok_or(ReplayFault::Broken)?;
                FiniteReplayShape {
                    target: RequestTargetWire::function(target.clone(), occurrence.clone()),
                    members: ReplayTargetMembers::function(target),
                    node: occurrence.node().clone(),
                    occurrence,
                    transcript: TRANSCRIPT,
                }
            }
        };
        let outcome = ModelCheckOutcome::Violated {
            counterexample: Box::new(counterexample),
            stats: Default::default(),
        };
        let record = fsl_replay::settle_protocol_check(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                certificate: &certificate,
                limits: &self.limits.model_check,
                cancel: exec.bounds().cancel(),
                replay: acquisition.data(shape, None),
            },
            output_owner,
        );
        let record = record.map_err(|error| ReplayFault::Settlement(Box::new(error)))?;
        let on_each = self.protocol_activates_on_each();
        let over = match record.counterexample() {
            Some(_) => {
                over_reference(self.subject.simulation(), self.protocol.name(), &over, exec)
                    .map_err(ReplayFault::Stopped)?
            }
            None => None,
        };
        let wire = over.map(|over| ProtocolWire {
            protocol: self.protocol.name().to_owned(),
            over,
            roles,
            capacities: Vec::new(),
            max_live_instances: on_each.then_some(live_instance_bound(None)),
        });
        Ok(RefutedClaim {
            record: Box::new(record),
            subject: wire,
        })
    }

    fn protocol_activates_on_each(&self) -> bool {
        fsl_eval::simulation::protocol::activates_on_each(self.protocol)
    }
}

#[implements("FR-731-AC-3", "FR-941-AC-3")]
fn replay_declined<R>(
    position: Option<usize>,
    path: Option<String>,
    related: Option<(String, String)>,
) -> FiniteReplayReport<R> {
    FiniteReplayReport::Declined {
        cause: "invalid-value",
        position,
        path,
        related,
    }
}

/// Execute an admitted finite trace and return only engine-owned outcomes.
#[implements("FSpec-FR-520-AC-11", "FR-620-AC-22")]
#[implements("FR-941-AC-14", "FR-941-AC-16")]
#[implements("FR-731-AC-3")]
pub(crate) fn replay_trace(
    run: &Run<'_, '_>,
    trace: &SuppliedTrace,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    exec: &mut EvalContext<'_>,
    acquisition: &FiniteReplayAcquisition<'_>,
) -> Result<FiniteReplayReport<ProtocolRecord>, ReplayFault<fsl_replay::ModelCheckSettlementError>>
{
    let subject = run.subject;
    let verdict = subject.replay::<NativeEvaluation>(trace, exec)?;
    Ok(match verdict {
        ReplayVerdict::Replayed(steps) => {
            FiniteReplayReport::Replayed(u64::try_from(steps).unwrap_or(u64::MAX))
        }
        ReplayVerdict::StaleStep { position, related } => {
            replay_declined(Some(position), None, related)
        }
        ReplayVerdict::NoInitialState => {
            replay_declined(None, Some("/initial_state".to_owned()), None)
        }
        ReplayVerdict::Undefined(step) => {
            let UndefinedStep {
                counterexample,
                over,
            } = *step;
            let Some(at) = undefined_where(&counterexample) else {
                return Err(ReplayFault::Broken);
            };
            let refuted = run.refute(
                over,
                counterexample,
                None,
                output_owner,
                exec,
                acquisition,
            )?;
            FiniteReplayReport::UndefinedStep {
                refuted: Box::new(refuted),
                at,
            }
        }
        ReplayVerdict::Claimed(claimed) => {
            let Claimed {
                deciding,
                evaluation,
                steps,
                counterexample,
                over,
            } = *claimed;
            let refuted = match counterexample {
                Some(counterexample) => {
                    let required = subject.required::<fsl_replay::ModelCheckSettlementError>()?;
                    let node = deciding.and_then(|index| required.get(index)).copied();
                    Some(run.refute(
                        over,
                        counterexample,
                        node,
                        output_owner,
                        exec,
                        acquisition,
                    )?)
                }
                None => None,
            };
            FiniteReplayReport::Claim(Box::new(ClaimReport {
                steps: u64::try_from(steps).unwrap_or(u64::MAX),
                evaluation,
                refuted,
            }))
        }
    })
}

/// Original output, route context, acquisition and fallback letters for replay.
struct PackageRefutationInputs<'output, 'exec, 'bounds, 'acquisition, 'source, 'letters> {
    output_owner: &'output mut fsl_foundation::budget::OutputAdmission,
    exec: &'exec mut EvalContext<'bounds>,
    acquisition: &'acquisition FiniteReplayAcquisition<'source>,
    no_letters: &'letters dyn ModelLetters,
}

#[implements("FR-941-AC-4", "FR-941-AC-5", "FR-941-AC-8", "FR-850-AC-2")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
fn refute_package<'a>(
    run: &PackageFiniteReplay<'a, '_>,
    subject: ProtocolSubject<'a>,
    required: Option<&RequiredClause<'_>>,
    payload: TemporalCounterexample<ProtocolTransition>,
    inputs: PackageRefutationInputs<'_, '_, '_, '_, '_, '_>,
) -> Result<RefutedClaim<ProtocolRecord>, ReplayFault<fsl_replay::ModelCheckSettlementError>> {
    let PackageRefutationInputs {
        output_owner,
        exec,
        acquisition,
        no_letters,
    } = inputs;
    let model = ModelSystem::new(run.simulation(), exec)
        .map_err(|failure| ReplayFault::Admission(Box::new(failure)))?
        .with_identity_limits(run.limits.model_check.identity);
    let clause = match required {
        Some(RequiredClause::Package { clause, .. }) => Some(clause),
        Some(RequiredClause::Source(_)) => return Err(ReplayFault::Broken),
        None => None,
    };
    let clause_letters = match required {
        Some(RequiredClause::Package { clause, occurrence }) => Some(
            model
                .package_clause_letters_for_use_with_identity(
                    clause,
                    occurrence,
                    model.identity_limits(),
                    exec,
                )
                .map_err(ReplayFault::letters)?,
        ),
        _ => None,
    };
    let letters: &dyn ModelLetters = clause_letters
        .as_ref()
        .map_or(no_letters, |letters| letters);
    let protocol_form = run
        .package
        .package()
        .protocol_execution_named(&subject.protocol)
        .map_err(|_| ReplayFault::Broken)?
        .ok_or(ReplayFault::Broken)?;
    let protocol_key = run
        .package
        .package()
        .node_key(protocol_form.protocol.clause(), exec.bounds(), exec.builder())
        .map_err(stopped)?
        .ok_or(ReplayFault::Broken)?;
    let (shape, claim) = match required {
        Some(RequiredClause::Package { occurrence, clause }) => {
            let name = clause_name(clause.name(), exec)?;
            let claim = occurrence.clone();
            (
                FiniteReplayShape {
                    target: RequestTargetWire::state_clause(name.clone()),
                    members: ReplayTargetMembers::state_clause(name),
                    node: occurrence.node().clone(),
                    occurrence: claim.clone(),
                    transcript: TRANSCRIPT,
                },
                Some(claim),
            )
        }
        _ => {
            let target = run
                .limits
                .derived_target
                .clone()
                .ok_or(ReplayFault::Broken)?;
            let declaration =
                OccurrenceKey::declaration(protocol_key.clone(), exec.bounds(), exec.builder())
                    .map_err(stopped)?;
            (
                FiniteReplayShape {
                    target: RequestTargetWire::function(target.clone(), declaration.clone()),
                    members: ReplayTargetMembers::function(target),
                    occurrence: declaration,
                    node: protocol_key,
                    transcript: TRANSCRIPT,
                },
                None,
            )
        }
    };
    let model_subject_occurrence = if required.is_none() {
        model_root_occurrence(
            &run.simulation().input.model_selections,
            &subject.over.population.package,
            exec,
        )?
    } else {
        None
    };
    if required.is_none() && model_subject_occurrence.is_none() {
        return Err(ReplayFault::Broken);
    }
    let item = match clause {
        Some(clause) => ModelCheckItem::Clause { clause, letters },
        None => ModelCheckItem::DeadlockFreedom,
    };
    let trace = ProtocolTraceSubject {
        model: ModelTraceSubject {
            timed: None,
            initial: run.binding.initial.clone(),
            universes: run.binding.universes.clone(),
            expansion: run.limits.subject.expansion,
            stutter_closure: false,
        },
        protocol: subject.protocol.clone(),
        over: subject.over.clone(),
        roles: subject.roles.clone(),
        capacities: subject.capacities.clone(),
        memory: subject.memory.clone(),
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
    };
    let certificate = crate::model_check::protocol_certificate_request(
        subject,
        &[],
        item,
        None,
        None,
        None,
        claim.as_ref(),
    )
    .ok_or(ReplayFault::Broken)?;
    let outcome = ModelCheckOutcome::Violated {
        counterexample: Box::new(payload),
        stats: Default::default(),
    };
    let record = fsl_replay::settle_protocol_check(
        outcome,
        fsl_replay::ProtocolSettlementRequest {
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            certificate: &certificate,
            limits: &run.limits.model_check,
            cancel: exec.bounds().cancel(),
            replay: acquisition.data(shape, model_subject_occurrence),
        },
        output_owner,
    );
    if let Some(failure) = clause_letters
        .as_ref()
        .and_then(|letters| letters.take_use_failure())
    {
        return Err(ReplayFault::PackageUse(Box::new(failure)));
    }
    let record = record.map_err(|error| ReplayFault::Settlement(Box::new(error)))?;
    let over = match record.counterexample() {
        Some(_) => over_reference(run.simulation(), &trace.protocol, &trace.over, exec)
            .map_err(ReplayFault::Stopped)?,
        None => None,
    };
    let wire = over.map(|over| ProtocolWire {
            protocol: trace.protocol,
            over,
            roles: trace
                .roles
                .into_iter()
                .map(|role| (role.role, role.model))
                .collect(),
            capacities: Vec::new(),
            max_live_instances: None,
        });
    Ok(RefutedClaim {
        record: Box::new(record),
        subject: wire,
    })
}

#[implements("FR-941-AC-14", "FR-941-AC-16")]
#[implements("FR-731-AC-3")]
pub(crate) fn package_replay_trace<'a>(
    run: &PackageFiniteReplay<'a, '_>,
    protocol: &str,
    trace: &SuppliedTrace,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    exec: &mut EvalContext<'_>,
    acquisition: &FiniteReplayAcquisition<'_>,
    no_letters: &dyn ModelLetters,
) -> Result<FiniteReplayReport<ProtocolRecord>, ReplayFault<fsl_replay::ModelCheckSettlementError>>
{
    let finding = engine::package_replay_trace::<NativeEvaluation>(run, protocol, trace, exec)?;
    Ok(match finding.verdict {
        ReplayVerdict::Replayed(steps) => {
            FiniteReplayReport::Replayed(u64::try_from(steps).unwrap_or(u64::MAX))
        }
        ReplayVerdict::StaleStep { position, related } => {
            replay_declined(Some(position), None, related)
        }
        ReplayVerdict::NoInitialState => {
            replay_declined(None, Some("/initial_state".to_owned()), None)
        }
        ReplayVerdict::Undefined(step) => {
            let at = undefined_where(&step.counterexample).ok_or(ReplayFault::Broken)?;
            let subject = finding.subject.ok_or(ReplayFault::Broken)?;
            let refuted = refute_package(
                run,
                subject,
                None,
                step.counterexample,
                PackageRefutationInputs {
                    output_owner,
                    exec,
                    acquisition,
                    no_letters,
                },
            )?;
            FiniteReplayReport::UndefinedStep {
                refuted: Box::new(refuted),
                at,
            }
        }
        ReplayVerdict::Claimed(claimed) => {
            let refuted = match claimed.counterexample {
                Some(payload) => Some(refute_package(
                    run,
                    finding.subject.ok_or(ReplayFault::Broken)?,
                    claimed
                        .deciding
                        .and_then(|index| finding.required.get(index)),
                    payload,
                    PackageRefutationInputs {
                        output_owner,
                        exec,
                        acquisition,
                        no_letters,
                    },
                )?),
                None => None,
            };
            FiniteReplayReport::Claim(Box::new(ClaimReport {
                steps: u64::try_from(claimed.steps).unwrap_or(u64::MAX),
                evaluation: claimed.evaluation,
                refuted,
            }))
        }
    })
}
