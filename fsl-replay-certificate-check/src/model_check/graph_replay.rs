// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-170's state-graph evidence checks over the admitted `ModelSystem`.

use fsl_replay_base::model_check::identity::SubjectIdentityExt as _;
use fsl_replay_base::request::ByteProvisionExt as _;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::hyper::HyperForm;
use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::state_graph::CheckedStatePredicate;
use filament_checked::model::state_graph::PredicateRole;
use filament_checked::model::state_graph::StateGraphFormView;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{ObjectReference, Stop};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{
    ModelSimState, ModelSimulationRequest, ModelSystem, PendingClauseForm, PredicateReading,
    ReferenceBudget, TerminalClass, TimedSubjectRefusal, TimedSystem,
};
use fsl_eval::simulation::{StateKey, StateKeyMap, TransitionSystem};
use fsl_route::deadlock::ObligationKind;

use crate::bounds::ReplayLimits;
use crate::certificate::package_binding::{confirms_hyper, confirms_state_graph};
use crate::certificate::subject::{ModelTraceSubject, TimedReplay};
use crate::certificate::zone_certificate::{
    check_state_graph_certificate, read_stored_certificate, CertifiedItem,
    StateGraphCertificateDecision, ZoneCertificateRefusal, ZoneCertificateRequest,
    ZoneCertificateVerdict,
};
use crate::execute::recompile::request_limits;
use crate::execute::refusal::ReplayRefusal;
use crate::model_check::counterexample::ModelStep;
use crate::model_check::graph_evidence_read::{
    invalid, read_graph_evidence, EvidenceForm, EvidenceSubject, OccurrenceTable,
};
use crate::model_check::replay::{
    admit_handoff_package, fault, handoff_equality_refusal, handoff_identities_refusal, join_owner_refusal,
    handoff_join_refusal, refused, stop_refusal, ModelTraceRefusal,
};
use crate::model_check::state_graph::{
    GraphEvidence, GraphEvidenceEnvelope, ModelPath, TrapClosure, WitnessPath,
};
use crate::request::ReplayRequest;
use crate::result::{DisagreementCause, ReplayResultVerdict};
use crate::written_operation::OperationIdentities;
use fsl_eval::context::EvalContext;
use fsl_foundation::stop_record::{is_interruption, StopRecord};
use fsl_package_base::PackageProvision;
use fsl_replay_base::result::replay_values::{GraphReplayResult, GraphReplaySettlement};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::result::ReplaySource;
use fsl_semantics::model::intake::ModelPackageInput;

/// Checker-owned inputs for a source graph replay.
pub struct GraphInput<'a> {
    compilation: (ReplayRequest, crate::limits::CallerLimits),
    packages: &'a ModelPackageInput,
    subject: &'a ModelTraceSubject,
    provision: &'a PackageProvision,
    expected: Option<&'a crate::model_check::state_graph::StateGraphInstanceOutcome>,
    expected_over: Option<Option<&'a ObjectReference>>,
    reference_budget: Option<ReferenceBudget>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
}

impl AsRef<(ReplayRequest, crate::limits::CallerLimits)> for GraphInput<'_> {
    fn as_ref(&self) -> &(ReplayRequest, crate::limits::CallerLimits) {
        &self.compilation
    }
}

/// Original native resources, identity bounds and execution context for graph replay.
pub struct GraphReplayControls<'ctx, 'b> {
    /// The same optional native reference budget supplied by the caller.
    pub reference_budget: Option<ReferenceBudget>,
    /// The original structural-identity limits.
    pub identity: filament_semantic_value::identity_limits::IdentityLimits,
    /// The caller's effective replay bounds.
    pub replay_limits: ReplayLimits,
    /// The route's execution context: value bounds, cancellation and storage.
    pub ctx: &'ctx mut EvalContext<'b>,
}

/// Validate the graph envelope before the producer recompiles the request.
#[implements("FR-170-AC-4")]
pub fn preflight_graph<'a>(
    request_input: crate::model_check::replay::ReplayRequestInput<'a>,
    subject: &'a ModelTraceSubject,
    provision: &'a PackageProvision,
    expected: Option<&'a crate::model_check::state_graph::StateGraphInstanceOutcome>,
    expected_over: Option<Option<&'a ObjectReference>>,
    controls: GraphReplayControls<'_, '_>,
) -> Result<GraphInput<'a>, ReplayRefusal> {
    let crate::model_check::replay::ReplayRequestInput { wire, packages } = request_input;
    let GraphReplayControls {
        reference_budget,
        identity,
        replay_limits,
        ctx,
    } = controls;
    let request = crate::request::decoder::decode(wire, replay_limits)?;
    let ReplaySource::ModelGraph(envelope) = request.source() else {
        return Err(ReplayRefusal::WrongModelGraphSource);
    };
    let envelope = envelope.as_ref();
    if request.obligation_identity() != envelope.claim_triple() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "obligation_identity",
        });
    }
    if request.profile_selections() != envelope.profile_selections() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "profile_selections",
        });
    }
    if request.declared_domains() != envelope.declared_domains() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "declared_domains",
        });
    }

    let limits = request_limits(
        request.stage_limits(),
        *ctx.bounds().limits(),
        replay_limits,
    )?;
    Ok(GraphInput {
        compilation: (request, limits),
        packages,
        subject,
        provision,
        expected,
        expected_over,
        reference_budget,
        identity,
    })
}

/// Independently verify a graph envelope over checked semantic data.
///
/// A different request cannot replace the graph that passed envelope admission.
///
/// ```compile_fail,E0616
/// # use ix_trace_rs::trace;
/// use fsl_replay_certificate_check::model_check::graph_replay::{GraphInput, check_graph};
/// use fsl_package_base::CheckedPackage;
/// #[trace("FR-170-AC-4")]
/// fn replace_graph<'a>(
///     mut input: GraphInput<'a>,
///     other: GraphInput<'a>,
///     package: &fsl_replay_certificate_check::execute::recompile::Recompiled,
///     ctx: &mut fsl_eval::context::EvalContext<'_>,
/// ) {
///     input.compilation = other.compilation;
///     let _ = check_graph(input, package, ctx);
/// }
/// ```
#[implements("FR-170-AC-4", "FR-170-AC-5", "FR-170-AC-7")]
#[implements("FR-170-AC-12")]
#[implements("FR-1051-AC-4", "FR-1051-AC-20")]
pub fn check_graph(
    input: GraphInput<'_>,
    compiled: &crate::execute::recompile::Recompiled,
    ctx: &mut EvalContext<'_>,
) -> Result<crate::result::ReplayResult, ReplayRefusal> {
    let package = compiled.package_for(&input.compilation.0)?;
    let GraphInput {
        subject,
        provision,
        expected,
        expected_over,
        packages,
        compilation,
        reference_budget,
        identity,
    } = input;
    let (request, caller) = &compilation;
    let ReplaySource::ModelGraph(envelope) = request.source() else {
        return Err(ReplayRefusal::WrongModelGraphSource);
    };
    let envelope = envelope.as_ref();
    if envelope.claim_node() != envelope.occurrence_key().node() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "occurrence_key",
        });
    }
    let claim = package.checked().state_graph_claims().iter().find(|claim| {
        claim.occurrence().is_some_and(|occurrence| {
            occurrence.node() == envelope.claim_node() && occurrence == envelope.occurrence_key()
        })
    });
    let hyper_clause = package
        .checked()
        .hyper_clauses()
        .iter()
        .find(|clause| clause.occurrence() == Some(envelope.occurrence_key()));
    if claim.is_some() == hyper_clause.is_some() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "claim_identity",
        });
    }
    if let Some(claim) = claim {
        let confirmed = confirms_state_graph(
            package,
            provision,
            packages,
            claim,
            envelope.occurrence_key(),
            ctx,
            caller.spine.imports,
        )
        .map_err(|refusal| claim_root_refusal(refusal, ctx))?;
        if !confirmed {
            return Err(ReplayRefusal::ModelGraphMismatch {
                member: "claim_identity",
            });
        }
    } else if let Some(clause) = hyper_clause {
        let confirmed = confirms_hyper(
            package,
            provision,
            packages,
            clause,
            envelope.occurrence_key(),
            ctx,
            caller.spine.imports,
        )
        .map_err(|refusal| claim_root_refusal(refusal, ctx))?;
        if !confirmed {
            return Err(ReplayRefusal::ModelGraphMismatch {
                member: "claim_identity",
            });
        }
    }

    let documents = request.byte_provision().snapshots();
    let mut model_input = fsl_eval::simulation::model::ModelCheckInput::source(package);
    if let Some((budget, limits)) = reference_budget {
        model_input = model_input.with_reference_budget(budget, limits);
    }
    let simulation = ModelSimulationRequest {
        input: model_input,
        packages,
        snapshots: &documents,
        initial: subject.initial.clone(),
        universes: subject.universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: caller.spine.model,
            observation: caller.observation,
            expansion: subject.expansion,
            emit: caller.spine.package.emit().with_read(caller.spine.imports),
        },
    };
    // The envelope still binds the full simulation. A closed HP-5 path
    // reads keys and enabled operations only in the quantified model.
    let system = if let Some(clause) = hyper_clause.filter(|clause| {
        clause.form() == Some(HyperForm::SingleExistential)
            && clause.profile() == TemporalProfile::EventPositionFalseExtension
    }) {
        let [trace] = clause.quantifiers() else {
            return Err(fault("an-HP-5-clause-has-one-quantifier"));
        };
        let model = package
            .checked()
            .model_package_identity(trace.model_alias())
            .ok_or(ReplayRefusal::ModelGraphMismatch {
                member: "claim_identity",
            })?;
        ModelSystem::for_model_identity(simulation.clone(), model, ctx)
    } else {
        ModelSystem::new(simulation.clone(), ctx)
    }
    .map_err(ReplayRefusal::Admission)?
    .with_identity_limits(identity);
    // The kind is what the replay resolved, never a caller's say-so: a
    // state-graph claim or a single-existential clause.
    let expected_kind = if claim.is_some() {
        ObligationKind::StateGraphAuthored(envelope.occurrence_key().clone())
    } else {
        ObligationKind::Authored(envelope.occurrence_key().clone())
    };
    admit_subject_part(envelope, &simulation, expected_kind)?;
    if claim.is_some() {
        admit_graph_reading(
            !simulation.input.time_sources.is_empty(),
            subject.timed.as_ref(),
            envelope.zone_certificate().is_some(),
        )?;
    }
    let timed_subject = !simulation.input.time_sources.is_empty();
    let occurrences = OccurrenceTable::Source(package);
    let timed = match subject.timed.as_ref() {
        Some(reading) => Some(open_graph_timing(&system, reading, ctx)?),
        None => None,
    };
    if let (Some(claim), Some(reading), Some(timed)) =
        (claim, subject.timed.as_ref(), timed.as_ref())
    {
        if reading.digital {
            let span = package
                .checker_record()
                .state_graph_claim_facts_of(claim)
                .ok_or_else(|| fault("state-graph-claim-facts"))?
                .span();
            admit_digital_state_graph(timed, claim, span)?;
        }
    }
    let evidence = match (claim, hyper_clause) {
        (Some(claim), _) => read_graph_evidence(
            envelope.family_payload(),
            &state_graph_subject(
                &system,
                claim,
                envelope.occurrence_key(),
                timed_subject,
                occurrences,
                ctx,
            )?,
        )?,
        (None, Some(clause)) => read_graph_evidence(
            envelope.family_payload(),
            &single_existential_subject(
                &system,
                clause,
                envelope.occurrence_key(),
                timed_subject,
                occurrences,
                ctx,
            )?,
        )?,
        (None, None) => {
            return Err(ReplayRefusal::ModelGraphMismatch {
                member: "claim_identity",
            })
        }
    };
    let model_limits = caller.engines.model_check;
    if let (Some(instance), Some(claim)) = (expected, claim) {
        bind_instance(&system, claim, &evidence, instance, ctx)?;
    }
    if let (Some(over), Some(claim)) = (expected_over, claim) {
        bind_over(&system, claim, &evidence, over, ctx)?;
    }
    let state_graph_truth = match claim {
        Some(claim) => state_graph_truth(
            &system,
            simulation,
            claim,
            subject.timed.as_ref().zip(timed.as_ref()),
            envelope,
            &evidence,
            Some(provision),
            model_limits,
            request.stage_limits(),
            ctx,
        )?,
        None => None,
    };
    let result = if let Some(claim) = claim {
        replay_evidence(
            &system,
            timed.as_ref(),
            state_graph_truth,
            Loci::Source(package),
            claim,
            &evidence,
            model_limits.limits.max_states,
            model_limits.limits.max_transitions,
            ctx,
        )?
    } else if let Some(clause) = hyper_clause {
        super::graph_hyper::replay_evidence(
            &system,
            package,
            Some(package),
            None,
            clause,
            &evidence,
            model_limits.limits.max_states,
            model_limits.limits.max_transitions,
            model_limits.max_automaton_states,
            subject.expansion.max_candidates,
            ctx,
        )?
    } else {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "claim_identity",
        });
    };
    Ok(crate::result::ReplayResult::ModelGraph(result))
}

/// FR-850, FR-940: `replay_model_graph` over the package route. The replay
/// reads the request's package bytes and the handoff `supply`, never a source
/// provision: the strict reader admits the bytes against the request's domain
/// packages, the model system is built from the package route's model-check
/// input, and the envelope's claim is the package form of the state-graph
/// claim at its occurrence ([`fsl_eval::simulation::model::PackageModelInput::state_graph_claim`]),
/// whose predicates are read through the evaluator port. A claim whose
/// evidence names an undefined state clause, guard or terminal locus has no
/// package form here yet and is refused, never replayed from source.
///
/// # Errors
///
/// [`ReplayRefusal`] as `replay_model_graph` refuses, and a fault when the
/// bytes or supply the analysis admitted do not admit again.
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
#[implements("FR-1051-AC-4")]
pub fn replay_model_graph_from_package(
    request_input: crate::model_check::replay::ReplayRequestInput<'_>,
    supply: crate::HandoffSupply<'_>,
    subject: &ModelTraceSubject,
    expected: Option<&crate::model_check::state_graph::StateGraphInstanceOutcome>,
    expected_over: Option<Option<&ObjectReference>>,
    controls: GraphReplayControls<'_, '_>,
) -> Result<crate::result::ReplayResult, ReplayRefusal> {
    let crate::model_check::replay::ReplayRequestInput { wire, packages } = request_input;
    let GraphReplayControls {
        reference_budget,
        identity,
        replay_limits,
        ctx,
    } = controls;
    crate::model_check::replay::poll_cancel(ctx)?;
    let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("FR-850", cause));
    let request = crate::request::decoder::decode_package_route(wire, replay_limits)?;
    let ReplaySource::ModelGraph(envelope) = request.source() else {
        return Err(ReplayRefusal::WrongModelGraphSource);
    };
    let envelope = envelope.as_ref();
    if request.obligation_identity() != envelope.claim_triple() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "obligation_identity",
        });
    }
    if request.profile_selections() != envelope.profile_selections() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "profile_selections",
        });
    }
    if request.declared_domains() != envelope.declared_domains() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "declared_domains",
        });
    }
    if envelope.claim_node() != envelope.occurrence_key().node() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "occurrence_key",
        });
    }
    let caller = request_limits(
        request.stage_limits(),
        *ctx.bounds().limits(),
        replay_limits,
    )?;
    request.check_external_package_bytes(
        supply
            .dependencies
            .iter()
            .map(|artifact| artifact.bytes.len()),
    )?;
    // The request's own `i2.*` stage limits bound this read (FR-255).
    let read_limits = caller.spine.imports;
    // One join allowance for the root and every dependency.
    let join = read_limits.native_join_owner();
    let (admitted, dependencies) = admit_handoff_package(
        supply,
        request.package().bytes(),
        packages,
        read_limits,
        ctx.bounds(),
        &join,
    )?;
    let identities = fsl_package_read::bare::ReadIdentityRows::read(
        supply.identities,
        &admitted,
        ctx.bounds(),
        &join,
    )
    .map_err(handoff_identities_refusal)
    .map_err(join_owner_refusal)?;
    let equality = supply
        .equality
        .map(|bytes| {
            fsl_package_read::equality_file::ReadEqualityRows::read(
                bytes,
                &admitted,
                ctx.bounds(),
                &join,
            )
        })
        .transpose()
        .map_err(|refusal| join_owner_refusal(handoff_equality_refusal(refusal, fault)))?;
    let bare = fsl_package_read::bare::BarePackage::new(&admitted)
        .with_dependency_artifacts(&dependencies, ctx.bounds(), &join)
        .and_then(|package| {
            package
                .with_supply(
                    fsl_package_read::bare::BareSupply {
                        identities: &identities,
                        equality: equality.as_ref(),
                    },
                    ctx.bounds(),
                    &join,
                )
                .map_err(fsl_package_base::DependencyJoinRefusal::from)
        })
        .map_err(handoff_join_refusal)
        .map_err(join_owner_refusal)?;
    let mut input = super::replay::package_model_input(
        &bare,
        packages,
        caller.spine.model,
        ctx,
        reference_budget.as_ref(),
    )?;
    if let Some((budget, limits)) = reference_budget {
        input = input.with_reference_budget(budget, limits);
    }
    let claim = input
        .state_graph_claim(
            envelope.occurrence_key(),
            filament_semantic_value::checking::CheckingLimits::default().nodes(),
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(|refusal| graph_claim_refusal(refusal, ctx))?;
    let documents = request.byte_provision().snapshots();
    let simulation = ModelSimulationRequest {
        input: input.input(),
        packages,
        snapshots: &documents,
        initial: subject.initial.clone(),
        universes: subject.universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: caller.spine.model,
            observation: caller.observation,
            expansion: subject.expansion,
            emit: caller.spine.package.emit().with_read(caller.spine.imports),
        },
    };
    let system = ModelSystem::new(simulation.clone(), ctx)
        .map_err(ReplayRefusal::Admission)?
        .with_identity_limits(identity);
    admit_subject_part(
        envelope,
        &simulation,
        ObligationKind::StateGraphAuthored(envelope.occurrence_key().clone()),
    )?;
    admit_graph_reading(
        !input.input().time_sources.is_empty(),
        subject.timed.as_ref(),
        envelope.zone_certificate().is_some(),
    )?;
    let timed = match subject.timed.as_ref() {
        Some(reading) => Some(open_graph_timing(&system, reading, ctx)?),
        None => None,
    };
    if let (Some(reading), Some(timed)) = (subject.timed.as_ref(), timed.as_ref()) {
        if reading.digital {
            let span = bare
                .state_graph_claim_form(envelope.occurrence_key(), ctx.bounds(), ctx.builder())
                .map_err(|refusal| graph_claim_refusal(refusal.into(), ctx))?
                .span;
            admit_digital_state_graph(timed, &claim, span)?;
        }
    }
    let evidence = read_graph_evidence(
        envelope.family_payload(),
        &state_graph_subject(
            &system,
            &claim,
            envelope.occurrence_key(),
            !input.input().time_sources.is_empty(),
            OccurrenceTable::Package(&input),
            ctx,
        )?,
    )?;
    let model_limits = caller.engines.model_check;
    if let Some(instance) = expected {
        bind_instance(&system, &claim, &evidence, instance, ctx)?;
    }
    if let Some(over) = expected_over {
        bind_over(&system, &claim, &evidence, over, ctx)?;
    }
    let state_graph_truth = state_graph_truth(
        &system,
        simulation,
        &claim,
        subject.timed.as_ref().zip(timed.as_ref()),
        envelope,
        &evidence,
        None,
        model_limits,
        request.stage_limits(),
        ctx,
    )?;
    Ok(crate::result::ReplayResult::ModelGraph(replay_evidence(
        &system,
        timed.as_ref(),
        state_graph_truth,
        Loci::Package(&input),
        &claim,
        &evidence,
        model_limits.limits.max_states,
        model_limits.limits.max_transitions,
        ctx,
    )?))
}

/// Both routes open the selected timed model under the same clock bound and
/// retain its typed refusal.
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
fn open_graph_timing<'s, 'a>(
    system: &'s ModelSystem<'a>,
    reading: &TimedReplay,
    ctx: &EvalContext<'_>,
) -> Result<TimedSystem<'s, 'a>, ReplayRefusal> {
    TimedSystem::with_max_clocks(system, &reading.model, reading.max_clocks, ctx)
        .map_err(|refusal| refused(ModelTraceRefusal::TimedSubject(refusal)))
}

/// Check a graph's truth independently of the route that supplied its model.
/// The routes admit digital subjects before reading their evidence.
#[allow(
    clippy::too_many_arguments,
    reason = "graph truth binds the checked subject, certificate, typed evidence, limits, and cancellation"
)]
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
#[implements("FR-255-AC-49", "FSpec-FR-461-AC-16")]
fn state_graph_truth<S>(
    system: &ModelSystem<'_>,
    simulation: ModelSimulationRequest<'_>,
    claim: &CheckedStateGraphClaim,
    timing: Option<(&TimedReplay, &TimedSystem<'_, '_>)>,
    envelope: &GraphEvidenceEnvelope,
    evidence: &GraphEvidence<S>,
    provision: Option<&PackageProvision>,
    model_limits: crate::ModelCheckLimits,
    stage_limits: &crate::StageLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Result<bool, StopRecord>>, ReplayRefusal> {
    Ok(if let Some(stored) = envelope.zone_certificate() {
        let certificate = read_stored_certificate(stored, ctx).map_err(|error| match error {
            crate::certificate::zone::ZoneError::Stopped(stop) => stop_refusal(ctx, stop),
            _ => ReplayRefusal::ModelGraphMismatch {
                member: "zone_certificate",
            },
        })?;
        let reading =
            timing
                .map(|(reading, _)| reading)
                .ok_or(ReplayRefusal::ModelGraphMismatch {
                    member: "timed_subject",
                })?;
        let over = graph_over(system, claim, evidence, ctx)?;
        let (verdict, decision) = check_state_graph_certificate(
            ZoneCertificateRequest {
                identity: system.identity_limits(),
                subject: crate::certificate::subject::checked_subject(&simulation, Vec::new())
                    .ok_or(ReplayRefusal::ModelGraphMismatch {
                        member: "zone_subject",
                    })?,
                package_provision: Ok(provision),
                model: &reading.model,
                max_clocks: reading.max_clocks,
                item: CertifiedItem::StateGraph {
                    claim,
                    over: over.as_ref(),
                },
            },
            &certificate.obligation,
            &certificate,
            certificate_check_limits(stage_limits),
            ctx,
        )
        .map(|checked| checked.into_observations())
        .map_err(|refusal| {
            let mismatch = ReplayRefusal::ModelGraphMismatch {
                member: "zone_certificate",
            };
            match refusal {
                ZoneCertificateRefusal::NativeConstruction(failure) => match failure {
                    fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                        ReplayRefusal::Stopped(Box::new(record))
                    }
                    fsl_eval::simulation::ExpansionFailure::Allocation { .. }
                    | fsl_eval::simulation::ExpansionFailure::Fault(_)
                    | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => mismatch,
                },
                ZoneCertificateRefusal::Admission(failure) => match *failure {
                    fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                        stop_refusal(ctx, stop)
                    }
                    fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => {
                        ReplayRefusal::Stopped(Box::new(record))
                    }
                    fsl_semantics::model::observation::AdmissionFailure::Refused(_)
                    | fsl_semantics::model::observation::AdmissionFailure::Incomplete(_)
                    | fsl_semantics::model::observation::AdmissionFailure::Fault(_) => mismatch,
                },
                ZoneCertificateRefusal::TimedSubject(failure) => match *failure {
                    TimedSubjectRefusal::Construction(failure) => match failure {
                        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                            ReplayRefusal::Stopped(Box::new(record))
                        }
                        fsl_eval::simulation::ExpansionFailure::Allocation { .. }
                        | fsl_eval::simulation::ExpansionFailure::Fault(_)
                        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => mismatch,
                    },
                    TimedSubjectRefusal::Cancelled(cause) => {
                        stop_refusal(ctx, Stop::Cancelled { cause })
                    }
                    TimedSubjectRefusal::NotSimulated(
                        fsl_eval::simulation::NotSimulated::Stopped(stop),
                    ) => ReplayRefusal::Stopped(Box::new(stop)),
                    _ => mismatch,
                },
                _ => mismatch,
            }
        })?;
        match (verdict, decision) {
            (ZoneCertificateVerdict::Stopped(crate::IncompleteCause::Stopped { stop }), _) => {
                Some(Err(settle_certificate_stop(stop)?))
            }
            (_, Some(StateGraphCertificateDecision::Holds)) => Some(Ok(true)),
            (_, Some(StateGraphCertificateDecision::Violated)) => Some(Ok(false)),
            (ZoneCertificateVerdict::Rejected(rejection), None)
                if rejection.rule == crate::CertificateRule::PredicateUndefined
                    && matches!(evidence, GraphEvidence::Undefined { .. }) =>
            {
                None
            }
            _ => {
                return Err(ReplayRefusal::ModelGraphMismatch {
                    member: "zone_certificate",
                });
            }
        }
    } else if let Some((timed_replay, timed)) = timing {
        if timed_replay.digital {
            if matches!(evidence, GraphEvidence::Undefined { .. }) {
                None
            } else {
                Some(Ok(digital_state_graph_truth(
                    system,
                    timed,
                    claim,
                    evidence,
                    u64::try_from(model_limits.limits.max_states).unwrap_or(u64::MAX),
                    u64::try_from(model_limits.limits.max_transitions).unwrap_or(u64::MAX),
                    ctx,
                )?))
            }
        } else {
            None
        }
    } else {
        None
    })
}

/// A bound the replay row can name settles the replay. A cancel, a deadline,
/// or a stop at any other setting refuses it and reports the stop.
fn settle_certificate_stop(stop: Box<StopRecord>) -> Result<StopRecord, ReplayRefusal> {
    if is_interruption(&stop) || ModelCheckLimit::reached(&stop).is_none() {
        return Err(ReplayRefusal::Stopped(stop));
    }
    Ok(*stop)
}

#[implements("FR-255-AC-49", "FSpec-FR-461-AC-16")]
fn certificate_check_limits(stage_limits: &crate::StageLimits) -> crate::CertificateCheckLimits {
    let mut limits = crate::CertificateCheckLimits::default();
    if let Some(bound) =
        stage_limits.bound(fsl_foundation::Setting::CertificateCheckMaxCertificateEdges)
    {
        limits.max_certificate_edges = bound;
    }
    if let Some(bound) =
        stage_limits.bound(fsl_foundation::Setting::CertificateCheckMaxCertificateBytes)
    {
        limits.max_certificate_bytes = bound;
    }
    if let Some(bound) = stage_limits.bound(fsl_foundation::Setting::ZoneCheckMaxCheckWork) {
        limits.max_check_work = bound;
    }
    limits
}

/// The subject a state-graph claim's evidence document is read against.
fn state_graph_subject<'a, 'p, 'c>(
    system: &'a ModelSystem<'p>,
    claim: &'a CheckedStateGraphClaim,
    occurrence: &'a OccurrenceKey,
    timed: bool,
    occurrences: OccurrenceTable<'a>,
    ctx: &'a mut EvalContext<'c>,
) -> Result<EvidenceSubject<'a, 'p, 'c>, ReplayRefusal> {
    let initial_count = initial_count(system, ctx)?;
    Ok(EvidenceSubject {
        system,
        ctx,
        initial_count,
        form: EvidenceForm::StateGraph {
            unique_path: matches!(claim.form().view(), StateGraphFormView::UniquePath { .. }),
            always_possible: matches!(
                claim.form().view(),
                StateGraphFormView::AlwaysPossible { .. }
            ),
        },
        claim: occurrence,
        parameters: claim
            .over()
            .map(|over| (over.name(), over.object().clone()))
            .into_iter()
            .collect(),
        timed,
        occurrences,
        operations: OperationIdentities::from_identity_texts(system.operation_identity_texts()),
    })
}

/// How many initial states `system` has, as an evidence document is read
/// against them.
fn initial_count(
    system: &ModelSystem<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<usize, ReplayRefusal> {
    Ok(system
        .try_initial(ctx)
        .map_err(crate::model_check::replay::native_construction)?
        .len())
}

/// The subject a single-existential `hyper` claim's evidence document is read
/// against; any other form carries none.
fn single_existential_subject<'a, 'p, 'c>(
    system: &'a ModelSystem<'p>,
    clause: &'a CheckedHyperClause,
    occurrence: &'a OccurrenceKey,
    timed: bool,
    occurrences: OccurrenceTable<'a>,
    ctx: &'a mut EvalContext<'c>,
) -> Result<EvidenceSubject<'a, 'p, 'c>, ReplayRefusal> {
    if clause.form() != Some(HyperForm::SingleExistential) {
        return Err(refused(ModelTraceRefusal::HyperShape {
            reason: "names a hyper clause that is not HP-5",
        }));
    }
    let initial_count = initial_count(system, ctx)?;
    Ok(EvidenceSubject {
        system,
        ctx,
        initial_count,
        form: EvidenceForm::SingleExistential {
            temporal: clause.profile() != TemporalProfile::EventPositionFalseExtension,
        },
        claim: occurrence,
        parameters: clause
            .parameters()
            .iter()
            .map(|parameter| (parameter.name(), parameter.object().clone()))
            .collect(),
        timed,
        occurrences,
        operations: OperationIdentities::from_identity_texts(system.operation_identity_texts()),
    })
}

pub(super) type Position = (ModelSimState, StateKey);

/// A state-graph envelope's subject part names the claim's occurrence and the
/// subject the replay rebuilds, so evidence over one subject is never read as
/// evidence over another. The initial states, universes and packages are
/// derived here from the replay's own input, apart from the producer's
/// derivation (FR-1051); proof bounds are no replay input.
#[implements("FR-170-AC-11")]
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
fn admit_subject_part(
    envelope: &GraphEvidenceEnvelope,
    simulation: &ModelSimulationRequest<'_>,
    expected: ObligationKind,
) -> Result<(), ReplayRefusal> {
    let part = envelope.subject_obligation();
    let initial: BTreeSet<_> = simulation
        .initial
        .iter()
        .map(|document| (document.authority.clone(), document.identity.clone()))
        .collect();
    let mut universes = BTreeMap::new();
    for universe in &simulation.universes {
        universes
            .entry(universe.population.clone())
            .or_insert_with(Vec::new)
            .extend(universe.keys.iter().cloned());
    }
    let packages: BTreeSet<_> = simulation
        .input
        .model_selections
        .iter()
        .map(|selection| selection.identity.clone())
        .collect();
    if part.kind != expected
        || *part.subject.initial_labels() != initial
        || *part.subject.universes() != universes
        || *part.subject.packages() != packages
    {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "obligation_identity",
        });
    }
    Ok(())
}

/// FR-170 "Timed subject": the reading a state-graph claim is replayed with,
/// from source and from package bytes. A timed subject is read with its
/// clocks, and a zone reading with its certificate.
#[implements("FR-170-AC-9")]
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
fn admit_graph_reading(
    timed_subject: bool,
    reading: Option<&TimedReplay>,
    certificate: bool,
) -> Result<(), ReplayRefusal> {
    if reading.is_some() != timed_subject || (!timed_subject && certificate) {
        return Err(ReplayRefusal::ModelGraphMismatch { member: "timing" });
    }
    if reading.is_some_and(|reading| !reading.digital) && !certificate {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "zone_certificate",
        });
    }
    Ok(())
}

struct GraphPathReplay {
    positions: Vec<Position>,
    final_timed: Option<fsl_eval::simulation::model::TimedState>,
}

/// Replay typed graph evidence against the recompiled claim and its admitted
/// model system. The facade performs package and identity admission first.
#[allow(
    clippy::too_many_arguments,
    reason = "replay binds the subject, evidence, cancellation, and independent state and transition bounds"
)]
#[implements("FSpec-FR-461-AC-16")]
pub(super) fn replay_evidence<S>(
    system: &ModelSystem<'_>,
    timed: Option<&TimedSystem<'_, '_>>,
    state_graph_truth: Option<Result<bool, StopRecord>>,
    loci: Loci<'_>,
    claim: &CheckedStateGraphClaim,
    evidence: &GraphEvidence<S>,
    max_states: usize,
    max_transitions: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<GraphReplayResult, ReplayRefusal> {
    let unique_path = matches!(claim.form().view(), StateGraphFormView::UniquePath { .. });
    if let Some(Err(reached)) = state_graph_truth {
        return Ok(GraphReplayResult {
            settlement: GraphReplaySettlement::Stopped(reached),
            evaluated_predicates: Vec::new(),
            closure_nodes: None,
            first_target: None,
            unique_path,
        });
    }
    replay_claim_evidence(
        system,
        timed,
        state_graph_truth.and_then(Result::ok),
        loci,
        claim,
        evidence,
        max_states,
        max_transitions,
        ctx,
    )
    .map(|replayed| GraphReplayResult {
        unique_path,
        ..replayed
    })
}

#[allow(
    clippy::too_many_arguments,
    reason = "replay binds the subject, evidence, cancellation, and independent state and transition bounds"
)]
fn replay_claim_evidence<S>(
    system: &ModelSystem<'_>,
    timed: Option<&TimedSystem<'_, '_>>,
    state_graph_truth: Option<bool>,
    loci: Loci<'_>,
    claim: &CheckedStateGraphClaim,
    evidence: &GraphEvidence<S>,
    max_states: usize,
    max_transitions: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<GraphReplayResult, ReplayRefusal> {
    let over = graph_over(system, claim, evidence, ctx)?;

    let mut evaluated = Vec::new();
    let (settlement, closure_nodes, first_target) = match evidence {
        GraphEvidence::Witness { paths, .. } => {
            let initial_count = system
                .try_initial(ctx)
                .map_err(crate::model_check::replay::native_construction)?
                .len();
            if paths.len() != initial_count {
                return Err(refused(ModelTraceRefusal::InitialState {
                    index: paths.len(),
                    count: initial_count,
                }));
            }
            let mut agrees = true;
            if state_graph_truth == Some(false) {
                agrees = false;
            }
            for (index, (path, _source)) in paths.iter().enumerate() {
                match path {
                    WitnessPath::Path(path) => {
                        let replayed = replay_graph_path(system, timed, path, ctx)?;
                        let last = replayed
                            .positions
                            .last()
                            .ok_or_else(|| fault("path-has-initial"))?;
                        let target = target_read(system, claim, &last.0, over.as_ref(), ctx)?;
                        match target {
                            PredicateReading::True => evaluated.push((target_role(claim), true)),
                            PredicateReading::False => {
                                evaluated.push((target_role(claim), false));
                                agrees = false;
                            }
                            PredicateReading::Undefined { .. } | PredicateReading::Refused(_) => {
                                agrees = false;
                            }
                        }
                    }
                    WitnessPath::Lasso(_) => {
                        // A lasso belongs to FR-181's temporal product replay.
                        // The state-graph core never interprets it as a finite path.
                        return Err(refused(ModelTraceRefusal::HyperShape {
                            reason: "a product lasso requires FR-181 replay",
                        }));
                    }
                }
                if path_initial(path) != index {
                    return Err(refused(ModelTraceRefusal::InitialState {
                        index: path_initial(path),
                        count: initial_count,
                    }));
                }
            }
            (
                if agrees {
                    GraphReplaySettlement::Reproduced
                } else {
                    inconclusive(Category::Success, Category::Violation)
                },
                None,
                None,
            )
        }
        GraphEvidence::Trap { stem, closure, .. } => {
            if *closure == TrapClosure::Product {
                return Err(refused(ModelTraceRefusal::HyperShape {
                    reason: "a product trap requires FR-181 replay",
                }));
            }
            let replayed = replay_graph_path(system, timed, stem, ctx)?;
            let positions = replayed.positions;
            let last = positions.last().ok_or_else(|| fault("trap-has-initial"))?;
            let (source, target) = from_target_roles(claim);
            if let Some(from) = source {
                let reading = read_predicate(system, from, &last.0, over.as_ref(), ctx)?;
                if !record_reading(source_role(claim), reading, &mut evaluated)? {
                    return Ok(result(
                        inconclusive(Category::Violation, Category::Success),
                        evaluated,
                        None,
                        None,
                    ));
                }
            } else if !stem.steps.is_empty() {
                return Err(refused(ModelTraceRefusal::HyperShape {
                    reason: "a possible trap has an empty stem",
                }));
            }
            if timed.is_some() && state_graph_truth == Some(false) {
                let reading = read_predicate(system, target, &last.0, over.as_ref(), ctx)?;
                let reproduced = matches!(reading, PredicateReading::False);
                let settlement = if reproduced {
                    GraphReplaySettlement::Reproduced
                } else {
                    inconclusive(Category::Violation, Category::Success)
                };
                return Ok(result(settlement, evaluated, None, None));
            }
            let (count, found, stopped) = explore_closure(
                system,
                &last.0,
                target,
                over.as_ref(),
                ClosureBound {
                    max_states,
                    max_transitions,
                },
                &mut evaluated,
                ctx,
            )?;
            if let Some(limit) = stopped {
                (GraphReplaySettlement::Stopped(limit), Some(count), found)
            } else if found.is_some() {
                (
                    inconclusive(Category::Violation, Category::Success),
                    Some(count),
                    found,
                )
            } else {
                (GraphReplaySettlement::Reproduced, Some(count), None)
            }
        }
        GraphEvidence::PathPair {
            stem,
            first,
            second,
            ..
        } => {
            let replayed_stem = replay_graph_path(system, timed, stem, ctx)?;
            let stem_positions = replayed_stem.positions;
            let base = &stem_positions
                .last()
                .ok_or_else(|| fault("path-pair-has-stem-initial"))?
                .0;
            let (source, target) = from_target_roles(claim);
            if let Some(from) = source {
                let reading = read_predicate(system, from, base, over.as_ref(), ctx)?;
                if !record_reading(source_role(claim), reading, &mut evaluated)? {
                    return Ok(result(
                        inconclusive(Category::Violation, Category::Success),
                        evaluated,
                        None,
                        None,
                    ));
                }
            }
            let first_states = replay_graph_steps(
                system,
                timed,
                base.clone(),
                replayed_stem.final_timed.clone(),
                first,
                ctx,
            )?;
            let second_states = replay_graph_steps(
                system,
                timed,
                base.clone(),
                replayed_stem.final_timed,
                second,
                ctx,
            )?;
            let (first_ok, second_ok) =
                if matches!(claim.form().view(), StateGraphFormView::UniquePath { .. }) {
                    (
                        check_target_endpoint(
                            system,
                            target,
                            &first_states,
                            over.as_ref(),
                            &mut evaluated,
                            ctx,
                        )?,
                        check_target_endpoint(
                            system,
                            target,
                            &second_states,
                            over.as_ref(),
                            &mut evaluated,
                            ctx,
                        )?,
                    )
                } else {
                    (
                        check_first_target(
                            system,
                            target,
                            &first_states,
                            over.as_ref(),
                            &mut evaluated,
                            ctx,
                        )?,
                        check_first_target(
                            system,
                            target,
                            &second_states,
                            over.as_ref(),
                            &mut evaluated,
                            ctx,
                        )?,
                    )
                };
            let differs = first != second;
            let settlement = if first_ok && second_ok && differs {
                GraphReplaySettlement::Reproduced
            } else {
                inconclusive(Category::Violation, Category::Success)
            };
            (settlement, None, None)
        }
        GraphEvidence::Undefined {
            stem, undefined, ..
        } => {
            let replayed = replay_graph_path(system, timed, stem, ctx)?;
            let matches = replay_claim_undefined(
                system,
                loci,
                claim,
                &replayed.positions,
                over.as_ref(),
                undefined,
                ctx,
            )?;
            (
                if matches {
                    GraphReplaySettlement::Reproduced
                } else {
                    inconclusive(Category::Violation, Category::Success)
                },
                None,
                None,
            )
        }
    };
    Ok(result(settlement, evaluated, closure_nodes, first_target))
}

/// FSpec FR-393 "Validation": an `undefined` arm's `transition` is one the
/// subject tests at the stem's last state, enabled there or with a guard that
/// has no value.
#[implements("FSpec-FR-393-AC-5")]
pub(super) fn admit_tested_transition(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    transition: &filament_semantic_value::model_transition::ModelTransition,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let expansion = system
        .successors(state, ctx)
        .map_err(|stop| expansion_fault(ctx, stop, "state-graph-undefined-guard-expansion"))?;
    let enabled = expansion
        .successors
        .iter()
        .any(|(found, _)| found == transition);
    let guarded = expansion
        .findings
        .iter()
        .filter_map(|finding| finding.undefined_contract())
        .any(|contract| contract.guard_of.as_ref() == Some(transition));
    if enabled || guarded {
        Ok(())
    } else {
        Err(invalid("/undefined/where/transition"))
    }
}

#[implements("FR-170-AC-7", "FR-168-AC-16")]
fn replay_claim_undefined(
    system: &ModelSystem<'_>,
    loci: Loci<'_>,
    claim: &CheckedStateGraphClaim,
    positions: &[Position],
    over: Option<&ObjectReference>,
    undefined: &crate::model_check::state_graph::GraphUndefined,
    ctx: &mut EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    let Some((_, state_key)) = positions.last() else {
        return Err(fault("undefined-has-initial"));
    };
    if *state_key != undefined.state_key {
        return Ok(false);
    }
    if let Some(transition) = undefined.transition.as_ref() {
        if undefined.predicate.is_some() || undefined.locus.is_none() {
            return Ok(false);
        }
        let Some(locus) = undefined.locus.as_ref() else {
            return Ok(false);
        };
        let Some(clause) = loci.state_clause_at(locus, false, ctx) else {
            return Err(ReplayRefusal::ModelGraphMismatch {
                member: "undefined_locus",
            });
        };
        let last = positions
            .last()
            .ok_or_else(|| fault("undefined-has-initial"))?;
        admit_tested_transition(system, &last.0, transition, ctx)?;
        for (index, (state, _)) in positions.iter().enumerate() {
            let expansion = system.successors(state, ctx).map_err(|stop| {
                expansion_fault(ctx, stop, "state-graph-undefined-guard-expansion")
            })?;
            let matched = expansion
                .findings
                .iter()
                .filter_map(|finding| finding.undefined_contract())
                .any(|contract| {
                    contract.clause == clause
                        && contract.guard_of.as_ref() == Some(transition)
                        && undefined.has_cause(&contract.cause)
                });
            if matched {
                return Ok(index + 1 == positions.len());
            }
        }
        return Ok(false);
    }
    if undefined.predicate.is_none() {
        let Some(locus) = undefined.locus.as_ref() else {
            return Ok(false);
        };
        let mut locus_resolved = false;
        for (index, (state, _)) in positions.iter().enumerate() {
            let expansion = system.successors(state, ctx).map_err(|stop| {
                expansion_fault(ctx, stop, "state-graph-undefined-subject-expansion")
            })?;
            let has_successor = !expansion.successors.is_empty();
            let terminal = loci.terminal_at(locus)?;
            if let Some(terminal) = terminal {
                locus_resolved = true;
                if let TerminalClass::Undefined { model, cause } = system
                    .terminal_class(state, has_successor, ctx)
                    .map_err(|stop| expansion_fault(ctx, stop, "state-graph-undefined-terminal"))?
                {
                    if model == terminal && undefined.has_cause(&cause) {
                        return Ok(index + 1 == positions.len());
                    }
                }
            }
            if let Some(constraint) = loci.state_clause_at(locus, true, ctx) {
                locus_resolved = true;
                match system.constraint_value(state, &constraint, ctx) {
                    Ok(fsl_eval::simulation::ConstraintValue::Undefined { cause, .. })
                        if undefined.has_cause(&cause) =>
                    {
                        return Ok(index + 1 == positions.len());
                    }
                    Ok(fsl_eval::simulation::ConstraintValue::Undefined { .. })
                    | Ok(fsl_eval::simulation::ConstraintValue::Boundary) => return Ok(false),
                    Ok(fsl_eval::simulation::ConstraintValue::Holds) => {}
                    Ok(fsl_eval::simulation::ConstraintValue::FamilyIncomplete(cause)) => {
                        return Err(ReplayRefusal::FamilyIncomplete(cause));
                    }
                    Err(_) => return Err(fault("state-graph-undefined-constraint")),
                }
            }
        }
        if locus_resolved {
            return Ok(false);
        }
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "undefined_locus",
        });
    }
    for (index, (state, _)) in positions.iter().enumerate() {
        for (role, predicate) in claim_predicates(claim) {
            if Some(role) != undefined.predicate {
                continue;
            }
            if let PredicateReading::Undefined { cause, location } =
                read_predicate(system, predicate, state, over, ctx)?
            {
                return Ok(index + 1 == positions.len()
                    && undefined.has_cause(&cause)
                    && location == undefined.locus);
            }
        }
    }
    Ok(false)
}

#[implements("FR-289-AC-3", "FR-170-AC-5")]
fn bind_over(
    system: &ModelSystem<'_>,
    claim: &CheckedStateGraphClaim,
    evidence: &GraphEvidence<crate::model_check::state_graph::WitnessSourceWire>,
    over: Option<&ObjectReference>,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    if graph_over(system, claim, evidence, ctx)?.as_ref() != over {
        return Err(refused(ModelTraceRefusal::OverBinding));
    }
    Ok(())
}

fn bind_instance(
    system: &ModelSystem<'_>,
    claim: &CheckedStateGraphClaim,
    evidence: &GraphEvidence<crate::model_check::state_graph::WitnessSourceWire>,
    instance: &crate::model_check::state_graph::StateGraphInstanceOutcome,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    use crate::model_check::state_graph::StateGraphOutcome;
    bind_over(system, claim, evidence, instance.over.as_ref(), ctx)?;
    let matches = match (&instance.outcome, evidence) {
        (
            StateGraphOutcome::Witnessed { paths, .. }
            | StateGraphOutcome::WitnessedUnchecked { paths, .. }
            | StateGraphOutcome::HoldsReduced {
                witnesses: Some(paths),
                ..
            },
            GraphEvidence::Witness {
                paths: evidence, ..
            },
        ) => {
            paths.len() == evidence.len()
                && paths.iter().zip(evidence).all(|(native, (path, source))| {
                    matches!(path, WitnessPath::Path(path) if path == &native.path)
                        && same_witness_source(source, &native.source)
                })
        }
        (
            StateGraphOutcome::Trapped { stem: native },
            GraphEvidence::Trap {
                stem,
                closure: TrapClosure::StateGraph,
                ..
            },
        ) => native == stem,
        (
            StateGraphOutcome::PathPair {
                stem: native,
                first: a,
                second: b,
            },
            GraphEvidence::PathPair {
                stem,
                first,
                second,
                ..
            },
        ) => native == stem && a == first && b == second,
        (
            StateGraphOutcome::Undefined {
                stem: native,
                undefined: original,
            },
            GraphEvidence::Undefined {
                stem, undefined, ..
            },
        ) => native == stem && original == undefined,
        _ => false,
    };
    if matches {
        Ok(())
    } else {
        Err(ReplayRefusal::ModelGraphMismatch {
            member: "native_instance_evidence",
        })
    }
}

/// Bind the recorded provenance to the native row without producer encoding.
fn same_witness_source(
    recorded: &crate::model_check::state_graph::WitnessSourceWire,
    native: &crate::model_check::state_graph::WitnessSource,
) -> bool {
    use crate::model_check::state_graph::{WitnessSource, WitnessSourceWire};
    match (recorded, native) {
        (WitnessSourceWire::Explored, WitnessSource::Explored) => true,
        (WitnessSourceWire::Sampled { seed, trace_index }, WitnessSource::Sampled(provenance)) => {
            *seed == provenance.seed.to_string() && *trace_index == provenance.trace.to_string()
        }
        (WitnessSourceWire::Unrolled { depth }, WitnessSource::Unrolled { depth: original }) => {
            *depth == original.to_string()
        }
        _ => false,
    }
}

fn graph_over<S>(
    system: &ModelSystem<'_>,
    claim: &CheckedStateGraphClaim,
    evidence: &GraphEvidence<S>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ObjectReference>, ReplayRefusal> {
    match (claim.over(), evidence.over()) {
        (None, []) => Ok(None),
        (Some(parameter), [instance]) => {
            let admitted = super::replay::claim_instances_for_replay(
                system,
                &filament_exact::ValueType::Reference(parameter.object().clone()),
                ctx,
            )?;
            let model_instance = admitted
                .as_slice()
                .iter()
                .find(|candidate| {
                    candidate.population == instance.population && candidate.key == instance.key
                })
                .ok_or_else(|| refused(ModelTraceRefusal::OverBinding))?;
            system
                .written_reference(
                    parameter.object().clone(),
                    model_instance,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|stop| ReplayRefusal::Stopped(Box::new(stop)))?
                .map(Some)
                .map_err(|_| fault("state-graph-over-reference"))
        }
        _ => Err(refused(ModelTraceRefusal::OverBinding)),
    }
}

#[implements("FR-170-AC-10")]
#[implements("FR-1051-AC-20", "FR-1051-AC-21", "FR-1051-AC-22")]
fn admit_digital_state_graph(
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedStateGraphClaim,
    span: fsl_foundation::Span,
) -> Result<(), ReplayRefusal> {
    if crate::digital_closed_constraint(timed).is_some() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "digital_subject",
        });
    }
    if let Some(declined) = crate::not_digitisable_from_state_graph(claim, span) {
        return Err(refused(ModelTraceRefusal::NotDigitisable(declined)));
    }
    Ok(())
}

#[implements("FR-170-AC-10", "FR-1051-AC-20")]
fn digital_state_graph_truth<S>(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedStateGraphClaim,
    evidence: &GraphEvidence<S>,
    max_states: u64,
    max_transitions: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    let graph = CheckedDigitalGraph::explore(timed, max_states, max_transitions, ctx)
        .map_err(|stop| digital_refusal(ctx, stop))?;
    let over = graph_over(system, claim, evidence, ctx)?;
    // The only form read here: the others are refused before replay (FR-243).
    let StateGraphFormView::Possible { .. } = claim.form().view() else {
        return Err(ReplayRefusal::ModelGraphMismatch { member: "timing" });
    };
    let mut target_values = Vec::new();
    target_values
        .try_reserve_exact(graph.nodes.len())
        .map_err(
            |_| ReplayRefusal::ReplayMaterializationHostAllocationFailed {
                requested: graph.nodes.len(),
            },
        )?;
    for node in &graph.nodes {
        let reading = read_predicate(
            system,
            Slot {
                claim,
                role: PredicateRole::Target,
            },
            node.discrete(),
            over.as_ref(),
            ctx,
        )?;
        target_values.push(match reading {
            PredicateReading::True => true,
            PredicateReading::False => false,
            _ => {
                return Err(ReplayRefusal::ModelGraphMismatch {
                    member: "digital_state_graph_predicate",
                })
            }
        });
    }
    let reaches_target = digital_predecessors(&graph, &target_values);
    Ok(graph
        .initials
        .iter()
        .all(|initial| reaches_target[*initial]))
}

fn digital_predecessors(graph: &CheckedDigitalGraph, target: &[bool]) -> Vec<bool> {
    let mut reaches = target.to_vec();
    let mut queue: VecDeque<usize> = reaches
        .iter()
        .enumerate()
        .filter_map(|(index, yes)| yes.then_some(index))
        .collect();
    while let Some(node) = queue.pop_front() {
        for (source, _) in graph.edges.iter().filter(|(_, to)| *to == node) {
            if !reaches[*source] {
                reaches[*source] = true;
                queue.push_back(*source);
            }
        }
    }
    reaches
}

/// The checker's own integer-clock graph of a closed timed subject: every
/// clock capped one grid unit above the largest constant the checked model
/// compares with, whole-unit delay edges and discrete step edges. It is built
/// here from the timed port and `timed::model_constants`, not by the
/// producer's exploration (FR-1051 AC-2).
struct CheckedDigitalGraph {
    nodes: Vec<fsl_eval::simulation::model::TimedState>,
    edges: Vec<(usize, usize)>,
    initials: Vec<usize>,
}

/// Why the graph was not built: it passed a limit or the subject cannot
/// bound it, or the kernel stopped one of its operations.
enum DigitalStop {
    /// The graph passed a limit or the timed port could not read a state.
    Unbounded,
    /// The kernel stopped an operation under the route's bounds.
    Stopped(fsl_eval::simulation::ExpansionFailure),
}

impl From<filament_exact::Stop> for DigitalStop {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stopped(fsl_eval::simulation::ExpansionFailure::from_stop(stop))
    }
}

/// A kernel stop is carried; any other stop is a graph the subject cannot
/// bound.
fn digital_refusal(_ctx: &EvalContext<'_>, stop: DigitalStop) -> ReplayRefusal {
    match stop {
        DigitalStop::Stopped(fsl_eval::simulation::ExpansionFailure::Stopped(record)) => {
            ReplayRefusal::Stopped(Box::new(record))
        }
        DigitalStop::Stopped(stop @ fsl_eval::simulation::ExpansionFailure::Allocation { .. }) => {
            ReplayRefusal::NativeExpansion(stop)
        }
        DigitalStop::Stopped(fsl_eval::simulation::ExpansionFailure::Fault(_)
        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
            ReplayRefusal::ModelGraphMismatch {
                member: "timed-expansion",
            }
        }
        DigitalStop::Unbounded => ReplayRefusal::ModelGraphMismatch {
            member: "digital_state_graph",
        },
    }
}

/// The greatest common divisor of two positive integers, by Euclid's
/// algorithm under the route's bounds.
fn gcd(
    left: &filament_exact::Integer,
    right: &filament_exact::Integer,
    ctx: &EvalContext<'_>,
) -> Result<filament_exact::Integer, filament_exact::Stop> {
    use crate::certificate::exact_ops::{copy_integer, floor_div_mod};
    let mut left = copy_integer(left, ctx)?;
    let mut right = copy_integer(right, ctx)?;
    while !right.is_zero() {
        let (_, remainder) = floor_div_mod(&left, &right, ctx)?;
        left = right;
        right = remainder;
    }
    Ok(left)
}

/// The clock grid unit: one over the least common multiple of the
/// denominators of `constants`.
fn grid_unit(
    constants: &[&filament_exact::Rational],
    ctx: &EvalContext<'_>,
) -> Result<filament_exact::Rational, filament_exact::Stop> {
    use crate::certificate::exact_ops::{floor_div_mod, integer, ratio};
    use filament_exact::{Integer, IntegerArithmetic};
    let mut scale = Integer::one();
    for constant in constants {
        let denominator = constant.denominator();
        let common = gcd(&scale, denominator, ctx)?;
        let (part, _) = floor_div_mod(&scale, &common, ctx)?;
        scale = integer(IntegerArithmetic::Multiply(&part, denominator), ctx)?;
    }
    ratio(&Integer::one(), &scale, ctx)
}

/// The clock cap: one grid `unit` above the largest of `constants`, or the
/// unit itself when there is none.
fn clock_cap(
    constants: &[&filament_exact::Rational],
    unit: &filament_exact::Rational,
    ctx: &EvalContext<'_>,
) -> Result<filament_exact::Rational, filament_exact::Stop> {
    use crate::certificate::exact_ops::{order, rational, whole};
    use filament_exact::RationalArithmetic;
    let mut largest: Option<&filament_exact::Rational> = None;
    for constant in constants {
        let greater = match largest {
            None => true,
            Some(current) => order(constant, current, ctx)? == core::cmp::Ordering::Greater,
        };
        if greater {
            largest = Some(constant);
        }
    }
    match largest {
        Some(largest) => rational(RationalArithmetic::Add(largest, unit), ctx),
        None => {
            let zero = whole(&filament_exact::Integer::zero(), ctx)?;
            rational(RationalArithmetic::Add(&zero, unit), ctx)
        }
    }
}

/// `state` with every clock capped at `cap`.
fn capped(
    state: fsl_eval::simulation::model::TimedState,
    cap: &filament_exact::Rational,
    ctx: &EvalContext<'_>,
) -> Result<fsl_eval::simulation::model::TimedState, filament_exact::Stop> {
    use crate::certificate::exact_ops::{copy_rational, growth, order};
    use fsl_eval::simulation::model::{ClockValuation, TimedState};
    let (discrete, clocks) = state.into_parts();
    let mut values = Vec::new();
    growth(&mut values, clocks.values().len(), ctx)?;
    for value in clocks.values() {
        let lower = if order(value, cap, ctx)? == core::cmp::Ordering::Greater {
            cap
        } else {
            value
        };
        values.push(copy_rational(lower, ctx)?);
    }
    let clocks = ClockValuation::new(values, ctx.bounds(), ctx.builder())?;
    Ok(TimedState::new(discrete, clocks))
}

impl CheckedDigitalGraph {
    #[implements("FR-170-AC-10")]
    fn explore(
        timed: &TimedSystem<'_, '_>,
        max_states: u64,
        max_transitions: u64,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, DigitalStop> {
        use fsl_eval::simulation::model::{TimedState, TimedStop};

        let constants = crate::timed::model_constants(timed);
        let unit = grid_unit(&constants, ctx)?;
        let cap = clock_cap(&constants, &unit, ctx)?;
        let mut graph = Self {
            nodes: Vec::new(),
            edges: Vec::new(),
            initials: Vec::new(),
        };
        let mut indices = StateKeyMap::<usize>::default();
        let mut queue = VecDeque::new();
        let key_of = |state: &TimedState, ctx: &EvalContext<'_>| {
            timed.state_key(state, ctx).map_err(|error| match error {
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                ) => DigitalStop::Stopped(fsl_eval::simulation::ExpansionFailure::allocation(
                    requested,
                )),
                fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                    DigitalStop::Stopped(fsl_eval::simulation::ExpansionFailure::Stopped(stop))
                }
                fsl_eval::simulation::model::ModelKeyError::KernelFailure(failure) => {
                    DigitalStop::Stopped(fsl_eval::simulation::ExpansionFailure::from_stop(failure.0))
                }
                _ => DigitalStop::Unbounded,
            })
        };
        let timed_stop = |stop: TimedStop| match stop {
            TimedStop::PredicateStopped(stop) => {
                DigitalStop::Stopped(fsl_eval::simulation::ExpansionFailure::from_stop(stop))
            }
            TimedStop::Expansion(stop) => DigitalStop::Stopped(stop),
            _ => DigitalStop::Unbounded,
        };
        let mut admit = |graph: &mut Self,
                         queue: &mut VecDeque<usize>,
                         state: TimedState,
                         ctx: &EvalContext<'_>|
         -> Result<usize, DigitalStop> {
            let key = key_of(&state, ctx)?;
            if let Some(&index) = indices.get(&key) {
                return Ok(index);
            }
            if u64::try_from(graph.nodes.len()).unwrap_or(u64::MAX) >= max_states {
                return Err(DigitalStop::Unbounded);
            }
            crate::certificate::exact_ops::growth(&mut graph.nodes, 1, ctx)?;
            graph.nodes.push(state);
            indices.insert(key, graph.nodes.len() - 1);
            queue.push_back(graph.nodes.len() - 1);
            Ok(graph.nodes.len() - 1)
        };
        let link = |graph: &mut Self,
                    from: usize,
                    to: usize,
                    ctx: &EvalContext<'_>|
         -> Result<(), DigitalStop> {
            if u64::try_from(graph.edges.len()).unwrap_or(u64::MAX) >= max_transitions {
                return Err(DigitalStop::Unbounded);
            }
            crate::certificate::exact_ops::growth(&mut graph.edges, 1, ctx)?;
            graph.edges.push((from, to));
            Ok(())
        };
        let initials = timed
            .initial(ctx)
            .map_err(|stop| timed_stop(TimedStop::Expansion(stop)))?;
        for initial in initials {
            let index = admit(&mut graph, &mut queue, capped(initial, &cap, ctx)?, ctx)?;
            crate::certificate::exact_ops::growth(&mut graph.initials, 1, ctx)?;
            graph.initials.push(index);
        }
        while let Some(from) = queue.pop_front() {
            ctx.bounds().poll()?;
            let state = graph.nodes[from].clone();
            if let Some(next) = timed.delay(&state, &unit, ctx).map_err(timed_stop)? {
                let next = capped(next, &cap, ctx)?;
                if key_of(&next, ctx)? != key_of(&state, ctx)? {
                    let to = admit(&mut graph, &mut queue, next, ctx)?;
                    link(&mut graph, from, to, ctx)?;
                }
            }
            // A step guard with no value leaves the node without discrete
            // steps; any other stop ends the graph.
            let steps = match timed.steps(&state, ctx) {
                Ok(steps) => steps,
                Err(TimedStop::Undecided(reading)) if reading.cause.is_some() => Vec::new(),
                Err(stop) => return Err(timed_stop(stop)),
            };
            for (_, next) in steps {
                let next = capped(next, &cap, ctx)?;
                let to = admit(&mut graph, &mut queue, next, ctx)?;
                link(&mut graph, from, to, ctx)?;
            }
        }
        Ok(graph)
    }
}

fn path_initial(path: &WitnessPath) -> usize {
    match path {
        WitnessPath::Path(path) => path.initial as usize,
        WitnessPath::Lasso(lasso) => lasso.path.initial as usize,
    }
}

/// One predicate of a claim, read through the evaluator port by its role.
#[derive(Clone, Copy)]
struct Slot<'a> {
    claim: &'a CheckedStateGraphClaim,
    role: PredicateRole,
}

fn target_role(_claim: &CheckedStateGraphClaim) -> PredicateRole {
    PredicateRole::Target
}

fn source_role(claim: &CheckedStateGraphClaim) -> PredicateRole {
    match claim.form().view() {
        StateGraphFormView::Possible { .. } => PredicateRole::Target,
        StateGraphFormView::AlwaysPossible { .. } => PredicateRole::From,
        StateGraphFormView::UniquePath { .. } => PredicateRole::From,
    }
}

fn from_target_roles(claim: &CheckedStateGraphClaim) -> (Option<Slot<'_>>, Slot<'_>) {
    let slot = |role| Slot { claim, role };
    match claim.form().view() {
        StateGraphFormView::Possible { .. } => (None, slot(PredicateRole::Target)),
        StateGraphFormView::AlwaysPossible { .. } | StateGraphFormView::UniquePath { .. } => {
            (Some(slot(PredicateRole::From)), slot(PredicateRole::Target))
        }
    }
}

fn claim_predicates(claim: &CheckedStateGraphClaim) -> Vec<(PredicateRole, Slot<'_>)> {
    let (from, target) = from_target_roles(claim);
    from.into_iter()
        .chain([target])
        .map(|slot| (slot.role, slot))
        .collect()
}

#[implements("FR-940-AC-11")]
fn read_predicate(
    system: &ModelSystem<'_>,
    slot: Slot<'_>,
    state: &ModelSimState,
    over: Option<&ObjectReference>,
    ctx: &mut EvalContext<'_>,
) -> Result<PredicateReading, ReplayRefusal> {
    let (from, target) = fsl_semantics::source::node_predicates(slot.claim.form());
    let predicate = match slot.role {
        PredicateRole::From => from,
        PredicateRole::Target => Some(target),
    };
    if predicate.is_none_or(CheckedStatePredicate::is_constant_true) {
        return Ok(PredicateReading::True);
    }
    let predicates = [(slot.claim, slot.role, over)];
    system
        .state_graph_predicates(state, &predicates, ctx)
        .map_err(|stop| expansion_fault(ctx, stop, "state-graph-predicate-reading"))
        .and_then(|mut readings| {
            readings
                .pop()
                .ok_or_else(|| fault("state-graph-predicate-result"))
        })
}

fn target_read(
    system: &ModelSystem<'_>,
    claim: &CheckedStateGraphClaim,
    state: &ModelSimState,
    over: Option<&ObjectReference>,
    ctx: &mut EvalContext<'_>,
) -> Result<PredicateReading, ReplayRefusal> {
    let (_, target) = from_target_roles(claim);
    read_predicate(system, target, state, over, ctx)
}

fn record_reading(
    role: PredicateRole,
    reading: PredicateReading,
    evaluated: &mut Vec<(PredicateRole, bool)>,
) -> Result<bool, ReplayRefusal> {
    match reading {
        PredicateReading::True => {
            evaluated.push((role, true));
            Ok(true)
        }
        PredicateReading::False => {
            evaluated.push((role, false));
            Ok(false)
        }
        PredicateReading::Undefined { .. } | PredicateReading::Refused(_) => Ok(false),
    }
}

pub(super) fn replay_path(
    system: &ModelSystem<'_>,
    path: &ModelPath,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<Position>, ReplayRefusal> {
    let initial = system
        .try_initial(ctx)
        .map_err(crate::model_check::replay::native_construction)?;
    let state = initial.get(path.initial as usize).cloned().ok_or_else(|| {
        refused(ModelTraceRefusal::InitialState {
            index: path.initial as usize,
            count: initial.len(),
        })
    })?;
    replay_steps(system, state, &path.steps, ctx)
}

fn replay_graph_path(
    system: &ModelSystem<'_>,
    timed: Option<&TimedSystem<'_, '_>>,
    path: &ModelPath,
    ctx: &mut EvalContext<'_>,
) -> Result<GraphPathReplay, ReplayRefusal> {
    let Some(timed) = timed else {
        return Ok(GraphPathReplay {
            positions: replay_path(system, path, ctx)?,
            final_timed: None,
        });
    };
    let initials = timed
        .initial(ctx)
        .map_err(crate::model_check::replay::native_construction)?;
    let state = initials
        .get(path.initial as usize)
        .cloned()
        .ok_or_else(|| {
            refused(ModelTraceRefusal::InitialState {
                index: path.initial as usize,
                count: initials.len(),
            })
        })?;
    let (positions, final_timed) = replay_timed_steps(timed, state, &path.steps, ctx)?;
    Ok(GraphPathReplay {
        positions,
        final_timed: Some(final_timed),
    })
}

fn replay_graph_steps(
    system: &ModelSystem<'_>,
    timed: Option<&TimedSystem<'_, '_>>,
    start: ModelSimState,
    timed_start: Option<fsl_eval::simulation::model::TimedState>,
    steps: &[ModelStep],
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<Position>, ReplayRefusal> {
    match (timed, timed_start) {
        (Some(timed), Some(start)) => {
            replay_timed_steps(timed, start, steps, ctx).map(|(path, _)| path)
        }
        (Some(_), None) => Err(fault("state-graph-timed-path-start")),
        (None, None) => replay_steps(system, start, steps, ctx),
        (None, Some(_)) => Err(fault("state-graph-untimed-path-start")),
    }
}

fn replay_timed_steps(
    timed: &TimedSystem<'_, '_>,
    start: fsl_eval::simulation::model::TimedState,
    steps: &[ModelStep],
    ctx: &mut EvalContext<'_>,
) -> Result<(Vec<Position>, fsl_eval::simulation::model::TimedState), ReplayRefusal> {
    let key = timed
        .state_key(&start, ctx)
        .map_err(|error| model_key_fault(ctx, error, "state-graph-timed-state-key"))?;
    let mut positions = vec![(start.discrete().clone(), key)];
    let mut current = start;
    for (index, step) in steps.iter().enumerate() {
        let delay = step
            .delay
            .as_ref()
            .ok_or_else(|| refused(ModelTraceRefusal::MissingDelay { step: Some(index) }))?;
        let Some(delayed) = timed
            .delay(&current, delay, ctx)
            .map_err(|stop| timed_fault(ctx, stop, "state-graph-timed-delay"))?
        else {
            let recorded = delay
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| stop_refusal(ctx, stop))?;
            return Err(refused(ModelTraceRefusal::DelayNotAdmissible {
                step: Some(index),
                delay: recorded,
                bar: if delay.numerator().is_negative() {
                    super::replay::DelayBar::Negative
                } else if timed.tick_period().is_some() {
                    super::replay::DelayBar::TickSource
                } else {
                    super::replay::DelayBar::TimeInvariant("timed state invariant".to_owned())
                },
            }));
        };
        let successors = timed
            .steps(&delayed, ctx)
            .map_err(|stop| timed_fault(ctx, stop, "state-graph-timed-expansion"))?;
        let mut enabled = false;
        let mut reached = Vec::new();
        let mut found = None;
        for (transition, state) in successors {
            if transition.transition() != &step.transition {
                continue;
            }
            enabled = true;
            let key = timed
                .state_key(&state, ctx)
                .map_err(|error| model_key_fault(ctx, error, "state-graph-timed-state-key"))?;
            reached.push(key.clone());
            if key == step.post_state {
                found = Some((state, key));
                break;
            }
        }
        let Some((state, key)) = found else {
            if !enabled {
                return Err(refused(ModelTraceRefusal::NotEnabled {
                    step: index,
                    transition: Box::new(step.transition.clone()),
                }));
            }
            return Err(refused(ModelTraceRefusal::PostState {
                step: index,
                recorded: step.post_state.clone(),
                reached,
            }));
        };
        positions.push((state.discrete().clone(), key));
        current = state;
    }
    Ok((positions, current))
}

#[implements("FR-170-AC-13")]
fn replay_steps(
    system: &ModelSystem<'_>,
    start: ModelSimState,
    steps: &[ModelStep],
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<Position>, ReplayRefusal> {
    let (bytes, _) = system
        .state_key(
            &start,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            ctx,
        )
        .map_err(|error| key_fault(ctx, error, "state-graph-state-key"))?;
    let key = StateKey::from_canonical_bytes(bytes);
    let mut positions = vec![(start, key)];
    for (index, step) in steps.iter().enumerate() {
        if step.delay.is_some() {
            return Err(refused(ModelTraceRefusal::UntimedDelay {
                step: Some(index),
            }));
        }
        let current = positions
            .last()
            .ok_or_else(|| fault("state-graph-path-position"))?;
        let successors = system
            .successors_by(&current.0, &step.transition, ctx)
            .map_err(|stop| expansion_fault(ctx, stop, "state-graph-path-expansion"))?;
        if successors.is_empty() {
            return Err(refused(ModelTraceRefusal::NotEnabled {
                step: index,
                transition: Box::new(step.transition.clone()),
            }));
        }
        let mut reached = Vec::new();
        for next in successors {
            let (bytes, _) = system
                .state_key(
                    &next,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    ctx,
                )
                .map_err(|error| key_fault(ctx, error, "state-graph-state-key"))?;
            let key = StateKey::from_canonical_bytes(bytes);
            reached.push(key.clone());
            if key == step.post_state {
                positions.push((next, key));
                break;
            }
        }
        if positions
            .last()
            .is_none_or(|position| position.1 != step.post_state)
        {
            return Err(refused(ModelTraceRefusal::PostState {
                step: index,
                recorded: step.post_state.clone(),
                reached,
            }));
        }
    }
    Ok(positions)
}

fn check_target_endpoint(
    system: &ModelSystem<'_>,
    target: Slot<'_>,
    states: &[Position],
    over: Option<&ObjectReference>,
    evaluated: &mut Vec<(PredicateRole, bool)>,
    ctx: &mut EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    let Some((state, _)) = states.last() else {
        return Err(fault("target-path-has-no-endpoint"));
    };
    let reading = read_predicate(system, target, state, over, ctx)?;
    record_reading(target.role, reading, evaluated)
}

fn check_first_target(
    system: &ModelSystem<'_>,
    target: Slot<'_>,
    states: &[Position],
    over: Option<&ObjectReference>,
    evaluated: &mut Vec<(PredicateRole, bool)>,
    ctx: &mut EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    for (index, (state, _)) in states.iter().enumerate() {
        let reading = read_predicate(system, target, state, over, ctx)?;
        match reading {
            PredicateReading::True => {
                evaluated.push((target.role, true));
                return Ok(index + 1 == states.len());
            }
            PredicateReading::False => {
                evaluated.push((target.role, false));
            }
            PredicateReading::Undefined { .. } | PredicateReading::Refused(_) => return Ok(false),
        }
    }
    Ok(false)
}

/// The state and transition ceilings of a closure exploration.
#[derive(Clone, Copy)]
struct ClosureBound {
    max_states: usize,
    max_transitions: usize,
}

fn explore_closure(
    system: &ModelSystem<'_>,
    initial: &ModelSimState,
    target: Slot<'_>,
    over: Option<&ObjectReference>,
    bound: ClosureBound,
    evaluated: &mut Vec<(PredicateRole, bool)>,
    ctx: &mut EvalContext<'_>,
) -> Result<(u64, Option<StateKey>, Option<StopRecord>), ReplayRefusal> {
    let ClosureBound {
        max_states,
        max_transitions,
    } = bound;
    let (bytes, _) = system
        .state_key(
            initial,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            ctx,
        )
        .map_err(|error| key_fault(ctx, error, "state-graph-state-key"))?;
    let key = StateKey::from_canonical_bytes(bytes);
    let mut seen = StateKeyMap::default();
    seen.insert(key.clone(), initial.clone());
    let mut queue = VecDeque::from([(key, initial.clone())]);
    let mut transitions = 0usize;
    while let Some((key, state)) = queue.pop_front() {
        let reading = read_predicate(system, target, &state, over, ctx)?;
        match reading {
            PredicateReading::True => {
                evaluated.push((target.role, true));
                return Ok((seen.len() as u64, Some(key), None));
            }
            PredicateReading::False => evaluated.push((target.role, false)),
            PredicateReading::Undefined { .. } | PredicateReading::Refused(_) => {
                return Ok((seen.len() as u64, Some(key), None));
            }
        }
        let expansion = system
            .successors(&state, ctx)
            .map_err(|stop| expansion_fault(ctx, stop, "state-graph-closure-expansion"))?;
        let mut successors = expansion.successors;
        let mut keyed = Vec::with_capacity(successors.len());
        for (transition, next) in successors.drain(..) {
            transitions = transitions.saturating_add(1);
            if transitions > max_transitions {
                return Ok((
                    seen.len() as u64,
                    None,
                    Some(ModelCheckLimit::MaxTransitions.stop_record(
                        max_transitions as u64,
                        Some(fsl_foundation::stop_record::StopNeeded {
                            amount: filament_exact::Needed::Exact(transitions as u64),
                            unit: fsl_foundation::stop_record::StopUnit::Count,
                        }),
                    )),
                ));
            }
            let (bytes, _) = system
                .state_key(
                    &next,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    ctx,
                )
                .map_err(|error| key_fault(ctx, error, "state-graph-state-key"))?;
            let key = StateKey::from_canonical_bytes(bytes);
            let transition_key = system
                .transition_key(&transition)
                .map_err(|_| fault("state-graph-transition-key"))?;
            keyed.push((transition_key, key, next));
        }
        keyed.sort_by(|left, right| (&left.0, &left.1).cmp(&(&right.0, &right.1)));
        for (_, key, next) in keyed {
            if seen.contains_key(&key) {
                continue;
            }
            if seen.len() >= max_states {
                return Ok((
                    seen.len() as u64,
                    None,
                    Some(ModelCheckLimit::MaxStates.stop_record(
                        max_states as u64,
                        Some(fsl_foundation::stop_record::StopNeeded {
                            amount: filament_exact::Needed::Exact(seen.len() as u64 + 1),
                            unit: fsl_foundation::stop_record::StopUnit::Count,
                        }),
                    )),
                ));
            }
            seen.insert(key.clone(), next.clone());
            queue.push_back((key, next));
        }
    }
    Ok((seen.len() as u64, None, None))
}

/// The refusal of an expansion that stopped: preserve a carried kernel stop.
pub(super) fn expansion_fault(
    _ctx: &EvalContext<'_>,
    stop: fsl_eval::simulation::ExpansionFailure,
    cause: &'static str,
) -> ReplayRefusal {
    match stop {
        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
            ReplayRefusal::Stopped(Box::new(record))
        }
        stop @ fsl_eval::simulation::ExpansionFailure::Allocation { .. } => {
            ReplayRefusal::NativeExpansion(stop)
        }
        fsl_eval::simulation::ExpansionFailure::Fault(_)
        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => fault(cause),
    }
}

fn graph_claim_refusal(refusal: PendingClauseForm, ctx: &EvalContext<'_>) -> ReplayRefusal {
    match refusal.into_stop() {
        Ok(stop) => ReplayRefusal::Stopped(Box::new(stop)),
        Err(_) => ReplayRefusal::ModelGraphMismatch {
            member: "claim_identity",
        },
    }
}

/// The refusal of a state key that was not built: a kernel stop is carried,
/// and an identity with no encoding is the replay's `cause` fault.
pub(super) fn key_fault(
    ctx: &EvalContext<'_>,
    error: fsl_eval::simulation::StateKeyError,
    cause: &'static str,
) -> ReplayRefusal {
    match error {
        fsl_eval::simulation::StateKeyError::Stopped(stop) => {
            ReplayRefusal::Stopped(Box::new(stop))
        }
        fsl_eval::simulation::StateKeyError::NotAStop(failure) => {
            ReplayRefusal::NativeExpansion(crate::state_key_failure(failure))
        }
        fsl_eval::simulation::StateKeyError::Encoding(_) => fault(cause),
    }
}

/// The refusal of a timed state key that was not built: a kernel stop is
/// carried, and any other failure is the replay's `cause` fault.
fn model_key_fault(
    ctx: &EvalContext<'_>,
    error: fsl_eval::simulation::model::ModelKeyError,
    cause: &'static str,
) -> ReplayRefusal {
    match error {
        fsl_eval::simulation::model::ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        ) => ReplayRefusal::NativeExpansion(fsl_eval::simulation::ExpansionFailure::allocation(
            requested,
        )),
        fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
            ReplayRefusal::Stopped(Box::new(stop))
        }
        fsl_eval::simulation::model::ModelKeyError::KernelFailure(failure) => {
            ReplayRefusal::NativeExpansion(crate::state_key_failure(failure))
        }
        _ => fault(cause),
    }
}

/// The refusal of a timed step that stopped: an expansion is read as
/// [`expansion_fault`] reads it, a kernel stop is carried, and any other
/// stop is the replay's `cause` fault.
pub(super) fn timed_fault(
    ctx: &EvalContext<'_>,
    stop: fsl_eval::simulation::model::TimedStop,
    cause: &'static str,
) -> ReplayRefusal {
    match stop {
        fsl_eval::simulation::model::TimedStop::Expansion(stop) => {
            expansion_fault(ctx, stop, cause)
        }
        fsl_eval::simulation::model::TimedStop::PredicateStopped(stop) => stop_refusal(ctx, stop),
        _ => fault(cause),
    }
}

pub(super) fn inconclusive(proved: Category, replayed: Category) -> GraphReplaySettlement {
    GraphReplaySettlement::Inconclusive(DisagreementCause::Verdicts {
        proved: ReplayResultVerdict::from_category(proved),
        replayed: ReplayResultVerdict::from_category(replayed),
    })
}

pub(super) fn result(
    settlement: GraphReplaySettlement,
    evaluated_predicates: Vec<(PredicateRole, bool)>,
    closure_nodes: Option<u64>,
    first_target: Option<StateKey>,
) -> GraphReplayResult {
    GraphReplayResult {
        settlement,
        evaluated_predicates,
        closure_nodes,
        first_target,
        unique_path: false,
    }
}

/// Where an undefined locus is resolved: the source route's checked package,
/// or the package route's state clauses read from the admitted bytes
/// ([`PackageModelInput::state_clauses`]).
#[derive(Clone, Copy)]
pub(super) enum Loci<'a> {
    /// The recompiled source package.
    Source(&'a fsl_package_base::CheckedPackage),
    /// The package route's model-check input.
    Package(&'a fsl_eval::simulation::model::PackageModelInput<'a>),
}

impl Loci<'_> {
    /// The name of the state clause whose body is at `locus`; only a state
    /// constraint, a `constraint` clause (FR-158), when `constraint` is set.
    #[implements("FR-170-AC-7")]
    fn state_clause_at(
        self,
        locus: &filament_semantic_value::location::ExpressionLocation,
        constraint: bool,
        ctx: &EvalContext<'_>,
    ) -> Option<String> {
        match self {
            Self::Source(package) => package
                .checked()
                .state_clauses()
                .iter()
                .find(|clause| {
                    clause.body().root().location() == locus
                        && (!constraint
                            || clause.kind()
                                == filament_semantic_value::temporal::StateClauseKind::Constraint)
                })
                .map(|clause| clause.name().to_owned()),
            Self::Package(input) => input.state_clauses().iter().find_map(|entry| {
                // A constraint is the one clause that is neither an invariant
                // nor an operation's, as the model system resolves it.
                if constraint && (entry.invariant || entry.operation.is_some()) {
                    return None;
                }
                let body = input
                    .package()
                    .project_state_clause(&entry.identity, &entry.name, ctx.bounds(), ctx.builder())
                    .ok()?;
                let projection = body.projection();
                (projection.location(projection.root()) == Some(locus)).then(|| entry.name.clone())
            }),
        }
    }

    /// The model of the `terminal when` predicate whose body is at `locus`,
    /// by selection identity, on either route (FR-940).
    fn terminal_at(
        self,
        locus: &filament_semantic_value::location::ExpressionLocation,
    ) -> Result<Option<fsl_eval::simulation::model::TerminalModel>, ReplayRefusal> {
        let source;
        let input = match self {
            Self::Source(package) => {
                source = fsl_eval::simulation::model::ModelCheckInput::source(package);
                &source
            }
            Self::Package(input) => &input.input(),
        };
        input
            .terminal_at(locus)
            .map_err(|_| fault("state-graph-undefined-terminal-resolution"))
    }
}

/// The replay refusal of a claim-root read that did not resolve: a
/// cancellation stays one, a reached request `i2.*` limit refuses as that
/// stage limit naming its setting, bound and actual (FR-255 Behavior 1), and
/// anything else is a claim-identity mismatch.
fn claim_root_refusal(
    refusal: crate::model_check::identity::ClauseRootRefusal,
    ctx: &EvalContext<'_>,
) -> ReplayRefusal {
    use crate::model_check::identity::ClauseRootRefusal;
    match refusal {
        ClauseRootRefusal::Cancelled(cause) => crate::model_check::replay::cancelled(ctx, cause),
        ClauseRootRefusal::Stopped(stop) => stop_refusal(ctx, stop),
        ClauseRootRefusal::Limit(limit) => ReplayRefusal::Recompile {
            refusal: Box::new(crate::CompileRefusal::Limit(limit)),
            pointer: None,
        },
        ClauseRootRefusal::EmitLimit(refusal) => match refusal.limit() {
            Some(limit) => ReplayRefusal::Recompile {
                refusal: Box::new(crate::CompileRefusal::Limit(limit.clone())),
                pointer: None,
            },
            None => ReplayRefusal::ModelGraphMismatch {
                member: "claim_identity",
            },
        },
        _ => ReplayRefusal::ModelGraphMismatch {
            member: "claim_identity",
        },
    }
}

#[cfg(test)]
mod claim_root_refusal_tests {
    use super::*;
    use crate::model_check::identity::ClauseRootRefusal;
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;

    /// FR-255-AC-1: a claim-root read one byte under the request's
    /// `i2.input_bytes` refuses the replay as that stage limit, naming the
    /// setting, the bound and the size reached.
    #[trace("TC-3242", "FR-255-AC-1")]
    #[test]
    fn a_reached_i2_limit_refuses_the_replay_naming_setting_bound_and_actual() {
        let limit = LimitExceeded::new(Setting::I2InputBytes, 999, 1_000);
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let ReplayRefusal::Recompile { refusal, pointer } =
            claim_root_refusal(ClauseRootRefusal::Limit(limit), &ctx)
        else {
            panic!("a stage-limit refusal");
        };
        assert_eq!(pointer, None);
        let crate::CompileRefusal::Limit(named) = *refusal else {
            panic!("a limit refusal");
        };
        assert_eq!(named.setting(), Setting::I2InputBytes);
        assert_eq!(named.configured_bound(), 999);
        assert_eq!(named.actual(), 1_000);
    }

    #[trace("TC-595", "FR-170-AC-9")]
    #[test]
    fn a_certificate_stop_settles_only_at_a_bound_the_replay_row_names() {
        use fsl_foundation::stop_record::StopCause;

        let named = ModelCheckLimit::ZoneMaxCheckWork.stop_record(7, None);
        assert!(matches!(
            settle_certificate_stop(Box::new(named.clone())),
            Ok(settled) if settled == named
        ));
        for (cause, setting) in [
            (StopCause::ValueLimit, Some("value.integer_bits")),
            (StopCause::StorageLimit, Some("storage.builder_bytes")),
            (StopCause::Cancelled, None),
        ] {
            let mut record = named.clone();
            record.cause = cause;
            record.setting = setting;
            assert!(matches!(
                settle_certificate_stop(Box::new(record.clone())),
                Err(ReplayRefusal::Stopped(stop)) if *stop == record
            ));
        }
    }
}
