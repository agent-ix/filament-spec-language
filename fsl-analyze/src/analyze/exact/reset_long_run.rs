// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer of source-bound reset-position delay-ratio certificates.

use super::candidate::{sort, CandidateBudget};
use super::*;
use crate::exact_probabilistic::reset_long_run::{
    self as kernel, BuildError, EndpointSide, Expanded, Source, Stage,
};
use crate::exact_probabilistic::{decide_delay_long_run_mdp, LongRunResult, ProductAction};
use filament_exact::{Integer, ValueType};
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{PredicateReading, RegionCause};
use fsl_replay::{
    Corner, DigitalTail, LongRunOptimization, LongRunPolicyChoice, LongRunPolicyRow,
    LongRunProbabilityComponent, LongRunProbabilityDocument, NativeRegionKey, RegionClock,
    RegionKey, ResetLongRunAnchor, ResetLongRunControl, ResetLongRunDocument, ResetLongRunInterval,
    ResetLongRunRealization, ResetLongRunScope, ResetLongRunSide, Schedule,
};
use ix_trace_rs::implements;
use serde_json::{json, Value as JsonValue};

mod document;
use document::document;

#[implements("FR-204-AC-41", "FR-204-AC-45", "FR-204-AC-46", "FR-922-AC-12")]
#[implements("FR-480-AC-22", "FR-940-AC-61")]
#[implements("FR-621-AC-37")]
#[implements("FR-940-AC-39")]
pub(super) fn run<'borrow, 'ctx>(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    exec: &'borrow mut ItemExec<'ctx>,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport
where
    'ctx: 'borrow,
{
    let claim = request.claim;
    let ProbForm::LongRunFraction {
        predicate, bound, ..
    } = &claim.form()
    else {
        return broken();
    };
    let simulation = request.subject.simulation.clone();
    let subject = SubjectLimits {
        expansion: simulation.limits.expansion,
        meter: exec.ctx().bounds().limits(),
    };
    let limits = request.limits;
    if claim.activation().is_each()
        || !matches!(claim.scheduler(), ProbScheduler::Every)
        || !claim.fairness().is_empty()
        || predicate.clock_parts().is_some()
    {
        return outside_stage(
            request,
            cancel,
            exec,
            tamper,
            tamper_witness,
            subject,
            accounting,
        );
    }
    let system = match admit_in_scope(simulation.clone(), exec, cancel) {
        Ok(system) => system,
        Err(error) => return build_refusal(error, subject, exec),
    };
    let timed = match TimedSystem::for_subject(&system, claim.subject(), &exec.ctx()) {
        Ok(timed) => timed,
        Err(_) => return unavailable(subject, exec),
    };
    let document_limits = ProbabilityDocumentLimits {
        bytes: limits.document.bytes,
        storage_bytes: limits.document.storage_bytes,
        states: limits.model.limits.max_states,
        edges: limits.model.limits.max_transitions,
        scalar_bits: limits.max_rational_bits,
        state_edge_visits: limits.max_state_edge_visits,
    };
    let mut candidate = CandidateBudget::new(accounting::candidate(accounting, document_limits));
    let source = match kernel::source(
        &system,
        &timed,
        claim.subject(),
        accounting::timed_model(accounting, &limits),
        &mut candidate.admission(exec),
        candidate::NativeProbabilityOperations,
    ) {
        Ok(source) => source,
        Err(BuildError::UndefinedReplay) => {
            return super::long_run::run(request, cancel, exec, tamper, tamper_witness, accounting)
        }
        Err(BuildError::OutsideStage) => {
            return outside_stage(
                request,
                cancel,
                exec,
                tamper,
                tamper_witness,
                subject,
                accounting,
            )
        }
        Err(error) => return build_error(error, subject, exec),
    };
    let bindings = match bindings(&system, claim, exec) {
        Ok(bindings) => bindings,
        Err(error) => return build_refusal(error, subject, exec),
    };
    if let Err(error) =
        candidate.reserve(exec, usize::try_from(source.retained_bytes).unwrap_or(usize::MAX))
    {
        return document_failure(error, subject, exec);
    }
    let Some((states_per_binding, edges_per_binding)) = kernel::expanded_shape(&source) else {
        return settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: u64::try_from(limits.model.limits.max_states).unwrap_or(u64::MAX),
            },
            subject,
            exec,
        );
    };
    for (count, bound, name) in [
        (
            states_per_binding.checked_mul(bindings.len()),
            limits.model.limits.max_states,
            ModelCheckLimit::ExactProbMaxStates,
        ),
        (
            edges_per_binding.checked_mul(bindings.len()),
            limits.model.limits.max_transitions,
            ModelCheckLimit::ExactProbMaxTransitions,
        ),
    ] {
        if count.is_none_or(|count| count > bound) {
            return settled(
                ExactProbBuildIssue::Limit {
                    limit: name,
                    value: u64::try_from(bound).unwrap_or(u64::MAX),
                },
                subject,
                exec,
            );
        }
    }
    let item = match crate::engine_kernel::claim_identity::claim_identity(claim) {
        Ok(item) => item,
        Err(error) => return graph_failure(error, &limits, subject, exec),
    };
    let objective = match bound {
        Bound::AtLeast(_) => UnboundedObjective::Min,
        Bound::AtMost(_) => UnboundedObjective::Max,
    };
    let mut parts = Vec::new();
    for (instance, reference) in bindings {
        let mut held = Vec::new();
        for state in &source.states {
            let reading = system.state_predicates(
                &state.model,
                &[(predicate, reference.as_ref())],
                exec.ctx_mut(),
            );
            match reading {
                Ok(readings) => match readings.first() {
                    Some(PredicateReading::True) => held.push(true),
                    Some(PredicateReading::False) => held.push(false),
                    Some(PredicateReading::Refused(outcome)) => {
                        return build_refusal(
                            ProductRefusal::PredicateShared(outcome.clone()),
                            subject,
                            exec,
                        )
                    }
                    Some(PredicateReading::Undefined { .. }) => {
                        // Existing undefined-path production/replay owns the
                        // canonical concrete path, never a numerical verdict.
                        return super::long_run::run(
                            request,
                            cancel,
                            exec,
                            tamper,
                            tamper_witness,
                            accounting,
                        );
                    }
                    None => return broken(),
                },
                Err(error) => {
                    return build_refusal(ProductRefusal::Expansion(error), subject, exec)
                }
            }
        }
        // The key closure and the expansion share the route context.
        let identity = candidate.identity;
        let mut funding = candidate.admission(exec);
        let expanded = kernel::expand(
            &source,
            &held,
            instance.clone(),
            &mut |state, stage, funding| {
                product_key(
                    &system,
                    &timed,
                    &source,
                    reference.as_ref(),
                    state,
                    stage,
                    identity,
                    funding,
                )
            },
            &limits,
            &mut funding,
        );
        let expanded = match expanded {
            Ok(expanded) => expanded,
            Err(error) => return build_error(error, subject, exec),
        };
        let predicate = expanded
            .product
            .labels
            .iter()
            .map(|row| row[0])
            .collect::<Vec<_>>();
        let solution = match decide_delay_long_run_mdp(
            &expanded.product,
            &predicate,
            objective,
            &limits,
            exec,
        ) {
            Ok(solution) => solution,
            Err(error) => return unbounded_failure(error, &limits, subject, exec),
        };
        parts.push(Part {
            expanded,
            solution,
            reference,
        });
    }
    let mut document = match document(
        item.clone(),
        bound,
        &source,
        &parts,
        &system,
        timed.source().unit_node().clone(),
        &mut candidate,
        exec,
    ) {
        Ok(document) => document,
        Err(error) => return build_error(error, subject, exec),
    };
    let mut failing = None;
    for (part, data) in parts.iter().enumerate() {
        for (initial, _, state) in &data.expanded.product.initial {
            let Some(ExtRational::Finite(value)) = data.solution.values.get(state.index()) else {
                continue;
            };
            let holds = match bound_holds(bound, value, exec) {
                Ok(holds) => holds,
                Err(error) => {
                    let error = match error {
                        crate::exact_probabilistic::Fail::Stopped(stop) => {
                            ProbabilityDocumentError::Stopped(stop)
                        }
                        crate::exact_probabilistic::Fail::Kernel(stop) => {
                            ProbabilityDocumentError::Kernel(stop)
                        }
                    };
                    return document_failure(error, subject, exec);
                }
            };
            if !holds {
                failing = Some((part, *initial, *state));
                break;
            }
        }
        if failing.is_some() {
            break;
        }
    }
    let checker = match check_subject(&simulation, exec) {
        Some(Ok(checker)) => checker,
        Some(Err(error)) => return EngineReport::Refused(admission(&error)),
        None => return broken(),
    };
    if let Some((part, initial, state)) = failing {
        let subsystem =
            match fsl_replay::subsystem_from_reset_long_run(&document, document_limits, cancel) {
                Ok(subsystem) => subsystem,
                Err(error) => return document_failure(error, subject, exec),
            };
        let data = &parts[part];
        let Some(model) = source
            .initial
            .get(usize::try_from(initial).unwrap_or(usize::MAX))
            .and_then(|state| source.states.get(*state))
            .map(|state| state.model.clone())
        else {
            return broken();
        };
        let mut witness = ProbabilisticCounterexample {
            item: item.clone(),
            binding: data.reference.clone(),
            instance: None,
            initial: model,
            initial_key: wire_key(&data.expanded.product.states[state.index()])
                .expect("expanded key")
                .clone(),
            scheduler: Vec::new(),
            paths: Vec::new(),
            subsystem: Some(Box::new(subsystem)),
        };
        if let Some(tamper) = tamper_witness {
            tamper(&mut witness);
        }
        return finish_replay(
            checker.replay_witness(
                &item,
                &witness,
                accounting::replay(accounting, &limits),
                cancel,
            ),
            claim,
            &system,
            ReplayWitness {
                witness: &witness,
                scheduler: &[],
            },
            &limits,
            subject,
            cancel,
            exec,
        );
    }
    let values = match document
        .certificate
        .values
        .iter()
        .map(|row| {
            Ok(fsl_replay::ExactProbabilityValue {
                state: row.state.clone(),
                value: super::arithmetic::owned_copy(exec, &row.value)
                    .map_err(candidate::arithmetic_error)?,
            })
        })
        .collect::<Result<Vec<_>, ProbabilityDocumentError>>()
    {
        Ok(values) => values,
        Err(error) => return document_failure(error, subject, exec),
    };
    let mut certificate = ExactProbabilityCertificate { values };
    if let Some(tamper) = tamper {
        tamper(&mut certificate);
        document.certificate.values = match certificate
            .values
            .iter()
            .map(|row| {
                Ok(fsl_replay::ExactProbabilityValue {
                    state: row.state.clone(),
                    value: super::arithmetic::owned_copy(exec, &row.value)
                        .map_err(candidate::arithmetic_error)?,
                })
            })
            .collect::<Result<Vec<_>, ProbabilityDocumentError>>()
        {
            Ok(values) => values,
            Err(error) => return document_failure(error, subject, exec),
        };
    }
    let bytes = match fsl_replay::write_reset_long_run_probability_certificate(
        &document,
        accounting::document(accounting, document_limits),
        cancel,
    ) {
        Ok(bytes) => bytes,
        Err(error) => return document_failure(error, subject, exec),
    };
    let claims = match simulation.input.source_probabilistic {
        Some(probabilistic) => probabilistic.claims(),
        None => return broken(),
    };
    let checked = checker.check_document_as(
        claims,
        &item,
        &bytes,
        fsl_replay::CertificateRole::Claim,
        accounting::document(accounting, document_limits),
        cancel,
    );
    checked_report(checked, certificate, None, None, subject, exec)
}

struct Part {
    expanded: Expanded,
    solution: LongRunResult,
    reference: Option<ObjectReference>,
}

type ClaimBinding = (Option<ModelInstance>, Option<ObjectReference>);

pub(super) fn bindings(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    exec: &ItemExec<'_>,
) -> Result<Vec<ClaimBinding>, ProductRefusal> {
    let Some(over) = &claim.over() else {
        return Ok(vec![(None, None)]);
    };
    let ValueType::Reference(object) = over.1 else {
        return Err(ProductRefusal::Internal(
            filament_semantic_value::catalog::InternalFault::new(
                "reset-long-run",
                "over-is-an-object-type",
            ),
        ));
    };
    system
        .claim_bindings(over.1, exec.bounds(), exec.storage())
        .map_err(ProductRefusal::NotSimulated)?
        .into_instances()
        .into_iter()
        .map(|instance| {
            let reference = system
                .written_reference(object.clone(), &instance, exec.bounds(), exec.storage())
                .map_err(|stop| {
                    let ctx = exec.ctx();
                    match ctx.route().stop_record(stop) {
                        Ok(record) => ProductRefusal::Stopped(ProductStop::Record(record)),
                        Err(_) => ProductRefusal::Internal(
                            filament_semantic_value::catalog::InternalFault::new(
                                "reset-long-run",
                                "reference-copy-stop-is-portable",
                            ),
                        ),
                    }
                })?
                .map_err(ProductRefusal::Internal)?;
            Ok((Some(instance), Some(reference)))
        })
        .collect()
}

/// A claim outside the reset stage still replays an undefined read reached
/// with positive probability; only a walk without one needs the general
/// route.
#[implements("FR-204-AC-45", "FSpec-FR-411-AC-12")]
#[implements("FR-921-AC-33")]
#[implements("FR-621-AC-37")]
pub(super) fn outside_stage<'borrow, 'ctx>(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    exec: &'borrow mut ItemExec<'ctx>,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    subject: SubjectLimits<'_>,
    accounting: &mut accounting::Capture,
) -> EngineReport
where
    'ctx: 'borrow,
{
    let claim = request.claim;
    let simulation = request.subject.simulation.clone();
    let limits = request.limits;
    // This lane reads actual timed positions and the full constructor grid.
    // The legacy undefined-only product is not its admission prerequisite.
    let native_origin = !claim.activation().is_each()
        && simulation.input.time_sources.iter().any(|source| {
            claim
                .subject()
                .owns(source.model(), source.model_node().package())
                && matches!(
                    source.source().clone(),
                    filament_checked::model::temporal::TimeSourceKind::Dense
                )
        });
    if native_origin {
        return super::long_run::run_delay_general(
            request,
            cancel,
            exec,
            tamper,
            tamper_witness,
            accounting,
        );
    }

    let probe = ProductRequest {
        subject: fsl_eval::model_subject::ModelSubject {
            simulation: simulation.clone(),
            proof_bounds: match request
                .subject
                .proof_bounds
                .iter()
                .map(|bound| bound.checked_copy(exec.bounds(), exec.storage()))
                .collect::<Result<Vec<_>, _>>()
            {
                Ok(proof_bounds) => proof_bounds,
                Err(stop) => {
                    return document_failure(
                        candidate::stop_error(&exec.ctx(), stop),
                        subject,
                        exec,
                    )
                }
            },
        },
        claim,
        limits,
    };
    match crate::exact_probabilistic::build_retaining_monitor_in_scope(
        accounting::product(accounting, probe),
        exec,
        cancel,
        candidate::NativeProbabilityOperations,
    ) {
        Ok((ProbBuild::Undefined(path), monitor)) => super::undefined::run(
            simulation,
            claim,
            path,
            monitor,
            &limits,
            cancel,
            subject,
            tamper_witness,
            exec,
            accounting,
        ),
        Ok((ProbBuild::Partial { .. }, _)) => max_states_limit(&limits, subject, exec),
        // The digital product's form and timing refusals are the subject being
        // outside R, which needs the general route rather than Unsupported.
        Ok((ProbBuild::Built(_) | ProbBuild::ActivationFrontier { .. }, _))
        | Err(
            ProductRefusal::TimedFormShape { .. }
            | ProductRefusal::StrictClockConstraint { .. }
            | ProductRefusal::DelayDistribution { .. }
            | ProductRefusal::ZeroDelayCycle { .. }
            | ProductRefusal::NotStochastic { .. }
            | ProductRefusal::ZeroWeightWindow { .. }
            | ProductRefusal::WorkloadFreeDelays(_),
        ) => super::long_run::run_delay_general(
            request,
            cancel,
            exec,
            tamper,
            tamper_witness,
            accounting,
        ),
        Err(error) => build_refusal(error, subject, exec),
    }
}

#[implements("FR-204-AC-45", "FR-204-AC-46")]
pub(super) fn unavailable(subject: SubjectLimits<'_>, exec: &ItemExec<'_>) -> EngineReport {
    settled(
        ExactProbBuildIssue::RegionNotBuilt(RegionCause::DelayWeightedFraction),
        subject,
        exec,
    )
}
pub(super) fn build_error(
    error: BuildError,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match error {
        BuildError::OutsideStage => unavailable(subject, exec),
        BuildError::UndefinedReplay => broken(),
        BuildError::Refused(error) => build_refusal(error, subject, exec),
        BuildError::Document(error) => document_failure(error, subject, exec),
    }
}
fn bound_holds(
    bound: &Bound,
    value: &Rational,
    exec: &ItemExec<'_>,
) -> Result<bool, crate::exact_probabilistic::Fail> {
    use std::cmp::Ordering;

    match bound {
        Bound::AtLeast(threshold) => {
            Ok(super::arithmetic::compare(exec, value, threshold)? != Ordering::Less)
        }
        Bound::AtMost(threshold) => {
            Ok(super::arithmetic::compare(exec, value, threshold)? != Ordering::Greater)
        }
    }
}
fn wire_key(
    state: &crate::exact_probabilistic::ProbKey,
) -> Result<&ProbabilityProductKey, ProbabilityDocumentError> {
    state
        .certificate_state
        .as_ref()
        .ok_or(ProbabilityDocumentError::Malformed)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-196-AC-25", "FR-204-AC-42")]
#[implements("FR-196-AC-26")]
fn product_key(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    source: &Source,
    binding: Option<&ObjectReference>,
    state: usize,
    stage: Stage<'_>,
    identity: IdentityLimits,
    funding: &mut candidate::NativeProbabilityAdmission<'_, '_, '_>,
) -> Result<ProbabilityProductKey, BuildError> {
    let root = &source.states[state];
    let mut pending = None;
    let (control, time, approach): (ResetLongRunControl, Option<&Rational>, i8) = match stage {
        Stage::Reset { held } => (ResetLongRunControl::Reset { held }, None, 0_i8),
        Stage::Lock {
            held,
            source: root_key,
            delay,
        } => (
            ResetLongRunControl::StopLock {
                held,
                source: root_key.clone(),
            },
            Some(&**delay),
            0,
        ),
        Stage::Endpoint {
            held,
            source: root_key,
            choice,
            side,
        }
        | Stage::Draw {
            held,
            source: root_key,
            choice,
            side,
            ..
        } => {
            if let Stage::Draw { draw, .. } = stage {
                let pending_key = system.pending_transition_key_bytes_with_budget(
                    &choice.scheduled,
                    &draw.random,
                    identity,
                    funding.item_mut().ctx_mut(),
                );
                let bytes = pending_key
                    .map_err(|error| candidate::key_refusal(&funding.item().ctx(), error))?;
                funding
                    .reserve(bytes.len())
                    .map_err(|_| funding.denied())?;
                pending = Some(
                    serde_json::from_slice(&bytes)
                        .map_err(|_| ProbabilityDocumentError::Malformed)?,
                );
            }
            let (endpoint, closed, direction, wire_side) = match side {
                EndpointSide::Point => (&choice.interval.lower, true, 0, ResetLongRunSide::Point),
                EndpointSide::Lower => (
                    &choice.interval.lower,
                    choice.interval.lower_closed,
                    1,
                    ResetLongRunSide::Lower,
                ),
                EndpointSide::Upper => (
                    &choice.interval.upper,
                    choice.interval.upper_closed,
                    -1,
                    ResetLongRunSide::Upper,
                ),
            };
            let interval = ResetLongRunInterval {
                lower: ticks(&choice.interval.lower, source.scale, funding.item())?,
                lower_closed: choice.interval.lower_closed,
                upper: ticks(&choice.interval.upper, source.scale, funding.item())?,
                upper_closed: choice.interval.upper_closed,
            };
            (
                ResetLongRunControl::Endpoint {
                    held,
                    source: root_key.clone(),
                    identity: Box::new(full_schedule(system, &choice.scheduled)?),
                    interval,
                    side: wire_side,
                },
                Some(endpoint),
                if closed { 0 } else { direction },
            )
        }
    };
    let point = match time {
        Some(time) => ticks(time, source.scale, funding.item())?,
        None => 0,
    };
    let mut clocks = Vec::new();
    let mut coordinates = Vec::new();
    for (index, place) in timed.places().iter().enumerate() {
        if !source.full_resets
            && !source
                .retained_fields
                .get(place.clock().index())
                .copied()
                .ok_or(BuildError::OutsideStage)?
        {
            continue;
        }
        let field = timed
            .model()
            .clock(place.clock())
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let owner = field.owner();
        let owner = owner.original();
        let declaring = fsl_semantics::model::key::model_node_key(
            owner.package(),
            "model",
            "object_type",
            owner.node(),
            funding.item().bounds(),
            funding.item().storage(),
        )
        .map_err(|stop| candidate::stop_error(&funding.item().ctx(), stop))?;
        let declaring =
            fsl_foundation::node_wire::node_key_to_json(
                &declaring,
                funding.item().bounds(),
                funding.item().storage(),
            )
            .map_err(|stop| candidate::stop_error(&funding.item().ctx(), stop))?;
        let receiver = fsl_eval::simulation::model::reference_canonical_text(place.object())
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        let receiver: JsonValue =
            serde_json::from_str(&receiver).map_err(|_| ProbabilityDocumentError::Malformed)?;
        let identity = json!([declaring, field.name(), receiver]);
        // The established key contract has no slot-path member. A collision
        // requires the general route, never invented field identifiers.
        if clocks
            .iter()
            .any(|clock: &RegionClock| clock.identity == identity)
        {
            // the canonical clock identities collide.
            return Err(BuildError::OutsideStage);
        }
        let cap = source.caps[index];
        let live = timed
            .live(place, &root.model, &funding.item().ctx())
            .map_err(|error| BuildError::Refused(ProductRefusal::Expansion(error)))?;
        let (position, corner) = if !live {
            (fsl_replay::ClockPlace::Integer(0), 0)
        } else if approach < 0 && point > 0 && point < cap {
            (
                fsl_replay::ClockPlace::Open {
                    integer: point - 1,
                    class: 1,
                },
                point,
            )
        } else if approach > 0 && point < cap - 1 {
            (
                fsl_replay::ClockPlace::Open {
                    integer: point,
                    class: 1,
                },
                point,
            )
        } else if point >= cap || approach > 0 && point == cap - 1 {
            (fsl_replay::ClockPlace::Saturated, cap - 1)
        } else {
            (fsl_replay::ClockPlace::Integer(point), point)
        };
        clocks.push(RegionClock {
            identity,
            cap,
            place: position,
        });
        coordinates.push(corner);
    }
    let binding = binding
        .map(|reference| {
            fsl_eval::simulation::model::reference_canonical_text(reference)
                .map_err(|_| ProbabilityDocumentError::Malformed)
                .and_then(|text| {
                    serde_json::from_str(&text).map_err(|_| ProbabilityDocumentError::Malformed)
                })
        })
        .transpose()?;
    let key = RegionKey {
        binding,
        discrete: serde_json::from_slice(&root.key)
            .map_err(|_| ProbabilityDocumentError::Malformed)?,
        unit: json!([
            "declared",
            fsl_foundation::node_wire::node_key_to_json(
                timed.source().unit_node(),
                funding.item().bounds(),
                funding.item().storage(),
            )
            .map_err(|stop| candidate::stop_error(&funding.item().ctx(), stop))?
        ]),
        scale: source.scale,
        clocks,
        claim_clocks: Vec::new(),
        tail: DigitalTail::Running,
        monitor: Some(control.to_json()?.into()),
        accumulator: None,
        pending,
        corner: Some(Corner {
            coordinates,
            ticks_per_unit: 1,
        }),
    }
    .encode()
    .map_err(ProbabilityDocumentError::Graph)?;
    funding
        .reserve(key.as_bytes().len())
        .map_err(|_| funding.denied())?;
    Ok(key)
}

fn ticks(
    value: &Rational,
    scale: u64,
    exec: &ItemExec<'_>,
) -> Result<u64, ProbabilityDocumentError> {
    let scale = super::arithmetic::from_integer(exec, &Integer::from(scale))
        .map_err(|error| numeric_error(exec, error))?;
    let scaled =
        super::arithmetic::mul(exec, value, &scale).map_err(|error| numeric_error(exec, error))?;
    if !scaled.is_integer() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    scaled
        .numerator()
        .to_u64()
        .ok_or(ProbabilityDocumentError::Malformed)
}

fn numeric_error(
    exec: &ItemExec<'_>,
    error: crate::exact_probabilistic::Fail,
) -> ProbabilityDocumentError {
    match error {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(stop) => {
            super::candidate::stop_error(&exec.ctx(), *stop)
        }
    }
}

#[implements("FR-196-AC-25")]
fn full_schedule(
    system: &ModelSystem<'_>,
    transition: &filament_semantic_value::model_transition::ModelTransition,
) -> Result<Schedule, ProbabilityDocumentError> {
    let bytes = system
        .transition_key(transition)
        .map_err(ProbabilityDocumentError::KeyEncoding)?;
    Schedule::read_transition(
        &bytes,
        filament_canonical::Limits::new(
            filament_semantic_value::identity_limits::IdentityLimits::default().input_bytes,
        ),
    )
    .map_err(|_| ProbabilityDocumentError::Malformed)
}
