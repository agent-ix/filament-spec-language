// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures of the zone_replay tests that other binaries use. A binary that does not hold those tests loads this file as `crate::zone_replay`.

use crate::route::TestRoot;
use crate::timed_world::World;
use crate::zone_support::exact;
use filament_exact::Rational;
use fsl_eval::simulation::model::TimedState;
use fsl_eval::simulation::model::TimedSubjectRefusal;
use fsl_eval::simulation::model::TimedSystem;
use fsl_eval::simulation::ExplorationLimits;
use fsl_replay::CounterexampleKind;
use fsl_replay::Lasso;
use fsl_replay::ModelStep;
use fsl_replay::ModelTraceObservation;
use fsl_replay::ReplayRefusal;
use fsl_replay::StrongFairnessHint;
use fsl_replay::TemporalCounterexample;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureCheckedCopy};

/// The fixture's native item and original source bytes, without a replay decision.
pub(crate) fn settlement_request<'a>(
    world: &'a World,
    item: fsl_replay::CertifiedItem<'a>,
    limits: fsl_replay::CertificateCheckLimits,
    exploration: ExplorationLimits,
) -> fsl_replay::settle::zone_check::ZoneSettlementRequest<'a> {
    use fsl_route::deadlock::{ItemObligation, ObligationKind};
    let simulation = world.request();
    let subject = fsl_replay::checked_subject(&simulation, Vec::new())
        .expect("the original zone subject");
    let clause = &world.package.checked().temporal_clauses()[0];
    let derived = matches!(
        &item,
        fsl_replay::CertifiedItem::DeadlockFreedom | fsl_replay::CertifiedItem::TimeLockFreedom
    );
    let (node, occurrence) = if derived {
        crate::model_settle_support::model_anchor(crate::timed_world::PACKAGE)
    } else {
        (
            clause.identity().clone(),
            fsl_replay::node_occurrence(clause),
        )
    };
    let kind = match &item {
        fsl_replay::CertifiedItem::DeadlockFreedom => ObligationKind::DeadlockFreedom,
        fsl_replay::CertifiedItem::TimeLockFreedom => ObligationKind::TimeLockFreedom,
        fsl_replay::CertifiedItem::Clause { claim } => ObligationKind::Authored(claim.clone()),
        _ => panic!("this fixture covers temporal and freedom items"),
    };
    let source = world.package.checker_record().source();
    let replay = fsl_replay::TraceReplayData {
        route: fsl_replay::TraceReplayRoute::Source {
            bytes: vec![(
                source.authority().to_owned(),
                source.identity().to_owned(),
                world.extra.unit.clone(),
            )],
            dependencies: Vec::new(),
            emission_selections: fsl_replay::spine::request_model_selections(&world.package),
        },
        packet: fsl_replay::WitnessPacket {
            obligation_identity: Some(fsl_package::ObligationIdentity::new(
                node.clone(),
                derived.then(|| fsl_package::ModelIdentity::new(node.package().to_owned())),
                0,
            )),
            occurrence_key: Some(occurrence),
            clause_node: Some(node),
            replay_target: if derived {
                Default::default()
            } else {
                fsl_replay::ReplayTargetMembers::state_clause(
                    fsl_foundation::QualifiedName::unqualified(
                        clause.clause().name(),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                        .expect("the checked clause has a simple name"),
                )
            },
            profile_selections: Some(Vec::new()),
            run_limits: Some(fsl_foundation::default_value_limits()),
            declared_domains: Some(Vec::new()),
            backend: Some("fsl-en-6".to_owned()),
            trace_position: Some(None),
            source: Some(if derived {
                fsl_replay::EnvelopeSource::ModelTrace
            } else {
                fsl_replay::EnvelopeSource::Witness(
                    fsl_replay::Witness::parse("<<<assertion|model_check|clause|>>>")
                        .expect("fixture witness syntax"),
                )
            }),
            family_payload: Some(fsl_replay::NoPayload),
        },
        target: if derived {
            Default::default()
        } else {
            fsl_replay::RequestTargetWire::state_clause(
                fsl_foundation::QualifiedName::unqualified(
                    clause.clause().name(),
                    fixture_bounds(),
                    fixture_storage(),
                )
                    .expect("the checked clause has a simple name"),
            )
        },
        limits: fsl_replay::ReplayLimits::default(),
        stage_limits: std::collections::BTreeMap::new(),
        invocation: None,
        observation: None,
        excluded_documents: Vec::new(),
        terminals: None,
    };
    fsl_replay::settle::zone_check::ZoneSettlementRequest {
        certificate: fsl_replay::ZoneCertificateRequest {
            identity: world.system().identity_limits(),
            subject,
            package_provision: Ok(None),
            model: "M",
            max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            item,
        },
        obligation: ItemObligation {
            subject: serde_json::Value::String(crate::zone_search::SUBJECT.to_owned()),
            kind,
            reductions: Default::default(),
        },
        limits,
        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
        exploration,
        replay: Ok(replay),
    }
}

/// Replay `payload` over `world`'s timed subject: as its first clause's
/// counterexample, or as a derived item's when `derived`.
pub(crate) fn replay_on(
    world: &World,
    payload: &TemporalCounterexample,
    derived: bool,
    exploration: &ExplorationLimits,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    replay_with_hints(world, payload, derived, exploration).map(|(settlement, _)| settlement)
}

/// [`replay_on`] with the FR-133 hints of a reproduced lasso.
pub(crate) fn replay_with_hints(
    world: &World,
    payload: &TemporalCounterexample,
    derived: bool,
    exploration: &ExplorationLimits,
) -> Result<(ModelTraceObservation, Vec<StrongFairnessHint>), ReplayRefusal> {
    let node = &world.package.checked().temporal_clauses()[0];
    let request = world.request();
    let subject =
        fsl_replay::checked_subject(&request, Vec::new()).expect("the native timed subject");
    let (key, occurrence) = if derived {
        crate::model_settle_support::model_anchor(crate::timed_world::PACKAGE)
    } else {
        (node.identity().clone(), fsl_replay::node_occurrence(node))
    };
    let root = TestRoot::new();
    let mut exec = root.exec();
    let replayed = fsl_replay::replay_timed_counterexample(
        &subject,
        &fsl_replay::TimedReplay {
            model: "M".to_owned(),
            exploration: *exploration,
            max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            digital: false,
        },
        &crate::model_settle_support::envelope_at(payload.fixture_copy(), key, occurrence),
        &mut exec,
    )?;
    let (observation, hints, _) = replayed.into_observations();
    Ok((observation, hints))
}

pub(crate) fn replay(
    world: &World,
    payload: &TemporalCounterexample,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    let derived = matches!(
        payload.kind,
        CounterexampleKind::Deadlock | CounterexampleKind::TimeLock
    );
    replay_on(world, payload, derived, &ExplorationLimits::default())
}

pub(crate) fn reproduced(settlement: &ModelTraceObservation) -> bool {
    matches!(settlement, ModelTraceObservation::Reproduced { .. })
}

/// The steps `moves` take from `world`'s initial state, each after its
/// delay, by the first step of the named operation enabled then.
pub(crate) fn walk(world: &World, moves: &[(&str, Rational)]) -> Vec<ModelStep> {
    walk_result(world, moves).unwrap_or_else(panic_walk_failure)
}

/// [`walk`] retaining its typed expansion, timed, or key failure.
pub(crate) fn walk_result(
    world: &World,
    moves: &[(&str, Rational)],
) -> Result<Vec<ModelStep>, WalkFailure> {
    let system = world.system();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let timed = TimedSystem::new(&system, "M", &ctx).map_err(WalkFailure::Subject)?;
    let mut state: TimedState = timed
        .initial(&ctx)
        .map_err(WalkFailure::Initial)?
        .remove(0);
    let mut steps = Vec::new();
    for (operation, delay) in moves {
        state = timed
            .delay(&state, delay, &mut ctx)
            .map_err(WalkFailure::Delay)?
            .expect("an admissible delay");
        let (step, next) = timed
            .steps(&state, &mut ctx)
            .map_err(WalkFailure::Steps)?
            .into_iter()
            .find(|(step, _)| step.operation().contains(&format!("Call/{operation}\"")))
            .unwrap_or_else(|| panic!("`{operation}` is enabled"));
        steps.push(ModelStep {
            transition: step.transition().clone(),
            post_state: timed
                .state_key(&next, &ctx)
                .map_err(WalkFailure::Key)?,
            delay: Some(delay.fixture_copy()),
        });
        state = next;
    }
    Ok(steps)
}

#[derive(Debug)]
pub(crate) enum WalkFailure {
    Subject(TimedSubjectRefusal),
    Initial(fsl_eval::simulation::ExpansionFailure),
    Delay(fsl_eval::simulation::model::TimedStop),
    Steps(fsl_eval::simulation::model::TimedStop),
    Key(fsl_eval::simulation::model::ModelKeyError),
}

fn panic_walk_failure(failure: WalkFailure) -> Vec<ModelStep> {
    match failure {
        WalkFailure::Subject(TimedSubjectRefusal::Construction(stop)) => {
            std::panic::panic_any(stop)
        }
        WalkFailure::Subject(TimedSubjectRefusal::Cancelled(cause)) => {
            std::panic::panic_any(filament_exact::Stop::Cancelled { cause })
        }
        WalkFailure::Subject(refusal) => panic!("timed walk subject failed: {refusal:?}"),
        WalkFailure::Initial(stop) => std::panic::panic_any(stop),
        WalkFailure::Delay(stop) | WalkFailure::Steps(stop) => match stop {
            fsl_eval::simulation::model::TimedStop::PredicateStopped(stop) => {
                std::panic::panic_any(stop)
            }
            fsl_eval::simulation::model::TimedStop::Expansion(expansion) => {
                std::panic::panic_any(expansion)
            }
            stop => panic!("timed walk fixture was undecided: {stop:?}"),
        },
        WalkFailure::Key(fsl_eval::simulation::model::ModelKeyError::Stopped(stop)) => {
            std::panic::panic_any(stop)
        }
        WalkFailure::Key(error) => panic!("timed walk fixture key failed: {error:?}"),
    }
}

/// A counterexample of `kind` with `prefix`, over `world`'s instance `c`.
pub(crate) fn payload(
    world: &World,
    prefix: Vec<ModelStep>,
    kind: CounterexampleKind,
    lasso: Option<Lasso>,
) -> TemporalCounterexample {
    let system = world.system();
    let node = &world.package.checked().temporal_clauses()[0];
    let instance = system
        .instances(&node.clause().over().1, fixture_bounds(), fixture_storage())
        .expect("instances")
        .remove(0);
    TemporalCounterexample {
        initial_state: 0,
        prefix,
        over_binding: Some(instance),
        fairness: node.clause().fairness().to_vec(),
        kind,
        lasso,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    }
}

pub(crate) fn whole(value: i64) -> Rational {
    exact(value, 1)
}
