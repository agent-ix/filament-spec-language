// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-182 V-3 (TC-607): `settle_hyper_smt` over an EN-3 k-induction outcome.

use filament_exact::CancelCause;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::smt::{Measure, Refusal as SmtRefusal};
use fsl_replay::{
    settle_hyper_smt, BoundCovers, Certification, Code, HyperProductIdentity, HyperQueryRequest,
    HyperSettleRefusal, HyperSmtOutcome, HyperSmtResult, IncompleteCause, InconclusiveCause,
    ModelCheckLimit, ModelCheckLimits, ProductMember, ProofBasis, SettlementBasis,
    SmtEncodingLimits, SmtMethod, TerminalValue,
};
use ix_trace_rs::trace;

use crate::vault_world::{bounds, ctx, non_interference, World, EQUAL_INPUTS, UNLIMITED};

fn instance(key: &str) -> Vec<(String, String)> {
    vec![("v".to_owned(), key.to_owned())]
}

fn settlement_request<'a, 'r>(
    world: &'a World,
    key: &str,
    requested: &'r [ModelCheckLimit],
    cancel: &'r filament_exact::Cancel,
) -> fsl_replay::HyperSettlementRequest<'a, 'r> {
    let limits = ModelCheckLimits::default();
    fsl_replay::HyperSettlementRequest {
        replay: fsl_replay::HyperReplayRequest {
            subject: fsl_replay::CheckedProductSubject {
                subjects: vec![world.checked_subject()],
                claim: world
                    .clause()
                    .occurrence()
                    .expect("the original hyper claim")
                    .clone(),
                position_limit: 0,
            },
            instance: instance(key),
            meter: UNLIMITED,
            identity: limits.identity,
            max_states: u64::try_from(limits.limits.max_states).unwrap(),
            max_witness_set: limits.max_witness_set,
            cancel,
        },
        limits,
        requested,
    }
}

#[test]
#[trace("FR-1051-AC-43")]
fn hyper_settlement_refuses_conflicting_caps_before_identity_or_metadata() {
    let world = World::new(&["v"], false, &non_interference("", ""));
    let cancel = filament_exact::Cancel::new();
    for member in ["states", "witnesses", "identity"] {
        let mut request = settlement_request(&world, "v", &[], &cancel);
        match member {
            "states" => request.limits.limits.max_states += 1,
            "witnesses" => request.limits.max_witness_set += 1,
            "identity" => request.limits.identity.input_bytes += 1,
            _ => unreachable!(),
        }
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits { projected_nodes: 0 },
        );
        let outcome = HyperSmtOutcome {
            product: Err(InternalFault::new("test", "identity-must-not-be-read")),
            result: HyperSmtResult::BackendFault {
                method: SmtMethod::KInduction,
            },
        };
        assert!(
            matches!(
                settle_hyper_smt(
                    &request,
                    &outcome,
                    None,
                    Default::default(),
                    &mut owner,
                    &mut ctx()
                ),
                Err(HyperSettleRefusal::RequestBinding(
                    fsl_replay::ReplayRequestRefusal::AdmissionMismatch
                ))
            ),
            "{member}"
        );
    }
}

#[test]
#[trace("FR-1051-AC-43", "FSpec-FR-331-AC-87")]
fn hyper_smt_binding_keeps_the_outer_owners_prior_node_denial() {
    let world = World::new(&["v"], false, &non_interference("", ""));
    let subjects = [world.subject()];
    let key = instance("v");
    let product = HyperProductIdentity::of(
        &HyperQueryRequest {
            clause: world.clause(),
            subjects: &subjects,
            instance: &key,
            bounds: bounds(),
            encoding: SmtEncodingLimits::default(),
        },
        &mut ctx(),
    )
    .expect("the original native product");
    let cancel = filament_exact::Cancel::new();
    let request = settlement_request(&world, "v", &[], &cancel);
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits { projected_nodes: 3 },
    );
    owner.admit_projected_nodes(3).unwrap();
    let outcome = HyperSmtOutcome {
        product: Ok(product),
        result: HyperSmtResult::Inductive { depth: 1 },
    };
    let Err(HyperSettleRefusal::Settlement(error)) = settle_hyper_smt(
        &request,
        &outcome,
        None,
        Default::default(),
        &mut owner,
        &mut ctx(),
    ) else {
        panic!("the original output owner must refuse before a terminal record");
    };
    assert!(matches!(
        error.admission_failure(),
        Some(
            fsl_foundation::budget::OutputAdmissionFailure::ProjectedNodes {
                limit: 3,
                consumed: 3,
                requested: 1,
            }
        )
    ));
}

fn reset_loop(world: &World, variable: &str, initial: usize) -> fsl_replay::HyperTrace {
    let subject = world.subject();
    let system =
        ModelSystem::new(subject.simulation.clone(), &mut ctx()).expect("the model admits");
    let state = system
        .try_initial(&mut ctx())
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .nth(initial)
        .expect("initial index");
    let (key, _) = system
        .state_key(
            &state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &ctx(),
        )
        .expect("state key");
    let key = fsl_eval::simulation::StateKey::from_canonical_bytes(key);
    let expansion = system
        .successors(&state, &mut ctx())
        .expect("the initial state expands");
    let (transition, _) = expansion
        .successors
        .into_iter()
        .find(|(transition, post)| {
            transition.operation().contains("Vault/reset")
                && system
                    .state_key(
                        post,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &ctx(),
                    )
                    .is_ok_and(|(bytes, _)| bytes == key.as_bytes())
        })
        .expect("reset has a self-loop");
    fsl_replay::HyperTrace {
        variable: variable.to_owned(),
        alias: "V".to_owned(),
        initial: u32::try_from(initial).expect("initial index fits"),
        steps: vec![fsl_replay::HyperStep::Model(fsl_replay::ModelStep {
            transition,
            post_state: key,
            delay: None,
        })],
        results: Vec::new(),
        marks: Vec::new(),
    }
}

/// Settle `result` for the item at instance `item_key`, the outcome carrying
/// the identity of instance `outcome_key`.
fn settle(
    world: &World,
    item_key: &str,
    outcome_key: &str,
    result: HyperSmtResult,
) -> Result<fsl_replay::HyperRecord, HyperSettleRefusal> {
    settle_with(world, item_key, Some(outcome_key), result)
}

/// As [`settle`]; `None` hands over an outcome whose `product` is `Err`.
fn settle_with(
    world: &World,
    item_key: &str,
    outcome_key: Option<&str>,
    result: HyperSmtResult,
) -> Result<fsl_replay::HyperRecord, HyperSettleRefusal> {
    let requested = match &result {
        HyperSmtResult::LimitStopped { limit, .. } => [
            ModelCheckLimit::SmtMaxSolverSteps,
            ModelCheckLimit::SmtMaxSolverTime,
            ModelCheckLimit::SmtEncodingMaxConstants,
            ModelCheckLimit::SmtEncodingMaxApplications,
            ModelCheckLimit::SmtEncodingMaxMonitorAtoms,
            ModelCheckLimit::SmtEncodingMaxMonitorStates,
            ModelCheckLimit::SmtEncodingMaxCandidates,
            ModelCheckLimit::SmtEncodingMaxScriptBytes,
            ModelCheckLimit::MaxStates,
        ]
        .into_iter()
        .filter(|candidate| Some(candidate.setting()) == limit.setting)
        .collect(),
        _ => Vec::new(),
    };
    let subjects = [world.subject()];
    let product = match outcome_key {
        Some(key) => {
            let named = instance(key);
            Ok(HyperProductIdentity::of(
                &HyperQueryRequest {
                    clause: world.clause(),
                    subjects: &subjects,
                    instance: &named,
                    bounds: bounds(),
                    encoding: SmtEncodingLimits::default(),
                },
                &mut ctx(),
            )
            .expect("the outcome's identity"))
        }
        None => Err(InternalFault::new("smt-encoding", "the identity faulted")),
    };
    let cancel = filament_exact::Cancel::new();
    let request = settlement_request(world, item_key, &requested, &cancel);
    let mut owner = crate::vault_world::settlement_output_owner();
    settle_hyper_smt(
        &request,
        &HyperSmtOutcome { result, product },
        None,
        fsl_replay::ReplayLimits::default(),
        &mut owner,
        &mut ctx(),
    )
}

/// FR-182-AC-7: an `Inductive{depth: 1}` outcome with an empty `μ_U` settles
/// `proved`, `decisive-witness`, `Uncertified`, method `k-induction`.
#[trace("TC-607", "FR-182-AC-7")]
#[test]
fn an_inductive_outcome_with_an_empty_match_settles_proved_uncertified() {
    let world = World::new(&["v", "w"], false, &non_interference("", ""));
    let record = settle(&world, "v", "v", HyperSmtResult::Inductive { depth: 1 })
        .expect("the outcome answers the item");
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::Inductive { depth: 1 },
            certification: Certification::Uncertified,
        }
    ));
    assert_eq!(record.basis(), SettlementBasis::DecisiveWitness);
    assert_eq!(record.method(), "k-induction");
}

/// An `Inductive` outcome whose clause has a non-empty `μ_U` and no accepted
/// witness settles `inconclusive`, `VacuousMatch`, never `proved`.
#[trace("TC-607", "FR-182-AC-1")]
#[test]
fn an_inductive_outcome_with_a_match_and_no_witness_is_vacuous() {
    let world = World::new(&["v", "w"], false, &non_interference(EQUAL_INPUTS, ""));
    let record = settle(&world, "v", "v", HyperSmtResult::Inductive { depth: 1 })
        .expect("the outcome answers the item");
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::VacuousMatch)
    ));
}

/// An outcome carrying another instance's identity, or no identity, is no
/// evidence for the item and is refused.
#[test]
fn an_outcome_for_another_product_is_refused() {
    let world = World::new(&["v", "w"], false, &non_interference("", ""));
    let result = || HyperSmtResult::Inductive { depth: 1 };
    assert!(matches!(
        settle(&world, "v", "w", result()).unwrap_err(),
        HyperSettleRefusal::ProductMismatch {
            member: ProductMember::Instance
        }
    ));
    assert!(matches!(
        settle_with(&world, "v", None, result()).unwrap_err(),
        HyperSettleRefusal::ProductMismatch {
            member: ProductMember::Clause
        }
    ));
}

/// A subject with an empty initial list settles
/// `inconclusive`, `NoInitialState`, never `proved`.
#[trace("TC-607", "FR-182-AC-1")]
#[test]
fn an_empty_initial_list_settles_no_initial_state() {
    let world = World::new(&["v"], false, &non_interference("", "")).without_initial_states();
    let record = settle(&world, "v", "v", HyperSmtResult::Inductive { depth: 1 })
        .expect("the outcome answers the item");
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
    ));
}

/// With an empty `initial` list every universe key is a binding, and the item
/// settles `NoInitialState`.
#[trace("TC-3219", "FR-315-AC-59")]
#[test]
fn an_empty_initial_list_settles_no_initial_state_at_every_universe_key() {
    let mut world = World::new(&["v"], false, &non_interference("", ""));
    world.universe.push("w".to_owned());
    let world = world.without_initial_states();
    for key in ["v", "w"] {
        let record = settle(&world, key, key, HyperSmtResult::Inductive { depth: 1 })
            .expect("the outcome answers the item");
        assert!(matches!(
            (record.value()).native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
        ));
    }
}

/// `InductionNotClosed{depth}` settles `inconclusive`, never `proved`.
#[trace("TC-607", "FR-182-AC-1")]
#[test]
fn an_unclosed_induction_is_inconclusive() {
    let world = World::new(&["v"], false, &non_interference("", ""));
    let record = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::InductionNotClosed { depth: 1 },
    )
    .expect("the outcome answers the item");
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 })
    ));
}

/// FR-182-AC-12: an EN-2 bound states its method, depth and HP-2 reading.
#[trace("TC-1190", "FR-182-AC-12")]
#[test]
fn bounded_unrolling_records_the_joint_step_bound() {
    let world = World::new(&["v"], false, &non_interference("", ""));
    let record = settle(&world, "v", "v", HyperSmtResult::BoundReached { depth: 2 })
        .expect("the outcome answers the item");
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 2 })
    ));
    assert_eq!(record.method(), "smt-unrolling");
    assert_eq!(record.depth(), Some(2));
    assert_eq!(record.covers(), Some(BoundCovers::JointSteps));
}

/// FR-182-AC-12: an undecided solver result is not proof evidence.
#[trace("TC-1190", "FR-182-AC-12")]
#[test]
fn solver_unknown_timeout_cancellation_and_fault_keep_their_distinct_rows() {
    let world = World::new(&["v"], false, &non_interference("", ""));
    let unknown = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::Unknown {
            depth: 1,
            method: SmtMethod::KInduction,
        },
    )
    .unwrap();
    assert!(matches!(
        (unknown.value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 })
    ));
    assert_eq!(unknown.method(), "k-induction");

    let timed_out = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::TimedOut {
            method: SmtMethod::SmtUnrolling,
        },
    )
    .unwrap();
    assert!(matches!(
        (timed_out.value()).native_value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
    ));
    assert_eq!(timed_out.method(), "smt-unrolling");

    let cancelled = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::Cancelled {
            source: CancelCause::Requested,
            method: SmtMethod::KInduction,
        },
    )
    .unwrap();
    assert!(matches!(
        (cancelled.value()).native_value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));

    let fault = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::BackendFault {
            method: SmtMethod::KInduction,
        },
    )
    .unwrap();
    assert!(matches!(
        (fault.value()).native_value(),
        TerminalValue::Failed
    ));
    assert_eq!(fault.execution(), fsl_replay::Execution::Failed);
}

/// FR-182-AC-12 and AC-14: only solver step/time limits bound an SMT run.
#[trace("TC-1190", "FR-182-AC-12", "TC-1250", "FR-182-AC-14")]
#[test]
fn smt_limit_stops_are_named_and_non_smt_limits_refuse() {
    let world = World::new(&["v"], false, &non_interference("", ""));
    let record = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::LimitStopped {
            limit: ModelCheckLimit::SmtMaxSolverSteps.stop_record(1000, None),
            method: SmtMethod::KInduction,
        },
    )
    .unwrap();
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if stop.setting == Some(ModelCheckLimit::SmtMaxSolverSteps.setting()) && stop.bound == Some(1000)
    ));
    assert_eq!(
        record.stop().map(|stop| (stop.setting, stop.bound)),
        Some((
            Some(ModelCheckLimit::SmtMaxSolverSteps.setting()),
            Some(1000)
        ))
    );

    let time_record = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::LimitStopped {
            limit: ModelCheckLimit::SmtMaxSolverTime.stop_record(5, None),
            method: SmtMethod::SmtUnrolling,
        },
    )
    .unwrap();
    assert_eq!(time_record.method(), "smt-unrolling");
    assert!(matches!(
        (time_record.value()).native_value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if stop.setting == Some(ModelCheckLimit::SmtMaxSolverTime.setting()) && stop.bound == Some(5)
    ));

    assert!(matches!(
        settle(
            &world,
            "v",
            "v",
            HyperSmtResult::LimitStopped {
                limit: ModelCheckLimit::MaxStates.stop_record(5, None),
                method: SmtMethod::KInduction,
            }
        )
        .unwrap_err(),
        HyperSettleRefusal::LimitNotApplicable { limit: stop }
            if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
    ));
    assert!(matches!(
        settle(
            &world,
            "v",
            "v",
            HyperSmtResult::LimitStopped {
                limit: ModelCheckLimit::SmtEncodingMaxConstants.stop_record(7, None),
                method: SmtMethod::KInduction,
            },
        )
        .unwrap_err(),
        HyperSettleRefusal::LimitNotApplicable { limit: stop }
            if stop.setting == Some(ModelCheckLimit::SmtEncodingMaxConstants.setting())
    ));
}

/// FR-182-AC-12 and AC-14: encoding refusals distinguish uncertainty,
/// unsupported fragments, configured size limits and query-kind refusals.
#[trace("TC-1190", "FR-182-AC-12", "TC-1250", "FR-182-AC-14")]
#[test]
fn encoding_refusals_keep_their_distinct_rows() {
    let world = World::new(&["v"], false, &non_interference("", ""));
    let match_refusal = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::EncodingRefused {
            refusal: SmtRefusal::MatchConjunct {
                clause: "NonInterference".to_owned(),
                conjunct: 0,
                site: "hyper NonInterference match 0".to_owned(),
                tuple: Vec::new(),
            }
            .into(),
        },
    )
    .unwrap();
    assert!(matches!(
        (match_refusal.value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::MatchUndetermined)
    ));

    let too_large = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::EncodingRefused {
            refusal: SmtRefusal::TooLarge {
                measure: Measure::Constants,
                value: 8,
                limit: 7,
                setting: "smt_encoding.max_constants",
            }
            .into(),
        },
    )
    .unwrap();
    assert!(matches!(
        (too_large.value()).native_value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if stop.setting == Some(ModelCheckLimit::SmtEncodingMaxConstants.setting()) && stop.bound == Some(7)
    ));

    assert!(matches!(
        settle(
            &world,
            "v",
            "v",
            HyperSmtResult::EncodingRefused {
                refusal: SmtRefusal::QueryKind {
                    kind: "unrolling",
                    form: "HP-2"
                }
                .into(),
            }
        )
        .unwrap_err(),
        HyperSettleRefusal::QueryKind { kind: "unrolling" }
    ));

    let unsupported = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::EncodingRefused {
            refusal: SmtRefusal::HyperBody {
                clause: "NonInterference".to_owned(),
            }
            .into(),
        },
    )
    .unwrap();
    assert!(matches!(
        (unsupported.value()).native_value(),
        TerminalValue::Unsupported(fsl_replay::UnavailabilityCause::UnsupportedSmtFragment)
    ));
}

/// FR-182-AC-12: a counterexample for a different object instance is rejected
/// before any replay can settle it.
#[trace("TC-1190", "FR-182-AC-12")]
#[test]
fn smt_counterexample_instance_must_match_the_outcome_identity() {
    let world = World::new(&["v", "w"], false, &non_interference("", ""));
    let counterexample = fsl_replay::HyperCounterexample {
        kind: fsl_replay::HyperCounterexampleKind::Lockstep { loop_entry: 0 },
        instance: instance("w"),
        traces: Vec::new(),
        trace_position: 0,
    };
    assert!(matches!(
        settle(
            &world,
            "v",
            "v",
            HyperSmtResult::Violated {
                counterexample: Box::new(counterexample),
                method: SmtMethod::KInduction,
            }
        )
        .unwrap_err(),
        HyperSettleRefusal::ProductMismatch {
            member: ProductMember::Instance
        }
    ));
}

/// A recorded instance over no initial state is refused as an instance
/// binding, rather than surfacing as an internal replay fault.
#[trace("TC-1190", "FR-183-AC-13")]
#[test]
fn smt_counterexample_over_no_initial_state_is_replay_refused() {
    let world = World::new(&["v"], false, &non_interference("", "")).without_initial_states();
    let counterexample = fsl_replay::HyperCounterexample {
        kind: fsl_replay::HyperCounterexampleKind::Lockstep { loop_entry: 0 },
        instance: instance("v"),
        traces: Vec::new(),
        trace_position: 0,
    };
    let record = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::Violated {
            counterexample: Box::new(counterexample),
            method: SmtMethod::KInduction,
        },
    )
    .expect("the outcome answers the item");
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::InvalidRuntimeInput))
    ));
}

/// FR-182-AC-10: the supplied witness is replayed against this clause and
/// instance, and an accepted matched fair tuple makes induction decisive.
#[trace("TC-607", "FR-182-AC-10")]
#[test]
fn an_inductive_outcome_checks_the_match_witness_itself() {
    let world = World::new(&["v"], false, &non_interference(EQUAL_INPUTS, ""));
    let witness = fsl_replay::MatchWitness {
        instance: instance("v"),
        traces: vec![reset_loop(&world, "a", 0), reset_loop(&world, "b", 0)],
        loop_entry: 0,
    };
    let accepted = settle_with_witness(&world, &witness);
    assert!(matches!(accepted.value(), TerminalValue::Proved { .. }));
    assert_eq!(accepted.basis(), SettlementBasis::DecisiveWitness);
}

fn settle_with_witness(
    world: &World,
    witness: &fsl_replay::MatchWitness,
) -> fsl_replay::HyperRecord {
    settle_with_witness_limits(world, witness, fsl_replay::ReplayLimits::default())
}

fn settle_with_witness_limits(
    world: &World,
    witness: &fsl_replay::MatchWitness,
    replay_limits: fsl_replay::ReplayLimits,
) -> fsl_replay::HyperRecord {
    let subjects = [world.subject()];
    let key = instance("v");
    let item = HyperQueryRequest {
        clause: world.clause(),
        subjects: &subjects,
        instance: &key,
        bounds: bounds(),
        encoding: SmtEncodingLimits::default(),
    };
    let product = HyperProductIdentity::of(&item, &mut ctx()).expect("the outcome identity");
    let cancel = filament_exact::Cancel::new();
    let request = settlement_request(world, "v", &[], &cancel);
    let mut owner = crate::vault_world::settlement_output_owner();
    settle_hyper_smt(
        &request,
        &HyperSmtOutcome {
            result: HyperSmtResult::Inductive { depth: 1 },
            product: Ok(product),
        },
        Some(witness),
        replay_limits,
        &mut owner,
        &mut ctx(),
    )
    .expect("the outcome answers the item")
}

/// FR-172 "Object parameters": settlement binds `v` in the population it
/// resolves to, so the witness is checked there where the model declares
/// another population before it.
#[test]
fn a_match_witness_binds_its_instance_behind_another_population() {
    let world = World::behind_another_population(&["v"], &non_interference(EQUAL_INPUTS, ""));
    let witness = fsl_replay::MatchWitness {
        instance: instance("v"),
        traces: vec![reset_loop(&world, "a", 0), reset_loop(&world, "b", 0)],
        loop_entry: 0,
    };
    let accepted = settle_with_witness(&world, &witness);
    assert!(matches!(accepted.value(), TerminalValue::Proved { .. }));
    assert_eq!(accepted.basis(), SettlementBasis::DecisiveWitness);
}

/// A refused, mismatched or over-limit witness is not proof evidence.
#[trace("TC-607", "FR-182-AC-10")]
#[test]
fn rejected_and_over_limit_match_witnesses_remain_vacuous() {
    let world = World::new(&["v"], false, &non_interference(EQUAL_INPUTS, ""));
    let witness = fsl_replay::MatchWitness {
        instance: instance("v"),
        traces: vec![reset_loop(&world, "a", 0), reset_loop(&world, "b", 0)],
        loop_entry: 0,
    };
    let other_instance = fsl_replay::MatchWitness {
        instance: instance("w"),
        traces: vec![reset_loop(&world, "a", 0), reset_loop(&world, "b", 0)],
        loop_entry: 0,
    };
    assert!(matches!(
        (settle_with_witness(&world, &other_instance).value()).native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::VacuousMatch)
    ));
    assert!(matches!(
        (settle_with_witness_limits(
            &world,
            &witness,
            fsl_replay::ReplayLimits::default().with_input_bytes(0),
        )
        .value())
        .native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::VacuousMatch)
    ));
}

/// FR-182-AC-12: a lockstep counterexample that replay reproduces is the only
/// route from a solver violation to `refuted`.
#[trace("TC-1190", "FR-182-AC-12")]
#[test]
fn a_reproduced_smt_counterexample_settles_refuted() {
    let world = World::new(
        &["v"],
        false,
        &crate::vault_world::with_body("", "", "always holds(v.h @ a = v.h @ b)"),
    );
    let counterexample = fsl_replay::HyperCounterexample {
        kind: fsl_replay::HyperCounterexampleKind::Lockstep { loop_entry: 0 },
        instance: instance("v"),
        traces: vec![reset_loop(&world, "a", 0), reset_loop(&world, "b", 1)],
        trace_position: 0,
    };
    let record = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::Violated {
            counterexample: Box::new(counterexample),
            method: SmtMethod::SmtUnrolling,
        },
    )
    .expect("the outcome answers the item");
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(record.basis(), SettlementBasis::DecisiveCounterexample);
    assert_eq!(record.method(), "smt-unrolling");
    assert!(record.counterexample().is_some());
}

/// A counterexample whose replay does not reproduce remains inconclusive.
#[trace("TC-1190", "FR-182-AC-12")]
#[test]
fn an_smt_counterexample_with_a_wrong_post_state_key_is_replay_refused() {
    let world = World::new(
        &["v"],
        false,
        &crate::vault_world::with_body("", "", "always holds(v.h @ a = v.h @ b)"),
    );
    let mut a = reset_loop(&world, "a", 0);
    let fsl_replay::HyperStep::Model(step) = &mut a.steps[0] else {
        unreachable!("reset_loop makes model steps")
    };
    let mut wrong_key = step.post_state.as_bytes().to_vec();
    wrong_key[0] ^= 1;
    step.post_state = fsl_eval::simulation::StateKey::from_canonical_bytes(wrong_key);
    let counterexample = fsl_replay::HyperCounterexample {
        kind: fsl_replay::HyperCounterexampleKind::Lockstep { loop_entry: 0 },
        instance: instance("v"),
        traces: vec![a, reset_loop(&world, "b", 1)],
        trace_position: 0,
    };
    let record = settle(
        &world,
        "v",
        "v",
        HyperSmtResult::Violated {
            counterexample: Box::new(counterexample),
            method: SmtMethod::KInduction,
        },
    )
    .expect("a refused replay settles inconclusive");
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(_))
    ));
    assert!(record.counterexample().is_none());
}
