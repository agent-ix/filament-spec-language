// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual Source/Bare factory calls; no collector substitute or patched oracle.

use filament_exact::{Cancel, CancelCause};
use fsl_foundation::budget::{
    BudgetStop, DiagnosticContextUnavailable, DiagnosticGrant, DiagnosticStop, DiagnosticUsage,
};
use fsl_foundation::diagnostic::{DiagnosticEvaluation, DiagnosticFrameError};
use ix_trace_rs::trace;

use super::super::admission::ProjectionStop;
use super::super::driver;
use super::super::native::Stop;
use super::source_factory::Production;
use super::{LoadBufferingDiagnostics, SetupStop};
use crate::simulation::protocol::{ProtocolSystem, Sc};

mod queue_cycles;

const NONEMPTY: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: Boolean) on origin {
  role Reader each M::ConfigVersion from config_history max 1 lifetime workflow;
  run sequence Main {
    attempt Tried by Reader on M::ConfigVersion::attemptUpdate contracts []
      as (attempted: Boolean) { true };
  }
  finish End as (finished: Boolean) { true };
}
"#;

// Preliminary complete-run grants must exceed measured retained/work cost;
// exact-bound assertions below derive their limits from that run.
const CALIBRATION_CEILING: u64 = 10_000_000_000;
const CALIBRATION_CANDIDATE_LIMIT: u64 = 20_000;

pub(super) fn with_systems(run: impl FnOnce(ProtocolSystem<'_, Sc>, ProtocolSystem<'_, Sc>)) {
    super::super::over_domain_tests::fixture_source(NONEMPTY, run);
}

fn produce(
    system: ProtocolSystem<'_, Sc>,
    bytes: u64,
    work: u64,
    cancelled: bool,
) -> (Production<()>, DiagnosticUsage) {
    produce_with_candidate_limit(system, bytes, work, cancelled, 10_000)
}

fn produce_with_candidate_limit(
    system: ProtocolSystem<'_, Sc>,
    bytes: u64,
    work: u64,
    cancelled: bool,
    max_candidates: u64,
) -> (Production<()>, DiagnosticUsage) {
    assert!(super::super::entry::has_endpoints(&system.program));
    assert!(system.over_values.len() > 0);
    let source = system.protocol.is_some();
    let session = system.model.native_protocol_session_policy();
    let request = Cancel::new();
    let _polls = request.count_charges();
    let mut limits = super::super::source_tests::LIMITS;
    limits.work_units = work;
    let grant = DiagnosticGrant {
        retained_bytes: bytes,
        scalar_limits: limits,
        max_candidates,
    };
    let owner = grant.budget(&request);
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
    let identity = filament_semantic_value::identity_limits::IdentityLimits {
        input_bytes: filament_semantic_value::identity_limits::DEFAULT_IDENTITY_INPUT_BYTES,
    };
    // Unit is an intentionally storage-free test point projection. The real
    // native point table/keys and all native H setup/driver still execute.
    let result = if source {
        diagnostics.run_system(system, identity, session, &mut |_, _, _| Ok(()))
    } else {
        diagnostics.run_system(system, identity, session, &mut |_, _, _| Ok(()))
    };
    assert_eq!(request.charges(), 0, "verdict authority is never polled");
    assert_eq!(request.tripped(), None);
    (result, owner.usage())
}

fn native_budget(stop: &Stop) -> Option<&BudgetStop> {
    match stop {
        Stop::Projection(ProjectionStop::Owned(original))
        | Stop::Source(super::super::source::SourceStop::Projection(ProjectionStop::Owned(
            original,
        )))
        | Stop::Frame(DiagnosticFrameError::Budget(original)) => Some(original),
        Stop::Evaluation(evaluation)
            if let DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::Budget(original),
                ..
            } = evaluation.as_ref() =>
        {
            Some(original)
        }
        _ => None,
    }
}
fn driver_budget(stop: &driver::Stop) -> Option<&BudgetStop> {
    match stop {
        driver::Stop::Projection(ProjectionStop::Owned(original))
        | driver::Stop::Control(super::super::control::ControlStop::Admission(
            ProjectionStop::Owned(original),
        )) => Some(original),
        driver::Stop::Native(original) => native_budget(original),
        driver::Stop::Queue(super::super::queue::QueueStop::Admission(ProjectionStop::Owned(
            original,
        )))
        | driver::Stop::Witness(super::super::witness::WitnessStop::Admission(
            ProjectionStop::Owned(original),
        )) => Some(original),
        _ => None,
    }
}
fn original_budget(result: &Production<()>) -> Option<&BudgetStop> {
    match result {
        Ok((completion, _)) => completion.stop.as_ref().and_then(driver_budget),
        Err((original, _, _)) => match original.as_ref() {
            SetupStop::Native(stop) => native_budget(stop.as_ref()),
            _ => None,
        },
    }
}
fn complete(result: Production<()>) {
    let Ok((completion, point)) = &result else {
        let cause = match &result {
            Err((setup, _, _)) if matches!(setup.as_ref(), SetupStop::Native(native) if matches!(native.as_ref(), Stop::Invariant(_))) => {
                "native invariant".to_owned()
            }
            Err((setup, _, _))
                if matches!(
                    setup.as_ref(),
                    SetupStop::Native(native) if matches!(native.as_ref(), Stop::Source(super::super::source::SourceStop::Invariant(_)))
                ) =>
            {
                "native source invariant".to_owned()
            }
            Err((setup, _, _))
                if matches!(
                    setup.as_ref(),
                    SetupStop::Native(native) if matches!(native.as_ref(), Stop::Package(super::super::package::Stop::Invariant(_)))
                ) =>
            {
                "native package invariant".to_owned()
            }
            Err((setup, _, _)) if matches!(setup.as_ref(), SetupStop::Driver(driver) if matches!(driver.as_ref(), driver::Stop::Invariant(_))) => {
                "driver invariant".to_owned()
            }
            Err((setup, _, _)) if matches!(setup.as_ref(), SetupStop::Driver(driver) if matches!(driver.as_ref(), driver::Stop::Native(native) if matches!(native.as_ref(), Stop::Invariant(_)))) => {
                "driver native invariant".to_owned()
            }
            Err((stop, _, _)) => match original_budget(&result) {
                Some(budget) => format!("setup stop with diagnostic budget {budget:?}"),
                None => format!(
                    "other setup stop ({})",
                    match stop.as_ref() {
                        SetupStop::Driver(_) => "driver",
                        SetupStop::Native(_) => "native",
                        SetupStop::Point(_) => "point projection",
                        SetupStop::Preparation(_) => "package preparation",
                        SetupStop::Universe(_) => "universe",
                    }
                ),
            },
            Ok(_) => unreachable!(),
        };
        panic!("the real supplied Source/Bare factory must reach H completion: {cause}");
    };
    if let Some(stop) = &completion.stop {
        let cause = match stop {
            driver::Stop::Invariant(cause) => format!("driver invariant: {cause:?}"),
            driver::Stop::Native(native) if matches!(native.as_ref(), Stop::Invariant(_)) => {
                "native invariant".to_owned()
            }
            driver::Stop::Native(native)
                if matches!(
                    native.as_ref(),
                    Stop::Source(super::super::source::SourceStop::Invariant(_))
                ) =>
            {
                "native source invariant".to_owned()
            }
            driver::Stop::Native(native)
                if matches!(
                    native.as_ref(),
                    Stop::Package(super::super::package::Stop::Invariant(_))
                ) =>
            {
                "native package invariant".to_owned()
            }
            driver::Stop::Native(native)
                if let Stop::Evaluation(evaluation) = native.as_ref()
                    && let DiagnosticEvaluation::Stopped { cause, .. } = evaluation.as_ref() =>
            {
                format!("native diagnostic evaluation: {cause:?}")
            }
            driver::Stop::Native(native)
                if matches!(native.as_ref(), Stop::Projection(ProjectionStop::Owned(_))) =>
            {
                "native projection budget".to_owned()
            }
            driver::Stop::Native(_) => "other native stop".to_owned(),
            driver::Stop::Projection(cause) => format!("driver projection stop: {cause:?}"),
            driver::Stop::Control(_) => "driver control stop".to_owned(),
            driver::Stop::Witness(_) => "driver witness stop".to_owned(),
            driver::Stop::Queue(_) => "driver queue stop".to_owned(),
        };
        panic!("complete is the real native stop=None; got {cause}");
    }
    assert!(
        completion.warnings.is_empty(),
        "one attempt has no load/store pair"
    );
    assert!(
        point.is_none(),
        "completed invocations leave no stale point"
    );
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_source_and_bare_factory_complete_nonempty_native_attempts_with_one_owner() {
    with_boolean_order_systems("true", |source, bare| {
        let checked = source
            .protocol
            .expect("source factory keeps the checked source protocol");
        assert!(
            source.program.attempts.keys().all(|node| {
                !checked
                    .memory()
                    .accesses()
                    .iter()
                    .any(|access| access.node() == *node)
            }),
            "the fixture's top-level attempt has no parallel access row"
        );
        for system in [source, bare] {
            assert!(system.model.prepared_precheck_state().is_none());
            assert!(system.model.prepared_precheck_context().is_none());
            let (result, usage) = produce(system, 100_000_000, 100_000_000, false);
            complete(result);
            assert!(usage.retained_bytes > 528 && usage.work_units > 3);
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_factory_empty_initial_image_is_unavailable_context_not_empty_completion() {
    with_systems(|source, bare| {
        for mut system in [source, bare] {
            system.model = system
                .model
                .with_initial_states(std::iter::empty::<(
                    fsl_semantics::model::state::ModelState,
                    fsl_semantics::model::observation::SelectedAnchor,
                )>())
                .expect("original explicit empty initial image");
            assert!(system.model.generated_initial().next().is_none());
            assert!(system.model.prepared_precheck_state().is_none());
            let (result, _) = produce(system, 100_000_000, 100_000_000, false);
            let Ok((completion, point)) = result else {
                panic!("native exhaustion has an existing typed availability disposition")
            };
            assert!(completion.warnings.is_empty());
            assert!(matches!(
                completion.stop,
                Some(driver::Stop::Native(native))
                    if matches!(
                        native.as_ref(),
                        Stop::Evaluation(evaluation) if matches!(evaluation.as_ref(), DiagnosticEvaluation::Stopped {
                        cause: DiagnosticStop::ContextUnavailable(
                            DiagnosticContextUnavailable::RequiredProducerContextUnavailable
                        ),
                        location: None,
                        locus: None,
                    })
                    )
            ));
            assert!(point.is_none());
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_factories_preserve_zero_exact_bounds_and_original_cancel_before_h() {
    let mut measured = None;
    // The finite 0..1 model keeps this cost calibration about the diagnostic
    // grant boundaries, not the example's larger 0..1000 value universe.
    with_boolean_order_systems("true", |source, bare| {
        let (source_result, source_usage) = produce_with_candidate_limit(
            source,
            CALIBRATION_CEILING,
            CALIBRATION_CEILING,
            false,
            CALIBRATION_CANDIDATE_LIMIT,
        );
        let (bare_result, bare_usage) = produce_with_candidate_limit(
            bare,
            CALIBRATION_CEILING,
            CALIBRATION_CEILING,
            false,
            CALIBRATION_CANDIDATE_LIMIT,
        );
        complete(source_result);
        complete(bare_result);
        measured = Some([source_usage, bare_usage]);
    });
    let measured = measured.expect("actual two-route production usage");
    for offset in [-1_i64, 0, 1] {
        with_boolean_order_systems("true", |source, bare| {
            for (system, exact) in [source, bare].into_iter().zip(measured) {
                let bytes = exact.retained_bytes.checked_add_signed(offset).unwrap();
                let (result, usage) = produce_with_candidate_limit(
                    system,
                    bytes,
                    exact.work_units + 1,
                    false,
                    CALIBRATION_CANDIDATE_LIMIT,
                );
                if offset < 0 {
                    assert!(matches!(
                        original_budget(&result),
                        Some(BudgetStop::Limit(_))
                    ));
                    assert!(usage.retained_bytes <= bytes);
                } else {
                    complete(result);
                }
            }
        });
        with_boolean_order_systems("true", |source, bare| {
            for (system, exact) in [source, bare].into_iter().zip(measured) {
                let work = exact.work_units.checked_add_signed(offset).unwrap();
                let (result, usage) = produce_with_candidate_limit(
                    system,
                    exact.retained_bytes,
                    work,
                    false,
                    CALIBRATION_CANDIDATE_LIMIT,
                );
                if offset < 0 {
                    assert!(matches!(
                        original_budget(&result),
                        Some(BudgetStop::Accounting(_))
                    ));
                    assert!(usage.work_units <= work);
                } else {
                    complete(result);
                }
            }
        });
    }
    for cancelled in [false, true] {
        with_boolean_order_systems("true", |source, bare| {
            for system in [source, bare] {
                let (result, usage) = produce(system, 0, 0, cancelled);
                assert_eq!(usage.retained_bytes, 0);
                assert_eq!(usage.work_units, 0);
                if cancelled {
                    assert!(matches!(
                        original_budget(&result),
                        Some(BudgetStop::Cancelled(CancelCause::Requested))
                    ));
                } else {
                    assert!(matches!(
                        original_budget(&result),
                        Some(BudgetStop::Accounting(_))
                    ));
                }
            }
        });
    }
}

/// A reference input is the subject's one selected object. With no expansion
/// candidates, both native routes retain that candidate's typed incomplete.
#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_source_and_bare_reference_over_preserve_zero_candidate_incomplete() {
    let text = NONEMPTY.replace("input: Boolean", "input: Reference<M::ConfigVersion>");
    super::super::over_domain_tests::fixture_source(&text, |source, bare| {
        for system in [source, bare] {
            assert!(super::super::entry::has_endpoints(&system.program));
            assert_eq!(
                system.over_values.len(),
                1,
                "one subject-selected reference"
            );
            let session = system.model.native_protocol_session_policy();
            let grant = DiagnosticGrant {
                retained_bytes: 100_000_000,
                scalar_limits: super::super::source_tests::LIMITS,
                max_candidates: 0,
            };
            let owner = grant.budget(&Cancel::new());
            let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
            let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
            let result = if system.protocol.is_some() {
                diagnostics.run_system::<(), _>(system, identity, session, &mut |_, _, _| Ok(()))
            } else {
                diagnostics.run_system::<(), _>(system, identity, session, &mut |_, _, _| Ok(()))
            };
            assert!(matches!(
                original_budget(&result),
                Some(BudgetStop::Limit(limit))
                    if limit.setting() == fsl_foundation::Setting::ExpansionMaxCandidates
                        && limit.configured_bound() == 0
            ));
            let Ok((completion, point)) = result else {
                panic!("factory setup fits before the owed candidate charge")
            };
            assert!(completion.stop.is_some());
            assert!(completion.warnings.is_empty());
            assert!(point.is_none());
            assert!(owner.usage().retained_bytes > 0);
        }
    });
}

/// Exercise the real factory's empty-OVER short circuit on valid Source/Bare
/// systems while injecting an internal empty domain at the test boundary.
#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_source_and_bare_factory_empty_stored_over_needs_no_context_or_allowance() {
    with_systems(|source, bare| {
        for mut system in [source, bare] {
            assert!(super::super::entry::has_endpoints(&system.program));
            assert!(system.over_values.len() > 0, "valid constructor input");
            assert!(system.model.prepared_precheck_state().is_none());
            assert!(system.model.prepared_precheck_context().is_none());
            system.set_empty_over_values_for_test();
            assert_eq!(system.over_values.len(), 0, "synthetic empty OVER");
            let session = system.model.native_protocol_session_policy();
            let request = Cancel::new();
            let _polls = request.count_charges();
            let grant = DiagnosticGrant {
                retained_bytes: 0,
                scalar_limits: filament_exact::ScalarLimits {
                    work_units: 0,
                    ..super::super::source_tests::LIMITS
                },
                max_candidates: 0,
            };
            let owner = grant.budget(&request);
            owner.cancel(CancelCause::Requested);
            let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
            let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
            let result = if system.protocol.is_some() {
                diagnostics.run_system::<(), _>(system, identity, session, &mut |_, _, _| {
                    panic!("empty OVER prepares no point")
                })
            } else {
                diagnostics.run_system::<(), _>(system, identity, session, &mut |_, _, _| {
                    panic!("empty OVER prepares no point")
                })
            };
            complete(result);
            assert_eq!(
                owner.usage(),
                DiagnosticUsage {
                    work_units: 0,
                    retained_bytes: 0,
                }
            );
            assert_eq!(request.charges(), 0);
            assert_eq!(request.tripped(), None);
        }
    });
}

/// The actual callback loan/order is a native factory component control. The
/// opaque inline test token is not Replay storage or evidence of its byte cost.
#[trace("FR-226-AC-13", "FR-226-AC-15")]
#[test]
fn actual_two_route_frontier_prepares_one_original_output_loan_before_h() {
    for cancel_output in [false, true] {
        with_boolean_order_systems("true", |source, bare| {
            for system in [source, bare] {
                let source = system.protocol.is_some();
                let session = system.model.native_protocol_session_policy();
                let request = Cancel::new();
                let _polls = request.count_charges();
                let mut scalar_limits = super::super::source_tests::LIMITS;
                scalar_limits.work_units = CALIBRATION_CEILING;
                let grant = DiagnosticGrant {
                    retained_bytes: CALIBRATION_CEILING,
                    scalar_limits,
                    max_candidates: CALIBRATION_CANDIDATE_LIMIT,
                };
                let owner = grant.budget(&request);
                let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
                let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
                let mut calls = 0;
                let mut prepare = |actual: &fsl_foundation::budget::DiagnosticBudget| {
                    assert!(actual.shares_owner_with(&owner));
                    calls += 1;
                    if cancel_output {
                        actual.cancel(CancelCause::Requested);
                        actual.retain(0)?;
                    }
                    Ok(17u8)
                };
                let (result, token) = if source {
                    diagnostics.run_system_with_output(
                        system,
                        identity,
                        session,
                        &mut |_, _, _| Ok(()),
                        &mut prepare,
                    )
                } else {
                    diagnostics.run_system_with_output(
                        system,
                        identity,
                        session,
                        &mut |_, _, _| Ok(()),
                        &mut prepare,
                    )
                };
                assert_eq!(calls, 1);
                if cancel_output {
                    assert_eq!(token, None);
                    assert!(matches!(
                        original_budget(&result),
                        Some(BudgetStop::Cancelled(CancelCause::Requested))
                    ));
                } else {
                    assert_eq!(token, Some(17));
                    complete(result);
                }
                assert_eq!(request.charges(), 0);
                assert_eq!(request.tripped(), None);
            }
        });
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_reference_over_cancellation_retains_the_output_loan() {
    let text = NONEMPTY.replace("input: Boolean", "input: Reference<M::ConfigVersion>");
    super::super::over_domain_tests::fixture_source(&text, |source, bare| {
        for system in [source, bare] {
            assert!(super::super::entry::has_endpoints(&system.program));
            assert_eq!(
                system.over_values.len(),
                1,
                "one subject-selected reference"
            );
            let session = system.model.native_protocol_session_policy();
            let grant = DiagnosticGrant {
                retained_bytes: 100_000_000,
                scalar_limits: super::super::source_tests::LIMITS,
                max_candidates: 10_000,
            };
            let owner = grant.budget(&Cancel::new());
            owner.cancel(CancelCause::Requested);
            let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
            let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
            let mut point_calls = 0;
            let mut output_calls = 0;
            let mut point =
                |_: &filament_exact::NodeKey,
                 _: &filament_exact::Origin,
                 _: &fsl_foundation::budget::DiagnosticBudget|
                 -> Result<(), fsl_foundation::budget::DiagnosticProjectionError> {
                    point_calls += 1;
                    panic!("cancelled native setup prepares no point");
                };
            let mut prepare =
                |actual: &fsl_foundation::budget::DiagnosticBudget| -> Result<(), BudgetStop> {
                    assert!(actual.shares_owner_with(&owner));
                    output_calls += 1;
                    Ok(())
                };
            let (result, token) = diagnostics.run_system_with_output(
                system,
                identity,
                session,
                &mut point,
                &mut prepare,
            );
            assert_eq!(token, Some(()));
            assert_eq!(point_calls, 0);
            assert_eq!(output_calls, 1);
            assert!(matches!(
                original_budget(&result),
                Some(BudgetStop::Cancelled(CancelCause::Requested))
            ));
            assert_eq!(owner.usage().retained_bytes, 0);
            assert_eq!(owner.usage().work_units, 0);
        }
    });
}

const BOOLEAN_ORDER_PREDICATE: &str =
    "not false and (true or false) and (false or (1 < 2)) and (3 > 2)";

/// Only the authored test model's finite VersionNumber bound changes. All
/// parsing, model admission, emission and strict reading remain the SAME helper.
pub(super) fn with_boolean_order_systems(
    predicate: &str,
    run: impl FnOnce(ProtocolSystem<'_, Sc>, ProtocolSystem<'_, Sc>),
) {
    let original = "as (attempted: Boolean) { true };";
    assert!(NONEMPTY.contains(original));
    let text = NONEMPTY.replace(
        original,
        &format!("as (attempted: Boolean) {{ {predicate} }};"),
    );
    with_finite_systems(&text, run);
}

fn with_finite_systems(
    text: &str,
    run: impl FnOnce(ProtocolSystem<'_, Sc>, ProtocolSystem<'_, Sc>),
) {
    let mut data: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("original fixture model data");
    assert_eq!(
        data["types"][0]["identity"],
        "ix://example/config-version/VersionNumber"
    );
    let maximum = &mut data["types"][0]["constraints"][1]["operands"]["value"];
    assert_eq!(*maximum, "1000");
    *maximum = serde_json::json!("1");
    let bytes = serde_json::to_vec(&data).expect("bounded authored model input");
    let models = fsl_model_intake::package_input([bytes.as_slice()])
        .expect("original native model intake admits the finite fixture");
    super::super::over_domain_tests::fixture_source_with_models(text, &models, run);
}

/// Traverse the ORIGINAL finite protocol transition system. The authored
/// sequence has one attempt and one finish, no repeats/channels/activation loop.
/// Labels come from the same original Program and StepKind/application ports;
/// successor position never stands in for an attempt or its result.
fn ordinary_boolean_order_applications(
    system: &ProtocolSystem<'_, Sc>,
) -> std::collections::BTreeSet<filament_semantic_value::model_transition::ModelTransition> {
    use crate::simulation::protocol::StepKind;
    use crate::simulation::TransitionSystem;
    let expected: std::collections::BTreeSet<_> = system
        .program
        .attempts
        .keys()
        .map(|node| {
            system
                .program
                .text(*node)
                .expect("actual Program attempt")
                .to_owned()
        })
        .collect();
    assert_eq!(expected.len(), 1);
    let mut pending: Vec<_> = system
        .initial_iter()
        .map(|state| state.expect("authentic ordinary native initial state"))
        .collect();
    assert!(!pending.is_empty());
    let mut applications = std::collections::BTreeSet::new();
    while let Some(state) = pending.pop() {
        let expanded = system
            .successors(&state)
            .expect("finite original ordinary application expansion");
        for (transition, next) in expanded.successors {
            if transition.kind() == StepKind::Attempt {
                let node = transition
                    .node()
                    .expect("original attempt declaration path");
                assert!(expected.contains(node));
                applications.insert(
                    transition
                        .application()
                        .expect("attempt carries its actual original operation application")
                        .clone(),
                );
            }
            pending.push(next);
        }
    }
    applications
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_boolean_order_factory_predicate_matches_ordinary_source_and_bare_enablement() {
    for enabled in [true, false] {
        let predicate = if enabled {
            BOOLEAN_ORDER_PREDICATE.to_owned()
        } else {
            BOOLEAN_ORDER_PREDICATE.replace("3 > 2", "3 < 2")
        };
        // Ordinary execution has its own original systems and no diagnostic
        // owner. It cannot warm or mutate the measured producer's caches.
        with_boolean_order_systems(&predicate, |source, bare| {
            let source = ordinary_boolean_order_applications(&source);
            let bare = ordinary_boolean_order_applications(&bare);
            assert_eq!(source, bare);
            assert_eq!(!source.is_empty(), enabled);
        });
        with_boolean_order_systems(&predicate, |source, bare| {
            for system in [source, bare] {
                let (result, usage) = produce_with_candidate_limit(
                    system,
                    CALIBRATION_CEILING,
                    CALIBRATION_CEILING,
                    false,
                    CALIBRATION_CANDIDATE_LIMIT,
                );
                complete(result);
                assert!(usage.work_units > 0 && usage.retained_bytes > 0);
            }
        });
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_boolean_order_factory_preserves_exact_whole_owner_bounds_and_cancel() {
    let mut measured = None;
    with_boolean_order_systems(BOOLEAN_ORDER_PREDICATE, |source, bare| {
        let (source, source_usage) = produce_with_candidate_limit(
            source,
            CALIBRATION_CEILING,
            CALIBRATION_CEILING,
            false,
            CALIBRATION_CANDIDATE_LIMIT,
        );
        let (bare, bare_usage) = produce_with_candidate_limit(
            bare,
            CALIBRATION_CEILING,
            CALIBRATION_CEILING,
            false,
            CALIBRATION_CANDIDATE_LIMIT,
        );
        complete(source);
        complete(bare);
        measured = Some([source_usage, bare_usage]);
    });
    let measured = measured.expect("actual Source and strict Bare costs");
    for delta in [-1_i64, 0, 1] {
        with_boolean_order_systems(BOOLEAN_ORDER_PREDICATE, |source, bare| {
            for (system, exact) in [source, bare].into_iter().zip(measured) {
                let bytes = exact.retained_bytes.checked_add_signed(delta).unwrap();
                let (result, usage) = produce_with_candidate_limit(
                    system,
                    bytes,
                    exact.work_units + 1,
                    false,
                    CALIBRATION_CANDIDATE_LIMIT,
                );
                if delta < 0 {
                    assert!(matches!(
                        original_budget(&result),
                        Some(BudgetStop::Limit(_))
                    ));
                    assert!(usage.retained_bytes <= bytes);
                } else {
                    complete(result);
                }
            }
        });
        with_boolean_order_systems(BOOLEAN_ORDER_PREDICATE, |source, bare| {
            for (system, exact) in [source, bare].into_iter().zip(measured) {
                let work = exact.work_units.checked_add_signed(delta).unwrap();
                let (result, usage) = produce_with_candidate_limit(
                    system,
                    exact.retained_bytes,
                    work,
                    false,
                    CALIBRATION_CANDIDATE_LIMIT,
                );
                if delta < 0 {
                    assert!(matches!(
                        original_budget(&result),
                        Some(BudgetStop::Accounting(_))
                    ));
                    assert!(usage.work_units <= work);
                } else {
                    complete(result);
                }
            }
        });
    }
    for canceled in [false, true] {
        with_boolean_order_systems(BOOLEAN_ORDER_PREDICATE, |source, bare| {
            for system in [source, bare] {
                let (result, usage) = produce(system, 0, 0, canceled);
                assert_eq!(
                    usage,
                    DiagnosticUsage {
                        retained_bytes: 0,
                        work_units: 0
                    }
                );
                if canceled {
                    assert!(matches!(
                        original_budget(&result),
                        Some(BudgetStop::Cancelled(CancelCause::Requested))
                    ));
                } else {
                    assert!(matches!(
                        original_budget(&result),
                        Some(BudgetStop::Accounting(_))
                    ));
                }
            }
        });
    }
}

#[trace("FR-226-AC-16")]
#[test]
fn package_native_predicate_join_completes_and_preserves_original_undefined_cause_and_locus() {
    let mut data: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("original fixture model");
    data["types"][0]["constraints"][1]["operands"]["value"] = serde_json::json!("1");
    let bytes = serde_json::to_vec(&data).unwrap();
    let models = fsl_model_intake::package_input([bytes.as_slice()]).unwrap();
    for undefined in [false, true] {
        let predicate = if undefined {
            "x and q(1 - 1) >= 0"
        } else {
            "x"
        };
        let text = NONEMPTY.replace("protocol Flow", &format!(
            "function q using v(x: Integer): Integer pure {{ 6 mod x }}\nfunction f using v(x: Boolean): Boolean pure {{ {predicate} }}\nprotocol Flow"
        )).replace("run sequence Main {", "run sequence Main { parallel Both { branch a sequence Empty {} branch b sequence Other {} } join predicate(f) [a] outstanding cancel;");
        super::super::over_domain_tests::fixture_source_with_models_and_check_mode(
            &text,
            &models,
            filament_semantic_value::checking::CheckMode::Kernel,
            |_, package, _, package_subject| {
                assert!(
                    package.protocol.is_none(),
                    "the native factory uses the admitted Bare route"
                );
                assert!(package_subject.model.simulation.source_package().is_none());
                assert!(package.program.joins.values().any(|join| matches!(
                    join.policy,
                    filament_checked::model::protocol::CheckedJoinPolicy::Predicate { .. }
                )));
                let (result, usage) = produce_with_candidate_limit(
                    package,
                    CALIBRATION_CEILING,
                    CALIBRATION_CEILING,
                    false,
                    CALIBRATION_CANDIDATE_LIMIT,
                );
                assert!(usage.work_units > 0 && usage.retained_bytes > 0);
                if !undefined {
                    complete(result);
                    return;
                }
                let Ok((completion, point)) = result else {
                    panic!("the original predicate is reached after native setup");
                };
                assert_eq!(
                    point,
                    Some(()),
                    "the original detecting point survives native projection"
                );
                let Some(driver::Stop::Native(native)) = completion.stop else {
                    panic!("original native evaluation stop");
                };
                let Stop::Evaluation(evaluation) = *native else {
                    panic!("predicate evaluation, not a setup denial");
                };
                assert!(matches!(*evaluation, DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::KernelUndefined(filament_exact::Undefined::DivisionByZero),
                    location: Some(_), locus: Some(_),
                }), "the original undefined reading keeps its actual expression location and locus: {evaluation:?}");
            },
        );
    }
}
