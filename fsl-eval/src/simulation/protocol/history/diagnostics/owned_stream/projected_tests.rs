// SPDX-License-Identifier: AGPL-3.0-or-later
//! Consuming shared-cause conversion with the original stream metadata.

use super::*;
use filament_exact::{Cancel, CancelCause};
use fsl_foundation::budget::{DiagnosticContextUnavailable, DiagnosticStop};
use fsl_foundation::diagnostic::LimitExceeded;
use ix_trace_rs::trace;

fn grant() -> DiagnosticGrant {
    DiagnosticGrant {
        retained_bytes: 100_000_000,
        scalar_limits: super::super::super::source_tests::LIMITS,
        max_candidates: 10_000,
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
#[test]
fn consuming_real_source_bare_context_exhaustion_preserves_incomplete_after_owner_drop() {
    super::super::factory_tests::with_systems(|source, bare| {
        for mut system in [source, bare] {
            system.model = system
                .model
                .with_initial_states(std::iter::empty::<(
                    fsl_semantics::model::state::ModelState,
                    fsl_semantics::model::observation::SelectedAnchor,
                )>())
                .expect("original explicit exhausted initial image");
            let session = system.model.native_protocol_session_policy();
            let request = Cancel::new();
            let _polls = request.count_charges();
            let grant = grant();
            let owner = grant.budget(&request);
            let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
            let mut output_calls = 0;
            let (stream, output) = diagnostics.produce_with_output(
                system,
                IdentityLimits::default(),
                session,
                &mut |_, _, _| Ok(()),
                &mut |_| Ok(()),
            );
            assert!(matches!(
                stream.native_evaluation(),
                Some(DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::ContextUnavailable(
                        DiagnosticContextUnavailable::RequiredProducerContextUnavailable
                    ),
                    ..
                })
            ));
            assert!(!stream.is_complete());
            assert!(!stream.has_later_preparation_stop());
            assert!(!stream.has_family_projection_failure());
            let measured = owner.usage();
            owner.cancel(CancelCause::Deadline);
            let _ = output;
            drop(diagnostics);
            drop(owner);
            let projected = stream
                .try_into_projected()
                .expect("original finalized fixed cause");
            let DiagnosticWarningStream::Incomplete {
                warnings,
                cause,
                usage,
            } = projected
            else {
                panic!("native exhaustion stays Incomplete after consuming transport");
            };
            assert!(warnings.is_empty());
            assert_eq!(usage, measured);
            assert!(cause.is_fixed_storage());
            // Actual shared cause codec, outside production measurement. No
            // reconstructed cause/JSON object supplies the expected output.
            let wire = serde_json::to_value(&cause).expect("original cause serializer");
            assert_eq!(wire["type"], "context-unavailable");
            assert_eq!(wire["reason"], "required-producer-context-unavailable");
            assert!(wire.get("at").is_none());
            let read: DiagnosticCause<()> =
                serde_json::from_value(wire.clone()).expect("same closed shared cause decoder");
            assert_eq!(serde_json::to_value(read).unwrap(), wire);
            assert_eq!(request.charges(), 0);
            assert_eq!(request.tripped(), None);
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn consuming_original_setup_budget_stop_projects_without_retry_or_fresh_owner() {
    super::super::factory_tests::with_systems(|source, bare| {
        for system in [source, bare] {
            let session = system.model.native_protocol_session_policy();
            let request = Cancel::new();
            let _polls = request.count_charges();
            let mut grant = grant();
            grant.retained_bytes = 0;
            let owner = grant.budget(&request);
            let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
            let (stream, output) = diagnostics.produce_with_output(
                system,
                IdentityLimits::default(),
                session,
                &mut |_, _, _| Ok(()),
                &mut |actual| {
                    assert!(actual.shares_owner_with(&owner));
                    output_calls += 1;
                    Ok(())
                },
            );
            assert_eq!(output, Some(()));
            assert_eq!(output_calls, 1);
            let Some(BudgetStop::Limit(limit)) = stream.budget_stop() else {
                panic!("actual original setup retention denial");
            };
            assert_eq!(limit.configured_bound(), 0);
            let usage = owner.usage();
            owner.cancel(CancelCause::Requested);
            drop(diagnostics);
            drop(owner);
            let projected = stream
                .try_into_projected()
                .expect("actual original budget stop has its allowed setting");
            let DiagnosticWarningStream::Incomplete {
                warnings,
                cause,
                usage: actual_usage,
            } = projected
            else {
                panic!("an original budget stop cannot become Complete");
            };
            assert!(warnings.is_empty());
            let Some(DiagnosticStop::Budget(BudgetStop::Limit(limit))) = cause.native_stop() else {
                panic!("the same original limit remains the native cause");
            };
            assert_eq!(limit.configured_bound(), 0);
            assert_eq!(
                limit.setting(),
                fsl_foundation::Setting::AnalysisRetainedBytes
            );
            assert_eq!(actual_usage, usage);
            assert!(
                cause.is_fixed_storage(),
                "original inline policy, not a new reservation"
            );
            assert_eq!(request.charges(), 0);
            assert_eq!(request.tripped(), None);
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
#[test]
fn consuming_wire_refusal_keeps_adverse_original_leaf_and_exact_codec_error_separate() {
    let request = Cancel::new();
    let mut grant = grant();
    grant.retained_bytes = 0;
    grant.scalar_limits.work_units = 0;
    let owner = grant.budget(&request);
    owner.cancel(CancelCause::Requested);
    let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
    // Adverse shared-carrier input, not a claim that this identity-only native
    // producer can reach an S3 setting. The original codec must reject it and
    // this consuming owner must preserve the exact leaf rather than relabel it.
    let original = LimitExceeded::new(fsl_foundation::Setting::S3WorkUnits, 17, 19);
    let production: Production<()> = Err((
        Box::new(SetupStop::native(native::Stop::evaluation(
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::NativeLimit(original),
                location: None,
                locus: None,
            },
        ))),
        None,
        None,
    ));
    let stream = diagnostics.finish_production(production);
    drop(diagnostics);
    drop(owner);
    let stream = stream
        .try_into_projected()
        .expect_err("original owning wire rule rejects setting");
    assert!(matches!(
        stream.wire_projection_error(),
        Some(DiagnosticWireError::LimitSetting)
    ));
    let Some(DiagnosticEvaluation::Stopped {
        cause: DiagnosticStop::NativeLimit(limit),
        location: None,
        locus: None,
    }) = stream.native_evaluation()
    else {
        panic!("original leaf survives shared-wire refusal");
    };
    assert_eq!(limit.setting(), fsl_foundation::Setting::S3WorkUnits);
    assert_eq!(limit.configured_bound(), 17);
    assert_eq!(limit.actual(), 19);
    assert_eq!(stream.usage().work_units, 0);
    assert_eq!(stream.usage().retained_bytes, 0);
    assert!(stream.try_into_complete::<()>().is_err());
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn consuming_unavailable_native_family_preserves_whole_stream_and_projection_failure() {
    use super::family_projection_tests as original;
    original::with_source(|source| {
        let request = Cancel::new();
        let _polls = request.count_charges();
        let grant = original::grant(100_000_000);
        let owner = grant.budget(&request);
        let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
        let production = original::native_family(source, &diagnostics);
        let stream = diagnostics.finish_production(production);
        let usage = stream.usage();
        assert!(stream.has_family_projection_failure());
        owner.cancel(CancelCause::Requested);
        drop(diagnostics);
        drop(owner);
        let stream = stream
            .try_into_projected()
            .expect_err("original raw family remains unprojected");
        assert!(stream.has_family_projection_failure());
        assert!(stream.wire_projection_error().is_none());
        assert!(stream.point().is_some());
        assert!(stream.warnings().is_empty());
        assert!(!stream.has_later_preparation_stop());
        assert!(matches!(
            stream.native_evaluation(),
            Some(DiagnosticEvaluation::FamilyRefused {
                location: Some(_),
                ..
            })
        ));
        assert_eq!(stream.usage(), usage);
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
#[test]
fn consuming_adverse_budget_records_restore_exact_driver_wrapper_and_point() {
    use super::super::super::admission::ProjectionStop;
    use super::super::super::control::ControlStop;
    // Adverse public-carrier values; neither is claimed reachable from the
    // genuine DiagnosticBudget. The existing closed wire rules must still run.
    let records = [
        (
            BudgetStop::Limit(LimitExceeded::new(
                fsl_foundation::Setting::S3WorkUnits,
                17,
                19,
            )),
            DiagnosticWireError::LimitSetting,
        ),
        (
            BudgetStop::Accounting(filament_exact::Incomplete {
                limit_kind: filament_exact::LimitKind::WorkUnits,
                limit: 7,
                consumed: 3,
                next_charge: "-1"
                    .parse::<filament_exact::Integer>()
                    .expect("adverse original number"),
                charge_point: filament_exact::ChargePoint::CollectionVisit,
            }),
            DiagnosticWireError::NonnegativeDecimal,
        ),
    ];
    for (stop, expected) in records {
        let request = Cancel::new();
        let mut grant = grant();
        grant.retained_bytes = 0;
        grant.scalar_limits.work_units = 0;
        let owner = grant.budget(&request);
        owner.cancel(CancelCause::Deadline);
        let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
        let production = Err((
            Box::new(SetupStop::driver(driver::Stop::Control(
                ControlStop::Admission(ProjectionStop::Owned(stop)),
            ))),
            None,
            Some(()),
        ));
        let stream = diagnostics.finish_production(production);
        drop(diagnostics);
        drop(owner);
        let stream = stream
            .try_into_projected()
            .expect_err("same original budget wire guard");
        assert_eq!(stream.wire_projection_error(), Some(&expected));
        assert!(matches!(
            &stream.stream,
            DiagnosticWarningStream::Incomplete {
                cause: SetupStop::Driver(driver),
                ..
            } if matches!(driver.as_ref(), driver::Stop::Control(ControlStop::Admission(ProjectionStop::Owned(_))))
        ));
        assert_eq!(stream.point(), Some(&()));
        match stream.budget_stop().expect("same original budget owner") {
            BudgetStop::Limit(limit) => {
                assert_eq!(limit.setting(), fsl_foundation::Setting::S3WorkUnits);
                assert_eq!(limit.configured_bound(), 17);
                assert_eq!(limit.actual(), 19);
            }
            BudgetStop::Accounting(record) => {
                assert_eq!(record.limit, 7);
                assert_eq!(record.consumed, 3);
                assert!(record.next_charge.is_negative());
            }
            BudgetStop::Cancelled(_) | BudgetStop::NotHeld(_) => {
                panic!("late cancellation cannot replace the original")
            }
        }
        assert_eq!(stream.usage().work_units, 0);
        assert_eq!(stream.usage().retained_bytes, 0);
        assert!(
            stream.native_evaluation().is_none(),
            "same original driver wrapper"
        );
    }
}
