// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real Source/Bare producer entry, using its existing original fixture.

use super::*;
use filament_exact::{Cancel, CancelCause};
use fsl_foundation::budget::{DiagnosticContextUnavailable, DiagnosticGrant, DiagnosticStop};
use ix_trace_rs::trace;

use crate::simulation::protocol::Sc;

fn run(
    system: ProtocolSystem<'_, Sc>,
    bytes: u64,
    cancelled: bool,
) -> (OwnedDiagnosticStream<()>, usize) {
    let session = system.model.native_protocol_session_policy();
    let request = Cancel::new();
    let grant = DiagnosticGrant {
        retained_bytes: bytes,
        scalar_limits: super::super::super::source_tests::LIMITS,
        max_candidates: 10_000,
    };
    let owner = grant.budget(&request);
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
    let identity = IdentityLimits {
        input_bytes: filament_semantic_value::identity_limits::DEFAULT_IDENTITY_INPUT_BYTES,
    };
    let mut output_calls = 0;
    let (stream, output) = diagnostics.produce_with_output(
        system,
        identity,
        session,
        // Unit is this component's storage-free point product. The real native
        // point table and actual VM/H still run; this is not Replay encoding.
        &mut |_, _, _| Ok(()),
        &mut |actual| {
            assert!(actual.shares_owner_with(&owner));
            output_calls += 1;
            Ok(())
        },
    );
    assert_eq!(output.is_some(), output_calls == 1);
    assert!(output_calls <= 1, "one native output reservation point");
    assert_eq!(request.tripped(), None);
    (stream, output_calls)
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn public_owned_entry_preserves_real_source_and_bare_complete_and_context_exhaustion() {
    // The completion claim needs a finite native frontier, not the example's
    // entire 0..1000 VersionNumber universe.
    super::super::factory_tests::with_boolean_order_systems("true", |source, bare| {
        for system in [source, bare] {
            assert!(super::super::super::entry::has_endpoints(&system.program));
            assert!(system.over_values.len() > 0);
            let (stream, calls) = run(system, 100_000_000, false);
            assert!(
                stream.is_complete(),
                "actual real native frontier completion; budget={:?}, native={:?}",
                stream.budget_stop(),
                stream.native_evaluation()
            );
            assert!(stream.warnings().is_empty());
            assert!(stream.point().is_none());
            assert!(!stream.has_later_preparation_stop());
            assert!(stream.native_evaluation().is_none());
            assert!(stream.usage().retained_bytes > 0);
            assert_eq!(calls, 1);
        }
    });
    super::super::factory_tests::with_systems(|source, bare| {
        for mut system in [source, bare] {
            system.model = system
                .model
                .with_initial_states(
                    std::iter::empty::<(
                        fsl_semantics::model::state::ModelState,
                        fsl_semantics::model::observation::SelectedAnchor,
                    )>(),
                    &crate::simulation::test_route::root(&crate::simulation::test_route::bounds()),
                )
                .expect("actual original explicitly exhausted initial image");
            let (stream, _) = run(system, 100_000_000, false);
            assert!(
                !stream.is_complete(),
                "no initial state is not an exhausted frontier at O"
            );
            assert!(stream.warnings().is_empty());
            assert!(matches!(
                stream.native_evaluation(),
                Some(DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::ContextUnavailable(
                        DiagnosticContextUnavailable::RequiredProducerContextUnavailable
                    ),
                    location: None,
                    locus: None,
                })
            ));
            assert!(stream.point().is_none());
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn public_owned_entry_preserves_actual_owner_denial_with_one_output_loan() {
    for cancelled in [false, true] {
        super::super::factory_tests::with_systems(|source, bare| {
            for system in [source, bare] {
                let (stream, calls) = run(system, 0, cancelled);
                assert!(!stream.is_complete());
                assert!(stream.warnings().is_empty());
                assert_eq!(
                    calls, 1,
                    "the original setup stop keeps its one output loan"
                );
                assert_eq!(stream.usage().retained_bytes, 0);
                let DiagnosticWarningStream::Incomplete { cause, .. } = &stream.stream else {
                    panic!("the actual original owner stop remains unprojected by move");
                };
                let original = match cause {
                    SetupStop::Native(native) => match native.as_ref() {
                        native::Stop::Projection(
                            super::super::super::admission::ProjectionStop::Owned(original),
                        ) => original,
                        _ => panic!("the original projection stop is retained"),
                    },
                    _ => panic!("the original native stop is retained"),
                };
                if cancelled {
                    assert!(matches!(
                        original,
                        BudgetStop::Cancelled(CancelCause::Requested)
                    ));
                } else {
                    assert!(matches!(original, BudgetStop::Limit(limit)
                        if limit.configured_bound() == 0
                        && limit.setting() == fsl_foundation::Setting::AnalysisRetainedBytes));
                }
            }
        });
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn real_native_availability_survives_a_later_point_projection_denial() {
    super::super::factory_tests::with_systems(|source, bare| {
        for mut system in [source, bare] {
            system.model = system
                .model
                .with_initial_states(
                    std::iter::empty::<(
                        fsl_semantics::model::state::ModelState,
                        fsl_semantics::model::observation::SelectedAnchor,
                    )>(),
                    &crate::simulation::test_route::root(&crate::simulation::test_route::bounds()),
                )
                .expect("original explicitly exhausted initial image");
            let source = system.protocol.is_some();
            let session = system.model.native_protocol_session_policy();
            let request = Cancel::new();
            let grant = DiagnosticGrant {
                retained_bytes: 100_000_000,
                scalar_limits: super::super::super::source_tests::LIMITS,
                max_candidates: 10_000,
            };
            let owner = grant.budget(&request);
            let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
            let identity = IdentityLimits {
                input_bytes: filament_semantic_value::identity_limits::DEFAULT_IDENTITY_INPUT_BYTES,
            };
            let production = if source {
                diagnostics.run_system(system, identity, session, &mut |_, _, _| Ok(()))
            } else {
                diagnostics.run_system(system, identity, session, &mut |_, _, _| Ok(()))
            };
            let Ok((completion, point)) = production else {
                panic!("the actual native initial exhaustion supplies its existing completion");
            };
            assert!(matches!(
                &completion.stop,
                Some(driver::Stop::Native(native))
                    if matches!(
                        native.as_ref(),
                        native::Stop::Evaluation(evaluation)
                            if matches!(evaluation.as_ref(),
                        DiagnosticEvaluation::Stopped {
                        cause: DiagnosticStop::ContextUnavailable(
                            DiagnosticContextUnavailable::RequiredProducerContextUnavailable
                        ),
                        ..
                    }
                            ))
            ));
            // Exercise the existing finisher-error channel using the ORIGINAL
            // completion/point and a real later metadata denial. This is a
            // reduction component, not a claim that this fixture reaches a VM
            // point invariant failure or a nonempty pair-production path.
            let denied = owner
                .retain(grant.retained_bytes + 1)
                .expect_err("real later point/output metadata admission fails");
            let stream = OwnedDiagnosticStream::from_production(
                Err((
                    Box::new(SetupStop::Point(DiagnosticProjectionError::Budget(denied))),
                    Some(Box::new(completion)),
                    point,
                )),
                owner.usage(),
            );
            assert!(!stream.is_complete());
            assert!(matches!(
                stream.native_evaluation(),
                Some(DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::ContextUnavailable(
                        DiagnosticContextUnavailable::RequiredProducerContextUnavailable
                    ),
                    ..
                })
            ));
            assert!(matches!(
                &stream.later_preparation,
                Some(SetupStop::Point(DiagnosticProjectionError::Budget(
                    BudgetStop::Limit(_)
                )))
            ));
            assert!(
                stream.point().is_none(),
                "no fabricated source point for pre-VM exhaustion"
            );
            assert!(stream.usage().retained_bytes <= grant.retained_bytes);
        }
    });
}

#[trace("FR-226-AC-6", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn only_actual_native_complete_moves_to_a_causeless_shared_stream() {
    fn check<'a>(
        bytes: u64,
        source: crate::simulation::protocol::ProtocolSystem<'a, Sc>,
        bare: crate::simulation::protocol::ProtocolSystem<'a, Sc>,
    ) {
        for system in [source, bare] {
            let (stream, calls) = run(system, bytes, false);
            let usage = stream.usage();
            match stream.try_into_complete::<core::convert::Infallible>() {
                Ok(DiagnosticWarningStream::Complete {
                    warnings,
                    usage: moved,
                }) => {
                    assert_ne!(bytes, 0);
                    assert!(warnings.is_empty());
                    assert_eq!(moved, usage);
                    assert_eq!(calls, 1);
                }
                Ok(DiagnosticWarningStream::Incomplete { cause, .. }) => match cause {},
                Err(original) => {
                    assert_eq!(
                        bytes,
                        0,
                        "unexpected incomplete stream: budget={:?}, native={:?}",
                        original.budget_stop(),
                        original.native_evaluation()
                    );
                    assert_eq!(calls, 1);
                    assert_eq!(original.usage(), usage);
                    assert!(matches!(
                        original.stream,
                        DiagnosticWarningStream::Incomplete {
                            cause: SetupStop::Native(native),
                            ..
                        } if matches!(native.as_ref(), native::Stop::Projection(super::super::super::admission::ProjectionStop::Owned(BudgetStop::Limit(_))))
                    ));
                }
            }
        }
    }

    for bytes in [0, 100_000_000] {
        if bytes == 0 {
            super::super::factory_tests::with_systems(|source, bare| check(bytes, source, bare));
        } else {
            super::super::factory_tests::with_boolean_order_systems("true", |source, bare| {
                check(bytes, source, bare)
            });
        }
    }
}
