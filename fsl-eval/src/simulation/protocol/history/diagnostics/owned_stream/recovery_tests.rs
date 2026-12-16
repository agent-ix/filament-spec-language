// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine Source/Bare constructor refusal followed by the same native factory.

use super::*;
use filament_exact::{Cancel, CancelCause};
use fsl_foundation::budget::{DiagnosticGrant, DiagnosticStop, DiagnosticUsage};
use ix_trace_rs::trace;

use crate::model_subject::ProtocolSubject;
use crate::simulation::protocol::{
    ProtocolLoopProofKind, ProtocolLoopProofTarget, ProtocolRefusal, Sc,
};

// A genuine replicated role needs no static subject binding. Its one original
// config_history/c1 object is supplied by the unchanged shared fixture. A false
// attempt predicate keeps this control focused on constructor/factory custody.
const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: Boolean) on origin {
  role Reader each M::ConfigVersion from config_history max 1 lifetime workflow;
  run sequence Main {
    attempt Tried by Reader on M::ConfigVersion::attemptUpdate contracts []
      as (attempted: Boolean) { false };
  }
  finish End as (finished: Boolean) { true };
}
"#;

type Produced = (OwnedDiagnosticStream<()>, DiagnosticUsage, usize);

fn late_refusal<'a>(
    system: ProtocolSystem<'a, Sc>,
    subject: &'a ProtocolSubject<'a>,
    bytes: u64,
    work: u64,
    cancelled: bool,
) -> Produced {
    assert_eq!(system.program.replicated.len(), 1);
    assert_eq!(system.universes.len(), 1);
    assert_eq!(
        system.universes[0].len(),
        1,
        "original admitted c1 universe"
    );
    assert!(system.program.repeat(system.program.root).is_err());
    let target = Some(ProtocolLoopProofTarget {
        repeat: system.program.root,
        kind: ProtocolLoopProofKind::Invariant,
    });
    let source = system.protocol.is_some();
    let max_live_instances = system.max_live_instances;
    let session = system.model.native_protocol_session_policy();
    let request = Cancel::new();
    let _polls = request.count_charges();
    let mut scalar_limits = super::super::super::source_tests::LIMITS;
    scalar_limits.work_units = work;
    let grant = DiagnosticGrant {
        retained_bytes: bytes,
        scalar_limits,
        max_candidates: 10_000,
    };
    let owner = grant.budget(&request);
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
    let mut calls = 0usize;
    let finish =
        |result: Result<ProtocolSystem<'a, Sc>, ProtocolRefusal>,
         recovered: Option<crate::simulation::protocol::ProtocolPreparation<'a>>| {
            assert!(
                matches!(&result, Err(ProtocolRefusal::Fault(_))),
                "original native non-repeat proof refusal"
            );
            let preparation = recovered.expect("actual constructor owner");
            let execution = preparation
                .execution
                .as_ref()
                .expect("genuine late failure reached Program");
            assert!(super::super::super::entry::has_endpoints(
                &execution.program
            ));
            assert_eq!(execution.program.replicated.len(), 1);
            let (stream, token) = diagnostics.produce_preparation_with_output(
                preparation,
                max_live_instances,
                IdentityLimits {
                    input_bytes:
                        filament_semantic_value::identity_limits::DEFAULT_IDENTITY_INPUT_BYTES,
                },
                session,
                // This component's unit projection owns no wire/native storage.
                |_, _, _| Ok(()),
                |actual| {
                    assert!(actual.shares_owner_with(&owner));
                    calls += 1;
                    Ok(())
                },
            );
            assert_eq!(token.is_some(), calls == 1);
            assert!(calls <= 1);
            assert!(
                matches!(result, Err(ProtocolRefusal::Fault(_))),
                "diagnostics never replace the main native refusal"
            );
            stream
        };
    let model = system.model;
    let stream = if source {
        ProtocolSystem::new_with_preparation_recovery(model, subject, Sc, target, finish)
    } else {
        ProtocolSystem::new_package_with_preparation_recovery(model, subject, Sc, target, finish)
    };
    assert_eq!(request.charges(), 0, "verdict authority is untouched");
    assert_eq!(request.tripped(), None);
    assert_eq!(stream.usage(), owner.usage());
    (stream, owner.usage(), calls)
}

fn run(limits: [(u64, u64); 2], cancelled: bool) -> [Produced; 2] {
    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original semantic model");
    let mut produced = None;
    super::super::super::over_domain_tests::fixture_source_with_models_and_subjects(
        SOURCE,
        &models,
        |source, bare, source_subject, bare_subject| {
            produced = Some([
                late_refusal(source, source_subject, limits[0].0, limits[0].1, cancelled),
                late_refusal(bare, bare_subject, limits[1].0, limits[1].1, cancelled),
            ]);
        },
    );
    produced.expect("one actual original fixture callback")
}

fn native_budget(stop: &native::Stop) -> Option<&BudgetStop> {
    use super::super::super::admission::ProjectionStop;
    match stop {
        native::Stop::Projection(ProjectionStop::Owned(original))
        | native::Stop::Source(super::super::super::source::SourceStop::Projection(
            ProjectionStop::Owned(original),
        ))
        | native::Stop::Frame(fsl_foundation::diagnostic::DiagnosticFrameError::Budget(original)) => {
            Some(original)
        }
        native::Stop::Evaluation(evaluation)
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
    use super::super::super::admission::ProjectionStop;
    match stop {
        driver::Stop::Projection(ProjectionStop::Owned(original))
        | driver::Stop::Control(super::super::super::control::ControlStop::Admission(
            ProjectionStop::Owned(original),
        ))
        | driver::Stop::Queue(super::super::super::queue::QueueStop::Admission(
            ProjectionStop::Owned(original),
        ))
        | driver::Stop::Witness(super::super::super::witness::WitnessStop::Admission(
            ProjectionStop::Owned(original),
        )) => Some(original),
        driver::Stop::Native(original) => native_budget(original),
        _ => None,
    }
}

fn budget(stream: &OwnedDiagnosticStream<()>) -> Option<&BudgetStop> {
    let DiagnosticWarningStream::Incomplete { cause, .. } = &stream.stream else {
        return None;
    };
    match cause {
        SetupStop::Native(original) => native_budget(original.as_ref()),
        SetupStop::Driver(original) => driver_budget(original.as_ref()),
        _ => None,
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FR-125-AC-9")]
#[test]
fn actual_late_source_and_bare_refusal_resume_the_same_native_factory_and_role_recipe() {
    for (stream, usage, calls) in run([(100_000_000, 100_000_000); 2], false) {
        assert!(
            stream.is_complete(),
            "actual native H completes, despite independent main native refusal"
        );
        assert!(
            stream.warnings().is_empty(),
            "one disabled attempt has no load/store pair"
        );
        assert!(stream.point().is_none());
        assert!(!stream.has_later_preparation_stop());
        assert_eq!(calls, 1);
        assert!(usage.retained_bytes > 0 && usage.work_units > 0);
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_recovered_factory_preserves_zero_exact_neighbor_bounds_and_first_cancel() {
    let ample = run([(100_000_000, 100_000_000); 2], false);
    let exact = [ample[0].1, ample[1].1];
    assert!(ample.iter().all(|outcome| outcome.0.is_complete()));
    for neighbor in [None, Some(-1_i64), Some(0), Some(1)] {
        let bounds = exact.map(|usage| {
            (
                neighbor.map_or(0, |offset| {
                    usage.retained_bytes.checked_add_signed(offset).unwrap()
                }),
                100_000_000,
            )
        });
        let outcomes = run(bounds, false);
        for (route, (stream, _, _)) in outcomes.iter().enumerate() {
            assert_eq!(
                stream.is_complete(),
                bounds[route].0 >= exact[route].retained_bytes
            );
            if bounds[route].0 < exact[route].retained_bytes {
                assert!(matches!(budget(stream), Some(BudgetStop::Limit(_))));
            }
        }
        let bounds = exact.map(|usage| {
            (
                100_000_000,
                neighbor.map_or(0, |offset| {
                    usage.work_units.checked_add_signed(offset).unwrap()
                }),
            )
        });
        let outcomes = run(bounds, false);
        for (route, (stream, _, _)) in outcomes.iter().enumerate() {
            assert_eq!(
                stream.is_complete(),
                bounds[route].1 >= exact[route].work_units
            );
            if bounds[route].1 < exact[route].work_units {
                assert!(matches!(budget(stream), Some(BudgetStop::Accounting(_))));
            }
        }
    }
    for (stream, usage, calls) in run([(100_000_000, 100_000_000); 2], true) {
        assert!(matches!(
            budget(&stream),
            Some(BudgetStop::Cancelled(CancelCause::Requested))
        ));
        assert_eq!(usage.retained_bytes, 0);
        assert_eq!(usage.work_units, 0);
        assert_eq!(calls, 1, "native setup stops with the original output loan");
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_early_source_constructor_without_execution_is_incomplete_before_any_output_fee() {
    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original semantic model");
    super::super::super::over_domain_tests::fixture_source_with_models_and_subjects(
        SOURCE,
        &models,
        |source, _bare, source_subject, _bare_subject| {
            // Genuine supplied subject error, resolved against the SAME checked
            // graph. This is not a fabricated diagnostic cause or a subject
            // reconstructed from a returned ProtocolSystem/certificate.
            let unknown = crate::model_subject::ProtocolSubject {
                model: crate::model_subject::ModelSubject {
                    simulation: source_subject.model.simulation.clone(),
                    proof_bounds: source_subject.model.proof_bounds.clone(),
                },
                protocol: "Undeclared".to_owned(),
                over: source_subject.over.clone(),
                roles: source_subject.roles.clone(),
                capacities: source_subject.capacities.clone(),
                memory: source_subject.memory.clone(),
            };
            let max_live_instances = source.max_live_instances;
            let session = source.model.native_protocol_session_policy();
            let request = Cancel::new();
            let _polls = request.count_charges();
            let mut scalar_limits = super::super::super::source_tests::LIMITS;
            scalar_limits.work_units = 0;
            let grant = DiagnosticGrant {
                retained_bytes: 0,
                scalar_limits,
                max_candidates: 0,
            };
            let owner = grant.budget(&request);
            owner.cancel(CancelCause::Requested);
            let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
            let mut output_calls = 0;
            ProtocolSystem::new_with_preparation_recovery(
                source.model,
                &unknown,
                Sc,
                None,
                |result, recovered| {
                    assert!(
                        matches!(&result, Err(ProtocolRefusal::UnknownProtocol { protocol }) if protocol == "Undeclared")
                    );
                    let preparation = recovered.expect("original rejected constructor's model");
                    assert!(preparation.execution.is_none());
                    let (stream, output) = diagnostics.produce_preparation_with_output(
                    preparation, max_live_instances,
                    IdentityLimits { input_bytes: filament_semantic_value::identity_limits::DEFAULT_IDENTITY_INPUT_BYTES },
                    session, |_, _, _| Ok(()), |_| { output_calls += 1; Ok(()) },
                );
                    assert!(
                        !stream.is_complete(),
                        "unavailable native Program never establishes empty H"
                    );
                    assert!(matches!(stream.native_evaluation(), Some(DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::ContextUnavailable(fsl_foundation::budget::DiagnosticContextUnavailable::RequiredProducerContextUnavailable),
                    location: None, locus: None,
                })));
                    assert!(stream.warnings().is_empty());
                    assert!(stream.point().is_none());
                    assert!(!stream.has_later_preparation_stop());
                    assert!(output.is_none());
                    assert!(
                        matches!(result, Err(ProtocolRefusal::UnknownProtocol { protocol }) if protocol == "Undeclared")
                    );
                },
            );
            assert_eq!(output_calls, 0);
            assert_eq!(owner.usage().retained_bytes, 0);
            assert_eq!(owner.usage().work_units, 0);
            assert_eq!(request.charges(), 0);
            assert_eq!(request.tripped(), None);
        },
    );
}
