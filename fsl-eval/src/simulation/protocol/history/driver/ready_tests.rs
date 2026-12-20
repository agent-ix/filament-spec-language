// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original Source/Bare Program children copied by the real history driver.
//! Native setup is outside this component's measured copy; this does not
//! qualify the complete diagnostic factory or native producer search.

use filament_exact::{Cancel, CancelCause, Value};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_semantics::model::object_environment::ReferenceOrigins;
use ix_trace_rs::trace;

use super::*;
use crate::simulation::protocol::history::over_domain_tests::fixture;
use crate::simulation::protocol::history::producer::{Producers, Site};
use crate::simulation::protocol::history::source_tests::LIMITS;
use crate::simulation::protocol::history::start::{Roots, Started};
use crate::simulation::protocol::identity::ThreadPath;

#[trace("FR-226-AC-13")]
#[test]
fn source_and_strict_bare_copy_admits_thread_only_after_its_actual_children() {
    fixture("Boolean", |source, bare| {
        for system in [source, bare] {
            let setup = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
            let mut producers = Producers::new(&setup);
            let value = system
                .over_values
                .nth(
                    0,
                    &crate::simulation::test_route::root(&crate::simulation::test_route::bounds()),
                )
                .expect("the stored OVER value builds under the fixture bounds")
                .expect("original stored OVER");
            assert!(matches!(value, Value::Boolean(_)));
            let over = producers
                .promote(Site::Over, Some(value), ReferenceOrigins::default(), &[])
                .expect("original native root retained by actual arena");
            let epoch = producers
                .promote(
                    Site::Start,
                    None,
                    ReferenceOrigins::default(),
                    &[Binding::Produced(over)],
                )
                .expect("original start parent");
            let original = Started {
                epoch,
                roots: Roots {
                    over,
                    trigger: None,
                },
                captures: Vec::new(),
            }
            .into_configuration(ThreadPath::root(0), &system.program, &setup)
            .unwrap_or_else(|_| panic!("actual original Program start configuration"));
            assert_eq!(original.threads.len(), 1);

            // Measure only the original capacity preflight and actual child
            // copy, not a second copy algorithm or a guessed byte tariff.
            let prefix_owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
            let empty: Vec<Thread> = capacity(original.threads.len(), &prefix_owner)
                .expect("capacity only; no initialized future thread");
            assert!(empty.is_empty());
            let child = original.threads[0]
                .copy(&prefix_owner)
                .expect("actual Thread::copy children complete");
            assert_eq!(child.path, original.threads[0].path);
            assert_eq!(child.over, over);
            let prefix = prefix_owner.usage();
            drop(child);

            let boundary = DiagnosticBudget::new(prefix.retained_bytes, LIMITS, &Cancel::new());
            let original_stop = match original.copy(&boundary) {
                Err(original @ ProjectionStop::Owned(BudgetStop::Limit(_))) => original,
                Err(other) => panic!("actual ready parent must be first refused slot: {other:?}"),
                Ok(_) => panic!("no grant for the now-ready thread slot"),
            };
            assert_eq!(boundary.usage().retained_bytes, prefix.retained_bytes);
            boundary.cancel(CancelCause::Requested);
            assert!(matches!(
                original_stop,
                ProjectionStop::Owned(BudgetStop::Limit(_))
            ));
            assert_eq!(
                original.threads[0].over, over,
                "failed copy cannot mutate input"
            );

            let full = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
            let copied = original.copy(&full).expect("actual original driver copy");
            assert_eq!(copied.threads.len(), original.threads.len());
            assert_eq!(copied.threads[0].path, original.threads[0].path);
            assert_eq!(copied.threads[0].start, epoch);
            assert_eq!(copied.threads[0].over, over);
            assert_eq!(copied.threads[0].captures, original.threads[0].captures);
            assert!(copied.threads[0]
                .control
                .same_position(&original.threads[0].control, true, &setup)
                .expect("actual unchanged native cursor"));
            let needed = full.usage().retained_bytes;
            for grant in [needed - 1, needed, needed + 1] {
                let owner = DiagnosticBudget::new(grant, LIMITS, &Cancel::new());
                let result = original.copy(&owner);
                assert_eq!(result.is_ok(), grant >= needed);
            }
            // The same real copy refuses a cancelled owner before any future
            // parent initialized slot. This is not an ordinary verdict debit.
            let owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
            owner.cancel(filament_exact::CancelCause::Requested);
            assert!(matches!(
                original.copy(&owner),
                Err(ProjectionStop::Owned(_))
            ));
            assert!(owner.usage().retained_bytes <= prefix.retained_bytes);
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn deferred_actual_source_dependency_restores_its_point_after_another_native_invocation() {
    use fsl_foundation::budget::{DiagnosticContextUnavailable, DiagnosticStop};
    use fsl_foundation::diagnostic::DiagnosticEvaluation;
    use fsl_semantics::model::object_environment::ObjectEnvironment;

    use crate::simulation::protocol::history::diagnostics::prepare_source_points;
    use crate::simulation::protocol::history::source::Source;
    use crate::simulation::protocol::history::source_tests::{with_fixture, SESSION};

    with_fixture(|source, _, _| {
        let owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
        let mut producers = Producers::new(&owner);
        let protocol = source
            .checked()
            .protocol("Frames")
            .expect("original source");
        let first_body = &protocol.obligations().captures()[2].initializer();
        let other_body = &protocol.obligations().captures()[1].initializer();
        let points = prepare_source_points(
            source.checked(),
            &[first_body, other_body],
            &owner,
            &mut producers,
        )
        .unwrap_or_else(|_| panic!("real point owner preparation"));
        let observation = ObjectEnvironment::default();
        let native = Source {
            evaluator: source,
            keys: source
                .checked()
                .protocol_node_keys("Frames")
                .expect("original native keys"),
            observation: &observation,
            session: SESSION,
            identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
            owner: &owner,
        };
        let original = native
            .evaluate_with_points(
                first_body,
                &[Binding::Unvisited, Binding::Unvisited, Binding::Unvisited],
                &mut producers,
                &points,
            )
            .expect("actual unavailable flag read");
        assert!(matches!(
            &original,
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::ContextUnavailable(
                    DiagnosticContextUnavailable::DependencyUnvisited
                ),
                location: Some(_),
                ..
            }
        ));
        let original_index = points.selected_index().expect("genuine first read point");
        let deferred = (
            Stop::native(super::super::native::Stop::evaluation(original)),
            points.take_selection(),
        );
        let other = native
            .evaluate_with_points(other_body, &[], &mut producers, &points)
            .expect("actual later literal body");
        assert!(matches!(
            other,
            DiagnosticEvaluation::Completed {
                value: Value::Boolean(true),
                ..
            }
        ));
        let prefix = owner.usage();
        owner.cancel(CancelCause::Requested);
        let stopped = return_dependency(deferred, &owner);
        assert_eq!(
            owner.usage(),
            prefix,
            "restoration does no charge, lookup or poll"
        );
        assert_eq!(points.selected_index(), Some(original_index));
        assert!(matches!(
            stopped,
            Err(Stop::Native(native))
                if matches!(
                    native.as_ref(),
                    super::super::native::Stop::Evaluation(evaluation) if matches!(evaluation.as_ref(), DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::ContextUnavailable(
                        DiagnosticContextUnavailable::DependencyUnvisited
                    ),
                    location: Some(_),
                    ..
                })
                )
        ));
    });
}
