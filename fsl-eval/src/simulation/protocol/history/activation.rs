// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual AE-1/AE-2 starts in the same concurrent native configuration.

use ix_trace_rs::implements;

use super::driver::{self, Configuration, Stop, Trace};
use super::native::Native;
use super::producer::Producers;
use super::start::{self, Roots};
use crate::simulation::model::CandidateCount;
use crate::simulation::protocol::identity::ThreadPath;

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn free_ordinal(
    configuration: &Configuration,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<u64, Stop> {
    crate::simulation::protocol::roles::free_instance_ordinal_using(|candidate| {
        driver::work(owner, configuration.lifecycle.len().saturating_add(1))?;
        Ok::<_, Stop>(configuration.lifecycle.contains_key(&candidate))
    })
}

/// Original activation guard is still evaluated at the actual live bound;
/// captures/new root are built only for an expanded native activation step.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn extend(
    native: &Native<'_, '_, '_>,
    configuration: &Configuration,
    inputs: &[Roots],
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
    mut visit: impl FnMut(Configuration) -> Result<(), Stop>,
) -> Result<bool, Stop> {
    if native.program.activation.is_none() {
        return Ok(false);
    }
    driver::work(native.owner, 1)?;
    let at_bound = crate::simulation::protocol::roles::live_instance_bound_reached(
        configuration.lifecycle.len(),
        native.max_live_instances,
    );
    let ordinal = free_ordinal(configuration, native.owner)?;
    let mut extended = false;
    for input in inputs {
        driver::work(native.owner, 1)?;
        if at_bound {
            // SAME original AE-4 policy: enabled activation stays unexpanded.
            // This is not an unexplored payload/dependency or a private cap.
            start::enabled(native, *input, producers, candidates)?;
            continue;
        }
        let Some(started) = start::program(native, *input, producers, candidates)? else {
            continue;
        };
        candidates
            .charge(&mut super::admission::diagnostic_context(native.owner))
            .map_err(super::native::Stop::Expansion)?;
        let mut next = configuration.copy(native.owner)?;
        let thread = started.append_to(
            &mut next,
            ThreadPath::root(ordinal),
            native.program,
            native.owner,
        )?;
        super::roles::normalize_scoped(native, &mut next)?;
        driver::append_trace(&mut next.trace, Trace::Activation { thread }, native.owner)?;
        visit(next)?;
        extended = true;
    }
    Ok(extended)
}

#[cfg(test)]
mod tests {
    use super::super::admission::ProjectionStop;
    use super::super::bindings::Binding;
    use super::super::producer::Site;
    use super::super::source_tests::LIMITS;
    use super::*;
    use crate::simulation::model::{ModelEvaluator, ModelSystem};
    use crate::simulation::protocol::program::Program;
    use crate::simulation::protocol::Capacities;
    use crate::simulation::sampled::world::{Model, World};
    use filament_exact::{Cancel, EffectiveId, OriginalDeclarationKey, Value, ValueType};
    use fsl_foundation::budget::{DiagnosticBudget, DiagnosticUsage};
    use fsl_semantics::model::object_environment::{ObjectEnvironment, ReferenceOrigins};
    use ix_trace_rs::trace;

    fn with_program<T>(
        run: impl FnOnce(&ModelSystem<'_>, &Program<'_>, &fsl_package_base::CheckedPackage) -> T,
    ) -> T {
        let world = World::with_profiles(
            &Model {
                package: "test/history-joint-start",
                object: "Cell",
                population: "cells",
                key: "c",
                integers: Vec::new(),
                fields: Vec::new(),
                operations: Vec::new(),
                body: r#"
protocol Concurrent using p over (c: M::Cell) on each (opened: Boolean) {
  capture saved: Boolean = opened;
  role R on M::Cell;
  run sequence Main { event Observed by R as (reported: Boolean) { reported }; }
  finish End as (finished: Boolean) { true };
}
"#
                .into(),
                initial: serde_json::json!({}),
            },
            &[("p", "filament.protocol.finite-global/v1")],
        );
        let model = world.system();
        let protocol = world
            .package
            .checked()
            .protocol("Concurrent")
            .expect("checked on-each protocol");
        let capacities = Capacities::admit(protocol, &[]).expect("original native capacities");
        let program = Program::new(&model, protocol, &capacities).expect("original Program");
        assert!(program.activation.is_some());
        run(&model, &program, &world.package)
    }

    // Actual original source capture evaluation supplies the test datum.
    // This qualifies append/custody/allocator components, not start::program's
    // complete diagnostic VM cost or the full producer/stream factory.
    fn actual_start(
        model: &ModelSystem<'_>,
        program: &Program<'_>,
        package: &fsl_package_base::CheckedPackage,
        producers: &mut Producers<'_>,
        trigger: bool,
    ) -> Result<start::Started, ProjectionStop> {
        let declared = EffectiveId::new(
            None,
            OriginalDeclarationKey::new(
                "test/history-joint-start",
                "ix://test/history-joint-start/Cell",
            ),
        );
        let instances = model
            .instances(&ValueType::Reference(declared.clone()))
            .expect("original admitted input instances");
        let instance = instances.first().expect("actual input c");
        let over_value = Value::Reference(
            model
                .bound_reference(declared, instance)
                .expect("actual native reference"),
        );
        let protocol = package
            .checked()
            .protocol("Concurrent")
            .expect("original protocol");
        let body = &protocol.obligations().captures()[0].initializer();
        let bounds = crate::simulation::test_route::bounds();
        let mut ctx = crate::simulation::test_route::root(&bounds);
        let evaluation = package
            .evaluate_protocol_slot(
                body,
                vec![Some(over_value.clone()), Some(Value::Boolean(trigger))],
                &ObjectEnvironment::default(),
                &mut ctx,
            )
            .expect("original source capture runner");
        let filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(captured)) =
            evaluation.outcome
        else {
            panic!("actual Boolean capture")
        };
        let over = producers.promote(
            Site::Over,
            Some(over_value),
            ReferenceOrigins::default(),
            &[],
        )?;
        let trigger = producers.promote(
            Site::Activation,
            Some(Value::Boolean(trigger)),
            ReferenceOrigins::default(),
            &[Binding::Produced(over)],
        )?;
        let prefix = [Binding::Produced(over), Binding::Produced(trigger)];
        let epoch = producers.promote(Site::Start, None, ReferenceOrigins::default(), &prefix)?;
        let saved = producers.promote(
            Site::Capture(0),
            Some(captured),
            ReferenceOrigins::default(),
            &[
                Binding::Produced(over),
                Binding::Produced(trigger),
                Binding::Produced(epoch),
            ],
        )?;
        assert_eq!(program.captures.len(), 1);
        Ok(start::Started {
            epoch,
            roots: Roots {
                over,
                trigger: Some(trigger),
            },
            captures: vec![Binding::Produced(saved)],
        })
    }

    #[trace("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    #[test]
    fn joint_native_starts_keep_two_live_capture_contexts_and_reuse_only_freed_ordinals() {
        with_program(|model, program, package| {
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(100_000_000, LIMITS, &request);
            let mut producers = Producers::new(&owner);
            let mut configuration = Configuration::empty(&owner).expect("real empty on-each state");
            for trigger in [false, true] {
                let ordinal = free_ordinal(&configuration, &owner)
                    .unwrap_or_else(|_| panic!("original native allocator"));
                let started = actual_start(model, program, package, &mut producers, trigger)
                    .expect("real native capture data");
                started
                    .append_to(
                        &mut configuration,
                        ThreadPath::root(ordinal),
                        program,
                        &owner,
                    )
                    .unwrap_or_else(|_| panic!("append actual independent root"));
            }
            assert_eq!(
                configuration.lifecycle.keys().copied().collect::<Vec<_>>(),
                vec![0, 1]
            );
            assert_eq!(configuration.threads.len(), 2);
            assert_ne!(
                configuration.threads[0].start,
                configuration.threads[1].start
            );
            for (index, value) in [false, true].into_iter().enumerate() {
                let Binding::Produced(capture) = configuration.threads[index].captures[0] else {
                    panic!("actual native capture")
                };
                assert!(
                    matches!(producers.value(capture).expect("same original arena"), Some(Value::Boolean(actual)) if *actual == value)
                );
            }
            assert!(
                crate::simulation::protocol::roles::live_instance_bound_reached(
                    configuration.lifecycle.len(),
                    2
                )
            );
            assert!(
                !crate::simulation::protocol::roles::live_instance_bound_reached(
                    configuration.lifecycle.len(),
                    3
                )
            );
            super::super::lifecycle::finish(&mut configuration.lifecycle, 0, &owner)
                .expect("original instance removal");
            configuration.threads[0].alive = false;
            assert_eq!(
                free_ordinal(&configuration, &owner)
                    .unwrap_or_else(|_| panic!("real least-free query")),
                0
            );
            assert!(configuration.threads[1].alive);
            assert_eq!(configuration.threads[1].path.instance, 1);
            let started = actual_start(model, program, package, &mut producers, false)
                .expect("new native capture data");
            started
                .append_to(&mut configuration, ThreadPath::root(0), program, &owner)
                .unwrap_or_else(|_| panic!("actual freed ordinal reused"));
            assert_eq!(configuration.threads[2].path.instance, 0);
            assert_ne!(
                configuration.threads[2].start, configuration.threads[0].start,
                "private evidence start remains distinct from the reused native label"
            );
            assert!(configuration.threads[1].alive);
        });
    }

    #[trace("FR-226-AC-11", "FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn joint_start_append_keeps_actual_owner_zero_exact_bound_and_cancel_prefixes() {
        with_program(|model, program, package| {
            let run = |retained: u64, work: u64, cancelled: bool| {
                let request = Cancel::new();
                let mut limits = LIMITS;
                limits.work_units = work;
                let owner = DiagnosticBudget::new(retained, limits, &request);
                if cancelled {
                    owner.cancel(filament_exact::CancelCause::Requested);
                }
                let mut producers = Producers::new(&owner);
                let result = (|| -> Result<(), Stop> {
                    let mut configuration = Configuration::empty(&owner)?;
                    let ordinal = free_ordinal(&configuration, &owner)?;
                    let started = actual_start(model, program, package, &mut producers, true)?;
                    started.append_to(
                        &mut configuration,
                        ThreadPath::root(ordinal),
                        program,
                        &owner,
                    )?;
                    Ok(())
                })();
                (result, owner.usage())
            };
            let (result, measured): (_, DiagnosticUsage) = run(100_000_000, 1_000_000, false);
            assert!(result.is_ok());
            for retained in [measured.retained_bytes, measured.retained_bytes + 1] {
                assert!(run(retained, 1_000_000, false).0.is_ok());
            }
            for retained in [0, measured.retained_bytes - 1] {
                let result = run(retained, 1_000_000, false).0;
                assert!(
                    matches!(&result, Err(Stop::Projection(ProjectionStop::Owned(_))))
                        || matches!(&result, Err(Stop::Native(native)) if matches!(native.as_ref(), super::super::native::Stop::Projection(ProjectionStop::Owned(_))))
                );
            }
            for work in [measured.work_units, measured.work_units + 1] {
                assert!(run(100_000_000, work, false).0.is_ok());
            }
            assert!(run(100_000_000, 0, false).0.is_err());
            assert!(run(100_000_000, measured.work_units - 1, false).0.is_err());
            assert!(run(100_000_000, 1_000_000, true).0.is_err());
        });
    }
}
