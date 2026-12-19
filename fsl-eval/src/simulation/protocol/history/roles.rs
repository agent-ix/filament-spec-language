// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original replicated role universes and per-native-instance lifecycle.

use ix_trace_rs::implements;

use fsl_semantics::model::object_environment::ReferenceOrigins;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::driver::{self, Configuration, Status, Stop, ThreadIndex, Trace};
use super::lifecycle::{self, RoleObjectIndex};
use super::native::{Native, Stop as NativeStop};
use super::producer::{Producers, Site};
use crate::simulation::model::CandidateCount;
use crate::simulation::protocol::identity::StepKind;
use crate::simulation::protocol::program::Lifetime;
use crate::simulation::protocol::{ProtocolRefusal, RoleStatus};

fn broken() -> ProtocolRefusal {
    ProtocolRefusal::fault("a-role-borrows-its-original-instance-and-prepared-universe")
}

/// The actual root retains C0 (over, activation and frozen protocol captures),
/// including when a compensation child has its own unrelated capture column.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn root(
    configuration: &Configuration,
    instance: u64,
    native: &Native<'_, '_, '_>,
) -> Result<ThreadIndex, Stop> {
    for (index, thread) in configuration.threads.iter().enumerate() {
        driver::work(native.owner, 1)?;
        if thread.alive && thread.path.instance == instance && thread.path.steps.is_empty() {
            return Ok(ThreadIndex(index));
        }
    }
    Err(broken().into())
}

/// Fold the ORIGINAL scope/back-edge policy into this same native lifecycle.
/// Pending guards keep their role until the real original evaluator selects
/// a continuation; no guessed guard/branch or default rest retires an actor.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn normalize_scoped(
    native: &Native<'_, '_, '_>,
    configuration: &mut Configuration,
) -> Result<(), Stop> {
    for (instance, state) in &mut configuration.lifecycle {
        for (index, role) in native.program.replicated.iter().enumerate() {
            driver::work(native.owner, 1)?;
            if !matches!(role.lifetime, Lifetime::Scope) {
                continue;
            }
            let mut reachable = false;
            for thread in &configuration.threads {
                driver::work(native.owner, 1)?;
                if !thread.alive
                    || thread.path.instance != *instance
                    || !matches!(thread.status, Status::Running)
                {
                    continue;
                }
                let rest = thread.control.scope_rest(native.program, native.owner)?;
                let Some(rest) = rest else {
                    reachable = true;
                    break;
                };
                let mut work = |units| driver::work(native.owner, units);
                if native
                    .program
                    .reaches_any_with_work(rest, &role.owns, &mut work)?
                {
                    reachable = true;
                    break;
                }
                for template in &native.program.templates {
                    driver::work(native.owner, 1)?;
                    if template.role == Some(index)
                        && native.program.reaches_any_with_work(
                            rest,
                            &[template.effect],
                            &mut work,
                        )?
                    {
                        reachable = true;
                        break;
                    }
                }
                if reachable {
                    break;
                }
            }
            if !reachable {
                for (key, registration) in &state.registrations {
                    driver::work(
                        native.owner,
                        native.program.templates.len().saturating_add(1),
                    )?;
                    if matches!(
                        registration.status,
                        crate::simulation::protocol::Status::Registered
                            | crate::simulation::protocol::Status::Activated
                    ) && native.program.template(key.template)?.role == Some(index)
                    {
                        reachable = true;
                        break;
                    }
                }
            }
            if !reachable {
                driver::work(native.owner, state.roles.len().saturating_add(1))?;
                if let std::collections::btree_map::Entry::Vacant(e) = state.roles.entry(index) {
                    // The original retire_scoped uses entry(index).or_default(),
                    // including an empty column when no actor ever spawned.
                    native.owner.retain(256).map_err(ProjectionStop::Owned)?;
                    e.insert(std::collections::BTreeMap::new());
                }
                let objects = state.roles.get_mut(&index).ok_or_else(broken)?;
                for status in objects.values_mut() {
                    driver::work(native.owner, 1)?;
                    *status = RoleStatus::Retired;
                }
            }
        }
    }
    Ok(())
}

/// All actual spawn/until-retire alternatives, in original instance/role/
/// universe order. Retired objects remain known and cannot be spawned again.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn extend(
    native: &Native<'_, '_, '_>,
    configuration: &Configuration,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
    mut visit: impl FnMut(Configuration) -> Result<(), Stop>,
) -> Result<bool, Stop> {
    if native.program.replicated.is_empty() && native.universes.is_empty() {
        return Ok(false);
    }
    driver::work(native.owner, 1)?;
    if native.universes.len() != native.program.replicated.len() {
        return Err(broken().into());
    }
    let mut extended = false;
    for (instance, state) in &configuration.lifecycle {
        let thread = root(configuration, *instance, native)?;
        for (index, role) in native.program.replicated.iter().enumerate() {
            driver::work(native.owner, state.roles.len().saturating_add(1))?;
            let universe = native.universes.get(index).ok_or_else(broken)?;
            let known = state.roles.get(&index);
            let mut live = 0usize;
            for status in known.into_iter().flat_map(|objects| objects.values()) {
                driver::work(native.owner, 1)?;
                if *status == RoleStatus::Live {
                    live = live.checked_add(1).ok_or_else(driver::overflow)?;
                }
            }
            if u64::try_from(live).is_ok_and(|live| live < role.max) {
                for (object, _) in universe.iter().enumerate() {
                    driver::work(
                        native.owner,
                        known.map_or(1, |objects| objects.len().saturating_add(1)),
                    )?;
                    if known.is_some_and(|objects| objects.contains_key(&RoleObjectIndex(object))) {
                        continue;
                    }
                    candidates
                        .charge(&mut super::admission::diagnostic_context(native.owner))
                        .map_err(NativeStop::Expansion)?;
                    let mut next = configuration.copy(native.owner)?;
                    let state = lifecycle::get_mut(&mut next.lifecycle, *instance, native.owner)?;
                    driver::work(native.owner, state.roles.len().saturating_add(1))?;
                    if let std::collections::btree_map::Entry::Vacant(e) = state.roles.entry(index)
                    {
                        native.owner.retain(256).map_err(ProjectionStop::Owned)?;
                        e.insert(std::collections::BTreeMap::new());
                    }
                    let objects = state.roles.get_mut(&index).ok_or_else(broken)?;
                    driver::work(native.owner, objects.len().saturating_add(1))?;
                    native.owner.retain(256).map_err(ProjectionStop::Owned)?;
                    objects.insert(RoleObjectIndex(object), RoleStatus::Live);
                    normalize_scoped(native, &mut next)?;
                    next.queue_context = None;
                    driver::append_trace(
                        &mut next.trace,
                        Trace::Role {
                            thread,
                            role: index,
                            object: RoleObjectIndex(object),
                            kind: StepKind::Spawn,
                        },
                        native.owner,
                    )?;
                    visit(next)?;
                    extended = true;
                }
            }
            let predicate = match &role.lifetime {
                Lifetime::Until(predicate) => predicate,
                Lifetime::Workflow | Lifetime::Scope => continue,
            };
            for (object, status) in known.into_iter().flat_map(|objects| objects.iter()) {
                driver::work(native.owner, 1)?;
                if *status != RoleStatus::Live {
                    continue;
                }
                let reference = universe.get(object.0).ok_or_else(broken)?;
                let original = configuration.threads.get(thread.0).ok_or_else(broken)?;
                let mut frame = driver::capacity(
                    2usize
                        .checked_add(usize::from(original.trigger.is_some()))
                        .and_then(|n| n.checked_add(original.captures.len()))
                        .ok_or_else(driver::overflow)?,
                    native.owner,
                )?;
                driver::push_ready(
                    &mut frame,
                    Binding::Produced(original.over),
                    16,
                    native.owner,
                )?;
                if let Some(trigger) = original.trigger {
                    driver::push_ready(&mut frame, trigger, 16, native.owner)?;
                }
                for capture in &original.captures {
                    driver::push_ready(&mut frame, *capture, 16, native.owner)?;
                }
                // ORIGINAL role_steps supplies Value::Reference(object) with
                // no P origin column. Preserve that real absence; membership
                // of this universe is not authority to manufacture P.
                let selected = producers.promote_reference(
                    Site::RoleObject {
                        role: index,
                        object: object.0,
                    },
                    reference,
                    ReferenceOrigins::default(),
                    &frame,
                )?;
                driver::push_ready(&mut frame, Binding::Produced(selected), 16, native.owner)?;
                if !native.stage_boolean(predicate, &frame, producers)? {
                    continue;
                }
                candidates
                    .charge(&mut super::admission::diagnostic_context(native.owner))
                    .map_err(NativeStop::Expansion)?;
                let mut next = configuration.copy(native.owner)?;
                let state = lifecycle::get_mut(&mut next.lifecycle, *instance, native.owner)?;
                driver::work(native.owner, state.roles.len().saturating_add(1))?;
                let objects = state.roles.get_mut(&index).ok_or_else(broken)?;
                driver::work(native.owner, objects.len().saturating_add(1))?;
                *objects.get_mut(object).ok_or_else(broken)? = RoleStatus::Retired;
                normalize_scoped(native, &mut next)?;
                next.queue_context = None;
                driver::append_trace(
                    &mut next.trace,
                    Trace::Role {
                        thread,
                        role: index,
                        object: *object,
                        kind: StepKind::Retire,
                    },
                    native.owner,
                )?;
                visit(next)?;
                extended = true;
            }
        }
    }
    Ok(extended)
}

/// The actor is an index into the ORIGINAL immutable prepared role column,
/// not an emitted identity. Its actual role name/reference remain authoritative.
pub(super) type Actor = (usize, RoleObjectIndex);

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn actors(
    native: &Native<'_, '_, '_>,
    configuration: &Configuration,
    thread: ThreadIndex,
    node: filament_checked::model::protocol::ProtocolNodeId,
) -> Result<Option<(usize, Vec<RoleObjectIndex>)>, NativeStop> {
    driver::work(native.owner, native.program.acting.len().saturating_add(1))?;
    actors_for_role(
        native,
        configuration,
        thread,
        native.program.acting.get(&node).copied(),
    )
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn actors_for_role(
    native: &Native<'_, '_, '_>,
    configuration: &Configuration,
    thread: ThreadIndex,
    role: Option<usize>,
) -> Result<Option<(usize, Vec<RoleObjectIndex>)>, NativeStop> {
    let Some(role) = role else { return Ok(None) };
    native.program.replicated.get(role).ok_or_else(broken)?;
    native.universes.get(role).ok_or_else(broken)?;
    let thread = configuration.threads.get(thread.0).ok_or_else(broken)?;
    let state = lifecycle::get(&configuration.lifecycle, thread.path.instance, native.owner)?;
    driver::work(native.owner, state.roles.len().saturating_add(1))?;
    let known = state.roles.get(&role);
    let mut live = driver::capacity(known.map_or(0, |objects| objects.len()), native.owner)?;
    for (object, status) in known.into_iter().flat_map(|objects| objects.iter()) {
        driver::work(native.owner, 1)?;
        if *status == RoleStatus::Live {
            native
                .universes
                .get(role)
                .and_then(|objects| objects.get(object.0))
                .ok_or_else(broken)?;
            driver::push_ready(&mut live, *object, 8, native.owner)?;
        }
    }
    Ok(Some((role, live)))
}

/// SAME RR-2 rule: enumerate the underlying native step ONCE, then give
/// every resulting alternative to every actual live actor in native order.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn by_owner(
    generated: driver::Produced,
    actors: Option<(usize, Vec<RoleObjectIndex>)>,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<driver::Produced, NativeStop> {
    let Some((role, actors)) = actors else {
        return Ok(generated);
    };
    let driver::Produced::Alternatives(alternatives) = generated else {
        return Ok(generated);
    };
    let count = alternatives
        .len()
        .checked_mul(actors.len())
        .ok_or_else(driver::overflow)?;
    let mut selected = driver::capacity(count, owner)?;
    for alternative in alternatives {
        for object in &actors {
            let mut production = alternative.copy(owner)?;
            production.actor = Some((role, *object));
            driver::push_ready(&mut selected, production, 256, owner)?;
        }
    }
    Ok(driver::Produced::Alternatives(selected))
}

/// The original compensation owner filters ONLY CAttempt/CFail/CTimeout;
/// end/expiry/block/recovery transitions stay available without a live actor.
/// Native compensation enumeration has already run once, as on by_owner(Some).
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn compensation_by_owner(
    alternatives: Vec<Configuration>,
    actors: Option<(usize, Vec<RoleObjectIndex>)>,
    thread: ThreadIndex,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<Vec<Configuration>, Stop> {
    let Some((role, actors)) = actors else {
        return Ok(alternatives);
    };
    let maximum = alternatives
        .len()
        .checked_mul(actors.len().max(1))
        .ok_or_else(driver::overflow)?;
    let mut selected = driver::capacity(maximum, owner)?;
    for alternative in alternatives {
        driver::work(owner, 1)?;
        let Some(Trace::Compensation {
            thread: actual,
            kind,
            ..
        }) = alternative.trace.last()
        else {
            return Err(broken().into());
        };
        if actual.0 != thread.0 {
            return Err(broken().into());
        }
        if !matches!(
            kind,
            StepKind::CAttempt | StepKind::CFail | StepKind::CTimeout
        ) {
            driver::push_ready(&mut selected, alternative, 256, owner)?;
            continue;
        }
        for object in &actors {
            let mut copy = alternative.copy(owner)?;
            let Some(Trace::Compensation { actor, .. }) = copy.trace.last_mut() else {
                return Err(broken().into());
            };
            *actor = Some((role, *object));
            driver::push_ready(&mut selected, copy, 256, owner)?;
        }
    }
    Ok(selected)
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Cancel, Value};
    use fsl_foundation::budget::DiagnosticBudget;
    use ix_trace_rs::trace;

    use super::super::driver::{Produced, Production, Progress, QueueUpdate};
    use super::super::native::{Effect, EffectData, Kind};
    use super::super::source_tests::LIMITS;
    use crate::simulation::footprint::Footprint;

    fn actual_alternative(
        owner: &DiagnosticBudget,
        producers: &mut Producers<'_>,
    ) -> Result<Production, ProjectionStop> {
        let producer = producers.promote(
            Site::Over,
            Some(Value::Boolean(true)),
            ReferenceOrigins::default(),
            &[],
        )?;
        Ok(Production {
            actor: None,
            producer: Some(producer),
            effect: Effect::new(
                EffectData {
                    footprint: Footprint::default(),
                    kind: Kind::Reader,
                },
                owner,
            )?,
            queue: QueueUpdate::None,
            progress: Progress::Complete,
        })
    }

    // Component evidence for the original by_owner rule. The full Native
    // spawn/until/source-and-package execution controls remain separate.
    #[trace("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    #[test]
    fn owned_alternatives_keep_original_producer_and_actor_order_without_reevaluation() {
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(10_000_000, LIMITS, &cancel);
        let mut producers = Producers::new(&owner);
        let production = actual_alternative(&owner, &mut producers).expect("same original owner");
        let original = production.producer;
        let effect = production.effect.data() as *const EffectData;
        let produced = by_owner(
            Produced::Alternatives(vec![production]),
            Some((2, vec![RoleObjectIndex(1), RoleObjectIndex(3)])),
            &owner,
        )
        .unwrap_or_else(|_| panic!("same native owner rule"));
        let Produced::Alternatives(alternatives) = produced else {
            panic!("original alternatives")
        };
        assert_eq!(alternatives.len(), 2);
        assert_eq!(alternatives[0].actor, Some((2, RoleObjectIndex(1))));
        assert_eq!(alternatives[1].actor, Some((2, RoleObjectIndex(3))));
        for alternative in alternatives {
            assert_eq!(alternative.producer, original);
            assert!(std::ptr::eq(alternative.effect.data(), effect));
            assert!(matches!(alternative.queue, QueueUpdate::None));
            assert!(matches!(alternative.progress, Progress::Complete));
        }
        assert!(producers
            .value(original.expect("actual root"))
            .expect("same arena")
            .is_some());
        assert!(matches!(
            by_owner(Produced::Deferred, Some((2, Vec::new())), &owner),
            Ok(Produced::Deferred)
        ));
        assert!(matches!(
            by_owner(Produced::Rejected, Some((2, Vec::new())), &owner),
            Ok(Produced::Rejected)
        ));
    }

    #[trace("FR-226-AC-11", "FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn owned_alternative_copy_preserves_real_retained_work_and_cancel_denials() {
        fn attempt(
            retained: u64,
            work: u64,
            cancel: bool,
        ) -> Result<fsl_foundation::budget::DiagnosticUsage, NativeStop> {
            let request = Cancel::new();
            let mut limits = LIMITS;
            limits.work_units = work;
            let owner = DiagnosticBudget::new(retained, limits, &request);
            let mut producers = Producers::new(&owner);
            if cancel {
                owner.cancel(filament_exact::CancelCause::Requested);
            }
            let production = actual_alternative(&owner, &mut producers)?;
            by_owner(
                Produced::Alternatives(vec![production]),
                Some((0, vec![RoleObjectIndex(0)])),
                &owner,
            )?;
            Ok(owner.usage())
        }
        let measured = attempt(10_000_000, 1_000_000, false)
            .unwrap_or_else(|_| panic!("actual copy measurements"));
        let exact = measured.retained_bytes;
        assert!(exact > 0);
        for retained in [exact, exact + 1] {
            assert!(attempt(retained, 1_000_000, false).is_ok());
        }
        for retained in [0, exact - 1] {
            assert!(matches!(
                attempt(retained, 1_000_000, false),
                Err(NativeStop::Projection(ProjectionStop::Owned(_)))
            ));
        }
        for work in [measured.work_units, measured.work_units + 1] {
            assert!(attempt(10_000_000, work, false).is_ok());
        }
        assert!(matches!(
            attempt(10_000_000, measured.work_units - 1, false),
            Err(NativeStop::Projection(ProjectionStop::Owned(_)))
        ));
        assert!(matches!(
            attempt(10_000_000, 0, false),
            Err(NativeStop::Projection(ProjectionStop::Owned(_)))
        ));
        assert!(matches!(
            attempt(10_000_000, 1_000_000, true),
            Err(NativeStop::Projection(ProjectionStop::Owned(_)))
        ));
    }

    #[trace("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    #[test]
    fn original_checked_program_scope_query_keeps_native_result_and_callback_error() {
        use crate::simulation::protocol::program::{Program, Rest};
        use crate::simulation::protocol::Capacities;
        use crate::simulation::sampled::world::{Model, World};
        let world = World::with_profiles(
            &Model {
                package: "test/history-role-scope",
                object: "Cell",
                population: "cells",
                key: "c",
                integers: Vec::new(),
                fields: Vec::new(),
                operations: Vec::new(),
                body: r#"
protocol Scoped using p over (c: M::Cell) on origin {
  role R on M::Cell;
  run sequence Main {
    event Recorded by R as (recorded: Boolean) { recorded };
  }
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
            .protocol("Scoped")
            .expect("actual checked protocol");
        let capacities = Capacities::admit(protocol, &[]).expect("original capacities");
        let program = Program::new(&model, protocol, &capacities).expect("original lowering");
        for rest in [Rest::Node(program.root), Rest::Finish, Rest::End] {
            let mut calls = 0usize;
            let actual = program
                .reaches_any_with_work(rest, &[program.root], &mut |units| {
                    calls += units;
                    Ok::<_, u8>(())
                })
                .expect("same original owner policy");
            assert_eq!(actual, program.reaches_any(rest, &[program.root]));
            assert!(calls > 0);
            assert_eq!(
                program.reaches_any_with_work(rest, &[program.root], &mut |_| Err(17u8)),
                Err(17)
            );
        }
    }
}
