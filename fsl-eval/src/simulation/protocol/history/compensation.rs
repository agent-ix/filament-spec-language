// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual native compensation alternatives over the same fixed observation.

use fsl_foundation::budget::DiagnosticBudget;
use ix_trace_rs::implements;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::driver::{self, Configuration, Status as ThreadStatus, ThreadIndex, Trace};
use super::native::{Effect, EffectData, Kind, Native, Stop};
use super::producer::{ProducerIndex, Producers, Site};
use crate::simulation::model::{CandidateCount, OperationRef};
use crate::simulation::protocol::compensation::ENVIRONMENT_OUTCOMES;
use crate::simulation::protocol::identity::StepKind;
use crate::simulation::protocol::program::Template;
use crate::simulation::protocol::{AttemptFact, ProtocolRefusal, Status};
use crate::simulation::Footprint;

/// A compensation dispatch can have zero or many successful post-states.
/// Its environment alternatives read the union of the admitted calls and
/// never write a model field.
#[derive(Default)]
struct Dispatches(Option<Footprint>);

impl Dispatches {
    #[implements("FR-893-AC-6")]
    fn admit(
        &mut self,
        mut call: Footprint,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        if let Some(previous) = &mut self.0 {
            driver::work(owner)?;
            driver::work(owner)?;
            previous.reads.append(&mut call.reads);
            previous.enabling.append(&mut call.enabling);
        } else {
            self.0 = Some(call);
        }
        Ok(())
    }

    #[implements("FR-893-AC-6")]
    fn reader(self, owner: &DiagnosticBudget) -> Result<Option<Effect>, ProjectionStop> {
        self.0
            .map(|footprint| {
                Effect::new(
                    EffectData {
                        footprint,
                        kind: Kind::Reader,
                    },
                    owner,
                )
            })
            .transpose()
    }
}

#[implements("FR-893-AC-6")]
fn outcomes<'a>(
    reader: Option<&'a Effect>,
    successes: &'a [Effect],
) -> impl Iterator<Item = (StepKind, &'static str, &'a Effect)> {
    reader
        .into_iter()
        .flat_map(|effect| ENVIRONMENT_OUTCOMES.map(|(kind, label)| (kind, label, effect)))
        .chain(
            successes
                .iter()
                .map(|effect| (StepKind::CAttempt, "successful", effect)),
        )
}

/// ST-18 always offers the original expiration. At a retry, ST-12's
/// independently evaluated recovery alternatives coexist with actual attempts.
/// Operation failures remain native stops, never empty applications.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
#[implements("FR-893-AC-6")]
pub(super) fn extend(
    native: &Native<'_, '_, '_>,
    configuration: &Configuration,
    thread: ThreadIndex,
    selected: (usize, bool),
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<Vec<Configuration>, driver::Stop> {
    let instance = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-has-its-runtime-thread"))?
        .path
        .instance;
    let lifecycle = super::lifecycle::get(&configuration.lifecycle, instance, native.owner)?;

    let (index, retry) = selected;
    let template = native.program.template(index)?;
    let current = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-has-its-runtime-thread"))?;
    admit_lookups(configuration, thread, native)?;
    let compensating = lifecycle
        .compensating
        .get(&current.path)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-thread-has-its-registration"))?;
    let registration = lifecycle
        .registrations
        .get(&compensating.registration)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-thread-has-its-registration"))?;
    let mut alternatives = driver::reserve(0, 256, native.owner)?;
    finish(
        native,
        configuration,
        thread,
        (Status::TimedOut, StepKind::CExpire, None),
        &mut alternatives,
        candidates,
    )?;
    let mut parents = driver::reserve(
        current
            .captures
            .len()
            .checked_add(registration.captures.len())
            .and_then(|n| n.checked_add(2))
            .ok_or_else(driver::overflow)?,
        16,
        native.owner,
    )?;
    parents.extend_from_slice(&current.captures);
    parents.extend_from_slice(&registration.captures);
    parents.push(Binding::Produced(current.over));
    parents.push(Binding::Produced(current.start));
    if retry {
        let recoveries = if template.reads_recovery {
            records(
                native,
                &template.recovery_type,
                Site::RecoveryRecord { template: index },
                &parents,
                producers,
                candidates,
            )?
        } else {
            let mut one = driver::reserve(1, 16, native.owner)?;
            // This is the original genuine absent recovery binder, not an
            // unexplored producer. An unread binder stays lazily unused.
            one.push(Binding::Rejected);
            one
        };
        for recovery in recoveries {
            let mut frame = driver::reserve(
                current
                    .captures
                    .len()
                    .checked_add(registration.captures.len())
                    .and_then(|n| n.checked_add(2))
                    .ok_or_else(driver::overflow)?,
                16,
                native.owner,
            )?;
            frame.push(recovery);
            frame.extend_from_slice(&current.captures);
            frame.extend_from_slice(&registration.captures);
            frame.push(Binding::Produced(current.over));
            let recovered =
                super::fold::holds(native, &template.recover, &frame, producers, candidates)?;
            finish(
                native,
                configuration,
                thread,
                (
                    if recovered {
                        Status::Recovered
                    } else {
                        Status::Unrecovered
                    },
                    StepKind::CEnd,
                    match recovery {
                        Binding::Produced(record) => Some(record),
                        _ => None,
                    },
                ),
                &mut alternatives,
                candidates,
            )?;
        }
    }
    driver::work(native.owner)?;
    if compensating.count >= template.attempts || lifecycle.template_closed(template) {
        return Ok(alternatives);
    }
    let earlier = if retry && template.keeps_attempt {
        compensating
            .attempt
            .ok_or_else(|| ProtocolRefusal::fault("a-retry-thread-holds-its-attempt-record"))?
    } else {
        Binding::Rejected
    };
    if retry {
        super::witness::reserve_one(&mut parents, native.owner, 16)?;
        parents.push(earlier);
    }
    let generated = records(
        native,
        &template.attempt_type,
        Site::CompensationRecord { template: index },
        &parents,
        producers,
        candidates,
    )?;
    let mut admitted = driver::reserve(0, 8, native.owner)?;
    for record in generated {
        if retry {
            let mut frame = driver::reserve(
                current
                    .captures
                    .len()
                    .checked_add(registration.captures.len())
                    .and_then(|n| n.checked_add(3))
                    .ok_or_else(driver::overflow)?,
                16,
                native.owner,
            )?;
            frame.push(earlier);
            frame.push(record);
            frame.extend_from_slice(&current.captures);
            frame.extend_from_slice(&registration.captures);
            frame.push(Binding::Produced(current.over));
            if !super::fold::holds(native, &template.retry, &frame, producers, candidates)? {
                continue;
            }
        }
        let Binding::Produced(record) = record else {
            return Err(ProtocolRefusal::fault("an-attempt-record-is-bound").into());
        };
        super::witness::reserve_one(&mut admitted, native.owner, 8)?;
        admitted.push(record);
    }
    // The original operation walker selects EVERY clause for compensation.
    let operation = OperationRef {
        declaring: producers.copy_effective(&template.declaring)?,
        receiver: producers.copy_effective(&template.declaring)?,
        name: &template.operation,
    };
    let mut dispatches = Dispatches::default();
    let mut successes = driver::reserve(0, 8, native.owner)?;
    super::operation::visit_applications(
        native,
        &operation,
        &|_| true,
        producers,
        candidates,
        |receiver, arguments, producers| {
            let footprint = native.model.dispatch_footprint(|preconditions| {
                native.operation_footprint_selecting(
                    &operation,
                    receiver,
                    arguments,
                    Some(preconditions),
                    producers,
                )
            })?;
            dispatches.admit(footprint, native.owner)?;
            Ok(())
        },
        |outcome, producers| {
            let footprint = native.operation_footprint_selecting(
                &operation,
                outcome.receiver,
                outcome.arguments,
                None,
                producers,
            )?;
            let unchanged = native.unchanged_cells(&footprint, &outcome, producers)?;
            let successful = Effect::new(
                EffectData {
                    footprint,
                    kind: Kind::Attempt {
                        transition: native.copy_transition(outcome.transition)?,
                        ordering: None,
                        unchanged,
                    },
                },
                native.owner,
            )?;
            super::witness::reserve_one(
                &mut successes,
                native.owner,
                u64::try_from(core::mem::size_of::<Effect>()).map_err(|_| driver::overflow())?,
            )?;
            successes.push(successful);
            Ok(())
        },
    )?;
    // The original visitor released its unique candidate-counter loan. Each
    // actual successor extension now charges that SAME expansion counter.
    let reader = dispatches.reader(native.owner)?;
    for (kind, outcome, effect) in outcomes(reader.as_ref(), &successes) {
        for record in &admitted {
            candidates
                .charge(&mut super::admission::diagnostic_context(native.owner))
                .map_err(Stop::Expansion)?;
            let mut next = configuration.copy(native.owner)?;
            admit_attempt(&mut next, thread, template, native)?;
            admit_lookups(&next, thread, native)?;
            let path = &next.threads[thread.0].path;
            super::lifecycle::get_mut(&mut next.lifecycle, instance, native.owner)?
                .record_compensation_attempt(
                    path,
                    template,
                    || Binding::Produced(*record),
                    || *record,
                    outcome,
                );
            next.threads[thread.0].control.retry_compensation(index);
            native.observe_summary(&mut next, thread, effect)?;
            trace(
                native,
                &mut next,
                thread,
                Some(*record),
                kind,
                Some(effect.copy(native.owner)?),
            )?;
            super::topology::normalize(&mut next, native.program, native.owner)?;
            super::witness::reserve_one(&mut alternatives, native.owner, 256)?;
            alternatives.push(next);
        }
    }
    Ok(alternatives)
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn records(
    native: &Native<'_, '_, '_>,
    value_type: &filament_exact::ValueType,
    site: Site,
    parents: &[Binding],
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<Vec<Binding>, Stop> {
    let mut records = driver::reserve(0, 16, native.owner)?;
    super::range::visit(
        native,
        value_type,
        producers,
        candidates,
        |value, origins, producers, _counter| {
            let record = producers.promote_choice(site, value, origins, parents)?;
            super::witness::reserve_one(&mut records, native.owner, 16 + 8)?;
            records.push(Binding::Produced(record));
            Ok(())
        },
    )?;
    Ok(records)
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn admit_lookups(
    configuration: &Configuration,
    thread: ThreadIndex,
    native: &Native<'_, '_, '_>,
) -> Result<(), Stop> {
    let instance = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-has-its-runtime-thread"))?
        .path
        .instance;
    let lifecycle = super::lifecycle::get(&configuration.lifecycle, instance, native.owner)?;

    let path = &configuration.threads[thread.0].path;
    for candidate in lifecycle.compensating.keys() {
        super::lifecycle::path_comparison(candidate, path, native.owner)?;
        super::lifecycle::path_comparison(candidate, path, native.owner)?;
    }
    let key = &lifecycle
        .compensating
        .get(path)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-thread-has-its-registration"))?
        .registration;
    // Native lookup uses the actual FORWARD thread in the registration key.
    for candidate in lifecycle.registrations.keys() {
        driver::work(native.owner)?;
        super::lifecycle::path_comparison(&candidate.thread, &key.thread, native.owner)?;
    }
    Ok(())
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn admit_attempt(
    configuration: &mut Configuration,
    thread: ThreadIndex,
    template: &Template<'_>,
    native: &Native<'_, '_, '_>,
) -> Result<(), Stop> {
    let instance = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-has-its-runtime-thread"))?
        .path
        .instance;
    admit_lookups(configuration, thread, native)?;
    let lifecycle =
        super::lifecycle::get_mut(&mut configuration.lifecycle, instance, native.owner)?;
    let path = &configuration.threads[thread.0].path;
    let compensating = lifecycle
        .compensating
        .get(path)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-thread-has-its-registration"))?;
    let count = compensating.count.saturating_add(1);
    let registration = lifecycle
        .registrations
        .get_mut(&compensating.registration)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-thread-has-its-registration"))?;
    super::witness::reserve_one(
        &mut registration.attempts,
        native.owner,
        u64::try_from(core::mem::size_of::<AttemptFact<ProducerIndex>>())
            .map_err(|_| driver::overflow())?,
    )?;
    native
        .owner
        .retain(
            8 + if template.keeps_attempt && count < template.attempts {
                8
            } else {
                0
            },
        )
        .map_err(super::admission::ProjectionStop::Owned)?;
    Ok(())
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn finish(
    native: &Native<'_, '_, '_>,
    configuration: &Configuration,
    thread: ThreadIndex,
    outcome: (Status, StepKind, Option<ProducerIndex>),
    alternatives: &mut Vec<Configuration>,
    candidates: &mut CandidateCount,
) -> Result<(), driver::Stop> {
    let (status, kind, record) = outcome;
    candidates
        .charge(&mut super::admission::diagnostic_context(native.owner))
        .map_err(Stop::Expansion)?;
    let mut next = configuration.copy(native.owner)?;
    admit_lookups(&next, thread, native)?;
    trace(native, &mut next, thread, record, kind, None)?;
    let current = &mut next.threads[thread.0];
    super::lifecycle::get_mut(&mut next.lifecycle, current.path.instance, native.owner)?
        .end_compensation(&current.path, status)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-thread-has-its-registration"))?;
    current.alive = false;
    current.status = ThreadStatus::Complete;
    super::topology::normalize(&mut next, native.program, native.owner)?;
    super::witness::reserve_one(alternatives, native.owner, 256)?;
    alternatives.push(next);
    Ok(())
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn trace(
    native: &Native<'_, '_, '_>,
    configuration: &mut Configuration,
    thread: ThreadIndex,
    record: Option<ProducerIndex>,
    kind: StepKind,
    effect: Option<Effect>,
) -> Result<(), Stop> {
    let instance = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-has-its-runtime-thread"))?
        .path
        .instance;
    let lifecycle = super::lifecycle::get(&configuration.lifecycle, instance, native.owner)?;

    admit_lookups(configuration, thread, native)?;
    let held = lifecycle
        .compensating
        .get(&configuration.threads[thread.0].path)
        .ok_or_else(|| ProtocolRefusal::fault("a-compensation-thread-has-its-registration"))?;
    let registration = super::lifecycle::copy_registered(&held.registration, native.owner)?;
    if record.is_some() {
        native
            .owner
            .retain(8)
            .map_err(super::admission::ProjectionStop::Owned)?;
    }
    driver::append_trace(
        &mut configuration.trace,
        Trace::Compensation {
            thread,
            actor: None,
            registration,
            record,
            kind,
            effect,
        },
        native.owner,
    )?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::protocol::compensation::{record_folds, RecordFold};
    use crate::simulation::protocol::identity::ThreadPath;
    use crate::simulation::protocol::program::Program;
    use crate::simulation::protocol::{Capacities, Compensating, Registered, Registration};
    use crate::simulation::sampled::world::{Model, Operation, World};
    use filament_exact::{Cancel, Value, ValueType};
    use fsl_foundation::budget::DiagnosticBudget;
    use fsl_semantics::model::object_environment::ReferenceOrigins;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn world() -> World {
        World::with_profiles(
            &Model {
                package: "test/history-compensation",
                object: "Cell",
                population: "cells",
                key: "c",
                integers: vec![("Bit", 0, 1)],
                fields: vec![("v", "ix://test/history-compensation/Bit".into())],
                operations: vec![Operation {
                    name: "set",
                    parameters: vec![("n", "ix://test/history-compensation/Bit".into())],
                    modifies: vec!["v"],
                }],
                body: r#"
record AttemptValue { ok: Boolean; }
post Put using v on M::Cell::set { self.v = n }
protocol Undoable using p over (c: M::Cell) on origin {
  role R on M::Cell;
  compensate Undo for Main::Applied as (forward: Boolean)
      by R on M::Cell::set using t clock "undo-clock" {
    capture saved: Boolean = forward;
    activate first (trigger: Boolean) when { trigger and saved } {
      capture flagged: Boolean = saved;
    }
    within [0,10]; attempts 2 of AttemptValue;
    retry (earlier: AttemptValue, later: AttemptValue) { earlier.ok = later.ok };
    commit Main::Triggered;
    recover (recovered: Boolean) { recovered = saved and flagged };
  }
  run sequence Main {
    attempt Tried by R on M::Cell::set contracts [] as (tried: Boolean) { true };
    effect Applied of Main::Tried as (applied: Boolean) { applied };
    commit Triggered by R as (confirmed: Boolean) { confirmed };
  }
  finish End as (finished: Boolean) { true };
}
"#
                .into(),
                initial: json!({"v": {"integer": "0"}}),
            },
            &[
                ("p", "filament.protocol.finite-global/v1"),
                ("t", "filament.temporal.event-position.false-extension/v1"),
            ],
        )
    }

    /// Native source admission and Program lowering are real; this tests the
    /// shared FO-1 owner recipe, not complete H execution or a warning oracle.
    #[trace("FR-226-AC-9", "FR-226-AC-11")]
    #[test]
    fn original_record_fold_activates_before_registering_and_false_stops_the_fold() {
        let world = world();
        let model = world.system();
        let protocol = world
            .package
            .checked()
            .protocol("Undoable")
            .expect("checked protocol");
        let capacities = Capacities::admit(protocol, &[]).expect("native capacities");
        let program = Program::new(
            &model,
            protocol,
            &capacities,
            &crate::simulation::test_route::root(&crate::simulation::test_route::bounds()),
        )
        .expect("native program");
        let [template] = program.templates.as_slice() else {
            panic!("authored template");
        };
        let mut steps = Vec::new();
        let result = record_folds(
            &program.templates,
            template.effect,
            Some(&ValueType::Boolean),
            |left, right| Ok::<_, ProtocolRefusal>(left == right),
            |step| {
                steps.push(match step {
                    RecordFold::Activate(index, _) => ("activate", index),
                    RecordFold::Register(index, _) => ("register", index),
                });
                Ok(true)
            },
        )
        .expect("original fold order");
        assert!(result);
        assert_eq!(steps, vec![("activate", 0), ("register", 0)]);
        steps.clear();
        let result = record_folds(
            &program.templates,
            template.effect,
            Some(&ValueType::Boolean),
            |left, right| Ok::<_, ProtocolRefusal>(left == right),
            |step| {
                steps.push(match step {
                    RecordFold::Activate(index, _) => ("activate", index),
                    RecordFold::Register(index, _) => ("register", index),
                });
                Ok(false)
            },
        )
        .expect("original undecided activation stops before registration");
        assert!(!result);
        assert_eq!(steps, vec![("activate", 0)]);
    }

    #[trace("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    #[test]
    fn original_commit_releases_held_record_and_retry_uses_actual_attempt_predecessor() {
        let world = world();
        let model = world.system();
        let protocol = world
            .package
            .checked()
            .protocol("Undoable")
            .expect("checked protocol");
        let capacities = Capacities::admit(protocol, &[]).expect("native capacities");
        let program = Program::new(
            &model,
            protocol,
            &capacities,
            &crate::simulation::test_route::root(&crate::simulation::test_route::bounds()),
        )
        .expect("native program");
        let [template] = program.templates.as_slice() else {
            panic!("authored template");
        };
        assert!(template.keeps_attempt);
        assert_eq!(template.attempts, 2);
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, super::super::source_tests::LIMITS, &request);
        let mut producers = Producers::new(&owner);
        let first = producers
            .promote(
                Site::CompensationRecord { template: 0 },
                Some(Value::Boolean(true)),
                ReferenceOrigins::default(),
                &[],
            )
            .expect("actual arena record");
        let second = producers
            .promote(
                Site::CompensationRecord { template: 0 },
                Some(Value::Boolean(false)),
                ReferenceOrigins::default(),
                &[],
            )
            .expect("actual second record");
        let key = Registered {
            template: 0,
            thread: ThreadPath::root(0),
            ordinal: 0,
        };
        let path = ThreadPath::compensation(0, &template.name, 0);
        let mut state = super::super::lifecycle::State::default();
        state.registrations.insert(
            key.clone(),
            Registration {
                status: Status::Activated,
                captures: vec![Binding::Produced(first)],
                attempts: Vec::new(),
            },
        );
        state.compensating.insert(
            path.clone(),
            Compensating {
                registration: key.clone(),
                count: 0,
                attempt: None,
            },
        );
        state.record_compensation_attempt(
            &path,
            template,
            || Binding::Produced(first),
            || first,
            "failed",
        );
        assert_eq!(state.compensating[&path].count, 1);
        assert!(
            matches!(state.compensating[&path].attempt, Some(Binding::Produced(value)) if value==first)
        );
        assert_eq!(state.registrations[&key].attempts[0].retry_of, None);
        state.record_compensation_attempt(
            &path,
            template,
            || Binding::Produced(second),
            || second,
            "successful",
        );
        assert_eq!(state.compensating[&path].count, 2);
        assert!(
            state.compensating[&path].attempt.is_none(),
            "PS-8 last attempt releases its held record"
        );
        assert_eq!(state.registrations[&key].attempts[1].retry_of, Some(1));
        assert_eq!(state.registrations[&key].attempts[1].record, second);
        // Commit closes Registered entries, leaves Activated status, and
        // releases a still-held retry regardless of whether cend was taken.
        state
            .compensating
            .get_mut(&path)
            .expect("native owner")
            .attempt = Some(Binding::Produced(first));
        let pending = Registered {
            template: 0,
            thread: ThreadPath::root(0),
            ordinal: 1,
        };
        state.registrations.insert(
            pending.clone(),
            Registration {
                status: Status::Registered,
                captures: Vec::new(),
                attempts: Vec::new(),
            },
        );
        super::super::lifecycle::fold_commit(
            &mut state,
            template.commit.expect("actual commit"),
            &program,
            &owner,
        )
        .expect("same-owner native commit fold");
        assert_eq!(state.registrations[&pending].status, Status::Closed);
        assert_eq!(state.registrations[&key].status, Status::Activated);
        assert!(state.compensating[&path].attempt.is_none());
        assert!(state.template_closed(template));
        assert_eq!(
            state.end_compensation(&path, Status::Recovered),
            Some(key.clone())
        );
        assert_eq!(state.registrations[&key].status, Status::Recovered);
        assert!(!state.compensating.contains_key(&path));
        assert!(producers.value(second).expect("same arena").is_some());
    }

    #[trace("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    #[test]
    fn original_instance_ordinals_keep_commit_finish_and_retained_roots_independent() {
        let world = world();
        let model = world.system();
        let protocol = world
            .package
            .checked()
            .protocol("Undoable")
            .expect("actual checked protocol");
        let capacities = Capacities::admit(protocol, &[]).expect("original capacities");
        let program = Program::new(
            &model,
            protocol,
            &capacities,
            &crate::simulation::test_route::root(&crate::simulation::test_route::bounds()),
        )
        .expect("actual native program");
        let template = program.templates.first().expect("authored native template");
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(10_000_000, super::super::source_tests::LIMITS, &request);
        let mut producers = Producers::new(&owner);
        let first = producers
            .promote(
                Site::CompensationRecord { template: 0 },
                Some(Value::Boolean(true)),
                ReferenceOrigins::default(),
                &[],
            )
            .expect("actual first record");
        let second = producers
            .promote(
                Site::CompensationRecord { template: 0 },
                Some(Value::Boolean(false)),
                ReferenceOrigins::default(),
                &[],
            )
            .expect("actual second record");
        let mut instances = super::super::lifecycle::Instances::new();
        let mut ordinals = Vec::new();
        for record in [first, second] {
            let ordinal =
                crate::simulation::protocol::roles::free_instance_ordinal_using(|candidate| {
                    driver::work(&owner)?;
                    Ok::<_, driver::Stop>(instances.contains_key(&candidate))
                })
                .unwrap_or_else(|_| panic!("original native least-free instance ordinal"));
            owner.retain(256).expect("actual instance owner entry");
            let mut state = super::super::lifecycle::State::default();
            owner
                .retain(256 + 16 + 8)
                .expect("actual registration and capture reference");
            state.registrations.insert(
                Registered {
                    template: 0,
                    thread: ThreadPath::root(ordinal),
                    ordinal: 0,
                },
                Registration {
                    status: Status::Registered,
                    captures: vec![Binding::Produced(record)],
                    attempts: Vec::new(),
                },
            );
            instances.insert(ordinal, state);
            ordinals.push(ordinal);
        }
        assert_eq!(ordinals, [0, 1]);
        super::super::lifecycle::fold_commit(
            super::super::lifecycle::get_mut(&mut instances, ordinals[0], &owner)
                .expect("actual first owner"),
            template.commit.expect("native commit node"),
            &program,
            &owner,
        )
        .expect("commit only selected native instance");
        let first_owner =
            super::super::lifecycle::get(&instances, ordinals[0], &owner).expect("first owner");
        assert!(first_owner.template_closed(template));
        assert!(first_owner
            .registrations
            .values()
            .all(|entry| entry.status == Status::Closed));
        let second_owner =
            super::super::lifecycle::get(&instances, ordinals[1], &owner).expect("second owner");
        assert!(!second_owner.template_closed(template));
        assert!(second_owner
            .registrations
            .values()
            .all(|entry| entry.status == Status::Registered));
        let copy = super::super::lifecycle::copy_instances(&instances, &owner)
            .expect("same owner snapshot");
        assert!(super::super::lifecycle::equivalent_instances(
            &instances,
            &copy,
            &owner,
            &mut |left, right| {
                assert_eq!(left, right);
                Ok(())
            }
        )
        .unwrap_or_else(|_| panic!("native ordinals and state are preserved in proof")));
        super::super::lifecycle::finish(&mut instances, ordinals[0], &owner)
            .expect("finish only first instance");
        assert_eq!(instances.keys().copied().collect::<Vec<_>>(), [ordinals[1]]);
        let mut live = Vec::new();
        super::super::lifecycle::visit_instance_roots(&instances, &owner, |root| {
            live.push(root);
            Ok(())
        })
        .unwrap_or_else(|_| panic!("surviving instance's actual roots"));
        assert_eq!(live, [second]);
        assert!(!super::super::lifecycle::equivalent_instances(
            &instances,
            &copy,
            &owner,
            &mut |_, _| Ok(())
        )
        .unwrap_or_else(|_| panic!("finish changes original instance contour")));
    }
}

#[cfg(test)]
mod dispatch_tests {
    use super::*;
    use crate::simulation::Location;
    use ix_trace_rs::trace;

    #[trace("FR-893-AC-6")]
    #[test]
    fn compensation_dispatch_history_merges_reads_without_a_success() {
        let request = filament_exact::Cancel::new();
        let owner = DiagnosticBudget::new(10_000_000, super::super::source_tests::LIMITS, &request);
        let mut dispatches = Dispatches::default();
        assert_eq!(outcomes(None, &[]).count(), 0);
        let field = |name: &str| Location::AnyField {
            field: filament_checked::key::DeclarationKey {
                package: "M".into(),
                node: name.into(),
            },
        };
        for name in ["x", "y"] {
            let call = Footprint {
                reads: [field(name)].into(),
                writes: Default::default(),
                enabling: [field(name)].into(),
            };
            dispatches.admit(call, &owner).expect("dispatch");
        }
        let reader = dispatches.reader(&owner).expect("reader");
        let alternatives = outcomes(reader.as_ref(), &[]).collect::<Vec<_>>();
        assert_eq!(alternatives.len(), 2);
        for ((kind, label, effect), expected) in alternatives.into_iter().zip([
            (StepKind::CFail, "failed"),
            (StepKind::CTimeout, "timed-out"),
        ]) {
            assert_eq!((kind, label), expected);
            assert!(matches!(effect.data().kind, Kind::Reader));
            let footprint = &effect.data().footprint;
            assert_eq!(footprint.reads, [field("x"), field("y")].into());
            assert_eq!(footprint.enabling, footprint.reads);
            assert!(footprint.writes.is_empty());
        }
    }
}
