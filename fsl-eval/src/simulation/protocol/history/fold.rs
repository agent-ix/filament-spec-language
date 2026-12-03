// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original FO-1 commit, activation and registration over actual H roots.

use ix_trace_rs::implements;

use std::cell::RefCell;

use filament_exact::Value;
use fsl_foundation::budget::DiagnosticStop;
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_semantics::source::{CheckedBody, ProtocolNodeId};

use super::bindings::{Binding, Bindings};
use super::control::Control;
use super::driver::{self, Configuration, Status as ThreadStatus, Thread, ThreadIndex};
use super::native::{self, Native, Stop};
use super::producer::{ProducerIndex, Producers, Site};
use crate::simulation::model::CandidateCount;
use crate::simulation::protocol::compensation::{
    free_compensation_using, record_folds, RecordFold,
};
use crate::simulation::protocol::identity::ThreadPath;
use crate::simulation::protocol::program::Template;
use crate::simulation::protocol::{
    Compensating, ProtocolRefusal, Registered, Registration, Status,
};

/// The step's actual bound producer is read only after native commit closure.
/// The original owner supplies the activation-before-registration recipe.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn after_record(
    native: &Native<'_, '_, '_>,
    configuration: &mut Configuration,
    thread: ThreadIndex,
    node: ProtocolNodeId,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<(), Stop> {
    if native.program.templates.is_empty() {
        return Ok(());
    }
    let instance = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-fold-has-its-original-thread"))?
        .path
        .instance;
    super::lifecycle::fold_commit(
        super::lifecycle::get_mut(&mut configuration.lifecycle, instance, native.owner)?,
        node,
        native.program,
        native.owner,
    )?;
    let original = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-fold-has-its-original-thread"))?;
    let record = original.bindings.get(node, native.owner)?;
    let record = match record {
        Binding::Produced(index) if producers.value(index)?.is_some() => Some(index),
        Binding::Produced(_) | Binding::Rejected | Binding::Unvisited => None,
    };
    let record_type = record.and_then(|_| native.program.binder_type(node));
    let producers = RefCell::new(producers);
    driver::work(
        native.owner,
        native
            .program
            .templates
            .len()
            .checked_mul(2)
            .ok_or_else(driver::overflow)?,
    )?;
    record_folds(
        &native.program.templates,
        node,
        record_type,
        |left, right| {
            producers
                .borrow()
                .types_equal(left, right)
                .map_err(Stop::Projection)
        },
        |step| {
            match step {
                RecordFold::Activate(index, template) => activate(
                    native,
                    configuration,
                    thread,
                    (index, template),
                    record.ok_or_else(|| {
                        ProtocolRefusal::fault("an-activation-step-binds-its-record")
                    })?,
                    &mut producers.borrow_mut(),
                    candidates,
                )?,
                RecordFold::Register(index, template) => {
                    driver::work(
                        native.owner,
                        super::lifecycle::get(&configuration.lifecycle, instance, native.owner)?
                            .committed
                            .len()
                            .saturating_add(1),
                    )?;
                    if !super::lifecycle::get(&configuration.lifecycle, instance, native.owner)?
                        .template_closed(template)
                    {
                        register(
                            native,
                            configuration,
                            thread,
                            (index, template),
                            record.ok_or_else(|| {
                                ProtocolRefusal::fault("an-effect-binds-its-record")
                            })?,
                            &mut producers.borrow_mut(),
                            candidates,
                        )?;
                    }
                }
            }
            Ok(true)
        },
    )?;
    Ok(())
}

#[implements("FR-226-AC-13")]
fn frame(native: &Native<'_, '_, '_>, count: usize) -> Result<Vec<Binding>, Stop> {
    Ok(driver::capacity(count, native.owner)?)
}

#[implements("FR-226-AC-13")]
fn append_frame(
    native: &Native<'_, '_, '_>,
    frame: &mut Vec<Binding>,
    ready: Binding,
) -> Result<(), Stop> {
    Ok(driver::push_ready(frame, ready, 16, native.owner)?)
}

#[implements("FR-226-AC-13")]
fn extend_frame(
    native: &Native<'_, '_, '_>,
    frame: &mut Vec<Binding>,
    ready: &[Binding],
) -> Result<(), Stop> {
    for binding in ready {
        append_frame(native, frame, *binding)?;
    }
    Ok(())
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn capture(
    native: &Native<'_, '_, '_>,
    body: &CheckedBody,
    frame: &[Binding],
    site: Site,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<Binding, Stop> {
    candidates.charge().map_err(Stop::Expansion)?;
    let result = native.evaluate(Some(body), None, frame, producers)?;
    match result {
        DiagnosticEvaluation::Completed { value, origins } => Ok(Binding::Produced(
            producers.promote(site, Some(value), origins, frame)?,
        )),
        original => Err(Stop::Evaluation(original)),
    }
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn holds(
    native: &Native<'_, '_, '_>,
    body: &CheckedBody,
    frame: &[Binding],
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<bool, Stop> {
    candidates.charge().map_err(Stop::Expansion)?;
    match native.evaluate(Some(body), None, frame, producers)? {
        DiagnosticEvaluation::Completed {
            value: Value::Boolean(value),
            ..
        } => Ok(value),
        DiagnosticEvaluation::Completed { .. } => {
            Err(Stop::Evaluation(DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::NonBoolean,
                location: None,
                locus: None,
            }))
        }
        original => Err(Stop::Evaluation(original)),
    }
}

/// Native registration frame: [forward, over, A?, protocol captures,
/// earlier registration captures], retaining the actual roots in this order.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn register(
    native: &Native<'_, '_, '_>,
    configuration: &mut Configuration,
    thread: ThreadIndex,
    selected: (usize, &Template<'_>),
    forward: ProducerIndex,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<(), Stop> {
    let (index, template) = selected;
    let instance = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-role-fold-has-its-original-thread"))?
        .path
        .instance;
    let lifecycle =
        super::lifecycle::get_mut(&mut configuration.lifecycle, instance, native.owner)?;
    let current = &configuration.threads[thread.0];
    let count = 2usize
        .checked_add(usize::from(native.program.activation_slot.is_some()))
        .and_then(|n| n.checked_add(current.captures.len()))
        .and_then(|n| n.checked_add(template.registration.len()))
        .ok_or_else(driver::overflow)?;
    let mut leading = frame(native, count)?;
    append_frame(native, &mut leading, Binding::Produced(forward))?;
    append_frame(native, &mut leading, Binding::Produced(current.over))?;
    if native.program.activation_slot.is_some() {
        append_frame(
            native,
            &mut leading,
            current.trigger.unwrap_or(Binding::Unvisited),
        )?;
    }
    extend_frame(native, &mut leading, &current.captures)?;
    let mut captures = frame(native, template.registration.len())?;
    for (capture_index, (_, initializer)) in template.registration.iter().enumerate() {
        let value = capture(
            native,
            initializer,
            &leading,
            Site::RegistrationCapture {
                template: index,
                index: capture_index,
            },
            producers,
            candidates,
        )?;
        native
            .owner
            .retain(8)
            .map_err(super::admission::ProjectionStop::Owned)?;
        append_frame(native, &mut captures, value)?;
        append_frame(native, &mut leading, value)?;
    }
    let path = &current.path;
    let ordinal = lifecycle
        .free_registration_ordinal_with(index, path, |_| {
            native::admit_path(path, native.owner)?;
            for old in lifecycle.registrations.keys() {
                super::lifecycle::path_comparison(&old.thread, path, native.owner)?;
            }
            Ok::<_, super::admission::ProjectionStop>(())
        })?
        .ok_or_else(|| ProtocolRefusal::fault("a-registration-ordinal-is-free"))?;
    native::admit_path(path, native.owner)?;
    let key = Registered {
        template: index,
        thread: path.clone(),
        ordinal,
    };
    // The least-free lookup's temporary key is distinct from this retained
    // native registration key, including the free lookup's own last copy.
    for old in lifecycle.registrations.keys() {
        super::lifecycle::path_comparison(&old.thread, path, native.owner)?;
    }
    native
        .owner
        .retain(256)
        .map_err(super::admission::ProjectionStop::Owned)?;
    lifecycle.registrations.insert(
        key,
        Registration {
            status: Status::Registered,
            captures,
            attempts: Vec::new(),
        },
    );
    Ok(())
}

/// CP-2 retains the original ascending registration order. No new forward
/// registration is present until every matching activation has been visited.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn activate(
    native: &Native<'_, '_, '_>,
    configuration: &mut Configuration,
    thread: ThreadIndex,
    selected: (usize, &Template<'_>),
    trigger: ProducerIndex,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<(), Stop> {
    let (index, template) = selected;
    let instance = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-role-fold-has-its-original-thread"))?
        .path
        .instance;
    let lifecycle =
        super::lifecycle::get_mut(&mut configuration.lifecycle, instance, native.owner)?;
    driver::work(native.owner, lifecycle.registrations.len())?;
    let count = lifecycle
        .registrations
        .iter()
        .filter(|(key, registration)| {
            key.template == index && registration.status == Status::Registered
        })
        .count();
    let mut waiting = driver::capacity(count, native.owner)?;
    for (key, registration) in &lifecycle.registrations {
        driver::work(native.owner, 1)?;
        if key.template == index && registration.status == Status::Registered {
            native::admit_path(&key.thread, native.owner)?;
            let ready = key.clone();
            driver::push_ready(
                &mut waiting,
                ready,
                u64::try_from(core::mem::size_of::<Registered>())
                    .map_err(|_| driver::overflow())?,
                native.owner,
            )?;
        }
    }
    for key in waiting {
        let current = &configuration.threads[thread.0];
        for old in lifecycle.registrations.keys() {
            super::lifecycle::path_comparison(&old.thread, &key.thread, native.owner)?;
        }
        let registration = lifecycle
            .registrations
            .get(&key)
            .ok_or_else(|| ProtocolRefusal::fault("an-activation-has-its-original-registration"))?;
        let count = current
            .captures
            .len()
            .checked_add(registration.captures.len())
            .and_then(|n| n.checked_add(2))
            .ok_or_else(driver::overflow)?;
        let mut guard = frame(native, count)?;
        append_frame(native, &mut guard, Binding::Produced(trigger))?;
        extend_frame(native, &mut guard, &current.captures)?;
        for binding in registration
            .captures
            .iter()
            .take(template.registration.len())
        {
            append_frame(native, &mut guard, *binding)?;
        }
        append_frame(native, &mut guard, Binding::Produced(current.over))?;
        if !holds(native, template.guard, &guard, producers, candidates)? {
            continue;
        }
        let count = count
            .checked_add(template.activation.len())
            .ok_or_else(driver::overflow)?;
        let mut activation = frame(native, count)?;
        append_frame(native, &mut activation, Binding::Produced(trigger))?;
        append_frame(native, &mut activation, Binding::Produced(current.over))?;
        extend_frame(native, &mut activation, &current.captures)?;
        extend_frame(native, &mut activation, &registration.captures)?;
        let mut captures = frame(
            native,
            registration
                .captures
                .len()
                .checked_add(template.activation.len())
                .ok_or_else(driver::overflow)?,
        )?;
        for binding in &registration.captures {
            driver::work(native.owner, 1)?;
            if matches!(binding, Binding::Produced(_)) {
                native
                    .owner
                    .retain(8)
                    .map_err(super::admission::ProjectionStop::Owned)?;
            }
            append_frame(native, &mut captures, *binding)?;
        }
        for (capture_index, (_, initializer)) in template.activation.iter().enumerate() {
            let value = capture(
                native,
                initializer,
                &activation,
                Site::ActivationCapture {
                    template: index,
                    index: capture_index,
                },
                producers,
                candidates,
            )?;
            native
                .owner
                .retain(8)
                .map_err(super::admission::ProjectionStop::Owned)?;
            append_frame(native, &mut captures, value)?;
            append_frame(native, &mut activation, value)?;
        }
        let path = free_compensation_using(|ordinal| {
            driver::work(native.owner, template.name.len().saturating_add(1))?;
            native
                .owner
                .retain(
                    u64::try_from(template.name.len())
                        .map_err(|_| driver::overflow())?
                        .checked_add(256 + 256 + 8)
                        .ok_or_else(driver::overflow)?,
                )
                .map_err(super::admission::ProjectionStop::Owned)?;
            let path = ThreadPath::compensation(current.path.instance, &template.name, ordinal);
            let mut occupied = false;
            for old in &configuration.threads {
                driver::work(native.owner, 1)?;
                if old.alive && native::equal_path(&old.path, &path, native.owner)? {
                    occupied = true;
                    break;
                }
            }
            Ok::<_, Stop>((path, occupied))
        })?;
        let mut protocol_captures = frame(native, current.captures.len())?;
        extend_frame(native, &mut protocol_captures, &current.captures)?;
        let start = current.start;
        let over = current.over;
        let activation_trigger = current.trigger;
        // Status mutation occurs only after all actual guard/capture products
        // and both runtime owner entries have been admitted successfully.
        native::admit_path(&path, native.owner)?;
        native::admit_path(&key.thread, native.owner)?;
        driver::work(native.owner, lifecycle.compensating.len().saturating_add(1))?;
        for old in lifecycle.compensating.keys() {
            super::lifecycle::path_comparison(old, &path, native.owner)?;
        }
        native
            .owner
            .retain(3 * 256 + 3 * 8)
            .map_err(super::admission::ProjectionStop::Owned)?;
        driver::capacity_room(&mut configuration.threads, 1, native.owner)?;
        for old in lifecycle.registrations.keys() {
            super::lifecycle::path_comparison(&old.thread, &key.thread, native.owner)?;
        }
        let registration = lifecycle.registrations.get_mut(&key).ok_or_else(|| {
            ProtocolRefusal::fault("an-activation-keeps-its-original-registration")
        })?;
        registration.captures = captures;
        registration.status = Status::Activated;
        let ready = Thread {
            path: path.clone(),
            start,
            over,
            trigger: activation_trigger,
            captures: protocol_captures,
            bindings: Bindings::new(),
            control: Control::new_compensation(native.program.root, index),
            status: ThreadStatus::Running,
            parent: None,
            alive: true,
            branch: None,
        };
        driver::push_ready(&mut configuration.threads, ready, 256, native.owner)?;
        native
            .owner
            .retain(256)
            .map_err(super::admission::ProjectionStop::Owned)?;
        lifecycle.compensating.insert(
            path,
            Compensating {
                registration: key,
                count: 0,
                attempt: None,
            },
        );
    }
    Ok(())
}
