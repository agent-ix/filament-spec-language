// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original instance lifecycle with retained native producer roots.

use fsl_foundation::budget::DiagnosticBudget;
use ix_trace_rs::implements;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::driver::{self, Stop};
use super::native;
use super::producer::ProducerIndex;
use crate::simulation::protocol::identity::{PathStep, ThreadPath};
use crate::simulation::protocol::{
    AttemptFact, Compensating, InstanceLifecycle, Registered, Registration,
};

/// Index into ONE original prepared role universe, never an emitted identity.
/// A writer must select the actual object from that same native column.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct RoleObjectIndex(pub(super) usize);

/// The ordinary owner stores Bound/Enc; H stores exact immutable producers in
/// the same original registration/thread/status carriers and native keys.
pub(super) type State = InstanceLifecycle<RoleObjectIndex, Binding, ProducerIndex>;

/// Original native instance ordinal -> that instance's actual lifecycle owner.
/// These ordinals are authoritative runtime labels, never producer indices.
pub(super) type Instances = std::collections::BTreeMap<u64, State>;

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn initial(
    instance: u64,
    owner: &DiagnosticBudget,
) -> Result<Instances, ProjectionStop> {
    driver::work(owner, 1)?;
    owner.retain(256).map_err(ProjectionStop::Owned)?;
    let mut instances = Instances::new();
    instances.insert(instance, State::default());
    Ok(instances)
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn get<'a>(
    instances: &'a Instances,
    instance: u64,
    owner: &DiagnosticBudget,
) -> Result<&'a State, ProjectionStop> {
    driver::work(owner, instances.len().saturating_add(1))?;
    instances.get(&instance).ok_or_else(missing_instance)
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn get_mut<'a>(
    instances: &'a mut Instances,
    instance: u64,
    owner: &DiagnosticBudget,
) -> Result<&'a mut State, ProjectionStop> {
    driver::work(owner, instances.len().saturating_add(1))?;
    instances.get_mut(&instance).ok_or_else(missing_instance)
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn missing_instance() -> ProjectionStop {
    ProjectionStop::Fault(filament_semantic_value::catalog::InternalFault::new(
        "diagnostic-instance",
        "a-live-thread-borrows-its-original-instance-lifecycle",
    ))
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn finish(
    instances: &mut Instances,
    instance: u64,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    let state = get(instances, instance, owner)?;
    driver::work(
        owner,
        state
            .registrations
            .len()
            .checked_add(state.compensating.len())
            .and_then(|n| n.checked_add(state.roles.len()))
            .and_then(|n| n.checked_add(state.committed.len()))
            .ok_or_else(driver::overflow)?,
    )?;
    driver::work(owner, instances.len().saturating_add(1))?;
    instances.remove(&instance).ok_or_else(missing_instance)?;
    Ok(())
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn copy_instances(
    instances: &Instances,
    owner: &DiagnosticBudget,
) -> Result<Instances, ProjectionStop> {
    let mut copied = Instances::new();
    for (ordinal, state) in instances {
        driver::work(owner, 1)?;
        let state = copy(state, owner)?;
        entry(copied.len(), owner)?;
        copied.insert(*ordinal, state);
    }
    Ok(copied)
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn visit_instance_roots(
    instances: &Instances,
    owner: &DiagnosticBudget,
    mut visit: impl FnMut(ProducerIndex) -> Result<(), Stop>,
) -> Result<(), Stop> {
    for state in instances.values() {
        driver::work(owner, 1)?;
        visit_roots(state, owner, &mut visit)?;
    }
    Ok(())
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn equivalent_instances(
    left: &Instances,
    right: &Instances,
    owner: &DiagnosticBudget,
    roots: &mut impl FnMut(ProducerIndex, ProducerIndex) -> Result<(), Stop>,
) -> Result<bool, Stop> {
    driver::work(owner, 1)?;
    if left.len() != right.len() {
        return Ok(false);
    }
    for ((instance, state), (other_instance, other)) in left.iter().zip(right) {
        driver::work(owner, 1)?;
        if instance != other_instance || !equivalent(state, other, owner, roots)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Apply the original CP-4 owner fold after a completed native binder step.
/// This is the first phase of FO-1: its own record cannot reactivate closed
/// registrations, and previously held retry roots are released at this step.
#[implements("FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn fold_commit(
    state: &mut State,
    node: filament_checked::model::protocol::ProtocolNodeId,
    program: &crate::simulation::protocol::program::Program<'_>,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    let templates = program.templates.len();
    // close_at scans the real template list, then reads the actual selected
    // template for each registration/compensation owner. Native node IDs here
    // are original finite numeric IDs; no hidden identity comparator is used.
    driver::work(
        owner,
        templates
            .checked_mul(2)
            .and_then(|n| n.checked_add(state.registrations.len()))
            .and_then(|n| n.checked_add(state.compensating.len()))
            .and_then(|n| n.checked_add(state.committed.len()))
            .ok_or_else(driver::overflow)?,
    )?;
    if program
        .templates
        .iter()
        .any(|template| template.commit == Some(node))
        && !state.committed.contains(&node)
    {
        owner.retain(256).map_err(ProjectionStop::Owned)?;
    }
    state.close_at(node, &program.templates);
    Ok(())
}

#[implements("FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn visit_roots(
    state: &State,
    owner: &DiagnosticBudget,
    mut visit: impl FnMut(ProducerIndex) -> Result<(), Stop>,
) -> Result<(), Stop> {
    driver::work(
        owner,
        state
            .registrations
            .len()
            .checked_add(state.compensating.len())
            .ok_or_else(driver::overflow)?,
    )?;
    for capture in state.captures() {
        driver::work(owner, 1)?;
        if let Binding::Produced(original) = capture {
            visit(*original)?;
        }
    }
    driver::work(owner, state.registrations.len())?;
    for record in state.records() {
        driver::work(owner, 1)?;
        visit(*record)?;
    }
    Ok(())
}

#[implements("FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn copy(state: &State, owner: &DiagnosticBudget) -> Result<State, ProjectionStop> {
    driver::work(owner, 1)?;
    let mut copied = State::default();
    for (role, objects) in &state.roles {
        let mut held = std::collections::BTreeMap::new();
        for (object, status) in objects {
            entry(held.len(), owner)?;
            held.insert(*object, *status);
        }
        entry(copied.roles.len(), owner)?;
        copied.roles.insert(*role, held);
    }
    for (key, registration) in &state.registrations {
        let captures = sequence(&registration.captures, owner)?;
        // Each Produced entry retains its original producer independently.
        for capture in &captures {
            driver::work(owner, 1)?;
            if matches!(capture, Binding::Produced(_)) {
                owner.retain(8).map_err(ProjectionStop::Owned)?;
            }
        }
        let mut attempts = driver::capacity(registration.attempts.len(), owner)?;
        for attempt in &registration.attempts {
            driver::work(owner, 1)?;
            owner.retain(8).map_err(ProjectionStop::Owned)?;
            let ready = AttemptFact {
                record: attempt.record,
                outcome: attempt.outcome,
                retry_of: attempt.retry_of,
            };
            driver::push_ready(
                &mut attempts,
                ready,
                u64::try_from(core::mem::size_of::<AttemptFact<ProducerIndex>>())
                    .map_err(|_| driver::overflow())?,
                owner,
            )?;
        }
        let copied_key = copy_registered(key, owner)?;
        for prior in copied.registrations.keys() {
            registered_comparison(prior, &copied_key, owner)?;
        }
        entry(0, owner)?;
        copied.registrations.insert(
            copied_key,
            Registration {
                status: registration.status,
                captures,
                attempts,
            },
        );
    }
    for (path, thread) in &state.compensating {
        native::admit_path(path, owner)?;
        let registration = copy_registered(&thread.registration, owner)?;
        if matches!(thread.attempt, Some(Binding::Produced(_))) {
            owner.retain(8).map_err(ProjectionStop::Owned)?;
        }
        for prior in copied.compensating.keys() {
            path_comparison(prior, path, owner)?;
        }
        entry(0, owner)?;
        copied.compensating.insert(
            path.clone(),
            Compensating {
                registration,
                count: thread.count,
                attempt: thread.attempt,
            },
        );
    }
    for node in &state.committed {
        entry(copied.committed.len(), owner)?;
        copied.committed.insert(*node);
    }
    Ok(copied)
}

#[implements("FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn equivalent(
    left: &State,
    right: &State,
    owner: &DiagnosticBudget,
    roots: &mut impl FnMut(ProducerIndex, ProducerIndex) -> Result<(), Stop>,
) -> Result<bool, Stop> {
    driver::work(owner, 1)?;
    if left.roles.len() != right.roles.len()
        || left.registrations.len() != right.registrations.len()
        || left.compensating.len() != right.compensating.len()
        || left.committed.len() != right.committed.len()
    {
        return Ok(false);
    }
    for ((role, objects), (other_role, other_objects)) in left.roles.iter().zip(&right.roles) {
        driver::work(owner, 1)?;
        if role != other_role || objects.len() != other_objects.len() {
            return Ok(false);
        }
        for ((object, status), (other_object, other_status)) in objects.iter().zip(other_objects) {
            driver::work(owner, 1)?;
            if object != other_object || status != other_status {
                return Ok(false);
            }
        }
    }
    for ((key, registration), (other_key, other)) in
        left.registrations.iter().zip(&right.registrations)
    {
        if key.template != other_key.template
            || key.ordinal != other_key.ordinal
            || !native::equal_path(&key.thread, &other_key.thread, owner)?
            || registration.status != other.status
            || registration.captures.len() != other.captures.len()
            || registration.attempts.len() != other.attempts.len()
        {
            return Ok(false);
        }
        for (capture, other) in registration.captures.iter().zip(&other.captures) {
            driver::work(owner, 1)?;
            if !binding(*capture, *other, roots)? {
                return Ok(false);
            }
        }
        for (attempt, other) in registration.attempts.iter().zip(&other.attempts) {
            driver::work(
                owner,
                attempt
                    .outcome
                    .len()
                    .checked_add(other.outcome.len())
                    .and_then(|n| n.checked_add(1))
                    .ok_or_else(driver::overflow)?,
            )?;
            if attempt.outcome != other.outcome || attempt.retry_of != other.retry_of {
                return Ok(false);
            }
            roots(attempt.record, other.record)?;
        }
    }
    for ((path, thread), (other_path, other)) in left.compensating.iter().zip(&right.compensating) {
        if !native::equal_path(path, other_path, owner)?
            || thread.registration.template != other.registration.template
            || thread.registration.ordinal != other.registration.ordinal
            || !native::equal_path(
                &thread.registration.thread,
                &other.registration.thread,
                owner,
            )?
            || thread.count != other.count
        {
            return Ok(false);
        }
        match (thread.attempt, other.attempt) {
            (Some(left), Some(right)) => {
                if !binding(left, right, roots)? {
                    return Ok(false);
                }
            }
            (None, None) => {}
            _ => return Ok(false),
        }
    }
    for (node, other) in left.committed.iter().zip(&right.committed) {
        driver::work(owner, 1)?;
        if node != other {
            return Ok(false);
        }
    }
    Ok(true)
}

fn binding(
    left: Binding,
    right: Binding,
    roots: &mut impl FnMut(ProducerIndex, ProducerIndex) -> Result<(), Stop>,
) -> Result<bool, Stop> {
    match (left, right) {
        (Binding::Produced(left), Binding::Produced(right)) => {
            roots(left, right)?;
            Ok(true)
        }
        (Binding::Rejected, Binding::Rejected) | (Binding::Unvisited, Binding::Unvisited) => {
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn sequence<T: Copy>(values: &[T], owner: &DiagnosticBudget) -> Result<Vec<T>, ProjectionStop> {
    let mut copied = driver::reserve(
        values.len(),
        u64::try_from(core::mem::size_of::<T>()).map_err(|_| driver::overflow())?,
        owner,
    )?;
    copied.extend_from_slice(values);
    Ok(copied)
}

fn entry(comparisons: usize, owner: &DiagnosticBudget) -> Result<(), ProjectionStop> {
    driver::work(
        owner,
        comparisons.checked_add(1).ok_or_else(driver::overflow)?,
    )?;
    owner.retain(256).map_err(ProjectionStop::Owned)
}

pub(super) fn copy_registered(
    key: &Registered,
    owner: &DiagnosticBudget,
) -> Result<Registered, ProjectionStop> {
    native::admit_path(&key.thread, owner)?;
    Ok(Registered {
        template: key.template,
        thread: key.thread.clone(),
        ordinal: key.ordinal,
    })
}

fn registered_comparison(
    left: &Registered,
    right: &Registered,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    driver::work(owner, 2)?;
    path_comparison(&left.thread, &right.thread, owner)
}

/// Prepay possible native lexical path scans before BTree insertion. This
/// observes lengths only; the original ThreadPath Ord still makes the choice.
pub(super) fn path_comparison(
    left: &ThreadPath,
    right: &ThreadPath,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    for path in [left, right] {
        driver::work(owner, 1)?;
        for step in &path.steps {
            driver::work(owner, 1)?;
            let text = match step {
                PathStep::Branch { node, branch, .. } => node.len().checked_add(branch.len()),
                PathStep::Compensation { template, .. } => Some(template.len()),
            }
            .ok_or_else(driver::overflow)?;
            driver::work(owner, text)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::producer::{Producers, Site};
    use super::*;
    use crate::simulation::protocol::{RoleStatus, Status};
    use filament_exact::{Cancel, ScalarLimits, Value};
    use fsl_semantics::model::object_environment::ReferenceOrigins;
    use ix_trace_rs::trace;

    fn limits() -> ScalarLimits {
        ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: 100_000,
            result_units: 64,
            projection_bytes: 0,
        }
    }

    fn original_root(producers: &mut Producers<'_>, value: bool) -> ProducerIndex {
        producers
            .promote(
                Site::Over,
                Some(Value::Boolean(value)),
                ReferenceOrigins::default(),
                &[],
            )
            .expect("original native datum retained in the actual arena")
    }

    fn original_lifecycle(first: ProducerIndex, second: ProducerIndex) -> State {
        let key = Registered {
            template: 0,
            thread: ThreadPath::root(0),
            ordinal: 0,
        };
        State {
            roles: std::collections::BTreeMap::from([(
                0,
                std::collections::BTreeMap::from([(RoleObjectIndex(0), RoleStatus::Live)]),
            )]),
            registrations: std::collections::BTreeMap::from([(
                key.clone(),
                Registration {
                    status: Status::Activated,
                    captures: vec![Binding::Produced(first)],
                    attempts: vec![AttemptFact {
                        record: second,
                        outcome: "refused",
                        retry_of: None,
                    }],
                },
            )]),
            compensating: std::collections::BTreeMap::from([(
                ThreadPath::root(0),
                Compensating {
                    registration: key,
                    count: 1,
                    attempt: Some(Binding::Produced(first)),
                },
            )]),
            committed: Default::default(),
        }
    }

    /// Component evidence for the original owner/root adapter, not a native
    /// protocol activation or completed H contour acceptance control.
    #[trace("FR-226-AC-11", "FR-226-AC-13")]
    #[test]
    fn original_lifecycle_snapshot_preserves_capture_retry_and_attempt_roots() {
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, limits(), &cancel);
        let mut producers = Producers::new(&owner);
        let first = original_root(&mut producers, true);
        let second = original_root(&mut producers, false);
        let state = original_lifecycle(first, second);
        let snapshot = copy(&state, &owner).expect("same native owner snapshot");
        let mut roots = Vec::new();
        visit_roots(&snapshot, &owner, |root| {
            super::super::witness::reserve_one(&mut roots, &owner, 8)?;
            roots.push(root);
            Ok(())
        })
        .unwrap_or_else(|_| panic!("actual retained lifecycle roots"));
        assert_eq!(roots, vec![first, first, second]);
        for root in &roots {
            assert!(producers.value(*root).expect("same arena owner").is_some());
        }
        let mut paired = Vec::new();
        assert!(equivalent(&state, &snapshot, &owner, &mut |left, right| {
            assert!(producers.same_root_data(left, right)?);
            super::super::witness::reserve_one(&mut paired, &owner, 16)?;
            paired.push((left, right));
            Ok(())
        })
        .unwrap_or_else(|_| panic!("full original state and evidence compare")));
        assert_eq!(
            paired,
            vec![(first, first), (second, second), (first, first)]
        );
    }

    #[trace("FR-226-AC-11", "FR-226-AC-13")]
    #[test]
    fn lifecycle_proof_key_keeps_retirement_registration_status_and_retry_count() {
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, limits(), &cancel);
        let mut producers = Producers::new(&owner);
        let first = original_root(&mut producers, true);
        let second = original_root(&mut producers, false);
        let state = original_lifecycle(first, second);
        let mut retired = copy(&state, &owner).expect("native owner snapshot");
        retired.retire_role(0);
        let mut closed = copy(&state, &owner).expect("native owner snapshot");
        for registration in closed.registrations.values_mut() {
            registration.status = Status::Closed;
        }
        let mut retried = copy(&state, &owner).expect("native owner snapshot");
        for thread in retried.compensating.values_mut() {
            thread.count += 1;
        }
        let mut replaced = copy(&state, &owner).expect("native owner snapshot");
        for registration in replaced.registrations.values_mut() {
            registration.attempts[0].retry_of = Some(0);
        }
        for changed in [&retired, &closed, &retried, &replaced] {
            assert!(
                !equivalent(&state, changed, &owner, &mut |_, _| Ok(())).unwrap_or_else(
                    |_| panic!("original state distinguishes actual lifecycle metadata")
                )
            );
        }
        assert_eq!(state.live_of(0).count(), 1);
        assert_eq!(retired.live_of(0).count(), 0);
        assert!(!state.below_role_max(0, 1));
        assert!(retired.below_role_max(0, 1));
        assert!(
            retired.roles[&0].contains_key(&RoleObjectIndex(0)),
            "retired entries remain known, so the native owner cannot respawn them"
        );
    }
    #[trace("FR-226-AC-11", "FR-226-AC-13")]
    #[test]
    fn original_registration_allocator_keeps_live_ordinals_and_native_lookup_denial() {
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, limits(), &cancel);
        let mut producers = Producers::new(&owner);
        let first = original_root(&mut producers, true);
        let second = original_root(&mut producers, false);
        let mut state = original_lifecycle(first, second);
        let path = ThreadPath::root(0);
        let mut looked_up = Vec::new();
        let free = state
            .free_registration_ordinal_with(0, &path, |candidate| {
                native::admit_path(&path, &owner)?;
                super::super::witness::reserve_one(&mut looked_up, &owner, 8)?;
                looked_up.push(candidate);
                Ok::<_, ProjectionStop>(())
            })
            .expect("original native ordinal query");
        assert_eq!(free, Some(1));
        assert_eq!(looked_up, vec![0, 1]);
        assert_eq!(
            state.registrations.len(),
            1,
            "query does not mutate native state"
        );
        for registration in state.registrations.values_mut() {
            registration.status = Status::Closed;
        }
        assert_eq!(
            state
                .free_registration_ordinal_with(0, &path, |_| Ok::<_, ProjectionStop>(()))
                .expect("closed ordinal reusable"),
            Some(0)
        );
        assert_eq!(
            state.records().copied().collect::<Vec<_>>(),
            vec![second],
            "the query does not silently erase earlier attempt evidence"
        );
        let denied = DiagnosticBudget::new(0, limits(), &cancel);
        let stop = state
            .free_registration_ordinal_with(0, &path, |_| denied.retain(8))
            .expect_err("actual owner denies before the first original key copy");
        assert!(matches!(stop, fsl_foundation::budget::BudgetStop::Limit(_)));
        assert_eq!(denied.usage().retained_bytes, 0);
        assert_eq!(state.registrations.len(), 1);
    }
}
