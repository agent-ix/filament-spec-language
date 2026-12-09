// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native thread/fork metadata over one compatible diagnostic configuration.

use filament_checked::model::protocol::{CheckedJoinPolicy, CheckedOutstanding};
use ix_trace_rs::implements;

use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::protocol::{CheckedJoinPolicy, CheckedOutstanding};
use fsl_foundation::budget::DiagnosticBudget;

use super::admission::{Admission, ProjectionStop};
use super::control::{Action, Control};
use super::driver::{
    self, Configuration, Parallel, ParallelIndex, Status, Stop, Thread, ThreadIndex, Trace,
};
use crate::simulation::protocol::identity::{PathStep, ThreadPath};
use crate::simulation::protocol::program::{Join, Program, Rest};
use crate::simulation::protocol::ProtocolRefusal;

fn fault(invariant: &'static str) -> Stop {
    Stop::Invariant(ProtocolRefusal::fault(invariant))
}

fn running(status: Status) -> bool {
    matches!(status, Status::Running | Status::Waiting(_))
}

fn child_path(
    parent: &ThreadPath,
    text: &str,
    label: &str,
    ordinal: u64,
    owner: &DiagnosticBudget,
) -> Result<ThreadPath, ProjectionStop> {
    super::native::admit_path(parent, owner)?;
    let bytes = text
        .len()
        .checked_add(label.len())
        .ok_or_else(driver::overflow)?;
    driver::work(owner, bytes)?;
    let bytes = u64::try_from(bytes)
        .ok()
        .and_then(|n| n.checked_add(256))
        .ok_or_else(driver::overflow)?;
    owner.retain(bytes).map_err(ProjectionStop::Owned)?;
    Ok(parent.child(text, label, ordinal))
}

fn prefix(
    left: &ThreadPath,
    right: &ThreadPath,
    owner: &DiagnosticBudget,
) -> Result<bool, ProjectionStop> {
    driver::work(owner, 2)?;
    if left.instance != right.instance || left.steps.len() > right.steps.len() {
        return Ok(false);
    }
    let mut admission = Admission::new(owner);
    for (left, right) in left.steps.iter().zip(&right.steps) {
        driver::work(owner, 1)?;
        let equal = match (left, right) {
            (
                PathStep::Branch {
                    node: ln,
                    branch: lb,
                    ordinal: lo,
                },
                PathStep::Branch {
                    node: rn,
                    branch: rb,
                    ordinal: ro,
                },
            ) => {
                admission.compare(ln.as_bytes(), rn.as_bytes())?
                    && admission.compare(lb.as_bytes(), rb.as_bytes())?
                    && lo == ro
            }
            (
                PathStep::Compensation {
                    template: lt,
                    ordinal: lo,
                },
                PathStep::Compensation {
                    template: rt,
                    ordinal: ro,
                },
            ) => admission.compare(lt.as_bytes(), rt.as_bytes())? && lo == ro,
            (PathStep::Branch { .. }, PathStep::Compensation { .. })
            | (PathStep::Compensation { .. }, PathStep::Branch { .. }) => false,
        };
        if !equal {
            return Ok(false);
        }
    }
    Ok(true)
}

fn equal_path(
    left: &ThreadPath,
    right: &ThreadPath,
    owner: &DiagnosticBudget,
) -> Result<bool, ProjectionStop> {
    driver::work(owner, 1)?;
    Ok(left.steps.len() == right.steps.len() && prefix(left, right, owner)?)
}

fn joined(join: &Join, branch: usize, owner: &DiagnosticBudget) -> Result<bool, Stop> {
    let label = &join
        .branches
        .get(branch)
        .ok_or_else(|| fault("a-branch-index-is-authored"))?
        .0;
    let mut admission = Admission::new(owner);
    for candidate in &join.joined {
        driver::work(owner, 1)?;
        if admission.compare(candidate.as_bytes(), label.as_bytes())? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The original smallest free ordinal: a live parallel holds it, and every
/// live descendant of one of its branch paths continues to hold it afterward.
fn free_ordinal(
    configuration: &Configuration,
    parent: ThreadIndex,
    node: ProtocolNodeId,
    program: &Program<'_>,
    owner: &DiagnosticBudget,
) -> Result<u64, Stop> {
    let parent = configuration
        .threads
        .get(parent.0)
        .ok_or_else(|| fault("a-fork-parent-exists"))?;
    let join = program
        .joins
        .get(&node)
        .ok_or_else(|| fault("a-fork-has-a-join"))?;
    let text = program.text(node).map_err(Stop::Invariant)?;
    let mut ordinal = 0u64;
    loop {
        driver::work(owner, 1)?;
        let mut held = false;
        for parallel in &configuration.parallels {
            driver::work(owner, 1)?;
            if !parallel.alive || parallel.node != node || parallel.ordinal != ordinal {
                continue;
            }
            let holder = configuration
                .threads
                .get(parallel.parent.0)
                .ok_or_else(|| fault("a-parallel-parent-exists"))?;
            if equal_path(&holder.path, &parent.path, owner)? {
                held = true;
                break;
            }
        }
        if !held {
            for (label, _) in &join.branches {
                let branch = child_path(&parent.path, text, label, ordinal, owner)?;
                for thread in &configuration.threads {
                    driver::work(owner, 1)?;
                    if thread.alive && prefix(&branch, &thread.path, owner)? {
                        held = true;
                        break;
                    }
                }
                if held {
                    break;
                }
            }
        }
        if !held {
            return Ok(ordinal);
        }
        ordinal = ordinal
            .checked_add(1)
            .ok_or_else(|| fault("an-ordinal-is-free"))?;
    }
}

#[implements("FR-226-AC-13")]
pub(super) fn fork(
    configuration: &mut Configuration,
    parent: ThreadIndex,
    node: ProtocolNodeId,
    program: &Program<'_>,
    owner: &DiagnosticBudget,
) -> Result<ParallelIndex, Stop> {
    driver::work(owner, program.controls.len().saturating_add(1))?;
    let join = program
        .joins
        .get(&node)
        .ok_or_else(|| fault("a-fork-has-a-join"))?;
    let ordinal = free_ordinal(configuration, parent, node, program, owner)?;
    let parent_thread = configuration
        .threads
        .get(parent.0)
        .ok_or_else(|| fault("a-fork-parent-exists"))?;
    if !parent_thread.alive || !matches!(parent_thread.status, Status::Running) {
        return Err(fault("a-fork-parent-is-running"));
    }
    let parallel = ParallelIndex(configuration.parallels.len());
    let mut children = driver::capacity(join.branches.len(), owner)?;
    driver::capacity_room(&mut configuration.threads, join.branches.len(), owner)?;
    driver::capacity_room(&mut configuration.parallels, 1, owner)?;
    let text = program.text(node).map_err(Stop::Invariant)?;
    for (branch, (label, body)) in join.branches.iter().enumerate() {
        let source = &configuration.threads[parent.0];
        let path = child_path(&source.path, text, label, ordinal, owner)?;
        let mut captures = driver::reserve(source.captures.len(), 16, owner)?;
        captures.extend_from_slice(&source.captures);
        let mut control = Control::new(*body);
        let status = match control.next(program, owner)? {
            Action::End => Status::Complete,
            _ => Status::Running,
        };
        let thread = Thread {
            alive: true,
            branch: Some(branch),
            path,
            start: source.start,
            over: source.over,
            trigger: source.trigger,
            captures,
            bindings: source.bindings.fork(owner)?,
            control,
            status,
            parent: Some(parallel),
        };
        let child = ThreadIndex(configuration.threads.len());
        driver::push_ready(&mut children, child, 8, owner)?;
        driver::push_ready(&mut configuration.threads, thread, 256, owner)?;
    }
    let ready = Parallel {
        alive: true,
        parent,
        node,
        ordinal,
        children,
        joined: false,
    };
    driver::push_ready(&mut configuration.parallels, ready, 256, owner)?;
    configuration.threads[parent.0].status = Status::Waiting(parallel);
    driver::append_trace(
        &mut configuration.trace,
        Trace::Fork { parent, parallel },
        owner,
    )?;
    normalize(configuration, program, owner)?;
    Ok(parallel)
}

/// `None` leaves native any/count/predicate policy evaluation to its owner.
/// The all-join result reads the actual authored labels' current dispositions.
pub(super) fn join_enabled_all(
    configuration: &Configuration,
    parallel: ParallelIndex,
    program: &Program<'_>,
    owner: &DiagnosticBudget,
) -> Result<Option<bool>, Stop> {
    driver::work(owner, program.controls.len().saturating_add(1))?;
    let parallel = configuration
        .parallels
        .get(parallel.0)
        .ok_or_else(|| fault("a-join-parallel-exists"))?;
    if !parallel.alive || parallel.joined {
        return Err(fault("a-waiting-join-has-its-instance"));
    }
    let join = program
        .joins
        .get(&parallel.node)
        .ok_or_else(|| fault("a-join-is-a-parallel"))?;
    if join.policy != CheckedJoinPolicy::All {
        return Ok(None);
    }
    let mut admission = Admission::new(owner);
    for label in &join.joined {
        let mut index = None;
        for (at, (candidate, _)) in join.branches.iter().enumerate() {
            driver::work(owner, 1)?;
            if admission.compare(label.as_bytes(), candidate.as_bytes())? {
                index = Some(at);
                break;
            }
        }
        let Some(index) = index else {
            return Ok(Some(false));
        };
        let child = parallel
            .children
            .get(index)
            .and_then(|child| configuration.threads.get(child.0))
            .ok_or_else(|| fault("a-parallel-has-its-authored-children"))?;
        if !matches!(child.status, Status::Complete) {
            return Ok(Some(false));
        }
    }
    Ok(Some(true))
}

/// Called only after the original native join policy has admitted this join.
#[implements("FR-226-AC-13")]
pub(super) fn join(
    configuration: &mut Configuration,
    index: ParallelIndex,
    program: &Program<'_>,
    owner: &DiagnosticBudget,
) -> Result<(), Stop> {
    driver::work(owner, program.controls.len().saturating_add(1))?;
    let parallel = configuration
        .parallels
        .get(index.0)
        .ok_or_else(|| fault("a-join-parallel-exists"))?;
    if !parallel.alive || parallel.joined {
        return Err(fault("a-waiting-join-has-its-instance"));
    }
    let parent = parallel.parent;
    let node = parallel.node;
    let join = program
        .joins
        .get(&node)
        .ok_or_else(|| fault("a-join-is-a-parallel"))?;
    let mut children = driver::reserve(parallel.children.len(), 8, owner)?;
    children.extend_from_slice(&parallel.children);
    if join.outstanding == Some(CheckedOutstanding::Cancel) {
        let mut roots = driver::capacity(children.len(), owner)?;
        for child in &children {
            let thread = configuration
                .threads
                .get(child.0)
                .ok_or_else(|| fault("a-branch-thread-exists"))?;
            if thread.alive && running(thread.status) {
                driver::push_ready(&mut roots, *child, 8, owner)?;
            }
        }
        for at in 0..configuration.threads.len() {
            for root in &roots {
                driver::work(owner, 1)?;
                if configuration.threads[at].alive
                    && running(configuration.threads[at].status)
                    && prefix(
                        &configuration.threads[root.0].path,
                        &configuration.threads[at].path,
                        owner,
                    )?
                {
                    configuration.threads[at].status = Status::Cancelled;
                    break;
                }
            }
        }
        for at in 0..configuration.parallels.len() {
            let holder = configuration.parallels[at].parent;
            for root in &roots {
                driver::work(owner, 1)?;
                if configuration.parallels[at].alive
                    && prefix(
                        &configuration.threads[root.0].path,
                        &configuration.threads[holder.0].path,
                        owner,
                    )?
                {
                    configuration.parallels[at].joined = true;
                    break;
                }
            }
        }
    }
    configuration.parallels[index.0].joined = true;
    if join.policy == CheckedJoinPolicy::All {
        let mut escaped = driver::reserve(0, 16, owner)?;
        for (branch, child) in children.iter().enumerate() {
            if !joined(join, branch, owner)? {
                continue;
            }
            let body = join
                .branches
                .get(branch)
                .ok_or_else(|| fault("a-branch-index-is-authored"))?
                .1;
            for (node, binding) in configuration.threads[child.0].bindings.entries(owner)? {
                driver::work(owner, program.controls.len().saturating_add(1))?;
                if program.escapes(body, node).map_err(Stop::Invariant)? {
                    driver::push_ready(&mut escaped, (node, binding), 16, owner)?;
                }
            }
        }
        for (node, binding) in escaped {
            configuration.threads[parent.0]
                .bindings
                .bind(node, binding, owner)?;
        }
    }
    configuration.threads[parent.0].status = Status::Running;
    configuration.threads[parent.0].control.after_producer(node);
    driver::append_trace(
        &mut configuration.trace,
        Trace::Join {
            parent,
            parallel: index,
        },
        owner,
    )?;
    normalize(configuration, program, owner)
}

fn reaches(
    configuration: &Configuration,
    holder: ThreadIndex,
    node: ProtocolNodeId,
    program: &Program<'_>,
    owner: &DiagnosticBudget,
) -> Result<bool, Stop> {
    driver::work(owner, program.controls.len().saturating_add(1))?;
    let Some(slot) = program.binder_of.get(&node).copied() else {
        return Ok(false);
    };
    let mut holder = holder;
    loop {
        driver::work(owner, program.controls.len().saturating_add(1))?;
        let thread = configuration
            .threads
            .get(holder.0)
            .ok_or_else(|| fault("an-environment-holder-exists"))?;
        if !thread.alive || matches!(thread.status, Status::Cancelled) {
            return Ok(false);
        }
        let rest = match thread.status {
            Status::Running => thread.control.rest(program).map_err(Stop::Invariant)?,
            Status::Waiting(index) => Some(Rest::Join(
                configuration
                    .parallels
                    .get(index.0)
                    .ok_or_else(|| fault("a-waiting-parallel-exists"))?
                    .node,
            )),
            Status::Complete => Some(Rest::End),
            Status::Cancelled => return Ok(false),
        };
        let Some(rest) = rest else {
            return Ok(true);
        };
        if program.reads_from(rest, slot) {
            return Ok(true);
        }
        let Some(parent) = thread.parent else {
            return Ok(false);
        };
        let parallel = configuration
            .parallels
            .get(parent.0)
            .ok_or_else(|| fault("a-branch-thread-has-its-instance"))?;
        let join = program
            .joins
            .get(&parallel.node)
            .ok_or_else(|| fault("a-fork-has-a-join"))?;
        let branch = thread
            .branch
            .ok_or_else(|| fault("a-branch-thread-has-its-label"))?;
        let body = join
            .branches
            .get(branch)
            .ok_or_else(|| fault("a-branch-index-is-authored"))?
            .1;
        if join.policy != CheckedJoinPolicy::All
            || !joined(join, branch, owner)?
            || !program.escapes(body, node).map_err(Stop::Invariant)?
        {
            return Ok(false);
        }
        holder = parallel.parent;
    }
}

/// Retire only the native runtime metadata. Immutable production, queue,
/// trace and warning evidence is retained by its own actual consumers.
#[implements("FR-226-AC-13")]
pub(super) fn normalize(
    configuration: &mut Configuration,
    program: &Program<'_>,
    owner: &DiagnosticBudget,
) -> Result<(), Stop> {
    for at in 0..configuration.threads.len() {
        driver::work(owner, 1)?;
        if !configuration.threads[at].alive {
            continue;
        }
        if let Some(parent) = configuration.threads[at].parent {
            let parallel = configuration
                .parallels
                .get(parent.0)
                .ok_or_else(|| fault("a-branch-thread-has-its-instance"))?;
            if parallel.joined && !running(configuration.threads[at].status) {
                configuration.threads[at].alive = false;
            }
        }
    }
    for parallel in &mut configuration.parallels {
        driver::work(owner, parallel.children.len().saturating_add(1))?;
        if parallel.alive && parallel.joined {
            parallel.alive = parallel.children.iter().any(|child| {
                configuration
                    .threads
                    .get(child.0)
                    .is_some_and(|thread| running(thread.status))
            });
        }
    }
    for at in 0..configuration.threads.len() {
        if !configuration.threads[at].alive || !running(configuration.threads[at].status) {
            configuration.threads[at].control.clear_counters(owner)?;
        }
        let mut kept = driver::reserve(0, 8, owner)?;
        for (node, _) in configuration.threads[at].bindings.entries(owner)? {
            if reaches(configuration, ThreadIndex(at), node, program, owner)? {
                driver::push_ready(&mut kept, node, 8, owner)?;
            }
        }
        configuration.threads[at]
            .bindings
            .retain_with(owner, |node, _| {
                driver::work(owner, kept.len().saturating_add(1))?;
                Ok::<_, Stop>(kept.contains(&node))
            })?;
    }
    Ok(())
}
