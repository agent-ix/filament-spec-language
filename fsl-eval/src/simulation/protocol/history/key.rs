// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof comparison of live native controls plus original correlated evidence.
//! Concrete runtime states and identities are never rewritten by this key.

use super::bindings::Binding;
use super::driver::{self, Configuration, Status, Stop};
use super::native::Native;
use super::producer::{ProducerIndex, Producers};
use super::provenance;

pub(super) fn equivalent(
    left: &Configuration,
    right: &Configuration,
    native: &Native<'_, '_, '_>,
    producers: &mut Producers<'_>,
) -> Result<bool, Stop> {
    let owner = native.owner;
    let mut threads = driver::reserve(left.threads.len(), 8, owner)?;
    threads.resize(left.threads.len(), None);
    let mut matched_right = driver::reserve(right.threads.len(), 1, owner)?;
    matched_right.resize(right.threads.len(), false);
    for (index, thread) in left.threads.iter().enumerate() {
        driver::work(owner, 1)?;
        if !thread.alive {
            continue;
        }
        let mut target = None;
        for (at, candidate) in right.threads.iter().enumerate() {
            driver::work(owner, 1)?;
            if !candidate.alive || matched_right[at] {
                continue;
            }
            if super::native::equal_path(&thread.path, &candidate.path, owner)? {
                target = Some(at);
                break;
            }
        }
        let Some(target) = target else {
            return Ok(false);
        };
        matched_right[target] = true;
        threads[index] = Some(target);
    }
    for (candidate, matched) in right.threads.iter().zip(&matched_right) {
        driver::work(owner, 1)?;
        if candidate.alive && !matched {
            return Ok(false);
        }
    }
    let mut parallels = driver::reserve(left.parallels.len(), 8, owner)?;
    parallels.resize(left.parallels.len(), None);
    let mut used = driver::reserve(right.parallels.len(), 1, owner)?;
    used.resize(right.parallels.len(), false);
    for (index, parallel) in left.parallels.iter().enumerate() {
        driver::work(owner, 1)?;
        if !parallel.alive {
            continue;
        }
        let Some(parent) = threads.get(parallel.parent.0).copied().flatten() else {
            return Ok(false);
        };
        let mut target = None;
        for (at, candidate) in right.parallels.iter().enumerate() {
            driver::work(owner, 1)?;
            if !candidate.alive || used[at] {
                continue;
            }
            if candidate.parent.0 == parent
                && candidate.node == parallel.node
                && candidate.ordinal == parallel.ordinal
                && candidate.joined == parallel.joined
            {
                target = Some(at);
                break;
            }
        }
        let Some(target) = target else {
            return Ok(false);
        };
        used[target] = true;
        parallels[index] = Some(target);
        let candidate = &right.parallels[target];
        if candidate.children.len() != parallel.children.len() {
            return Ok(false);
        }
        for (child, candidate) in parallel.children.iter().zip(&candidate.children) {
            driver::work(owner, 1)?;
            // Retired children cannot execute again. Their completed footprint
            // and transfer facts live in Summary, not this runtime index.
            match threads.get(child.0).copied().flatten() {
                Some(mapped) if mapped != candidate.0 => return Ok(false),
                None if right
                    .threads
                    .get(candidate.0)
                    .is_some_and(|thread| thread.alive) =>
                {
                    return Ok(false)
                }
                _ => {}
            }
        }
    }
    for (parallel, used) in right.parallels.iter().zip(&used) {
        driver::work(owner, 1)?;
        if parallel.alive && !used {
            return Ok(false);
        }
    }
    let (keep_messages, keep_deliveries) = native.concrete_identity_labels(left, right)?;
    let mut left_roots = Vec::new();
    let mut right_roots = Vec::new();
    let mut root = |left: ProducerIndex, right: ProducerIndex| -> Result<(), Stop> {
        super::witness::reserve_one(&mut left_roots, owner, 8)?;
        super::witness::reserve_one(&mut right_roots, owner, 8)?;
        left_roots.push(left);
        right_roots.push(right);
        Ok(())
    };
    for (index, mapped) in threads.iter().enumerate() {
        let Some(mapped) = mapped else {
            continue;
        };
        let left = &left.threads[index];
        let right = &right.threads[*mapped];
        if left.branch != right.branch
            || !left
                .control
                .same_position(&right.control, keep_messages, owner)?
        {
            return Ok(false);
        }
        match (left.parent, right.parent) {
            (None, None) => {}
            (Some(left), Some(right))
                if parallels.get(left.0).copied().flatten() == Some(right.0) => {}
            _ => return Ok(false),
        }
        if !status_matches(left.status, right.status, &parallels) {
            return Ok(false);
        }
        root(left.start, right.start)?;
        root(left.over, right.over)?;
        match (left.trigger, right.trigger) {
            (Some(left), Some(right)) => {
                if !binding(left, right, &mut root)? {
                    return Ok(false);
                }
            }
            (None, None) => {}
            _ => return Ok(false),
        }
        if left.captures.len() != right.captures.len() {
            return Ok(false);
        }
        for (left, right) in left.captures.iter().zip(&right.captures) {
            driver::work(owner, 1)?;
            if !binding(*left, *right, &mut root)? {
                return Ok(false);
            }
        }
        let mut left_bindings = left.bindings.entries(owner)?;
        let mut right_bindings = right.bindings.entries(owner)?;
        loop {
            driver::work(owner, 1)?;
            match (left_bindings.next(), right_bindings.next()) {
                (None, None) => break,
                (Some((left_node, left)), Some((right_node, right))) => {
                    if left_node != right_node || !binding(left, right, &mut root)? {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
        }
    }
    if !super::lifecycle::equivalent_instances(&left.lifecycle, &right.lifecycle, owner, &mut root)?
    {
        return Ok(false);
    }
    // Named-receive closure reads the latest actual send disposition. It is
    // additional proof state even when that send's old binder has retired.
    if left.sends.entries().len() != right.sends.entries().len() {
        return Ok(false);
    }
    for (start, node, produced) in left.sends.entries() {
        let mut mapped_start = None;
        for (index, thread) in left.threads.iter().enumerate() {
            driver::work(owner, 1)?;
            if thread.alive && thread.start == *start {
                let Some(mapped) = threads[index] else {
                    return Ok(false);
                };
                mapped_start = Some(right.threads[mapped].start);
                break;
            }
        }
        let Some(mapped_start) = mapped_start else {
            return Ok(false);
        };
        if right.sends.outcome(mapped_start, *node, owner)? != Some(*produced) {
            return Ok(false);
        }
        root(*start, mapped_start)?;
    }
    if !left.queues.match_key_roots(
        &right.queues,
        keep_messages,
        keep_deliveries,
        owner,
        &mut root,
    )? {
        return Ok(false);
    }
    drop(root);
    let Some(bijection) = provenance::root_bijection(&left_roots, &right_roots, owner)? else {
        return Ok(false);
    };
    for (left, right) in &bijection {
        if !producers.same_root_data(*left, *right)? {
            return Ok(false);
        }
    }
    if !producers
        .ancestry_shape(&left_roots)?
        .equivalent(&producers.ancestry_shape(&right_roots)?, owner)?
    {
        return Ok(false);
    }
    left.summary
        .equivalent(&right.summary, &threads, &parallels, native, producers)
}

fn status_matches(left: Status, right: Status, parallels: &[Option<usize>]) -> bool {
    match (left, right) {
        (Status::Running, Status::Running)
        | (Status::Complete, Status::Complete)
        | (Status::Cancelled, Status::Cancelled) => true,
        (Status::Waiting(left), Status::Waiting(right)) => {
            parallels.get(left.0).copied().flatten() == Some(right.0)
        }
        _ => false,
    }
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
