// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original timed past tracking and future obligation branches at one letter.

use super::{
    copy_guard, free_slot, has_slot, joins, lower_fail, lower_ok, meets, open, past_value_funded,
    region, upper_fail, upper_ok, Atom, AutomatonError, Branch, Config, Funding, Letter, Node,
    PastCase, PastExpr, PlaceConstraint, Region, Shape, TimedClaim, TimedClaimError, Window,
};

impl TimedClaim {
    /// The past trackers' cases at a position reading `letter`.
    pub(super) fn past_cases(
        &self,
        config: &Config,
        letter: Letter,
        funding: Funding<'_, '_>,
    ) -> Result<Vec<PastCase>, TimedClaimError> {
        let mut cases = Vec::new();
        funding.push(
            &mut cases,
            PastCase {
                guard: Vec::new(),
                values: Vec::new(),
                seen: Vec::new(),
                held: Vec::new(),
                witnesses: Vec::new(),
                resets: Vec::new(),
            },
        )?;
        for (at, tracker) in self.trackers.iter().enumerate() {
            funding.work(1)?;
            let mut next = Vec::new();
            for case in cases {
                funding.work(1)?;
                if let (Shape::Blocks(capacity), Some(window), Some(clock)) =
                    (tracker.shape, &tracker.window, tracker.clock)
                {
                    let witness =
                        past_value_funded(&tracker.witness, letter, &case.values, funding)?;
                    let guard = past_value_funded(&tracker.guard, letter, &case.values, funding)?;
                    let previous = match (config.started && guard, config.witnesses.get(at)) {
                        (true, Some(slots)) => slots.as_slice(),
                        _ => &[],
                    };
                    for (mut case, slots, value) in
                        witness_blocks(window, clock, capacity, previous, witness, case, funding)?
                    {
                        funding.push(&mut case.values, value)?;
                        funding.push(&mut case.seen, false)?;
                        funding.push(&mut case.held, false)?;
                        funding.push(&mut case.witnesses, slots)?;
                        funding.push(&mut next, case)?;
                    }
                    continue;
                }
                let mut case = case;
                funding.push(&mut case.witnesses, Vec::new())?;
                if tracker.origin && config.started {
                    // Read at position 0 only.
                    funding.push(&mut case.values, false)?;
                    funding.push(&mut case.seen, false)?;
                    funding.push(&mut case.held, false)?;
                    funding.push(&mut next, case)?;
                    continue;
                }
                let witness = past_value_funded(&tracker.witness, letter, &case.values, funding)?;
                let guard = past_value_funded(&tracker.guard, letter, &case.values, funding)?;
                let previous = config.started && config.seen.get(at).copied().unwrap_or(false);
                if let (Some(window), Some(clock)) = (
                    tracker.window.as_ref().filter(|window| open(window)),
                    tracker.clock,
                ) {
                    let held = config.started && config.held.get(at).copied().unwrap_or(false);
                    funding.extend(
                        &mut next,
                        open_tracker_cases(
                            case,
                            window,
                            clock,
                            OpenRead {
                                settles: matches!(tracker.guard, PastExpr::Const(true)),
                                held,
                                previous,
                                guard,
                                witness,
                            },
                            funding,
                        )?,
                    )?;
                    continue;
                }
                funding.push(&mut case.held, false)?;
                if witness {
                    funding.push(
                        &mut case.values,
                        tracker.window.as_ref().is_none_or(Window::contains_zero),
                    )?;
                    funding.push(&mut case.seen, true)?;
                    if let Some(clock) = tracker.clock {
                        funding.include(&mut case.resets, clock)?;
                    }
                    funding.push(&mut next, case)?;
                } else if !guard || !previous {
                    funding.push(&mut case.values, false)?;
                    funding.push(&mut case.seen, false)?;
                    funding.push(&mut next, case)?;
                } else {
                    match (&tracker.window, tracker.clock) {
                        (Some(window), Some(clock)) => {
                            for (inside, part) in [(true, Region::In), (false, Region::After)] {
                                let Some(constraints) = region(window, clock, part, funding)?
                                else {
                                    continue;
                                };
                                let mut case = case.copied(funding)?;
                                funding.extend(&mut case.guard, constraints)?;
                                funding.push(&mut case.values, inside)?;
                                // An expired witness stays expired.
                                funding.push(&mut case.seen, inside)?;
                                funding.push(&mut next, case)?;
                            }
                        }
                        _ => {
                            funding.push(&mut case.values, true)?;
                            funding.push(&mut case.seen, true)?;
                            funding.push(&mut next, case)?;
                        }
                    }
                }
            }
            cases = next;
        }
        Ok(cases)
    }

    /// The branches of a position from `config` under the past `case`.
    pub(super) fn branches(
        &self,
        config: &Config,
        case: &PastCase,
        letter: Letter,
        funding: Funding<'_, '_>,
    ) -> Result<Vec<Branch>, TimedClaimError> {
        let mut now = Vec::new();
        if !config.started {
            funding.push(&mut now, self.root)?;
        }
        let start = Branch {
            guard: copy_guard(&case.guard, funding)?,
            resets: funding.copy(&case.resets)?,
            pending: Vec::new(),
            blocks: Vec::new(),
            started: Vec::new(),
            discharged: Vec::new(),
            witnessed: Vec::new(),
            now,
        };
        let mut branches = Vec::new();
        funding.push(&mut branches, start)?;
        // The pending instances, each in its clock's region.
        for &node in &config.pending {
            funding.work(1)?;
            let (left, right, window, until) = match self.nodes.get(node) {
                Some(Node::Until {
                    left,
                    right,
                    window,
                }) => (*left, *right, window.as_ref(), true),
                Some(Node::Release {
                    left,
                    right,
                    window,
                }) => (*left, *right, window.as_ref(), false),
                _ => {
                    return Err(AutomatonError::Invariant {
                        invariant: "timed-claim-pending-is-temporal",
                    }
                    .into())
                }
            };
            let mut regions = Vec::new();
            if let (Some(window), Some(clock)) = (window, self.clock_funded(node, funding)?) {
                for part in [Region::Before, Region::In, Region::After] {
                    if let Some(guard) = region(window, clock, part, funding)? {
                        funding.push(&mut regions, (part, guard))?;
                    }
                }
            } else {
                funding.push(&mut regions, (Region::In, Vec::new()))?;
            }
            let lower_only = window.is_some_and(open);
            let mut next = Vec::new();
            for branch in branches {
                for (part, constraints) in &regions {
                    let mut base = branch.copied(funding)?;
                    funding.extend(&mut base.guard, copy_guard(constraints, funding)?)?;
                    // FR-1034: an open-window `until` keeps its newest
                    // instance, which implies the older ones; a run that keeps
                    // it pending at a position holding its right operand
                    // fulfils it. Every instance it superseded is then
                    // discharged on a time-divergent run (EN-6's divergence
                    // set), as its left operand holds at every later
                    // position and the right one infinitely often.
                    if until && lower_only && *part != Region::After {
                        let mut witness = base.copied(funding)?;
                        funding.push(&mut witness.now, left)?;
                        funding.push(&mut witness.now, right)?;
                        funding.include(&mut witness.pending, node)?;
                        funding.include(&mut witness.witnessed, node)?;
                        funding.push(&mut next, witness)?;
                    }
                    match (until, part) {
                        (true, Region::After) => {}
                        (true, Region::Before) => {
                            let mut keep = base;
                            funding.push(&mut keep.now, left)?;
                            funding.include(&mut keep.pending, node)?;
                            funding.push(&mut next, keep)?;
                        }
                        (true, Region::In) => {
                            let mut discharge = base.copied(funding)?;
                            funding.push(&mut discharge.now, right)?;
                            funding.include(&mut discharge.discharged, node)?;
                            funding.push(&mut next, discharge)?;
                            let mut keep = base;
                            funding.push(&mut keep.now, left)?;
                            funding.include(&mut keep.pending, node)?;
                            funding.push(&mut next, keep)?;
                        }
                        (false, Region::After) => funding.push(&mut next, base)?,
                        (false, before_or_in) => {
                            if *before_or_in == Region::In {
                                funding.push(&mut base.now, right)?;
                            }
                            let mut escape = base.copied(funding)?;
                            funding.push(&mut escape.now, left)?;
                            funding.push(&mut next, escape)?;
                            let mut keep = base;
                            funding.include(&mut keep.pending, node)?;
                            funding.push(&mut next, keep)?;
                        }
                    }
                }
            }
            branches = next;
        }
        let mut branches = self.resume_blocks(config, branches, funding)?;
        // The formulas the position must satisfy.
        let mut done = Vec::new();
        while let Some(mut branch) = branches.pop() {
            funding.work(1)?;
            let Some(node) = branch.now.pop() else {
                funding.push(&mut done, branch)?;
                continue;
            };
            match self.nodes.get(node) {
                Some(Node::Const(true)) => funding.push(&mut branches, branch)?,
                Some(Node::Const(false)) | None => {}
                Some(Node::Lit { atom, positive }) => {
                    if letter.holds(Atom::new(*atom)?) == *positive {
                        funding.push(&mut branches, branch)?;
                    }
                }
                Some(Node::Past { tracker, positive }) => {
                    if case.values.get(*tracker).copied() == Some(*positive) {
                        funding.push(&mut branches, branch)?;
                    }
                }
                Some(Node::And(left, right)) => {
                    funding.push(&mut branch.now, *left)?;
                    funding.push(&mut branch.now, *right)?;
                    funding.push(&mut branches, branch)?;
                }
                Some(Node::Or(left, right)) => {
                    let mut other = branch.copied(funding)?;
                    funding.push(&mut branch.now, *left)?;
                    funding.push(&mut other.now, *right)?;
                    funding.push(&mut branches, branch)?;
                    funding.push(&mut branches, other)?;
                }
                Some(Node::Until { left, .. } | Node::Release { left, .. })
                    if matches!(self.shape_funded(node, funding)?, Shape::Blocks(_)) =>
                {
                    // A block-shaped start, once per position.
                    if !funding.include(&mut branch.started, node)? {
                        funding.push(&mut branches, branch)?;
                        continue;
                    }
                    let left = *left;
                    let (_, _, window, until, base) = self.blocked(node, funding)?;
                    let Shape::Blocks(capacity) = self.shape_funded(node, funding)? else {
                        continue;
                    };
                    let slots = funding.slots(&branch.blocks, node)?;
                    // A start's window misses 0, so it reads nothing now.
                    if !until {
                        let mut escape = branch.copied(funding)?;
                        funding.push(&mut escape.now, left)?;
                        funding.push(&mut branches, escape)?;
                    } else {
                        funding.push(&mut branch.now, left)?;
                    }
                    let newest = slots
                        .last()
                        .map(|slot| (base + 2 * slot, base + 2 * slot + 1));
                    let free = free_slot(slots, capacity, funding)?;
                    let mut fresh = branch.copied(funding)?;
                    if let Some((first, last)) = newest {
                        let mut join = branch;
                        let overlap = if until {
                            joins(window, first, funding)?
                        } else {
                            meets(window, last, true, funding)?
                        };
                        funding.push(&mut join.guard, overlap)?;
                        funding.include(&mut join.resets, last)?;
                        funding.push(&mut branches, join)?;
                        if !until {
                            funding.push(&mut fresh.guard, meets(window, last, false, funding)?)?;
                        }
                    }
                    if let Some(slot) = free {
                        funding.keep_slot(&mut fresh.blocks, node, slot)?;
                        funding.include(&mut fresh.resets, base + 2 * slot)?;
                        funding.include(&mut fresh.resets, base + 2 * slot + 1)?;
                        funding.push(&mut branches, fresh)?;
                    }
                }
                Some(Node::Until {
                    left,
                    right,
                    window,
                }) => {
                    if window.as_ref().is_none_or(Window::contains_zero) {
                        let mut now = branch.copied(funding)?;
                        funding.push(&mut now.now, *right)?;
                        funding.push(&mut branches, now)?;
                    }
                    funding.push(&mut branch.now, *left)?;
                    // With an upper end from a closed 0 the older instance
                    // implies the one started now; with no upper end the one
                    // started now implies the older (FR-1034), so it is kept
                    // and its clock reset.
                    let newest = window.as_ref().is_some_and(open);
                    if newest || !funding.contains(&branch.pending, node)? {
                        funding.include(&mut branch.pending, node)?;
                        if let Some(clock) = self.clock_funded(node, funding)? {
                            funding.include(&mut branch.resets, clock)?;
                        }
                    }
                    funding.push(&mut branches, branch)?;
                }
                Some(Node::Release {
                    left,
                    right,
                    window,
                }) => {
                    if window.as_ref().is_none_or(Window::contains_zero) {
                        funding.push(&mut branch.now, *right)?;
                    }
                    let mut escape = branch.copied(funding)?;
                    funding.push(&mut escape.now, *left)?;
                    funding.push(&mut branches, escape)?;
                    // With an upper end the instance started now implies an
                    // older one; with no upper end the older implies it
                    // (FR-1034), so the older keeps its clock.
                    let oldest = window.as_ref().is_some_and(open);
                    if !(oldest && funding.contains(&branch.pending, node)?) {
                        if let Some(clock) = self.clock_funded(node, funding)? {
                            funding.include(&mut branch.resets, clock)?;
                        }
                    }
                    funding.include(&mut branch.pending, node)?;
                    funding.push(&mut branches, branch)?;
                }
            }
        }
        Ok(done)
    }
}

impl TimedClaim {
    /// Extend each branch with its original pending blocks in oldest-first order.
    fn resume_blocks(
        &self,
        config: &Config,
        mut branches: Vec<Branch>,
        funding: Funding<'_, '_>,
    ) -> Result<Vec<Branch>, TimedClaimError> {
        // The pending blocks, oldest first.
        for (node, slots) in &config.blocks {
            funding.work(1)?;
            let node = *node;
            let (left, right, window, until, base) = self.blocked(node, funding)?;
            for &slot in slots {
                let (first, last) = (base + 2 * slot, base + 2 * slot + 1);
                let mut next = Vec::new();
                for branch in branches {
                    let keep = |mut branch: Branch| {
                        funding.keep_slot(&mut branch.blocks, node, slot)?;
                        Ok::<_, TimedClaimError>(branch)
                    };
                    if until {
                        // Alive while its first start's window lasts; it
                        // may be discharged where its last start's window
                        // has begun.
                        let mut alive = branch;
                        funding.extend(&mut alive.guard, upper_ok(window, first, funding)?)?;
                        let mut discharge = alive.copied(funding)?;
                        funding.extend(&mut discharge.guard, lower_ok(window, last, funding)?)?;
                        push_now(&mut discharge, right, funding)?;
                        funding.push(&mut next, discharge)?;
                        push_now(&mut alive, left, funding)?;
                        funding.push(&mut next, keep(alive)?)?;
                    } else {
                        let before = lower_fail(window, first, funding)?;
                        let mut inside = lower_ok(window, first, funding)?;
                        funding.extend(&mut inside, upper_ok(window, last, funding)?)?;
                        for (guard, holds) in before
                            .map(|guard| (guard, false))
                            .into_iter()
                            .chain([(inside, true)])
                        {
                            let mut base = branch.copied(funding)?;
                            funding.extend(&mut base.guard, guard)?;
                            if holds {
                                push_now(&mut base, right, funding)?;
                            }
                            let mut escape = base.copied(funding)?;
                            push_now(&mut escape, left, funding)?;
                            funding.push(&mut next, escape)?;
                            funding.push(&mut next, keep(base)?)?;
                        }
                        // Past every start's window: done.
                        let mut after = branch;
                        funding.extend(&mut after.guard, lower_ok(window, first, funding)?)?;
                        funding.extend(&mut after.guard, upper_fail(window, last, funding)?)?;
                        funding.push(&mut next, after)?;
                    }
                }
                branches = next;
            }
        }
        Ok(branches)
    }

    /// A block-shaped node's operands, interval, kind (`until` or not) and
    /// first clock.
    fn blocked(
        &self,
        node: usize,
        funding: Funding<'_, '_>,
    ) -> Result<(usize, usize, &Window, bool, usize), TimedClaimError> {
        let broken = AutomatonError::Invariant {
            invariant: "timed-claim-block-has-interval-and-clock",
        };
        let base = self.clock_funded(node, funding)?.ok_or(broken)?;
        match self.nodes.get(node) {
            Some(Node::Until {
                left,
                right,
                window: Some(window),
            }) => Ok((*left, *right, window, true, base)),
            Some(Node::Release {
                left,
                right,
                window: Some(window),
            }) => Ok((*left, *right, window, false, base)),
            _ => Err(broken.into()),
        }
    }
}

/// Adds `node` to what the position must satisfy, once.
fn push_now(
    branch: &mut Branch,
    node: usize,
    funding: Funding<'_, '_>,
) -> Result<(), TimedClaimError> {
    if !has_slot(&branch.now, node, funding)? {
        funding.push(&mut branch.now, node)?;
    }
    Ok(())
}

/// A block-shaped tracker's cases at a position: from its blocks
/// `previous` (none when its guard failed now), each block before its
/// window (kept), in it (kept, the tracker holds) or past it (dropped);
/// then a witness now joins the newest block when their windows meet, or
/// begins a new one. Each case is the past case extended, the blocks after
/// the position and the tracker's value.
fn witness_blocks(
    window: &Window,
    base: usize,
    capacity: usize,
    previous: &[usize],
    witness: bool,
    case: PastCase,
    funding: Funding<'_, '_>,
) -> Result<Vec<(PastCase, Vec<usize>, bool)>, TimedClaimError> {
    let mut partial = Vec::new();
    funding.push(&mut partial, (case, Vec::new(), false))?;
    for &slot in previous {
        funding.work(1)?;
        let (first, last) = (base + 2 * slot, base + 2 * slot + 1);
        let mut next = Vec::new();
        for (case, slots, value) in partial {
            if let Some(guard) = lower_fail(window, first, funding)? {
                let mut before = (case.copied(funding)?, funding.copy(&slots)?, value);
                funding.extend(&mut before.0.guard, guard)?;
                funding.push(&mut before.1, slot)?;
                funding.push(&mut next, before)?;
            }
            let mut inside = (case.copied(funding)?, funding.copy(&slots)?, true);
            funding.extend(&mut inside.0.guard, lower_ok(window, first, funding)?)?;
            funding.extend(&mut inside.0.guard, upper_ok(window, last, funding)?)?;
            funding.push(&mut inside.1, slot)?;
            funding.push(&mut next, inside)?;
            let mut after = (case, slots, value);
            funding.extend(&mut after.0.guard, lower_ok(window, first, funding)?)?;
            funding.extend(&mut after.0.guard, upper_fail(window, last, funding)?)?;
            funding.push(&mut next, after)?;
        }
        partial = next;
    }
    if !witness {
        return Ok(partial);
    }
    let mut found = Vec::new();
    for (case, slots, value) in partial {
        let mut fresh = (case.copied(funding)?, funding.copy(&slots)?, value);
        if let Some(&newest) = slots.last() {
            let last = base + 2 * newest + 1;
            let mut join = (case, slots, value);
            funding.push(&mut join.0.guard, meets(window, last, true, funding)?)?;
            funding.include(&mut join.0.resets, last)?;
            funding.push(&mut found, join)?;
            funding.push(&mut fresh.0.guard, meets(window, last, false, funding)?)?;
        }
        if let Some(slot) = free_slot(&fresh.1, capacity, funding)? {
            funding.push(&mut fresh.1, slot)?;
            funding.include(&mut fresh.0.resets, base + 2 * slot)?;
            funding.include(&mut fresh.0.resets, base + 2 * slot + 1)?;
            funding.push(&mut found, fresh)?;
        }
    }
    Ok(found)
}

/// What an open-window tracker reads at a position.
struct OpenRead {
    /// Its guard is `true`, so once its lower guard holds it stays true.
    settles: bool,
    /// It has settled true.
    held: bool,
    /// A candidate was live before the position.
    previous: bool,
    guard: bool,
    witness: bool,
}

/// The cases of `guard since[q, *] witness` at a position (FR-1034): one
/// clock from the earliest live candidate, a witness with the guard at every
/// later position. A false guard clears the candidate, and a witness then
/// starts a new one; a witness while one is live keeps its clock. The
/// operator is true where a candidate is live and its clock has reached the
/// lower end.
fn open_tracker_cases(
    case: PastCase,
    window: &Window,
    clock: usize,
    read: OpenRead,
    funding: Funding<'_, '_>,
) -> Result<Vec<PastCase>, TimedClaimError> {
    let mut case = case;
    if read.held {
        funding.push(&mut case.values, true)?;
        funding.push(&mut case.seen, true)?;
        funding.push(&mut case.held, true)?;
        let mut found = Vec::new();
        funding.push(&mut found, case)?;
        return Ok(found);
    }
    if read.previous && read.guard {
        let mut found = Vec::new();
        for (inside, part) in [(false, Region::Before), (true, Region::In)] {
            let Some(constraints) = region(window, clock, part, funding)? else {
                continue;
            };
            let mut case = case.copied(funding)?;
            funding.extend(&mut case.guard, constraints)?;
            funding.push(&mut case.values, inside)?;
            funding.push(&mut case.seen, true)?;
            funding.push(&mut case.held, inside && read.settles)?;
            funding.push(&mut found, case)?;
        }
        return Ok(found);
    }
    if read.witness {
        funding.push(&mut case.values, window.contains_zero())?;
        funding.push(&mut case.seen, true)?;
        funding.push(&mut case.held, false)?;
        funding.include(&mut case.resets, clock)?;
    } else {
        funding.push(&mut case.values, false)?;
        funding.push(&mut case.seen, false)?;
        funding.push(&mut case.held, false)?;
    }
    let mut found = Vec::new();
    funding.push(&mut found, case)?;
    Ok(found)
}
