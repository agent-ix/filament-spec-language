// SPDX-License-Identifier: AGPL-3.0-or-later
//! The memory of a past operator (ADR-018 SM-6, IV-3): the state an automaton
//! keeps so a past operator needs no unrolling.
//!
//! An operator with lower bound `a` is the operator with lower bound 0 read
//! `a` steps earlier (IV-3): at the last position whose distance back is
//! exactly `a`. The lower-bound-0 part keeps a [`PastAgeCounter`] for a closed
//! interval and one flag for an open one; the shift keeps the distances,
//! among `1..=a`, at which the lower-bound-0 part held at the last position
//! of the run of positions that distance back. Distances are measured from
//! the last position read and are kept as inclusive ranges, so a lower bound
//! as large as `u64::MAX` costs one range.
//!
//! A step that does not count (ADR-027 PB-3) leaves every distance where it
//! was: the new position joins the run of the position before it, the age
//! counter holds unless the operand is read, and the shift does not move.
//! When every step counts this is ADR-018's reading.

use crate::certificate::automaton::counters::PastAgeCounter;
use crate::certificate::automaton::dnf::Dnf;
use crate::certificate::automaton::formula::{PastKind, Window};
use crate::certificate::automaton::key::SubjectKind;
use crate::certificate::automaton::key_state::{
    DistanceBucket, HistoryOperand, PastMemory, PastOperator,
};

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-338-AC-6", "FR-338-AC-7")]
    fn checker_elementary_past_preserves_same_distance_order() {
        let past = Past::new(
            PastKind::Since,
            Window::Closed { lower: 1, upper: 2 },
            SubjectKind::Protocol,
        ).elementary();
        let after_plateau = |witnesses: [bool; 2]| {
            let mut memory = past.empty();
            for witness in witnesses {
                let (_, next) = past.step(&memory, CheckerPastStep {
                    guard: false,
                    witness,
                    counted: false,
                });
                memory = next;
            }
            past.step(&memory, CheckerPastStep {
                guard: true,
                witness: false,
                counted: true,
            })
        };
        let (erased, erased_memory) = after_plateau([true, false]);
        let (held, held_memory) = after_plateau([false, true]);
        assert!(!erased);
        assert!(held);
        assert_ne!(erased_memory, held_memory);
    }
}

struct CheckerPastStep {
    guard: bool,
    witness: bool,
    counted: bool,
}

/// The checked operand truths in one run of before-origin positions.
/// Offsets are measured back from the first real letter.
#[derive(Clone, Copy)]
pub(super) struct VirtualRun {
    pub(super) youngest: u64,
    pub(super) oldest: u64,
    pub(super) guard: bool,
    pub(super) witness: bool,
}

/// The lower-bound-0 part of a past operator.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Base {
    /// An open interval: whether the operator holds.
    Flag(bool),
    /// A closed interval: the positions since the operand last held.
    Age(PastAgeCounter),
}

/// What a past operator remembers of the positions already read.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Memory {
    base: Base,
    /// The distances back from the last position read, in `1..=lower`, at
    /// which the lower-bound-0 part held at the last position of the run
    /// that far back, as disjoint inclusive ranges in ascending order.
    ages: Vec<(u64, u64)>,
    /// Run-length encoded operand truth assignments retained for FR-338's
    /// structural past key. Distances are from the next position for
    /// ordinary history entries.
    pub(super) history: Vec<(u64, u64, bool, bool)>,
    /// Composed one-position updates by counted distance for protocol
    /// history entries. Distances are from the current distance-zero region.
    pub(super) buckets: Vec<(u64, u64, [bool; 2])>,
    /// The recurrence result before the oldest retained open-shift bucket.
    pub(super) tail: bool,
}

/// One case of a past operator's step: the letters that cause it, whether
/// the operator holds at the position read, and its memory afterwards.
#[derive(Debug)]
pub(super) struct Outcome {
    pub(super) condition: Dnf,
    pub(super) holds: bool,
    pub(super) guard: bool,
    pub(super) witness: bool,
    pub(super) next: Memory,
}

/// A past operator's kind and interval.
#[derive(Clone, Copy, Debug)]
pub(super) struct Past {
    kind: PastKind,
    subject: SubjectKind,
    lower: u64,
    /// The upper bound of the lower-bound-0 part; `None` for an open
    /// interval.
    bound: Option<u64>,
    /// The greatest retained distance for FR-338's general history forms.
    retained: Option<u64>,
    elementary: bool,
}

impl Past {
    pub(super) fn new(kind: PastKind, window: Window, subject: SubjectKind) -> Self {
        match window {
            Window::Closed { lower, upper } => Self {
                kind,
                subject,
                lower,
                bound: Some(upper.saturating_sub(lower)),
                retained: (lower != 0).then_some(upper),
                elementary: false,
            },
            Window::From { lower } => Self {
                kind,
                subject,
                lower,
                bound: None,
                retained: (lower != 0).then_some(lower),
                elementary: false,
            },
        }
    }

    pub(super) fn elementary(self) -> Self {
        Self { elementary: true, ..self }
    }

    /// Seed finite memory without materializing an entry per virtual position.
    /// The runs cover the finite lookback in youngest-to-oldest order.
    pub(super) fn seed_closed(self, runs: &[VirtualRun]) -> Memory {
        let mut memory = self.empty();
        if let Some(bound) = self.bound.filter(|_| self.lower == 0) {
            let mut age = None;
            for run in runs {
                if run.witness {
                    age = run.youngest.checked_sub(1);
                    break;
                }
                if self.kind == PastKind::Since && !run.guard {
                    break;
                }
            }
            memory.base = Base::Age(PastAgeCounter::from_age(bound, age));
        } else if self.subject == SubjectKind::Ordinary {
            memory.history = merged_history(runs.iter().map(|run| {
                (run.youngest, run.oldest, run.guard, run.witness)
            }).collect());
        } else {
            memory.buckets = merged_buckets(runs.iter().map(|run| {
                (run.youngest - 1, run.oldest - 1, self.transform(run.guard, run.witness))
            }).collect());
        }
        memory
    }

    /// The memory in the stationary history before position 0, where every
    /// atom reads false and so every operand is constant (FSpec FR-092);
    /// `witness` is the constant value of the operand that witnesses the
    /// operator.
    pub(super) fn stationary(self, guard: bool, witness: bool) -> Memory {
        let base = match self.bound {
            Some(bound) if witness => Base::Age(PastAgeCounter::new(bound).step(true)),
            Some(bound) => Base::Age(PastAgeCounter::new(bound)),
            None => Base::Flag(witness),
        };
        let ages = if witness && self.lower != 0 {
            vec![(1, self.lower)]
        } else {
            Vec::new()
        };
        let mut history = Vec::new();
        let mut buckets = Vec::new();
        if let Some(retained) = self.retained {
            if self.subject == SubjectKind::Ordinary {
                if self.elementary || guard || witness {
                    history.push((1, retained, guard, witness));
                }
            } else {
                let transform = self.transform(guard, witness);
                if self.elementary || transform != [false, true] {
                    buckets.push((0, retained, transform));
                }
            }
        }
        let tail = match base {
            Base::Flag(holds) => holds,
            Base::Age(counter) => counter.within_bound(),
        };
        Memory {
            base: if self.elementary && self.lower != 0 { Base::Flag(false) } else { base },
            ages: if self.elementary { Vec::new() } else { ages },
            history,
            buckets,
            tail,
        }
    }

    /// The history before position 0 for an unbounded past operator. Unlike
    /// a closed interval's false extension, an open interval only ranges over
    /// positions that exist in the trace, so its recurrence starts empty.
    pub(super) fn empty(self) -> Memory {
        Memory {
            base: Base::Flag(false),
            ages: Vec::new(),
            history: Vec::new(),
            buckets: Vec::new(),
            tail: false,
        }
    }

    /// The memory after one position at which the guard (the left operand of
    /// `since`) and the witness hold or not, reached by a step that
    /// `counted` or not, and whether the operator holds at that position.
    fn step(self, memory: &Memory, step: CheckerPastStep) -> (bool, Memory) {
        if self.elementary && self.lower != 0 {
            return self.step_elementary(memory, step);
        }
        let CheckerPastStep {
            guard,
            witness,
            counted,
        } = step;
        let previous = match memory.base {
            Base::Flag(held) => held,
            Base::Age(counter) => counter.within_bound(),
        };
        let base = match (self.kind, memory.base) {
            (PastKind::Once, Base::Age(counter)) => {
                Base::Age(counter.step_counted(witness, counted))
            }
            (PastKind::Once, Base::Flag(held)) => Base::Flag(held || witness),
            (PastKind::Since, Base::Age(counter)) => Base::Age(if witness {
                counter.step_counted(true, counted)
            } else if guard {
                counter.step_counted(false, counted)
            } else {
                // The guard broke every witness the counter was counting.
                self.bound.map_or(counter, PastAgeCounter::new)
            }),
            (PastKind::Since, Base::Flag(alive)) => Base::Flag(witness || (guard && alive)),
        };
        let part = match base {
            Base::Flag(holds) => holds,
            Base::Age(counter) => counter.within_bound(),
        };
        if self.lower == 0 {
            return (
                part,
                Memory {
                    base,
                    ages: Vec::new(),
                    history: memory.history.clone(),
                    buckets: memory.buckets.clone(),
                    tail: memory.tail,
                },
            );
        }
        let ages = if counted {
            // The run the last position ended is now one step back.
            let mut ages: Vec<(u64, u64)> = memory
                .ages
                .iter()
                .filter_map(|&(first, last)| {
                    let first = first.checked_add(1)?;
                    (first <= self.lower).then(|| (first, last.saturating_add(1).min(self.lower)))
                })
                .collect();
            if previous {
                ages.insert(0, (1, 1));
            }
            merged(ages)
        } else {
            memory.ages.clone()
        };
        let mut history = memory.history.clone();
        let mut buckets = memory.buckets.clone();
        let mut tail = memory.tail;
        if let Some(retained) = self.retained {
            if self.subject == SubjectKind::Ordinary && counted {
                for (first, last, _, _) in &mut history {
                    *first = first.saturating_add(1);
                    *last = last.saturating_add(1);
                }
                history.retain(|(first, _, _, _)| *first <= retained);
                for (_, last, _, _) in &mut history {
                    *last = (*last).min(retained);
                }
                if guard || witness {
                    history.push((1, 1, guard, witness));
                }
                history = merged_history(history);
            }
            if self.subject == SubjectKind::Protocol && counted {
                for (first, last, _) in &mut buckets {
                    *first = first.saturating_add(1);
                    *last = last.saturating_add(1);
                }
                let evicted: Vec<_> = buckets
                    .iter()
                    .filter(|(_, last, _)| *last > retained)
                    .map(|(_, _, transform)| *transform)
                    .collect();
                buckets.retain(|(first, _, _)| *first <= retained);
                for (_, last, _) in &mut buckets {
                    *last = (*last).min(retained);
                }
                for transform in evicted {
                    tail = apply(transform, tail);
                }
                let transform = self.transform(guard, witness);
                if transform != [false, true] {
                    buckets.insert(0, (0, 0, transform));
                }
                buckets = merged_buckets(buckets);
            } else if self.subject == SubjectKind::Protocol {
                let transform = self.transform(guard, witness);
                if let Some((index, &(_, last, previous))) = buckets
                    .iter()
                    .enumerate()
                    .find(|(_, (first, _, _))| *first == 0)
                {
                    let composed = compose(transform, previous);
                    buckets.remove(index);
                    if composed != [false, true] {
                        buckets.insert(0, (0, 0, composed));
                    }
                    if last > 0 {
                        buckets.push((1, last, previous));
                    }
                    buckets = merged_buckets(buckets);
                } else if transform != [false, true] {
                    buckets.insert(0, (0, 0, transform));
                }
            }
        }
        let holds = ages
            .iter()
            .any(|&(first, last)| first <= self.lower && self.lower <= last);
        (
            holds,
            Memory {
                base,
                ages,
                history,
                buckets,
                tail,
            },
        )
    }

    /// The general elementary history is the retained operand runs or
    /// composed distance buckets and the recurrence before that window.
    fn step_elementary(self, memory: &Memory, step: CheckerPastStep) -> (bool, Memory) {
        let retained = self.retained.unwrap_or(0);
        let mut next = self.empty();
        let mut tail = if self.bound.is_some() { false } else { memory.tail };
        let value = match self.subject {
            SubjectKind::Ordinary => {
                let mut value = tail;
                for &(first, last, guard, witness) in memory.history.iter().rev() {
                    let transform = self.transform(guard, witness);
                    if self.bound.is_none() && first <= retained && retained <= last {
                        tail = apply(transform, tail);
                    }
                    if last >= self.lower && first <= retained {
                        value = apply(transform, value);
                    }
                    if let Some(first) = first.checked_add(1).filter(|first| *first <= retained) {
                        next.history.push((first, last.saturating_add(1).min(retained), guard, witness));
                    }
                }
                next.history.push((1, 1, step.guard, step.witness));
                next.history = merged_history(next.history);
                value
            }
            SubjectKind::Protocol => {
                let delta = u64::from(step.counted);
                for &(first, last, transform) in memory.buckets.iter().rev() {
                    if self.bound.is_none() && last.checked_add(delta).is_none_or(|end| end > retained) {
                        tail = apply(transform, tail);
                    }
                    if let Some(first) = first.checked_add(delta).filter(|first| *first <= retained) {
                        next.buckets.push((first, last.saturating_add(delta).min(retained), transform));
                    }
                }
                let transform = self.transform(step.guard, step.witness);
                if let Some(index) = next.buckets.iter().position(|&(first, _, _)| first == 0) {
                    let (_, last, previous) = next.buckets.remove(index);
                    next.buckets.push((0, 0, compose(transform, previous)));
                    if last != 0 {
                        next.buckets.push((1, last, previous));
                    }
                } else {
                    next.buckets.push((0, 0, transform));
                }
                next.buckets = merged_buckets(next.buckets);
                next.buckets.iter().rev().filter(|(_, last, _)| *last >= self.lower)
                    .fold(tail, |value, &(_, _, transform)| apply(transform, value))
            }
        };
        next.tail = tail;
        (value, next)
    }

    fn transform(self, guard: bool, witness: bool) -> [bool; 2] {
        match self.kind {
            PastKind::Once => [witness, true],
            PastKind::Since => [witness, witness || guard],
        }
    }

    /// Every case of the step from `memory`, given the conditions under
    /// which the guard and the witness hold; the cases partition the letters.
    pub(super) fn outcomes(
        self,
        memory: &Memory,
        guard: Option<&Dnf>,
        witness: &Dnf,
        counted: bool,
    ) -> Vec<Outcome> {
        let guards = match guard {
            Some(guard) => vec![(true, guard.clone()), (false, guard.negate())],
            None => vec![(true, Dnf::always())],
        };
        let witnesses = [(true, witness.clone()), (false, witness.negate())];
        let records_history =
            self.subject == SubjectKind::Ordinary && self.lower != 0 && self.retained.is_some();
        let mut outcomes: Vec<Outcome> = Vec::new();
        for (guard_holds, guard_condition) in &guards {
            for (witness_holds, witness_condition) in &witnesses {
                let condition = guard_condition.and(witness_condition);
                if condition.is_never() {
                    continue;
                }
                let (holds, next) = self.step(
                    memory,
                    CheckerPastStep {
                        guard: *guard_holds,
                        witness: *witness_holds,
                        counted,
                    },
                );
                match outcomes.iter_mut().find(|seen| {
                    seen.holds == holds
                        && (!records_history
                            || (seen.guard == *guard_holds && seen.witness == *witness_holds))
                        && seen.next == next
                }) {
                    Some(seen) => seen.condition = seen.condition.or(&condition),
                    None => outcomes.push(Outcome {
                        condition,
                        holds,
                        guard: *guard_holds,
                        witness: *witness_holds,
                        next,
                    }),
                }
            }
        }
        outcomes
    }

    /// Encode this recurrence's history using FR-338's path-addressed form.
    pub(super) fn key_memory(
        self,
        memory: &Memory,
        path: &[u64],
        operator: PastOperator,
        subject: SubjectKind,
        max_key_bytes: u64,
    ) -> Result<PastMemory, crate::certificate::automaton::error::AutomatonError> {
        let dual = matches!(
            operator,
            PastOperator::Historically | PastOperator::Triggered
        );
        let source_truth = |value: bool| if dual { !value } else { value };
        let operand_paths = || {
            let positions = match operator {
                PastOperator::Once | PastOperator::Historically => &[0][..],
                PastOperator::Since | PastOperator::Triggered => &[0, 1][..],
            };
            positions
                .iter()
                .map(|position| {
                    let mut operand = path.to_vec();
                    operand.push(*position);
                    operand
                })
                .collect::<Vec<_>>()
        };
        let make_operands = |history: &[(u64, u64, bool, bool)]| {
            let paths = operand_paths();
            paths
                .into_iter()
                .enumerate()
                .map(|(index, path)| {
                    let operand_value = |guard: bool, witness: bool| {
                        if index == 0
                            && matches!(operator, PastOperator::Since | PastOperator::Triggered)
                        {
                            guard
                        } else {
                            witness
                        }
                    };
                    if self.elementary {
                        let ranges: Vec<_> = history.iter().filter_map(|&(first, last, guard, witness)| {
                            source_truth(operand_value(guard, witness)).then_some((first, last))
                        }).collect();
                        let count: u128 = ranges.iter().map(|&(first, last)| u128::from(last - first) + 1).sum();
                        if count.saturating_mul(4).saturating_add(1) > u128::from(max_key_bytes) {
                            return Err(crate::certificate::automaton::error::AutomatonError::KeyEncodingLimit {
                                limit: max_key_bytes,
                            });
                        }
                        let offsets = ranges.into_iter().flat_map(|(first, last)| first..=last).collect();
                        return Ok(HistoryOperand { path, offsets });
                    }
                    let internal_true: Vec<_> = history
                        .iter()
                        .filter_map(|(first, last, guard, witness)| {
                            operand_value(*guard, *witness).then_some((*first, *last))
                        })
                        .collect();
                    let true_count: u128 = internal_true
                        .iter()
                        .map(|(first, last)| u128::from(last - first) + 1)
                        .sum();
                    let retained = u128::from(self.retained.unwrap_or(0));
                    let count = if dual {
                        retained.saturating_sub(true_count)
                    } else {
                        true_count
                    };
                    // Every offset is a quoted decimal string (at least 3
                    // octets) and every following offset adds a comma.
                    // Refuse before materializing an impossible key.
                    if count.saturating_mul(4).saturating_add(1) > u128::from(max_key_bytes) {
                        return Err(crate::certificate::automaton::error::AutomatonError::KeyEncodingLimit {
                            limit: max_key_bytes,
                        });
                    }
                    let offsets = if dual {
                        let mut offsets =
                            Vec::with_capacity(usize::try_from(count).unwrap_or_default());
                        let mut next = 1;
                        for (first, last) in &internal_true {
                            if next < *first {
                                offsets.extend(next..*first);
                            }
                            next = last.saturating_add(1);
                        }
                        if next <= self.retained.unwrap_or(0) {
                            offsets.extend(next..=self.retained.unwrap_or(0));
                        }
                        offsets
                    } else {
                        internal_true
                            .iter()
                            .flat_map(|(first, last)| *first..=*last)
                            .collect()
                    };
                    Ok(HistoryOperand { path, offsets })
                })
                .collect::<Result<Vec<_>, _>>()
        };
        let source_transform = |transform: [bool; 2]| {
            if dual {
                [!transform[1], !transform[0]]
            } else {
                transform
            }
        };

        match (self.lower, self.bound, subject) {
            (0, None, _) => Ok(PastMemory::Flag {
                path: path.to_vec(),
                operator,
                value: if self.elementary && operator == PastOperator::Historically {
                    memory.value()
                } else {
                    source_truth(memory.value())
                },
            }),
            (0, Some(bound), _) => {
                let age = memory.age().map_or(u128::from(bound) + 1, u128::from);
                Ok(PastMemory::Age {
                    path: path.to_vec(),
                    operator,
                    age,
                })
            }
            (_, Some(_), SubjectKind::Ordinary) => Ok(PastMemory::History {
                path: path.to_vec(),
                operands: make_operands(&memory.history)?,
            }),
            (lower, None, SubjectKind::Ordinary) => Ok(PastMemory::ShiftHistory {
                path: path.to_vec(),
                operands: make_operands(&memory.history)?,
                tail: if self.elementary {
                    memory.tail ^ (operator == PastOperator::Triggered)
                } else {
                    source_truth(memory.age_at(lower))
                },
            }),
            (_, Some(_), SubjectKind::Protocol) => Ok(PastMemory::DistanceHistory {
                path: path.to_vec(),
                buckets: key_buckets(&memory.buckets, source_transform, max_key_bytes)?,
                tail: None,
            }),
            (_, None, SubjectKind::Protocol) => Ok(PastMemory::DistanceHistory {
                path: path.to_vec(),
                buckets: key_buckets(&memory.buckets, source_transform, max_key_bytes)?,
                tail: Some(source_truth(memory.tail)),
            }),
        }
    }
}

impl Memory {
    fn value(&self) -> bool {
        match self.base {
            Base::Flag(value) => value,
            Base::Age(counter) => counter.within_bound(),
        }
    }

    fn age(&self) -> Option<u64> {
        match self.base {
            Base::Age(counter) => counter.age(),
            Base::Flag(_) => None,
        }
    }

    fn age_at(&self, distance: u64) -> bool {
        self.ages
            .iter()
            .any(|(first, last)| *first <= distance && distance <= *last)
    }
}

fn apply(transform: [bool; 2], input: bool) -> bool {
    transform[usize::from(input)]
}

/// Compose the newer update after the older one.
fn compose(newer: [bool; 2], older: [bool; 2]) -> [bool; 2] {
    [apply(newer, older[0]), apply(newer, older[1])]
}

/// `ranges` as disjoint, non-adjacent inclusive ranges in ascending order.
fn merged(mut ranges: Vec<(u64, u64)>) -> Vec<(u64, u64)> {
    ranges.sort_unstable();
    let mut result: Vec<(u64, u64)> = Vec::with_capacity(ranges.len());
    for (first, last) in ranges {
        if let Some(previous) = result.last_mut() {
            if first <= previous.1.saturating_add(1) {
                previous.1 = previous.1.max(last);
                continue;
            }
        }
        result.push((first, last));
    }
    result
}

/// Merge adjacent ordinary-history runs with equal operand truths.
fn merged_history(mut runs: Vec<(u64, u64, bool, bool)>) -> Vec<(u64, u64, bool, bool)> {
    runs.sort_unstable_by_key(|(first, _, guard, witness)| (*guard, *witness, *first));
    let mut result: Vec<(u64, u64, bool, bool)> = Vec::with_capacity(runs.len());
    for (first, last, guard, witness) in runs {
        if let Some((_, previous_last, previous_guard, previous_witness)) = result.last_mut() {
            if *previous_guard == guard
                && *previous_witness == witness
                && first <= previous_last.saturating_add(1)
            {
                *previous_last = (*previous_last).max(last);
                continue;
            }
        }
        result.push((first, last, guard, witness));
    }
    result.sort_unstable_by_key(|(first, _, _, _)| *first);
    result
}

/// Merge adjacent protocol-distance buckets with the same transformation.
fn merged_buckets(mut buckets: Vec<(u64, u64, [bool; 2])>) -> Vec<(u64, u64, [bool; 2])> {
    buckets.sort_unstable_by_key(|(first, _, _)| *first);
    let mut result: Vec<(u64, u64, [bool; 2])> = Vec::with_capacity(buckets.len());
    for (first, last, transform) in buckets {
        if let Some((_, previous_last, previous_transform)) = result.last_mut() {
            if *previous_transform == transform && first <= previous_last.saturating_add(1) {
                *previous_last = (*previous_last).max(last);
                continue;
            }
        }
        result.push((first, last, transform));
    }
    result
}

/// Expand compressed protocol buckets only if their canonical form can fit.
fn key_buckets(
    runs: &[(u64, u64, [bool; 2])],
    source_transform: impl Fn([bool; 2]) -> [bool; 2],
    max_key_bytes: u64,
) -> Result<Vec<DistanceBucket>, crate::certificate::automaton::error::AutomatonError> {
    let count: u128 = runs
        .iter()
        .map(|(first, last, _)| u128::from(last - first) + 1)
        .sum();
    // `["0",[false,true]]` is 18 bytes; the outer array also needs its
    // separators. This lower bound avoids expanding an impossible key.
    if count.saturating_mul(18).saturating_add(2) > u128::from(max_key_bytes) {
        return Err(
            crate::certificate::automaton::error::AutomatonError::KeyEncodingLimit {
                limit: max_key_bytes,
            },
        );
    }
    Ok(runs
        .iter()
        .flat_map(|(first, last, transform)| {
            (*first..=*last).map(|distance| DistanceBucket {
                distance,
                transform: source_transform(*transform),
            })
        })
        .collect())
}
