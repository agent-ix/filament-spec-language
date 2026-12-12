// SPDX-License-Identifier: AGPL-3.0-or-later
//! Timed helpers used by the producer and checker. The exact clock walks in
//! this module are checker items; producer explorations derive their own.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::timed::CheckedClockConstraint;
use filament_checked::model::timed::CheckedClockGuardPart;
use filament_checked::model::timed::CheckedClockWritten;
use filament_checked::model::timed::ClockPlaceStep;
use filament_exact::Rational;
use fsl_eval::simulation::model::TimedSystem;
use ix_trace_rs::implements;

/// Every atomic clock constraint the checked timed model compares with: each
/// guard part's, those of each quantifier family below it (FR-230 "Family
/// parts"), and each time invariant's bounds. This is the checker's walk,
/// independent of each producer's traversal (ADR-026 CF-6).
#[implements("FR-245-AC-2")]
#[doc(hidden)]
pub fn clock_constraints<'a>(
    timed: &'a TimedSystem<'_, '_>,
) -> Vec<&'a CheckedClockConstraint> {
    clock_constraints_with_budget(timed, &mut |_, _| Ok::<(), std::convert::Infallible>(()))
        .unwrap_or_else(|never| match never {})
}

/// The existing constraint walk with a borrowed caller work/storage admission.
#[implements("FR-245-AC-2", "FR-921-AC-33", "FSpec-FR-725-AC-19")]
#[doc(hidden)]
pub fn clock_constraints_with_budget<'a, E>(
    timed: &'a TimedSystem<'_, '_>,
    admit: &mut impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<Vec<&'a CheckedClockConstraint>, E> {
    let model = timed.model();
    let mut parts: Vec<&CheckedClockGuardPart> = Vec::new();
    for guard in model.guards() {
        admit(
            1,
            guard
                .parts()
                .len()
                .saturating_mul(std::mem::size_of::<&CheckedClockGuardPart>()),
        )?;
        parts.extend(guard.parts());
    }
    let mut found = Vec::new();
    let mut next = 0;
    while let Some(part) = parts.get(next).copied() {
        next += 1;
        admit(
            1,
            part.clocks()
                .len()
                .saturating_mul(std::mem::size_of::<&CheckedClockConstraint>()),
        )?;
        found.extend(part.clocks());
        for family in part.families() {
            admit(
                1,
                family
                    .parts()
                    .len()
                    .saturating_mul(std::mem::size_of::<&CheckedClockGuardPart>()),
            )?;
            parts.extend(family.parts());
        }
    }
    for invariant in model.invariants() {
        admit(
            1,
            invariant
                .bounds()
                .len()
                .saturating_mul(std::mem::size_of::<&CheckedClockConstraint>()),
        )?;
        found.extend(invariant.bounds());
    }
    Ok(found)
}

/// Every constant the model compares a clock with or sets one to: each of
/// [`clock_constraints`]'s bounds and each reset's value.
#[doc(hidden)]
pub fn model_constants<'a>(timed: &'a TimedSystem<'_, '_>) -> Vec<&'a Rational> {
    clock_constraints(timed)
        .into_iter()
        .map(|constraint| constraint.bound())
        .chain(
            timed
                .model()
                .resets()
                .iter()
                .flat_map(|resets| resets.resets())
                .map(|reset| reset.value()),
        )
        .collect()
}

/// Raise each clock field's entry of `largest`, indexed by
/// [`filament_checked::model::timed::ClockId`], to the entry of every field its value
/// reaches through collection writes (FR-230 "Collection-valued writes"):
/// the constants of the field a value is carried into are compared with it.
/// This is the checker's reading of the writes, independent of each producer
/// (ADR-026 CF-6).
#[implements("FR-245-AC-2")]
#[doc(hidden)]
pub fn follow_carries<T: Clone + Ord>(timed: &TimedSystem<'_, '_>, largest: &mut [T]) {
    follow_carries_with_budget(timed, largest, &mut |_, _| {
        Ok::<(), std::convert::Infallible>(())
    })
    .unwrap_or_else(|never| match never {})
}

/// Backward provenance closure in the existing checker owner, using the
/// original caller's admission before every worklist/map allocation.
#[implements("FR-245-AC-2", "FR-921-AC-33", "FSpec-FR-725-AC-19")]
#[doc(hidden)]
pub fn follow_carries_with_budget<T: Clone + Ord, E>(
    timed: &TimedSystem<'_, '_>,
    largest: &mut [T],
    admit: &mut impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<(), E> {
    let model = timed.model();
    let mut slotted: Vec<(usize, &str, Vec<Option<&ClockPlaceStep>>)> = Vec::new();
    for (id, field) in model.clock_fields() {
        admit(1, 0)?;
        if let [ClockPlaceStep::Field(collection), ClockPlaceStep::Slot(_), below @ ..] =
            field.path()
        {
            admit(
                0,
                std::mem::size_of::<(usize, &str, Vec<Option<&ClockPlaceStep>>)>().saturating_add(
                    below
                        .len()
                        .saturating_mul(std::mem::size_of::<Option<&ClockPlaceStep>>()),
                ),
            )?;
            slotted.push((
                id.index(),
                collection.as_str(),
                below
                    .iter()
                    .map(|step| (!matches!(step, ClockPlaceStep::Slot(_))).then_some(step))
                    .collect(),
            ));
        }
    }
    let mut written_into: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for write in model.resets().iter().flat_map(|resets| resets.writes()) {
        admit(1, std::mem::size_of::<&CheckedClockWritten>())?;
        let mut pending = vec![write.written()];
        while let Some(written) = pending.pop() {
            admit(1, 0)?;
            match written {
                CheckedClockWritten::Field { field, .. } => {
                    admit(
                        0,
                        2_usize
                            .saturating_mul(std::mem::size_of::<&str>())
                            .saturating_add(std::mem::size_of::<BTreeSet<&str>>())
                            .saturating_add(128),
                    )?;
                    written_into
                        .entry(field.as_str())
                        .or_default()
                        .insert(write.field());
                }
                CheckedClockWritten::Element(_) | CheckedClockWritten::Fresh(_) => {}
                CheckedClockWritten::Literal { occurrences, .. } => {
                    admit(
                        0,
                        occurrences
                            .len()
                            .saturating_mul(std::mem::size_of::<&CheckedClockWritten>()),
                    )?;
                    pending.extend(occurrences);
                }
                CheckedClockWritten::Filter(inner)
                | CheckedClockWritten::Flatten(inner)
                | CheckedClockWritten::Convert(inner) => {
                    admit(0, std::mem::size_of::<&CheckedClockWritten>())?;
                    pending.push(inner);
                }
                CheckedClockWritten::Map { source, body } => {
                    admit(
                        0,
                        2_usize.saturating_mul(std::mem::size_of::<&CheckedClockWritten>()),
                    )?;
                    pending.extend([&**source, &**body]);
                }
            }
        }
    }
    admit(
        0,
        slotted.len().saturating_mul(std::mem::size_of::<usize>()),
    )?;
    let mut pending: Vec<usize> = (0..slotted.len()).collect();
    while let Some(next) = pending.pop() {
        admit(1, std::mem::size_of::<T>())?;
        let Some((into, collection, below)) = slotted.get(next) else {
            continue;
        };
        let Some(value) = largest.get(*into).cloned() else {
            continue;
        };
        for (at, (from, source, source_below)) in slotted.iter().enumerate() {
            admit(
                1_usize
                    .saturating_add(below.len())
                    .saturating_add(source_below.len()),
                0,
            )?;
            let carried = source_below == below
                && written_into
                    .get(source)
                    .is_some_and(|targets| targets.contains(collection));
            if !carried {
                continue;
            }
            if let Some(entry) = largest.get_mut(*from) {
                if *entry < value {
                    admit(
                        0,
                        std::mem::size_of::<T>().saturating_add(std::mem::size_of::<usize>()),
                    )?;
                    *entry = value.clone();
                    pending.push(at);
                }
            }
        }
    }
    Ok(())
}
