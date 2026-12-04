// SPDX-License-Identifier: AGPL-3.0-or-later
//! Warning classification of ONE compatible, jointly generated history.

use std::collections::BTreeSet;

use filament_checked::model::protocol::AccessClass;
use filament_exact::{Charge, ChargePoint, Integer};
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::protocol::AccessOrdering;
use fsl_foundation::budget::DiagnosticBudget;

use super::admission::ProjectionStop;
use crate::simulation::footprint::Location;
use crate::simulation::model::ModelKeyError;
use crate::simulation::protocol::access::effective_access;
use fsl_foundation::diagnostic::LoadBufferingWarning;
type Warning = LoadBufferingWarning<ModelTransition>;
use crate::simulation::EncodingRefusal;

/// Private dynamic evidence identities; neither substitutes for a native
/// thread/parallel/instance ordinal. Reused native ordinals have distinct
/// evidence roots when they come from different actual starts or forks.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Thread(pub(super) usize);
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Parallel(pub(super) usize);
#[derive(Clone, Copy)]
pub(super) struct Branch {
    pub(super) parallel: Parallel,
    pub(super) branch: usize,
}

pub(super) enum Effect<'a> {
    Attempt {
        transition: &'a ModelTransition,
        ordering: Option<AccessOrdering>,
        /// Exact O-versus-actual-post comparisons, made per native outcome
        /// before any invocation-identity projection/deduplication.
        unchanged: &'a [Option<bool>],
    },
    Fence(AccessOrdering),
    Reader,
}

/// The driver owns these actual footprints and preserves their order on
/// each dynamic thread. A rejected producer contributes no Record at all.
/// Parent-thread records span nested forks; each child starts its own empty
/// pending set, and no child's pending loads are exported at its join.
pub(super) struct Record<'a> {
    pub(super) thread: Thread,
    pub(super) lineage: &'a [Branch],
    pub(super) ra: bool,
    pub(super) reads: &'a BTreeSet<Location>,
    pub(super) writes: &'a BTreeSet<Location>,
    pub(super) effect: Effect<'a>,
}

pub(super) enum WitnessStop {
    Comparison(super::native::Stop),
    Admission(ProjectionStop),
    /// A real RMW outcome lacks its required observed/post cell comparison.
    /// It must not be treated as a writing or no-write RMW by default.
    MissingEffect {
        record: usize,
    },
}
impl From<ProjectionStop> for WitnessStop {
    fn from(stop: ProjectionStop) -> Self {
        Self::Admission(stop)
    }
}

/// All records MUST belong to the same complete diagnostic configuration.
/// Alternative configurations are classified in separate invocations; only
/// their already established endpoint pairs may later be deduplicated.
pub(super) fn shapes(
    records: &[Record<'_>],
    owner: &DiagnosticBudget,
) -> Result<Vec<Warning>, WitnessStop> {
    let mut shared = Vec::<&Location>::new();
    for (index, left) in records.iter().enumerate() {
        for right in records.iter().skip(index + 1) {
            if !apart(left.lineage, right.lineage, owner)? {
                continue;
            }
            for (writes, touches) in [(left.writes, right), (right.writes, left)] {
                for written in writes {
                    for touched in touches.reads.iter().chain(touches.writes) {
                        work(owner, 1)?;
                        if written.affects(touched) {
                            add_shared(&mut shared, written, owner)?;
                            add_shared(&mut shared, touched, owner)?;
                        }
                    }
                }
            }
        }
    }
    let mut transfer = super::transfer::Transfer::new();
    for (index, record) in records.iter().enumerate() {
        let step = classify(record, &shared, index, owner)?;
        transfer.advance(record.thread, step, owner)?;
    }
    let mut found = Vec::new();
    for (load, store) in transfer.pairs() {
        add_pair(&mut found, load, store, owner)?;
    }
    Ok(found)
}

/// The original classifier for one record under its FINAL sharing selection.
/// Both full-history verification and the finite transfer table use this
/// exact effective-access rule; neither promotes Potential backing to sharing.
pub(super) fn classify<'locations, 'record>(
    record: &Record<'record>,
    shared: &[&'locations Location],
    index: usize,
    owner: &DiagnosticBudget,
) -> Result<super::transfer::Step<&'locations Location, &'record ModelTransition>, WitnessStop> {
    classify_using(record, shared, index, owner, &mut |left, right| {
        Ok(left == right)
    })
}

pub(super) fn classify_using<'locations, 'record>(
    record: &Record<'record>,
    shared: &[&'locations Location],
    index: usize,
    owner: &DiagnosticBudget,
    compare: &mut impl FnMut(&Location, &Location) -> Result<bool, super::native::Stop>,
) -> Result<super::transfer::Step<&'locations Location, &'record ModelTransition>, WitnessStop> {
    use super::transfer::Step;
    work(owner, 1)?;
    match &record.effect {
        Effect::Fence(ordering) if acquires(Some(*ordering)) => Ok(Step::Acquire),
        Effect::Attempt {
            transition,
            ordering,
            unchanged,
        } if record.ra => {
            let mut selected = None;
            for location in shared {
                let read = contains_using(record.reads, location, owner, compare)?;
                let write = contains_using(record.writes, location, owner, compare)?;
                if !read && !write {
                    continue;
                }
                if selected.is_some() {
                    return Ok(Step::None);
                }
                selected = Some((*location, read, write));
            }
            let Some((location, read, write)) = selected else {
                return Ok(Step::None);
            };
            if !matches!(location, Location::Field { .. }) {
                return Ok(Step::None);
            }
            let class = match (read, write) {
                (true, true) => AccessClass::Rmw,
                (true, false) => AccessClass::Load,
                (false, true) => AccessClass::Store,
                (false, false) => return Ok(Step::None),
            };
            let no_write = if class == AccessClass::Rmw {
                if unchanged.len() != record.writes.len() {
                    return Err(WitnessStop::MissingEffect { record: index });
                }
                let mut same = None;
                for (cell, selected) in record.writes.iter().zip(*unchanged) {
                    work(owner, 1)?;
                    if compare(cell, location).map_err(WitnessStop::Comparison)? {
                        same = *selected;
                        break;
                    }
                }
                same.ok_or(WitnessStop::MissingEffect { record: index })?
            } else {
                false
            };
            let (class, ordering) = effective_access(class, *ordering, no_write);
            Ok(match class {
                AccessClass::Load if acquires(ordering) => Step::Acquire,
                AccessClass::Load => Step::Load {
                    location,
                    endpoint: transition,
                },
                AccessClass::Store => Step::Store {
                    location,
                    endpoint: transition,
                },
                AccessClass::Local | AccessClass::Rmw => Step::None,
            })
        }
        Effect::Attempt { .. } | Effect::Fence(_) | Effect::Reader => Ok(Step::None),
    }
}

fn apart(
    left: &[Branch],
    right: &[Branch],
    owner: &DiagnosticBudget,
) -> Result<bool, ProjectionStop> {
    for first in left {
        for second in right {
            work(owner, 1)?;
            if first.parallel == second.parallel && first.branch != second.branch {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
fn contains_using(
    values: &BTreeSet<Location>,
    wanted: &Location,
    owner: &DiagnosticBudget,
    compare: &mut impl FnMut(&Location, &Location) -> Result<bool, super::native::Stop>,
) -> Result<bool, WitnessStop> {
    for value in values {
        work(owner, 1)?;
        if compare(value, wanted).map_err(WitnessStop::Comparison)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn add_shared<'a>(
    shared: &mut Vec<&'a Location>,
    location: &'a Location,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    for present in shared.iter() {
        work(owner, 1)?;
        if *present == location {
            return Ok(());
        }
    }
    reserve_one(shared, owner, 8)?;
    shared.push(location);
    Ok(())
}
pub(super) fn add_pair(
    found: &mut Vec<Warning>,
    load: &ModelTransition,
    store: &ModelTransition,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    for pair in found.iter() {
        let Warning::LoadBufferingShape {
            load: held_load,
            store: held_store,
        } = pair;
        let comparisons = transition_bytes(load)?
            .checked_add(transition_bytes(store)?)
            .and_then(|n| n.checked_add(transition_bytes(held_load).ok()?))
            .and_then(|n| n.checked_add(transition_bytes(held_store).ok()?))
            .ok_or_else(overflow)?;
        work(owner, usize::try_from(comparisons).map_err(|_| overflow())?)?;
        let Warning::LoadBufferingShape {
            load: held_load,
            store: held_store,
        } = pair;
        if held_load == load && held_store == store {
            return Ok(());
        }
    }
    // Projection is last: original native identities remain unchanged, and
    // every actual String/vector copy is paid before endpoint cloning.
    let bytes = transition_bytes(load)?
        .checked_add(transition_bytes(store)?)
        .and_then(|n| n.checked_add(256))
        .ok_or_else(overflow)?;
    reserve_one(found, owner, bytes)?;
    found.push(Warning::LoadBufferingShape {
        load: load.clone(),
        store: store.clone(),
    });
    Ok(())
}
fn transition_bytes(value: &ModelTransition) -> Result<u64, ProjectionStop> {
    let mut bytes = 256usize
        .checked_add(value.operation().len())
        .and_then(|n| n.checked_add(value.receiver().map_or(0, str::len)))
        .ok_or_else(overflow)?;
    for argument in value.arguments() {
        bytes = bytes
            .checked_add(8)
            .and_then(|n| n.checked_add(argument.len()))
            .ok_or_else(overflow)?;
    }
    u64::try_from(bytes).map_err(|_| overflow())
}
pub(super) fn reserve_one<T>(
    values: &mut Vec<T>,
    owner: &DiagnosticBudget,
    bytes: u64,
) -> Result<(), ProjectionStop> {
    owner.retain(bytes).map_err(ProjectionStop::Owned)?;
    let requested = values
        .len()
        .checked_add(1)
        .and_then(|n| n.checked_mul(std::mem::size_of::<T>()))
        .ok_or_else(overflow)?;
    values.try_reserve_exact(1).map_err(|_| {
        ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested,
        }))
    })
}
fn acquires(ordering: Option<AccessOrdering>) -> bool {
    matches!(
        ordering,
        Some(AccessOrdering::Acquire | AccessOrdering::AcqRel | AccessOrdering::SeqCst)
    )
}
fn work(owner: &DiagnosticBudget, units: usize) -> Result<(), ProjectionStop> {
    owner
        .charge(
            Charge::new(ChargePoint::GraphEdge)
                .work(Integer::from(u64::try_from(units).map_err(|_| overflow())?)),
        )
        .map_err(ProjectionStop::Owned)
}
fn overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}
