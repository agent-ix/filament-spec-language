// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite final-sharing transfer of ONE actually generated joint history.

use ix_trace_rs::implements;

use fsl_foundation::budget::DiagnosticBudget;

use super::admission::ProjectionStop;
use super::driver::{self, ParallelIndex, ThreadIndex};
use super::native::{Effect, Kind, Native};
use super::producer::Producers;
use super::transfer::{SharingCases, Step};
use super::witness::{self, Branch};
use crate::simulation::footprint::Location;
use crate::simulation::protocol::ProtocolRefusal;

/// Pins an ORIGINAL immutable footprint; no cloned Location or typed value is
/// made to register a private index. Native equality is separately funded.
struct HeldLocation {
    effect: Effect,
    write: bool,
    offset: usize,
}
impl HeldLocation {
    fn get(&self, owner: &DiagnosticBudget) -> Result<&Location, driver::Stop> {
        driver::work(
            owner,
            self.offset.checked_add(1).ok_or_else(driver::overflow)?,
        )?;
        let locations = if self.write {
            &self.effect.data().footprint.writes
        } else {
            &self.effect.data().footprint.reads
        };
        locations.iter().nth(self.offset).ok_or_else(|| {
            ProtocolRefusal::fault("a-summary-location-borrows-its-original-footprint").into()
        })
    }
    #[implements("FR-226-AC-13")]
    fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        Ok(Self {
            effect: self.effect.copy(owner)?,
            write: self.write,
            offset: self.offset,
        })
    }
}
struct BranchFootprint {
    parallel: ParallelIndex,
    branch: usize,
    reads: Vec<usize>,
    writes: Vec<usize>,
}

/// Locations and endpoints are interned only by their funded native equality.
/// Distinct producer/start/queue evidence stays in the joint configuration;
/// this structure summarizes warning transfer, not producer compatibility.
pub(super) struct Summary {
    locations: Vec<HeldLocation>,
    endpoints: Vec<Effect>,
    actual: Vec<bool>,
    cases: SharingCases,
    branches: Vec<BranchFootprint>,
}
impl Summary {
    pub(super) fn new(owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        Ok(Self {
            locations: Vec::new(),
            endpoints: Vec::new(),
            actual: Vec::new(),
            cases: SharingCases::new(owner)?,
            branches: Vec::new(),
        })
    }

    /// Lend the original locations held by surviving transfer/sharing facts.
    /// The collector uses their native keys as liveness roots, without copying
    /// a Location or reconstructing any population/reference identity.
    pub(super) fn visit_locations<'summary, E: From<ProjectionStop>>(
        &'summary self,
        owner: &DiagnosticBudget,
        mut visit: impl FnMut(&'summary Location) -> Result<(), E>,
    ) -> Result<(), E> {
        for held in &self.locations {
            driver::work(owner, 1)?;
            let locations = if held.write {
                &held.effect.data().footprint.writes
            } else {
                &held.effect.data().footprint.reads
            };
            // The complete native footprint remains alive in Effect. Visiting
            // all its keys also keeps sibling native fields valid during GC.
            for location in locations {
                driver::work(owner, 1)?;
                visit(location)?;
            }
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        let mut locations = driver::capacity(self.locations.len(), owner)?;
        for location in &self.locations {
            let ready = location.copy(owner)?;
            driver::push_ready(&mut locations, ready, 256 + 24, owner)?;
        }
        let mut endpoints = driver::capacity(self.endpoints.len(), owner)?;
        for endpoint in &self.endpoints {
            let ready = endpoint.copy(owner)?;
            driver::push_ready(&mut endpoints, ready, 8, owner)?;
        }
        let mut actual = driver::reserve(self.actual.len(), 1, owner)?;
        actual.extend_from_slice(&self.actual);
        let mut branches = driver::capacity(self.branches.len(), owner)?;
        for branch in &self.branches {
            let mut reads = driver::reserve(branch.reads.len(), 8, owner)?;
            reads.extend_from_slice(&branch.reads);
            let mut writes = driver::reserve(branch.writes.len(), 8, owner)?;
            writes.extend_from_slice(&branch.writes);
            let ready = BranchFootprint {
                parallel: branch.parallel,
                branch: branch.branch,
                reads,
                writes,
            };
            driver::push_ready(&mut branches, ready, 256 + 16, owner)?;
        }
        Ok(Self {
            locations,
            endpoints,
            actual,
            branches,
            cases: self.cases.copy(owner)?,
        })
    }

    #[implements("FR-226-AC-13")]
    fn intern_location(
        &mut self,
        effect: &Effect,
        write: bool,
        offset: usize,
        native: &Native<'_, '_, '_>,
        producers: &mut Producers<'_>,
    ) -> Result<usize, driver::Stop> {
        let locations = if write {
            &effect.data().footprint.writes
        } else {
            &effect.data().footprint.reads
        };
        driver::work(
            native.owner,
            offset.checked_add(1).ok_or_else(driver::overflow)?,
        )?;
        let wanted = locations
            .iter()
            .nth(offset)
            .ok_or_else(|| ProtocolRefusal::fault("a-record-location-has-its-native-index"))?;
        for (index, held) in self.locations.iter().enumerate() {
            if native.locations_equal(held.get(native.owner)?, wanted, producers)? {
                return Ok(index);
            }
        }
        self.cases.add_location(native.owner)?;
        driver::capacity_room(&mut self.locations, 1, native.owner)?;
        driver::capacity_room(&mut self.actual, 1, native.owner)?;
        let effect = effect.copy(native.owner)?;
        let index = self.locations.len();
        let ready = HeldLocation {
            effect,
            write,
            offset,
        };
        driver::push_ready(&mut self.locations, ready, 256 + 24, native.owner)?;
        driver::push_ready(&mut self.actual, false, 1, native.owner)?;
        Ok(index)
    }

    #[implements("FR-226-AC-13")]
    fn endpoint(
        &mut self,
        effect: &Effect,
        native: &Native<'_, '_, '_>,
    ) -> Result<Option<usize>, driver::Stop> {
        let Kind::Attempt { transition, .. } = &effect.data().kind else {
            return Ok(None);
        };
        for (index, held) in self.endpoints.iter().enumerate() {
            let Kind::Attempt {
                transition: previous,
                ..
            } = &held.data().kind
            else {
                return Err(
                    ProtocolRefusal::fault("a-summary-endpoint-is-a-native-attempt").into(),
                );
            };
            if native.transitions_equal(previous, transition)? {
                return Ok(Some(index));
            }
        }
        let ready = effect.copy(native.owner)?;
        let index = self.endpoints.len();
        driver::push_ready(&mut self.endpoints, ready, 8, native.owner)?;
        Ok(Some(index))
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn observe(
        &mut self,
        thread: ThreadIndex,
        lineage: &[Branch],
        ra: bool,
        effect: &Effect,
        native: &Native<'_, '_, '_>,
        producers: &mut Producers<'_>,
    ) -> Result<(), driver::Stop> {
        let mut reads = driver::capacity(effect.data().footprint.reads.len(), native.owner)?;
        for offset in 0..effect.data().footprint.reads.len() {
            let ready = self.intern_location(effect, false, offset, native, producers)?;
            driver::push_ready(&mut reads, ready, 8, native.owner)?;
        }
        let mut writes = driver::capacity(effect.data().footprint.writes.len(), native.owner)?;
        for offset in 0..effect.data().footprint.writes.len() {
            let ready = self.intern_location(effect, true, offset, native, producers)?;
            driver::push_ready(&mut writes, ready, 8, native.owner)?;
        }
        // Remember exactly the native weak-branch footprint unions. A later
        // sibling can establish sharing of a previously local access.
        for step in lineage {
            for held in &self.branches {
                driver::work(native.owner, 1)?;
                if held.parallel.0 != step.parallel.0 || held.branch == step.branch {
                    continue;
                }
                for (writers, touches) in [
                    (&writes, &held.reads),
                    (&writes, &held.writes),
                    (&held.writes, &reads),
                    (&held.writes, &writes),
                ] {
                    for written in writers {
                        for touched in touches {
                            if native.location_affects(
                                self.locations[*written].get(native.owner)?,
                                self.locations[*touched].get(native.owner)?,
                                producers,
                            )? {
                                self.actual[*written] = true;
                                self.actual[*touched] = true;
                            }
                        }
                    }
                }
            }
            let mut index = None;
            for (at, held) in self.branches.iter().enumerate() {
                driver::work(native.owner, 1)?;
                if held.parallel.0 == step.parallel.0 && held.branch == step.branch {
                    index = Some(at);
                    break;
                }
            }
            let index = if let Some(index) = index {
                index
            } else {
                witness::reserve_one(&mut self.branches, native.owner, 256 + 16)?;
                let index = self.branches.len();
                self.branches.push(BranchFootprint {
                    parallel: ParallelIndex(step.parallel.0),
                    branch: step.branch,
                    reads: Vec::new(),
                    writes: Vec::new(),
                });
                index
            };
            let BranchFootprint {
                reads: held_reads,
                writes: held_writes,
                ..
            } = &mut self.branches[index];
            for (source, target) in [(&reads, held_reads), (&writes, held_writes)] {
                for location in source {
                    insert(target, *location, native.owner)?;
                }
            }
        }
        let endpoint = self.endpoint(effect, native)?;
        let locations = &self.locations;
        self.cases
            .observe(witness::Thread(thread.0), native.owner, |selection| {
                (|| -> Result<Step<usize, usize>, driver::Stop> {
                    let mut shared = driver::capacity(selection.len(), native.owner)?;
                    for (index, selected) in selection.iter().enumerate() {
                        driver::work(native.owner, 1)?;
                        if *selected {
                            let ready = locations[index].get(native.owner)?;
                            driver::push_ready(&mut shared, ready, 8, native.owner)?;
                        }
                    }
                    let record = witness::Record {
                        thread: witness::Thread(thread.0),
                        lineage,
                        ra,
                        reads: &effect.data().footprint.reads,
                        writes: &effect.data().footprint.writes,
                        effect: match &effect.data().kind {
                            Kind::Attempt {
                                transition,
                                ordering,
                                unchanged,
                            } => witness::Effect::Attempt {
                                transition,
                                ordering: *ordering,
                                unchanged,
                            },
                            Kind::Fence(ordering) => witness::Effect::Fence(*ordering),
                            Kind::Reader => witness::Effect::Reader,
                        },
                    };
                    let step = witness::classify_using(
                        &record,
                        &shared,
                        0,
                        native.owner,
                        &mut |left, right| native.locations_equal(left, right, producers),
                    )
                    .map_err(driver::Stop::Witness)?;
                    Ok(match step {
                        Step::None => Step::None,
                        Step::Acquire => Step::Acquire,
                        Step::Load { location, .. } | Step::Store { location, .. } => {
                            let mut selected = None;
                            for (index, held) in locations.iter().enumerate() {
                                if native.locations_equal(
                                    held.get(native.owner)?,
                                    location,
                                    producers,
                                )? {
                                    selected = Some(index);
                                    break;
                                }
                            }
                            let location = selected.ok_or_else(|| {
                                ProtocolRefusal::fault("a-transfer-location-is-interned")
                            })?;
                            let endpoint = endpoint.ok_or_else(|| {
                                ProtocolRefusal::fault("an-access-transfer-has-its-native-endpoint")
                            })?;
                            if matches!(step, Step::Load { .. }) {
                                Step::Load { location, endpoint }
                            } else {
                                Step::Store { location, endpoint }
                            }
                        }
                    })
                })()
            })
    }

    pub(super) fn retire(
        &mut self,
        thread: ThreadIndex,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        self.cases.retire(witness::Thread(thread.0), owner)
    }

    pub(super) fn retire_parallel(
        &mut self,
        parallel: ParallelIndex,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        driver::work(owner, self.branches.len())?;
        self.branches.retain(|branch| branch.parallel != parallel);
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn equivalent(
        &self,
        other: &Self,
        threads: &[Option<usize>],
        parallels: &[Option<usize>],
        native: &Native<'_, '_, '_>,
        producers: &mut Producers<'_>,
    ) -> Result<bool, driver::Stop> {
        if self.locations.len() != other.locations.len()
            || self.endpoints.len() != other.endpoints.len()
            || self.branches.len() != other.branches.len()
        {
            return Ok(false);
        }
        let mut locations = driver::capacity(self.locations.len(), native.owner)?;
        for (index, location) in self.locations.iter().enumerate() {
            let mut target = None;
            for (at, candidate) in other.locations.iter().enumerate() {
                if native.locations_equal(
                    location.get(native.owner)?,
                    candidate.get(native.owner)?,
                    producers,
                )? {
                    target = Some(at);
                    break;
                }
            }
            let Some(target) = target else {
                return Ok(false);
            };
            driver::work(native.owner, locations.len())?;
            if locations.contains(&target) || self.actual[index] != other.actual[target] {
                return Ok(false);
            }
            driver::push_ready(&mut locations, target, 8, native.owner)?;
        }
        let mut endpoints = driver::capacity(self.endpoints.len(), native.owner)?;
        for index in 0..self.endpoints.len() {
            let mut target = None;
            for at in 0..other.endpoints.len() {
                if native.transitions_equal(self.transition(index)?, other.transition(at)?)? {
                    target = Some(at);
                    break;
                }
            }
            let Some(target) = target else {
                return Ok(false);
            };
            driver::work(native.owner, endpoints.len())?;
            if endpoints.contains(&target) {
                return Ok(false);
            }
            driver::push_ready(&mut endpoints, target, 8, native.owner)?;
        }
        if !self
            .cases
            .equivalent(&other.cases, &locations, &endpoints, threads, native.owner)?
        {
            return Ok(false);
        }
        for branch in &self.branches {
            let Some(parallel) = parallels.get(branch.parallel.0).copied().flatten() else {
                return Ok(false);
            };
            let mut matched = false;
            for candidate in &other.branches {
                driver::work(native.owner, 1)?;
                if candidate.parallel.0 != parallel || candidate.branch != branch.branch {
                    continue;
                }
                if mapped_set(&branch.reads, &candidate.reads, &locations, native.owner)?
                    && mapped_set(&branch.writes, &candidate.writes, &locations, native.owner)?
                {
                    matched = true;
                    break;
                }
            }
            if !matched {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn pairs(
        &self,
        owner: &DiagnosticBudget,
    ) -> Result<&[(usize, usize)], driver::Stop> {
        Ok(self.cases.selected(&self.actual, owner)?.pairs())
    }

    pub(super) fn transition(
        &self,
        endpoint: usize,
    ) -> Result<&filament_semantic_value::model_transition::ModelTransition, driver::Stop> {
        let Some(Kind::Attempt { transition, .. }) = self
            .endpoints
            .get(endpoint)
            .map(|effect| &effect.data().kind)
        else {
            return Err(ProtocolRefusal::fault(
                "a-transfer-endpoint-retains-its-original-transition",
            )
            .into());
        };
        Ok(transition)
    }
}
fn insert(
    target: &mut Vec<usize>,
    value: usize,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    for held in target.iter() {
        driver::work(owner, 1)?;
        if *held == value {
            return Ok(());
        }
    }
    witness::reserve_one(target, owner, 8)?;
    target.push(value);
    Ok(())
}

fn mapped_set(
    left: &[usize],
    right: &[usize],
    mapping: &[usize],
    owner: &DiagnosticBudget,
) -> Result<bool, ProjectionStop> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for value in left {
        let Some(mapped) = mapping.get(*value) else {
            return Ok(false);
        };
        driver::work(owner, right.len())?;
        if !right.contains(mapped) {
            return Ok(false);
        }
    }
    Ok(true)
}
