// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite warning transfer for one fixed hypothetical final sharing set.
//!
//! Native locations/endpoints stay in their original owner. The production
//! summary uses interned references to those ORIGINAL data; the full-history
//! witness uses borrowed native references through the same transfer kernel.

use fsl_foundation::budget::DiagnosticBudget;

use super::admission::ProjectionStop;
use super::driver::{reserve, work};
use super::witness::Thread;

#[derive(Clone, Copy)]
pub(super) enum Step<L, E> {
    None,
    Acquire,
    Load { location: L, endpoint: E },
    Store { location: L, endpoint: E },
}

/// Pending loads are a set: a repeated identical load has the same response
/// to every future acquire/store as its existing member. No actual endpoint
/// or native occurrence label is changed by this private transfer state.
pub(super) struct Transfer<L, E> {
    pending: Vec<(Thread, L, E)>,
    pairs: Vec<(E, E)>,
}

impl<L: Copy + Eq, E: Copy + Eq> Transfer<L, E> {
    pub(super) fn new() -> Self {
        Self {
            pending: Vec::new(),
            pairs: Vec::new(),
        }
    }

    pub(super) fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        let mut pending = reserve(self.pending.len(), 256 + 24, owner)?;
        pending.extend_from_slice(&self.pending);
        let mut pairs = reserve(self.pairs.len(), 256 + 16, owner)?;
        pairs.extend_from_slice(&self.pairs);
        Ok(Self { pending, pairs })
    }

    pub(super) fn advance(
        &mut self,
        thread: Thread,
        step: Step<L, E>,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        match step {
            Step::None => {}
            Step::Acquire => {
                work(owner, self.pending.len())?;
                self.pending.retain(|(held, _, _)| *held != thread);
            }
            Step::Load { location, endpoint } => {
                for (held, loaded, previous) in &self.pending {
                    work(owner, 1)?;
                    if *held == thread && *loaded == location && *previous == endpoint {
                        return Ok(());
                    }
                }
                super::witness::reserve_one(&mut self.pending, owner, 256 + 24)?;
                self.pending.push((thread, location, endpoint));
            }
            Step::Store { location, endpoint } => {
                for (held, loaded, load) in &self.pending {
                    work(owner, 1)?;
                    if *held != thread || *loaded == location {
                        continue;
                    }
                    let mut present = false;
                    for (left, right) in &self.pairs {
                        work(owner, 1)?;
                        if left == load && *right == endpoint {
                            present = true;
                            break;
                        }
                    }
                    if !present {
                        super::witness::reserve_one(&mut self.pairs, owner, 256 + 16)?;
                        self.pairs.push((*load, endpoint));
                    }
                }
            }
        }
        Ok(())
    }

    /// Closed child threads have no future store; their pending loads cannot
    /// escape to a parent or sibling. Already established pairs remain.
    pub(super) fn retire(
        &mut self,
        thread: Thread,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        self.advance(thread, Step::Acquire, owner)
    }

    pub(super) fn equivalent(
        &self,
        other: &Self,
        owner: &DiagnosticBudget,
        map_thread: impl Fn(Thread) -> Option<Thread>,
        map_location: impl Fn(L) -> Option<L>,
        map_endpoint: impl Fn(E) -> Option<E>,
    ) -> Result<bool, ProjectionStop> {
        if self.pending.len() != other.pending.len() || self.pairs.len() != other.pairs.len() {
            return Ok(false);
        }
        for (thread, location, endpoint) in &self.pending {
            let (Some(thread), Some(location), Some(endpoint)) = (
                map_thread(*thread),
                map_location(*location),
                map_endpoint(*endpoint),
            ) else {
                return Ok(false);
            };
            let mut present = false;
            for (held, loaded, previous) in &other.pending {
                work(owner, 1)?;
                if *held == thread && *loaded == location && *previous == endpoint {
                    present = true;
                    break;
                }
            }
            if !present {
                return Ok(false);
            }
        }
        for (load, store) in &self.pairs {
            let (Some(load), Some(store)) = (map_endpoint(*load), map_endpoint(*store)) else {
                return Ok(false);
            };
            let mut present = false;
            for (left, right) in &other.pairs {
                work(owner, 1)?;
                if *left == load && *right == store {
                    present = true;
                    break;
                }
            }
            if !present {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn pairs(&self) -> &[(E, E)] {
        &self.pairs
    }

    pub(super) fn pending(&self) -> &[(Thread, L, E)] {
        &self.pending
    }
}

/// One case for every possible FINAL sharing selection, including selections
/// that only later native records establish. Classifying only today's shared
/// set would lose old loads which a later sibling write makes shared.
pub(super) struct SharingCases {
    cases: Vec<Case>,
    locations: usize,
}

struct Case {
    selected: Vec<bool>,
    transfer: Transfer<usize, usize>,
}

impl SharingCases {
    pub(super) fn new(owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        let mut cases = reserve(1, 256, owner)?;
        cases.push(Case {
            selected: Vec::new(),
            transfer: Transfer::new(),
        });
        Ok(Self {
            cases,
            locations: 0,
        })
    }

    pub(super) fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        let mut cases = super::driver::capacity(self.cases.len(), owner)?;
        for case in &self.cases {
            let mut selected = reserve(case.selected.len(), 1, owner)?;
            selected.extend_from_slice(&case.selected);
            let ready = Case {
                selected,
                transfer: case.transfer.copy(owner)?,
            };
            super::driver::push_ready(&mut cases, ready, 256, owner)?;
        }
        Ok(Self {
            cases,
            locations: self.locations,
        })
    }

    /// Register a genuinely new original location BEFORE consuming the first
    /// record that touches it. Previous records touch only older columns, so
    /// both extensions of each final-sharing case have the same prior transfer.
    pub(super) fn add_location(&mut self, owner: &DiagnosticBudget) -> Result<(), ProjectionStop> {
        let previous = self.cases.len();
        let locations = self
            .locations
            .checked_add(1)
            .ok_or_else(super::driver::overflow)?;
        previous
            .checked_mul(2)
            .ok_or_else(super::driver::overflow)?;
        for index in 0..previous {
            work(owner, 1)?;
            let transfer = self.cases[index].transfer.copy(owner)?;
            let mut selected = reserve(locations, 1, owner)?;
            selected.extend_from_slice(&self.cases[index].selected);
            selected.push(true);
            owner.retain(1).map_err(ProjectionStop::Owned)?;
            self.cases[index]
                .selected
                .try_reserve_exact(1)
                .map_err(|_| super::driver::allocation::<bool>(locations))?;
            self.cases[index].selected.push(false);
            super::witness::reserve_one(&mut self.cases, owner, 256)?;
            self.cases.push(Case { selected, transfer });
        }
        self.locations = locations;
        Ok(())
    }

    /// Resolve the current record against EACH hypothetical final sharing set
    /// with the original effective-access classifier, then advance that case.
    pub(super) fn observe<E: From<ProjectionStop>>(
        &mut self,
        thread: Thread,
        owner: &DiagnosticBudget,
        mut classify: impl FnMut(&[bool]) -> Result<Step<usize, usize>, E>,
    ) -> Result<(), E> {
        for case in &mut self.cases {
            work(owner, 1)?;
            case.transfer
                .advance(thread, classify(&case.selected)?, owner)?;
        }
        Ok(())
    }

    pub(super) fn retire(
        &mut self,
        thread: Thread,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        for case in &mut self.cases {
            work(owner, 1)?;
            case.transfer.retire(thread, owner)?;
        }
        Ok(())
    }

    pub(super) fn equivalent(
        &self,
        other: &Self,
        locations: &[usize],
        endpoints: &[usize],
        threads: &[Option<usize>],
        owner: &DiagnosticBudget,
    ) -> Result<bool, ProjectionStop> {
        if self.locations != other.locations
            || self.cases.len() != other.cases.len()
            || locations.len() != self.locations
        {
            return Ok(false);
        }
        for case in &self.cases {
            let mut matching = None;
            for candidate in &other.cases {
                let mut same = true;
                for (index, selected) in case.selected.iter().enumerate() {
                    work(owner, 1)?;
                    if candidate.selected.get(locations[index]) != Some(selected) {
                        same = false;
                        break;
                    }
                }
                if same {
                    matching = Some(candidate);
                    break;
                }
            }
            let Some(candidate) = matching else {
                return Ok(false);
            };
            if !case.transfer.equivalent(
                &candidate.transfer,
                owner,
                |thread| threads.get(thread.0).copied().flatten().map(Thread),
                |location| locations.get(location).copied(),
                |endpoint| endpoints.get(endpoint).copied(),
            )? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn selected(
        &self,
        actual: &[bool],
        owner: &DiagnosticBudget,
    ) -> Result<&Transfer<usize, usize>, super::driver::Stop> {
        if actual.len() != self.locations {
            return Err(crate::simulation::protocol::ProtocolRefusal::fault(
                "a-final-sharing-selection-has-every-location",
            )
            .into());
        }
        for case in &self.cases {
            work(
                owner,
                self.locations
                    .checked_add(1)
                    .ok_or_else(super::driver::overflow)?,
            )?;
            if case.selected == actual {
                return Ok(&case.transfer);
            }
        }
        Err(crate::simulation::protocol::ProtocolRefusal::fault(
            "a-final-sharing-selection-has-its-transfer-case",
        )
        .into())
    }
}
