// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite private ancestry profiles over the EXACT currently live roots.
//!
//! This is proof-key data only. Original producer records, native values,
//! reference origins and all concrete runtime identities remain unchanged.

use fsl_foundation::budget::DiagnosticBudget;

use super::admission::ProjectionStop;
use super::driver::{self, Stop};
use super::producer::{ProducerIndex, Site};
use super::witness::reserve_one;
use crate::simulation::protocol::ProtocolRefusal;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Availability {
    Produced,
    Rejected,
    Unvisited,
}

struct Profile {
    site: Site,
    availability: Vec<Availability>,
    /// Which live roots actually descend from this historical production.
    descendants: Vec<bool>,
}
struct Edge {
    child: usize,
    parent: usize,
    slot: usize,
}

pub(super) struct Shape {
    profiles: Vec<Profile>,
    edges: Vec<Edge>,
    roots: Vec<usize>,
}
impl Shape {
    pub(super) fn new(root_count: usize, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        Ok(Self {
            profiles: Vec::new(),
            edges: Vec::new(),
            roots: driver::capacity(root_count, owner)?,
        })
    }
    pub(super) fn intern(
        &mut self,
        site: Site,
        availability: &[Availability],
        descendants: &[bool],
        owner: &DiagnosticBudget,
    ) -> Result<usize, ProjectionStop> {
        for (index, held) in self.profiles.iter().enumerate() {
            driver::work(
                owner,
                availability
                    .len()
                    .checked_add(descendants.len())
                    .and_then(|n| n.checked_add(1))
                    .ok_or_else(driver::overflow)?,
            )?;
            if held.site == site
                && held.availability == availability
                && held.descendants == descendants
            {
                return Ok(index);
            }
        }
        let mut copy_availability = driver::reserve(availability.len(), 1, owner)?;
        copy_availability.extend_from_slice(availability);
        let mut copy_descendants = driver::reserve(descendants.len(), 1, owner)?;
        copy_descendants.extend_from_slice(descendants);
        reserve_one(&mut self.profiles, owner, 256 + 16)?;
        let index = self.profiles.len();
        self.profiles.push(Profile {
            site,
            availability: copy_availability,
            descendants: copy_descendants,
        });
        Ok(index)
    }
    pub(super) fn edge(
        &mut self,
        child: usize,
        parent: usize,
        slot: usize,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        for edge in &self.edges {
            driver::work(owner, 1)?;
            if edge.child == child && edge.parent == parent && edge.slot == slot {
                return Ok(());
            }
        }
        reserve_one(&mut self.edges, owner, 256 + 24)?;
        self.edges.push(Edge {
            child,
            parent,
            slot,
        });
        Ok(())
    }
    pub(super) fn root(
        &mut self,
        profile: usize,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        // The native root columns are ordered, including aliases. Recording
        // the profile is not permission to identify two distinct live roots.
        driver::push_ready(&mut self.roots, profile, 8, owner)
    }
    pub(super) fn equivalent(
        &self,
        other: &Self,
        owner: &DiagnosticBudget,
    ) -> Result<bool, ProjectionStop> {
        if self.roots.len() != other.roots.len()
            || self.profiles.len() != other.profiles.len()
            || self.edges.len() != other.edges.len()
        {
            return Ok(false);
        }
        let mut mapping = driver::capacity(self.profiles.len(), owner)?;
        for profile in &self.profiles {
            let mut matched = None;
            for (index, candidate) in other.profiles.iter().enumerate() {
                driver::work(
                    owner,
                    profile
                        .availability
                        .len()
                        .checked_add(profile.descendants.len())
                        .and_then(|n| n.checked_add(1))
                        .ok_or_else(driver::overflow)?,
                )?;
                if profile.site == candidate.site
                    && profile.availability == candidate.availability
                    && profile.descendants == candidate.descendants
                {
                    matched = Some(index);
                    break;
                }
            }
            let Some(index) = matched else {
                return Ok(false);
            };
            driver::push_ready(&mut mapping, index, 8, owner)?;
        }
        for (left, right) in self.roots.iter().zip(&other.roots) {
            driver::work(owner, 1)?;
            if mapping[*left] != *right {
                return Ok(false);
            }
        }
        for edge in &self.edges {
            let mut matched = false;
            for candidate in &other.edges {
                driver::work(owner, 1)?;
                if candidate.child == mapping[edge.child]
                    && candidate.parent == mapping[edge.parent]
                    && candidate.slot == edge.slot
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
}

/// Ordered live roots must already be paired by the ACTUAL native frame,
/// capture, queue and start columns. Enforce a bijection before comparing
/// their original typed values/origins; equal data never creates an alias.
pub(super) fn root_bijection(
    left: &[ProducerIndex],
    right: &[ProducerIndex],
    owner: &DiagnosticBudget,
) -> Result<Option<Vec<(ProducerIndex, ProducerIndex)>>, Stop> {
    if left.len() != right.len() {
        return Ok(None);
    }
    let mut paired = driver::capacity(left.len(), owner)?;
    for (left, right) in left.iter().zip(right) {
        let mut present = false;
        for (held_left, held_right) in &paired {
            driver::work(owner, 1)?;
            if held_left == left || held_right == right {
                if held_left != left || held_right != right {
                    return Ok(None);
                }
                present = true;
                break;
            }
        }
        if !present {
            driver::push_ready(&mut paired, (*left, *right), 16, owner)?;
        }
    }
    Ok(Some(paired))
}

pub(super) fn absent_profile() -> Stop {
    ProtocolRefusal::fault("a-live-root-has-its-original-ancestry-profile").into()
}
