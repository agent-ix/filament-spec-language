// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selection work under the caller's preparation budget: the route's stop
//! before each step and a lease of the bytes a selection keeps.

use filament_contract_model::{
    CheckedNodeId, CheckedNodePathSegment, NativeJoinBudget, NativeJoinLocus,
};
use filament_exact::{NodeKey, PathSegmentView, StorageLease, Stop};
use fsl_package_base::wire_id::{try_structural_id, StructuralIdMaterializationError};
use fsl_replay::MonitorSubject;

use super::PlanAuthorityRefusal;

/// Borrows the original budget, whose bounds and storage owner are the
/// caller's route; holds the lease of the bytes this selection reserved.
pub(in crate::monitor_root) struct Charge<'budget> {
    pub(in crate::monitor_root) budget: &'budget mut NativeJoinBudget,
    pub(in crate::monitor_root) locus: NativeJoinLocus,
    held: Option<StorageLease>,
}

fn unrepresentable() -> Stop {
    Stop::Physical(filament_exact::PhysicalStop::Capacity {
        requested: filament_exact::Needed::Unrepresentable,
    })
}

impl<'budget> Charge<'budget> {
    pub(in crate::monitor_root) fn new(
        budget: &'budget mut NativeJoinBudget,
        locus: NativeJoinLocus,
    ) -> Self {
        Self {
            budget,
            locus,
            held: None,
        }
    }

    fn stopped(&self, stop: Stop) -> PlanAuthorityRefusal {
        PlanAuthorityRefusal::Stopped {
            stop,
            locus: self.locus,
        }
    }

    pub(in crate::monitor_root) fn node_id(
        &mut self,
        key: &NodeKey,
    ) -> Result<CheckedNodeId, PlanAuthorityRefusal> {
        match try_structural_id(key, self.budget, self.locus) {
            Ok(id) => Ok(id),
            Err(StructuralIdMaterializationError::Stopped { stop, locus }) => {
                Err(PlanAuthorityRefusal::Stopped { stop, locus })
            }
            Err(StructuralIdMaterializationError::Allocation(error)) => {
                Err(PlanAuthorityRefusal::Allocation(error))
            }
        }
    }

    /// Observe the route's stop before the next step.
    pub(in crate::monitor_root) fn poll(&mut self) -> Result<(), PlanAuthorityRefusal> {
        self.budget
            .bounds()
            .poll()
            .map_err(|stop| self.stopped(stop))
    }

    /// Reserve `bytes` more from the route's storage owner before they are
    /// allocated. The lease lives as long as this selection.
    pub(in crate::monitor_root) fn storage(
        &mut self,
        bytes: usize,
    ) -> Result<(), PlanAuthorityRefusal> {
        self.poll()?;
        let locus = self.locus;
        let stopped = |stop| PlanAuthorityRefusal::Stopped { stop, locus };
        let more = u64::try_from(bytes).map_err(|_| stopped(unrepresentable()))?;
        match self.held.as_mut() {
            Some(lease) => {
                let total = lease
                    .bytes()
                    .checked_add(more)
                    .ok_or_else(|| stopped(unrepresentable()))?;
                lease.resize(total).map_err(stopped)
            }
            None => {
                self.held = Some(self.budget.storage().reserve(more).map_err(stopped)?);
                Ok(())
            }
        }
    }

    pub(in crate::monitor_root) fn text(
        &mut self,
        left: &str,
        right: &str,
    ) -> Result<bool, PlanAuthorityRefusal> {
        self.poll()?;
        Ok(left == right)
    }

    pub(in crate::monitor_root) fn node(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<bool, PlanAuthorityRefusal> {
        let mut pending = Vec::new();
        let first = (left.view(), right.view());
        self.storage(std::mem::size_of_val(&first))?;
        pending.try_reserve(1)?;
        pending.push(first);
        loop {
            self.poll()?;
            let Some((left, right)) = pending.pop() else {
                return Ok(true);
            };
            if !self.text(left.package(), right.package())? || left.ordinal() != right.ordinal()
            {
                return Ok(false);
            }
            let (mut left, mut right) = (left.path(), right.path());
            loop {
                self.poll()?;
                match (left.next(), right.next()) {
                    (None, None) => break,
                    (Some(PathSegmentView::Text(left)), Some(PathSegmentView::Text(right))) => {
                        if !self.text(left, right)? {
                            return Ok(false);
                        }
                    }
                    (Some(PathSegmentView::Node(left)), Some(PathSegmentView::Node(right))) => {
                        let entry = (left, right);
                        if pending.len() == pending.capacity() {
                            self.storage(std::mem::size_of_val(&entry))?;
                            pending.try_reserve(1)?;
                        }
                        pending.push(entry);
                    }
                    _ => return Ok(false),
                }
            }
        }
    }

    /// Compare the original admitted identities iteratively, observing the
    /// route at each step and leasing the comparison stack.
    pub(in crate::monitor_root) fn checked_node(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<bool, PlanAuthorityRefusal> {
        let mut pending = Vec::new();
        self.storage(std::mem::size_of::<(&CheckedNodeId, &CheckedNodeId)>())?;
        pending.try_reserve_exact(1)?;
        pending.push((left, right));
        loop {
            self.poll()?;
            let Some((left, right)) = pending.pop() else {
                return Ok(true);
            };
            if !self.text(&left.package, &right.package)?
                || left.ordinal != right.ordinal
                || left.path.len() != right.path.len()
            {
                return Ok(false);
            }
            for (left, right) in left.path.iter().zip(&right.path) {
                self.poll()?;
                match (left, right) {
                    (CheckedNodePathSegment::Name(left), CheckedNodePathSegment::Name(right)) => {
                        if !self.text(left, right)? {
                            return Ok(false);
                        }
                    }
                    (CheckedNodePathSegment::Index(left), CheckedNodePathSegment::Index(right)) => {
                        if left != right {
                            return Ok(false);
                        }
                    }
                    (CheckedNodePathSegment::Node(left), CheckedNodePathSegment::Node(right)) => {
                        // Reserve the actual additional stack slot before growing it.
                        if pending.len() == pending.capacity() {
                            self.storage(std::mem::size_of::<(&CheckedNodeId, &CheckedNodeId)>())?;
                            pending.try_reserve_exact(1)?;
                        }
                        pending.push((left.as_ref(), right.as_ref()));
                    }
                    _ => return Ok(false),
                }
            }
        }
    }

    pub(in crate::monitor_root) fn subject(
        &mut self,
        left: &MonitorSubject,
        right: &MonitorSubject,
    ) -> Result<bool, PlanAuthorityRefusal> {
        if !self.text(left.package().as_str(), right.package().as_str())?
            || !self.node(left.clause_node(), right.clause_node())?
            || !self.node(left.occurrence().node(), right.occurrence().node())?
            || !self.text(
                left.occurrence().origin().role().as_str(),
                right.occurrence().origin().role().as_str(),
            )?
            || left.occurrence().origin().ordinal() != right.occurrence().origin().ordinal()
        {
            return Ok(false);
        }
        self.text(left.clause_name(), right.clause_name())
    }
}
