// SPDX-License-Identifier: AGPL-3.0-or-later
//! Future witnesses and release blocks of one dense position.

use super::{append, copy, invalid, merge_union, open, retire, window};
use super::{Branch, Occurrence, PlanZones, Stop, TimedWindow, WindowPosition};
pub(super) struct Future<'a> {
    pub(super) id: Occurrence,
    pub(super) left: Option<Occurrence>,
    pub(super) right: Occurrence,
    pub(super) layout: &'a TimedWindow,
    pub(super) acceptance: Option<usize>,
}

impl Future<'_> {
    fn mark(&self, branch: &mut Branch) {
        if let Some(index) = self.acceptance {
            branch.control.marks[index] = true;
        }
    }

    pub(super) fn until(
        &self,
        owner: &mut PlanZones<'_, '_, '_>,
        mut branch: Branch,
        demand: bool,
        output: &mut Vec<Branch>,
    ) -> Result<(), Stop> {
        let mut active = Vec::new();
        if !demand && branch.control.live[self.id].is_empty() {
            self.mark(&mut branch);
            return append(owner, output, branch);
        }
        if let Some(last) = branch.control.live[self.id]
            .last()
            .copied()
            .filter(|_| demand)
        {
            if self.layout.clocks_per_slot == 2 {
                let mut joined = branch.copy(owner)?;
                let (_, newest) = self.layout.slot(last).ok_or_else(invalid)?;
                joined.reset(owner, newest)?;
                append(owner, &mut active, joined)?;
            } else {
                if self
                    .layout
                    .boundary
                    .as_ref()
                    .is_some_and(|boundary| boundary.upper.is_none())
                {
                    let (clock, _) = self.layout.slot(last).ok_or_else(invalid)?;
                    branch.reset(owner, clock)?;
                }
                append(owner, &mut active, branch)?;
                return self.until_windows(owner, active, output);
            }
        }
        if !demand || open(owner, &mut branch, self.id, self.layout)? {
            append(owner, &mut active, branch)?;
        }
        self.until_windows(owner, active, output)
    }

    fn until_windows(
        &self,
        owner: &mut PlanZones<'_, '_, '_>,
        active: Vec<Branch>,
        output: &mut Vec<Branch>,
    ) -> Result<(), Stop> {
        for branch in active {
            let slots = copy(owner, &branch.control.live[self.id])?;
            let mut pending = Vec::new();
            append(owner, &mut pending, branch)?;
            for slot in slots {
                let mut next = Vec::new();
                for branch in pending {
                    for (branch, position) in window(owner, branch, self.layout, slot, true)? {
                        self.until_window(owner, branch, slot, position, &mut next)?;
                    }
                }
                pending = next;
            }
            for branch in pending {
                append(owner, output, branch)?;
            }
        }
        Ok(())
    }

    fn until_window(
        &self,
        owner: &mut PlanZones<'_, '_, '_>,
        mut branch: Branch,
        slot: usize,
        position: WindowPosition,
        output: &mut Vec<Branch>,
    ) -> Result<(), Stop> {
        if matches!(position, WindowPosition::After) {
            return Ok(());
        }
        if matches!(position, WindowPosition::Within) {
            let mut discharged = branch.copy(owner)?;
            if discharged.require(self.right, true) {
                retire(&mut discharged, self.id, slot);
                self.mark(&mut discharged);
                append(owner, output, discharged)?;
            }
        }
        if branch.require_optional(self.left, true) {
            if matches!(position, WindowPosition::Before) && self.acceptance.is_some() {
                let mut marked = branch.copy(owner)?;
                if marked.require(self.right, true) {
                    self.mark(&mut marked);
                    append(owner, output, marked)?;
                }
            }
            append(owner, output, branch)?;
        }
        Ok(())
    }

    pub(super) fn release(
        &self,
        owner: &mut PlanZones<'_, '_, '_>,
        branch: Branch,
        demand: bool,
        output: &mut Vec<Branch>,
    ) -> Result<(), Stop> {
        let slots = copy(owner, &branch.control.live[self.id])?;
        let mut pending = Vec::new();
        append(owner, &mut pending, branch)?;
        for slot in slots {
            let mut next = Vec::new();
            for branch in pending {
                for (mut branch, position) in window(owner, branch, self.layout, slot, false)? {
                    if matches!(position, WindowPosition::After) {
                        retire(&mut branch, self.id, slot);
                    }
                    append(owner, &mut next, branch)?;
                }
            }
            pending = next;
        }
        for branch in pending {
            for branch in self.start_release(owner, branch, demand)? {
                self.release_windows(owner, branch, output)?;
            }
        }
        Ok(())
    }

    fn start_release(
        &self,
        owner: &mut PlanZones<'_, '_, '_>,
        mut branch: Branch,
        demand: bool,
    ) -> Result<Vec<Branch>, Stop> {
        let mut starts = Vec::new();
        if demand && self.layout.clocks_per_slot == 2 {
            return merge_union(owner, branch, self.id, self.layout);
        }
        if demand {
            if self
                .layout
                .boundary
                .as_ref()
                .is_some_and(|boundary| boundary.upper.is_some())
            {
                branch.control.live[self.id].clear();
            }
            if branch.control.live[self.id].is_empty()
                && !open(owner, &mut branch, self.id, self.layout)?
            {
                return Err(invalid());
            }
        }
        append(owner, &mut starts, branch)?;
        Ok(starts)
    }

    fn release_windows(
        &self,
        owner: &mut PlanZones<'_, '_, '_>,
        branch: Branch,
        output: &mut Vec<Branch>,
    ) -> Result<(), Stop> {
        let slots = copy(owner, &branch.control.live[self.id])?;
        let mut pending = Vec::new();
        append(owner, &mut pending, branch)?;
        for slot in slots {
            let mut next = Vec::new();
            for branch in pending {
                for (mut branch, position) in window(owner, branch, self.layout, slot, false)? {
                    if matches!(position, WindowPosition::Within)
                        && !branch.require(self.right, true)
                    {
                        continue;
                    }
                    append(owner, &mut next, branch)?;
                }
            }
            pending = next;
        }
        for branch in pending {
            if !branch.control.live[self.id].is_empty() && self.left.is_some() {
                let mut escape = branch.copy(owner)?;
                if escape.require_optional(self.left, true) {
                    escape.control.live[self.id].clear();
                    append(owner, output, escape)?;
                }
            }
            append(owner, output, branch)?;
        }
        Ok(())
    }
}
