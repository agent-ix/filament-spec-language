// SPDX-License-Identifier: AGPL-3.0-or-later
//! Edges between canonical history visits. A second way into a visit
//! proves a recurrence only when there is also a path back to its source.

use super::{capacity, overflow, push_ready, work, DiagnosticBudget, ProjectionStop};
use ix_trace_rs::implements;

const FORWARD: usize = 0;
const REVERSE: usize = 1;

struct Row {
    edges: [Vec<usize>; 2],
    marked: [bool; 2],
}

pub(super) struct Graph {
    rows: Vec<Row>,
    // One prepaid scratch slot per visit. Mark before pushing, so a visit
    // can never occupy two slots during the same walk.
    stack: Vec<usize>,
}

impl Graph {
    #[implements("FR-226-AC-13")]
    pub(super) fn new(owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        Ok(Self {
            rows: capacity(0, owner)?,
            stack: capacity(0, owner)?,
        })
    }

    #[implements("FR-226-AC-12", "FR-226-AC-13")]
    pub(super) fn discover(
        &mut self,
        source: Option<usize>,
        owner: &DiagnosticBudget,
    ) -> Result<usize, ProjectionStop> {
        let target = self.rows.len();
        let row = Row {
            edges: [capacity(0, owner)?, capacity(0, owner)?],
            marked: [false; 2],
        };
        push_ready(&mut self.rows, row, 2, owner)?;
        push_ready(&mut self.stack, 0, 8, owner)?;
        if let Some(source) = source {
            self.link(source, target, owner)?;
        }
        Ok(target)
    }

    #[implements("FR-226-AC-13")]
    fn link(
        &mut self,
        source: usize,
        target: usize,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        push_ready(&mut self.rows[source].edges[FORWARD], target, 8, owner)?;
        push_ready(&mut self.rows[target].edges[REVERSE], source, 8, owner)
    }

    #[implements("FR-226-AC-12", "FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn terminal(
        &self,
        source: usize,
        owner: &DiagnosticBudget,
    ) -> Result<bool, ProjectionStop> {
        work(owner, 1)?;
        Ok(self.rows[source].edges[FORWARD].is_empty())
    }

    /// Retain nonclosing cross edges too. Adding source -> target cannot
    /// create a first path from target to source.
    #[implements("FR-226-AC-4", "FR-226-AC-12", "FR-226-AC-13", "FR-226-AC-14")]
    pub(super) fn revisit(
        &mut self,
        source: Option<usize>,
        target: usize,
        owner: &DiagnosticBudget,
    ) -> Result<bool, ProjectionStop> {
        let Some(source) = source else {
            return Ok(false);
        };
        self.link(source, target, owner)?;
        self.walk(target, FORWARD, owner)?;
        Ok(self.rows[source].marked[FORWARD])
    }

    /// Keep the proven pairs even if funding stops during debt lookup.
    /// The intersection includes every visit on some closed walk using the
    /// new edge. Visit order decides the first debt.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn finish_cycle(
        &mut self,
        source: usize,
        project: impl FnOnce() -> Result<(), super::Stop>,
        mut owed: impl FnMut(usize) -> bool,
        owner: &DiagnosticBudget,
    ) -> Result<Option<usize>, super::Stop> {
        project()?;
        self.walk(source, REVERSE, owner)?;
        for (index, row) in self.rows.iter().enumerate() {
            work(owner, 1)?;
            if row.marked == [true, true] && owed(index) {
                return Ok(Some(index));
            }
        }
        Ok(None)
    }

    #[implements("FR-226-AC-12", "FR-226-AC-13", "FR-226-AC-16")]
    fn walk(
        &mut self,
        start: usize,
        direction: usize,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        for row in &mut self.rows {
            work(owner, 1)?;
            row.marked[direction] = false;
        }
        self.rows[start].marked[direction] = true;
        self.stack[0] = start;
        let mut len = 1;
        while len != 0 {
            work(owner, 1)?;
            len -= 1;
            let row = self.stack[len];
            for offset in 0..self.rows[row].edges[direction].len() {
                work(owner, 1)?;
                let next = self.rows[row].edges[direction][offset];
                if !self.rows[next].marked[direction] {
                    self.rows[next].marked[direction] = true;
                    self.stack[len] = next;
                    len = len.checked_add(1).ok_or_else(overflow)?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
