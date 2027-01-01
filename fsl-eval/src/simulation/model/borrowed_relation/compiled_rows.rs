// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional specializations of the checked C3/C4 relation. The compiler
//! supplies plans only. Ordinals, effects, labels and fallback stay with C3.

use super::super::{NativeKernelCompileError as Error, NativeKernelPreparationMeter};
use super::{bind, Arc, BorrowedRelation, ExpansionFailure, RowRef};
use ix_trace_rs::implements;
use std::sync::atomic::Ordering;

/// Frame execution actually entered by this relation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ActionExecution {
    /// Only ordinary frames ran.
    Interpreted,
    /// Only lowered frames ran.
    Compiled,
    /// Both ordinary and lowered frames ran.
    Mixed,
}

const INTERPRETED: u8 = 1;
const COMPILED: u8 = 2;
const BOTH: u8 = INTERPRETED | COMPILED;

/// Installed specialization counts, separate from execution or search counts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RowCoverage {
    /// Number of receiver-operation pairs with a lowered effect frame.
    pub writes: usize,
    /// Number of bound compiled predicate entries.
    pub predicates: usize,
}

impl BorrowedRelation<'_, '_> {
    /// Report actual frame dispatch independently of compilation coverage.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    pub fn action_execution(&self) -> Option<ActionExecution> {
        match self.action_execution.load(Ordering::Relaxed) & BOTH {
            INTERPRETED => Some(ActionExecution::Interpreted),
            COMPILED => Some(ActionExecution::Compiled),
            BOTH => Some(ActionExecution::Mixed),
            _ => None,
        }
    }

    pub(super) fn observe_action_execution(&self, compiled: bool) {
        let route = if compiled { COMPILED } else { INTERPRETED };
        if self.action_execution.load(Ordering::Relaxed) & route == 0 {
            self.action_execution.fetch_or(route, Ordering::Relaxed);
        }
    }

    pub(super) fn admits_row(&self, row: RowRef<'_>) -> bool {
        self.layout.row_schema() == row.schema() && self.layout.canonical_row_view(row).is_ok()
    }

    /// Install optional predicate code on the individually prepared sites.
    /// Action lowering is already bound to each effective application.
    /// After code is installed, another compilation request is refused.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn compile(
        &mut self,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Option<RowCoverage>, Error> {
        let compiler = self
            .system
            .input()
            .native_kernel_compiler()
            .map(Arc::as_ref);
        let predicates = self.predicates.compile(compiler, meter)?;
        let writes = self.general.compiled_count();
        Ok((writes != 0 || predicates != 0).then_some(RowCoverage { writes, predicates }))
    }
}

impl bind::Action {
    pub(super) fn frame_mask(&self, plan: &bind::Plan) -> Option<u64> {
        self.writes
            .iter()
            .try_fold(0, |mask, write| Some(mask | plan.field_mask(write.target)?))
    }

    pub(super) fn read_results(
        &self,
        plan: &bind::Plan,
        post: RowRef<'_>,
        results: &mut Vec<i128>,
    ) -> Result<(), ExpansionFailure> {
        results.clear();
        results.try_reserve(self.writes.len()).map_err(|_| {
            ExpansionFailure::allocation(
                self.writes
                    .len()
                    .saturating_mul(std::mem::size_of::<i128>()),
            )
        })?;
        for w in &self.writes {
            results.push(plan.scalar(post, w.target)?);
        }
        Ok(())
    }
}
