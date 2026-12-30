// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional specializations of the checked C3/C4 relation. The compiler
//! supplies plans only. Ordinals, effects, labels and fallback stay with C3.

use super::super::{
    native_expansion::read_packed_bits, native_ir::NativeFrameAction,
    NativeKernelCompileError as Error, NativeKernelPreparationMeter, NativeKernelProviderFailure,
};
use super::{bind, stop, Arc, BorrowedRelation, ExpansionFailure, NativeModelIr, RowRef, BROKEN};
use ix_trace_rs::implements;

/// Exact clause within an admitted model. Operation and clause indices are
/// interpreted against the same allocation as the receiver table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PredicateSite {
    /// Property ordinal.
    Invariant(usize),
    /// Operation and precondition ordinal.
    Guard(usize, usize),
    /// Operation and postcondition ordinal.
    Filter(usize, usize),
}

/// Safe boundary around generated predicates. The injected compiler is trusted
/// for the generated semantics. The evaluator independently checks the selected
/// entry against the compiler's immutable binding before installing any table.
pub trait NativeRowPredicates: Send + Sync {
    /// Match owner, physical receiver, phase and checked clause.
    fn binds(
        &self,
        model: &Arc<NativeModelIr>,
        entry: usize,
        receiver: usize,
        site: PredicateSite,
    ) -> bool;
    /// Evaluate an installed entry. A provider failure is never a false guard.
    fn evaluate(
        &self,
        entry: usize,
        row: &[u8],
        post: &[u8],
    ) -> Result<bool, NativeKernelProviderFailure>;
}

/// A simultaneous rank copy with a proved nonnegative change of origin.
pub struct RankCopy {
    /// Shifted source mask.
    pub source_mask: u64,
    /// Source bit offset.
    pub source_shift: usize,
    /// Target bit offset.
    pub destination_shift: usize,
    /// Source minimum minus destination minimum.
    pub bias: u64,
}

/// Closed single-word operation over a fully determined frame.
pub struct MaskedWrite {
    /// Predecessor bits constrained by the relation.
    pub test_mask: u64,
    /// Required predecessor pattern.
    pub test: u64,
    /// All and only the fields in the checked frame.
    pub frame: u64,
    /// Constant parts of the simultaneous assignment.
    pub literal: u64,
    /// Remaining assignments read the unchanged predecessor.
    pub copies: Vec<RankCopy>,
}

/// Specialization decisions for one receiver and operation.
#[derive(Default)]
pub struct RowAction {
    /// Bound preconditions in clause order. None uses the general guard.
    pub guards: Vec<Option<usize>>,
    /// None evaluates the general assignment or residual relation.
    pub write: Option<MaskedWrite>,
    /// Complete candidate filters for an enumerated frame in clause order.
    pub filters: Option<Vec<usize>>,
}

/// Bound code for a specific admitted relation. Tables use physical object
/// ordinals as the outer index, never canonical reference order.
pub struct NativeCompiledRows {
    /// Exact allocation retained by the checked relation.
    pub model: Arc<NativeModelIr>,
    /// Object then operation.
    pub actions: Vec<Vec<RowAction>>,
    /// Object then property. None uses the general expression.
    pub invariants: Vec<Vec<Option<usize>>>,
    /// Executable entries kept alive with the tables.
    pub predicates: Box<dyn NativeRowPredicates>,
}

/// Installed specialization counts, separate from execution or search counts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RowCoverage {
    /// Number of receiver-operation pairs with a direct write program.
    pub writes: usize,
    /// Number of bound compiled predicate entries.
    pub predicates: usize,
}

use bind::Evaluation;

fn word_mask(offset: usize, width: u8) -> Option<u64> {
    if offset.checked_add(usize::from(width))? > 64 {
        return None;
    }
    if width == 0 {
        return Some(0);
    }
    Some((u64::MAX >> (64 - width)) << offset)
}

fn assign_word(word: u64, offset: usize, width: u8, rank: u64) -> Option<u64> {
    let mask = word_mask(offset, width)?;
    if mask == 0 {
        return (rank == 0).then_some(word);
    }
    if rank > mask >> offset {
        return None;
    }
    Some((word & !mask) | (rank << offset))
}

impl BorrowedRelation<'_, '_> {
    pub(super) fn admits_row(&self, row: RowRef<'_>) -> bool {
        if self.layout.row_schema() != row.schema() {
            return false;
        }
        self.plan.admits_row(&self.model, row)
    }

    /// Ask the injected compiler for independent action and predicate plans.
    /// A refusal preserves the complete interpreted relation. Invalid bindings
    /// fail before any operation can run.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn compile(
        &mut self,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Option<RowCoverage>, Error> {
        let Some(compiler) = self.system.input().native_kernel_compiler() else {
            return Ok(None);
        };
        // Compiled reads assume every receiver stays live with its initial
        // variant. Membership-changing relations use the ordinary evaluator.
        if !self.system.native_fixed_population_preflight()
            || self
                .model
                .operations
                .iter()
                .flat_map(|op| &op.frame)
                .any(|effect| !matches!(effect, NativeFrameAction::WriteField { .. }))
        {
            return Ok(None);
        }
        let Some(mut rows) = compiler.compile_borrowed(Arc::clone(&self.model), meter)? else {
            return Ok(None);
        };
        if !Arc::ptr_eq(&self.model, &rows.model)
            || rows.actions.len() != self.model.layout.objects.len()
            || rows.invariants.len() != self.model.layout.objects.len()
            || rows
                .actions
                .iter()
                .any(|a| a.len() != self.model.operations.len())
            || rows
                .invariants
                .iter()
                .any(|p| p.len() != self.model.invariants.len())
        {
            return Err(Error::MalformedIr);
        }
        let mut coverage = RowCoverage {
            writes: 0,
            predicates: rows.invariants.iter().flatten().flatten().count(),
        };
        for (object, properties) in rows.invariants.iter().enumerate() {
            for (property, entry) in properties.iter().enumerate() {
                if entry.is_some_and(|e| {
                    !rows.predicates.binds(
                        &self.model,
                        e,
                        object,
                        PredicateSite::Invariant(property),
                    )
                }) {
                    return Err(Error::MalformedIr);
                }
            }
        }
        for action in &self.plan.actions {
            let compiled = &mut rows.actions[action.object][action.operation];
            if action.result.is_some() {
                compiled.write = None;
            }
            // Only the general binder knows whether a frame is enumerated or
            // computed. Compiled filtering must use that exact position space.
            if action.result.is_some() || !action.arguments.is_empty() {
                compiled.filters = None;
            }
            if let Some(filters) = &compiled.filters {
                if self.model.layout.bit_len > 64
                    || filters.len() != self.model.operations[action.operation].postconditions.len()
                    || compiled.write.is_some()
                    || filters.iter().enumerate().any(|(n, &e)| {
                        !rows.predicates.binds(
                            &self.model,
                            e,
                            action.object,
                            PredicateSite::Filter(action.operation, n),
                        )
                    })
                {
                    return Err(Error::MalformedIr);
                }
                coverage.predicates += filters.len();
            }
            if compiled.guards.len() != action.guards.len()
                || compiled.guards.iter().enumerate().any(|(n, e)| {
                    e.is_some_and(|entry| {
                        !rows.predicates.binds(
                            &self.model,
                            entry,
                            action.object,
                            PredicateSite::Guard(action.operation, n),
                        )
                    })
                })
            {
                return Err(Error::MalformedIr);
            }
            coverage.predicates += compiled.guards.iter().flatten().count();
            if let Some(write) = &compiled.write {
                if !action.arguments.is_empty()
                    || action.width != 1
                    || self.model.layout.bit_len > 64
                {
                    return Err(Error::MalformedIr);
                }
                let frame = action.frame_mask(&self.model).ok_or(Error::MalformedIr)?;
                if write.frame != frame
                    || write.literal & !frame != 0
                    || write.test & !write.test_mask != 0
                    || write
                        .copies
                        .iter()
                        .any(|c| c.source_shift >= 64 || c.destination_shift >= 64)
                {
                    return Err(Error::MalformedIr);
                }
                coverage.writes += 1;
            }
        }
        if coverage.writes == 0 && coverage.predicates == 0 {
            return Ok(None);
        }
        self.compiled = Some(rows);
        Ok(Some(coverage))
    }

    pub(super) fn invariant_holds(
        &self,
        test: &bind::Invariant,
        row: RowRef<'_>,
        stack: &mut Vec<i128>,
    ) -> Result<bool, ExpansionFailure> {
        if let Some(rows) = &self.compiled {
            if let Some(entry) = rows.invariants[test.object][test.property] {
                if let Some(probe) = self.system.input().native_probe() {
                    probe.borrowed_predicate(true);
                }
                return rows
                    .predicates
                    .evaluate(entry, row.bytes(), row.bytes())
                    .map_err(|_| stop(BROKEN));
            }
        }
        if let Some(probe) = self.system.input().native_probe() {
            probe.borrowed_predicate(false);
        }
        test.condition.holds(&self.plan, row, stack, &[], 0)
    }

    pub(super) fn guard_holds(
        &self,
        action: &bind::Action,
        index: usize,
        row: RowRef<'_>,
        stack: &mut Vec<i128>,
    ) -> Result<bool, ExpansionFailure> {
        for (n, condition) in action.guards.iter().enumerate() {
            let entry = self.compiled.as_ref().and_then(|rows| {
                rows.actions[action.object][action.operation].guards[n].map(|e| (rows, e))
            });
            if let Some(probe) = self.system.input().native_probe() {
                probe.borrowed_predicate(entry.is_some());
            }
            let enabled = if let Some((rows, entry)) = entry {
                rows.predicates
                    .evaluate(entry, row.bytes(), row.bytes())
                    .map_err(|_| stop(BROKEN))?
            } else {
                condition.holds(&self.plan, row, stack, &[], action.binding(index))?
            };
            if !enabled {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn evaluate_action<'a>(
        &self,
        action: &'a bind::Action,
        index: usize,
        row: RowRef<'_>,
        stack: &mut Vec<i128>,
        results: &mut Vec<i128>,
        candidates: &mut super::super::NativeCandidateMeter,
        eval: &crate::context::EvalContext<'_>,
    ) -> Result<Evaluation<'a>, ExpansionFailure> {
        if let Some(probe) = self.system.input().native_probe() {
            probe.borrowed_operation(self.compiled.as_ref().is_some_and(|rows| {
                let c = &rows.actions[action.object][action.operation];
                c.write.is_some() || c.filters.is_some()
            }));
        }
        let Some(write) = self
            .compiled
            .as_ref()
            .and_then(|rows| rows.actions[action.object][action.operation].write.as_ref())
        else {
            if let Some(rows) = &self.compiled {
                if let Some(filters) = &rows.actions[action.object][action.operation].filters {
                    let mut bytes = [0; 8];
                    bytes[..row.bytes().len()].copy_from_slice(row.bytes());
                    let mut post = u64::from_le_bytes(bytes);
                    let fields = &self.model.layout.objects[action.object].variants[0].fields;
                    if !action.assignments(index, &self.plan, row, stack, results)? {
                        return Ok(Evaluation::Disabled);
                    }
                    for (w, &value) in action.writes.iter().zip(results.iter()) {
                        let field = &fields[w.field];
                        let origin = w.domain.decode(0).ok_or_else(|| stop(BROKEN))?;
                        let rank = value
                            .checked_sub(origin)
                            .and_then(|n| u64::try_from(n).ok())
                            .ok_or_else(|| stop(BROKEN))?;
                        post = assign_word(post, field.bit_offset, field.bit_width, rank)
                            .ok_or_else(|| stop(BROKEN))?;
                    }
                    let bytes = post.to_le_bytes();
                    for &filter in filters {
                        if let Some(probe) = self.system.input().native_probe() {
                            probe.borrowed_predicate(true);
                        }
                        if !rows
                            .predicates
                            .evaluate(filter, row.bytes(), &bytes[..row.bytes().len()])
                            .map_err(|_| stop(BROKEN))?
                        {
                            return Ok(Evaluation::Disabled);
                        }
                    }
                    return Ok(Evaluation::Packed(bytes));
                }
            }
            return action.evaluate(index, &self.plan, row, stack, results, candidates, eval);
        };
        let mut bytes = [0; 8];
        bytes[..row.bytes().len()].copy_from_slice(row.bytes());
        let parent = u64::from_le_bytes(bytes);
        if parent & write.test_mask != write.test {
            return Ok(Evaluation::Disabled);
        }
        let mut post = (parent & !write.frame) | write.literal;
        for copy in &write.copies {
            let rank = (parent & copy.source_mask) >> copy.source_shift;
            post |=
                rank.checked_add(copy.bias).ok_or_else(|| stop(BROKEN))? << copy.destination_shift;
        }
        if (parent ^ post) & !write.frame != 0 {
            return Err(stop(BROKEN));
        }
        action.read_results(&self.model, post, results)?;
        Ok(Evaluation::Packed(post.to_le_bytes()))
    }
}

impl bind::Plan {
    pub(super) fn admits_row(&self, model: &NativeModelIr, row: RowRef<'_>) -> bool {
        // A RowRef checks length and padding only. Check the same finite
        // codes for both execution modes, including rows with no live action
        // on which an update could detect a malformed parent.
        let mut fields = self.fields.iter();
        for object in &model.layout.objects {
            let present = match read_packed_bits(row.bytes(), object.presence_bit, 1) {
                Some(1) => true,
                Some(0) if self.dynamic_membership => false,
                _ => return false,
            };
            if read_packed_bits(row.bytes(), object.variant_bit, object.variant_width.into())
                != Some(0)
            {
                return false;
            }
            // Plan::bind requires one variant and fields in C1 order.
            for _ in &object.variants[0].fields {
                let Some(&(offset, width, domain)) = fields.next() else {
                    return false;
                };
                let Some(rank) = read_packed_bits(row.bytes(), offset, width.into()) else {
                    return false;
                };
                if (present && domain.decode(rank).is_none()) || (!present && rank != 0) {
                    return false;
                }
            }
        }
        fields.next().is_none()
    }
}

impl bind::Action {
    pub(super) fn frame_mask(&self, model: &NativeModelIr) -> Option<u64> {
        let fields = &model.layout.objects[self.object].variants[0].fields;
        self.writes.iter().try_fold(0, |mask, write| {
            let field = &fields[write.field];
            Some(mask | word_mask(field.bit_offset, field.bit_width)?)
        })
    }

    pub(super) fn read_results(
        &self,
        model: &NativeModelIr,
        post: u64,
        results: &mut Vec<i128>,
    ) -> Result<(), ExpansionFailure> {
        let fields = &model.layout.objects[self.object].variants[0].fields;
        results.clear();
        results.try_reserve(self.writes.len()).map_err(|_| {
            ExpansionFailure::allocation(
                self.writes
                    .len()
                    .saturating_mul(std::mem::size_of::<i128>()),
            )
        })?;
        for w in &self.writes {
            let field = &fields[w.field];
            let value = read_packed_bits(
                &post.to_le_bytes(),
                field.bit_offset,
                field.bit_width.into(),
            )
            .and_then(|r| w.domain.decode(r))
            .ok_or_else(|| stop(BROKEN))?;
            results.push(value);
        }
        Ok(())
    }
}
