// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind and lend the checked deterministic packed action positions through C3.

use super::*;
use crate::simulation::runtime_contract::DeferredStepEffects;
use crate::simulation::NativeKernelProviderFailure;
use fsl_eval_kernel::row_view::RowField;
use std::cell::OnceCell;

use super::super::super::{
    native_ir::{
        NativeClause, NativeExpression as Expr, NativeFieldLayout, NativeFrameObject,
        NativeLiteral, NativeOperation, NativeValueDomain,
    },
    NativeScalarPlan, NativeScalarPositionOutcome,
};

pub(in crate::simulation::model::borrowed_relation) struct PackedPositions<'s> {
    pub(in crate::simulation::model::borrowed_relation) plan: Box<dyn NativeScalarPlan + 's>,
    positions: Vec<Option<Position<'s>>>,
    supported: usize,
    direct_order: Vec<u128>,
    variable_bits: u64,
    fixed_variable_bits: Vec<u8>,
}

pub(super) struct Position<'s> {
    index: u32,
    pub(super) custody_index: usize,
    pub(super) arguments: Vec<(String, Value)>,
    pub(super) writes: Vec<Write<'s>>,
    pub(super) ranks: Vec<NativeRank>,
    write_mask: u64,
    fixed_write_mask: Vec<u8>,
    direct_frame: Option<DirectFrame>,
}

pub(super) struct Write<'s> {
    pub(super) declaration: &'s DeclarationKey,
    pub(super) field: RowField,
    native: &'s NativeFieldLayout,
}

#[derive(Clone, Copy)]
pub(super) struct DirectFrame {
    pub(super) width: u128,
    full_domain: bool,
}

impl<'s> PreparedActions<'s> {
    pub(in crate::simulation::model::borrowed_relation) fn bind_packed_positions(
        &self,
        plan: Box<dyn NativeScalarPlan + 's>,
        model: &'s super::super::NativeModelIr,
        system: &ModelSystem<'_>,
        layout: &PackedLayout,
        eval: &EvalContext<'_>,
    ) -> Result<Option<PackedPositions<'s>>, ModelKeyExpansionError> {
        if layout.has_reference_fields() || !model.homogeneous_scalar_receivers() {
            return Ok(None);
        }
        let fixed_width = plan.fixed_root().map_or(0, <[u8]>::len);
        let fields = || {
            model
                .layout
                .objects
                .iter()
                .flat_map(|object| &object.variants[0].fields)
        };
        let mut fixed_variable_bits = Vec::new();
        let variable_bits = if fixed_width != 0 {
            fixed_variable_bits
                .try_reserve_exact(fixed_width)
                .map_err(|_| allocation::<u8>())?;
            fixed_variable_bits.resize(fixed_width, 0);
            for field in fields() {
                if !mark_field(&mut fixed_variable_bits, field) {
                    return Ok(None);
                }
            }
            0
        } else {
            let Some(mask) =
                fields().try_fold(0_u64, |mask, field| Some(mask | field_bits(field)?))
            else {
                return Ok(None);
            };
            mask
        };
        let count = plan.action_count();
        let total = self.actions.last().map_or(0, |action| action.bindings.end);
        if total != u128::from(count) {
            return Ok(None);
        }
        let Some(executor) = plan.position_executor() else {
            return Ok(None);
        };
        let mut positions = Vec::new();
        let mut direct_order = Vec::new();
        positions
            .try_reserve_exact(count as usize)
            .map_err(|_| allocation::<Option<Position<'_>>>())?;
        positions.resize_with(count as usize, || None);
        direct_order
            .try_reserve_exact(count as usize)
            .map_err(|_| allocation::<u128>())?;
        let mut direct_charge = Some(0_u128);
        for index in 0..count {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let (operation, receiver, tuple) =
                plan.action_binding(index).ok_or_else(|| stop(BROKEN))?;
            let operation = &model.operations[operation];
            let object = &model.layout.objects[receiver];
            let reference = &model
                .layout
                .references
                .iter()
                .find(|reference| object.contains_reference(reference))
                .ok_or_else(|| stop(BROKEN))?
                .reference;
            let Some(action) = self.actions.iter().find(|action| {
                action.application.key == operation.declaration
                    && action.population == object.identity.population
                    && &action.receiver == reference
            }) else {
                return Ok(None);
            };
            let binding = action
                .bindings
                .start
                .checked_add(tuple as u128)
                .ok_or_else(|| stop(BROKEN))?;
            if !action.bindings.contains(&binding) {
                return Ok(None);
            }
            let arguments = action.arguments_at(binding, eval)?;
            let label = &plan.action(index).ok_or_else(|| stop(BROKEN))?.transition;
            if label.arguments().len() != arguments.len() {
                return Ok(None);
            }
            for ((_, value), text) in arguments.iter().zip(label.arguments()) {
                if frames::text_of(value, system.typing())? != *text {
                    return Ok(None);
                }
            }
            let effect = action.application.declaration.effect();
            if !executor.supports_position(index)
                || !effect.creates.is_empty()
                || !effect.deletes.is_empty()
                || !effect.deletes_arguments.is_empty()
                || effect.deletes_receiver
                || action.application.declaration.result().is_some()
            {
                direct_charge = None;
                continue;
            }
            let mut write_mask = 0;
            let mut fixed_write_mask = Vec::new();
            if fixed_width != 0 {
                fixed_write_mask
                    .try_reserve_exact(fixed_width)
                    .map_err(|_| allocation::<u8>())?;
                fixed_write_mask.resize(fixed_width, 0);
            }
            let mut writes = Vec::new();
            writes
                .try_reserve_exact(operation.frame.len())
                .map_err(|_| allocation::<Write<'_>>())?;
            for effect in &operation.frame {
                let super::super::super::native_ir::NativeFrameAction::WriteField {
                    object: target,
                    field,
                    ..
                } = effect
                else {
                    return Ok(None);
                };
                match target {
                    NativeFrameObject::Receiver(0) => {}
                    NativeFrameObject::Fixed(slot)
                        if usize::try_from(*slot).ok() == Some(receiver) => {}
                    _ => return Ok(None),
                }
                let field = object.variants[0]
                    .fields
                    .iter()
                    .find(|candidate| candidate.index == *field)
                    .ok_or_else(|| stop(BROKEN))?;
                if fixed_width == 0 {
                    let bits = field_bits(field).ok_or_else(|| stop(BROKEN))?;
                    if write_mask & bits != 0 {
                        return Err(stop(BROKEN).into());
                    }
                    write_mask |= bits;
                } else if !mark_field(&mut fixed_write_mask, field) {
                    return Err(stop(BROKEN).into());
                }
                let handle = layout
                    .field_id(&action.population, reference, &field.declaration)
                    .and_then(|field| layout.field(field))
                    .map_err(read_failure)?;
                writes.push(Write {
                    declaration: &field.declaration,
                    field: handle,
                    native: field,
                });
            }
            // Native frame export partitions receiver and type-wide effects.
            // The C3 rank orders their union by checked effective field order.
            let type_key = system.type_key_of(reference).ok_or_else(|| stop(BROKEN))?;
            let fields = system.fields.get(type_key).ok_or_else(|| stop(BROKEN))?;
            writes.sort_unstable_by_key(|write| {
                fields
                    .iter()
                    .position(|field| &field.key == write.declaration)
            });
            let narrow = match action.frame(true) {
                InvocationFrame::Interpreted(frame) => frame.narrow,
                InvocationFrame::Compiled(frame) => frame.narrow,
            };
            let direct_frame = (arguments.len() <= 4
                && arguments
                    .iter()
                    .all(|(_, value)| matches!(value, Value::Boolean(_) | Value::Integer(_))))
            .then(|| direct_frame(operation, &writes, narrow))
            .flatten();
            direct_charge = direct_charge
                .zip(direct_frame)
                .and_then(|(charge, frame)| charge.checked_add(1)?.checked_add(frame.width));
            let custody_index = direct_order.len();
            direct_order.push(binding);
            let slot = &mut positions[usize::try_from(binding).map_err(|_| stop(BROKEN))?];
            if slot
                .replace(Position {
                    index,
                    custody_index,
                    ranks: action.ranks(binding),
                    arguments,
                    writes,
                    write_mask,
                    fixed_write_mask,
                    direct_frame,
                })
                .is_some()
            {
                return Err(stop(BROKEN).into());
            }
        }
        if positions.iter().all(Option::is_none) {
            return Ok(None);
        }
        let supported = direct_order.len();
        if !direct_charge
            .is_some_and(|charge| charge <= u128::from(system.native_candidate_meter().limit()))
        {
            direct_order = Vec::new();
        }
        // The exact staged cursor still supports mixed register positions.
        // Fixed-width loans need a complete plan with checked original ranks.
        if fixed_width != 0 && direct_order.is_empty() {
            return Ok(None);
        }
        Ok(Some(PackedPositions {
            plan,
            positions,
            supported,
            direct_order,
            variable_bits,
            fixed_variable_bits,
        }))
    }

    pub(in crate::simulation::model::borrowed_relation) fn install_packed_positions(
        &mut self,
        positions: PackedPositions<'s>,
    ) {
        self.packed_positions = Some(positions);
    }
}

impl PackedPositions<'_> {
    pub(in crate::simulation::model::borrowed_relation) fn retained_table_bytes(
        &self,
    ) -> Option<u64> {
        let mut bytes = self
            .positions
            .capacity()
            .checked_mul(std::mem::size_of::<Option<Position<'_>>>())?;
        for position in self.positions.iter().flatten() {
            bytes = bytes.checked_add(
                position
                    .writes
                    .capacity()
                    .checked_mul(std::mem::size_of::<Write<'_>>())?,
            )?;
            bytes = bytes.checked_add(
                position
                    .ranks
                    .capacity()
                    .checked_mul(std::mem::size_of::<NativeRank>())?,
            )?;
            bytes = bytes.checked_add(
                position
                    .arguments
                    .capacity()
                    .checked_mul(std::mem::size_of::<(String, Value)>())?,
            )?;
            for (name, _) in &position.arguments {
                bytes = bytes.checked_add(name.capacity())?;
            }
            bytes = bytes.checked_add(position.fixed_write_mask.capacity())?;
        }
        bytes = bytes.checked_add(self.fixed_variable_bits.capacity())?;
        bytes = bytes.checked_add(
            self.direct_order
                .capacity()
                .checked_mul(std::mem::size_of::<u128>())?,
        )?;
        u64::try_from(bytes).ok()
    }

    pub(super) fn direct_order(&self) -> Option<&[u128]> {
        (!self.direct_order.is_empty()).then_some(self.direct_order.as_slice())
    }

    pub(super) fn admits_parent(&self, parent: RowRef<'_>) -> bool {
        if let Some(root) = self.plan.fixed_root() {
            return matches_mask(root, parent.bytes(), &self.fixed_variable_bits);
        }
        <[u8; 8]>::try_from(parent.bytes()).is_ok_and(|bytes| {
            (self.plan.root() ^ u64::from_le_bytes(bytes)) & !self.variable_bits == 0
        })
    }

    pub(super) fn position(&self, binding: u128) -> Option<&Position<'_>> {
        self.positions.get(usize::try_from(binding).ok()?)?.as_ref()
    }

    pub(super) fn supported_count(&self) -> usize {
        self.supported
    }

    pub(super) fn label(&self, position: &Position<'_>) -> Option<&NativeScalarAction> {
        self.plan.action(position.index)
    }

    pub(super) fn execute(
        &self,
        position: &Position<'_>,
        parent: RowRef<'_>,
        post: &mut [u8],
    ) -> Result<NativeScalarPositionOutcome, NativeKernelProviderFailure> {
        let malformed = NativeKernelProviderFailure::MalformedOutput;
        let executor = self.plan.position_executor().ok_or(malformed)?;
        let outcome = executor.execute_position(position.index, parent.bytes(), post)?;
        if outcome != NativeScalarPositionOutcome::Enabled {
            return Ok(outcome);
        }
        if !position.fixed_write_mask.is_empty() {
            return matches_mask(parent.bytes(), post, &position.fixed_write_mask)
                .then_some(outcome)
                .ok_or(malformed);
        }
        let before = u64::from_le_bytes(parent.bytes().try_into().map_err(|_| malformed)?);
        let after = u64::from_le_bytes(post.try_into().map_err(|_| malformed)?);
        if (before ^ after) & !position.write_mask != 0 {
            return Err(malformed);
        }
        Ok(outcome)
    }
}

fn matches_mask(before: &[u8], after: &[u8], mask: &[u8]) -> bool {
    before.len() == mask.len()
        && after.len() == mask.len()
        && before
            .iter()
            .zip(after)
            .zip(mask)
            .all(|((&before, &after), &mask)| (before ^ after) & !mask == 0)
}

fn mark_field(mask: &mut [u8], field: &NativeFieldLayout) -> bool {
    let Some(end) = field.bit_offset.checked_add(usize::from(field.bit_width)) else {
        return false;
    };
    for absolute in field.bit_offset..end {
        let Some(byte) = mask.get_mut(absolute / 8) else {
            return false;
        };
        let bit = 1 << (absolute % 8);
        if *byte & bit != 0 {
            return false;
        }
        *byte |= bit;
    }
    true
}

fn field_bits(field: &NativeFieldLayout) -> Option<u64> {
    if field.bit_width == 0 {
        return Some(0);
    }
    let unused = u64::BITS.checked_sub(u32::from(field.bit_width))?;
    u64::MAX
        .checked_shr(unused)?
        .checked_shl(u32::try_from(field.bit_offset).ok()?)
}

pub(super) struct PackedEffects<'a> {
    pub(super) layout: &'a PackedLayout,
    pub(super) post: RowRef<'a>,
    pub(super) action: &'a ActionBinding<'a>,
    pub(super) position: &'a Position<'a>,
    pub(super) bounds: &'a filament_exact::Bounds,
    pub(super) builder: &'a filament_exact::StorageBudget,
    pub(super) values: OnceCell<Scratch<FieldValue>>,
}

impl DeferredStepEffects for PackedEffects<'_> {
    fn visit<'a>(
        &'a self,
        visitor: &mut dyn FnMut(RowUpdate<'a>) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        if self.values.get().is_none() {
            let eval = EvalContext::route_root_with_owner(self.bounds, self.builder.clone());
            let mut values = Scratch::default();
            values.reserve(self.position.writes.len(), &eval)?;
            for write in &self.position.writes {
                let value = self
                    .layout
                    .materialize_field(self.post, &write.field, &eval)
                    .map_err(read_failure)?;
                values.push(value, &eval)?;
            }
            self.values.set(values).map_err(|_| stop(BROKEN))?;
        }
        let values = self.values.get().ok_or_else(|| stop(BROKEN))?;
        for (write, value) in self.position.writes.iter().zip(values.iter()) {
            visitor(RowUpdate::Field {
                population: &self.action.population,
                object: &self.action.receiver,
                field: write.declaration,
                value,
            })?;
        }
        Ok(())
    }
}

impl Position<'_> {
    pub(super) fn direct_frame(&self) -> Option<DirectFrame> {
        self.direct_frame
    }

    pub(super) fn direct_rank(&self, frame: DirectFrame, row: &[u8]) -> Option<u128> {
        if !frame.full_domain {
            return Some(0);
        }
        let word = <[u8; 8]>::try_from(row).ok().map(u64::from_le_bytes);
        self.writes.iter().try_fold(0_u128, |rank, write| {
            let field = write.native;
            let radix = radix(&field.domain)?;
            if field.bit_width == 0 {
                return (radix == 1).then_some(rank);
            }
            let digit = if let Some(word) = word {
                let mask = field_bits(field)?;
                u128::from((word & mask).checked_shr(u32::try_from(field.bit_offset).ok()?)?)
            } else {
                let mut digit = 0_u128;
                for bit in 0..field.bit_width {
                    let absolute = field.bit_offset.checked_add(usize::from(bit))?;
                    if row.get(absolute / 8)? & (1 << (absolute % 8)) != 0 {
                        digit |= 1_u128.checked_shl(u32::from(bit))?;
                    }
                }
                digit
            };
            (digit < radix).then_some(rank.checked_mul(radix)?.checked_add(digit)?)
        })
    }
}

fn direct_frame(
    operation: &NativeOperation,
    writes: &[Write<'_>],
    narrow: bool,
) -> Option<DirectFrame> {
    if writes.iter().any(|write| write.native.optional) {
        return None;
    }
    let fields = writes.iter().try_fold(0_u64, |set, write| {
        Some(set | 1_u64.checked_shl(write.native.index)?)
    })?;
    let mut assigned = 0;
    let singleton = operation
        .postconditions
        .iter()
        .all(|clause| singleton_assignments(clause, clause.root, writes, &mut assigned, 0))
        && assigned == fields;
    if singleton && (narrow || writes.is_empty()) {
        return Some(DirectFrame {
            width: 1,
            full_domain: false,
        });
    }
    // Checked narrowing starts a new defined prefix at each clause.
    if narrow && !operation.postconditions.iter().all(leaves_full_domain) {
        return None;
    }
    let width = writes.iter().try_fold(1_u128, |width, write| {
        width.checked_mul(radix(&write.native.domain)?)
    })?;
    Some(DirectFrame {
        width,
        full_domain: true,
    })
}

/// Prove that checked post-target collection stops before its first target.
/// This only proves rank shape. The prepared position executor still owns
/// semantic eligibility and the postcondition verdict.
fn leaves_full_domain(clause: &NativeClause) -> bool {
    let mut index = clause.root;
    for _ in 0..64 {
        let Some(node) = clause.nodes.get(index) else {
            return false;
        };
        match node.expression {
            // Target collection visits the left conjunct first. If it stops
            // there without a target, the right conjunct cannot narrow.
            Expr::And(left, _) => index = left,
            Expr::Or(left, right) => {
                return reads_post(clause, left, 0) && reads_post(clause, right, 0);
            }
            // Neither shape can orient a post field. Arithmetic and checked
            // coercions are opaque to the defined-prefix walk, even when
            // the coercion just widens a literal in a parent guard. Retain
            // the full rank space and let the provider decide the guard.
            Expr::Equal(left, right) => {
                let coerced = |operand: usize| {
                    matches!(
                        clause.nodes.get(operand).map(|node| &node.expression),
                        Some(Expr::Coerce { .. })
                    )
                };
                return (integer_computation(clause, left) && integer_computation(clause, right))
                    || ((coerced(left) || coerced(right))
                        && pre_only(clause, left, false, 0)
                        && pre_only(clause, right, false, 0));
            }
            _ => return false,
        }
    }
    false
}

fn integer_computation(clause: &NativeClause, mut index: usize) -> bool {
    for _ in 0..64 {
        let Some(node) = clause.nodes.get(index) else {
            return false;
        };
        if !matches!(node.domain, NativeValueDomain::Integer { .. }) {
            return false;
        }
        match node.expression {
            Expr::IntegerAdd(..) | Expr::IntegerSubtract(..) => return true,
            Expr::Pre(child) | Expr::IntegerIdentity(child) | Expr::Coerce { value: child, .. } => {
                index = child;
            }
            _ => return false,
        }
    }
    false
}

fn singleton_assignments(
    clause: &NativeClause,
    index: usize,
    writes: &[Write<'_>],
    assigned: &mut u64,
    depth: usize,
) -> bool {
    if depth == 64 {
        return false;
    }
    let Some(node) = clause.nodes.get(index) else {
        return false;
    };
    let target = |index: usize| match clause.nodes.get(index).map(|node| &node.expression) {
        Some(Expr::Field {
            object,
            field,
            observation: NativeObservation::Post,
        }) if receiver(clause, *object) => Some(*field),
        _ => None,
    };
    let (field, source) = match node.expression {
        Expr::Literal(NativeLiteral::Boolean(true)) => return true,
        Expr::And(left, right) => {
            return singleton_assignments(clause, left, writes, assigned, depth + 1)
                && singleton_assignments(clause, right, writes, assigned, depth + 1);
        }
        Expr::Equal(left, right) => match (target(left), target(right)) {
            (Some(field), None) => (field, Some(right)),
            (None, Some(field)) => (field, Some(left)),
            _ => return false,
        },
        Expr::Field { .. } | Expr::Not(_) => {
            let direct = match node.expression {
                Expr::Not(field) => field,
                _ => index,
            };
            let Some(field) = target(direct) else {
                return false;
            };
            (field, None)
        }
        _ => return false,
    };
    let Some(write) = writes.iter().find(|write| write.native.index == field) else {
        return false;
    };
    let admitted = match source {
        Some(source) => {
            pre_only(clause, source, false, depth + 1)
                && includes(&write.native.domain, &clause.nodes[source].domain)
        }
        None => matches!(write.native.domain, NativeValueDomain::Boolean),
    };
    let Some(bit) = 1_u64.checked_shl(field) else {
        return false;
    };
    if !admitted || *assigned & bit != 0 {
        return false;
    }
    *assigned |= bit;
    true
}

fn pre_only(clause: &NativeClause, index: usize, pre: bool, depth: usize) -> bool {
    if depth == 64 {
        return false;
    }
    match clause.nodes.get(index).map(|node| &node.expression) {
        Some(
            Expr::Literal(NativeLiteral::Boolean(_) | NativeLiteral::Integer(_)) | Expr::Local(_),
        ) => true,
        Some(Expr::Field {
            object,
            observation,
            ..
        }) => receiver(clause, *object) && (pre || *observation == NativeObservation::Pre),
        Some(Expr::Pre(child)) => pre_only(clause, *child, true, depth + 1),
        // IntegerIdentity can come from an explicit conversion. Checked
        // post-target collection treats that form as opaque outside pre.
        Some(Expr::IntegerIdentity(child)) if pre => pre_only(clause, *child, pre, depth + 1),
        Some(Expr::Coerce { value: child, .. }) => pre_only(clause, *child, pre, depth + 1),
        _ => false,
    }
}

fn receiver(clause: &NativeClause, object: Option<usize>) -> bool {
    object.is_none_or(|object| {
        let Some(Expr::Local(slot)) = clause.nodes.get(object).map(|node| &node.expression) else {
            return false;
        };
        clause
            .parameters
            .iter()
            .any(|parameter| parameter.slot == *slot && parameter.name.as_deref() == Some("self"))
    })
}

fn reads_post(clause: &NativeClause, index: usize, depth: usize) -> bool {
    if depth == 64 {
        return false;
    }
    match clause.nodes.get(index).map(|node| &node.expression) {
        Some(Expr::Field {
            observation: NativeObservation::Post,
            ..
        }) => true,
        Some(
            Expr::IntegerIdentity(child) | Expr::Coerce { value: child, .. } | Expr::Not(child),
        ) => reads_post(clause, *child, depth + 1),
        Some(
            Expr::And(left, right)
            | Expr::Or(left, right)
            | Expr::Equal(left, right)
            | Expr::IntegerAdd(left, right)
            | Expr::IntegerSubtract(left, right, _),
        ) => reads_post(clause, *left, depth + 1) || reads_post(clause, *right, depth + 1),
        _ => false,
    }
}

fn radix(domain: &NativeValueDomain) -> Option<u128> {
    match domain {
        NativeValueDomain::Boolean => Some(2),
        NativeValueDomain::Integer { .. } => {
            let (low, high) = interval(domain)?;
            high.abs_diff(low).checked_add(1)
        }
        _ => None,
    }
}

fn includes(target: &NativeValueDomain, source: &NativeValueDomain) -> bool {
    if matches!(
        (target, source),
        (NativeValueDomain::Boolean, NativeValueDomain::Boolean)
    ) {
        return true;
    }
    interval(target)
        .zip(interval(source))
        .is_some_and(|((lo, hi), (min, max))| lo <= min && max <= hi)
}

fn interval(domain: &NativeValueDomain) -> Option<(i128, i128)> {
    let NativeValueDomain::Integer { lower, upper, .. } = domain else {
        return None;
    };
    Some((lower.parse().ok()?, upper.parse().ok()?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::{
        runtime_contract::ActionKernel,
        sampled::world::{initial, Model, Operation, World},
        test_route::with_ctx,
    };
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FR-1097-AC-9")]
    fn fixed_provider_fault_precedes_preflight_and_publication() {
        use crate::simulation::model::NativeScalarPositionExecutor;
        use std::sync::{Arc, Mutex};

        struct FaultingPlan {
            root: [u8; 8],
            actions: Vec<(usize, NativeScalarAction)>,
            invoked: Arc<Mutex<Vec<u32>>>,
            fail_second: bool,
        }

        impl NativeScalarPlan for FaultingPlan {
            fn root(&self) -> u64 {
                u64::from_le_bytes(self.root)
            }
            fn fixed_root(&self) -> Option<&[u8]> {
                Some(&self.root)
            }
            fn key_bits(&self) -> u32 {
                3
            }
            fn action_count(&self) -> u32 {
                2
            }
            fn action(&self, index: u32) -> Option<&NativeScalarAction> {
                self.actions.get(index as usize).map(|(_, label)| label)
            }
            fn action_binding(&self, index: u32) -> Option<(usize, usize, usize)> {
                self.actions
                    .get(index as usize)
                    .map(|(operation, _)| (*operation, 0, 0))
            }
            fn position_executor(&self) -> Option<&dyn NativeScalarPositionExecutor> {
                Some(self)
            }
        }

        impl NativeScalarPositionExecutor for FaultingPlan {
            fn execute_position(
                &self,
                index: u32,
                parent: &[u8],
                post: &mut [u8],
            ) -> Result<NativeScalarPositionOutcome, NativeKernelProviderFailure> {
                self.invoked.lock().unwrap().push(index);
                if index == 0 || !self.fail_second {
                    post.copy_from_slice(parent);
                    return Ok(NativeScalarPositionOutcome::Enabled);
                }
                Err(NativeKernelProviderFailure::Backend)
            }
        }

        struct StopSink {
            provider_failed: bool,
            paged: bool,
            preflight: bool,
            observed: usize,
        }
        impl SuccessorSink for StopSink {
            type Error = ExpansionFailure;
            fn observes_disabled(&self) -> bool {
                false
            }
            fn preflight_complete(&mut self, _: &mut EvalContext<'_>) -> Result<(), Self::Error> {
                assert!(self.paged, "the private provider scan faulted");
                assert!(!self.preflight);
                self.preflight = true;
                Ok(())
            }
            fn producer_room(&self) -> Option<ResidentUsage> {
                self.paged.then_some(ResidentUsage {
                    staged_output_slots: 1,
                    staged_output_bytes: 8 + std::mem::size_of::<(u128, u128)>() as u128,
                    ..ResidentUsage::default()
                })
            }
            fn observe(
                &mut self,
                _: ExpansionEvent<'_>,
                _: &mut EvalContext<'_>,
            ) -> Result<(), Self::Error> {
                assert!(self.preflight, "the first row must stay private");
                self.observed += 1;
                Ok(())
            }
            fn native_provider_failure(
                &mut self,
                provider: NativeExpansionProviderStop,
            ) -> Self::Error {
                assert_eq!(provider.failure, NativeKernelProviderFailure::Backend);
                self.provider_failed = true;
                stop(BROKEN)
            }
        }

        let world = World::new(&Model {
            package: "test/fixed-provider-fault",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![("Level", 0, 4)],
            fields: vec![("v", "ix://test/fixed-provider-fault/Level".into())],
            operations: ["keep", "advance"]
                .into_iter()
                .map(|name| Operation {
                    name,
                    parameters: vec![],
                    modifies: vec!["v"],
                })
                .collect(),
            body: "post Retain using v on M::Cell::keep { self.v = 0 }
                   post Advance using v on M::Cell::advance { self.v = 0 }
                   invariant TypeOK using v on M::Cell at current { self.v <= 4 }"
                .into(),
            initial: json!({"v": {"integer": "0"}}),
        });
        let system = &world.system();
        with_ctx(|eval| {
            let ir = system
                .native_model_ir(eval, &mut || Ok::<(), ExpansionFailure>(()))
                .unwrap()
                .unwrap();
            let initial = initial(system);
            let mut relation = system
                .borrowed_relation(&initial, "TypeOK", eval)
                .unwrap()
                .unwrap();
            let root = relation
                .root()
                .with_row_bytes(|bytes| bytes.try_into().unwrap())
                .unwrap();
            let mut actions = relation
                .general
                .actions
                .iter()
                .map(|binding| {
                    let operation = ir
                        .operations
                        .iter()
                        .position(|operation| operation.declaration == binding.application.key)
                        .unwrap();
                    let label = relation
                        .general
                        .label(
                            system,
                            binding.bindings.start * relation.general.frame_stride,
                            eval,
                        )
                        .unwrap();
                    (operation, label)
                })
                .collect::<Vec<_>>();
            actions.sort_unstable_by(|left, right| left.1.key.cmp(&right.1.key));
            let invoked = Arc::new(Mutex::new(Vec::new()));
            let plan = Box::new(FaultingPlan {
                root,
                actions: actions
                    .iter()
                    .map(|(operation, label)| {
                        (
                            *operation,
                            NativeScalarAction {
                                key: label.key.clone(),
                                transition: label.transition.clone(),
                            },
                        )
                    })
                    .collect(),
                invoked: Arc::clone(&invoked),
                fail_second: true,
            });
            let positions = relation
                .general
                .bind_packed_positions(plan, &ir, system, &relation.layout, eval)
                .unwrap()
                .expect("fixed positions");
            relation.general.install_packed_positions(positions);
            let mut sink = StopSink {
                provider_failed: false,
                paged: false,
                preflight: false,
                observed: 0,
            };
            let result = relation
                .root()
                .with_row_view(|row| {
                    let context = relation.context(NativeParentOrdinal(0), row).unwrap();
                    relation.expand(
                        row,
                        &context,
                        eval,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )
                })
                .unwrap();
            assert!(result.is_err());
            assert!(sink.provider_failed);
            assert_eq!(relation.packed_action_execution(), (true, false));
            assert!(!relation.scalar_specialized());
            assert_eq!(*invoked.lock().unwrap(), [0, 1]);
            assert!(relation.completed_delivery().is_none());
            let entered = relation
                .entered_delivery()
                .expect("the failed parent entered C3");
            assert!(entered.staged);
            assert!(!entered.direct);

            invoked.lock().unwrap().clear();
            let positions = relation
                .general
                .bind_packed_positions(
                    Box::new(FaultingPlan {
                        root,
                        actions,
                        invoked: Arc::clone(&invoked),
                        fail_second: false,
                    }),
                    &ir,
                    system,
                    &relation.layout,
                    eval,
                )
                .unwrap()
                .expect("fixed positions with one output slot");
            relation.general.install_packed_positions(positions);
            let mut sink = StopSink {
                provider_failed: false,
                paged: true,
                preflight: false,
                observed: 0,
            };
            relation
                .root()
                .with_row_view(|row| {
                    let context = relation.context(NativeParentOrdinal(0), row).unwrap();
                    relation.expand(
                        row,
                        &context,
                        eval,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )
                })
                .unwrap()
                .unwrap();
            assert_eq!(sink.observed, 2);
            assert_eq!(*invoked.lock().unwrap(), [0, 1]);
        });
    }

    #[test]
    #[trace("FR-1070-AC-5", "FR-1097-AC-9")]
    fn classic_die_hard_exports_guarded_pours_for_both_claims() {
        let package = "example/qsl-5114/die-hard";
        let program = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../fsl-bench/models/qsl-5114/requests/die-hard/program.fsl"
        ));
        let (_, clauses) = program.split_once("\ninvariant ").unwrap();
        let world = World::new(&Model {
            package,
            object: "Jugs",
            population: "states",
            key: "a",
            integers: vec![("Big", 0, 5), ("Small", 0, 3)],
            fields: vec![
                ("big", format!("ix://{package}/Big")),
                ("small", format!("ix://{package}/Small")),
            ],
            operations: [
                ("fillBig", vec!["big"]),
                ("fillSmall", vec!["small"]),
                ("emptyBig", vec!["big"]),
                ("emptySmall", vec!["small"]),
                ("pourBigToSmall", vec!["big", "small"]),
                ("pourSmallToBig", vec!["big", "small"]),
            ]
            .into_iter()
            .map(|(name, modifies)| Operation {
                name,
                parameters: Vec::new(),
                modifies,
            })
            .collect(),
            body: format!("invariant {clauses}"),
            initial: json!({"big": {"integer": "0"}, "small": {"integer": "0"}}),
        });
        let check = |system: ModelSystem<'_>| {
            with_ctx(|eval| {
                let ir = system
                    .native_model_ir(eval, &mut || Ok::<(), ExpansionFailure>(()))
                    .expect("the authored guarded narrowing exports")
                    .expect("the classic model has a native layout");
                assert_eq!(ir.operations.len(), 6);
                for claim in ["TypeOK", "NotSolved"] {
                    let relation = system
                        .borrowed_relation(&initial(&system), claim, eval)
                        .unwrap()
                        .unwrap();
                    assert!(relation.predicates.has_selected_invariant());
                }
                for pour in ["pourBigToSmall", "pourSmallToBig"] {
                    let operation = ir
                        .operations
                        .iter()
                        .find(|op| op.declaration.node.rsplit('/').next() == Some(pour))
                        .unwrap();
                    let [post] = operation.postconditions.as_slice() else {
                        panic!("expected one postcondition for {pour}");
                    };
                    assert!(matches!(post.nodes[post.root].expression, Expr::Or(..)));
                    let retained_arithmetic = post.nodes.iter().filter_map(|node| {
                        let Expr::IntegerIdentity(child) = node.expression else {
                            return None;
                        };
                        Some(&post.nodes[child].expression)
                    });
                    let mut addition = false;
                    let mut subtraction = false;
                    for expression in retained_arithmetic {
                        addition |= matches!(expression, Expr::IntegerAdd(..));
                        subtraction |= matches!(expression, Expr::IntegerSubtract(..));
                    }
                    assert!(
                        addition && subtraction,
                        "both guarded arms of {pour} export"
                    );
                }
            });
        };
        check(world.system());
        world.with_package_system(check);
    }

    #[test]
    #[trace("FR-1070-AC-1", "FR-1097-AC-9")]
    fn authored_packed_ranks_keep_checked_narrowing_boundaries() {
        let package = "test/packed-frame-ranks";
        let small = format!("ix://{package}/Small");
        let large = format!("ix://{package}/Large");
        let fixed = format!("ix://{package}/Fixed");
        let conservation = "self.x + self.y = pre(self.x) + pre(self.y)
                            and (self.x = 0 or self.y = 5)";
        let world = World::new(&Model {
            package,
            object: "Jugs",
            population: "jugs",
            key: "a",
            integers: vec![("Small", 0, 3), ("Large", 0, 5), ("Fixed", 0, 0)],
            fields: vec![("x", small.clone()), ("y", large), ("fixed", fixed)],
            operations: [
                "pour",
                "priorTarget",
                "otherClause",
                "move",
                "convertMove",
                "guarded",
                "opposite",
                "postGuard",
                "fixedOnly",
            ]
            .into_iter()
            .map(|name| Operation {
                name,
                parameters: match name {
                    "move" | "convertMove" => vec![("destination", small.clone())],
                    _ => Vec::new(),
                },
                modifies: match name {
                    "move" | "convertMove" | "guarded" | "opposite" | "postGuard" => vec!["x"],
                    "fixedOnly" => vec!["fixed"],
                    _ => vec!["x", "y"],
                },
            })
            .collect(),
            body: format!(
                "invariant TypeOK using v on M::Jugs at current {{ self.x >= 0 }}
                 post Pour using v on M::Jugs::pour {{ {conservation} }}
                 post Prior using v on M::Jugs::priorTarget {{ self.x = 0 and ({conservation}) }}
                 post One using v on M::Jugs::otherClause {{ {conservation} }}
                 post Two using v on M::Jugs::otherClause {{ self.x = 0 }}
                 pre MoveGuard using v on M::Jugs::move {{ self.x != destination }}
                 post Move using v on M::Jugs::move {{ self.x = destination }}
                 post Guarded using v on M::Jugs::guarded {{
                    pre(self.x) = 2 and (pre(self.y) = 3 or pre(self.y) = 4) and self.x = 1
                 }}
                 post Opposite using v on M::Jugs::opposite {{
                    pre(self.y) = 0 and self.x = 2
                 }}
                 post PostGuard using v on M::Jugs::postGuard {{
                    self.x = 1 and (self.y = 0 or self.y = 3)
                 }}
                 post ConvertMove using v on M::Jugs::convertMove {{
                    convert<Integer>(self.x) = convert<Integer>(destination)
                 }}"
            ),
            initial: json!({"x": {"integer": "2"}, "y": {"integer": "4"}, "fixed": {"integer": "0"}}),
        });
        let system = world.system();
        with_ctx(|eval| {
            let ir = system
                .native_model_ir(eval, &mut || Ok::<(), ExpansionFailure>(()))
                .unwrap()
                .expect("native IR");
            let layout = system.packed_layout(eval).unwrap().expect("packed layout");
            let object = &ir.layout.objects[0];
            let reference = &ir.layout.references[0].reference;
            let mut frames = BTreeMap::new();
            for operation in &ir.operations {
                let name = operation.declaration.node.rsplit('/').next().unwrap();
                let mut writes = Vec::new();
                for action in &operation.frame {
                    let super::super::super::super::native_ir::NativeFrameAction::WriteField {
                        field,
                        ..
                    } = action
                    else {
                        panic!("expected a field write");
                    };
                    let native = object.variants[0]
                        .fields
                        .iter()
                        .find(|candidate| candidate.index == *field)
                        .unwrap();
                    let field = layout
                        .field_id(&object.identity.population, reference, &native.declaration)
                        .and_then(|field| layout.field(field))
                        .unwrap();
                    writes.push(Write {
                        declaration: &native.declaration,
                        field,
                        native,
                    });
                }
                let type_key = system.type_key_of(reference).unwrap();
                let fields = &system.fields[type_key];
                writes.sort_unstable_by_key(|write| {
                    fields
                        .iter()
                        .position(|field| field.key == *write.declaration)
                });
                let frame = direct_frame(operation, &writes, !operation.postconditions.is_empty());
                match name {
                    "pour" | "move" | "guarded" | "opposite" | "fixedOnly" => {
                        let frame = frame.unwrap_or_else(|| {
                            let expressions: Vec<_> = operation
                                .postconditions
                                .iter()
                                .flat_map(|clause| &clause.nodes)
                                .map(|node| (&node.expression, &node.domain))
                                .collect();
                            panic!("{name} must have a direct rank: {expressions:?}");
                        });
                        assert_eq!(
                            (frame.width, frame.full_domain),
                            match name {
                                "pour" => (24, true),
                                "guarded" | "opposite" => (4, true),
                                "fixedOnly" => {
                                    assert_eq!(writes[0].native.bit_width, 0);
                                    (1, true)
                                }
                                _ => (1, false),
                            }
                        );
                        frames.insert(
                            name,
                            (
                                frame,
                                Position {
                                    index: 0,
                                    custody_index: 0,
                                    arguments: Vec::new(),
                                    ranks: Vec::new(),
                                    writes,
                                    write_mask: 0,
                                    fixed_write_mask: Vec::new(),
                                    direct_frame: Some(frame),
                                },
                            ),
                        );
                    }
                    "priorTarget" | "otherClause" | "postGuard" => {
                        assert!(frame.is_none(), "{name}")
                    }
                    "convertMove" => {
                        let [clause] = operation.postconditions.as_slice() else {
                            panic!("expected one authored conversion clause");
                        };
                        let Expr::Equal(_, rhs) = clause.nodes[clause.root].expression else {
                            panic!("expected the authored equality");
                        };
                        assert!(matches!(
                            clause.nodes[rhs].expression,
                            Expr::IntegerIdentity(_)
                        ));
                        assert!(!pre_only(clause, rhs, false, 0));
                        assert!(frame.is_none(), "explicit conversion must stay staged");
                    }
                    _ => panic!("unexpected operation {name}"),
                }
            }

            struct Ranks<'a, 's> {
                frames: &'a BTreeMap<&'s str, (DirectFrame, Position<'s>)>,
                visits: BTreeMap<&'s str, usize>,
            }
            impl SuccessorSink for Ranks<'_, '_> {
                type Error = ExpansionFailure;

                fn observe(
                    &mut self,
                    event: ExpansionEvent<'_>,
                    _: &mut EvalContext<'_>,
                ) -> Result<(), Self::Error> {
                    if let ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) =
                        event
                    {
                        let name = step.operation().node.rsplit('/').next().unwrap();
                        if let Some((&name, (frame, position))) = self.frames.get_key_value(name) {
                            let row = step.post_state().bytes();
                            let rank = position.direct_rank(*frame, row).unwrap();
                            assert_eq!(step.choice(), NativeRank::Present(rank), "{name}");
                            *self.visits.entry(name).or_default() += 1;
                        }
                    }
                    Ok(())
                }
            }
            let start = initial(&system);
            let relation = system
                .interpreted_borrowed_relation(&start, "TypeOK", eval)
                .unwrap()
                .unwrap();
            let parent = relation.root().row_view().unwrap();
            let context = relation.context(NativeParentOrdinal(0), parent).unwrap();
            let mut sink = Ranks {
                frames: &frames,
                visits: BTreeMap::new(),
            };
            relation
                .expand(
                    parent,
                    &context,
                    eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut sink,
                )
                .unwrap();
            assert_eq!(
                sink.visits,
                BTreeMap::from([("fixedOnly", 1), ("guarded", 1), ("move", 3), ("pour", 1)])
            );
        });
    }
}
