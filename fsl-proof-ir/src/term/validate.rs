// SPDX-License-Identifier: AGPL-3.0-or-later
//! Validate dominance, ordered block joins and proof goals before sealing.

use ix_trace_rs::implements;

use crate::law::{Law, OperationId};
use crate::shape::{Extent, ScalarLaw, Shape};

use super::{
    storage, Block, BlockId, CoverRole, DiagnosticCode, EffectSet, GoalRecord, Instruction, Op,
    PreparedMember, Program, ProgramBuilder, ProgramId, ProofRefusal, TypedSlot,
};

impl<'a, Job, Snapshot, Abi> ProgramBuilder<'a, Job, Snapshot, Abi> {
    /// Define a reserved block, checking dominance and single assignment in region order.
    #[implements("FSpec-FR-840-AC-6", "FR-277-AC-1")]
    pub fn define_block(
        &mut self,
        block: BlockId,
        params: Box<[TypedSlot]>,
        body: Box<[Instruction<'a>]>,
        exit: Instruction<'a>,
    ) -> Result<(), ProofRefusal<'a>> {
        self.require(block.arena, block.index, self.blocks.len())?;
        let (bounds, owner) = self
            .evaluation
            .ok_or_else(|| self.diagnostic(DiagnosticCode::MissingMember))?;
        bounds.poll()?;
        let mut scratch = owner.reserve(0)?;
        let mut defined = storage::marks(self.slots.len(), bounds, &mut scratch, owner)?;
        for &(slot, shape) in &params {
            bounds.poll()?;
            self.check_typed_slot(slot, shape)?;
            if slot.site().is_some() {
                return Err(self.diagnostic(DiagnosticCode::InvalidProgram).into());
            }
            if std::mem::replace(&mut defined[slot.index as usize], true) {
                return Err(self.diagnostic(DiagnosticCode::DuplicateMember).into());
            }
        }
        for instruction in body.iter().chain(std::iter::once(&exit)) {
            bounds.poll()?;
            self.require(
                instruction.site.arena,
                instruction.site.index,
                self.sites.len(),
            )?;
            for slot in instruction.inputs.iter().chain(
                instruction
                    .children
                    .iter()
                    .flat_map(|(_, args)| args.iter()),
            ) {
                bounds.poll()?;
                if !defined[slot.index as usize] {
                    return Err(self.diagnostic(DiagnosticCode::InvalidProgram).into());
                }
            }
            for (slot, _) in &instruction.outputs {
                bounds.poll()?;
                if std::mem::replace(&mut defined[slot.index as usize], true) {
                    return Err(self.diagnostic(DiagnosticCode::DuplicateMember).into());
                }
            }
        }
        if !matches!(
            exit.operation,
            Op::Return | Op::Undefined(_) | Op::Refused(_)
        ) {
            return Err(self.diagnostic(DiagnosticCode::InvalidProgram).into());
        }
        for instruction in &body {
            bounds.poll()?;
            if matches!(
                instruction.operation,
                Op::Return | Op::Undefined(_) | Op::Refused(_)
            ) {
                return Err(self.diagnostic(DiagnosticCode::InvalidProgram).into());
            }
        }
        let slot = &mut self.blocks[block.index as usize];
        if slot.is_some() {
            return Err(self.diagnostic(DiagnosticCode::DuplicateMember).into());
        }
        *slot = Some(Block { params, body, exit });
        Ok(())
    }

    /// Finalize the internal checked lowerer's program.
    #[allow(
        dead_code,
        reason = "the checked semantic lowerer owns this transition"
    )]
    #[implements("FSpec-FR-840-AC-6")]
    pub(crate) fn seal(
        self,
        entry: BlockId,
    ) -> Result<PreparedMember<'a, Job, Snapshot, Abi>, ProofRefusal<'a>> {
        self.require(entry.arena, entry.index, self.blocks.len())?;
        let missing = self.diagnostic(DiagnosticCode::MissingMember);
        let invalid = self.diagnostic(DiagnosticCode::InvalidProgram);
        let duplicate = self.diagnostic(DiagnosticCode::DuplicateMember);
        let foreign = self.diagnostic(DiagnosticCode::ForeignOwner);
        let (bounds, owner) = self.evaluation.ok_or(missing)?;
        bounds.poll()?;
        if self.goals == 0 {
            return Err(missing.into());
        }
        let prepared = self.shape_storage.is_some();
        let mut retained = self.shape_storage.unwrap_or(owner.reserve(0)?);
        let mut scratch = owner.reserve(0)?;
        let (shapes, shape_overlap) = storage::seal(self.shapes, bounds, owner)?.ok_or(missing)?;
        if prepared {
            drop(shape_overlap);
        } else {
            retained.merge(shape_overlap).map_err(|_| foreign)?;
        }
        let (blocks, block_overlap) = storage::seal(self.blocks, bounds, owner)?.ok_or(missing)?;
        if prepared {
            drop(block_overlap);
        } else {
            retained.merge(block_overlap).map_err(|_| foreign)?;
        }
        let mut reached = storage::marks(blocks.len(), bounds, &mut scratch, owner)?;
        let mut reads = storage::marks(self.sites.len(), bounds, &mut scratch, owner)?;
        let mut read_count = 0;
        let mut goals = Vec::new();
        storage::reserve(&mut goals, self.goals as usize, &mut scratch, owner)?;
        for _ in 0..self.goals {
            bounds.poll()?;
            goals.push(None);
        }
        let mut pending = Vec::new();
        storage::push(&mut pending, entry, &mut scratch, owner)?;
        while let Some(id) = pending.pop() {
            bounds.poll()?;
            if std::mem::replace(&mut reached[id.index as usize], true) {
                continue;
            }
            let block = &blocks[id.index as usize];
            for (position, instruction) in
                block.body.iter().chain(std::iter::once(&block.exit)).enumerate()
            {
                bounds.poll()?;
                if let Op::Cover(role) = instruction.operation {
                    let assertion = match role {
                        CoverRole::PremiseTruth => position
                            .checked_sub(1)
                            .and_then(|prior| block.body.get(prior))
                            .filter(|candidate| matches!(candidate.operation, Op::Assert(_))),
                        CoverRole::AssertionReached(goal) => block
                            .body
                            .get(position + 1)
                            .filter(|candidate| matches!(candidate.operation, Op::Assert(id) if id == goal)),
                    };
                    if !assertion.is_some_and(|assertion| {
                        assertion.inputs() == instruction.inputs()
                            && assertion.site() == instruction.site()
                            && assertion.origin().same(instruction.origin())
                    }) {
                        return Err(invalid.into());
                    }
                }
                if let Op::Assert(goal) = instruction.operation {
                    let [condition] = instruction.inputs.as_ref() else {
                        return Err(invalid.into());
                    };
                    let record = GoalRecord {
                        id: goal,
                        block: id,
                        condition: *condition,
                        site: instruction.site,
                        origin: instruction.origin,
                    };
                    if goals[goal.index as usize].replace(record).is_some() {
                        return Err(duplicate.into());
                    }
                }
                if matches!(instruction.operation, Op::Read)
                    && !std::mem::replace(&mut reads[instruction.site.index as usize], true)
                {
                    read_count += 1;
                }
                for (child, _) in &instruction.children {
                    bounds.poll()?;
                    storage::push(&mut pending, *child, &mut scratch, owner)?;
                }
            }
        }
        let (goals, goal_storage) = storage::seal(goals, bounds, owner)?.ok_or(missing)?;
        retained.merge(goal_storage).map_err(|_| foreign)?;
        if read_count != self.reads.len() {
            return Err(missing.into());
        }
        let mut expected = self.expected_reads.iter().cloned().filter(|read| {
            self.computed_goal
                .as_ref()
                .is_none_or(|goal| !goal.same(read))
        });
        for site in &self.reads {
            bounds.poll()?;
            if !reads[site.index as usize] {
                return Err(missing.into());
            }
            if !expected.next().is_some_and(|original| {
                self.sites[site.index as usize]
                    .value()
                    .is_some_and(|site| site.read().same(&original))
            }) {
                return Err(invalid.into());
            }
        }
        if expected.next().is_some() {
            return Err(invalid.into());
        }
        let mut definitions = storage::marks(self.slots.len(), bounds, &mut scratch, owner)?;
        for block in &blocks {
            bounds.poll()?;
            for (slot, _) in block
                .params
                .iter()
                .chain(block.body.iter().flat_map(|op| op.outputs.iter()))
            {
                bounds.poll()?;
                if std::mem::replace(&mut definitions[slot.index as usize], true) {
                    return Err(duplicate.into());
                }
            }
            for instruction in block.body.iter().chain(std::iter::once(&block.exit)) {
                bounds.poll()?;
                let binding = match instruction.operation() {
                    Op::Apply(id) => match &self.laws[id.index as usize] {
                        Law::Catalog(law) if law.operation() == OperationId::ControlLet => {
                            instruction.binding_body(law).ok_or(invalid)?;
                            true
                        }
                        _ => false,
                    },
                    _ => false,
                };
                for (position, (child, arguments)) in instruction.children.iter().enumerate() {
                    bounds.poll()?;
                    let child = &blocks[child.index as usize];
                    let parameters = child.params();
                    let dynamic = if let Op::Iterate(_, law) = instruction.operation() {
                        let Law::Catalog(law) = &self.laws[law.index as usize] else {
                            return Err(invalid.into());
                        };
                        let [source, seed @ ..] = instruction.inputs() else {
                            return Err(invalid.into());
                        };
                        let source = self.slots[source.index as usize];
                        let Shape::Seq { elem, .. } = &shapes[source.index as usize] else {
                            return Err(invalid.into());
                        };
                        let [result] = child.exit().inputs() else {
                            return Err(invalid.into());
                        };
                        let result_shape = self.slots[result.index as usize];
                        let result_domain = &shapes[result_shape.index as usize];
                        let output = instruction.outputs()[0].1;
                        let valid_result = if law.accumulation() {
                            let seed = match (law.operation(), seed) {
                                (OperationId::CollectionFold, [seed]) => {
                                    self.slots[seed.index as usize]
                                }
                                (OperationId::CollectionReduce, []) => *elem,
                                _ => return Err(invalid.into()),
                            };
                            match (
                                self.shape_domains[seed.index as usize],
                                self.shape_domains[result_shape.index as usize],
                                self.shape_domains[output.index as usize],
                            ) {
                                (Some(seed), Some(body), Some(result)) => {
                                    seed.try_eq_bounded(result, bounds, owner)?
                                        && body.try_eq_bounded(result, bounds, owner)?
                                }
                                _ => false,
                            }
                        } else if law.operation() == OperationId::CollectionFlatMap {
                            match (
                                self.shape_domains[source.index as usize],
                                self.shape_domains[result_shape.index as usize],
                                self.shape_domains[output.index as usize],
                            ) {
                                (Some(source), Some(body), Some(result)) => {
                                    law.admits_flat_map(source, body, result, bounds, owner)?
                                }
                                _ => false,
                            }
                        } else if law.collection_visit() == Some(crate::law::CollectionVisit::Map) {
                            let Shape::Seq { elem, .. } = &shapes[output.index as usize] else {
                                return Err(invalid.into());
                            };
                            match (
                                self.shape_domains[elem.index as usize],
                                self.shape_domains[result_shape.index as usize],
                            ) {
                                (Some(expected), Some(actual)) => {
                                    expected.try_eq_bounded(actual, bounds, owner)?
                                }
                                _ => false,
                            }
                        } else if law.collection_visit() == Some(crate::law::CollectionVisit::Sum) {
                            match (
                                self.shape_domains[result_shape.index as usize],
                                self.shape_domains[output.index as usize],
                            ) {
                                (Some(summand), Some(total)) => {
                                    law.admits_sum(summand, total, bounds, owner)?
                                }
                                _ => false,
                            }
                        } else {
                            matches!(result_domain, Shape::Bool)
                        };
                        let formal_shapes = [output, *elem];
                        let formal_shapes = &formal_shapes[usize::from(!law.accumulation())..];
                        let formals = parameters.get(arguments.len()..).ok_or(invalid)?;
                        if !instruction
                            .checked_application()
                            .is_some_and(|checked| std::ptr::eq(checked, law.checked()))
                            || !matches!(child.exit().operation(), Op::Return)
                            || !valid_result
                            || formals.len() != formal_shapes.len()
                            || !formals.iter().zip(formal_shapes).all(
                                |((slot, shape), expected)| {
                                    slot.site().is_none() && shape == expected
                                },
                            )
                        {
                            return Err(invalid.into());
                        }
                        formal_shapes.len()
                    } else if let Op::Switch(tags) = instruction.operation() {
                        let [source] = instruction.inputs() else {
                            return Err(invalid.into());
                        };
                        let source = self.slots[source.index as usize];
                        if let Shape::Sum { arms, .. } = &shapes[source.index as usize] {
                            let tag = tags[position];
                            let arm = arms.get(tag.position() as usize).ok_or(invalid)?;
                            let formals = parameters.get(arguments.len()..).ok_or(invalid)?;
                            if arm.tag() != tag
                                || !arm.clock_places().is_empty()
                                || !instruction.checked_application().is_some_and(|checked| {
                                    checked.read().ok().and_then(|value| {
                                        OperationId::from_identity(value.identity)
                                    }) == Some(OperationId::ControlCase)
                                })
                                || formals.len() != arm.payload().len()
                            {
                                return Err(invalid.into());
                            }
                            for ((slot, shape), field) in formals.iter().zip(arm.payload()) {
                                bounds.poll()?;
                                if slot.site().is_some() || *shape != field.shape() {
                                    return Err(invalid.into());
                                }
                            }
                            formals.len()
                        } else {
                            0
                        }
                    } else {
                        0
                    };
                    if parameters.len() != arguments.len() + dynamic {
                        return Err(invalid.into());
                    }
                    for ((_, shape), argument) in parameters.iter().zip(arguments.iter()) {
                        bounds.poll()?;
                        if self.slots[argument.index as usize] != *shape {
                            return Err(invalid.into());
                        }
                    }
                    if (binding || matches!(instruction.operation, Op::Branch | Op::Switch(_)))
                        && matches!(child.exit().operation(), Op::Return)
                    {
                        let results = child.exit().inputs();
                        if results.len() != instruction.outputs.len() {
                            return Err(invalid.into());
                        }
                        for (result, (_, shape)) in results.iter().zip(&instruction.outputs) {
                            bounds.poll()?;
                            let result_shape = self.slots[result.index as usize];
                            if result_shape != *shape
                                && !((binding
                                    || matches!(instruction.operation, Op::Branch | Op::Switch(_)))
                                    && instruction.checked_application().is_some()
                                    && Self::same_native_join_domain(
                                        &shapes[result_shape.index as usize],
                                        &shapes[shape.index as usize],
                                    ))
                            {
                                return Err(invalid.into());
                            }
                        }
                    }
                }
            }
        }
        let program = Program {
            id: ProgramId {
                arena: self.arena,
                index: 0,
            },
            original: self.original,
            requirement: self.requirement,
            invariant_member: self.invariant_member,
            operation: self.operation,
            shapes,
            shape_domains: self.shape_domains.into_boxed_slice(),
            sites: self.sites.into(),
            reads: self.reads.into(),
            fields: self.fields.into(),
            laws: self.laws.into(),
            blocks,
            entry,
            kind: self.kind,
            calls: self.calls.into(),
            dependencies: self.dependencies.into(),
            goals,
            products: self.products.into(),
            constants: self.constants.into(),
            bounds: self.bounds,
            slots: self.slots.into(),
            effects: EffectSet {
                sites: self.effects.into(),
            },
            evaluation: self.evaluation,
            original_observation: self.original_observation,
            _shape_storage: Some(retained),
        };
        Ok(PreparedMember {
            job: self.member,
            invocation: self.invocation,
            program,
        })
    }

    /// Each occurrence can project its own shape ID for a native Boolean or
    /// integer. A checked branch may join those identical declared domains.
    fn same_native_join_domain(result: &Shape<'a>, destination: &Shape<'a>) -> bool {
        matches!(
            (result, destination),
            (Shape::Bool, Shape::Bool)
                | (
                    Shape::Scalar(ScalarLaw::Integral(Extent::Mathematical)),
                    Shape::Scalar(ScalarLaw::Integral(Extent::Mathematical)),
                )
        )
    }
}
