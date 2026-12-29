// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compile exact demand arms through the same ordered term worklist.

use super::*;

impl<'a, J, S, A, D: Declarations<'a>> Compiler<'a, '_, J, S, A, D> {
    pub(super) fn captured(&self, position: usize, slot: Slot) -> Slot {
        self.arms
            .last()
            .and_then(|arm| arm.params.get(position))
            .map_or(slot, |param| param.0)
    }

    pub(super) fn choose(
        &mut self,
        term: &'a CheckedTerm,
        demand: Conditional,
        target: Target<'a>,
        first: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let [selector] = &self.operands[first..] else {
            return Err(self.invalid());
        };
        if selector.domain.exact() != Some(&BOOLEAN_DOMAIN) {
            return Err(self.invalid());
        }
        let selector = selector.slot;
        self.operands.truncate(first);
        let yes = self.child(None)?;
        let no = self.child(None)?;
        let [take_true, take_false] = demand.arms;
        let yes_block = yes.0;
        let no_block = no.0;
        self.enqueue(Step::Join {
            term,
            target,
            selector,
            children: [yes, no],
        })?;
        self.enqueue(Step::BeginArm {
            block: no_block,
            checked: term,
            demand: take_false,
            target,
        })?;
        self.enqueue(Step::BeginArm {
            block: yes_block,
            checked: term,
            demand: take_true,
            target,
        })?;
        Ok(())
    }

    pub(super) fn child(&mut self, binding: Option<Slot>) -> Result<Child, ProofRefusal<'a>> {
        memory::reserve(&mut self.builder.blocks, 1, self.retained, self.storage)?;
        let block = self.builder.reserve_block()?;
        let inputs = self.inputs;
        let locals = &self.locals;
        let arm = self.arms.last();
        let count = inputs.len() + locals.len() + usize::from(binding.is_some());
        for _ in 0..count {
            self.bounds.poll()?;
        }
        let arguments = memory::boxed(
            (0..count).map(|position| capture(inputs, locals, arm, binding, position)),
            self.retained,
            self.storage,
        )?;
        Ok((block, arguments))
    }

    pub(super) fn begin_arm(
        &mut self,
        block: BlockId,
        term: &'a CheckedTerm,
        demand: Demand,
        target: Target<'a>,
    ) -> Result<(), ProofRefusal<'a>> {
        let CheckedTerm::Application {
            operation,
            arguments,
            ..
        } = term
        else {
            return Err(self.invalid());
        };
        let path = match demand {
            Demand::Operand(position) => arguments.get(position).ok_or_else(|| self.invalid())?,
            Demand::Boolean(_) if target.2 == &BOOLEAN_DOMAIN => term,
            Demand::Boolean(_) => return Err(self.invalid()),
        };
        let site = self.site_at(path, target.1, target.2)?;
        let result = (site, target.1, target.2);
        self.open_region(block, result, None, &[])?;
        self.enqueue(Step::EndArm)?;
        match demand {
            Demand::Operand(_) => self.enqueue(Step::Visit {
                term: path,
                placement: Placement::Arm(result),
            })?,
            Demand::Boolean(value) => {
                self.constant(Value::Boolean(value), result, Some(operation))?
            }
        }
        Ok(())
    }

    pub(super) fn open_region(
        &mut self,
        block: BlockId,
        result: Target<'a>,
        binding: Option<Slot>,
        dynamic: &[ShapeId],
    ) -> Result<(), ProofRefusal<'a>> {
        let mut buffered = Vec::new();
        let mut lease = self.storage.reserve(0)?;
        let count = self.inputs.len() + self.locals.len() + usize::from(binding.is_some());
        memory::reserve(
            &mut buffered,
            count + dynamic.len(),
            &mut lease,
            self.storage,
        )?;
        for position in 0..count {
            self.bounds.poll()?;
            let parent = capture(
                self.inputs,
                &self.locals,
                self.arms.last(),
                binding,
                position,
            );
            let shape = self.builder.slots[parent.ordinal() as usize];
            memory::reserve(&mut self.builder.slots, 1, self.retained, self.storage)?;
            let slot = self.builder.slot(shape)?;
            buffered.push((slot, shape));
        }
        for &shape in dynamic {
            self.bounds.poll()?;
            memory::reserve(&mut self.builder.slots, 1, self.retained, self.storage)?;
            buffered.push((self.builder.slot(shape)?, shape));
        }
        let params = memory::boxed(buffered.into_iter(), self.retained, self.storage)?;
        memory::push(
            &mut self.arms,
            Arm {
                block,
                params,
                body: Vec::new(),
                body_storage: self.storage.reserve(0)?,
                first: self.operands.len(),
                result,
            },
            &mut self.scratch,
            self.storage,
        )?;
        Ok(())
    }

    pub(super) fn end_arm(&mut self) -> Result<(), ProofRefusal<'a>> {
        let arm = self.arms.pop().ok_or_else(|| self.invalid())?;
        let [output] = &self.operands[arm.first..] else {
            return Err(self.invalid());
        };
        if !output
            .domain
            .try_eq_bounded(ReadDomain::Exact(arm.result.2), self.bounds, self.storage)?
        {
            return Err(self.invalid());
        }
        let inputs = memory::boxed(std::iter::once(output.slot), self.retained, self.storage)?;
        let exit = self.builder.instruction(InstructionInput {
            operation: Op::Return,
            inputs,
            outputs: Box::new([]),
            children: Box::new([]),
            site: arm.result.0,
            origin: self.original.occurrence(),
        })?;
        self.operands.truncate(arm.first);
        let body = memory::boxed(arm.body.into_iter(), self.retained, self.storage)?;
        self.builder.define_block(arm.block, arm.params, body, exit)
    }

    pub(super) fn join(
        &mut self,
        term: &'a CheckedTerm,
        target: Target<'a>,
        selector: Slot,
        children: [Child; 2],
    ) -> Result<(), ProofRefusal<'a>> {
        let inputs = memory::boxed(std::iter::once(selector), self.retained, self.storage)?;
        let children = memory::boxed(children.into_iter(), self.retained, self.storage)?;
        self.emit(
            Op::Branch,
            target,
            inputs,
            children,
            Some(InstructionSource::Application(term)),
        )
    }
}

fn capture(
    inputs: &[Input<'_>],
    locals: &[(Option<&CheckedNodeId>, Operand<'_>)],
    arm: Option<&Arm<'_>>,
    binding: Option<Slot>,
    position: usize,
) -> Slot {
    if let Some(param) = arm.and_then(|arm| arm.params.get(position)) {
        return param.0;
    }
    if let Some(input) = inputs.get(position) {
        return input.slot;
    }
    locals
        .get(position - inputs.len())
        .map(|(_, operand)| operand.slot)
        .or(binding)
        .expect("the capture positions include the optional new binding")
}
