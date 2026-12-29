// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower a checked union constructor with its selected original arm.

use super::*;
use crate::shape::{Shape, SumDeclaration, Tag};
use filament_contract_model::CheckedSemanticNodeV2;

impl<'a, J, S, A, D: Declarations<'a>> Compiler<'a, '_, J, S, A, D> {
    pub(super) fn begin_union(
        &mut self,
        path: &'a CheckedTerm,
        node: &'a CheckedSemanticNodeV2,
        placement: Placement<'a>,
    ) -> Result<(), ProofRefusal<'a>> {
        let CheckedTerm::Aggregate { members, .. } = &node.body else {
            return Err(self.invalid());
        };
        let [CheckedTerm::Binding { name, value, .. }] = members.as_slice() else {
            return Err(self.invalid());
        };
        let CheckedTerm::Aggregate {
            members: payload, ..
        } = value.as_ref()
        else {
            return Err(self.invalid());
        };
        for step in &self.pending {
            self.bounds.poll()?;
            if matches!(step, Step::ConstructUnion { source, .. } if std::ptr::eq(*source, &node.body))
            {
                return Err(self.invalid());
            }
        }
        let target = self.result_site(path, &node.semantic_type, placement)?;
        let Some(Shape::Sum {
            declaration: SumDeclaration::Union(_),
            arms,
        }) = &self.builder.shapes[target.1.ordinal() as usize]
        else {
            return Err(self.invalid());
        };
        let mut found = None;
        for arm in arms.iter() {
            self.bounds.poll()?;
            if arm
                .member()
                .is_some_and(|member| member.identifier() == name.as_ref())
            {
                if found.replace(arm).is_some() {
                    return Err(self.invalid());
                }
            }
        }
        let arm = found.ok_or_else(|| self.invalid())?;
        if !arm.clock_places().is_empty() {
            // Clock positions need the original observation's phase and place binding.
            return Err(self.missing());
        }
        if arm.payload().len() != payload.len() {
            return Err(self.invalid());
        }
        let tag = arm.tag();
        self.enqueue(Step::ConstructUnion {
            source: &node.body,
            tag,
            payload,
            target,
            first: self.operands.len(),
        })?;
        for term in payload.iter().rev() {
            self.bounds.poll()?;
            self.enqueue(Step::Visit {
                term,
                placement: Placement::Inferred,
            })?;
        }
        Ok(())
    }

    pub(super) fn construct_union(
        &mut self,
        tag: Tag,
        payload: &'a [CheckedTerm],
        target: Target<'a>,
        first: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let Some(Shape::Sum { arms, .. }) = &self.builder.shapes[target.1.ordinal() as usize]
        else {
            return Err(self.invalid());
        };
        let arm = arms
            .get(tag.position() as usize)
            .ok_or_else(|| self.invalid())?;
        let operands = &self.operands[first..];
        if operands.len() != payload.len() || operands.len() != arm.payload().len() {
            return Err(self.invalid());
        }
        for (operand, field) in operands.iter().zip(arm.payload()) {
            let domain = self.builder.shape_domains[field.shape().ordinal() as usize]
                .ok_or_else(|| self.missing())?;
            if !domain.try_eq_bounded(
                operand.domain.exact().ok_or_else(|| self.invalid())?,
                self.bounds,
                self.storage,
            )? {
                return Err(self.invalid());
            }
        }
        let inputs = memory::boxed(
            operands.iter().map(|operand| operand.slot),
            self.retained,
            self.storage,
        )?;
        self.operands.truncate(first);
        self.emit(
            Op::Construct(target.1),
            target,
            inputs,
            Box::new([]),
            Some(InstructionSource::Union(tag, payload)),
        )
    }
}
