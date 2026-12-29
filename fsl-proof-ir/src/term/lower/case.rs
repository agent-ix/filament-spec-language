// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compile the original union arms as checked child regions.

use super::*;
use crate::shape::{SumDeclaration, Tag};

impl<'a, J, S, A, D: Declarations<'a>> Compiler<'a, '_, J, S, A, D> {
    pub(super) fn select_case(
        &mut self,
        term: &'a CheckedTerm,
        target: Target<'a>,
        first: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let CheckedTerm::Application { arguments, .. } = term else {
            return Err(self.invalid());
        };
        let [_, cases @ ..] = arguments.as_slice() else {
            return Err(self.invalid());
        };
        let [selector] = &self.operands[first..] else {
            return Err(self.invalid());
        };
        let selector = selector.slot;
        let shape = self.builder.slots[selector.ordinal() as usize];
        let Some(Shape::Sum {
            declaration: SumDeclaration::Union(_),
            arms,
        }) = &self.builder.shapes[shape.ordinal() as usize]
        else {
            return Err(self.invalid());
        };
        if arms.len() != cases.len() {
            return Err(self.invalid());
        }
        let mut lease = self.storage.reserve(0)?;
        let mut tags = Vec::new();
        memory::reserve(&mut tags, cases.len(), &mut lease, self.storage)?;
        for case in cases {
            self.bounds.poll()?;
            let CheckedTerm::Binding { name, .. } = case else {
                return Err(self.invalid());
            };
            let mut selected = None;
            for arm in arms.iter() {
                self.bounds.poll()?;
                if arm
                    .member()
                    .is_some_and(|member| member.identifier() == name.as_ref())
                {
                    if selected.replace(arm).is_some() {
                        return Err(self.invalid());
                    }
                }
            }
            let arm = selected.ok_or_else(|| self.invalid())?;
            for tag in &tags {
                self.bounds.poll()?;
                if *tag == arm.tag() {
                    return Err(self.invalid());
                }
            }
            tags.push(arm.tag());
        }
        self.operands.truncate(first);
        let mut children = Vec::new();
        memory::reserve(&mut children, tags.len(), &mut lease, self.storage)?;
        for _ in &tags {
            self.bounds.poll()?;
            children.push(self.child(None)?);
        }
        let mut pending = Vec::new();
        memory::reserve(&mut pending, tags.len(), &mut lease, self.storage)?;
        for ((argument, &tag), (block, _)) in cases.iter().zip(&tags).zip(&children) {
            self.bounds.poll()?;
            pending.push(Step::BeginCaseArm {
                shape,
                tag,
                argument,
                block: *block,
                target,
            });
        }
        let tags = memory::boxed(tags.into_iter(), self.retained, self.storage)?;
        let children = memory::boxed(children.into_iter(), self.retained, self.storage)?;
        self.enqueue(Step::JoinCase {
            term,
            target,
            selector,
            tags,
            children,
        })?;
        for step in pending.into_iter().rev() {
            self.bounds.poll()?;
            self.enqueue(step)?;
        }
        Ok(())
    }

    pub(super) fn begin_case_arm(
        &mut self,
        (shape, tag): (ShapeId, Tag),
        argument: &'a CheckedTerm,
        block: BlockId,
        target: Target<'a>,
    ) -> Result<(), ProofRefusal<'a>> {
        let CheckedTerm::Binding { value, .. } = argument else {
            return Err(self.invalid());
        };
        let CheckedTerm::Aggregate { members, .. } = value.as_ref() else {
            return Err(self.invalid());
        };
        let [CheckedTerm::Aggregate {
            members: binders, ..
        }, body] = members.as_slice()
        else {
            return Err(self.invalid());
        };
        let Some(Shape::Sum { arms, .. }) = &self.builder.shapes[shape.ordinal() as usize] else {
            return Err(self.invalid());
        };
        let arm = arms
            .get(tag.position() as usize)
            .ok_or_else(|| self.invalid())?;
        if !arm.clock_places().is_empty() {
            return Err(self.missing());
        }
        if binders.len() != arm.payload().len() {
            return Err(self.invalid());
        }
        let mut lease = self.storage.reserve(0)?;
        let mut payload = Vec::new();
        memory::reserve(&mut payload, binders.len(), &mut lease, self.storage)?;
        for (binder, field) in binders.iter().zip(arm.payload()) {
            self.bounds.poll()?;
            let CheckedTerm::Reference { target } = binder else {
                return Err(self.invalid());
            };
            let domain = self.builder.shape_domains[field.shape().ordinal() as usize]
                .ok_or_else(|| self.missing())?;
            if !self.project_type(target)?.value_type().try_eq_bounded(
                domain,
                self.bounds,
                self.storage,
            )? {
                return Err(self.invalid());
            }
            payload.push((target, field.shape(), domain));
        }
        let shapes = memory::boxed(
            payload.iter().map(|(_, shape, _)| *shape),
            &mut lease,
            self.storage,
        )?;
        let site = self.site_at(body, target.1, target.2)?;
        let result = (site, target.1, target.2);
        let locals = self.locals.len();
        let captures = self.inputs.len() + locals;
        self.open_region(block, result, None, &shapes)?;
        let arm = self.arms.last().ok_or_else(|| self.invalid())?;
        for ((parameter, _, domain), (slot, _)) in payload.into_iter().zip(&arm.params[captures..])
        {
            self.bounds.poll()?;
            memory::push(
                &mut self.locals,
                (
                    Some(parameter),
                    Operand {
                        slot: *slot,
                        domain: ReadDomain::Exact(domain),
                    },
                ),
                &mut self.scratch,
                self.storage,
            )?;
        }
        self.enqueue(Step::EndCaseArm(locals))?;
        self.enqueue(Step::EndArm)?;
        self.enqueue(Step::Visit {
            term: body,
            placement: Placement::Arm(result),
        })?;
        Ok(())
    }

    pub(super) fn join_case(
        &mut self,
        term: &'a CheckedTerm,
        target: Target<'a>,
        selector: Slot,
        (tags, children): (Box<[Tag]>, Box<[Child]>),
    ) -> Result<(), ProofRefusal<'a>> {
        let inputs = memory::boxed(std::iter::once(selector), self.retained, self.storage)?;
        self.emit(
            Op::Switch(tags),
            target,
            inputs,
            children,
            Some(InstructionSource::Application(term)),
        )
    }
}
