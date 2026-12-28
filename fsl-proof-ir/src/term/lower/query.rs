// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower a checked collection query using an original binder in a child block.

use super::*;
use crate::law::CollectionVisit;

fn query_body(term: &CheckedTerm) -> Option<&CheckedTerm> {
    let CheckedTerm::Application { arguments, .. } = term else {
        return None;
    };
    let [_, CheckedTerm::Binding { value, .. }] = arguments.as_slice() else {
        return None;
    };
    Some(value)
}

impl<'a, J, S, A, D: Declarations<'a>> Compiler<'a, '_, J, S, A, D> {
    pub(super) fn begin_query(
        &mut self,
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let body = query_body(term).ok_or_else(|| self.invalid())?;
        let binder = self.declarations.query_binder(
            self.original.occurrence(),
            term,
            self.bounds,
            self.storage,
        )?;
        let [source] = &self.operands[first..] else {
            return Err(self.invalid());
        };
        let source_type = source.domain;
        let ValueType::Collection(source_domain) = source_type else {
            return Err(self.invalid());
        };
        let source_shape = self.builder.slots[source.slot.ordinal() as usize];
        let Some(Shape::Seq { elem, .. }) = &self.builder.shapes[source_shape.ordinal() as usize]
        else {
            return Err(self.invalid());
        };
        let element = *elem;
        let domain = source_domain.element();
        if let Some(binder) = binder {
            if !self.project_type(binder)?.value_type().try_eq_bounded(
                domain,
                self.bounds,
                self.storage,
            )? {
                return Err(self.invalid());
            }
        }
        let valid_result = match law.collection_visit() {
            Some(CollectionVisit::Forall | CollectionVisit::Exists) => target.2 == &BOOLEAN_DOMAIN,
            Some(CollectionVisit::Count) => {
                matches!(target.2, ValueType::Integer | ValueType::Int(_))
            }
            Some(CollectionVisit::Filter) => {
                if let ValueType::Collection(result) = target.2 {
                    source_domain.kind() == result.kind()
                        && domain.try_eq_bounded(result.element(), self.bounds, self.storage)?
                } else {
                    false
                }
            }
            Some(CollectionVisit::Map) => matches!(
                target.2,
                ValueType::Collection(result) if source_domain.kind() == result.kind()
            ),
            Some(CollectionVisit::Sum) => fsl_eval_kernel::collections::is_exact_sum(target.2),
            _ => false,
        };
        if !valid_result {
            return Err(self.invalid());
        }
        let flat_map = law.operation() == OperationId::CollectionFlatMap;
        let result = match law.collection_visit() {
            Some(visit) if visit == CollectionVisit::Sum || flat_map => {
                let package = self.original.occurrence().package();
                let subject = match body {
                    CheckedTerm::Reference { target } => {
                        &super::super::producer::original_node(package, target, self.bounds)?
                            .ok_or_else(|| self.missing())?
                            .semantic_type
                    }
                    CheckedTerm::Application { result_type, .. } => result_type,
                    CheckedTerm::Literal { type_id, .. } => type_id,
                    _ => return Err(self.missing()),
                };
                let result = if flat_map
                    && self.project_type(subject)?.value_type().try_eq_bounded(
                        domain,
                        self.bounds,
                        self.storage,
                    )? {
                    self.query_body_site(body, domain)?
                } else {
                    self.result_site(body, subject, Placement::Inferred)?
                };
                let valid = if flat_map {
                    law.admits_flat_map(source_type, result.2, target.2, self.bounds, self.storage)?
                } else {
                    law.admits_exact_sum(result.2, target.2)
                };
                if !valid {
                    return Err(self.invalid());
                }
                result
            }
            visit => {
                let domain = match (visit, target.2) {
                    (Some(CollectionVisit::Map), ValueType::Collection(result)) => result.element(),
                    _ => &BOOLEAN_DOMAIN,
                };
                self.query_body_site(body, domain)?
            }
        };
        let child = self.child(None)?;
        self.open_region(child.0, result, None, &[element])?;
        let (slot, _) = self
            .arms
            .last()
            .and_then(|arm| arm.params.last())
            .copied()
            .ok_or_else(|| self.invalid())?;
        memory::push(
            &mut self.locals,
            (binder, Operand { slot, domain }),
            &mut self.scratch,
            self.storage,
        )?;
        self.enqueue(Step::EndQuery {
            term,
            law,
            target,
            first,
            child,
            binder,
        })?;
        self.enqueue(Step::EndArm)?;
        self.enqueue(Step::Visit {
            term: body,
            placement: Placement::Arm(result),
        })?;
        Ok(())
    }

    fn query_body_site(
        &mut self,
        body: &'a CheckedTerm,
        domain: &'a ValueType,
    ) -> Result<Target<'a>, ProofRefusal<'a>> {
        let read = ReadSite::project(
            self.original.occurrence(),
            self.original.phase(),
            self.original.lane(),
            body,
            domain,
        );
        let shape =
            self.builder
                .project_shape(read, self.declarations, self.bounds, self.storage)?;
        let site = self.site_at(body, shape, domain)?;
        Ok((site, shape, domain))
    }

    pub(super) fn end_query(
        &mut self,
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
        (child, binder): (Child, Option<&'a CheckedNodeId>),
    ) -> Result<(), ProofRefusal<'a>> {
        if !self.locals.pop().is_some_and(|(active, _)| {
            active.map(std::ptr::from_ref) == binder.map(std::ptr::from_ref)
        }) {
            return Err(self.invalid());
        }
        let [source] = &self.operands[first..] else {
            return Err(self.invalid());
        };
        let source = source.slot;
        self.operands.truncate(first);
        let shape = self.builder.slots[source.ordinal() as usize];
        let bound = self
            .builder
            .shape_bound(shape)
            .ok_or_else(|| self.invalid())?;
        let inputs = memory::boxed(std::iter::once(source), self.retained, self.storage)?;
        let children = memory::boxed(std::iter::once(child), self.retained, self.storage)?;
        memory::reserve(&mut self.builder.laws, 1, self.retained, self.storage)?;
        let law = self.builder.law(Law::Catalog(law))?;
        self.emit(
            Op::Iterate(bound, law),
            target,
            inputs,
            children,
            Some(InstructionSource::Application(term)),
        )
    }
}
