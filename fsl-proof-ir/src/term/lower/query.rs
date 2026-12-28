// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower a checked collection query using an original binder in a child block.

use super::*;
use crate::law::CollectionVisit;
use crate::shape::QueryBinders;

struct Query<'a> {
    source: &'a CheckedTerm,
    body: &'a CheckedTerm,
    seed: Option<&'a CheckedTerm>,
}

fn query_parts<'a>(term: &'a CheckedTerm, law: &CatalogLaw<'a>) -> Option<Query<'a>> {
    let CheckedTerm::Application { arguments, .. } = term else {
        return None;
    };
    let [source, CheckedTerm::Binding { value, .. }, rest @ ..] = arguments.as_slice() else {
        return None;
    };
    let seed = match (law.operation(), rest) {
        (OperationId::CollectionFold, [seed]) => Some(seed),
        (OperationId::CollectionFold, _) | (_, [_, ..]) => return None,
        (_, []) => None,
    };
    let body = if law.accumulation() {
        let CheckedTerm::Aggregate { members, .. } = value.as_ref() else {
            return None;
        };
        let [CheckedTerm::Binding { value: body, .. }] = members.as_slice() else {
            return None;
        };
        body
    } else {
        value
    };
    Some(Query { source, body, seed })
}

impl<'a, J, S, A, D: Declarations<'a>> Compiler<'a, '_, J, S, A, D> {
    pub(super) fn queue_query(
        &mut self,
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let query = query_parts(term, &law).ok_or_else(|| self.invalid())?;
        self.enqueue(Step::BeginQuery {
            term,
            law,
            target,
            first,
        })?;
        if let Some(seed) = query.seed {
            self.enqueue(Step::Visit {
                term: seed,
                placement: Placement::Inferred,
            })?;
        }
        self.enqueue(Step::Visit {
            term: query.source,
            placement: Placement::Inferred,
        })?;
        Ok(())
    }

    pub(super) fn begin_query(
        &mut self,
        term: &'a CheckedTerm,
        mut law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let query = query_parts(term, &law).ok_or_else(|| self.invalid())?;
        let body = query.body;
        let binders = self.declarations.query_binders(
            self.original.occurrence(),
            term,
            self.bounds,
            self.storage,
        )?;
        let [source, seed @ ..] = &self.operands[first..] else {
            return Err(self.invalid());
        };
        match (law.operation(), seed) {
            (OperationId::CollectionFold, [seed])
                if seed
                    .domain
                    .try_eq_bounded(ReadDomain::Exact(target.2), self.bounds, self.storage)? => {}
            (OperationId::CollectionFold, _) | (_, [_, ..]) => return Err(self.invalid()),
            (_, []) => {}
        }
        let source_type = source.domain.exact().ok_or_else(|| self.invalid())?;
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
        let (accumulator, binder) = match (binders, law.accumulation()) {
            (QueryBinders::Element(binder), false) => (None, binder),
            (
                QueryBinders::Accumulation {
                    accumulator,
                    element: binder,
                },
                true,
            ) => (accumulator, binder),
            _ => return Err(self.invalid()),
        };
        let first_formal = usize::from(!law.accumulation());
        let formals = [(accumulator, target.2), (binder, domain)];
        let formals = &formals[first_formal..];
        for (binder, domain) in formals.iter().copied() {
            if let Some(binder) = binder {
                if self.project_type(binder)?.value_type().try_eq_bounded(
                    domain,
                    self.bounds,
                    self.storage,
                )? {
                    continue;
                }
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
            Some(CollectionVisit::Sum) => fsl_eval_kernel::collections::is_scalar_sum(target.2),
            None if law.operation() == OperationId::CollectionFold => true,
            None if law.operation() == OperationId::CollectionReduce => {
                domain.try_eq_bounded(target.2, self.bounds, self.storage)?
            }
            _ => false,
        };
        if !valid_result {
            return Err(self.invalid());
        }
        let flat_map = law.operation() == OperationId::CollectionFlatMap;
        let result = match law.collection_visit() {
            None if law.accumulation() => self.query_body_site(body, target.2)?,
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
                let result = if self.project_type(subject)?.value_type().try_eq_bounded(
                    domain,
                    self.bounds,
                    self.storage,
                )? {
                    self.query_body_site(body, domain)?
                } else {
                    self.result_site(body, subject, Placement::Inferred)?
                };
                if law.quantity_sum() {
                    let original = self.original.occurrence();
                    let units = self
                        .declarations
                        .quantity_scope(original.package())
                        .ok_or_else(|| self.missing())?;
                    if !units.belongs_to(original.package()) {
                        return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original).into());
                    }
                    law.bind_quantity(result.2, units);
                }
                let valid = if flat_map {
                    law.admits_flat_map(source_type, result.2, target.2, self.bounds, self.storage)?
                } else {
                    law.admits_sum(result.2, target.2, self.bounds, self.storage)?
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
        let shapes = [target.1, element];
        self.open_region(child.0, result, None, &shapes[first_formal..])?;
        let parameters = &self.arms.last().ok_or_else(|| self.invalid())?.params;
        let locals = self.locals.len();
        for ((binder, domain), (slot, _)) in
            formals.iter().copied().zip(&parameters[child.1.len()..])
        {
            memory::push(
                &mut self.locals,
                (
                    binder,
                    Operand {
                        slot: *slot,
                        domain: ReadDomain::Exact(domain),
                    },
                ),
                &mut self.scratch,
                self.storage,
            )?;
        }
        self.enqueue(Step::EndQuery {
            term,
            law,
            target,
            first,
            child,
            locals,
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
        child: Child,
        locals: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let formal_count = if law.accumulation() { 2 } else { 1 };
        if self.locals.len().checked_sub(locals) != Some(formal_count) {
            return Err(self.invalid());
        }
        self.locals.truncate(locals);
        let [source, ..] = &self.operands[first..] else {
            return Err(self.invalid());
        };
        let source = source.slot;
        let inputs = memory::boxed(
            self.operands[first..].iter().map(|operand| operand.slot),
            self.retained,
            self.storage,
        )?;
        self.operands.truncate(first);
        let shape = self.builder.slots[source.ordinal() as usize];
        let bound = self
            .builder
            .shape_bound(shape)
            .ok_or_else(|| self.invalid())?;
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
