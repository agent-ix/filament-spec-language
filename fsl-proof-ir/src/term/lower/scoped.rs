// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower lexical binding using the original strict-package binder.

use super::*;

/// The strict reader authenticates the explicit binder and its initializer.
/// Binding names and use occurrences cannot supply a replacement identity.
fn binding_parts(term: &CheckedTerm) -> Option<(&CheckedNodeId, &CheckedTerm, &CheckedTerm)> {
    let CheckedTerm::Application { arguments, .. } = term else {
        return None;
    };
    let [CheckedTerm::Binding {
        binder: Some(binder),
        value,
        ..
    }, body] = arguments.as_slice()
    else {
        return None;
    };
    Some((binder, value, body))
}

impl<'a, J, S, A, D: Declarations<'a>> Compiler<'a, '_, J, S, A, D> {
    #[implements("FSpec-FR-840-AC-6")]
    pub(super) fn begin_binding(
        &mut self,
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let (_, initializer, _) = binding_parts(term).ok_or_else(|| self.invalid())?;
        self.enqueue(Step::BindLocal {
            term,
            law,
            target,
            first,
        })?;
        self.enqueue(Step::Visit {
            term: initializer,
            placement: Placement::Inferred,
        })?;
        Ok(())
    }

    pub(super) fn bind_local(
        &mut self,
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let (binder, _, body) = binding_parts(term).ok_or_else(|| self.invalid())?;
        let [initializer] = &self.operands[first..] else {
            return Err(self.invalid());
        };
        // The current lowering uses the original initializer's type loan.
        // An annotation requiring another domain needs that typed loan first.
        if !self.project_type(binder)?.value_type().try_eq_bounded(
            initializer.domain.exact().ok_or_else(|| self.invalid())?,
            self.bounds,
            self.storage,
        )? {
            return Err(self.missing());
        }
        let initializer = *initializer;
        let child = self.child(Some(initializer.slot))?;
        let site = self.site_at(body, target.1, target.2)?;
        let body_result = (site, target.1, target.2);
        self.open_region(child.0, body_result, Some(initializer.slot), &[])?;
        let (formal, _) = self
            .arms
            .last()
            .and_then(|arm| arm.params.last())
            .copied()
            .ok_or_else(|| self.invalid())?;
        memory::push(
            &mut self.locals,
            (
                Some(binder),
                Operand {
                    slot: formal,
                    domain: initializer.domain,
                },
            ),
            &mut self.scratch,
            self.storage,
        )?;
        self.enqueue(Step::EndBinding {
            term,
            law,
            target,
            first,
            child,
        })?;
        self.enqueue(Step::EndArm)?;
        self.enqueue(Step::Visit {
            term: body,
            placement: Placement::Arm(body_result),
        })?;
        Ok(())
    }

    pub(super) fn end_binding(
        &mut self,
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
        child: Child,
    ) -> Result<(), ProofRefusal<'a>> {
        let (binder, _, _) = binding_parts(term).ok_or_else(|| self.invalid())?;
        if !self
            .locals
            .pop()
            .is_some_and(|(active, _)| active.is_some_and(|node| std::ptr::eq(node, binder)))
        {
            return Err(self.invalid());
        }
        let [initializer] = &self.operands[first..] else {
            return Err(self.invalid());
        };
        let inputs = memory::boxed(
            std::iter::once(initializer.slot),
            self.retained,
            self.storage,
        )?;
        self.operands.truncate(first);
        let children = memory::boxed(std::iter::once(child), self.retained, self.storage)?;
        memory::reserve(&mut self.builder.laws, 1, self.retained, self.storage)?;
        let law = self.builder.law(Law::Catalog(law))?;
        self.emit(
            Op::Apply(law),
            target,
            inputs,
            children,
            Some(InstructionSource::Application(term)),
        )
    }
}
