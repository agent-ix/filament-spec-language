// SPDX-License-Identifier: AGPL-3.0-or-later
//! Project original source and selected model unions in the shared arena.

use filament_contract_model::{
    CheckedNodeOwner, CheckedOccurrenceRole, ExactTypeProjectionBoundedError,
    SelectedExactIdentities, SelectedModelUnionCaseRow, SelectedModelUnionPayload,
    SelectedModelUnionRow, SelectedSourceUnionRow,
};
use filament_exact::{NodeKey, ValueType};
use ix_trace_rs::implements;

use super::{
    copy_member, retain, Declarations, DeclaredArm, DeclaredField, DomainStep, Projection, Result,
};
use crate::shape::{Arm, FieldInput, Presence, Shape, SumDeclaration};
use crate::term::storage::{push, reserve};
use crate::term::{Diagnostic, DiagnosticCode, Occurrence, ProofRefusal};

impl<'a, J, S, A, D: Declarations<'a>> Projection<'_, 'a, J, S, A, D> {
    pub(super) fn source_union(
        &mut self,
        declaration: SumDeclaration<'a>,
        members: &'a [DeclaredArm<'a>],
        original: &SelectedSourceUnionRow,
    ) -> Result<'a, Shape<'a>> {
        retain::<Arm>(&mut self.retained, members.len())?;
        let mut arms = Vec::new();
        for (position, arm) in members.iter().enumerate() {
            let ordinal =
                u32::try_from(position).map_err(|_| Diagnostic::new(DiagnosticCode::Capacity))?;
            let position = self.position(DomainStep::Alternative(ordinal), self.position)?;
            let fields = self.fields(arm.fields.as_ref(), Some(position))?;
            let mut arm = self.builder.arm(ordinal, fields)?;
            let original = &original.members[ordinal as usize];
            arm.member = Some(copy_member(&original.member, self.bounds, self.storage)?);
            let mut clock_places = Vec::new();
            retain::<u64>(&mut self.retained, original.clock_payload.len())?;
            for clock in &original.clock_payload {
                self.bounds.poll()?;
                push(
                    &mut clock_places,
                    clock.ordinal,
                    &mut self.scratch,
                    self.storage,
                )?;
            }
            arm.clock_places = clock_places.into_boxed_slice();
            push(&mut arms, arm, &mut self.scratch, self.storage)?;
        }
        Ok(Shape::Sum {
            declaration,
            arms: arms.into_boxed_slice(),
        })
    }

    pub(super) fn admit_source_union(
        &self,
        declaration: Occurrence<'a>,
        arms: &[DeclaredArm<'a>],
        row: &SelectedSourceUnionRow,
    ) -> Result<'a, ()> {
        let missing = || Diagnostic::new(DiagnosticCode::MissingMember);
        let invalid = || Diagnostic::new(DiagnosticCode::InvalidProgram);
        if declaration.site().role != CheckedOccurrenceRole::Declaration
            || declaration.package().structural_key(declaration.node())
                != Some(&row.structural_node)
            || arms.len() != row.members.len()
        {
            return Err(invalid().into());
        }
        for (arm, original) in arms.iter().zip(&row.members) {
            self.bounds.poll()?;
            if arm.fields.len() != original.payload.len() {
                return Err(missing().into());
            }
            for (position, (field, ty)) in
                arm.fields.iter().zip(original.payload.iter()).enumerate()
            {
                self.bounds.poll()?;
                if field.presence != Presence::Required
                    || !field.ty.try_eq_bounded(ty, self.bounds, self.storage)?
                    || !matches!(field.identity, FieldInput::Position { declaration: owner, position: ordinal }
                        if owner.same(declaration) && ordinal as usize == position)
                {
                    return Err(invalid().into());
                }
            }
        }
        Ok(())
    }

    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub(super) fn admit_model_union(
        &self,
        identities: &SelectedExactIdentities,
        declaration: Occurrence<'a>,
        key: &NodeKey,
        arms: &[DeclaredArm<'a>],
        row: &SelectedModelUnionRow,
    ) -> Result<'a, ()> {
        let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, declaration);
        if declaration.site().role != CheckedOccurrenceRole::Generated
            || declaration.node() != &row.structural_node
            || &row.type_handle != key
            || !matches!(
                &declaration.original().owner,
                Some(CheckedNodeOwner::Model { identity, .. }) if identity == &row.selected_document
            )
            || arms.len() != row.cases.len()
        {
            return Err(invalid().into());
        }
        let projected = declaration
            .package()
            .project_exact_type_bounded(declaration.node(), identities, self.bounds, self.storage)
            .map_err(|error| match error {
                ExactTypeProjectionBoundedError::Stopped(stop) => ProofRefusal::Stopped(stop),
                ExactTypeProjectionBoundedError::Refused(_) => ProofRefusal::Admission(invalid()),
            })?;
        if !matches!(projected.value_type(), ValueType::Composite(original) if original == key) {
            return Err(invalid().into());
        }
        Ok(())
    }

    pub(super) fn model_union(
        &mut self,
        declaration: Occurrence<'a>,
        members: &'a [DeclaredArm<'a>],
        row: &SelectedModelUnionRow,
    ) -> Result<'a, Shape<'a>> {
        let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, declaration);
        let mut order = Vec::new();
        let mut order_storage = self.storage.reserve(0)?;
        reserve(&mut order, members.len(), &mut order_storage, self.storage)?;
        for _ in members {
            self.bounds.poll()?;
            order.push(None);
        }
        for case in &row.cases {
            self.bounds.poll()?;
            let position = usize::try_from(case.position).map_err(|_| invalid())?;
            let original = order.get_mut(position).ok_or_else(invalid)?;
            if original.replace(case).is_some() || case.member.declaration() != &row.settled_key {
                return Err(invalid().into());
            }
        }
        retain::<Arm>(&mut self.retained, members.len())?;
        let mut arms = Vec::new();
        for (position, (member, original)) in members.iter().zip(order).enumerate() {
            self.bounds.poll()?;
            let original = original.ok_or_else(invalid)?;
            self.check_model_payload(declaration, member.fields.as_ref(), original)?;
            let ordinal = u32::try_from(position)
                .map_err(|_| Diagnostic::at(DiagnosticCode::Capacity, declaration))?;
            let position = self.position(DomainStep::Alternative(ordinal), self.position)?;
            let fields = self.fields(member.fields.as_ref(), Some(position))?;
            let mut arm = self.builder.arm(ordinal, fields)?;
            arm.member = Some(copy_member(&original.member, self.bounds, self.storage)?);
            if matches!(original.payload, SelectedModelUnionPayload::Clock { .. }) {
                retain::<u64>(&mut self.retained, 1)?;
                arm.clock_places = Box::new([0]);
            }
            push(&mut arms, arm, &mut self.scratch, self.storage)?;
        }
        Ok(Shape::Sum {
            declaration: SumDeclaration::Union(declaration),
            arms: arms.into_boxed_slice(),
        })
    }

    fn check_model_payload(
        &self,
        declaration: Occurrence<'a>,
        fields: &[DeclaredField<'a>],
        case: &SelectedModelUnionCaseRow,
    ) -> Result<'a, ()> {
        let admitted = match (&case.payload, fields) {
            (SelectedModelUnionPayload::None | SelectedModelUnionPayload::Clock { .. }, []) => true,
            (SelectedModelUnionPayload::Data { original_type, .. }, [field]) => {
                field.presence == Presence::Required
                    && matches!(
                        field.identity,
                        FieldInput::Position { declaration: owner, position: 0 }
                            if owner.same(declaration)
                    )
                    && original_type.try_eq_bounded(field.ty, self.bounds, self.storage)?
            }
            _ => false,
        };
        if admitted {
            Ok(())
        } else {
            Err(Diagnostic::at(DiagnosticCode::InvalidProgram, declaration).into())
        }
    }
}
