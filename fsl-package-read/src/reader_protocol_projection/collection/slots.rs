// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recover an admitted presence quantifier without losing either operand's wire visits.

use super::{
    fault, BuildError, CheckedNodeId, CheckedTerm, Context, NodeKind, NodeMap, Projected,
    ReaderBuilder, ValueType,
};
use filament_checked::node::CheckedLiteral;
use filament_contract_model::{CheckedLiteralValue, CheckedNodeKind, TimedModelForm};
use filament_semantic_value::declaration::FieldRef;
use ix_trace_rs::implements;

impl ReaderBuilder<'_, '_> {
    #[implements("FR-390-AC-41", "FR-953-AC-1", "FR-226-AC-13")]
    pub(in super::super) fn place_reference(
        &mut self,
        id: &CheckedNodeId,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &NodeMap<usize>,
    ) -> Result<Projected, BuildError> {
        // The template is a declaration. The owner and outer selectors are evaluated.
        let [CheckedTerm::Reference { target: template }, operands @ ..] = arguments else {
            return Err(fault("reader-clock-reference-has-place-and-owner").into());
        };
        if self.node_kind(template)? != Some(CheckedNodeKind::TimedModel(TimedModelForm::Place)) {
            return Err(fault("reader-clock-reference-target-is-admitted-place").into());
        }
        let place = self.key(template)?;
        let children = self.project_arguments(id, Some(operands), context, locals)?;
        let Some((&reference, selectors)) = children.split_first() else {
            return Err(fault("reader-clock-reference-has-owner").into());
        };
        // project_fresh retains Reference<Clock> or the checked Set<D> with its bound.
        Ok((
            NodeKind::PlaceReference {
                reference,
                place,
                slots: self.copy_indices(selectors)?,
            },
            children,
        ))
    }

    /// The checked direct-place quantifier has the same template and owner on
    /// both reads, and tests the very selector introduced by the quantifier.
    #[implements("FR-390-AC-41", "FR-953-AC-2", "FR-226-AC-13")]
    pub(super) fn slot_presence(
        &self,
        source: usize,
        body: usize,
        binder: usize,
        all: bool,
    ) -> Result<Option<NodeKind<usize, CheckedLiteral>>, BuildError> {
        let domain = &self.nodes[source];
        let (
            NodeKind::PlaceReference {
                reference,
                place,
                slots,
            },
            ValueType::Collection(selectors),
        ) = (&domain.kind, &domain.value_type)
        else {
            return Ok(None);
        };
        let NodeKind::Present(operand) = &self.nodes[body].kind else {
            return Ok(None);
        };
        let NodeKind::PlaceReference {
            reference: owner,
            place: read_place,
            slots: indices,
        } = &self.nodes[*operand].kind
        else {
            return Ok(None);
        };
        let [selector] = indices.as_slice() else {
            return Ok(None);
        };
        if !slots.is_empty()
            || !self.same_key(place, read_place)?
            || !matches!(self.nodes[*selector].kind, NodeKind::Local(slot) if slot == binder)
        {
            return Ok(None);
        }
        let left = &self.nodes[*reference];
        let right = &self.nodes[*owner];
        let same_owner = match (&left.key, &right.key) {
            (Some(a), Some(b)) => self.same_key(a, b)?,
            (None, None) => {
                matches!((&left.kind, &right.kind), (NodeKind::Local(a), NodeKind::Local(b)) if a == b)
            }
            _ => false,
        };
        if !same_owner || selectors.kind() != filament_exact::CollectionKind::Set {
            return Ok(None);
        }
        let ValueType::Reference(object) = &left.value_type else {
            return Err(fault("reader-domain-owner-is-reference").into());
        };
        let id = self
            .id_for_key(place)?
            .ok_or_else(|| fault("reader-clock-template-is-admitted"))?;
        let Some(field) = self.slot_field(id)? else {
            return Ok(None);
        };
        Ok(Some(NodeKind::SlotPresence {
            reference: *reference,
            field: FieldRef::new(self.copy_effective(object)?, self.copy_text(field)?),
            all,
        }))
    }

    #[implements("FR-953-AC-2", "FR-226-AC-13")]
    pub(in super::super) fn is_slot_place(&self, id: &CheckedNodeId) -> Result<bool, BuildError> {
        Ok(self.slot_field(id)?.is_some())
    }

    #[implements("FR-953-AC-2", "FR-226-AC-13")]
    fn slot_field(&self, id: &CheckedNodeId) -> Result<Option<&str>, BuildError> {
        let CheckedTerm::Aggregate { members, .. } = &self.node(id)?.body else {
            return Err(fault("reader-clock-place-has-fields").into());
        };
        let path = crate::protocol_view::binding_member_with(members, "path", &mut |units| {
            self.work(units)
        })?;
        let Some(CheckedTerm::Aggregate { members, .. }) = path else {
            return Err(fault("reader-clock-place-has-path").into());
        };
        let [field, slot] = members.as_slice() else {
            return Ok(None);
        };
        let text = |step, key| {
            self.types()
                .literal_member(step, key)
                .map_err(|_| BuildError::Preparation)
        };
        let (
            Some(CheckedLiteralValue::Text("field")),
            Some(CheckedLiteralValue::Text("slot")),
            Some(CheckedLiteralValue::Text(name)),
        ) = (
            text(field, "kind")?,
            text(slot, "kind")?,
            text(field, "name")?,
        )
        else {
            return Ok(None);
        };
        Ok(Some(name))
    }
}
