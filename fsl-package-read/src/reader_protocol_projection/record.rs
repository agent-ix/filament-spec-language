// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked record aggregates and their retained field slots.

use filament_checked::node::RecordSlot;
use filament_contract_model::{
    CheckedBindingNameKind, CheckedLiteralValue, CheckedNodeId, CheckedTerm,
};
use filament_exact::{Presence, ValueType};
use ix_trace_rs::implements;

use super::{fault, BuildError, CheckedLiteral, Context, NodeKind, NodeMap, ReaderBuilder};

impl ReaderBuilder<'_, '_> {
    #[implements("FR-226-AC-13", "FR-945-AC-3")]
    pub(super) fn record_value(
        &mut self,
        id: &CheckedNodeId,
        members: &[CheckedTerm],
        context: Context,
        locals: &NodeMap<usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        let descriptor = self.value_type(id)?;
        let ValueType::Composite(declaration) = &descriptor else {
            return Err(fault("reader-aggregate-has-checked-record-type").into());
        };
        self.admit_type_copy(&descriptor)?;
        let declaration = declaration.clone();
        let types = self.types();
        let record = types
            .projection(&self.node(id)?.semantic_type)
            .and_then(|projection| projection.as_ref().ok())
            .and_then(|projection| projection.source_record_view());
        if let Some(record) = record {
            if !self.same_key(&record.record_key, &declaration)?
                || record.members.len() != members.len()
            {
                return Err(fault("reader-record-value-matches-its-declaration").into());
            }
        }

        let mut values = Vec::new();
        let mut absent = Vec::new();
        for (position, member) in members.iter().enumerate() {
            let CheckedTerm::Binding { name, value, .. } = member else {
                return Err(fault("reader-record-value-has-checked-field-binding").into());
            };
            let name = match name.kind() {
                CheckedBindingNameKind::Other(name) => name,
                CheckedBindingNameKind::Parameters => "parameters",
                CheckedBindingNameKind::Body => "body",
                CheckedBindingNameKind::Optional => "optional",
                CheckedBindingNameKind::Clause => "clause",
            };
            let empty = if let Some(field) = record.and_then(|record| record.members.get(position)) {
                if !self.same_text(&field.admitted_name, name)? {
                    return Err(fault("reader-record-value-has-declared-field-names").into());
                }
                // The source lowering writes an empty optional slot as an
                // inline none. A present field supplies an expression child.
                field.presence == Presence::Optional
                    && self
                        .literal_read(value)?
                        .is_some_and(|literal| literal.value == CheckedLiteralValue::None)
            } else {
                false
            };
            self.room(&mut absent)?;
            absent.push(empty);
            if !empty {
                self.room(&mut values)?;
                values.push(value.as_ref());
            }
        }
        let children = self.project_terms(id, values.iter().copied(), context, locals)?;
        let mut present = children.iter().copied();
        let mut slots = Vec::new();
        for empty in absent {
            self.room(&mut slots)?;
            slots.push(if empty {
                RecordSlot::Absent
            } else {
                RecordSlot::Present(
                    present
                        .next()
                        .ok_or_else(|| fault("reader-record-value-has-present-child"))?,
                )
            });
        }
        Ok((NodeKind::Record { declaration, slots }, children))
    }
}
