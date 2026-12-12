// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evidence required up front by the shared-package refinement checker.

use filament_contract_model::{
    CheckedNodeKind, CheckedNodeOwner, CompositeTypeForm, ModelForm, NativeJoinBudget,
    ScalarTypeForm,
};
use ix_trace_rs::implements;

use super::{BarePackage, ReadIdentityRows};
use crate::{equality_file::ReadEqualityRows, native_row};

impl BarePackage<'_> {
    /// Check the supplied join inventory after the native joins. Ordinary
    /// slot reads defer witness errors until use. A refinement opens both
    /// models together, so it must check even the unused decisions here.
    #[implements("FR-245-AC-16")]
    pub fn has_refinement_supply(&self, budget: &mut NativeJoinBudget) -> bool {
        let Some(supply) = self.supply() else {
            return false;
        };
        let Some(equality) = supply.equality else {
            return false;
        };
        let rows = supply.identities;
        if self.identities().is_none() || equality.is_foreign_to(self.package) {
            return false;
        }
        let Ok(locus) = native_row::start(budget, "refinement-supply") else {
            return false;
        };
        let nodes = self.package.resolved_graph().nodes.len();
        let operations = rows.source_operation_validation_work_bound(self.package);
        let work = operations
            .saturating_add(nodes as u128)
            .saturating_add(equality.applications().len() as u128)
            .saturating_add(
                (equality.facts().len() as u128)
                    .saturating_mul(equality.applications().len() as u128 + 1),
            );
        if native_row::work(budget, locus, work).is_err() {
            return false;
        }
        rows.selected_source_objects(self.package).is_ok()
            && rows
                .selected_source_operations(self.package, u64::try_from(operations).unwrap_or(0))
                .is_ok()
            && self.complete_declarations(rows, equality)
            && self.complete_equalities(equality)
    }

    // The native joins check uniqueness, ownership and structural ids for
    // each supplied row. Also account for rows that are absent altogether.
    #[implements("FR-245-AC-16")]
    fn complete_declarations(&self, rows: &ReadIdentityRows, equality: &ReadEqualityRows) -> bool {
        let mut declarations = 0;
        let mut fields = 0usize;
        let mut tuples = 0;
        let mut unions = 0;
        let mut source_records = 0;
        let mut source_tuples = 0;
        let mut source_unions = 0;
        let mut units = 0;
        for node in &self.package.resolved_graph().nodes {
            let id = &node.node_id;
            let source = matches!(node.owner, Some(CheckedNodeOwner::Source { .. }));
            match self.package.node_kind(id) {
                Some(CheckedNodeKind::Model(ModelForm::RecordValueType)) => {
                    if let Ok(record) = self.package.model_record_fields(id) {
                        declarations += 1;
                        fields = fields.saturating_add(record.fields().len());
                    }
                }
                Some(CheckedNodeKind::Model(ModelForm::ObjectType)) => {
                    declarations += usize::from(self.package.model_object_fields(id).is_ok());
                }
                Some(CheckedNodeKind::Model(ModelForm::TupleValueType)) => tuples += 1,
                Some(CheckedNodeKind::Model(ModelForm::VariantType)) => unions += 1,
                Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Unit)) if source => units += 1,
                Some(CheckedNodeKind::CompositeType(form))
                    if source && node.declaration.is_some() =>
                {
                    match form {
                        CompositeTypeForm::Record => source_records += 1,
                        CompositeTypeForm::Tuple => source_tuples += 1,
                        CompositeTypeForm::Union => source_unions += 1,
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        declarations == rows.declarations().len()
            && fields == rows.fields().len()
            && tuples == rows.model_tuples().len()
            && unions == rows.model_unions().len()
            && source_records == rows.source_records().len()
            && source_tuples == rows.source_tuples().len()
            && source_unions == rows.source_unions().len()
            && units == equality.source_units().len()
    }

    #[implements("FR-245-AC-16")]
    fn complete_equalities(&self, rows: &ReadEqualityRows) -> bool {
        let expected = self
            .package
            .checked_term_data()
            .map_or(&[][..], |data| data.equality_decisions.as_slice());
        expected.len() == rows.applications().len()
            && expected.len() == self.equality.len()
            && expected
                .iter()
                .all(|row| matches!(self.equality.get(&row.application), Some(Ok(_))))
            // Native reads visit only facts for the requested occurrence.
            // Refuse any additional facts outside those visits as well.
            && rows.facts().iter().all(|fact| {
                rows.applications().iter().any(|row| {
                    row.application == fact.checked_application
                        && row.occurrence == fact.occurrence
                        && row.node_key == fact.application
                        && row.source_map_entry == fact.source_map_entry
                }) && self.package.node_kind(&fact.structural_node).is_some()
            })
    }
}
