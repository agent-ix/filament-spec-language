// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evidence required up front by the shared-package refinement checker.

use filament_contract_model::{
    CheckedNodeKind, CheckedNodeOwner, CompositeTypeForm, ModelForm,
    ScalarTypeForm, StateForm,
};
use filament_exact::Bounds;
use ix_trace_rs::implements;

use super::{BarePackage, ReadIdentityRows};
use crate::native_row::{self, NativeLedger};
use crate::{equality_file::ReadEqualityRows, NativeRowError};

impl BarePackage<'_> {
    /// Check the supplied join inventory after the native joins. Ordinary
    /// slot reads defer witness errors until use. A refinement opens both
    /// models together, so it must check even the unused decisions here.
    ///
    /// # Errors
    ///
    /// The caller's stop, which is never an incomplete supply.
    #[implements("FR-245-AC-16")]
    pub fn has_refinement_supply(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<bool, NativeRowError> {
        let mut ledger = NativeLedger::new(bounds, storage)
            .map_err(crate::row_ledger::stopped("refinement-supply"))?;
        let Some(supply) = self.supply() else {
            return Ok(false);
        };
        let Some(equality) = supply.equality else {
            return Ok(false);
        };
        let rows = supply.identities;
        if self.identities().is_none() || equality.is_foreign_to(self.package) {
            return Ok(false);
        }
        Ok(self.complete_source_rows(rows, &mut ledger)?
            && self.complete_declarations(rows, equality, bounds)?
            && self.complete_equalities(equality, bounds)?)
    }

    // The native operation index validates supplied rows, including uniqueness,
    // but deliberately accepts a partial index for callers that read one slot.
    #[implements("FR-245-AC-16")]
    fn complete_source_rows(
        &self,
        rows: &ReadIdentityRows,
        budget: &mut NativeLedger<'_>,
    ) -> Result<bool, NativeRowError> {
        let stopped = |stop| crate::row_ledger::stopped("refinement-source-rows")(stop);
        budget.bounds().poll().map_err(stopped)?;
        let objects = rows.selected_source_objects(self.package, budget.bounds(), budget.owner());
        budget.bounds().poll().map_err(stopped)?;
        let objects = match objects {
            Ok(objects) => objects,
            Err(error)
                if error.code
                    == filament_contract_model::SelectedSourceObjectErrorCode::Stopped =>
            {
                if let Some(stop) = error.stop {
                    return Err(stopped(stop));
                }
                return Ok(false);
            }
            Err(_) => return Ok(false),
        };
        let index = rows.selected_source_operations(self.package, budget.bounds(), budget.owner());
        budget.bounds().poll().map_err(stopped)?;
        let index = match index {
            Ok(index) => index,
            Err(filament_contract_model::SelectedSourceOperationBoundedError::Stopped(stop)) => {
                return Err(stopped(stop));
            }
            Err(filament_contract_model::SelectedSourceOperationBoundedError::Refused(_)) => {
                return Ok(false);
            }
        };
        if rows.source_object_member_facts().len() != objects.rows().len()
            || rows.source_object_operations().len() != objects.rows().len()
        {
            return Ok(false);
        }
        if objects.rows().len() == 0 {
            return Ok(true);
        }
        let locus = native_row::start(budget, "refinement-source-rows")?;
        for node in &self.package.resolved_graph().nodes {
            native_row::work(budget, locus, 1)?;
            if self.package.node_kind(&node.node_id)
                == Some(CheckedNodeKind::State(StateForm::OperationAnchor))
            {
                let anchor = self
                    .operation_anchor_ref(&node.node_id, budget.bounds(), budget.owner())
                    .map_err(crate::row_ledger::stopped("refinement-source-rows"))?;
                let Some((context, _)) = anchor else {
                    return Ok(false);
                };
                if objects.read(self.package, context).is_some()
                    && index.read(self.package, &node.node_id).is_err()
                {
                    return Ok(false);
                }
            }
        }
        self.aligned_object_facts(rows, budget)
    }

    #[implements("FR-245-AC-16")]
    fn aligned_object_facts(
        &self,
        rows: &ReadIdentityRows,
        budget: &mut NativeLedger<'_>,
    ) -> Result<bool, NativeRowError> {
        let locus = native_row::start(budget, "refinement-object-facts")?;
        let members = rows.source_object_member_facts();
        let actions = rows.source_object_operations();
        let Ok(units) = self.source_units() else {
            return Ok(false);
        };
        let objects = rows.source_objects();
        for unit in units {
            for i in unit.rows {
                let (Some(row), Some(fields), Some(operations)) =
                    (objects.get(i), members.get(i), actions.get(i))
                else {
                    return Ok(false);
                };
                if fields.len() != row.members.len() || operations.len() != row.operations.len() {
                    return Ok(false);
                }
                if !self.operation_facts_match(row, operations, budget)? {
                    return Ok(false);
                }
                for (held, fact) in row.members.iter().zip(fields) {
                    native_row::work(budget, locus, 1)?;
                    if held.name != fact.admitted_name
                        || held.optional != (fact.presence == filament_exact::Presence::Optional)
                        || held.type_node.is_some() != fact.value_type.is_some()
                    {
                        return Ok(false);
                    }
                    // Inherited fields retain their declaring object's facts.
                    let mut inherited = false;
                    for parent in &row.supertypes {
                        native_row::work(budget, locus, objects.len() as u128)?;
                        let Some(parent_fields) = objects
                            .iter()
                            .position(|obj| obj.structural_node == *parent)
                            .and_then(|pos| members.get(pos))
                        else {
                            return Ok(false);
                        };
                        native_row::work(budget, locus, parent_fields.len() as u128)?;
                        if let Some(original) =
                            parent_fields.iter().find(|f| f.admitted_name == held.name)
                        {
                            if original != fact {
                                return Ok(false);
                            }
                            inherited = true;
                        }
                    }
                    if !inherited
                        && fact.original_member_identity.as_ref()
                            != format!(
                                "ix://{}/{}/{}",
                                unit.identity, row.source_identity, held.name
                            )
                    {
                        return Ok(false);
                    }
                }
            }
        }
        // The existing field reader compares each direct field's Exact type
        // with its admitted type node. Alignment must be established first.
        match self.source_object_declarations(budget.bounds(), budget.owner()) {
            Ok(_) => Ok(true),
            Err(crate::source_model_read::SourceModelFault::Stopped(stop)) => {
                Err(crate::row_ledger::stopped("refinement-object-facts")(stop))
            }
            Err(_) => Ok(false),
        }
    }

    // A matching pair of producer rows cannot override an admitted frame.
    // A query has no effects. An empty frame alone does not prove a result.
    #[implements("FR-245-AC-16")]
    fn operation_facts_match(
        &self,
        object: &filament_contract_model::SelectedSourceObjectRow,
        facts: &[fsl_package_base::SourceObjectOperationFacts],
        budget: &mut NativeLedger<'_>,
    ) -> Result<bool, NativeRowError> {
        let locus = native_row::start(budget, "refinement-operation-facts")?;
        let effects = self.package.operation_effect_rows();
        if let Some(effects) = effects {
            native_row::work(budget, locus, effects.len() as u128)?;
            if effects
                .iter()
                .filter(|row| row.declaring == object.structural_node)
                .count()
                != facts.len()
            {
                return Ok(false);
            }
        }
        for (i, (held, fact)) in object.operations.iter().zip(facts).enumerate() {
            native_row::work(budget, locus, (i as u128).saturating_add(1))?;
            if held.identity != fact.identity
                || held.query != fact.query
                || facts
                    .iter()
                    .take(i)
                    .any(|other| other.identity == fact.identity)
            {
                return Ok(false);
            }
            if let Some(effects) = effects {
                native_row::work(budget, locus, effects.len() as u128)?;
                let Some(row) = effects.iter().find(|row| {
                    row.declaring == object.structural_node
                        && row.provenance.member == fact.identity
                }) else {
                    return Ok(false);
                };
                let effect = &row.effect;
                if fact.query
                    && !(effect.modifies.is_empty()
                        && effect.creates.is_empty()
                        && effect.deletes.is_empty()
                        && effect.deletes_scoped.is_empty())
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    // The native joins check uniqueness, ownership and structural ids for
    // each supplied row. Also account for rows that are absent altogether.
    #[implements("FR-245-AC-16")]
    fn complete_declarations(
        &self,
        rows: &ReadIdentityRows,
        equality: &ReadEqualityRows,
        bounds: &Bounds,
    ) -> Result<bool, NativeRowError> {
        let stopped = |stop| crate::row_ledger::stopped("refinement-declarations")(stop);
        let mut declarations = 0usize;
        let mut fields = 0usize;
        let mut tuples = 0usize;
        let mut unions = 0usize;
        let mut source_records = 0usize;
        let mut source_tuples = 0usize;
        let mut source_unions = 0usize;
        let mut units = 0usize;
        for node in &self.package.resolved_graph().nodes {
            bounds.poll().map_err(stopped)?;
            let id = &node.node_id;
            let source = matches!(node.owner, Some(CheckedNodeOwner::Source { .. }));
            match self.package.node_kind(id) {
                Some(CheckedNodeKind::Model(ModelForm::RecordValueType)) => {
                    if let Ok(record) = self.package.model_record_fields(id) {
                        declarations = declarations.saturating_add(1);
                        fields = fields.saturating_add(record.fields().len());
                    }
                }
                Some(CheckedNodeKind::Model(ModelForm::ObjectType)) => {
                    if self.package.model_object_fields(id).is_ok() {
                        declarations = declarations.saturating_add(1);
                    }
                }
                Some(CheckedNodeKind::Model(ModelForm::TupleValueType)) => {
                    tuples = tuples.saturating_add(1)
                }
                Some(CheckedNodeKind::Model(ModelForm::VariantType)) => {
                    unions = unions.saturating_add(1)
                }
                Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Unit)) if source => {
                    units = units.saturating_add(1)
                }
                Some(CheckedNodeKind::CompositeType(form))
                    if source && node.declaration.is_some() =>
                {
                    match form {
                        CompositeTypeForm::Record => {
                            source_records = source_records.saturating_add(1)
                        }
                        CompositeTypeForm::Tuple => source_tuples = source_tuples.saturating_add(1),
                        CompositeTypeForm::Union => source_unions = source_unions.saturating_add(1),
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        Ok(declarations == rows.declarations().len()
            && fields == rows.fields().len()
            && tuples == rows.model_tuples().len()
            && unions == rows.model_unions().len()
            && source_records == rows.source_records().len()
            && source_tuples == rows.source_tuples().len()
            && source_unions == rows.source_unions().len()
            && units == equality.source_units().len())
    }

    #[implements("FR-245-AC-16")]
    fn complete_equalities(
        &self,
        rows: &ReadEqualityRows,
        bounds: &Bounds,
    ) -> Result<bool, NativeRowError> {
        let stopped = |stop| crate::row_ledger::stopped("refinement-equalities")(stop);
        let expected = self
            .package
            .checked_term_data()
            .map(|data| data.equality_decisions.as_slice())
            .unwrap_or_default();
        if expected.len() != rows.applications().len() || expected.len() != self.equality.len() {
            return Ok(false);
        }
        for row in expected {
            bounds.poll().map_err(stopped)?;
            if !matches!(self.equality.get(&row.application), Some(Ok(_))) {
                return Ok(false);
            }
        }
        // Refuse facts outside the supplied applications as well.
        for fact in rows.facts() {
            bounds.poll().map_err(stopped)?;
            if self.package.node_kind(&fact.structural_node).is_none() {
                return Ok(false);
            }
            let mut found = false;
            for row in rows.applications() {
                bounds.poll().map_err(stopped)?;
                if row.application == fact.checked_application
                    && row.occurrence == fact.occurrence
                    && row.node_key == fact.application
                    && row.source_map_entry == fact.source_map_entry
                {
                    found = true;
                    break;
                }
            }
            if !found {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
