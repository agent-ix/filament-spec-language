// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-bound receiver types for authored process clauses in an admitted package.

use std::cell::RefCell;
use std::collections::BTreeMap;

use filament_contract_model::{
    CheckedNodeId, NativeJoinLocus, NativeJoinLocusSource, SelectedExactIdentities,
};
use filament_exact::{EffectiveId, ValueType};
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::implements;

use super::{
    clause_inventory, fault, BarePackage, BareSelectionFailure, ImportedClauseFailure,
    SlotSelectionFailure,
};
use crate::input_preparation::InputPreparation;
use crate::reader_protocol_projection::{
    native_index::NativeLookup, node_value_type, LookupPreparation, TypeError, TypeReader,
    UnsupportedView,
};
use crate::wire_id::WireGraph;

pub(super) struct PreparedStateClauseTypes<'a> {
    pub(super) graph: &'a WireGraph,
    model: &'a StateModel,
    pub(super) native: &'a dyn NativeLookup,
    pub(super) source_objects: &'a BTreeMap<CheckedNodeId, EffectiveId>,
}

impl BarePackage<'_> {
    /// Read the original state clause rows using this invocation's normalized model.
    ///
    /// # Errors
    /// The original native stop or the ordinary clause reader's typed refusal.
    #[implements("FR-1039-AC-19", "FR-940-AC-77", "FR-940-AC-87")]
    pub fn state_clause_declarations_in_model(
        &self,
        model: &StateModel,
        graph: &WireGraph,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Vec<super::BareStateClauseDeclaration>, ImportedClauseFailure> {
        let bounds = preparation.bounds();
        let storage = preparation.storage_owner();
        let preparation = RefCell::new(preparation);
        let native = LookupPreparation::new(&preparation);
        let source_objects = self.prepared_source_object_ids(&native.types());
        if let Some(stop) = native.take_failure() {
            return Err(stop.into());
        }
        let source_objects = source_objects?;
        self.witness()?;
        let inventory =
            clause_inventory::prepared_rows(self.package(), &mut preparation.borrow_mut())?;
        if let Some(name) = inventory.ambiguous_state_clause_name {
            preparation
                .borrow_mut()
                .reserve_bytes(u128::try_from(name.len()).unwrap_or(u128::MAX))?;
            return Err(BareSelectionFailure::AmbiguousClaimName {
                name: name.to_owned(),
            }
            .into());
        }
        let result = self.read_state_clause_declarations(
            Some((
                PreparedStateClauseTypes {
                    graph,
                    model,
                    native: &native,
                    source_objects: &source_objects,
                },
                inventory.rows,
            )),
            bounds,
            storage,
        );
        if let Some(stop) = native.take_failure() {
            return Err(stop.into());
        }
        result.map_err(Into::into)
    }

    pub(super) fn prepared_clause_types<'a>(
        &'a self,
        prepared: PreparedStateClauseTypes<'a>,
        identities: &'a SelectedExactIdentities,
        source_objects: &'a BTreeMap<CheckedNodeId, EffectiveId>,
    ) -> TypeReader<'a> {
        TypeReader::new(
            self.package(),
            identities,
            None,
            prepared.graph,
            self.exact_type_projections(),
            Some(source_objects),
            Some(prepared.native),
        )
        .with_process_model(Some((prepared.model, prepared.native)))
    }

    #[implements("FR-1039-AC-19", "FR-940-AC-77")]
    pub(super) fn prepared_clause_receiver(
        &self,
        types: &TypeReader<'_>,
        receiver: &CheckedNodeId,
    ) -> Result<ValueType, BareSelectionFailure> {
        let native = types
            .native_preparation
            .expect("prepared receiver has its native owner");
        native
            .work_at(
                1,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::Package,
                    form: "model-state-clause-receiver",
                },
            )
            .map_err(|error| self.clause_type_failure(types, receiver, error))?;
        match node_value_type(types, receiver) {
            Err(TypeError::Unsupported) => types
                .process_receiver_type(receiver)
                .and_then(|value| value.ok_or(TypeError::Unsupported)),
            result => result,
        }
        .map_err(|error| self.clause_type_failure(types, receiver, error))
    }

    #[implements("FR-1039-AC-19", "FR-940-AC-77")]
    pub(super) fn prepared_clause_process(
        &self,
        types: &TypeReader<'_>,
        context: &CheckedNodeId,
    ) -> Result<Option<EffectiveId>, BareSelectionFailure> {
        types
            .state_context_identity(context)
            .map_err(|error| self.clause_type_failure(types, context, error))
    }

    pub(super) fn clause_type_failure(
        &self,
        types: &TypeReader<'_>,
        node: &CheckedNodeId,
        error: TypeError,
    ) -> BareSelectionFailure {
        match error {
            TypeError::Fault(failure) => SlotSelectionFailure::Fault(failure).into(),
            TypeError::Stopped(stop) => BareSelectionFailure::NativeJoin(Box::new(
                fsl_package_base::NativeJoinFailure::Rows(crate::row_ledger::stopped(
                    "prepared-state-clause-type",
                )(stop)),
            )),
            TypeError::Unsupported => {
                let Some(native) = types.native_preparation else {
                    return fault("prepared-state-clause-retains-the-native-owner");
                };
                match native.key(types.graph, node) {
                    Ok(key) => BareSelectionFailure::Unsupported(Box::new(
                        UnsupportedView::missing_type(self.package().name(), key),
                    )),
                    Err(_) => fault("prepared-state-clause-has-a-structural-key"),
                }
            }
            // The outer preparation boundary returns the original native refusal.
            TypeError::Preparation => fault("prepared-state-clause-type-read-stopped"),
        }
    }
}
