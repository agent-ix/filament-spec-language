// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted operation clauses have operation owners and kind-local positions.
//! They do not appear in the table of named state claims.

use super::*;
use crate::input_preparation::{InputPreparation, InputPreparationFailure, InputPreparationStop};
use crate::occurrence_source::{OccurrenceSourceRefusal, UseSourceRefusal};
use crate::reader_protocol_projection::LookupPreparation;
use crate::wire_id::{WireGraph, WireGraphPreparationError};
use filament_checked::key::DeclarationKey;
use filament_checked::model::observation::Observation;
use filament_contract_model::{
    ApplicationOperator, CheckedUseLocationRoot, CheckedUseLocationSlot, NativeJoinLocusSource,
    StateClauseKind,
};
use filament_semantic_value::location::{ExpressionOwner, OperationClauseKind};
use fsl_semantics::model::state::StateModel;

/// One admitted operation contract entry in its original invocation frame.
pub struct BareImportedOperationClause {
    /// Exact selected operation declaration.
    pub operation: DeclarationKey,
    /// Effective identity of the declaring object.
    pub declaring: EffectiveId,
    /// Original requires or ensures membership.
    pub kind: OperationClauseKind,
    /// Index before filtering foreign-language entries.
    pub position: usize,
    /// The result binder follows self on a result-bearing postcondition.
    pub has_result: bool,
    /// The body, checked binder order and consuming-use locations.
    pub clause: BareStateClause,
}

/// Original refusal from the owner of each preparation step.
#[derive(Debug, thiserror::Error)]
pub enum ImportedClauseFailure {
    /// The selected package or its semantic projection was refused.
    #[error("imported clause selection refused: {0:?}")]
    Selection(BareSelectionFailure),
    /// The consuming application or its location did not match.
    #[error(transparent)]
    Use(#[from] UseSourceRefusal),
    /// The original work, storage or cancellation owner stopped preparation.
    #[error(transparent)]
    Preparation(#[from] InputPreparationFailure),
}

impl From<BareSelectionFailure> for ImportedClauseFailure {
    #[implements("FR-940-AC-85")]
    fn from(value: BareSelectionFailure) -> Self {
        Self::Selection(value)
    }
}

impl From<InputPreparationStop> for ImportedClauseFailure {
    #[implements("FR-940-AC-85")]
    fn from(value: InputPreparationStop) -> Self {
        Self::Preparation(value.into())
    }
}

impl From<OccurrenceSourceRefusal> for ImportedClauseFailure {
    #[implements("FR-940-AC-85")]
    fn from(value: OccurrenceSourceRefusal) -> Self {
        Self::Use(value.into())
    }
}

const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "imported-operation-clause",
};

type ImportedBinders = (Vec<NodeKey>, Vec<(String, usize)>);

#[implements("FR-940-AC-85")]
fn malformed() -> ImportedClauseFailure {
    fault("admitted-imported-operation-clause-has-its-declared-shape").into()
}

#[implements("FR-940-AC-85")]
fn reserve<T>(
    values: &mut Vec<T>,
    count: usize,
    preparation: &mut InputPreparation<'_>,
) -> Result<(), ImportedClauseFailure> {
    let bytes = count
        .checked_mul(std::mem::size_of::<T>())
        .ok_or(UseSourceRefusal::SizeOverflow)?;
    preparation.storage(count as u128, bytes as u128)?;
    if count <= values.capacity() - values.len() {
        return Ok(());
    }
    let additional = count.max(values.len());
    let bytes = values
        .len()
        .checked_add(additional)
        .and_then(|length| length.checked_mul(std::mem::size_of::<T>()))
        .ok_or(UseSourceRefusal::SizeOverflow)?;
    preparation.work(values.len() as u128)?;
    filament_contract_model::CheckedTraversalBudget::charge(
        preparation,
        filament_contract_model::CheckedTraversalCharge::AllocationReservation {
            bytes,
            locus: LOCUS,
        },
    )?;
    values
        .try_reserve_exact(additional)
        .map_err(WireGraphPreparationError::Allocation)
        .map_err(InputPreparationFailure::from)?;
    Ok(())
}

impl BarePackage<'_> {
    /// Prepare only operation clauses explicitly carried by this model package.
    /// The graph and world belong to the current model invocation.
    ///
    /// # Errors
    /// Preserves the original selection, consuming-use or native failure.
    #[implements("FR-940-AC-85")]
    pub fn imported_operation_clauses(
        &self,
        model: &StateModel,
        world: &crate::BareWorld,
        mut graph: &WireGraph,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Vec<BareImportedOperationClause>, ImportedClauseFailure> {
        preparation.work(1)?;
        if !world.belongs_to(self) {
            return Err(malformed());
        }
        let mut clauses: Vec<BareImportedOperationClause> = Vec::new();
        for node in &self.package().resolved_graph().nodes {
            preparation.work(1)?;
            let CheckedTerm::Application {
                operator: ApplicationOperator::StateClause,
                operation,
                arguments,
                ..
            } = &node.body
            else {
                continue;
            };
            let Some(metadata) = operation
                .imported_operation_clause()
                .map_err(|_| malformed())?
            else {
                continue;
            };
            let position = usize::try_from(metadata.position).map_err(|_| malformed())?;
            let Some(CheckedOperationMember::StateClause { clause, .. }) =
                operation.read().map_err(|_| malformed())?.member
            else {
                return Err(malformed());
            };
            let (kind, observation) = match clause {
                StateClauseKind::Precondition => (OperationClauseKind::Requires, Observation::Pre),
                StateClauseKind::Postcondition => (OperationClauseKind::Ensures, Observation::Post),
                _ => return Err(malformed()),
            };
            let [CheckedTerm::Aggregate { members, .. }, CheckedTerm::Reference { target: anchor }, CheckedTerm::Reference { target: body }] =
                arguments.as_slice()
            else {
                return Err(malformed());
            };
            let (operation, declaring, has_result) =
                self.imported_owner(model, anchor, kind, members.len(), preparation)?;
            for previous in &clauses {
                preparation.work(1)?;
                if previous.position == position
                    && previous.kind == kind
                    && previous.operation == operation
                {
                    return Err(malformed());
                }
            }
            reserve(&mut clauses, 1, preparation)?;
            native_row::text(preparation, LOCUS, &operation.node)?;
            let owner = ExpressionOwner::ModelOperationClause {
                operation: operation.node.clone(),
                kind,
                position,
            };
            let mut frame = self.imported_binders(members, graph, preparation)?;
            let root = graph
                .try_key_native(body, preparation)
                .map_err(InputPreparationFailure::from)?;
            native_row::text(preparation, LOCUS, &operation.node)?;
            let mut projection = self.imported_projection(
                graph,
                world,
                &root,
                &mut frame,
                owner.clone(),
                preparation,
            )?;
            native_row::node(preparation, LOCUS, &node.node_id)?;
            let use_root = CheckedUseLocationRoot {
                declaration: node.node_id.clone(),
                occurrence: 0,
                slot: CheckedUseLocationSlot::StateCondition,
            };
            projection.pair_visits(self.package(), &use_root, preparation, owner, &mut graph)?;
            let (binders, parameters) = frame;
            clauses.push(BareImportedOperationClause {
                operation,
                declaring,
                kind,
                position,
                has_result,
                clause: BareStateClause {
                    observation,
                    parameters,
                    owner_index: position,
                    binders,
                    projection,
                    population_bounds: None,
                },
            });
        }
        Ok(clauses)
    }

    #[implements("FR-940-AC-85")]
    fn imported_owner(
        &self,
        model: &StateModel,
        anchor: &CheckedNodeId,
        kind: OperationClauseKind,
        count: usize,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<(DeclarationKey, EffectiveId, bool), ImportedClauseFailure> {
        preparation.work(1)?;
        let (context, name) = self.operation_anchor_ref(anchor).ok_or_else(malformed)?;
        preparation.work(name.len() as u128)?;
        for row in self.witness()?.1.declaration_rows() {
            preparation.work(1)?;
            if row.structural_node != *context {
                continue;
            }
            let SelectedExactIdentity::Object(identity) = &row.exact_identity else {
                return Err(malformed());
            };
            native_row::effective(preparation, LOCUS, identity)?;
            let owner = model
                .declaration_key_with_work(identity, &mut |units| preparation.work(units.into()))?
                .filter(|owner| {
                    owner.package == row.selected_document.as_ref()
                        && owner.node == row.original_identity.as_ref()
                })
                .ok_or_else(malformed)?;
            for view in &model.views {
                preparation.work(view.view.domain_package().records.len() as u128)?;
            }
            let operation = model
                .operation_declaration(owner, name)
                .ok_or_else(malformed)?;
            let has_result = kind == OperationClauseKind::Ensures && operation.result.is_some();
            if operation
                .parameters
                .len()
                .checked_add(1 + usize::from(has_result))
                != Some(count)
            {
                return Err(malformed());
            }
            native_row::text(preparation, LOCUS, &operation.key.package)?;
            native_row::text(preparation, LOCUS, &operation.key.node)?;
            return Ok((operation.key.clone(), identity.clone(), has_result));
        }
        Err(malformed())
    }

    #[implements("FR-940-AC-85")]
    fn imported_binders(
        &self,
        members: &[CheckedTerm],
        graph: &WireGraph,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<ImportedBinders, ImportedClauseFailure> {
        let mut keys = Vec::new();
        let mut parameters = Vec::new();
        reserve(&mut keys, members.len(), preparation)?;
        reserve(&mut parameters, members.len(), preparation)?;
        for member in members {
            preparation.work(1)?;
            let CheckedTerm::Reference { target } = member else {
                return Err(malformed());
            };
            let parameter = self.package().term(target).ok_or_else(malformed)?;
            let name = group_member(parameter, "name")
                .and_then(text)
                .ok_or_else(malformed)?;
            native_row::text(preparation, LOCUS, name)?;
            parameters.push((name.to_owned(), 0));
            keys.push(
                graph
                    .try_key_native(target, preparation)
                    .map_err(InputPreparationFailure::from)?,
            );
        }
        Ok((keys, parameters))
    }

    #[implements("FR-940-AC-85")]
    fn imported_projection(
        &self,
        graph: &WireGraph,
        world: &crate::BareWorld,
        root: &NodeKey,
        frame: &mut ImportedBinders,
        owner: ExpressionOwner,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<ReaderProtocolProjection, ImportedClauseFailure> {
        let (_, identities) = self.witness()?;
        let context = std::cell::RefCell::new(preparation);
        let lookup = LookupPreparation::new(&context);
        let walker = BareWalker::new_with_retained_graph(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            graph,
            &lookup,
        )?
        .with_populations_prepared(self)?;
        let result = crate::reader_protocol_projection::preparation::caller::with_input(
            &context,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "imported-clause-projection",
            },
            |caller| {
                let (keys, parameters) = frame;
                let projection = walker.project_term_with(root, keys, 0, owner, caller)?;
                if projection
                    .has_unrepresented_types_with(world.types(), caller)
                    .map_err(|_| caller.stopped())?
                {
                    let key = caller.copy_key(root).map_err(|_| caller.stopped())?;
                    return Err(BareSelectionFailure::Unsupported(Box::new(
                        UnsupportedView::missing_type(self.package().name(), key),
                    ))
                    .into());
                }
                for ((_, slot), binder) in parameters.iter_mut().zip(keys) {
                    *slot = projection
                        .local_slot_with(binder, caller)
                        .map_err(|_| caller.stopped())?
                        .ok_or_else(|| fault("imported-clause-binder-has-a-local-slot"))?;
                }
                Ok(projection)
            },
        );
        if let Some(stop) = context.borrow().first_stop() {
            return Err(stop.into());
        }
        if let Some(failure) = lookup.take_failure() {
            return Err(failure.into());
        }
        result.map_err(|failure| match failure {
            BareProtocolPreparationError::Selection(selection) => selection.into(),
            BareProtocolPreparationError::Identity(error) => {
                InputPreparationFailure::Codec(error).into()
            }
            BareProtocolPreparationError::Native(stop) => match *stop {
                fsl_foundation::budget::DiagnosticStop::Allocation { requested } => {
                    // The reserved Rational literal kernel reports its integer
                    // limb allocation by requested bytes, without a Vec error.
                    InputPreparationFailure::Codec(WireGraphPreparationError::Integer(
                        filament_exact::IntegerReserveError::Allocation { requested },
                    ))
                    .into()
                }
                fsl_foundation::budget::DiagnosticStop::Fault(original) => {
                    BareSelectionFailure::from(SlotSelectionFailure::Fault(original)).into()
                }
                _ => fault("imported-clause-literal-is-admitted").into(),
            },
            BareProtocolPreparationError::ForeignWorld => malformed(),
        })
    }
}
