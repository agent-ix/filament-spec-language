// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-533 "What the bare view reads from the package": the declarations a
//! protocol-slot evaluation runs against, read from the package's own nodes.
//!
//! The source route evaluates against the checked scope of the unit it
//! compiled: its record declarations, enumeration members and IEEE profile.
//! A [`BareWorld`] holds the same declarations as the package's bytes and the
//! identity rows give them, and nothing else: a record is the complete
//! selected record view Contract IR projects (`SelectedRecordView`), the IEEE
//! profile is the lock's selection of the profile law. Source unions retain
//! the original producer's sealed members and positional payload types.

use crate::term_scan::step_identity_field;
use fsl_semantics::source::step_identity_declaration;
use std::collections::{btree_map::Entry, BTreeMap, BTreeSet};

use crate::SourceEnumCatalog;
use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedNodePathSegment, CompositeTypeForm, ModelForm,
    SelectedExactIdentity, SelectedModelUnionPayload,
};
use filament_exact::ValueType;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment, TypeEnvironmentLimits,
    UnionMemberDeclaration,
};
use filament_semantic_value::enumeration::EnumMemberIndex;
use fsl_semantics::check::StateModelAssembly;
use ix_trace_rs::implements;

use crate::bare::BarePackage;
use crate::bare_slot::BareSelectionFailure;
use crate::bare_units::{UnitDefinitionRefusal, UnitTableReadFailure};

/// Why [`BareWorld::read_state_object_types`] stopped.
#[derive(Debug)]
pub enum BareStateObjectFailure {
    /// The caller's cumulative native ledger denied the declaration charge.
    Native(fsl_package_base::NativeJoinFailure),
    /// The model's own allowance could not pay for the declarations.
    Admission(fsl_semantics::model::observation::AdmissionFailure),
    /// S3 could not assemble the declarations.
    Assembly(fsl_semantics::source::AssemblyRefusal),
    /// The caller's bounds, cancellation or storage owner stopped the read.
    Stopped(filament_exact::Stop),
}

impl From<fsl_semantics::check::StateObjectTypesFailure> for BareStateObjectFailure {
    fn from(failure: fsl_semantics::check::StateObjectTypesFailure) -> Self {
        match failure {
            fsl_semantics::check::StateObjectTypesFailure::Admission(failure) => {
                Self::Admission(failure)
            }
            fsl_semantics::check::StateObjectTypesFailure::Assembly(failure) => {
                Self::Assembly(failure)
            }
            fsl_semantics::check::StateObjectTypesFailure::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

/// The declarations a bytes-only protocol-slot evaluation runs against.
#[derive(Clone, Debug)]
pub struct BareWorld {
    owner: std::sync::Arc<()>,
    types: std::sync::Arc<TypeEnvironment>,
    source_enums: SourceEnumCatalog,
    ieee_profile: bool,
}

impl filament_semantic_value::relationship_extent::TypeEnvironmentOwner for BareWorld {
    #[implements("FR-226-AC-9", "FR-533-AC-5")]
    fn type_environment(&self) -> &TypeEnvironment {
        &self.types
    }
}

impl BareWorld {
    /// Whether this world retains the actual original package owner.
    #[implements("FR-533-AC-6", "FR-226-AC-9")]
    pub fn belongs_to(&self, package: &BarePackage<'_>) -> bool {
        std::sync::Arc::ptr_eq(&self.owner, package.owner_ref())
    }

    /// Add one declaration recovered from an admitted model selection while
    /// preserving the package's existing composites and unit table.
    #[implements("FR-106-AC-72")]
    #[implements("FR-533-AC-5")]
    pub(crate) fn with_model_object(
        mut self,
        declaration: filament_semantic_value::declaration::ObjectTypeDeclaration,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, BareSelectionFailure> {
        let stopped = || BareSelectionFailure::stopped("bare-world-model-object");
        let key = declaration.key();
        let mut objects = self
            .types
            .object_types()
            .filter(|existing| existing.key() != key)
            .map(|existing| existing.checked_copy(bounds, storage))
            .collect::<Result<Vec<_>, _>>()
            .map_err(stopped())?;
        objects.push(declaration);
        let composites = self
            .types
            .composites()
            .map(|composite| composite.checked_copy(bounds, storage))
            .collect::<Result<Vec<_>, _>>()
            .map_err(stopped())?;
        let units = self
            .types
            .units()
            .checked_copy(bounds, storage)
            .map_err(stopped())?;
        self.types = std::sync::Arc::new(
            admit_world_types(composites, objects, bounds, storage)?.with_units(units),
        );
        Ok(self)
    }

    /// Restore dense-model data declarations through S3's production
    /// assembly over the already admitted model views and authenticated time
    /// declarations. The model retains its normalization owners and meters.
    #[implements("FR-940-AC-67", "FR-940-AC-78")]
    pub fn read_dense_model_data(
        &mut self,
        model: &mut fsl_semantics::model::state::StateModel,
        sources: &[fsl_semantics::source::ModelTimeSource],
        units: &BTreeMap<String, filament_exact::UnitId>,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<(), BareStateObjectFailure> {
        use filament_contract_model::CheckedTraversalBudget;
        let (bounds, storage) = (budget.bounds(), budget.storage());
        let types = model.read_dense_data_types(sources, units, bounds, storage)?;
        self.types = std::sync::Arc::new(
            types
                .checked_copy(bounds, storage)
                .map_err(BareStateObjectFailure::Stopped)?,
        );
        Ok(())
    }

    /// Direct bounds and storage owner variant of dense model restoration.
    pub fn read_dense_model_data_bounded(
        &mut self,
        model: &mut fsl_semantics::model::state::StateModel,
        sources: &[fsl_semantics::source::ModelTimeSource],
        units: &BTreeMap<String, filament_exact::UnitId>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(), BareStateObjectFailure> {
        let types = model.read_dense_data_types(sources, units, bounds, storage)?;
        self.types = std::sync::Arc::new(
            types
                .checked_copy(bounds, storage)
                .map_err(BareStateObjectFailure::Stopped)?,
        );
        Ok(())
    }

    /// Declare the state-machine and process object types of the already
    /// admitted model views beside the projected object types (FR-940-AC-66).
    /// Contract IR's selected projection declares object types only, so
    /// without this a snapshot naming a lifecycle or process has no checked
    /// attributes. The model's retained owners pay for the declarations from
    /// their original allowance, and the caller's `budget` lends the bounds,
    /// cancellation handle and storage owner the read and its copy run under
    /// (FR-1044-AC-16).
    /// On success, also returns the S3 operation table for the same model
    /// selections and units.
    ///
    /// # Errors
    ///
    /// [`BareStateObjectFailure::Stopped`] when the caller's bounds stop the
    /// read; otherwise the model's own admission or assembly refusal.
    #[implements("FR-940-AC-66", "FR-940-AC-67", "FR-940-AC-77", "FR-1044-AC-16")]
    pub fn read_state_object_types(
        &mut self,
        model: &mut fsl_semantics::model::state::StateModel,
        units: &BTreeMap<String, filament_exact::UnitId>,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<filament_checked::model::operation::OperationTable, BareStateObjectFailure> {
        use filament_contract_model::CheckedTraversalBudget;
        let (bounds, storage) = (budget.bounds(), budget.storage());
        let types = model.read_state_object_types(units, bounds, storage)?;
        self.types = std::sync::Arc::new(
            types
                .checked_copy(bounds, storage)
                .map_err(BareStateObjectFailure::Stopped)?,
        );
        model
            .operation_table(units, bounds, storage)
            .map_err(BareStateObjectFailure::Assembly)
    }

    /// Bounded equivalent of [`Self::read_state_object_types`] for a route
    /// that owns bounds and storage directly.
    pub fn read_state_object_types_bounded(
        &mut self,
        model: &mut fsl_semantics::model::state::StateModel,
        units: &BTreeMap<String, filament_exact::UnitId>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<filament_checked::model::operation::OperationTable, BareStateObjectFailure> {
        let types = model.read_state_object_types(units, bounds, storage)?;
        self.types = std::sync::Arc::new(
            types
                .checked_copy(bounds, storage)
                .map_err(BareStateObjectFailure::Stopped)?,
        );
        model
            .operation_table(units, bounds, storage)
            .map_err(BareStateObjectFailure::Assembly)
    }

    /// Refuse selected model object types that have no checked attributes.
    #[implements("FR-940-AC-77")]
    pub fn require_model_object_attributes(
        &self,
        model: &fsl_semantics::model::state::StateModel,
    ) -> Result<(), BareStateObjectFailure> {
        model
            .require_object_attributes()
            .map_err(BareStateObjectFailure::from)
    }

    /// The package's record, source tuple and source union declarations.
    pub fn types(&self) -> &TypeEnvironment {
        &self.types
    }

    /// Every source and selected-model enum member retained by the native
    /// identity join, including members of unused declarations.
    pub fn enum_members(&self) -> &EnumMemberIndex {
        self.source_enums.enum_members()
    }

    /// The immutable source/model enum catalog retained by the native join.
    pub fn source_enums(&self) -> &SourceEnumCatalog {
        &self.source_enums
    }

    /// Whether the package's lock selects the IEEE profile law.
    pub fn has_ieee_profile(&self) -> bool {
        self.ieee_profile
    }
}

/// Whether a value of `value_type` can hold an object reference: a
/// reference, or an option, collection or map of one.
fn holds_reference(value_type: &ValueType) -> bool {
    let mut current = value_type;
    loop {
        current = match current {
            ValueType::Reference(_) => return true,
            ValueType::Option(inner) => inner,
            ValueType::Collection(collection) => collection.element(),
            ValueType::Map(map) => map.values(),
            _ => return false,
        };
    }
}

/// The selected source-record row carries clock members outside the Exact
/// type graph. Rebuild only the Clock reference data type those rows encode.
/// `Ok(None)` when the row encodes no Clock reference type; the caller's
/// stop is returned as is.
#[implements("FR-106-AC-72")]
#[ix_trace_rs::string_edge]
fn source_clock_value_type(
    member_type: &str,
    layers: &[filament_contract_model::SelectedClockCollectionLayer],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<ValueType>, filament_exact::Stop> {
    if member_type != "ix://filament/native/Clock" {
        return Ok(None);
    }
    let mut value_type = fsl_semantics::model::clock_reference::reference_type();
    for layer in layers.iter().rev() {
        let kind = match layer.kind.as_ref() {
            "sequence" => filament_exact::CollectionKind::Sequence,
            "set" => filament_exact::CollectionKind::Set,
            "bag" => filament_exact::CollectionKind::Bag,
            "ordered_set" => filament_exact::CollectionKind::OrderedSet,
            _ => return Ok(None),
        };
        let Ok(minimum) = layer.minimum.parse::<u64>() else {
            return Ok(None);
        };
        let bound = match layer.maximum.as_ref() {
            "unbounded" if minimum == 0 => None,
            "unbounded" => return Ok(None),
            maximum => {
                let Some(bound) = maximum
                    .parse::<u64>()
                    .ok()
                    .and_then(|maximum| {
                        filament_exact::CardinalityBound::new(minimum, maximum).ok()
                    })
                else {
                    return Ok(None);
                };
                Some(bound)
            }
        };
        value_type = ValueType::collection(
            filament_exact::CollectionType::new(kind, value_type, bound),
            bounds,
            storage,
        )?;
    }
    Ok(Some(value_type))
}

fn fault(invariant: &'static str) -> BareSelectionFailure {
    BareSelectionFailure::from(crate::protocol_selection::SlotSelectionFailure::Fault(
        InternalFault::new("FR-533", invariant),
    ))
}

/// A source-model fault is the fault `invariant`; the caller's stop stays a stop.
fn source_model(
    invariant: &'static str,
) -> impl FnOnce(crate::source_model_read::SourceModelFault) -> BareSelectionFailure {
    move |failure| match failure {
        crate::source_model_read::SourceModelFault::Stopped(stop) => {
            BareSelectionFailure::stopped(invariant)(stop)
        }
        _ => fault(invariant),
    }
}

#[implements("FR-533-AC-5", "FR-1012-AC-20", "FR-1044-AC-16")]
fn admit_world_types(
    composites: Vec<CompositeDeclaration>,
    objects: impl IntoIterator<Item = filament_semantic_value::declaration::ObjectTypeDeclaration>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<TypeEnvironment, BareSelectionFailure> {
    use filament_semantic_value::declaration::EnvironmentError;

    fsl_semantics::check::admit_with_original_union_keys(
        composites,
        bounds,
        storage,
        |composites| {
            TypeEnvironment::bounded(
                composites,
                objects,
                TypeEnvironmentLimits::default(),
                bounds,
                storage,
            )
        },
    )
    .map_err(|failure: EnvironmentError| match failure {
        EnvironmentError::Stopped(stop) => BareSelectionFailure::NativeJoin(Box::new(
            fsl_package_base::NativeJoinFailure::Rows(crate::row_ledger::stopped(
                "bare-world-type-environment",
            )(stop)),
        )),
        EnvironmentError::Failure(_) => fault("bare-composites-are-a-closed-environment"),
    })
}

/// Keep the candidates whose native dependency closure can be represented.
/// Native references carry the topology; no Exact type is reconstructed from
/// a name or walked by a second type interpreter.
fn closed_composites<'a>(
    package: &BarePackage<'_>,
    candidates: Vec<(&'a CheckedNodeId, CompositeDeclaration)>,
    objects: impl IntoIterator<Item = &'a CheckedNodeId>,
) -> Vec<CompositeDeclaration> {
    // An object declaration counts as represented for the closure (FR-533
    // "Observation admission").
    let represented_nodes: BTreeSet<_> = candidates
        .iter()
        .map(|(node, _)| *node)
        .chain(objects)
        .collect();
    let represented_handles: BTreeSet<_> = candidates
        .iter()
        .map(|(_, declaration)| declaration.key())
        .collect();
    let mut reverse: BTreeMap<&CheckedNodeId, Vec<&CheckedNodeId>> = BTreeMap::new();
    let mut blocked = BTreeSet::new();
    let mut pending = Vec::new();
    for (node, declaration) in &candidates {
        if let CompositeShape::Union(members) = declaration.shape() {
            if members
                .iter()
                .flat_map(|member| member.positions())
                .any(|payload| contains_unrepresented_composite(payload, &represented_handles))
            {
                blocked.insert(*node);
                pending.push(*node);
            }
        }
    }
    for node in &package.package().resolved_graph().nodes {
        let id = &node.node_id;
        let requires_declaration = matches!(
            package.package().node_kind(id),
            Some(CheckedNodeKind::CompositeType(
                CompositeTypeForm::Record | CompositeTypeForm::Tuple | CompositeTypeForm::Union
            )) | Some(CheckedNodeKind::Model(
                ModelForm::RecordValueType | ModelForm::TupleValueType | ModelForm::ObjectType
            ))
        );
        let missing_handle = package.exact_type_projections().get(id)
            .and_then(|projection| projection.as_ref().ok())
            .is_some_and(|projection| matches!(projection.value_type(), ValueType::Composite(key) if !represented_handles.contains(key)));
        if (requires_declaration && !represented_nodes.contains(id)) || missing_handle {
            blocked.insert(id);
            pending.push(id);
        }
        reverse.entry(&node.semantic_type).or_default().push(id);
        if let Some(term) = package.package().term(id) {
            for dependency in term.reference_targets() {
                if !matches!(
                    package.package().node_kind(id),
                    Some(CheckedNodeKind::CompositeType(CompositeTypeForm::Union))
                ) {
                    reverse.entry(dependency).or_default().push(id);
                }
            }
        }
    }
    while let Some(missing) = pending.pop() {
        for parent in reverse.get(missing).into_iter().flatten() {
            if matches!(
                package.package().node_kind(parent),
                Some(CheckedNodeKind::CompositeType(CompositeTypeForm::Union))
            ) {
                continue;
            }
            if blocked.insert(*parent) {
                pending.push(*parent);
            }
        }
    }
    candidates
        .into_iter()
        .filter(|(node, _)| !blocked.contains(node))
        .map(|(_, declaration)| declaration)
        .collect()
}

fn contains_unrepresented_composite(
    value_type: &ValueType,
    represented: &BTreeSet<filament_exact::NodeKey>,
) -> bool {
    let mut pending = vec![value_type];
    let mut visited = BTreeSet::new();
    while let Some(value_type) = pending.pop() {
        match value_type {
            ValueType::Option(payload) => pending.push(payload),
            ValueType::Collection(collection) => pending.push(collection.element()),
            ValueType::Map(map) => pending.push(map.values()),
            ValueType::Composite(key) => {
                if !represented.contains(key) {
                    return true;
                }
                if !visited.insert(key) {
                    continue;
                }
            }
            _ => {}
        }
    }
    false
}

impl BarePackage<'_> {
    /// The declarations this package's slots evaluate against, read from its
    /// nodes and identity rows (FR-533). A composite Contract IR cannot project
    /// is absent: a slot that reads it refuses `MissingTypeRepresentation`
    /// when it is selected, and no record of a different shape is
    /// substituted.
    ///
    /// # Errors
    ///
    /// [`BareSelectionFailure::Identity`] for a missing, foreign or unknown
    /// identity witness; a fault when the projected composites are not a closed
    /// environment.
    #[ix_trace_rs::string_edge]
    pub fn world(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareWorld, BareSelectionFailure> {
        self.world_of(false, true, bounds, storage)
    }

    /// Construct the same package world while charging every actual native
    /// type-environment work request to the caller's cumulative ledger before
    /// semantic-value performs it.
    #[ix_trace_rs::string_edge]
    #[implements("FR-1044-AC-16")]
    pub fn world_with_native_budget(
        &self,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<BareWorld, BareSelectionFailure> {
        use filament_contract_model::CheckedTraversalBudget;
        self.world_of(false, true, budget.bounds(), budget.storage())
    }

    /// [`Self::world`] with the object types of the package's source-object
    /// rows declared in its type environment, so an operation of a source
    /// type resolves in it (FR-569). A type declared this way has no field.
    ///
    /// # Errors
    ///
    /// As [`Self::world`]; a fault when the source-object rows do not declare
    /// a closed set of types.
    #[ix_trace_rs::string_edge]
    pub fn world_with_source_objects(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareWorld, BareSelectionFailure> {
        self.world_of(true, true, bounds, storage)
    }

    /// [`Self::world_with_native_budget`] with the package's source-object
    /// declarations included in the same owning environment.
    #[ix_trace_rs::string_edge]
    #[implements("FR-1044-AC-16")]
    pub fn world_with_source_objects_and_native_budget(
        &self,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<BareWorld, BareSelectionFailure> {
        use filament_contract_model::CheckedTraversalBudget;
        self.world_of(true, true, budget.bounds(), budget.storage())
    }

    #[implements("FR-531-AC-62", "FR-106-AC-72")]
    #[implements("FR-940-AC-30")]
    #[implements("FR-940-AC-29")]
    #[implements("FR-1044-AC-16")]
    #[implements("FSpec-FR-322-AC-481", "FSpec-FR-828-AC-3")]
    #[implements("FR-1012-AC-20")]
    fn world_of(
        &self,
        source_objects: bool,
        include_units: bool,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareWorld, BareSelectionFailure> {
        let package = self.package();
        let (_supply, identities) = self.witness()?;
        let mut composites = Vec::new();
        for row in identities.declaration_rows() {
            if !matches!(row.exact_identity, SelectedExactIdentity::Record(_)) {
                continue;
            }
            let Some(Ok(projection)) = self.exact_type_projections().get(&row.structural_node)
            else {
                continue;
            };
            let Some(view) = projection.record_view() else {
                continue;
            };
            let mut ordered_fields: Vec<_> = view.fields().iter().collect();
            // The MODEL binding list is authored order; runtime record
            // slots use the original declaration-key order on both routes.
            ordered_fields.sort_by(|left, right| left.ir_identity().cmp(right.ir_identity()));
            let mut fields = Vec::new();
            for field in ordered_fields {
                fields.push(FieldDeclaration::new(
                    field.name(),
                    field
                        .value_type()
                        .checked_copy(bounds, storage)
                        .map_err(BareSelectionFailure::stopped("bare-world-record-field"))?,
                    field.presence(),
                ));
            }
            composites.push((
                &row.structural_node,
                CompositeDeclaration::new(
                    view.record_key().clone(),
                    row.original_identity.as_ref(),
                    CompositeShape::Record(fields),
                )
                .with_supertypes(
                    self.record_supertypes
                        .get(view.record_key())
                        .cloned()
                        .unwrap_or_default(),
                ),
            ));
        }
        for row in identities.source_record_rows() {
            let Some(Ok(projection)) = self.exact_type_projections().get(&row.structural_node)
            else {
                continue;
            };
            let Some(record) = projection.source_record_view() else {
                continue;
            };
            let mut fields = Vec::new();
            for member in &record.members {
                let value_type = match (&member.value_type, &member.member_type) {
                    (Some(value_type), None) => Some(value_type.checked_copy(bounds, storage)),
                    (None, Some(member_type)) => {
                        source_clock_value_type(member_type, &member.collections, bounds, storage)
                            .transpose()
                    }
                    _ => None,
                };
                let Some(value_type) = value_type else {
                    continue;
                };
                fields.push(FieldDeclaration::new(
                    member.original_member_identity.as_ref(),
                    value_type.map_err(BareSelectionFailure::stopped("bare-world-source-field"))?,
                    member.presence,
                ));
            }
            composites.push((
                &row.structural_node,
                CompositeDeclaration::new(
                    record.record_key.clone(),
                    record.qualified_declaration.join("::"),
                    CompositeShape::Record(fields),
                ),
            ));
        }
        for row in identities.model_tuple_rows() {
            let Some(tuple) = self
                .model_tuples
                .iter()
                .find(|tuple| tuple.node_key() == &row.node_key)
            else {
                continue;
            };
            composites.push((
                &row.structural_node,
                CompositeDeclaration::new(
                    tuple.node_key().clone(),
                    tuple.original_identity(),
                    CompositeShape::Tuple(
                        tuple
                            .positions()
                            .iter()
                            .map(|position| position.checked_copy(bounds, storage))
                            .collect::<Result<Vec<_>, _>>()
                            .map_err(BareSelectionFailure::stopped("bare-world-tuple"))?,
                    ),
                ),
            ));
        }
        for tuple in identities.source_tuple_rows() {
            if tuple
                .positions
                .iter()
                .any(|position| position.member_type.is_some())
            {
                continue;
            }
            if !matches!(
                self.exact_type_projections().get(&tuple.structural_node),
                Some(Ok(_))
            ) {
                continue;
            }
            let mut positions = Vec::new();
            for position in &tuple.positions {
                if let Some(value_type) = &position.value_type {
                    positions.push(
                        value_type
                            .checked_copy(bounds, storage)
                            .map_err(BareSelectionFailure::stopped("bare-world-source-tuple"))?,
                    );
                }
            }
            composites.push((
                &tuple.structural_node,
                CompositeDeclaration::new(
                    tuple.type_handle.clone(),
                    tuple.qualified_declaration.join("::"),
                    CompositeShape::Tuple(positions),
                ),
            ));
        }
        for union in identities.source_union_rows() {
            let mut members = Vec::new();
            for member in &union.members {
                let mut payload = Vec::new();
                for value_type in member.payload.iter() {
                    payload.push(
                        value_type
                            .checked_copy(bounds, storage)
                            .map_err(BareSelectionFailure::stopped("bare-world-source-union"))?,
                    );
                }
                members.push(UnionMemberDeclaration::from_verified(
                    member.member.clone(),
                    payload,
                ));
            }
            composites.push((
                &union.structural_node,
                CompositeDeclaration::new(
                    union.type_handle.clone(),
                    union.qualified_declaration.join("::"),
                    CompositeShape::Union(members),
                ),
            ));
        }
        for union in identities.model_union_rows() {
            let has_clock_payload = union
                .cases
                .iter()
                .any(|case| matches!(&case.payload, SelectedModelUnionPayload::Clock { .. }));
            if !has_clock_payload
                && !matches!(
                    self.exact_type_projections().get(&union.structural_node),
                    Some(Ok(_))
                )
            {
                continue;
            }
            let mut members = Vec::new();
            for case in &union.cases {
                let positions = match &case.payload {
                    SelectedModelUnionPayload::Data { original_type, .. } => {
                        vec![original_type
                            .checked_copy(bounds, storage)
                            .map_err(BareSelectionFailure::stopped("bare-world-model-union"))?]
                    }
                    // A Clock payload is a clock place, never a data position.
                    SelectedModelUnionPayload::None | SelectedModelUnionPayload::Clock { .. } => {
                        Vec::new()
                    }
                };
                members.push(UnionMemberDeclaration::from_verified(
                    case.member.clone(),
                    positions,
                ));
            }
            let name = union
                .structural_node
                .path
                .iter()
                .rev()
                .find_map(|segment| match segment {
                    CheckedNodePathSegment::Name(name) => Some(name.to_string()),
                    _ => None,
                })
                .unwrap_or_default();
            composites.push((
                &union.structural_node,
                CompositeDeclaration::new(
                    union.type_handle.clone(),
                    name,
                    CompositeShape::Union(members),
                ),
            ));
        }
        // An object whose declaration was refused is not represented, so a
        // record that names it stays out of the closed environment.
        let objects = self.object_declarations();
        let object_nodes = identities
            .declaration_rows()
            .filter(|row| {
                objects.is_ok() && matches!(row.exact_identity, SelectedExactIdentity::Object(_))
            })
            .map(|row| &row.structural_node);
        if objects.is_err() {
            // No object is declared, so a record that holds a reference is
            // not representable; it refuses where a slot reads it.
            composites.retain(|(_, declaration)| match declaration.shape() {
                CompositeShape::Record(fields) => !fields
                    .iter()
                    .any(|field| holds_reference(field.value_type())),
                CompositeShape::Tuple(positions) => !positions.iter().any(holds_reference),
                CompositeShape::Union(_) => true,
            });
        }
        let mut objects = objects
            .unwrap_or(&[])
            .iter()
            .map(|object| object.checked_copy(bounds, storage))
            .collect::<Result<Vec<_>, _>>()
            .map_err(BareSelectionFailure::stopped("bare-world-objects"))?;
        if source_objects {
            objects.extend(
                self.source_object_declarations(bounds, storage)
                    .map_err(source_model("source-object-rows-are-a-closed-environment"))?,
            );
        }
        let mut composites: BTreeMap<_, _> = closed_composites(self, composites, object_nodes)
            .into_iter()
            .map(|declaration| (declaration.key(), declaration))
            .collect();
        for node in &package.resolved_graph().nodes {
            let filament_contract_model::CheckedTerm::StepIdentityType { kind } = node.body else {
                continue;
            };
            let declaration =
                step_identity_declaration(
                    step_identity_field(kind),
                    &node.node_id.package,
                    bounds,
                    storage,
                )
                .map_err(BareSelectionFailure::stopped("bare-world-step-identity"))?;
            composites.insert(declaration.key(), declaration);
        }
        let mut objects: BTreeMap<_, _> = objects
            .into_iter()
            .map(|declaration| (declaration.key(), declaration))
            .collect();
        let units = if include_units {
            crate::bare_units::world_units(self, bounds, storage).map_err(|failure| match failure {
                UnitTableReadFailure::Stopped(stop) => {
                    BareSelectionFailure::stopped("bare-world-units")(stop)
                }
                UnitTableReadFailure::Refused(refusal) => fault(match refusal {
                    UnitDefinitionRefusal::Disagreement => "authenticated-unit-definitions-agree",
                    UnitDefinitionRefusal::Read(_)
                    | UnitDefinitionRefusal::Graph
                    | UnitDefinitionRefusal::Unjoined => {
                        "admitted-unit-definitions-form-a-world-graph"
                    }
                }),
            })?
        } else {
            filament_semantic_value::quantity::UnitTable::default()
        };
        for dependency in self.dependency_views() {
            let world = dependency.world_of(source_objects, false, bounds, storage)?;
            for declaration in world.types.composites() {
                if composites
                    .get(&declaration.key())
                    .is_some_and(|held| held != declaration)
                {
                    return Err(fault("authenticated-composite-declarations-agree"));
                }
                if let Entry::Vacant(slot) = composites.entry(declaration.key()) {
                    slot.insert(declaration.checked_copy(bounds, storage).map_err(
                        BareSelectionFailure::stopped("bare-world-dependency-composite"),
                    )?);
                }
            }
            for declaration in world.types.object_types() {
                if objects
                    .get(&declaration.key())
                    .is_some_and(|held| held != declaration)
                {
                    return Err(fault("authenticated-object-declarations-agree"));
                }
                if let Entry::Vacant(slot) = objects.entry(declaration.key()) {
                    slot.insert(declaration.checked_copy(bounds, storage).map_err(
                        BareSelectionFailure::stopped("bare-world-dependency-object"),
                    )?);
                }
            }
        }
        let types = admit_world_types(
            composites.into_values().collect(), objects.into_values(), bounds, storage,
        )?
        .with_units(units);
        let ieee = fsl_semantics::value::DefinitionRole::IeeeProfile.identity();
        let world = BareWorld {
            owner: self.owner(),
            types: std::sync::Arc::new(types),
            source_enums: self
                .source_enums
                .as_ref()
                .ok_or_else(|| fault("joined-world-retains-enum-catalog"))?
                .clone(),
            ieee_profile: package
                .lock()
                .definition_selections
                .iter()
                .any(|selected| selected.identity.as_ref() == ieee),
        };
        match &self.call_model {
            Some(call) => world.with_model_object(
                call.checked_copy(bounds, storage)
                    .map_err(BareSelectionFailure::stopped("bare-world-call-model"))?,
                bounds,
                storage,
            ),
            None => Ok(world),
        }
    }
}

#[cfg(test)]
mod stack_safety {
    use super::holds_reference;
    use crate::term_scan::deep::{limits, on_small_stack, DEPTH};
    use filament_exact::{CardinalityBound, CollectionKind, CollectionType, ValueType};

    /// The recursive form this module replaced.
    fn recursive_reference(value_type: &ValueType) -> bool {
        match value_type {
            ValueType::Reference(_) => true,
            ValueType::Option(inner) => recursive_reference(inner),
            ValueType::Collection(collection) => recursive_reference(collection.element()),
            ValueType::Map(map) => recursive_reference(map.values()),
            _ => false,
        }
    }

    fn wrapped(depth: usize, innermost: ValueType) -> ValueType {
        let (bounds, storage) = limits();
        (0..depth).fold(innermost, |inner, level| match level % 2 {
            0 => ValueType::option(inner, &bounds, &storage).unwrap(),
            _ => ValueType::collection(
                CollectionType::new(
                    CollectionKind::Sequence,
                    inner,
                    CardinalityBound::new(0, 3).ok(),
                ),
                &bounds,
                &storage,
            )
            .unwrap(),
        })
    }

    #[test]
    fn holds_reference_matches_the_recursive_form() {
        for depth in 0..6 {
            for innermost in [ValueType::Boolean, ValueType::String] {
                let value = wrapped(depth, innermost);
                assert_eq!(holds_reference(&value), recursive_reference(&value));
                assert!(!holds_reference(&value));
            }
        }
    }

    /// A 100,000-deep option and collection nest is read on a 512 KiB stack.
    #[test]
    fn holds_reference_walks_a_deep_type_on_a_small_stack() {
        on_small_stack(|| {
            let value = wrapped(DEPTH, ValueType::Boolean);
            assert!(!holds_reference(&value));
        });
    }
}
