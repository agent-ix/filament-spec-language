// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-740 "Source objects": the source packages of a checked package's
//! source-object identity rows.
//!
//! A `probabilistic` node names the object type and operation it declares on
//! (FR-569). S3 joins it to the source package it built from the unit's
//! source text; the bytes do not carry that package, so a reader rebuilds one
//! per declaring unit from the rows: [`BarePackage::source_model`].
//!
//! A row carries the type's name, supertypes, fields, identity fields and
//! populations, and for each operation its name, parameters and the FR-496
//! effect row joined by `(document, declaring, operation)`. The rebuilt
//! package holds the source facts the package route's probabilistic model
//! reads.

use filament_checked::model::domain_package::OperationEffect;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_contract_model::{
    CheckedFieldScope, CheckedFrameModification, CheckedNodeId, CheckedNodeOwner,
    CheckedOperationEffectOrigin, CheckedOperationEffectRow, CheckedScopedDeletion,
    CheckedSemanticNodeV2, SelectedSourceObjectMember,
};
use filament_exact::{EffectiveId, Integer, IntegerInterval, ValueType};
use filament_semantic_value::catalog::InternalFault;
#[cfg(test)]
use fsl_semantics::check::package_of_source_rows;
use fsl_semantics::check::{
    source_identity, source_type_node_key, SourceRowField, SourceRowObject, SourceRowOperation,
    SourceRowParameter,
};
use fsl_semantics::model::domain_package::{DomainPackage, ValueTypeRef};
use ix_trace_rs::implements;

use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::read::wire_graph;
use crate::reader_protocol_projection::preparation::native_type::{
    exact_with, NativeTypePreparation, NativeTypeProvision,
};
use crate::reader_protocol_projection::{declared_value_type, TypeError, TypeReader};
use crate::BarePackage;
use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};

mod funding;

/// A package's source-object rows do not describe a source model.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum SourceModelFault {
    /// A row's direct supertype is the node of no source-object row. The
    /// identity rows' own read joins every supertype to a row, so rows read
    /// from a package do not give this fault.
    #[error("the supertype of `{object}` is no source object type of the package")]
    UnknownSupertype {
        /// The row's type name.
        object: String,
        /// The row's node.
        node: CheckedNodeId,
    },
    /// A row's operation identity is not `<type>::<operation>`.
    #[error("the operation identity `{identity}` is not `<type>::<operation>`")]
    MalformedOperation {
        /// The operation identity the row states.
        identity: String,
        /// The row's node.
        node: CheckedNodeId,
    },
    /// The source-object operation has no matching FR-496 effect row.
    #[error("the source operation `{operation}` has no FR-496 effect row")]
    MissingOperationEffect {
        /// The source operation identity.
        operation: String,
        /// The declaring source-object row.
        node: CheckedNodeId,
    },
    /// More than one FR-496 effect row names the source-object operation.
    #[error("the source operation `{operation}` has multiple FR-496 effect rows")]
    DuplicateOperationEffect {
        /// The source operation identity.
        operation: String,
        /// The declaring source-object row.
        node: CheckedNodeId,
    },
    /// An admitted source-operation effect refers to a declaration the
    /// source-object rows cannot rebuild.
    #[error("the FR-496 effect of `{operation}` refers to an unread source declaration")]
    UnreadOperationEffectTarget {
        /// The source operation identity.
        operation: String,
        /// The declaring source-object row.
        node: CheckedNodeId,
    },
    /// An FR-496 row's origin or member identity disagrees with the operation
    /// selected by the source-object row.
    #[error("the FR-496 effect row for `{operation}` has a mismatched provenance")]
    MismatchedOperationEffect {
        /// The source operation identity.
        operation: String,
        /// The declaring source-object row.
        node: CheckedNodeId,
    },
    /// A row's node is owned by no source unit the package locks. The rows'
    /// own read joins each row to a node of the package, so rows read from a
    /// package do not give this fault.
    #[error("the source object `{object}` is owned by no locked source unit")]
    UnownedObject {
        /// The row's type name.
        object: String,
        /// The row's node.
        node: CheckedNodeId,
    },
    /// A `probabilistic` node names an operation one of whose parameter types
    /// the row does not let a reader rebuild.
    #[error("the type of parameter `{parameter}` of `{operation}` is not readable from its row")]
    UnreadParameter {
        /// The operation's source identity, `<type>::<operation>`.
        operation: String,
        /// The parameter's name.
        parameter: String,
        /// The row's node.
        node: CheckedNodeId,
    },
    /// A direct data field of a source-object row does not name a readable
    /// checked type node.
    #[error("the type of source-object field `{field}` is not readable from its row")]
    UnreadField {
        /// The field's admitted name.
        field: String,
        /// The declaring row's node.
        node: CheckedNodeId,
    },
    /// Reading a row's parameter types broke an invariant admission
    /// established. An admitted package does not give this fault.
    #[error("the parameter types of a source-object row are not readable from the package")]
    ParameterTypeFault {
        /// The row's node.
        node: CheckedNodeId,
        /// The broken invariant.
        fault: InternalFault,
    },
    /// Reading a direct source-object field type broke an invariant admission
    /// established. An admitted package does not give this fault.
    #[error("the type of a source-object field is not readable from the package")]
    FieldTypeFault {
        /// The declaring row's node.
        node: CheckedNodeId,
        /// The broken invariant.
        fault: InternalFault,
    },
    /// The caller's bounds, cancellation or storage owner stopped the read.
    #[error("the source-model read stopped: {0:?}")]
    Stopped(filament_exact::Stop),
}

impl SourceModelFault {
    /// The source-object row's node the fault is at; a stop is at no row.
    pub fn node(&self) -> Option<&CheckedNodeId> {
        Some(match self {
            Self::UnknownSupertype { node, .. }
            | Self::MalformedOperation { node, .. }
            | Self::UnownedObject { node, .. }
            | Self::MissingOperationEffect { node, .. }
            | Self::DuplicateOperationEffect { node, .. }
            | Self::UnreadOperationEffectTarget { node, .. }
            | Self::MismatchedOperationEffect { node, .. }
            | Self::UnreadParameter { node, .. }
            | Self::UnreadField { node, .. }
            | Self::ParameterTypeFault { node, .. } => node,
            Self::FieldTypeFault { node, .. } => node,
            Self::Stopped(_) => return None,
        })
    }

    /// The invalid-package cause for an absent or nonunique FR-496 source
    /// operation effect row, if this fault represents either join failure.
    pub const fn operation_effect_cause(&self) -> Option<&'static str> {
        match self {
            Self::MissingOperationEffect { .. } => Some("source-operation-effect-missing"),
            Self::DuplicateOperationEffect { .. } => Some("source-operation-effect-duplicate"),
            _ => None,
        }
    }
}

/// An operation parameter whose type a row spells in a form a reader does not
/// rebuild, so the operation is left out of the source package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnreadSourceParameter {
    /// The declaring object type's name.
    pub object: String,
    /// The declaring object type's node key, as a `probabilistic` node names it.
    pub declaring: filament_exact::NodeKey,
    /// The operation's name.
    pub operation: String,
    /// The parameter's name.
    pub parameter: String,
    /// The declaring row's node.
    pub node: CheckedNodeId,
}

/// The source packages a checked package's source-object rows describe.
#[derive(Clone, Debug, Default)]
pub struct SourceModel {
    /// One source package per declaring unit, in the order S3 builds them
    /// ([`source_identity`]).
    pub packages: Vec<DomainPackage>,
    /// The parameters of operations left out of those packages.
    #[cfg(feature = "test-support")]
    pub unread: Vec<UnreadSourceParameter>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) unread: Vec<UnreadSourceParameter>,
}

/// One original source unit's model availability, without replacing missing facts.
#[derive(Debug)]
pub struct SourceModelInput {
    /// The source model's original identity, assigned before partitioning.
    pub identity: String,
    /// The admitted object declarations belonging to this model.
    pub declarations: Vec<CheckedNodeId>,
    /// Its existing model records or the original typed read failure.
    pub input: Result<SourceModel, SourceModelFault>,
}

/// A shared source-input fault or the original preparation stop.
#[derive(Debug, thiserror::Error)]
pub enum SourceModelInputReadError {
    /// Shared source identity/type authority could not be read.
    #[error(transparent)]
    Source(#[from] SourceModelFault),
    /// The original native allowance, cancellation or codec stopped the pass.
    #[error(transparent)]
    Preparation(#[from] InputPreparationFailure),
}

impl From<filament_exact::Stop> for SourceModelInputReadError {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Preparation(stop.into())
    }
}

enum SourceReadFailure {
    Source(SourceModelFault),
    /// The native preparation stopped and retains its first failure.
    Preparation,
    /// The plain caller's bounds, cancellation or storage owner stopped.
    Stopped(filament_exact::Stop),
}

impl From<SourceModelFault> for SourceReadFailure {
    #[implements("FR-940-AC-77")]
    fn from(original: SourceModelFault) -> Self {
        Self::Source(original)
    }
}

type SourceReadResult<T> = Result<T, SourceReadFailure>;

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn ordinary<T>(result: SourceReadResult<T>) -> Result<T, SourceModelFault> {
    match result {
        Ok(value) => Ok(value),
        Err(SourceReadFailure::Source(original)) => Err(original),
        Err(SourceReadFailure::Stopped(stop)) => Err(SourceModelFault::Stopped(stop)),
        Err(SourceReadFailure::Preparation) => {
            unreachable!("the ordinary reader has no native preparation stop")
        }
    }
}

/// Where a read builds its kernel values: under the native preparation's
/// bounds and storage owner, or the plain caller's.
#[derive(Clone, Copy)]
enum Route<'a, 'input> {
    Native(&'a NativeTypePreparation<'input>),
    Plain(&'a filament_exact::Bounds, &'a filament_exact::StorageBudget),
}

impl<'a, 'input> Route<'a, 'input> {
    fn prepared(self) -> Option<&'a NativeTypePreparation<'input>> {
        match self {
            Self::Native(native) => Some(native),
            Self::Plain(..) => None,
        }
    }

    /// `construct`'s value under this route's bounds and storage owner.
    fn exact<T>(
        self,
        construct: impl FnOnce(
            &filament_exact::Bounds,
            &filament_exact::StorageBudget,
        ) -> Result<T, filament_exact::Stop>,
    ) -> SourceReadResult<T> {
        match self {
            Self::Native(native) => exact_with(native, construct)
                .map_err(|_| SourceReadFailure::Preparation),
            Self::Plain(bounds, storage) => {
                construct(bounds, storage).map_err(SourceReadFailure::Stopped)
            }
        }
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn input_work(native: Option<&NativeTypePreparation<'_>>, units: usize) -> SourceReadResult<()> {
    if let Some(native) = native {
        native.work(units).map_err(|_| SourceReadFailure::Preparation)?;
    }
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn input_room<T>(
    native: Option<&NativeTypePreparation<'_>>,
    values: &mut Vec<T>,
) -> SourceReadResult<()> {
    if let Some(native) = native {
        native
            .room(values)
            .map_err(|_| SourceReadFailure::Preparation)?;
    }
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn input_text(native: Option<&NativeTypePreparation<'_>>, value: &str) -> SourceReadResult<String> {
    match native {
        Some(native) => native.text(value).map_err(|_| SourceReadFailure::Preparation),
        None => Ok(value.to_owned()),
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn input_id(
    native: Option<&NativeTypePreparation<'_>>,
    value: &CheckedNodeId,
) -> SourceReadResult<CheckedNodeId> {
    match native {
        Some(native) => native
            .copy_id(value)
            .map_err(|_| SourceReadFailure::Preparation),
        None => Ok(value.clone()),
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn input_same(
    native: Option<&NativeTypePreparation<'_>>,
    left: &CheckedNodeId,
    right: &CheckedNodeId,
) -> SourceReadResult<bool> {
    match native {
        Some(native) => native
            .compare_ids(left, right)
            .map(|order| order.is_eq())
            .map_err(|_| SourceReadFailure::Preparation),
        None => Ok(left == right),
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn input_text_same(
    native: Option<&NativeTypePreparation<'_>>,
    left: &str,
    right: &str,
) -> SourceReadResult<bool> {
    // Native byte equality is an atomic primitive; pay its complete input
    // bound before the call and observe the original token on both sides.
    input_work(
        native,
        left.len().saturating_add(right.len()).saturating_add(1),
    )?;
    let same = left == right;
    input_work(native, 0)?;
    Ok(same)
}

/// The rows of one declaring unit, with the identity S3 gives its source
/// package.
pub(crate) struct UnitRows {
    pub(crate) identity: String,
    /// SourceOwner identity used as FR-496's `document` key.
    pub(crate) source_document: String,
    pub(crate) objects: Vec<SourceRowObject>,
    /// The position in the supply's source-object rows of each object, in
    /// `objects` order.
    pub(crate) rows: Vec<usize>,
    pub(crate) nodes: Vec<CheckedNodeId>,
}

impl BarePackage<'_> {
    /// The source objects the supply's identity rows describe, by name and
    /// direct supertypes, grouped by declaring unit in S3's order, each group
    /// under the identity S3 gives that unit's source package. Empty when the
    /// package declares none or holds no identity rows. No operation is read.
    pub(crate) fn source_units(&self) -> Result<Vec<UnitRows>, SourceModelFault> {
        ordinary(self.source_units_in(None))
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn source_units_in(
        &self,
        native: Option<&NativeTypePreparation<'_>>,
    ) -> SourceReadResult<Vec<UnitRows>> {
        input_work(native, 1)?;
        let Ok((supply, _)) = self.witness() else {
            return Ok(Vec::new());
        };
        let rows = supply.identities.source_objects();
        if rows.is_empty() {
            return Ok(Vec::new());
        }
        let package = self.package();
        let sources = &package.lock().sources;
        let mut by_unit: BTreeMap<usize, UnitRows> = BTreeMap::new();
        for (index, row) in rows.iter().enumerate() {
            input_work(native, 1)?;
            let unowned = || SourceModelFault::UnownedObject {
                object: row.source_identity.to_string(),
                node: row.structural_node.clone(),
            };
            let mut owner = None;
            for node in &package.resolved_graph().nodes {
                input_work(native, 1)?;
                if input_same(native, &node.node_id, &row.structural_node)? {
                    owner = node.owner.as_ref();
                    break;
                }
            }
            let Some(CheckedNodeOwner::Source {
                authority,
                identity,
            }) = owner
            else {
                return Err(unowned().into());
            };
            let mut position = None;
            for (at, source) in sources.iter().enumerate() {
                input_work(native, 1)?;
                if input_text_same(native, source.authority.as_ref(), authority.as_ref())?
                    && input_text_same(native, source.identity.as_ref(), identity.as_ref())?
                {
                    position = Some(at);
                    break;
                }
            }
            let position = position.ok_or_else(unowned)?;
            let mut supertypes = Vec::new();
            for supertype in &row.supertypes {
                input_work(native, 1)?;
                let mut name = None;
                for candidate in rows {
                    input_work(native, 1)?;
                    if input_same(native, &candidate.structural_node, supertype)? {
                        name = Some(candidate.source_identity.as_ref());
                        break;
                    }
                }
                let name = name.ok_or_else(|| SourceModelFault::UnknownSupertype {
                    object: row.source_identity.to_string(),
                    node: row.structural_node.clone(),
                })?;
                input_room(native, &mut supertypes)?;
                supertypes.push(input_text(native, name)?);
            }
            input_work(native, 1)?;
            if let std::collections::btree_map::Entry::Vacant(entry) = by_unit.entry(position) {
                let source_document = input_text(native, identity)?;
                if let Some(native) = native {
                    native
                        .storage(1, std::mem::size_of::<UnitRows>())
                        .map_err(|_| SourceReadFailure::Preparation)?;
                }
                entry.insert(UnitRows {
                    identity: String::new(),
                    source_document,
                    objects: Vec::new(),
                    rows: Vec::new(),
                    nodes: Vec::new(),
                });
            }
            let unit = by_unit
                .get_mut(&position)
                .expect("the original source unit was inserted");
            input_room(native, &mut unit.objects)?;
            unit.objects.push(SourceRowObject {
                name: input_text(native, &row.source_identity)?,
                abstract_type: row.is_abstract,
                supertypes,
                fields: Vec::new(),
                operations: Vec::new(),
            });
            input_room(native, &mut unit.rows)?;
            unit.rows.push(index);
            input_room(native, &mut unit.nodes)?;
            unit.nodes.push(input_id(native, &row.structural_node)?);
        }
        let mut units = Vec::new();
        for (position, mut unit) in by_unit.into_values().enumerate() {
            input_work(native, 1)?;
            // The original canonical source-unit constructor receives the
            // package spelling and a bounded native ordinal; no unit is renumbered.
            let bytes = package
                .name()
                .len()
                .saturating_add(8)
                .saturating_add(usize::BITS as usize);
            input_work(native, bytes)?;
            if let Some(native) = native {
                native
                    .storage(1, bytes)
                    .map_err(|_| SourceReadFailure::Preparation)?;
                native
                    .permit(bytes)
                    .map_err(|_| SourceReadFailure::Preparation)?;
            }
            unit.identity = source_identity(package.name(), position);
            input_room(native, &mut units)?;
            units.push(unit);
        }
        Ok(units)
    }

    /// The admitted source-object node to the effective type identity the
    /// source route builds for its declaring unit.
    ///
    /// # Errors
    /// A [`SourceModelFault`], [`SourceModelFault::Stopped`] carrying a stop
    /// of `bounds` or `storage`.
    pub(crate) fn source_object_effective_ids(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BTreeMap<CheckedNodeId, EffectiveId>, SourceModelFault> {
        let units = self.source_units()?;
        if self.witness().is_err() {
            return Ok(BTreeMap::new());
        }
        ordinary(source_object_ids_in(&units, Route::Plain(bounds, storage)))
    }

    /// The effective identities [`Self::source_object_effective_ids`] reads,
    /// under `native`. A stop `native` retains is the caller's to take first.
    pub(crate) fn prepared_source_object_ids(
        &self,
        native: &NativeTypePreparation<'_>,
    ) -> Result<BTreeMap<CheckedNodeId, EffectiveId>, crate::BareSelectionFailure> {
        const FORM: &str = "source-object-rows-have-declaring-unit-identities";
        self.source_units_in(Some(native))
            .and_then(|units| source_object_ids_in(&units, Route::Native(native)))
            .map_err(|failure| match failure {
                SourceReadFailure::Stopped(stop) => crate::BareSelectionFailure::stopped(FORM)(stop),
                SourceReadFailure::Source(_) | SourceReadFailure::Preparation => {
                    crate::bare_term::fault(FORM)
                }
            })
    }

    /// The object types of the source units as declarations of a type
    /// environment, keyed under the same source-unit identities as source
    /// evaluation.
    ///
    /// # Errors
    /// A [`SourceModelFault`], [`SourceModelFault::Stopped`] carrying a stop
    /// of `bounds` or `storage`.
    #[implements("FR-531-AC-64")]
    pub(crate) fn source_object_declarations(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Vec<filament_semantic_value::declaration::ObjectTypeDeclaration>, SourceModelFault>
    {
        let units = self.source_units()?;
        let Ok((supply, identities)) = self.witness() else {
            return Ok(Vec::new());
        };
        let Some(first) = units.iter().find_map(|unit| unit.nodes.first()) else {
            return Ok(Vec::new());
        };
        let package = self.package();
        let nodes: BTreeMap<&CheckedNodeId, &CheckedSemanticNodeV2> = package
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let graph = wire_graph(package, bounds, storage).map_err(|error| match error {
            fsl_package_base::wire_id::WireIdError::Stopped(stop) => SourceModelFault::Stopped(stop),
            _ => SourceModelFault::FieldTypeFault {
                node: first.clone(),
                fault: InternalFault::new("FR-390", "bare-package-has-structural-keys"),
            },
        })?;
        let object_ids = self.source_object_effective_ids(bounds, storage)?;
        let types = TypeReader::new(
            package,
            identities,
            Some(&nodes),
            &graph,
            self.exact_type_projections(),
            Some(&object_ids),
            None,
            None,
            None,
        )
        .with_exact(bounds, storage);
        let route = Route::Plain(bounds, storage);
        let rows = supply.identities.source_objects();
        let member_facts = supply.identities.source_object_member_facts();
        let mut declarations = Vec::new();
        for unit in units {
            for ((object, row_index), node) in unit.objects.iter().zip(&unit.rows).zip(&unit.nodes)
            {
                let fields = ordinary(direct_fields_in(
                    &types,
                    &unit.identity,
                    &object.name,
                    &rows[*row_index],
                    &member_facts[*row_index],
                    node,
                    route,
                ))?
                .into_iter()
                // Clock places are carried by the timed model rather than the
                // value type environment, as S3's declarations carry them.
                .filter_map(|(name, value_type, presence)| {
                    Some(filament_semantic_value::declaration::FieldDeclaration::new(
                        &name,
                        value_type?,
                        presence,
                    ))
                })
                .collect();
                let supertypes = object
                    .supertypes
                    .iter()
                    .map(|name| source_object_effective_id(&unit.identity, name, bounds, storage))
                    .collect::<Result<_, _>>()
                    .map_err(SourceModelFault::Stopped)?;
                declarations.push(
                    filament_semantic_value::declaration::ObjectTypeDeclaration::new(
                        source_object_effective_id(&unit.identity, &object.name, bounds, storage)
                            .map_err(SourceModelFault::Stopped)?,
                        object.name.clone(),
                        fields,
                    )
                    .with_supertypes(supertypes),
                );
            }
        }
        Ok(declarations)
    }

    /// FSL FR-740 "Source objects": the source packages the package's
    /// source-object identity rows describe, one per declaring unit under
    /// S3's identity for it, which the reader joins its `probabilistic` nodes
    /// to as S3 joins them to the packages it built.
    ///
    /// # Errors
    ///
    /// A [`SourceModelFault`] when the rows do not describe such packages,
    /// [`SourceModelFault::Stopped`] carrying a stop of `bounds` or `storage`.
    #[implements("FR-740-AC-6")]
    pub fn source_model(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<SourceModel, SourceModelFault> {
        let mut source = SourceModel::default();
        for input in self.source_model_inputs(bounds, storage)? {
            let model = input.input?;
            source.packages.extend(model.packages);
            source.unread.extend(model.unread);
        }
        Ok(source)
    }

    /// Read each original source model once, retaining independent typed failures.
    ///
    /// # Errors
    /// Returns the original fault when shared identity or type authority cannot
    /// be read; a model-local failure remains beside that model's declarations.
    #[implements("FR-940-AC-77")]
    pub(crate) fn source_model_inputs(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Vec<SourceModelInput>, SourceModelFault> {
        ordinary(self.source_model_inputs_in(Route::Plain(bounds, storage), None))
    }

    /// Construct the same carried source rows under the invocation's original
    /// bounds, cancellation handle and live storage owner.
    ///
    /// # Errors
    /// Shared fact faults and the original first preparation stop remain
    /// distinct; model-local fact faults stay beside their own unit.
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    #[cfg(feature = "test-support")]
    pub fn source_model_inputs_with_native_budget(
        &self,
        budget: &mut NativeJoinBudget,
        keys: Option<&fsl_package_base::wire_id::WireGraph>,
    ) -> Result<Vec<SourceModelInput>, SourceModelInputReadError> {
        self.source_model_inputs_native(budget, keys)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    #[cfg(not(feature = "test-support"))]
    pub(crate) fn source_model_inputs_with_native_budget(
        &self,
        budget: &mut NativeJoinBudget,
        keys: Option<&fsl_package_base::wire_id::WireGraph>,
    ) -> Result<Vec<SourceModelInput>, SourceModelInputReadError> {
        self.source_model_inputs_native(budget, keys)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn source_model_inputs_native(
        &self,
        budget: &mut NativeJoinBudget,
        keys: Option<&fsl_package_base::wire_id::WireGraph>,
    ) -> Result<Vec<SourceModelInput>, SourceModelInputReadError> {
        let native = NativeTypePreparation::new(InputPreparation::of(
            budget,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "source-model-input",
            },
        ));
        let result = self.source_model_inputs_in(Route::Native(&native), keys);
        if let Some(original) = native.take_failure() {
            return Err(SourceModelInputReadError::Preparation(original));
        }
        match result {
            Ok(inputs) => Ok(inputs),
            Err(SourceReadFailure::Source(original)) => Err(original.into()),
            Err(SourceReadFailure::Stopped(stop)) => Err(stop.into()),
            Err(SourceReadFailure::Preparation) => {
                unreachable!("a native unwind retains its first original stop")
            }
        }
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn source_model_inputs_in(
        &self,
        route: Route<'_, '_>,
        keys: Option<&fsl_package_base::wire_id::WireGraph>,
    ) -> SourceReadResult<Vec<SourceModelInput>> {
        let native = route.prepared();
        let units = self.source_units_in(native)?;
        input_work(native, 1)?;
        let Ok((supply, identities)) = self.witness() else {
            return Ok(Vec::new());
        };
        let rows = supply.identities.source_objects();
        let mut first = None;
        for unit in &units {
            input_work(native, 1)?;
            if let Some(node) = unit.nodes.first() {
                first = Some(node);
                break;
            }
        }
        let Some(first) = first else {
            return Ok(Vec::new());
        };
        let package = self.package();
        // The native reader uses the original graph's funded lookup rather
        // than constructing another unobserved derived node index.
        let nodes = native.is_none().then(|| {
            package
                .resolved_graph()
                .nodes
                .iter()
                .map(|node| (&node.node_id, node))
                .collect::<BTreeMap<_, _>>()
        });
        // The invocation's canonical graph also serves source types and
        // availability joins; standalone callers construct this owner once.
        let owned_graph;
        let graph = if let Some(keys) = keys {
            keys
        } else {
            owned_graph = match route {
                Route::Native(native) => native
                    .apply(|input| {
                        crate::wire_id::WireGraph::try_with_operand_rows_native(
                            package
                                .resolved_graph()
                                .nodes
                                .iter()
                                .map(|node| &node.node_id),
                            &package.resolved_graph().operand_rows,
                            input,
                        )
                        .map_err(InputPreparationFailure::Graph)
                    })
                    .map_err(|_| SourceReadFailure::Preparation)?,
                Route::Plain(bounds, storage) => {
                    wire_graph(package, bounds, storage).map_err(|error| match error {
                        fsl_package_base::wire_id::WireIdError::Stopped(stop) => {
                            SourceReadFailure::Stopped(stop)
                        }
                        _ => SourceModelFault::ParameterTypeFault {
                            node: first.clone(),
                            fault: InternalFault::new("FR-390", "bare-package-has-structural-keys"),
                        }
                        .into(),
                    })?
                }
            };
            &owned_graph
        };
        let object_ids = source_object_ids_in(&units, route)?;
        let types = TypeReader::new(
            package,
            identities,
            nodes.as_ref(),
            graph,
            self.exact_type_projections(),
            Some(&object_ids),
            None,
            None,
            native.map(|native| native as &dyn NativeTypeProvision),
        );
        let types = match route {
            Route::Native(_) => types,
            Route::Plain(bounds, storage) => types.with_exact(bounds, storage),
        };
        let source_type_keys = source_object_declaration_keys_in(&units, native)?;
        let member_facts = supply.identities.source_object_member_facts();
        let mut inputs = Vec::new();
        for mut unit in units {
            input_work(native, 1)?;
            let identity = input_text(native, &unit.identity)?;
            let mut declarations = Vec::new();
            for node in &unit.nodes {
                input_work(native, 1)?;
                input_room(native, &mut declarations)?;
                declarations.push(input_id(native, node)?);
            }
            let input = self.source_model_unit_in(
                &mut unit,
                rows,
                member_facts,
                &types,
                &source_type_keys,
                route,
            );
            let input = match input {
                Ok(model) => Ok(model),
                Err(SourceReadFailure::Source(original)) => Err(original),
                Err(stop) => return Err(stop),
            };
            input_room(native, &mut inputs)?;
            inputs.push(SourceModelInput {
                identity,
                declarations,
                input,
            });
        }
        Ok(inputs)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn source_model_unit_in(
        &self,
        unit: &mut UnitRows,
        rows: &[filament_contract_model::SelectedSourceObjectRow],
        member_facts: &[Vec<fsl_package_base::SourceObjectMemberFacts>],
        types: &TypeReader<'_>,
        source_type_keys: &BTreeMap<CheckedNodeId, DeclarationKey>,
        route: Route<'_, '_>,
    ) -> SourceReadResult<SourceModel> {
        let native = route.prepared();
        let mut model = SourceModel::default();
        for (object, &index) in unit.objects.iter_mut().zip(&unit.rows) {
            input_work(native, 1)?;
            let row = &rows[index];
            let node = &row.structural_node;
            let mut fields = Vec::new();
            for (name, value_type, presence) in direct_fields_in(
                types,
                &unit.identity,
                &object.name,
                row,
                &member_facts[index],
                node,
                route,
            )? {
                input_work(native, 1)?;
                input_room(native, &mut fields)?;
                let field = match value_type {
                    Some(value_type) => {
                        if let Some(native) = native {
                            native
                                .storage(1, std::mem::size_of::<ValueType>())
                                .map_err(|_| SourceReadFailure::Preparation)?;
                            native
                                .permit(std::mem::size_of::<ValueType>())
                                .map_err(|_| SourceReadFailure::Preparation)?;
                            native
                                .rows(|rows| {
                                    fsl_package_base::internal::native_row::value_type(
                                        rows,
                                        NativeJoinLocus {
                                            source: NativeJoinLocusSource::Package,
                                            form: "source-model-input",
                                        },
                                        &value_type,
                                    )
                                })
                                .map_err(|_| SourceReadFailure::Preparation)?;
                            native.work(0).map_err(|_| SourceReadFailure::Preparation)?;
                        }
                        route.exact(|bounds, storage| {
                            SourceRowField::declared(name, presence, &value_type, bounds, storage)
                        })?
                    }
                    None => SourceRowField::clock(name, presence),
                };
                fields.push(field);
            }
            object.fields = fields;
            for operation in &row.operations {
                input_work(native, 1)?;
                input_work(native, operation.identity.len())?;
                let name = operation
                    .identity
                    .split_once("::")
                    .map(|(_, name)| name)
                    .ok_or_else(|| SourceModelFault::MalformedOperation {
                        identity: operation.identity.to_string(),
                        node: node.clone(),
                    })?;
                let mut parameters = Vec::new();
                let mut readable = true;
                for parameter in &operation.parameters {
                    input_work(native, 1)?;
                    let mut clock = false;
                    for candidate in &operation.clock_parameters {
                        input_work(native, 1)?;
                        if input_text_same(native, candidate, &parameter.name)? {
                            clock = true;
                            break;
                        }
                    }
                    let read = row_parameter_in(types, parameter, clock, node, route)?;
                    match read {
                        Some(read) => {
                            input_room(native, &mut parameters)?;
                            parameters.push(read);
                        }
                        None => {
                            readable = false;
                            input_room(native, &mut model.unread)?;
                            input_work(
                                native,
                                self.package()
                                    .name()
                                    .len()
                                    .saturating_add(object.name.len())
                                    .saturating_add(8),
                            )?;
                            let declaring = route
                                .exact(|bounds, storage| {
                                    source_type_node_key(
                                        self.package().name(),
                                        &object.name,
                                        bounds,
                                        storage,
                                    )
                                })?
                                .ok_or_else(|| SourceModelFault::UnownedObject {
                                    object: object.name.clone(),
                                    node: node.clone(),
                                })?;
                            model.unread.push(UnreadSourceParameter {
                                object: input_text(native, &object.name)?,
                                declaring,
                                operation: input_text(native, name)?,
                                parameter: input_text(native, &parameter.name)?,
                                node: input_id(native, node)?,
                            });
                        }
                    }
                }
                if readable {
                    let effect = source_operation_effect_in(
                        self.package().operation_effect_rows(),
                        &unit.source_document,
                        node,
                        &operation.identity,
                        name,
                        source_type_keys,
                        native,
                    )?;
                    input_room(native, &mut object.operations)?;
                    object.operations.push(SourceRowOperation {
                        name: input_text(native, name)?,
                        parameters,
                        effect,
                    });
                }
            }
        }
        input_room(native, &mut model.packages)?;
        let package = fsl_semantics::source::package_of_source_rows_with_funding(
            &unit.identity,
            &unit.objects,
            &mut funding::Funding(native),
        )?;
        model.packages.push(package);
        Ok(model)
    }
}

/// The fields a source-object row's type declares itself, in row order:
/// each field's name, checked type and presence. A clock entry has no Exact
/// value type and is given as `None`. The effective row also carries
/// inherited members; an original identity equal to this object's canonical
/// direct field key is the producer's ownership fact.
#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn direct_fields_in(
    types: &TypeReader<'_>,
    unit: &str,
    object: &str,
    row: &filament_contract_model::SelectedSourceObjectRow,
    facts: &[fsl_package_base::SourceObjectMemberFacts],
    node: &CheckedNodeId,
    route: Route<'_, '_>,
) -> SourceReadResult<Vec<(String, Option<ValueType>, filament_exact::Presence)>> {
    use fsl_semantics::source::SourceRowFunding as _;
    let native = route.prepared();
    let mut fields = Vec::new();
    for (member, fact) in row.members.iter().zip(facts) {
        input_work(native, 1)?;
        let (original_member_identity, _, presence, exact_type) =
            fsl_package_base::internal::source_object_member_facts(fact);
        funding::Funding(native).text(&["ix://", unit, "/", object, "/", &member.name])?;
        let direct_identity = format!("ix://{unit}/{object}/{}", member.name);
        if !input_text_same(native, original_member_identity, &direct_identity)? {
            continue;
        }
        input_room(native, &mut fields)?;
        let Some(exact_type) = exact_type else {
            fields.push((input_text(native, &member.name)?, None, presence));
            continue;
        };
        let Some(type_node) = member.type_node.as_ref() else {
            return Err(SourceModelFault::UnreadField {
                field: member.name.to_string(),
                node: node.clone(),
            }
            .into());
        };
        let checked_type = match declared_value_type(types, type_node) {
            Ok(value) => value,
            Err(TypeError::Preparation) => return Err(SourceReadFailure::Preparation),
            Err(TypeError::Stopped(stop)) => return Err(SourceReadFailure::Stopped(stop)),
            Err(TypeError::Unsupported) => {
                return Err(SourceModelFault::UnreadField {
                    field: member.name.to_string(),
                    node: node.clone(),
                }
                .into())
            }
            Err(TypeError::Fault(fault)) => {
                return Err(SourceModelFault::FieldTypeFault {
                    node: node.clone(),
                    fault,
                }
                .into())
            }
        };
        let agrees = match native {
            Some(native) => native
                .equal_types(&checked_type, exact_type)
                .map_err(|_| SourceReadFailure::Preparation)?,
            None => &checked_type == exact_type,
        };
        if !agrees {
            return Err(SourceModelFault::FieldTypeFault {
                node: node.clone(),
                fault: InternalFault::new("FR-531", "source-object-member-exact-type-agrees"),
            }
            .into());
        }
        let value = match native {
            Some(native) => native
                .copy_type(exact_type)
                .map_err(|_| SourceReadFailure::Preparation)?,
            None => route.exact(|bounds, storage| exact_type.checked_copy(bounds, storage))?,
        };
        fields.push((input_text(native, &member.name)?, Some(value), presence));
    }
    Ok(fields)
}

/// The original source-unit identities are fixed before any availability split.
#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn source_object_ids_in(
    units: &[UnitRows],
    route: Route<'_, '_>,
) -> SourceReadResult<BTreeMap<CheckedNodeId, EffectiveId>> {
    use fsl_semantics::source::SourceRowFunding as _;
    let native = route.prepared();
    let mut identities = BTreeMap::new();
    for unit in units {
        input_work(native, 1)?;
        for (object, node) in unit.objects.iter().zip(&unit.nodes) {
            input_work(native, 1)?;
            funding::Funding(native).key(&unit.identity, &[&object.name])?;
            if let Some(native) = native {
                native
                    .storage(1, std::mem::size_of::<EffectiveId>())
                    .map_err(|_| SourceReadFailure::Preparation)?;
            }
            let identity = route.exact(|bounds, storage| {
                source_object_effective_id(&unit.identity, &object.name, bounds, storage)
            })?;
            identities.insert(input_id(native, node)?, identity);
        }
    }
    Ok(identities)
}

/// The source declarations effect frames name, using their original unit keys.
#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn source_object_declaration_keys_in(
    units: &[UnitRows],
    native: Option<&NativeTypePreparation<'_>>,
) -> SourceReadResult<BTreeMap<CheckedNodeId, DeclarationKey>> {
    use fsl_semantics::source::SourceRowFunding as _;
    let mut keys = BTreeMap::new();
    for unit in units {
        input_work(native, 1)?;
        for (object, node) in unit.objects.iter().zip(&unit.nodes) {
            input_work(native, 1)?;
            funding::Funding(native).key(&unit.identity, &[&object.name])?;
            if let Some(native) = native {
                native
                    .storage(1, std::mem::size_of::<DeclarationKey>())
                    .map_err(|_| SourceReadFailure::Preparation)?;
            }
            keys.insert(
                input_id(native, node)?,
                DeclarationKey {
                    package: unit.identity.clone(),
                    node: format!("ix://{}/{}", unit.identity, object.name),
                },
            );
        }
    }
    Ok(keys)
}

/// Read the unique FR-496 row for a source operation and rebuild its checked
/// effect using the same declaration keys as the source model.
#[implements("FR-940-AC-39")]
#[cfg(test)]
fn source_operation_effect(
    rows: Option<&[CheckedOperationEffectRow]>,
    document: &str,
    declaring: &CheckedNodeId,
    source_identity: &str,
    operation: &str,
    source_types: &BTreeMap<CheckedNodeId, DeclarationKey>,
) -> Result<OperationEffect, SourceModelFault> {
    ordinary(source_operation_effect_in(
        rows,
        document,
        declaring,
        source_identity,
        operation,
        source_types,
        None,
    ))
}

#[implements("FR-940-AC-39", "FR-940-AC-67", "FR-940-AC-77")]
fn source_operation_effect_in(
    rows: Option<&[CheckedOperationEffectRow]>,
    document: &str,
    declaring: &CheckedNodeId,
    source_identity: &str,
    operation: &str,
    source_types: &BTreeMap<CheckedNodeId, DeclarationKey>,
    native: Option<&NativeTypePreparation<'_>>,
) -> SourceReadResult<OperationEffect> {
    use fsl_semantics::source::SourceRowFunding as _;
    input_work(native, 1)?;

    let mut selected = None;
    for row in rows.into_iter().flatten() {
        input_work(native, 1)?;
        if input_text_same(native, &row.document, document)?
            && input_same(native, &row.declaring, declaring)?
            && input_text_same(native, &row.operation, operation)?
        {
            if selected.is_some() {
                return Err(SourceModelFault::DuplicateOperationEffect {
                    operation: input_text(native, source_identity)?,
                    node: input_id(native, declaring)?,
                }
                .into());
            }
            selected = Some(row);
        }
    }
    let Some(row) = selected else {
        return Err(SourceModelFault::MissingOperationEffect {
            operation: input_text(native, source_identity)?,
            node: input_id(native, declaring)?,
        }
        .into());
    };
    input_work(native, 1)?;
    if row.provenance.origin != CheckedOperationEffectOrigin::SourceDeclarationOperationFrame
        || !input_text_same(native, &row.provenance.member, source_identity)?
    {
        return Err(SourceModelFault::MismatchedOperationEffect {
            operation: input_text(native, source_identity)?,
            node: input_id(native, declaring)?,
        }
        .into());
    }
    let unread = || -> SourceReadResult<SourceModelFault> {
        Ok(SourceModelFault::UnreadOperationEffectTarget {
            operation: input_text(native, source_identity)?,
            node: input_id(native, declaring)?,
        })
    };
    let type_key = |node: &CheckedNodeId| -> SourceReadResult<DeclarationKey> {
        for (candidate, key) in source_types {
            input_work(native, 1)?;
            if input_same(native, candidate, node)? {
                funding::Funding(native).text(&[&key.package])?;
                funding::Funding(native).text(&[&key.node])?;
                return Ok(key.clone());
            }
        }
        Err(unread()?.into())
    };
    let field_key = |node: &CheckedNodeId, field: &str| -> SourceReadResult<DeclarationKey> {
        let owner = type_key(node)?;
        funding::Funding(native).text(&[&owner.node, "/", field])?;
        Ok(DeclarationKey {
            package: owner.package,
            node: format!("{}/{}", owner.node, field),
        })
    };
    let mut effect = OperationEffect::default();
    for modification in &row.effect.modifies {
        input_work(native, 1)?;
        match modification {
            CheckedFrameModification::Field {
                declaration,
                name,
                scope,
            } => {
                let field = field_key(declaration, name)?;
                match scope {
                    CheckedFieldScope::Receiver => {
                        input_room(native, &mut effect.receiver_modifies)?;
                        effect.receiver_modifies.push(field);
                    }
                    CheckedFieldScope::EveryObject => {
                        input_room(native, &mut effect.modifies)?;
                        effect.modifies.push(field);
                    }
                }
            }
            CheckedFrameModification::Relationship { .. } => return Err(unread()?.into()),
        }
    }
    for created in &row.effect.creates {
        input_work(native, 1)?;
        input_room(native, &mut effect.creates)?;
        effect.creates.push(type_key(created)?);
    }
    for deleted in &row.effect.deletes {
        input_work(native, 1)?;
        input_room(native, &mut effect.deletes)?;
        effect.deletes.push(type_key(deleted)?);
    }
    for deletion in &row.effect.deletes_scoped {
        input_work(native, 1)?;
        match deletion {
            CheckedScopedDeletion::Receiver => effect.deletes_receiver = true,
            CheckedScopedDeletion::Parameter { name } => {
                input_room(native, &mut effect.deletes_arguments)?;
                effect.deletes_arguments.push(input_text(native, name)?);
            }
        }
    }
    Ok(effect)
}

/// The parameter a row's member entry states: a data entry's type is the one
/// its type node declares, any other entry is a `Clock` parameter or renders
/// its type. `None` for a type a reader does not rebuild.
///
/// # Errors
///
/// A named fault when the type node breaks an invariant admission established.
#[implements("FR-740-AC-6")]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn row_parameter_in(
    types: &TypeReader<'_>,
    parameter: &SelectedSourceObjectMember,
    clock: bool,
    owner: &CheckedNodeId,
    route: Route<'_, '_>,
) -> SourceReadResult<Option<SourceRowParameter>> {
    let native = route.prepared();
    input_work(native, 1)?;
    if let Some(node) = &parameter.type_node {
        let declared = match declared_value_type(types, node) {
            Ok(declared) => declared,
            Err(TypeError::Preparation) => return Err(SourceReadFailure::Preparation),
            Err(TypeError::Stopped(stop)) => return Err(SourceReadFailure::Stopped(stop)),
            Err(TypeError::Unsupported) => return Ok(None),
            Err(TypeError::Fault(fault)) => {
                return Err(SourceModelFault::ParameterTypeFault {
                    node: owner.clone(),
                    fault,
                }
                .into())
            }
        };
        if let Some(native) = native {
            native
                .storage(1, std::mem::size_of::<ValueType>())
                .map_err(|_| SourceReadFailure::Preparation)?;
            native
                .permit(std::mem::size_of::<ValueType>())
                .map_err(|_| SourceReadFailure::Preparation)?;
            native
                .rows(|rows| {
                    fsl_package_base::internal::native_row::value_type(
                        rows,
                        NativeJoinLocus {
                            source: NativeJoinLocusSource::Package,
                            form: "source-model-input",
                        },
                        &declared,
                    )
                })
                .map_err(|_| SourceReadFailure::Preparation)?;
            native.work(0).map_err(|_| SourceReadFailure::Preparation)?;
        }
        let name = input_text(native, &parameter.name)?;
        return route
            .exact(|bounds, storage| {
                SourceRowParameter::declared(name, parameter.optional, &declared, bounds, storage)
            })
            .map(Some);
    }
    let value_type = if clock {
        Some(ValueTypeRef::Clock)
    } else {
        match parameter.member_type.as_deref() {
            None => None,
            Some(rendering) => {
                match rendered_scalar(rendering, &parameter.collections, route)? {
                    // The admitted box reserves its allocation under the
                    // route's storage owner.
                    Some(value) => Some(ValueTypeRef::Resolved(route.exact(|bounds, storage| {
                        filament_exact::StorageBox::admitted(value, bounds, storage)
                    })?)),
                    None => None,
                }
            }
        }
    };
    input_work(native, parameter.collections.len())?;
    let multiplicity = multiplicity_of(&parameter.collections);
    match value_type.zip(multiplicity) {
        Some((value_type, multiplicity)) => Ok(Some(SourceRowParameter {
            name: input_text(native, &parameter.name)?,
            optional: parameter.optional,
            multiplicity,
            value_type,
        })),
        None => Ok(None),
    }
}

/// The original checked declaration identity of a source object admitted by
/// its source-object row. The synthetic `source/<package>` identity used for
/// rebuilding the source model is a separate intake identity.
pub(crate) fn source_object_effective_id(
    source_identity: &str,
    name: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<EffectiveId, filament_exact::Stop> {
    let original = filament_checked::key::DeclarationKey {
        package: source_identity.to_owned(),
        node: format!("ix://{source_identity}/{name}"),
    };
    fsl_semantics::model::key::effective_id_of(None, &original, bounds, storage)
}

/// The value type a source operation's parameter row renders, for the types
/// a reader rebuilds from a rendering: `Boolean`, `Integer`, `Int[lower,
/// upper]`, `Text[min, max; profile]`, `Decimal[lower, upper; min scale, max
/// scale; rounding]` and the unparameterized native types. The rendering is
/// that of the whole parameter type (FR-531, FR-789): a parameter with one
/// collection layer is wrapped in the layer's kind (`Set<Int[1, 3]>`), which
/// this unwraps to the element type. `None` for any other rendering, which
/// the row does not let a reader rebuild.
#[ix_trace_rs::string_edge]
#[implements("FR-740-AC-6", "FR-940-AC-67", "FR-940-AC-77")]
fn rendered_scalar(
    rendering: &str,
    layers: &[filament_contract_model::SelectedClockCollectionLayer],
    route: Route<'_, '_>,
) -> SourceReadResult<Option<ValueType>> {
    let parts = RenderedParts {
        route,
        failure: std::cell::Cell::new(None),
    };
    let value = rendered_scalar_parts(rendering, layers, &parts);
    match parts.failure.into_inner() {
        Some(failure) => Err(failure),
        None => Ok(value),
    }
}

/// The bounded steps of reading a rendering: each gives `None` either for a
/// part that is no such value or after recording the route's stop.
struct RenderedParts<'a, 'input> {
    route: Route<'a, 'input>,
    failure: std::cell::Cell<Option<SourceReadFailure>>,
}

impl RenderedParts<'_, '_> {
    fn stopped<T>(&self, result: SourceReadResult<Option<T>>) -> Option<T> {
        result.unwrap_or_else(|failure| {
            self.failure.set(Some(failure));
            None
        })
    }

    fn step(&self, units: usize) -> Option<()> {
        self.stopped(input_work(self.route.prepared(), units).map(Some))
    }

    fn integer(&self, text: &str) -> Option<Integer> {
        self.stopped(match self.route {
            Route::Native(native) => native
                .parse_integer(text)
                .map_err(|_| SourceReadFailure::Preparation),
            Route::Plain(..) => self
                .route
                .exact(|bounds, storage| crate::exact::integer(text, bounds, storage)),
        })
    }

    fn interval(&self, lower: Integer, upper: Integer) -> Option<IntegerInterval> {
        self.stopped(
            self.route
                .exact(|bounds, storage| crate::exact::interval(lower, upper, bounds, storage)),
        )
    }

    fn decimal(
        &self,
        (lower, upper): (Integer, Integer),
        (min_scale, max_scale): (u64, u64),
        rounding: filament_exact::RoundingMode,
    ) -> Option<filament_exact::DecimalType> {
        self.stopped(self.route.exact(|bounds, storage| {
            filament_exact::DecimalType::from_bounds(
                lower, upper, min_scale, max_scale, rounding, bounds, storage,
            )
            .map(Result::ok)
        }))
    }
}

#[implements("FR-740-AC-6", "FR-940-AC-67", "FR-940-AC-77")]
fn scalar_bounds(text: &str) -> Option<(&str, &str, Option<&str>)> {
    let inner = text.strip_suffix(']')?;
    let (first, rest) = inner.split_once(", ")?;
    match rest.split_once("; ") {
        Some((second, tail)) => Some((first, second, Some(tail))),
        None => Some((first, rest, None)),
    }
}

#[implements("FR-740-AC-6", "FR-940-AC-67", "FR-940-AC-77")]
fn rendered_scalar_parts(
    rendering: &str,
    layers: &[filament_contract_model::SelectedClockCollectionLayer],
    parts: &RenderedParts<'_, '_>,
) -> Option<ValueType> {
    use filament_exact::{RoundingMode, TextProfile, TextType};
    parts.step(rendering.len())?;
    let rendering = rendering.strip_prefix("resolved:")?;
    let rendering = match layers {
        [] => rendering,
        [layer] => {
            parts.step(layer.kind.len())?;
            rendering
                .strip_prefix(collection_wrapper(&layer.kind)?)?
                .strip_prefix('<')?
                .strip_suffix('>')?
        }
        _ => return None,
    };
    match rendering {
        "Boolean" => Some(ValueType::Boolean),
        "Integer" => Some(ValueType::Integer),
        "String" => Some(ValueType::String),
        "UUID" => Some(ValueType::Uuid),
        "Timestamp" => Some(ValueType::Timestamp),
        "Bytes" => Some(ValueType::Bytes),
        "JsonObject" => Some(ValueType::JsonObject),
        other => {
            if let Some(rest) = other.strip_prefix("Int[") {
                parts.step(rest.len())?;
                let (lower, upper, tail) = scalar_bounds(rest)?;
                tail.is_none().then_some(())?;
                let lower = parts.integer(lower)?;
                let upper = parts.integer(upper)?;
                parts.step(
                    usize::try_from(lower.magnitude_bits().div_ceil(32))
                        .ok()?
                        .checked_add(usize::try_from(upper.magnitude_bits().div_ceil(32)).ok()?)?,
                )?;
                parts.interval(lower, upper).map(ValueType::Int)
            } else if let Some(rest) = other.strip_prefix("Text[") {
                parts.step(rest.len())?;
                let (min, max, profile) = scalar_bounds(rest)?;
                let profile = profile?;
                parts.step(profile.len())?;
                let profile = match profile {
                    "nfc" => TextProfile::Nfc,
                    "nfd" => TextProfile::Nfd,
                    "nfkc" => TextProfile::Nfkc,
                    "nfkd" => TextProfile::Nfkd,
                    "unicode-scalars" => TextProfile::UnicodeScalars,
                    "binary-utf8" => TextProfile::BinaryUtf8,
                    _ => return None,
                };
                parts.step(min.len().checked_add(max.len())?)?;
                TextType::new(min.parse().ok()?, max.parse().ok()?, profile)
                    .ok()
                    .map(ValueType::Text)
            } else if let Some(rest) = other.strip_prefix("Decimal[") {
                parts.step(rest.len())?;
                let (lower, upper, tail) = scalar_bounds(rest)?;
                let tail = tail?;
                parts.step(tail.len())?;
                let (scales, rounding) = tail.split_once("; ")?;
                parts.step(scales.len())?;
                let (min_scale, max_scale) = scales.split_once(", ")?;
                let lower = parts.integer(lower)?;
                let upper = parts.integer(upper)?;
                parts.step(
                    usize::try_from(lower.magnitude_bits().div_ceil(32))
                        .ok()?
                        .checked_add(usize::try_from(upper.magnitude_bits().div_ceil(32)).ok()?)?,
                )?;
                parts.step(
                    min_scale
                        .len()
                        .checked_add(max_scale.len())?
                        .checked_add(rounding.len())?,
                )?;
                parts
                    .decimal(
                        (lower, upper),
                        (min_scale.parse().ok()?, max_scale.parse().ok()?),
                        RoundingMode::from_code(rounding)?,
                    )
                    .map(ValueType::Decimal)
            } else {
                None
            }
        }
    }
}

impl SourceModel {
    /// The first parameter left out of the source packages whose operation a
    /// `probabilistic` node of `nodes` names: such a node cannot be rebuilt.
    pub fn unread_named(
        &self,
        nodes: &fsl_semantics::check::PackageProbabilistic,
    ) -> Option<&UnreadSourceParameter> {
        self.unread.iter().find(|unread| {
            let names = |declaring: &filament_exact::NodeKey, operation: &str| {
                *declaring == unread.declaring && operation == unread.operation
            };
            nodes
                .random_parameters
                .iter()
                .any(|read| names(&read.declaring, &read.operation))
                || nodes
                    .delays
                    .iter()
                    .any(|read| names(&read.declaring, &read.operation))
                || nodes
                    .rewards
                    .iter()
                    .any(|read| names(&read.declaring, &read.operation))
                || nodes.workloads.iter().any(|read| {
                    read.weights
                        .iter()
                        .any(|weight| names(&weight.declaring, &weight.operation))
                })
        })
    }
}

/// The FR-789 wrapper a collection layer of `kind` renders as.
#[ix_trace_rs::string_edge]
#[doc(hidden)]
pub fn collection_wrapper(kind: &str) -> Option<&'static str> {
    match kind {
        "sequence" => Some("Sequence"),
        "set" => Some("Set"),
        "ordered_set" => Some("OrderedSet"),
        "bag" => Some("Bag"),
        _ => None,
    }
}

/// The multiplicity a parameter row's collection layers spell: one value for
/// no layer, the layer's kind and bounds for one, and `None` for the nested
/// collections and kinds a reader does not rebuild.
#[ix_trace_rs::string_edge]
fn multiplicity_of(
    layers: &[filament_contract_model::SelectedClockCollectionLayer],
) -> Option<fsl_semantics::model::domain_package::Multiplicity> {
    use fsl_semantics::model::domain_package::Multiplicity;
    let layer = match layers {
        [] => {
            return Some(Multiplicity {
                lower: 1,
                upper: Some(1),
                ordered: false,
                unique: true,
            });
        }
        [layer] => layer,
        _ => return None,
    };
    let (ordered, unique) = match &*layer.kind {
        "sequence" => (true, false),
        "set" => (false, true),
        "ordered_set" => (true, true),
        "bag" => (false, false),
        _ => return None,
    };
    let upper = match &*layer.maximum {
        "unbounded" => None,
        maximum => Some(maximum.parse::<u64>().ok()?),
    };
    Some(Multiplicity {
        lower: layer.minimum.parse().ok()?,
        upper,
        ordered,
        unique,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_contract_model::{CheckedOperationEffect, CheckedOperationEffectProvenance};

    fn declaring() -> CheckedNodeId {
        CheckedNodeId {
            package: "pkg".into(),
            path: vec![filament_contract_model::CheckedNodePathSegment::Name(
                "Call".into(),
            )],
            ordinal: 0,
        }
    }

    fn effect_row() -> CheckedOperationEffectRow {
        CheckedOperationEffectRow {
            document: "source-unit".into(),
            declaring: declaring(),
            operation: "send".into(),
            effect: CheckedOperationEffect {
                modifies: vec![CheckedFrameModification::Field {
                    declaration: declaring(),
                    name: "n".into(),
                    scope: CheckedFieldScope::Receiver,
                }],
                creates: Vec::new(),
                deletes: Vec::new(),
                deletes_scoped: Vec::new(),
            },
            provenance: CheckedOperationEffectProvenance {
                origin: CheckedOperationEffectOrigin::SourceDeclarationOperationFrame,
                member: "Call::send".into(),
            },
        }
    }

    #[test]
    fn source_operation_effect_join_names_missing_and_duplicate_rows() {
        let node = declaring();
        let missing = source_operation_effect(
            None,
            "source-unit",
            &node,
            "Call::send",
            "send",
            &BTreeMap::new(),
        )
        .expect_err("a missing operation effect is refused");
        assert!(matches!(
            missing,
            SourceModelFault::MissingOperationEffect { .. }
        ));
        assert_eq!(
            missing.operation_effect_cause(),
            Some("source-operation-effect-missing")
        );

        let rows = [effect_row(), effect_row()];
        let duplicate = source_operation_effect(
            Some(&rows),
            "source-unit",
            &node,
            "Call::send",
            "send",
            &BTreeMap::new(),
        )
        .expect_err("duplicate operation effects are refused");
        assert!(matches!(
            duplicate,
            SourceModelFault::DuplicateOperationEffect { .. }
        ));
        assert_eq!(
            duplicate.operation_effect_cause(),
            Some("source-operation-effect-duplicate")
        );
    }

    #[test]
    fn source_operation_effect_join_preserves_receiver_field_frames() {
        let node = declaring();
        let rows = [effect_row()];
        let types = BTreeMap::from([(
            node.clone(),
            DeclarationKey {
                package: "source/pkg".into(),
                node: "ix://source/pkg/Call".into(),
            },
        )]);
        let effect = source_operation_effect(
            Some(&rows),
            "source-unit",
            &node,
            "Call::send",
            "send",
            &types,
        )
        .expect("the unique FR-496 effect row rebuilds");
        assert_eq!(
            effect.receiver_modifies,
            [DeclarationKey {
                package: "source/pkg".into(),
                node: "ix://source/pkg/Call/n".into(),
            }]
        );
        assert!(effect.modifies.is_empty());

        let source_package = package_of_source_rows(
            "source/pkg",
            &[SourceRowObject {
                name: "Call".into(),
                abstract_type: false,
                supertypes: Vec::new(),
                fields: Vec::new(),
                operations: vec![SourceRowOperation {
                    name: "send".into(),
                    parameters: Vec::new(),
                    effect: effect.clone(),
                }],
            }],
        );
        let operation = source_package
            .records
            .iter()
            .find_map(|record| match record {
                fsl_semantics::model::domain_package::DomainPackageRecord::OperationMember(
                    operation,
                ) => Some(operation),
                _ => None,
            })
            .expect("the source operation is in the normal package operation table");
        assert_eq!(operation.effect, effect);
    }
}
