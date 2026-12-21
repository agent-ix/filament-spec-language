// SPDX-License-Identifier: AGPL-3.0-or-later
//! The package a [`super::Machine`] evaluates against (FR-533 "What the bare
//! view reads from the package").
//!
//! A checked package gives its scope and function table. A package read from
//! its bytes alone gives a [`fsl_package_read::BareWorld`]: the record
//! declarations the identity rows and nodes give, and nothing from a source
//! scope. The machine reads declarations only through this type.

use filament_checked::model::dispatch::DispatchOperation;
use filament_checked::model::scope::CheckedScopeView as Scope;
use filament_checked::node::RecordField;
use filament_checked::CheckedGraph;
use filament_exact::{EffectiveId, NodeKey};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::enumeration::EnumMemberIndex;
use fsl_package_read::BareWorld;
use ix_trace_rs::implements;

/// The declarations one body evaluates against.
#[derive(Clone, Copy)]
pub(crate) enum World<'a> {
    /// A checked package: its scope and function table.
    Checked {
        scope: &'a Scope,
        graph: &'a CheckedGraph,
        types: Option<&'a TypeEnvironment>,
    },
    /// A package read from its bytes alone.
    Bytes(&'a BareWorld),
    /// A package read from its bytes, evaluated against the model system's
    /// admitted type environment while retaining the package's enum metadata.
    BytesWithTypes {
        world: &'a BareWorld,
        types: &'a TypeEnvironment,
    },
}

impl<'a> World<'a> {
    /// The record, tuple and object-type declarations.
    #[implements("FR-940-AC-78")]
    pub(crate) fn types(self) -> &'a TypeEnvironment {
        match self {
            Self::Checked {
                types: Some(types), ..
            } => types,
            Self::Checked { scope, .. } => scope.types(),
            Self::Bytes(world) => world.types(),
            Self::BytesWithTypes { types, .. } => types,
        }
    }

    /// The position of `field` among the fields of the record `declaration`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the bounded declaration lookup.
    #[implements("FR-940-AC-78")]
    pub(crate) fn record_slot(
        self,
        declaration: NodeKey,
        field: &RecordField,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<usize>, filament_exact::Stop> {
        let types = match self {
            Self::Checked {
                scope, types: None, ..
            } => return Ok(scope.record_slot(&declaration, field)),
            Self::Bytes(world) => world.types(),
            Self::Checked {
                types: Some(types), ..
            }
            | Self::BytesWithTypes { types, .. } => types,
        };
        let Some(composite) = types.composite(&declaration, bounds, storage)? else {
            return Ok(None);
        };
        let CompositeShape::Record(fields) = composite.shape() else {
            return Ok(None);
        };
        Ok(fields
            .iter()
            .position(|candidate| candidate.name() == field.name()))
    }

    /// Whether the package selects the IEEE profile.
    pub(crate) fn has_ieee_profile(self) -> bool {
        match self {
            Self::Checked { scope, .. } => scope.has_ieee_profile(),
            Self::Bytes(world) | Self::BytesWithTypes { world, .. } => world.has_ieee_profile(),
        }
    }

    /// The checked enumeration members.
    pub(crate) fn enum_member_index(self) -> &'a EnumMemberIndex {
        match self {
            Self::Checked { scope, .. } => scope.enum_member_index(),
            Self::Bytes(world) | Self::BytesWithTypes { world, .. } => world.enum_members(),
        }
    }

    /// The function table of a checked package; a bytes-only package has
    /// none, its functions being nodes of the projection.
    pub(crate) fn graph(self) -> Option<&'a CheckedGraph> {
        match self {
            Self::Checked { graph, .. } => Some(graph),
            Self::Bytes(_) | Self::BytesWithTypes { .. } => None,
        }
    }

    /// The package's FR-151 dispatch operations; none for a bytes-only
    /// package, whose projection holds no dispatch.
    pub(crate) fn dispatch_operations(self) -> &'a [DispatchOperation] {
        match self {
            Self::Checked { scope, .. } => scope.dispatch_operations(),
            Self::Bytes(_) | Self::BytesWithTypes { .. } => &[],
        }
    }

    /// The declaration node of an object type.
    pub(crate) fn object_type_node(self, object_type: EffectiveId) -> Option<String> {
        match self {
            Self::Checked { graph, .. } => graph
                .object_type_key(&object_type)
                .map(|key| key.node.clone()),
            Self::Bytes(_) | Self::BytesWithTypes { .. } => None,
        }
    }

    /// The checked graph of the import exporting `callee`.
    pub(crate) fn imported(self, callee: &NodeKey) -> Option<&'a CheckedGraph> {
        match self {
            // Imported graph resolution remains source-backed checker metadata.
            Self::Checked { graph, .. } => graph.scope().imported_graph(callee),
            Self::Bytes(_) | Self::BytesWithTypes { .. } => None,
        }
    }
}
