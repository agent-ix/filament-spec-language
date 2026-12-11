// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared source-enum catalog error records.

use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;
use filament_contract_model::{CheckedNodeId, SelectedModelEnumShapeRow, SelectedSourceEnumRow};
use filament_semantic_value::enumeration::EnumMemberIndex;

use crate::native_row::NativeRowError;

/// The authenticated row family at a catalog construction refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SourceEnumRowKind {
    /// An enum declared by an admitted source unit.
    Source,
}

/// A catalog failure, retaining the original native denial without allocation.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum SourceEnumCatalogError {
    /// The caller's original work or storage allowance refused a charge.
    #[error(transparent)]
    Native(#[from] NativeRowError),
    /// A paid physical reservation failed.
    #[error("enum catalog allocation failed")]
    Allocation,
    /// Joined rows did not satisfy a runtime enum invariant.
    #[error("invalid joined enum at {row_kind:?} row {index}")]
    InvalidJoinedInvariant {
        /// The row family.
        row_kind: SourceEnumRowKind,
        /// Position in that family's joined rows.
        index: usize,
    },
    /// Two retained members claimed the same variant identity.
    #[error("conflicting enum member at {row_kind:?} row {index}, case {case}")]
    ConflictingMember {
        /// The row family.
        row_kind: SourceEnumRowKind,
        /// Position in that family's joined rows.
        index: usize,
        /// Position in the row's canonical case list.
        case: usize,
    },
    /// Forms cannot name this generated or qualified source enum yet.
    #[error("source enum Forms scope is unsupported")]
    UnsupportedSourceScope(SourceEnumUnsupportedScope),
    /// An admitted lookup was attempted without its original permission.
    #[error("source enum lookup requires the original native work permission")]
    MissingNativePermission,
    /// No authenticated source or model enum supplies this identity.
    #[error("source enum identity witness is unavailable")]
    MissingIdentityWitness,
}

/// Immutable rows retained by the source enum catalog.
///
/// This carrier is public only so the reader crate can share it with the
/// base-owned refusal record. It is not re-exported by the `fsl-package`
/// facade.
#[doc(hidden)]
#[derive(Debug)]
pub struct SourceEnumCatalogData {
    /// Authenticated source enum rows.
    #[cfg(feature = "test-support")]
    pub sources: Vec<SelectedSourceEnumRow>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) sources: Vec<SelectedSourceEnumRow>,
    /// Authenticated model enum rows.
    #[cfg(feature = "test-support")]
    pub models: Vec<SelectedModelEnumShapeRow>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) models: Vec<SelectedModelEnumShapeRow>,
    /// Shared runtime member lookup index.
    #[cfg(feature = "test-support")]
    pub members: EnumMemberIndex,
    #[cfg(not(feature = "test-support"))]
    pub(crate) members: EnumMemberIndex,
}

/// Original unsupported source metadata retained without copying its payload.
#[derive(Clone, Debug)]
pub struct SourceEnumUnsupportedScope {
    catalog: Arc<SourceEnumCatalogData>,
    index: usize,
}

impl PartialEq for SourceEnumUnsupportedScope {
    fn eq(&self, other: &Self) -> bool {
        self.declaration() == other.declaration()
            && self.qualified_declaration() == other.qualified_declaration()
    }
}

impl Eq for SourceEnumUnsupportedScope {}

impl SourceEnumUnsupportedScope {
    /// The actual admitted declaration, never a reconstructed identity.
    pub fn declaration(&self) -> &CheckedNodeId {
        &self.row().declaration.structural_node
    }

    /// The actual qualified declaration retained by the native join.
    pub fn qualified_declaration(&self) -> &[Box<str>] {
        &self.row().declaration.qualified_declaration
    }

    /// Construct a refusal handle over the immutable catalog rows.
    ///
    /// This is public only for the package reader crate; the facade does not
    /// re-export it.
    #[doc(hidden)]
    pub fn from_catalog(catalog: Arc<SourceEnumCatalogData>, index: usize) -> Self {
        Self { catalog, index }
    }

    fn row(&self) -> &SelectedSourceEnumRow {
        &self.catalog.sources[self.index]
    }
}
