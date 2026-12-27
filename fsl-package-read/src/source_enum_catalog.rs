// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531: immutable runtime enums retained from the package's bounded joins.

use std::sync::Arc;

use filament_contract_model::{
    CheckedNodeId, NativeJoinLocus, NativeJoinLocusSource, SelectedExactIdentities,
    SelectedModelEnumShapeRow,
};
use filament_exact::{EnumShape, NodeKey, NodeKeyView, NodePathIter, PathSegmentView, VariantId};
use filament_semantic_value::enumeration::{EnumDeclaration, EnumMemberIndex};
use ix_trace_rs::implements;

use crate::native_row::{self, NativeLedger, NativeRowFunding};
use fsl_package_base::{SourceEnumCatalogData, SourceEnumCatalogError, SourceEnumUnsupportedScope};

/// A declaration classification whose metadata borrows the paid catalog.
#[derive(Clone, Copy, Debug)]
pub enum EnumScope<'a> {
    /// An ordinary authored enum's exact singleton Forms name.
    NamedSource {
        /// The name supplied by its authenticated declaration row.
        name: &'a str,
    },
    /// A source enum whose qualified/generated Forms name is unsupported.
    UnsupportedSourceScope {
        /// Its actual admitted declaration.
        declaration: &'a CheckedNodeId,
        /// Its actual qualified declaration.
        qualified_declaration: &'a [Box<str>],
        /// Catalog position for a paid, lifetime-independent refusal handle.
        index: usize,
    },
    /// An exact shape or variant authenticated by an actual model row.
    Model {
        /// The original declaration identity authenticated by its model row.
        name: &'a str,
    },
    /// Neither joined source nor model rows supplied this identity.
    Missing,
}

/// Source and model enum rows and one shared runtime member index.
///
/// Construction is private to the successful package-local native join. A
/// clone retains the same immutable rows and member index through an Arc.
#[derive(Clone, Debug)]
pub struct SourceEnumCatalog(Arc<SourceEnumCatalogData>);

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub mod test_support {
    use super::*;

    pub fn locus(index: usize, form: &'static str) -> NativeJoinLocus {
        super::locus(index, form)
    }

    pub fn node_equal(
        left: &NodeKey,
        right: &NodeKey,
        budget: &mut NativeLedger<'_>,
        at: NativeJoinLocus,
    ) -> Result<bool, SourceEnumCatalogError> {
        super::node_equal(left, right, budget, at)
    }
}

fn locus(index: usize, form: &'static str) -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(index),
        form,
    }
}

fn reserve(
    budget: &mut NativeLedger<'_>,
    at: NativeJoinLocus,
    bytes: u128,
) -> Result<(), SourceEnumCatalogError> {
    Ok(budget.row_reserve(at, bytes)?)
}

fn work(budget: &mut NativeLedger<'_>, at: NativeJoinLocus) -> Result<(), SourceEnumCatalogError> {
    Ok(budget.row_poll(at)?)
}

fn push<T>(
    items: &mut Vec<T>,
    item: T,
    budget: &mut NativeLedger<'_>,
    at: NativeJoinLocus,
) -> Result<(), SourceEnumCatalogError> {
    if items.len() == items.capacity() {
        reserve(budget, at, 2)?;
        items
            .try_reserve_exact(1)
            .map_err(|_| fsl_package_base::SourceEnumCatalogError::Allocation)?;
    }
    items.push(item);
    Ok(())
}

impl SourceEnumCatalog {
    /// An empty catalog for an identity-free call. This contains no rows and
    /// does not stand in for an identity witness.
    #[implements("FR-945-AC-4")]
    pub(crate) fn identity_free_empty() -> Self {
        let data = fsl_package_base::internal::source_enum_catalog_data(
            Vec::new(),
            Vec::new(),
            EnumMemberIndex::default(),
        );
        Self(Arc::new(data))
    }

    /// The retained catalog arc for test-support ownership and sharing assertions.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn retained_data_for_test(&self) -> &Arc<SourceEnumCatalogData> {
        &self.0
    }
    #[doc(hidden)]
    pub fn from_joined(
        joined: &SelectedExactIdentities,
        model_rows: &[SelectedModelEnumShapeRow],
        budget: &mut NativeLedger<'_>,
    ) -> Result<Self, SourceEnumCatalogError> {
        let at = locus(0, "source_enum_catalog");
        let has_enum_rows = joined.source_enum_rows().next().is_some() || !model_rows.is_empty();
        if has_enum_rows {
            work(budget, at)?;
            reserve(budget, at, 1)?;
        }
        let mut sources = Vec::new();
        for row in joined.source_enum_rows() {
            let at = locus(sources.len(), "source_enum_catalog_source");
            work(budget, at)?;
            native_row::enum_declaration(budget, at, &row.declaration)?;
            native_row::items(budget, at, row.members.len())?;
            for member in &row.members {
                work(budget, at)?;
                if !node_equal(
                    member.variant.owner(),
                    &row.declaration.node_key,
                    budget,
                    at,
                )? || !text_equal(member.variant.case(), &member.case, budget, at)?
                {
                    return Err(
                        fsl_package_base::SourceEnumCatalogError::InvalidJoinedInvariant {
                            row_kind: fsl_package_base::SourceEnumRowKind::Source,
                            index: sources.len(),
                        },
                    );
                }
                native_row::enum_member(budget, at, member)?;
            }
            // Reserve before cloning the row, including its owned member vector.
            if sources.len() == sources.capacity() {
                reserve(budget, at, 2)?;
                sources
                    .try_reserve_exact(1)
                    .map_err(|_| fsl_package_base::SourceEnumCatalogError::Allocation)?;
            }
            sources.push(row.clone());
        }
        native_row::items(budget, at, model_rows.len())?;
        let mut models = Vec::new();
        models
            .try_reserve_exact(model_rows.len())
            .map_err(|_| fsl_package_base::SourceEnumCatalogError::Allocation)?;
        for (index, row) in model_rows.iter().enumerate() {
            let at = locus(index, "source_enum_catalog_model");
            work(budget, at)?;
            native_row::node(budget, at, &row.structural_node)?;
            native_row::text(budget, at, &row.selected_document)?;
            native_row::text(budget, at, &row.original_identity)?;
            native_row::enum_shape(budget, at, &row.shape)?;
            native_row::items(budget, at, row.cases.len())?;
            for case in &row.cases {
                native_row::node(budget, at, &case.structural_node)?;
                native_row::text(budget, at, &case.case)?;
                native_row::text(budget, at, &case.member_original_identity)?;
                native_row::text(budget, at, case.variant.case())?;
            }
            models.push(row.clone());
        }
        // This builder returns one fresh, uniquely owned index. It is never
        // extended after a shallow clone, which would copy the index's map.
        if has_enum_rows {
            let index_at = locus(0, "source_enum_catalog_index");
            work(budget, index_at)?;
            reserve(budget, index_at, 1)?;
        }
        let mut members = Self::model_runtime_members(&models, budget)?;
        for (index, row) in sources.iter().enumerate() {
            let at = locus(index, "source_enum_catalog_members");
            let mut cases = Vec::new();
            native_row::items(budget, at, row.members.len())?;
            cases
                .try_reserve_exact(row.members.len())
                .map_err(|_| fsl_package_base::SourceEnumCatalogError::Allocation)?;
            for member in &row.members {
                native_row::text(budget, at, &member.case)?;
                cases.push(member.case.to_string());
            }
            native_row::items(budget, at, cases.len())?;
            let declaration = EnumDeclaration::new(
                row.declaration.node_key.clone(),
                row.declaration.shape.is_ordered(),
                cases,
                budget.bounds(),
                budget.owner(),
            )
            .map_err(|stop| crate::NativeRowError::stopped(stop, at))?
            .map_err(|_| {
                fsl_package_base::SourceEnumCatalogError::InvalidJoinedInvariant {
                    row_kind: fsl_package_base::SourceEnumRowKind::Source,
                    index,
                }
            })?;
            for (case, member) in row.members.iter().enumerate() {
                work(budget, at)?;
                // Pay the member's case and the index's variant case before
                // their two owned strings are constructed by SV.
                native_row::text(budget, at, &member.case)?;
                native_row::text(budget, at, &member.case)?;
                native_row::items(budget, at, 1)?;
                let previous_variants = models
                    .iter()
                    .flat_map(|model| model.cases.iter().map(|case| &case.variant))
                    .chain(
                        sources[..index]
                            .iter()
                            .flat_map(|source| source.members.iter().map(|member| &member.variant)),
                    )
                    .chain(row.members[..case].iter().map(|member| &member.variant));
                for previous in previous_variants {
                    if variant_equal(previous, &member.variant, budget, at)? {
                        return Err(
                            fsl_package_base::SourceEnumCatalogError::ConflictingMember {
                                row_kind: fsl_package_base::SourceEnumRowKind::Source,
                                index,
                                case,
                            },
                        );
                    }
                }
                let value = declaration
                    .member(
                        &member.case,
                        member.member_key.clone(),
                        budget.bounds(),
                        budget.owner(),
                    )
                    .map_err(|stop| crate::NativeRowError::stopped(stop, at))?
                    .map_err(|_| {
                        fsl_package_base::SourceEnumCatalogError::InvalidJoinedInvariant {
                            row_kind: fsl_package_base::SourceEnumRowKind::Source,
                            index,
                        }
                    })?;
                members
                    .record(value, budget.bounds(), budget.owner())
                    .map_err(|stop| crate::NativeRowError::stopped(stop, at))?;
            }
        }
        Ok(Self(Arc::new(
            fsl_package_base::internal::source_enum_catalog_data(sources, models, members),
        )))
    }

    /// The single immutable index containing actual source and model members.
    pub fn enum_members(&self) -> &EnumMemberIndex {
        fsl_package_base::internal::source_enum_catalog_parts(&self.0).2
    }

    /// Match a complete ordered shape under the caller's original permission.
    pub fn classify_shape<'a>(
        &'a self,
        shape: &EnumShape,
        budget: &mut NativeLedger<'_>,
    ) -> Result<EnumScope<'a>, SourceEnumCatalogError> {
        let at = locus(0, "source_enum_catalog_shape");
        work(budget, at)?;
        let (sources, models, _) = fsl_package_base::internal::source_enum_catalog_parts(&self.0);
        for (index, row) in sources.iter().enumerate() {
            let at = locus(index, "source_enum_catalog_source_shape");
            if shape_equal(&row.declaration.shape, shape, budget, at)? {
                return Ok(self.source_scope(index));
            }
        }
        for (index, row) in models.iter().enumerate() {
            let at = locus(index, "source_enum_catalog_model_shape");
            if shape_equal(&row.shape, shape, budget, at)? {
                return Ok(EnumScope::Model {
                    name: &row.original_identity,
                });
            }
        }
        Ok(EnumScope::Missing)
    }

    /// Match an exact variant identity, without guessing a name or model owner.
    pub fn classify_variant<'a>(
        &'a self,
        variant: &VariantId,
        budget: &mut NativeLedger<'_>,
    ) -> Result<EnumScope<'a>, SourceEnumCatalogError> {
        let at = locus(0, "source_enum_catalog_variant");
        work(budget, at)?;
        let (sources, models, _) = fsl_package_base::internal::source_enum_catalog_parts(&self.0);
        for (index, row) in sources.iter().enumerate() {
            let at = locus(index, "source_enum_catalog_source_variant");
            for member in &row.members {
                if variant_equal(&member.variant, variant, budget, at)? {
                    return Ok(self.source_scope(index));
                }
            }
        }
        for (index, row) in models.iter().enumerate() {
            let at = locus(index, "source_enum_catalog_model_variant");
            for case in &row.cases {
                if variant_equal(&case.variant, variant, budget, at)? {
                    return Ok(EnumScope::Model {
                        name: &row.original_identity,
                    });
                }
            }
        }
        Ok(EnumScope::Missing)
    }

    fn source_scope(&self, index: usize) -> EnumScope<'_> {
        let row = &fsl_package_base::internal::source_enum_catalog_parts(&self.0).0[index];
        match row.declaration.qualified_declaration.as_slice() {
            [name] => EnumScope::NamedSource { name },
            qualified_declaration => EnumScope::UnsupportedSourceScope {
                declaration: &row.declaration.structural_node,
                qualified_declaration,
                index,
            },
        }
    }

    /// Retain an unsupported declaration's actual context after paying for its
    /// fixed shared handle. A native denial replaces no original metadata.
    pub fn unsupported_scope_refusal(
        &self,
        index: usize,
        budget: &mut NativeLedger<'_>,
    ) -> SourceEnumCatalogError {
        let at = locus(index, "source_enum_catalog_unsupported");
        if let Err(error) = work(budget, at) {
            return error;
        }
        let Some(row) = fsl_package_base::internal::source_enum_catalog_parts(&self.0)
            .0
            .get(index)
        else {
            return fsl_package_base::SourceEnumCatalogError::InvalidJoinedInvariant {
                row_kind: fsl_package_base::SourceEnumRowKind::Source,
                index,
            };
        };
        if row.declaration.qualified_declaration.len() == 1 {
            return fsl_package_base::SourceEnumCatalogError::InvalidJoinedInvariant {
                row_kind: fsl_package_base::SourceEnumRowKind::Source,
                index,
            };
        }
        if let Err(error) = reserve(budget, at, 1) {
            return error;
        }
        fsl_package_base::SourceEnumCatalogError::UnsupportedSourceScope(
            SourceEnumUnsupportedScope::from_catalog(Arc::clone(&self.0), index),
        )
    }
}

fn text_equal(
    left: &str,
    right: &str,
    budget: &mut NativeLedger<'_>,
    at: NativeJoinLocus,
) -> Result<bool, SourceEnumCatalogError> {
    work(budget, at)?;
    if left.len() != right.len() {
        return Ok(false);
    }
    let (mut left, mut right) = (left.bytes(), right.bytes());
    loop {
        work(budget, at)?;
        match (left.next(), right.next()) {
            (Some(left), Some(right)) if left == right => {}
            (None, None) => return Ok(true),
            _ => return Ok(false),
        }
    }
}

fn variant_equal(
    left: &VariantId,
    right: &VariantId,
    budget: &mut NativeLedger<'_>,
    at: NativeJoinLocus,
) -> Result<bool, SourceEnumCatalogError> {
    work(budget, at)?;
    Ok(node_equal(left.owner(), right.owner(), budget, at)?
        && text_equal(left.case(), right.case(), budget, at)?)
}

fn shape_equal(
    left: &EnumShape,
    right: &EnumShape,
    budget: &mut NativeLedger<'_>,
    at: NativeJoinLocus,
) -> Result<bool, SourceEnumCatalogError> {
    work(budget, at)?;
    if left.is_ordered() != right.is_ordered() {
        return Ok(false);
    }
    let (mut left, mut right) = (left.variants(), right.variants());
    loop {
        work(budget, at)?;
        match (left.next(), right.next()) {
            (Some(left), Some(right)) => {
                if !variant_equal(left, right, budget, at)? {
                    return Ok(false);
                }
            }
            (None, None) => return Ok(true),
            _ => return Ok(false),
        }
    }
}

fn node_header(
    left: NodeKeyView<'_>,
    right: NodeKeyView<'_>,
    budget: &mut NativeLedger<'_>,
    at: NativeJoinLocus,
) -> Result<bool, SourceEnumCatalogError> {
    work(budget, at)?;
    Ok(left.ordinal() == right.ordinal()
        && text_equal(left.package(), right.package(), budget, at)?)
}

fn node_equal(
    left: &NodeKey,
    right: &NodeKey,
    budget: &mut NativeLedger<'_>,
    at: NativeJoinLocus,
) -> Result<bool, SourceEnumCatalogError> {
    if !node_header(left.view(), right.view(), budget, at)? {
        return Ok(false);
    }
    let (mut left, mut right) = (left.view().path(), right.view().path());
    let mut parents: Vec<(NodePathIter<'_>, NodePathIter<'_>)> = Vec::new();
    loop {
        work(budget, at)?;
        match (left.next(), right.next()) {
            (Some(PathSegmentView::Text(left)), Some(PathSegmentView::Text(right))) => {
                if !text_equal(left, right, budget, at)? {
                    return Ok(false);
                }
            }
            (Some(PathSegmentView::Node(child_left)), Some(PathSegmentView::Node(child_right))) => {
                if !node_header(child_left, child_right, budget, at)? {
                    return Ok(false);
                }
                push(&mut parents, (left, right), budget, at)?;
                left = child_left.path();
                right = child_right.path();
            }
            (None, None) => match parents.pop() {
                Some((parent_left, parent_right)) => {
                    left = parent_left;
                    right = parent_right;
                }
                None => return Ok(true),
            },
            _ => return Ok(false),
        }
    }
}
