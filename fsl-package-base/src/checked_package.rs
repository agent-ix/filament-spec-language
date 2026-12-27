// SPDX-License-Identifier: AGPL-3.0-or-later
//! The in-process checked package and dependency closure.

use alloc::collections::BTreeMap;
#[cfg(feature = "std")]
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
#[cfg(feature = "std")]
use std::sync::RwLock;

use filament_semantic_value::node_table::{scoped, DebugTable, DebugWith, With};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    AbstractionKey, AbstractionRefusal, AuthoredBinding, CheckedAbstractionRelation,
};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

/// The package owns the graph, but expanding its complete debug view can
/// recursively format retained formed units. Keep package diagnostics bounded
/// by reporting the graph's source and checked function count instead.
struct PackageGraphDebug<'a>(&'a SourceCheckedGraph);

impl core::fmt::Debug for PackageGraphDebug<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SourceCheckedGraph")
            .field("source", self.0.source())
            .field(
                "function_count",
                &self.0.checked().functions().functions().len(),
            )
            .finish()
    }
}

/// S4 in-process checked package (ADR-013 T-1): this package's own checked
/// declarations (a [`SourceCheckedGraph`], S3's stage output) plus the checked
/// dependency closure E4 names. Every field is private to this module
/// (ADR-011 §4); [`Self::link`] and [`Self::link_with`] are the only
/// constructors.
///
/// TC-244 row 2 (FR-087-AC-2): a `SourceCheckedGraph` never becomes a
/// `CheckedPackage` by any path other than the S4 link step -- in
/// particular, not by naming this struct's private fields directly from
/// outside `fsl-package-base`:
/// ```compile_fail,E0451
/// use fsl_package_base::CheckedPackage;
/// let forged = CheckedPackage {
///     graph: todo!(),
///     dependencies: Default::default(),
/// };
/// ```
///
/// TC-244 row 6 (FR-087-AC-2) names a second forbidden path -- decoding
/// `EmittedPackage`'s wire bytes and forcing the result directly into a
/// `CheckedPackage`, bypassing the verified binding and the S1-S4 recompile
/// `replay`'s own E9 uses instead (ADR-013 T-2). No constructor accepting
/// decoded bytes is exposed at all; the only way to attempt it is the same
/// private struct literal row 2's doctest already forecloses, so row 6 is
/// covered by row 2 rather than carrying its own separate doctest.
///
/// Stable rustdoc does not check a `compile_fail` block's error code, so a
/// renamed or moved import would make each block below fail for the wrong
/// reason and still pass. Each is paired with a block that must compile,
/// over the same `use` lines and the same value, so a rename or a move
/// breaks the build instead.
///
/// TC-244 row 2's pair:
/// ```no_run
/// use fsl_package_base::CheckedPackage;
/// fn holds(package: CheckedPackage) -> CheckedPackage {
///     package
/// }
/// ```
///
/// TC-244 row 3: a wire-admitted `ImportView` has no conversion into a
/// `CheckedPackage`:
/// ```compile_fail,E0277
/// use fsl_package_base::CheckedPackage;
/// use fsl_semantics::library::ImportView;
/// fn forge(view: ImportView) -> CheckedPackage {
///     view.into()
/// }
/// ```
/// Its pair:
/// ```no_run
/// use fsl_package_base::CheckedPackage;
/// use fsl_semantics::library::ImportView;
/// fn holds(view: ImportView, package: CheckedPackage) -> CheckedPackage {
///     drop(view);
///     package
/// }
/// ```
///
/// filament:canonical
pub struct CheckedPackage {
    graph: Arc<SourceCheckedGraph>,
    /// The exact declaration and record-field rows model intake issued for
    /// this package's selected documents (FR-400): Contract IR rows, so no
    /// part of the checked graph.
    #[cfg(feature = "std")]
    selected_rows: Arc<fsl_semantics::model::intake::SelectedExactRows>,
    #[cfg(feature = "std")]
    source_use_owner: Option<Arc<std::sync::Mutex<crate::UseEmissionBudgetState>>>,
    /// E4's checked dependency closure: each directly imported package's
    /// own checked package, compiled from its source, by library name
    /// ([`Self::link_with`]). Shared: one
    /// library compile serves every import that reaches it (ADR-015 D-1).
    dependencies: BTreeMap<LibraryName, Arc<CheckedPackage>>,
    /// The resolved library closure (FR-307):
    /// one selection per library identity, over the direct imports and every
    /// dependency's own closure, keyed by the library identity an import
    /// names. [`LibraryName`]'s order is UTF-8 byte order, the order FR-322
    /// writes (ADR-015 D-3).
    selections: BTreeMap<LibraryName, ResolvedDependency>,
    /// The linking owner's immutable snapshot. Only the owner can name
    /// its type. Changing this package's abstraction never re-links imports.
    #[cfg(feature = "std")]
    link_snapshot: Option<Arc<dyn std::any::Any + Send + Sync>>,
    /// Identities named by this unit's imports. Kept separately because a
    /// direct identity may first be reached through another import's lock.
    /// Only `link_with` and the emitter read it, so it exists with `std`.
    #[cfg(feature = "std")]
    direct_imports: BTreeSet<LibraryName>,
    /// Per-graph storage. Only the writer can name its private cache type.
    /// Binding a new graph drops every slot, including the writer's.
    #[cfg(feature = "std")]
    writer_state: RwLock<BTreeMap<std::any::TypeId, Arc<dyn std::any::Any + Send + Sync>>>,
}

#[cfg(feature = "std")]
impl CheckedPackage {
    #[implements("FR-087-AC-1")]
    pub(crate) fn set_source_use_owner(
        &mut self,
        owner: Arc<std::sync::Mutex<crate::UseEmissionBudgetState>>,
    ) {
        self.source_use_owner = Some(owner);
    }

    #[implements("FR-087-AC-1")]
    pub(crate) fn source_use_owner(
        &self,
    ) -> Option<&Arc<std::sync::Mutex<crate::UseEmissionBudgetState>>> {
        self.source_use_owner.as_ref()
    }

    #[implements("FR-640-AC-16", "FR-640-AC-17")]
    pub(crate) fn writer_state<T: Default + Send + Sync + 'static>(&self) -> Arc<T> {
        use std::any::TypeId;
        let key = TypeId::of::<T>();
        let current = self
            .writer_state
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(&key)
            .cloned();
        if let Some(value) = current.and_then(|state| state.downcast::<T>().ok()) {
            return value;
        }
        // Run Default outside the lock and recheck after upgrading.
        let value = Arc::new(T::default());
        let mut slots = self
            .writer_state
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(existing) = slots
            .get(&key)
            .cloned()
            .and_then(|state| state.downcast::<T>().ok())
        {
            return existing;
        }
        slots.insert(key, value.clone());
        value
    }

    /// Only the owner of the original private snapshot type can read it.
    #[implements("FR-640-AC-17")]
    pub(crate) fn link_snapshot<T: 'static>(&self) -> Option<&T> {
        self.link_snapshot.as_deref()?.downcast_ref()
    }

    /// Store link data once, on a fresh package. A raw emission map is
    /// never interpreted by base and cannot stand in for the writer's type.
    #[implements("FR-640-AC-17")]
    pub(crate) fn linked<T: Send + Sync + 'static>(
        graph: SourceCheckedGraph,
        dependencies: BTreeMap<LibraryName, Arc<CheckedPackage>>,
        selections: BTreeMap<LibraryName, ResolvedDependency>,
        snapshot: T,
        direct_imports: BTreeSet<LibraryName>,
    ) -> Self {
        let mut package = CheckedPackage::link(graph);
        package.dependencies = dependencies;
        package.selections = selections;
        package.link_snapshot = Some(Arc::new(snapshot));
        package.direct_imports = direct_imports;
        package
    }
}

/// One library identity's selection in a package's resolved closure, and the
/// first dependency path that reached it (FR-307).
#[derive(Clone, Debug)]
pub struct ResolvedDependency {
    /// The selected checked package. One identity must resolve to one
    /// package in the graph, even when reached through a diamond.
    pub(crate) package: Arc<CheckedPackage>,
    /// How the first dependency path reached this selection: its first hop
    /// and the package that hop imports, which holds the rest of the path.
    pub(crate) path: DependencyPath,
}

impl PartialEq for ResolvedDependency {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.package, &other.package) && self.path == other.path
    }
}

impl Eq for ResolvedDependency {}

impl ResolvedDependency {
    /// The library identities from the linking package's direct import down
    /// to `identity` (the library this selection is of), `identity` last.
    /// The linking package itself is the implicit first step of every path.
    /// Rebuilt from the dependency closure on each call: a closure retains
    /// one first hop per selection, never a copy of the whole path.
    pub fn path(&self, identity: &LibraryName) -> Vec<LibraryName> {
        let mut path = Vec::new();
        let mut step = &self.path;
        while let DependencyPath::Via { first, package } = step {
            path.push(first.clone());
            match package.selections.get(identity) {
                Some(next) => step = &next.path,
                None => return path,
            }
        }
        path.push(identity.clone());
        path
    }
}

/// How a selection's first dependency path reaches its library.
// Only `link_with` builds a selection, so without `std` no variant is
// constructed; the type stays because `ResolvedDependency` is public.
#[cfg_attr(not(feature = "std"), expect(dead_code))]
#[derive(Clone)]
#[doc(hidden)]
pub enum DependencyPath {
    /// The linking package imports the library itself.
    Direct,
    /// The linking package's import `first` reaches the library through
    /// `package`'s own selection of it.
    Via {
        first: LibraryName,
        package: Arc<CheckedPackage>,
    },
}

/// Two paths are equal when they leave through the same first hop: the rest
/// of each path is the equal selection of the package that hop imports,
/// compared with that package.
impl PartialEq for DependencyPath {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Direct, Self::Direct) => true,
            (Self::Via { first, .. }, Self::Via { first: other, .. }) => first == other,
            _ => false,
        }
    }
}

impl Eq for DependencyPath {}

impl core::fmt::Debug for DependencyPath {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Direct => f.write_str("Direct"),
            Self::Via { first, .. } => f.debug_struct("Via").field("first", first).finish(),
        }
    }
}

/// Debug writes the graph and every dependency's graph under one node table,
/// so a node is written once for the whole package. Without `std`, keys are
/// written in full.
impl DebugWith for CheckedPackage {
    fn fmt_with(&self, f: &mut core::fmt::Formatter<'_>, table: &DebugTable) -> core::fmt::Result {
        let CheckedPackage {
            graph,
            // The graph writes the same rows.
            #[cfg(feature = "std")]
                selected_rows: _,
            dependencies,
            selections,
            // Each is an emission of a dependency written above.
            #[cfg(feature = "std")]
                link_snapshot: _,
            #[cfg(feature = "std")]
            direct_imports,
            #[cfg(feature = "std")]
                writer_state: _,
            #[cfg(feature = "std")]
                source_use_owner: _,
        } = self;
        let dependencies: BTreeMap<_, _> = dependencies
            .iter()
            .map(|(name, package)| (name, With(&**package, table)))
            .collect();
        let mut out = f.debug_struct("CheckedPackage");
        out.field("graph", &PackageGraphDebug(graph))
            .field("dependencies", &dependencies)
            .field("selections", selections);
        #[cfg(feature = "std")]
        out.field("direct_imports", direct_imports);
        out.finish()
    }
}

impl core::fmt::Debug for CheckedPackage {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        scoped(f, self)
    }
}

/// Drops the dependency closure over an explicit stack, so a chain of any
/// length drops on a constant native stack (ADR-030 D-1): the derived drop
/// would recurse once per link.
impl Drop for CheckedPackage {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        let mut pending = Vec::new();
        self.release_into(&mut pending);
        filament_walk::drop_owned(pending, |package, pending| {
            if let Ok(mut owned) = Arc::try_unwrap(package) {
                owned.release_into(pending);
            }
        });
    }
}

impl CheckedPackage {
    /// Moves every package this one holds, as a dependency or as a selection's
    /// path hop, into `pending` for [`Drop`]'s explicit stack.
    fn release_into(&mut self, pending: &mut Vec<Arc<CheckedPackage>>) {
        pending.extend(core::mem::take(&mut self.dependencies).into_values());
        for resolved in core::mem::take(&mut self.selections).into_values() {
            if let DependencyPath::Via { package, .. } = resolved.path {
                pending.push(package);
            }
        }
    }

    /// The S4 link step (ADR-013 T-1): the sole conversion from
    /// `SourceCheckedGraph` to `CheckedPackage`. Fed only by already-checked
    /// typestate -- a `SourceCheckedGraph` -- never by an unchecked or
    /// wire-admitted value (R-10). The dependency closure is empty;
    /// [`Self::link_with`] is the dependency-bearing step.
    ///
    /// TC-163 (FR-065-AC-1): the function packaging/lowering
    /// public API accepts only a checked node -- built solely through the
    /// `crate::family::FamilyContract::check` hook and carried this far as
    /// a `SourceCheckedGraph` -- never a raw S1 CST node or a raw source string
    /// it would have to derive function semantics from itself. Neither
    /// converts into `CheckedPackage`:
    /// ```compile_fail,E0277
    /// use fsl_package_base::CheckedPackage;
    /// fn forge(cst: fsl_cst::ParsedSource) -> CheckedPackage {
    ///     cst.into()
    /// }
    /// ```
    /// ```compile_fail,E0277
    /// use fsl_package_base::CheckedPackage;
    /// fn forge(source: String) -> CheckedPackage {
    ///     source.into()
    /// }
    /// ```
    /// The same restriction stated the other way: `link` itself takes no
    /// type but `SourceCheckedGraph`, so calling it directly with a raw CST node
    /// or a raw source string also fails to compile, not only the `.into()`
    /// spelling above.
    /// ```compile_fail,E0308
    /// use fsl_package_base::CheckedPackage;
    /// fn forge(cst: fsl_cst::ParsedSource) -> CheckedPackage {
    ///     CheckedPackage::link(cst)
    /// }
    /// ```
    /// ```compile_fail,E0308
    /// use fsl_package_base::CheckedPackage;
    /// fn forge(source: String) -> CheckedPackage {
    ///     CheckedPackage::link(source)
    /// }
    /// ```
    /// Their shared pair (this file's own doc, above, states why every
    /// `compile_fail` block here is paired): a real checked node, run
    /// through `check` and linked, does compile and succeed.
    /// ```no_run
    /// use fsl_package_base::CheckedPackage;
    /// use filament_exact::{Bounds, NodeKey, PathSegment, Presence, StorageBudget, ValueType};
    /// use fsl_semantics::check::PackageDeclarations;
    /// use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    /// use filament_semantic_value::declaration::{
    ///     CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
    ///     TypeEnvironmentLimits,
    /// };
    /// fn build(
    ///     source: fsl_foundation::source::provenance::RawSourceRef,
    ///     bounds: &Bounds,
    ///     storage: &StorageBudget,
    /// ) -> CheckedPackage {
    ///     let key = NodeKey::construct(
    ///         "test/package".to_owned(),
    ///         vec![PathSegment::Text("Marker".to_owned())],
    ///         0,
    ///         bounds,
    ///         storage,
    ///     )
    ///     .expect("the fixture type has a structural key");
    ///     let mut declarations =
    ///         PackageDeclarations::new(source, "test/package", filament_semantic_value::identity_limits::IdentityLimits::default());
    ///     declarations.types = TypeEnvironment::bounded(
    ///         vec![CompositeDeclaration::new(
    ///             key,
    ///             "Marker",
    ///             CompositeShape::Record(vec![FieldDeclaration::new(
    ///                 "ready",
    ///                 ValueType::Boolean,
    ///                 Presence::Required,
    ///             )]),
    ///         )],
    ///         [],
    ///         TypeEnvironmentLimits::default(),
    ///         bounds,
    ///         storage,
    ///     )
    ///     .expect("the minimal type fixture is admitted");
    ///     let graph = declarations
    ///         .check(CheckMode::Linked, CheckingLimits::default(), &fsl_semantics::check::test_support::ZeroRewardEvaluator)
    ///         .expect("the minimal package checks cleanly");
    ///     CheckedPackage::link(graph)
    /// }
    /// ```
    pub fn link(graph: SourceCheckedGraph) -> Self {
        Self {
            #[cfg(feature = "std")]
            selected_rows: graph.selected_rows_handoff(),
            graph: Arc::new(graph),
            #[cfg(feature = "std")]
            source_use_owner: None,
            dependencies: BTreeMap::new(),
            selections: BTreeMap::new(),
            #[cfg(feature = "std")]
            link_snapshot: None,
            #[cfg(feature = "std")]
            direct_imports: BTreeSet::new(),
            #[cfg(feature = "std")]
            writer_state: RwLock::default(),
        }
    }

    /// FR-304: gives this package the abstraction relation `bindings` check
    /// to against its own declarations. The relation is built only by S3's
    /// checker.
    ///
    /// # Errors
    ///
    /// Every refusal of the bindings; a refusal leaves the package unchanged.
    #[implements("NFR-015-AC-9")]
    pub fn bind_abstraction(
        &mut self,
        bindings: &[AuthoredBinding],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(), Vec<AbstractionRefusal>> {
        self.bind_abstraction_at(bindings, Vec::new(), bounds, storage)
    }

    /// As [`Self::bind_abstraction`], for a relation read from the
    /// `abstraction` declarations located at `sites`, one per declaration:
    /// the emitter writes one `declaration` occurrence of the relation node at
    /// each (FSpec FR-451).
    ///
    /// A successful binding derives again everything checking derives from
    /// the relation ([`SourceCheckedGraph::bind_abstraction`]) and drops the
    /// remembered emission. A graph shared before the binding
    /// ([`Self::shared_graph`]) is unchanged.
    ///
    /// # Errors
    ///
    /// Every refusal of the bindings; a refusal leaves the package unchanged.
    #[implements("NFR-015-AC-10")]
    #[implements("FR-306-AC-5")]
    pub fn bind_abstraction_at(
        &mut self,
        bindings: &[AuthoredBinding],
        sites: Vec<filament_semantic_value::location::ExpressionLocation>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(), Vec<AbstractionRefusal>> {
        SourceCheckedGraph::bind_abstraction(&mut self.graph, bindings, sites, bounds, storage)?;
        #[cfg(feature = "std")]
        {
            self.writer_state = RwLock::default();
        }
        Ok(())
    }

    /// FR-304: this package's checked abstraction relation, when it declares
    /// one.
    pub fn abstraction(&self) -> Option<&CheckedAbstractionRelation> {
        self.graph.abstraction()
    }

    /// Whether the abstraction relation binds `operation`'s frame (FSpec
    /// FR-353), read here so the evaluator names no checker key.
    pub fn abstraction_binds_operation(
        &self,
        operation: filament_checked::model::operation::OperationKey,
    ) -> bool {
        self.abstraction()
            .is_some_and(|relation| relation.get(&AbstractionKey::Frame(operation)).is_some())
    }

    /// The checker-side record of this package (S3's stage output) -- the
    /// delegation point FR-087-AC-9/TC-256 names: every check-owned-type
    /// accessor a consumer needs is reached through this method, not by
    /// the package crates re-declaring or re-importing `check`'s types itself.
    /// No shipped `fsl-eval` module calls it (FR-060 T12-H).
    pub fn checker_record(&self) -> &SourceCheckedGraph {
        &self.graph
    }

    /// Bounded population facts for one checked temporal clause occurrence.
    ///
    /// This keeps consumers on the package contract: they receive only the
    /// model, population and admitted maximum needed for evaluation, not the
    /// checker record that stores those facts.
    #[implements("FR-060-AC-14")]
    pub fn temporal_clause_populations(
        &self,
        clause: &filament_exact::NodeKey,
        claim: &filament_exact::Origin,
    ) -> Option<impl Iterator<Item = (&str, &str, u64)> + '_> {
        self.graph
            .temporal_clause_populations(clause, claim)
            .map(|domains| {
                domains.iter().filter_map(|domain| {
                    let (_, maximum, _) = domain.bound.as_ref()?;
                    Some((
                        domain.declaration.package.as_str(),
                        domain.declaration.node.as_str(),
                        *maximum,
                    ))
                })
            })
    }

    /// Whether both original expression bodies belong to one plan of this package.
    #[implements("FR-060-AC-14", "FSpec-FR-802-AC-7")]
    pub fn owns_source_plan_terms(
        &self,
        goal: &filament_checked::CheckedBody,
        objective: Option<&filament_checked::CheckedBody>,
    ) -> bool {
        self.graph.syntheses().iter().any(|synthesis| {
            core::ptr::eq(synthesis.satisfies(), goal)
                && match (synthesis.objective(), objective) {
                    (Some(owned), Some(original)) => core::ptr::eq(owned, original),
                    (None, None) => true,
                    _ => false,
                }
        })
    }

    /// FR-400: the evaluation-visible content of this package's check.
    #[implements("FR-400-AC-68")]
    pub fn checked(&self) -> &Arc<filament_checked::CheckedGraph> {
        self.graph.checked()
    }

    /// The synthetic domain packages of the unit's own `object`
    /// declarations, which have no document.
    pub fn source_packages(&self) -> &[fsl_semantics::model::domain_package::DomainPackage] {
        self.graph.source_packages()
    }

    /// FR-383: protocol names in declaration order, including refused ones.
    pub fn protocol_order(&self) -> &[String] {
        self.graph.protocol_order()
    }

    /// The clock declaration table validated before S3 publication.
    pub fn clock_declaration_table(
        &self,
    ) -> &fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable {
        self.graph.clock_declaration_table()
    }

    /// Exact checked clock places observed by a consuming size application.
    #[implements("FR-230-AC-67", "FSpec-FR-772-AC-4")]
    pub fn clock_size_places(&self) -> impl Iterator<Item = &filament_exact::NodeKey> {
        self.graph.semantic_graph().clock_size_places().iter()
    }

    /// The packages an admission of this package's observations
    /// re-normalizes, with the clock declaration table.
    pub fn model_inputs(&self) -> fsl_semantics::model::observation::ModelSelections<'_> {
        self.graph.model_inputs()
    }

    /// The exact declaration, record-field and tuple identity rows this
    /// package holds, at its Contract IR projection boundary (FR-400).
    #[cfg(feature = "std")]
    pub fn selected_rows(&self) -> &fsl_semantics::model::intake::SelectedExactRows {
        &self.selected_rows
    }

    /// This package's checked graph, shared: an importing package's E3
    /// types an imported name from it (ADR-015 D-5).
    pub fn shared_graph(&self) -> Arc<SourceCheckedGraph> {
        Arc::clone(&self.graph)
    }

    /// The checked dependency closure (E4): each imported identity's own
    /// checked package.
    pub fn dependencies(&self) -> &BTreeMap<LibraryName, Arc<CheckedPackage>> {
        &self.dependencies
    }

    /// The resolved library closure: one selection per reachable library
    /// identity, in ascending UTF-8 byte order, with the first path that
    /// reached it. The FR-322 lock writes only this unit's direct imports.
    pub fn dependency_selections(&self) -> &BTreeMap<LibraryName, ResolvedDependency> {
        &self.selections
    }

    /// Direct imports only, for the FR-322 lock and its reader evidence.
    /// Directness comes from the authored imports, independent of which
    /// equal-package path first populated the resolved closure.
    #[cfg(feature = "std")]
    pub fn direct_dependency_selections(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&LibraryName, &ResolvedDependency)> {
        self.selections
            .iter()
            .filter(|(identity, _)| self.direct_imports.contains(*identity))
    }
}

/// A chain of `length` packages over one empty checked graph, each
/// depending on the next under a distinct library name: the shape a
/// `length`-long library import chain links to, for the stack-depth tests.
#[cfg(any(test, feature = "test-support"))]
#[cfg(feature = "std")]
pub(crate) fn dependency_chain(
    length: usize,
) -> Result<CheckedPackage, crate::internal::checked_package::DependencyChainRefusal> {
    use crate::internal::checked_package::DependencyChainRefusal as Refusal;
    use filament_exact::{NodeKey, PathSegment, Presence, ValueType};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
    };
    use fsl_semantics::check::PackageDeclarations;

    static GRAPH: std::sync::OnceLock<
        Result<Arc<SourceCheckedGraph>, crate::internal::checked_package::DependencyChainRefusal>,
    > = std::sync::OnceLock::new();
    let graph = match GRAPH.get_or_init(|| {
        let source = fsl_foundation::Source::read(
            fsl_foundation::SourceIdentity::new("a", "u"),
            "u".to_owned(),
            b"",
            0,
        )
        .map_err(|_| Refusal::Source)?
        .reference()
        .clone();
        let (bounds, storage) = crate::wire_id::test_limits::limits();
        let marker = NodeKey::construct(
            "test/package".to_owned(),
            vec![PathSegment::Text("Marker".to_owned())],
            0,
            &bounds,
            &storage,
        )
        .map_err(|_| Refusal::StructuralKey)?;
        let mut declarations = PackageDeclarations::new(
            source,
            "test/package",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = TypeEnvironment::bounded(
            vec![CompositeDeclaration::new(
                marker,
                "Marker",
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "ready",
                    ValueType::Boolean,
                    Presence::Required,
                )]),
            )],
            [],
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            &bounds,
            &storage,
        )
        .map_err(|_| Refusal::Declaration)?;
        let graph = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .map_err(|_| Refusal::Check)?;
        Ok(Arc::new(graph))
    }) {
        Ok(graph) => Arc::clone(graph),
        Err(refusal) => return Err(*refusal),
    };
    let mut package = CheckedPackage {
        graph: Arc::clone(&graph),
        selected_rows: graph.selected_rows_handoff(),
        source_use_owner: None,
        dependencies: BTreeMap::new(),
        selections: BTreeMap::new(),
        link_snapshot: None,
        direct_imports: BTreeSet::new(),
        writer_state: RwLock::default(),
    };
    for link in 0..length {
        let identity =
            LibraryName::new(format!("test/chain-{link}")).map_err(|_| Refusal::LibraryName)?;
        package = CheckedPackage {
            graph: Arc::clone(&graph),
            selected_rows: graph.selected_rows_handoff(),
            source_use_owner: None,
            dependencies: BTreeMap::from([(identity, Arc::new(package))]),
            selections: BTreeMap::new(),
            link_snapshot: None,
            direct_imports: BTreeSet::new(),
            writer_state: RwLock::default(),
        };
    }
    Ok(package)
}

/// As [`dependency_chain`], but every package also carries a selection of the
/// package below it, whose path hop holds that package.
#[cfg(test)]
#[cfg(feature = "std")]
pub(crate) fn dependency_chain_with_selections(length: usize) -> CheckedPackage {
    let mut chain = dependency_chain(0).expect("the dependency-chain fixture builds");
    for link in 0..length {
        let below = Arc::new(chain);
        let mut package = dependency_chain(0).expect("the dependency-chain fixture builds");
        let identity = LibraryName::new(format!("test/chain-{link}")).expect("a library identity");
        package.dependencies = BTreeMap::from([(identity.clone(), Arc::clone(&below))]);
        package.selections = BTreeMap::from([(
            identity.clone(),
            ResolvedDependency {
                package: Arc::clone(&below),
                path: DependencyPath::Via {
                    first: identity,
                    package: below,
                },
            },
        )]);
        chain = package;
    }
    chain
}

/// A footprint derivation over a linked package reads its checker-side
/// record, which holds the dispatch producer decisions.
impl fsl_semantics::model::footprint::FootprintGraph for CheckedPackage {
    fn footprint_types(&self) -> &filament_semantic_value::declaration::TypeEnvironment {
        self.graph.footprint_types()
    }

    fn footprint_state_clauses(
        &self,
    ) -> &[filament_checked::model::state_clause::CheckedStateClause] {
        self.graph.footprint_state_clauses()
    }

    #[implements("FR-155-AC-2")]
    fn footprint_function_body(&self, index: usize) -> Option<filament_checked::CheckedNode<'_>> {
        self.graph.footprint_function_body(index)
    }

    #[implements("FR-155-AC-2")]
    fn footprint_dispatch_functions(
        &self,
        application: filament_checked::CheckedNode<'_>,
    ) -> Option<Vec<usize>> {
        self.graph.footprint_dispatch_functions(application)
    }

    #[implements("FR-155-AC-2", "FR-226-AC-13")]
    fn footprint_dispatch_functions_with_budget(
        &self,
        application: filament_checked::CheckedNode<'_>,
        admission: &fsl_semantics::model::footprint::FootprintAdmission<'_>,
    ) -> Result<Option<Vec<usize>>, fsl_semantics::model::footprint::FootprintDerivationError> {
        self.graph
            .footprint_dispatch_functions_with_budget(application, admission)
    }
}

#[cfg(test)]
#[cfg(feature = "std")]
mod tests {
    use super::*;
    use filament_semantic_value::checking::CheckMode;
    use filament_semantic_value::checking::CheckingLimits;
    use fsl_semantics::check::PackageDeclarations;
    use ix_trace_rs::trace;

    /// ADR-030: dropping a 100,000-long dependency chain runs on a 128 KiB
    /// stack. A derived, recursive drop would use one frame per link.
    #[trace("FR-099-AC-7", "TC-446")]
    #[test]
    fn a_dependency_chain_of_any_length_drops_on_a_small_stack() {
        let chain = dependency_chain(100_000).expect("the dependency-chain fixture builds");
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(move || drop(chain))
            .expect("spawn a 128 KiB thread")
            .join()
            .expect("the drop must not overflow a 128 KiB stack");
    }

    /// ADR-030: the packages a selection's path hop holds drop on the same
    /// explicit stack; without that release the chain drops recursively
    /// through the selections.
    #[trace("FR-099-AC-7", "TC-446")]
    #[test]
    fn a_chain_of_selection_hops_of_any_length_drops_on_a_small_stack() {
        let chain = dependency_chain_with_selections(100_000);
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(move || drop(chain))
            .expect("spawn a 128 KiB thread")
            .join()
            .expect("the drop must not overflow a 128 KiB stack");
    }

    /// FR-094 (TC-417), through the layer-4 `CheckedPackage`: `check` is
    /// the model correspondence's only writer. A function over a
    /// `Reference<M::A>` parameter keys `model.A`'s model node and records
    /// it, read back through `CheckedPackage::checker_record().resolve_declaration`
    /// (FR-088-AC-2, ADR-013 O-04: "Consumers read the correspondence from
    /// the `CheckedPackage`"). It lives here, in layer-4 `fsl-package-base`: a
    /// layer-3 test cannot name `CheckedPackage` (X-6a).
    #[trace("TC-248", "FR-088-AC-2", "TC-417", "FR-094-AC-2")]
    #[test]
    fn model_correspondence_is_recorded_by_a_real_check_run() {
        use filament_checked::key::DeclarationKey;
        use filament_checked::model::domain_package::DomainPackageRef;
        use filament_semantic_value::declaration::{ObjectTypeDeclaration, TypeEnvironment};
        use fsl_semantics::check::{AdmittedModel, NodeTag};
        use fsl_semantics::model::accounting::ModelNormalizationLimits;
        use fsl_semantics::model::domain_package::{
            DomainPackage, DomainPackageRecord, ObjectTypeRecord,
        };
        use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
        use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};

        let declaration = DeclarationKey::fixture("model.A");
        let domain_package = DomainPackage::new(
            DomainPackageRef::fixture("bundle.n01"),
            vec![DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: declaration.clone(),
                interface_features: None,
                abstract_type: false,
                supertypes: Vec::new(),
            })],
        );
        let (bounds, storage) = crate::wire_id::test_limits::limits();
        let NormalizeOutcome::Completed(view) = normalize(
            &domain_package,
            ModelNormalizationLimits::UNLIMITED,
            &bounds,
            &storage,
        ) else {
            panic!("the one-type domain package normalizes");
        };
        let a = view.type_identities()[&declaration].clone();
        let span = fsl_foundation::Span { start: 0, end: 0 };
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "test/package",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = TypeEnvironment::bounded(
            vec![],
            [ObjectTypeDeclaration::new(a, "M::A", vec![])],
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            &bounds,
            &storage,
        )
        .expect("one object type admits");
        declarations.models = vec![
            AdmittedModel::new(&domain_package, &view, &bounds, &storage)
                .expect("the view is its own"),
        ];
        declarations.functions = vec![fsl_forms::FunctionDeclaration::new(
            "f",
            vec![("r".to_owned(), fsl_forms::TypeForm::name("M::A", span))],
            fsl_forms::TypeForm::builtin(fsl_forms::BuiltinType::Boolean, span),
            None,
            fsl_forms::Expression::boolean(true),
        )];
        let graph = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("a function over a model reference checks");
        let model_nodes: Vec<filament_exact::NodeKey> = graph
            .semantic_graph()
            .nodes()
            .filter(|node| node.node_tag() == NodeTag::Model)
            .map(|node| node.key())
            .collect();
        assert_eq!(model_nodes.len(), 1, "one model node: model.A's");
        let package = CheckedPackage::link(graph);
        assert_eq!(
            package
                .checked()
                .resolve_declaration(&model_nodes[0].clone()),
            Some(&declaration)
        );

        // Adverse (R-05): a node `check` never keyed resolves to nothing.
        let other = filament_exact::NodeKey::construct(
            "test/package".to_owned(),
            vec![filament_exact::PathSegment::Text("missing".into())],
            0,
            &bounds,
            &storage,
        )
        .expect("a structural node key");
        assert_eq!(package.checked().resolve_declaration(&other), None);
    }
}
