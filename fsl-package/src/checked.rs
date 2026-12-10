// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-013 T-1 (FR-087): the S4 in-process checked-package
//! typestate ([`CheckedPackage`]) and its packaged wire counterpart
//! ([`EmittedPackage`]). `CheckedPackage` is distinct from
//! `checking::CheckedPackage<'a>`
//! (lane-private, ADR-013 §6: O-15's canonical owner is this module's
//! `CheckedPackage`, not that one).
//!
//! `CheckedPackage`'s constructors ([`CheckedPackage::link`] and
//! [`CheckedPackage::link_with`]) and its fields are private to this module:
//! the only conversion into it is the S4 link step, over an already-checked
//! [`SourceCheckedGraph`] (S3's own stage output, `fsl_semantics::check`) and
//! other already-checked `CheckedPackage`s (E4's dependency closure), never
//! over an unchecked or wire-admitted value
//! (R-10, O-15) -- there is no `From`/`Into` impl from `VerifiedPackage`,
//! `ImportView` or any wire-read value, and no struct-literal
//! construction reachable from outside this module (TC-244 rows 2-6).
//!
//! Every check-owned-type accessor (`Node`, `Signature`, and the rest of
//! `SourceCheckedGraph`'s own accessor surface) is reached only by delegating
//! through [`CheckedPackage::checker_record`]: this module imports exactly one
//! layer-3 `check`-core item, `SourceCheckedGraph` itself (FR-087-AC-9/TC-256).
//! `value::expression`'s own `CheckedPackageEvaluation` trait impl for this
//! type (`call`, `evaluate`) reaches `check`-owned state through that same
//! `graph()` accessor, under its own separate, permitted
//! layer-5-depends-on-layer-3 edge -- not routed through this module, and
//! outside this module's own one-item `check`-core import count. A trait,
//! not an inherent impl: `CheckedPackage` is this crate's type, and an
//! inherent `impl CheckedPackage` outside its defining crate is E0116.
//!
//! `EmittedPackage`'s constructor ([`EmittedPackage::new`]) is the v2
//! emitter (`CheckedPackage` -> these bytes, C-03), ADR-011 T-8 (M-4,
//! #242): [`super::emit`], a sibling module of this one, so
//! it stays within this crate's `pub(super)` reach without being
//! reachable from outside `fsl-package` (ADR-013 O-02: the package name
//! comes from the checked manifest, never from a caller).

use alloc::collections::BTreeMap;
#[cfg(feature = "std")]
use alloc::collections::BTreeSet;
#[cfg(feature = "std")]
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
#[cfg(feature = "std")]
use std::sync::{PoisonError, RwLock};

use filament_semantic_value::node_table::{scoped, DebugTable, DebugWith, With};
#[cfg(feature = "std")]
use fsl_foundation::Code;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{AbstractionRefusal, AuthoredBinding, CheckedAbstractionRelation};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

/// The caller-owned ceiling of one `filament.checked-package/v2` emission
/// (FR-255 `emit.output_bytes`, FR-264 Behavior 5). It has no `Default`: the
/// outer configuration (`PackageEmissionLimits`) states the published default.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EmitLimits {
    /// Inclusive canonical byte count of one package (`emit.output_bytes`),
    /// used as given, including zero.
    pub output_bytes: u64,
    /// Work for one consuming-use metadata construction, across all roots.
    pub use_location_work_units: u64,
    /// Logical ownership for that producer's rows, copies and scratch data.
    pub use_location_storage: u64,
    /// The caller's I2 read limits for a read-back of this emission
    /// (`i2.*`), when the caller states them; `None` reads back under the
    /// bounded defaults.
    read: Option<crate::V2ReadLimits>,
}

#[cfg(feature = "std")]
impl EmitLimits {
    /// Limits of `output_bytes` canonical bytes.
    #[must_use]
    pub const fn new(output_bytes: u64) -> Self {
        Self {
            output_bytes,
            use_location_work_units: fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_WORK_UNITS,
            use_location_storage: fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_STORAGE,
            read: None,
        }
    }

    /// These limits carrying the caller's I2 read limits for any read-back
    /// of this emission (`i2.*`, FR-255): the clause-root lookup of a model
    /// check reads its own emission back under them, not under a fixed
    /// 16 MiB input bound.
    #[must_use]
    pub const fn with_read(mut self, read: crate::V2ReadLimits) -> Self {
        self.read = Some(read);
        self
    }

    /// The I2 read limits a read-back of this emission takes: the caller's,
    /// else the bounded defaults with no native-join storage.
    #[must_use]
    pub fn read_limits(self) -> crate::V2ReadLimits {
        self.read.unwrap_or_else(|| crate::V2ReadLimits::bounded(0))
    }

    /// These limits with `emit.output_bytes` set to `bound`.
    #[must_use]
    pub const fn with_output_bytes(mut self, bound: u64) -> Self {
        self.output_bytes = bound;
        self
    }

    /// State the original caller's independent producer allowances.
    #[must_use]
    #[implements("FR-255-AC-50")]
    pub const fn with_use_location_limits(mut self, work_units: u64, storage: u64) -> Self {
        self.use_location_work_units = work_units;
        self.use_location_storage = storage;
        self
    }

    /// An explicit finite ceiling of 2^32 bytes for a fixture. Public only
    /// under `test-support` (and in this crate's tests); a production entry
    /// states its own ceiling.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub const fn fixture() -> Self {
        Self::new(1 << 32)
    }

    /// The canonical encoder's byte ceiling for this emission.
    pub(crate) const fn canonical(self) -> filament_canonical::Limits {
        filament_canonical::Limits::new(self.output_bytes)
    }
}

/// FR-255: the `emit.output_bytes` setting.
#[cfg(feature = "std")]
impl fsl_foundation::SettingLimits for EmitLimits {
    fn bounds(&self) -> Vec<(fsl_foundation::Setting, u64)> {
        vec![
            (fsl_foundation::Setting::EmitOutputBytes, self.output_bytes),
            (
                fsl_foundation::Setting::EmitUseLocationWorkUnits,
                self.use_location_work_units,
            ),
            (
                fsl_foundation::Setting::EmitUseLocationStorage,
                self.use_location_storage,
            ),
        ]
    }

    fn set_bound(&mut self, setting: fsl_foundation::Setting, bound: u64) -> bool {
        match setting {
            fsl_foundation::Setting::EmitOutputBytes => self.output_bytes = bound,
            fsl_foundation::Setting::EmitUseLocationWorkUnits => {
                self.use_location_work_units = bound
            }
            fsl_foundation::Setting::EmitUseLocationStorage => self.use_location_storage = bound,
            _ => return false,
        }
        true
    }
}

#[cfg(feature = "std")]
use crate::emit::{Emission, EmitRefusal};

/// S4 in-process checked package (ADR-013 T-1): this package's own checked
/// declarations (a [`SourceCheckedGraph`], S3's stage output) plus the checked
/// dependency closure E4 names. Every field is private to this module
/// (ADR-011 §4); [`Self::link`] and [`Self::link_with`] are the only
/// constructors.
///
/// TC-244 row 2 (FR-087-AC-2): a `SourceCheckedGraph` never becomes a
/// `CheckedPackage` by any path other than the S4 link step -- in
/// particular, not by naming this struct's private fields directly from
/// outside `fsl-package`:
/// ```compile_fail,E0451
/// use fsl_package::CheckedPackage;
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
/// use fsl_package::CheckedPackage;
/// fn holds(package: CheckedPackage) -> CheckedPackage {
///     package
/// }
/// ```
///
/// TC-244 row 3: a wire-admitted `ImportView` has no conversion into a
/// `CheckedPackage`:
/// ```compile_fail,E0277
/// use fsl_package::CheckedPackage;
/// use fsl_semantics::library::ImportView;
/// fn forge(view: ImportView) -> CheckedPackage {
///     view.into()
/// }
/// ```
/// Its pair:
/// ```no_run
/// use fsl_package::CheckedPackage;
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
    selected_exact_identity_rows: Arc<(
        Vec<filament_contract_model::SelectedExactDeclarationRow>,
        Vec<filament_contract_model::SelectedExactFieldRow>,
    )>,
    #[cfg(feature = "std")]
    source_use_owner: Option<Arc<std::sync::Mutex<crate::UseEmissionBudget>>>,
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
    /// Each library of the closure as this package linked it: the emission
    /// that library held at the link. This package's bytes and every closure
    /// handed out with them come from these, so a library emitted again
    /// later changes neither. Keyed as `selections`.
    #[cfg(feature = "std")]
    dependency_emissions: BTreeMap<LibraryName, Arc<Emission>>,
    /// Identities named by this unit's imports. Kept separately because a
    /// direct identity may first be reached through another import's lock.
    /// Only `link_with` and the emitter read it, so it exists with `std`.
    #[cfg(feature = "std")]
    direct_imports: BTreeSet<LibraryName>,
    /// This package's latest checked emission, set only by the emitter
    /// ([`Self::remember_emission`]; the bytes stay the emitter's own
    /// output, ADR-013 O-02) so a package reached again, as a dependency or
    /// by another emit, is not emitted again. A successful binding, the one
    /// change a linked package takes, drops it.
    #[cfg(feature = "std")]
    emission: RwLock<Option<Arc<Emission>>>,
}

/// One library identity's selection in a package's resolved closure, and the
/// first dependency path that reached it (FR-307).
#[derive(Clone, Debug)]
pub struct ResolvedDependency {
    /// The selected checked package. One identity must resolve to one
    /// package in the graph, even when reached through a diamond.
    package: Arc<CheckedPackage>,
    /// How the first dependency path reached this selection: its first hop
    /// and the package that hop imports, which holds the rest of the path.
    path: DependencyPath,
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
enum DependencyPath {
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

/// One import the E4 link step binds (ADR-011 §4 dependency binding): the
/// library identity `L` an `import "L"` names and the dependency's checked
/// package compiled from its source.
#[cfg(feature = "std")]
#[derive(Clone, Debug)]
pub struct Import {
    /// Library identity `L` (ADR-015 D-3).
    pub identity: LibraryName,
    /// The dependency's checked package, compiled from source through S1 to
    /// S4 (ADR-015 D-1).
    pub package: Arc<CheckedPackage>,
}

/// Why the E4 link step built no package (ADR-011 §2.3: no partial output).
#[cfg(feature = "std")]
#[derive(Debug, thiserror::Error)]
pub enum LinkRefusal {
    /// The supplied preparation belongs to another original source check.
    #[error("source linking requires its original prepared source-use owner")]
    SourceUseOwnerRequired,
    /// The original owner could not retain its source capture grant.
    #[error("source capture grant could not be retained: {0}")]
    SourceCapture(EmitRefusal),
    /// An import names a different library than the emitted package declares.
    #[error("import {expected} resolves to package {actual}")]
    IdentityMismatch {
        /// The imported library name.
        expected: LibraryName,
        /// The package's own manifest name.
        actual: Box<str>,
    },
    /// FR-307 diamond rule: two dependency paths select one library
    /// identity with different canonical package bytes
    /// (`invalid_package`/`conflicting-definition`), listing both paths.
    #[error(
        "invalid_package/conflicting-definition: {} and {} select {identity} differently",
        display_path(&.selections[0].path(.identity)),
        display_path(&.selections[1].path(.identity))
    )]
    ConflictingDefinition {
        /// The library identity.
        identity: LibraryName,
        /// The earlier selection and its path, then the conflicting one.
        selections: Box<[ResolvedDependency; 2]>,
    },
    /// A dependency's complete v2 bytes could not be emitted: emission
    /// refused, or would omit nodes (ADR-011 §2.3 partial output).
    #[error("the dependency {identity} does not emit a complete package")]
    DependencyEmission {
        /// The library identity.
        identity: LibraryName,
        /// The emitter's refusal, or `None` when the emission omits nodes.
        refusal: Option<Box<EmitRefusal>>,
    },
}

#[cfg(feature = "std")]
impl LinkRefusal {
    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::SourceUseOwnerRequired => Code::RuntimeInvariant,
            Self::SourceCapture(refusal) => refusal.code(),
            Self::ConflictingDefinition { .. } | Self::IdentityMismatch { .. } => {
                Code::InvalidPackage
            }
            Self::DependencyEmission {
                refusal: Some(refusal),
                ..
            } => refusal.code(),
            Self::DependencyEmission { refusal: None, .. } => Code::UnsupportedProjection,
        }
    }

    /// The catalog cause, where the catalog names one.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::SourceUseOwnerRequired => None,
            Self::SourceCapture(refusal) => refusal.cause(),
            Self::ConflictingDefinition { .. } => Some("conflicting-definition"),
            Self::IdentityMismatch { .. } => None,
            Self::DependencyEmission { .. } => None,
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
                selected_exact_identity_rows: _,
            dependencies,
            selections,
            // Each is an emission of a dependency written above.
            #[cfg(feature = "std")]
                dependency_emissions: _,
            #[cfg(feature = "std")]
            direct_imports,
            #[cfg(feature = "std")]
            emission,
            #[cfg(feature = "std")]
                source_use_owner: _,
        } = self;
        let dependencies: BTreeMap<_, _> = dependencies
            .iter()
            .map(|(name, package)| (name, With(&**package, table)))
            .collect();
        let mut out = f.debug_struct("CheckedPackage");
        out.field("graph", &With(&**graph, table))
            .field("dependencies", &dependencies)
            .field("selections", selections);
        #[cfg(feature = "std")]
        out.field("direct_imports", direct_imports);
        #[cfg(feature = "std")]
        out.field(
            "emission",
            &RetainedEmission(
                emission
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .as_deref(),
                table,
            ),
        );
        out.finish()
    }
}

/// The retained emission, written into `table`.
#[cfg(feature = "std")]
struct RetainedEmission<'a>(Option<&'a Emission>, &'a DebugTable);

#[cfg(feature = "std")]
impl core::fmt::Debug for RetainedEmission<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let mut out = f.debug_tuple("Remembered");
        match self.0 {
            Some(emission) => out.field(&With(emission, self.1)),
            None => out.field(&format_args!("<none>")),
        };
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
    /// use fsl_package::CheckedPackage;
    /// fn forge(cst: fsl_cst::ParsedSource) -> CheckedPackage {
    ///     cst.into()
    /// }
    /// ```
    /// ```compile_fail,E0277
    /// use fsl_package::CheckedPackage;
    /// fn forge(source: String) -> CheckedPackage {
    ///     source.into()
    /// }
    /// ```
    /// The same restriction stated the other way: `link` itself takes no
    /// type but `SourceCheckedGraph`, so calling it directly with a raw CST node
    /// or a raw source string also fails to compile, not only the `.into()`
    /// spelling above.
    /// ```compile_fail,E0308
    /// use fsl_package::CheckedPackage;
    /// fn forge(cst: fsl_cst::ParsedSource) -> CheckedPackage {
    ///     CheckedPackage::link(cst)
    /// }
    /// ```
    /// ```compile_fail,E0308
    /// use fsl_package::CheckedPackage;
    /// fn forge(source: String) -> CheckedPackage {
    ///     CheckedPackage::link(source)
    /// }
    /// ```
    /// Their shared pair (this file's own doc, above, states why every
    /// `compile_fail` block here is paired): a real checked node, run
    /// through `check` and linked, does compile and succeed.
    /// ```no_run
    /// use fsl_package::CheckedPackage;
    /// use filament_exact::{NodeKey, PathSegment, Presence, ValueType};
    /// use fsl_semantics::check::PackageDeclarations;
    /// use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    /// use filament_semantic_value::declaration::{
    ///     CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
    /// };
    /// fn build(
    ///     source: fsl_foundation::source::provenance::RawSourceRef,
    /// ) -> CheckedPackage {
    ///     let key = NodeKey::new(
    ///         "test/package",
    ///         vec![PathSegment::Text("Marker".to_owned())],
    ///         0,
    ///     )
    ///     .expect("the fixture type has a structural key");
    ///     let mut declarations =
    ///         PackageDeclarations::new(source, "test/package", filament_semantic_value::identity_limits::IdentityLimits::default());
    ///     declarations.types = TypeEnvironment::new(
    ///         [CompositeDeclaration::new(
    ///             key,
    ///             "Marker",
    ///             CompositeShape::Record(vec![FieldDeclaration::new(
    ///                 "ready",
    ///                 ValueType::Boolean,
    ///                 Presence::Required,
    ///             )]),
    ///         )],
    ///         [],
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
            selected_exact_identity_rows: graph.selected_exact_identity_handoff(),
            graph: Arc::new(graph),
            #[cfg(feature = "std")]
            source_use_owner: None,
            dependencies: BTreeMap::new(),
            selections: BTreeMap::new(),
            #[cfg(feature = "std")]
            dependency_emissions: BTreeMap::new(),
            #[cfg(feature = "std")]
            direct_imports: BTreeSet::new(),
            #[cfg(feature = "std")]
            emission: RwLock::new(None),
        }
    }

    /// Link a source graph with the exact owner its emissions run under.
    /// Source checking without this preparation remains valid for evaluation.
    /// Later emissions retain this owner's ledger prefix, native work/storage
    /// limits and cancellation identity. They do not reconstruct its allowance.
    ///
    /// # Errors
    /// Refuses an owner from another original source check.
    #[cfg(feature = "std")]
    #[implements("FSpec-FR-322-AC-665", "FSpec-FR-322-AC-666")]
    pub fn link_prepared(
        graph: SourceCheckedGraph,
        mut owner: crate::UseEmissionBudget,
    ) -> Result<Self, EmitRefusal> {
        if !owner.prepared_for(&graph) {
            return Err(EmitRefusal::SourceUseOwnerRequired);
        }
        let mut package = Self::link(graph);
        owner.reserve_source_grant()?;
        package.source_use_owner = Some(Arc::new(std::sync::Mutex::new(owner)));
        Ok(package)
    }

    /// The retained original owner, borrowed without rebuilding its allowance.
    #[cfg(feature = "std")]
    pub(crate) fn source_use_owner(
        &self,
    ) -> Option<&Arc<std::sync::Mutex<crate::UseEmissionBudget>>> {
        self.source_use_owner.as_ref()
    }

    /// Whether this package was linked from a prepared source owner, so that
    /// source emission must name an explicit operation.
    #[cfg(feature = "std")]
    #[must_use]
    pub fn has_original_source_operation(&self) -> bool {
        self.source_use_owner.is_some()
    }

    /// Explicitly resume the original source preparation/emission operation.
    /// Repeated passes keep its cumulative consumption and first denial.
    /// # Errors
    /// Refuses absent, foreign, or poisoned original ownership.
    #[cfg(feature = "std")]
    #[implements("FSpec-FR-322-AC-666")]
    pub fn original_source_operation(
        &self,
    ) -> Result<crate::SourceEmissionOperation<'_>, EmitRefusal> {
        crate::SourceEmissionOperation::original(self)
    }

    /// Open an independent caller-owned E4 operation by borrowing authenticated
    /// immutable source captures. Their original retention grant stays alive;
    /// this operation pays its own traversal, copies and retained output.
    /// # Errors
    /// Refuses absent/foreign capture ownership or rebinding a caller's owner.
    #[cfg(feature = "std")]
    #[implements("FSpec-FR-322-AC-666")]
    pub fn source_emission_operation<'a>(
        &'a self,
        owner: &'a mut crate::UseEmissionBudget,
    ) -> Result<crate::SourceEmissionOperation<'a>, EmitRefusal> {
        crate::SourceEmissionOperation::caller(self, owner)
    }

    /// The E4 link step with a dependency closure (ADR-011 §2.1 E4, §4
    /// dependency binding): `graph` linked with each import's checked
    /// package. The closure takes the imports and every dependency's own
    /// closure; two selections of one library name unify only when their
    /// canonical package bytes are equal (FR-307), else
    /// [`LinkRefusal::ConflictingDefinition`].
    /// A refusal yields no package. Each dependency emission the link makes
    /// runs under the caller's `emit` ceiling (`emit.output_bytes`).
    ///
    /// The package keeps each library's emission as it is at this link
    /// ([`Self::dependency_emission`]); two paths holding different bytes of
    /// one library are a [`LinkRefusal::ConflictingDefinition`].
    #[cfg(feature = "std")]
    #[implements("FR-640-AC-17")]
    pub fn link_with(
        graph: SourceCheckedGraph,
        imports: Vec<Import>,
        emit: EmitLimits,
    ) -> Result<Self, LinkRefusal> {
        let mut dependencies: BTreeMap<LibraryName, Arc<CheckedPackage>> = BTreeMap::new();
        let mut selections: BTreeMap<LibraryName, ResolvedDependency> = BTreeMap::new();
        let mut dependency_emissions = BTreeMap::new();
        let direct_imports = imports
            .iter()
            .map(|import| import.identity.clone())
            .collect();
        for import in imports {
            let linked = check_dependency_emission(&import, emit)?;
            let direct = ResolvedDependency {
                package: Arc::clone(&import.package),
                path: DependencyPath::Direct,
            };
            let transitive = import
                .package
                .selections
                .iter()
                .map(|(identity, resolved)| {
                    (
                        identity.clone(),
                        ResolvedDependency {
                            package: Arc::clone(&resolved.package),
                            path: DependencyPath::Via {
                                first: import.identity.clone(),
                                package: Arc::clone(&import.package),
                            },
                        },
                        import.package.dependency_emissions.get(identity).cloned(),
                    )
                });
            let entries: Vec<_> = core::iter::once((import.identity.clone(), direct, Some(linked)))
                .chain(transitive)
                .collect();
            for (identity, resolved, linked) in entries {
                unify(
                    &mut selections,
                    &mut dependency_emissions,
                    identity,
                    resolved,
                    linked,
                )?;
            }
            dependencies.insert(import.identity, import.package);
        }
        Ok(Self {
            selected_exact_identity_rows: graph.selected_exact_identity_handoff(),
            graph: Arc::new(graph),
            source_use_owner: None,
            dependencies,
            selections,
            dependency_emissions,
            direct_imports,
            emission: RwLock::new(None),
        })
    }

    /// Link imports and retain the owner of this original prepared source check.
    ///
    /// # Errors
    /// Preserves ordinary linking failures. A caller must prepare this exact graph.
    #[cfg(feature = "std")]
    #[implements("FSpec-FR-322-AC-665", "FSpec-FR-322-AC-666")]
    pub fn link_with_prepared(
        graph: SourceCheckedGraph,
        imports: Vec<Import>,
        emit: EmitLimits,
        mut owner: crate::UseEmissionBudget,
    ) -> Result<Self, LinkRefusal> {
        if !owner.prepared_for(&graph) {
            return Err(LinkRefusal::SourceUseOwnerRequired);
        }
        let mut package = Self::link_with(graph, imports, emit)?;
        owner
            .reserve_source_grant()
            .map_err(LinkRefusal::SourceCapture)?;
        package.source_use_owner = Some(Arc::new(std::sync::Mutex::new(owner)));
        Ok(package)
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
    ) -> Result<(), Vec<AbstractionRefusal>> {
        self.bind_abstraction_at(bindings, Vec::new())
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
    ) -> Result<(), Vec<AbstractionRefusal>> {
        SourceCheckedGraph::bind_abstraction(&mut self.graph, bindings, sites)?;
        #[cfg(feature = "std")]
        {
            self.emission = RwLock::new(None);
        }
        Ok(())
    }

    /// FR-304: this package's checked abstraction relation, when it declares
    /// one.
    pub fn abstraction(&self) -> Option<&CheckedAbstractionRelation> {
        self.graph.abstraction()
    }

    /// Records `emission`, the emitter's output for this package. Only the
    /// emitter calls this (ADR-013 O-02).
    #[cfg(feature = "std")]
    #[implements("FR-640-AC-16")]
    pub(crate) fn remember_emission(&self, emission: &Emission) {
        *self
            .emission
            .write()
            .unwrap_or_else(PoisonError::into_inner) = Some(Arc::new(emission.clone()));
    }

    /// This package's emission, if it has been emitted.
    #[cfg(feature = "std")]
    pub fn remembered_emission(&self) -> Option<Arc<Emission>> {
        self.emission
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    /// The name the emitter used for this package, if it was
    /// emitted through `emit` without clock selections, which
    /// record the emission: the identity Contract IR's admission of those
    /// bytes declares. A package emitted only with caller-placed regions has
    /// none.
    #[cfg(feature = "std")]
    pub fn emitted_package_name(&self) -> Option<&str> {
        // Every emission of a package declares its graph's package name.
        self.remembered_emission()
            .map(|_| self.graph.checked().package_name())
    }

    /// The emission of the library `identity` of this package's closure that
    /// this package linked. A later emission of that library does not change
    /// it.
    #[cfg(feature = "std")]
    #[implements("FR-640-AC-17")]
    pub fn dependency_emission(&self, identity: &LibraryName) -> Option<&Emission> {
        self.dependency_emissions.get(identity).map(AsRef::as_ref)
    }

    /// [`Self::dependency_emission`], with that library's checked graph.
    #[cfg(feature = "std")]
    pub(crate) fn linked_dependency(
        &self,
        identity: &LibraryName,
    ) -> Option<(&SourceCheckedGraph, &Emission)> {
        let selected = self.selections.get(identity)?;
        Some((&selected.package.graph, self.dependency_emission(identity)?))
    }

    /// The checker-side record of this package (S3's stage output) -- the
    /// delegation point FR-087-AC-9/TC-256 names: every check-owned-type
    /// accessor a consumer needs is reached through this method, not by
    /// `fsl-package` re-declaring or re-importing `check`'s types itself.
    /// No shipped `fsl-eval` module calls it (FR-060 T12-H).
    pub fn checker_record(&self) -> &SourceCheckedGraph {
        &self.graph
    }

    /// TEMPORARY (QSL-4446): [`Self::checker_record`] under its earlier
    /// name, removed once no crate calls it.
    pub fn graph(&self) -> &SourceCheckedGraph {
        &self.graph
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

    /// The clock declaration table validated before S3 publication.
    pub fn clock_declaration_table(
        &self,
    ) -> &fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable {
        self.graph.clock_declaration_table()
    }

    /// The packages an admission of this package's observations
    /// re-normalizes, with the clock declaration table.
    pub fn model_inputs(&self) -> fsl_semantics::model::observation::ModelSelections<'_> {
        self.graph.model_inputs()
    }

    /// The model-intake declaration and field rows, validated against the IR
    /// package admitted from this package's selected documents, charged to
    /// the caller's `budget`. Contract IR rows are no part of the checked
    /// graph (FR-400-AC-1).
    ///
    /// # Errors
    ///
    /// The projection's own refusal of a row or of the budget.
    #[cfg(feature = "std")]
    pub fn selected_exact_identities(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<
        filament_contract_model::SelectedExactIdentities,
        filament_contract_model::ExactTypeProjectionError,
    > {
        fsl_semantics::model::intake::selected_exact_identities_from_rows(
            package,
            &self.selected_exact_identity_rows.0,
            &self.selected_exact_identity_rows.1,
            budget,
        )
    }

    /// The model-intake declaration rows this package holds.
    #[cfg(feature = "std")]
    pub fn selected_exact_declaration_rows(
        &self,
    ) -> &[filament_contract_model::SelectedExactDeclarationRow] {
        &self.selected_exact_identity_rows.0
    }

    /// The model-intake record-field rows this package holds.
    #[cfg(feature = "std")]
    pub fn selected_exact_field_rows(&self) -> &[filament_contract_model::SelectedExactFieldRow] {
        &self.selected_exact_identity_rows.1
    }

    /// The in-process evaluation view tied to this linked package.
    pub fn evaluation_view(&self) -> crate::evaluation_view::AdmittedEvaluationView<'_> {
        crate::evaluation_view::AdmittedEvaluationView::in_process(self)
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

/// The imported package's emission, checked to hold complete bytes under the
/// imported library name. A remembered emission is reused when available.
#[cfg(feature = "std")]
fn check_dependency_emission(
    import: &Import,
    emit: EmitLimits,
) -> Result<Arc<Emission>, LinkRefusal> {
    let emission = match import.package.remembered_emission() {
        Some(emission) => emission,
        None => Arc::new(
            if import.package.source_use_owner().is_some() {
                import
                    .package
                    .original_source_operation()
                    .and_then(|mut operation| operation.emit(&crate::EmitRequest::new(emit)))
            } else {
                crate::emit(&import.package, &crate::EmitRequest::new(emit))
            }
            .map_err(|refusal| LinkRefusal::DependencyEmission {
                identity: import.identity.clone(),
                refusal: Some(Box::new(refusal)),
            })?,
        ),
    };
    if !emission.omitted().is_empty() {
        return Err(LinkRefusal::DependencyEmission {
            identity: import.identity.clone(),
            refusal: None,
        });
    }
    if emission.package().name() != import.identity.as_str() {
        return Err(LinkRefusal::IdentityMismatch {
            expected: import.identity.clone(),
            actual: emission.package().name().into(),
        });
    }
    Ok(emission)
}

/// A dependency path written `a -> b -> c`.
#[cfg(feature = "std")]
fn display_path(path: &[LibraryName]) -> String {
    path.iter()
        .map(LibraryName::as_str)
        .collect::<Vec<_>>()
        .join(" -> ")
}

/// Add one library of the closure: its selection, and the emission it was
/// linked at. One identity reached twice unifies only when both hold the same
/// canonical bytes (FR-307).
#[cfg(feature = "std")]
#[implements("FR-640-AC-17")]
fn unify(
    selections: &mut BTreeMap<LibraryName, ResolvedDependency>,
    emissions: &mut BTreeMap<LibraryName, Arc<Emission>>,
    identity: LibraryName,
    resolved: ResolvedDependency,
    linked: Option<Arc<Emission>>,
) -> Result<(), LinkRefusal> {
    if let Some(existing) = selections.get(&identity) {
        let held = emissions.get(&identity).map(|held| held.package().bytes());
        return if held == linked.as_deref().map(|linked| linked.package().bytes()) {
            Ok(())
        } else {
            Err(LinkRefusal::ConflictingDefinition {
                selections: Box::new([existing.clone(), resolved]),
                identity,
            })
        };
    }
    if let Some(linked) = linked {
        emissions.insert(identity.clone(), linked);
    }
    selections.insert(identity, resolved);
    Ok(())
}

/// S4 wire output (ADR-013 T-1): canonical checked-package/v2 bytes and
/// the manifest package name (FR-087-AC-8/TC-247: the only `EmittedPackage`).
///
/// A caller cannot supply a forged name or bytes: both fields are private,
/// and this type's own (`pub(super)`) constructor is crate-local --
/// naming this struct's private fields directly from outside `fsl-package`
/// (ADR-013 O-02) does not compile:
/// ```compile_fail,E0451
/// use fsl_package::EmittedPackage;
/// let forged = EmittedPackage {
///     bytes: Vec::new(),
///     name: todo!(),
/// };
/// ```
///
/// filament:canonical
#[cfg(feature = "std")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmittedPackage {
    bytes: Arc<Vec<u8>>,
    identity: filament_contract_model::ContractSourceV1,
}

#[cfg(feature = "std")]
impl EmittedPackage {
    /// The v2 emitter's crate-local constructor (ADR-011 T-8, M-4).
    /// The encoder writes canonical bytes under `name`, locked by `lock`; an
    /// encoding refusal is returned as `E`. External callers cannot construct this type.
    pub(super) fn new<E>(
        name: &str,
        lock: &filament_contract_model::CheckedPackageLockV2,
        encode: impl FnOnce(&str) -> Result<Vec<u8>, E>,
    ) -> Result<Self, E> {
        let mut bytes = encode(name)?;
        // The encoder grows its buffer; the package keeps only the bytes.
        bytes.shrink_to_fit();
        Ok(Self {
            bytes: Arc::new(bytes),
            identity: filament_contract_model::ContractSourceV1 {
                name: name.into(),
                lock: lock.clone(),
            },
        })
    }

    /// The emitted `filament.checked-package/v2` bytes.
    pub fn bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// The package name these bytes declare.
    pub fn name(&self) -> &str {
        &self.identity.name
    }

    /// The `{name, lock}` identity these bytes declare.
    #[ix_trace_rs::implements("FR-267-AC-38")]
    pub fn identity(&self) -> &filament_contract_model::ContractSourceV1 {
        &self.identity
    }
}

/// A chain of `length` packages over one empty checked graph, each
/// depending on the next under a distinct library name: the shape a
/// `length`-long library import chain links to, for the stack-depth tests.
#[cfg(test)]
#[cfg(feature = "std")]
pub(crate) fn dependency_chain(length: usize) -> CheckedPackage {
    use filament_exact::{NodeKey, PathSegment, Presence, ValueType};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
    };
    use fsl_semantics::check::PackageDeclarations;
    static GRAPH: std::sync::OnceLock<Arc<SourceCheckedGraph>> = std::sync::OnceLock::new();
    let graph = Arc::clone(GRAPH.get_or_init(|| {
        let source = fsl_foundation::Source::read(
            fsl_foundation::SourceIdentity::new("a", "u"),
            "u".to_owned(),
            b"",
            0,
        )
        .expect("an empty source reads")
        .reference()
        .clone();
        let marker = NodeKey::new(
            "test/package",
            vec![PathSegment::Text("Marker".to_owned())],
            0,
        )
        .expect("the fixture type has a structural key");
        let mut declarations = PackageDeclarations::new(
            source,
            "test/package",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = TypeEnvironment::new(
            [CompositeDeclaration::new(
                marker,
                "Marker",
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "ready",
                    ValueType::Boolean,
                    Presence::Required,
                )]),
            )],
            [],
        )
        .expect("the minimal type fixture is admitted");
        Arc::new(
            declarations
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_semantics::check::test_support::ZeroRewardEvaluator,
                )
                .expect("the minimal package checks"),
        )
    }));
    (0..length).fold(
        CheckedPackage {
            graph: Arc::clone(&graph),
            selected_exact_identity_rows: graph.selected_exact_identity_handoff(),
            source_use_owner: None,
            dependencies: BTreeMap::new(),
            selections: BTreeMap::new(),
            dependency_emissions: BTreeMap::new(),
            direct_imports: BTreeSet::new(),
            emission: RwLock::new(None),
        },
        |dependency, link| CheckedPackage {
            graph: Arc::clone(&graph),
            selected_exact_identity_rows: graph.selected_exact_identity_handoff(),
            source_use_owner: None,
            dependencies: BTreeMap::from([(
                LibraryName::new(format!("test/chain-{link}")).expect("a library identity"),
                Arc::new(dependency),
            )]),
            selections: BTreeMap::new(),
            dependency_emissions: BTreeMap::new(),
            direct_imports: BTreeSet::new(),
            emission: RwLock::new(None),
        },
    )
}

/// As [`dependency_chain`], but every package also carries a selection of the
/// package below it, whose path hop holds that package.
#[cfg(test)]
#[cfg(feature = "std")]
pub(crate) fn dependency_chain_with_selections(length: usize) -> CheckedPackage {
    let mut chain = dependency_chain(0);
    for link in 0..length {
        let below = Arc::new(chain);
        let mut package = dependency_chain(0);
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
        let chain = dependency_chain(100_000);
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
    /// it, read back through `CheckedPackage::graph().resolve_declaration`
    /// (FR-088-AC-2, ADR-013 O-04: "Consumers read the correspondence from
    /// the `CheckedPackage`"). It lives here, in layer-4 `fsl-package`: a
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
        let NormalizeOutcome::Completed(view) =
            normalize(&domain_package, ModelNormalizationLimits::UNLIMITED)
        else {
            panic!("the one-type domain package normalizes");
        };
        let a = view.type_identities()[&declaration].clone();
        let span = fsl_foundation::Span { start: 0, end: 0 };
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "test/package",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types =
            TypeEnvironment::new([], [ObjectTypeDeclaration::new(a, "M::A", vec![])])
                .expect("one object type admits");
        declarations.models =
            vec![AdmittedModel::new(&domain_package, &view).expect("the view is its own")];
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
        let other = filament_exact::NodeKey::new(
            "test/package",
            vec![filament_exact::PathSegment::Text("missing".into())],
            0,
        )
        .expect("a structural node key");
        assert_eq!(package.checked().resolve_declaration(&other), None);
    }

    /// The emitted name comes from the required package manifest name.
    #[trace("TC-253", "FR-087-AC-3")]
    #[test]
    fn emitted_package_retains_declared_name() {
        const TEXT: &[u8] = b"function f using v(): Boolean pure { true }";
        let source = fsl_semantics::check::admitted_source(
            fsl_foundation::SourceIdentity::new("a", "u"),
            TEXT,
        );
        let mut declarations = PackageDeclarations::new(
            source.clone(),
            "test/package",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = vec![fsl_forms::FunctionDeclaration::new(
            "f",
            Vec::new(),
            fsl_forms::TypeForm::builtin(
                fsl_forms::BuiltinType::Boolean,
                fsl_foundation::Span { start: 0, end: 0 },
            ),
            None,
            fsl_forms::Expression::boolean(true),
        )];
        let graph = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("a constant function checks");
        let whole_unit = move |_: &_| {
            fsl_foundation::source::provenance::SourceRegion::new(
                source.clone(),
                0,
                TEXT.len() as u64,
            )
            .ok()
        };
        let lock = crate::emit::emit(
            &CheckedPackage::link(graph),
            &crate::EmitRequest::new(crate::EmitLimits::fixture()).regions(&whole_unit),
        )
        .expect("the package emits")
        .package()
        .identity()
        .lock
        .clone();
        let emitted = EmittedPackage::new("test/package", &lock, |_| {
            Ok::<_, core::convert::Infallible>(vec![1, 2, 3])
        })
        .expect("the encoder is infallible");
        assert_eq!(emitted.name(), "test/package");
        assert_eq!(emitted.bytes(), [1, 2, 3]);
    }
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
        budget: &mut dyn fsl_semantics::model::footprint::FootprintBudget,
    ) -> Result<Option<Vec<usize>>, fsl_semantics::model::footprint::FootprintDerivationError> {
        self.graph
            .footprint_dispatch_functions_with_budget(application, budget)
    }
}
