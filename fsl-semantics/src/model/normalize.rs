// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-150 model normalization: phases 1 (decode), 2 (qualify), 3 (inherit),
//! 4 (`filament.model.normalize.subset/v2` and `filament.model.normalize.redefine/v2`,
//! explicit subsetting and member redefinition) and 5 (canonicalize).
//!
//! # Identity chains through the parents
//!
//! An effective declaration's identity binds its own content and the
//! identity of each direct parent (`model-complete.md`, "Chain-link
//! derivation"). A type's derivation is its qualify fact and one `inherit`
//! fact per direct supertype, linked to that supertype's identity. A member
//! `(T, m)` holds a qualify fact when `T` declares it, one `inherit` fact
//! per direct supertype of `T` that has the member, linked to that
//! supertype's member, and its phase-4 subset and redefine facts. A fact
//! states one edge or one relation between original declarations; the path
//! from `T` to an owner is the sequence of links, and the expansion into
//! path form is [`crate::model::links::Links::expand`], never encoded here.
//! So retained facts and work units are linear in
//! the effective types plus the direct edges, not in the number of ancestor
//! paths, and a diamond lattice with exponentially many paths is walked once
//! per edge.
//!
//! # Order of work
//!
//! `build` charges the meter inside each phase as it works, in
//! `value-accounting.md`'s charge order, and stops at the first denied
//! charge, so the limits bound the work normalization does, not only what it
//! admits.
//!
//! - Phase 2 charges one `normalize.fact` per qualify fact.
//! - Phase 3 places the types by a topological pass over the direct
//!   supertype edges (no recursion, so any chain depth runs on a small
//!   stack). Each edge of a placed type charges one `normalize.cycle-check`
//!   (`L = 1`) and one `normalize.fact`, and counts one step against
//!   `ancestor_steps`, however many paths reach its target. Members follow:
//!   each type's segment of rows is the linear merge of its parents'
//!   segments and its directly declared members, parents first, charging one
//!   `normalize.fact` per inherit fact.
//! - A type on or below a supertype cycle is not placed. Only those types
//!   are explored by path (`cycle_walk`), charging each extension its
//!   path length, to report the cycles; an acyclic package never pays it. A
//!   closing edge (TC-196 R01) refuses `specialization-cycle` once at each
//!   declaration on the cycle, deduplicated by edge set, once every phase 2/3
//!   charge has admitted.
//! - Phase 4 classifies each redefining property once, then walks each
//!   type's ancestors for the ones that reach it; nothing is retained per
//!   (type, redefiner) pair. It prices every redefinition and subset, charges every
//!   `normalize.redefinition-check`, phase-4 `normalize.fact` and
//!   `normalize.conflict-check` (`m + r` and `Σ (c − 1) × f(o)` work units,
//!   `f(o)` the retained type facts of `o`), and only then resolves any
//!   dominance contest. Dominance asks only whether one owner descends from
//!   another, answered on demand for the owners of a contested group by
//!   `Lineage`; no ancestor closure is built for every type. Every
//!   refusal a stage exposes is reported together, in charge order, when its
//!   charges have admitted (`value-accounting.md:505-511`).
//! - Phase 5 charges `normalize.declaration` for every declaration, by
//!   count, then forms the object universes and the view. The view keeps one
//!   compact row per declaration (`view_rows`): the rows are already in
//!   effective-identity order, and an identity is read out of a row, not
//!   stored in it.
//!
//! This engine takes a [`DomainPackage`] value the caller constructs; it holds
//! no ambient registry. Every identity is the structural key of a
//! preimage built here, replayed exactly for the same [`DomainPackage`] and
//! [`ModelNormalizationLimits`] -- the same inputs always retrace the same
//! derivation.
//!
//! Phase 4 covers TC-195 N06's field members' and operation members' own
//! explicit `redefines` property (`model-complete.md`), resolved by the same
//! proper-descendant dominance FR-151 dispatch later reuses (a redefining
//! owner that is a proper descendant of every other contesting owner wins
//! outright; two or more undominated owners refuse `derivation-conflict`).
//! `subset/v2` derives one fact on `(T, s)` per `subsets` entry of each field
//! `s` whose owner is `T` or a supertype of `T`, with inputs `[s, t]`.
//! Subsetting derives no replacement member, so it never conflicts with
//! redefinition and hides nothing. A phase-4 fact orders by inputs, then by
//! rule identity bytes (`redefine/v2` before `subset/v2`). The subsetting type
//! axis is checked by `crate::model::conformance` and the runtime
//! `binding.subset-value` check (`subsetting-violation`) by FR-153, not here.
//! Phase 2 also qualifies relationship and systems members at their resolved
//! owners; connections and allocations retain one fact per end, source first.
//!
//! `normalize.redefinition-check` charges `m + r` once per redefining member
//! in the entire domain package, ascending by the member's key, where `m` is
//! the number of the owning type's effective members and `r` the count of
//! redefining members already checked. `normalize.conflict-check` charges
//! `Σ (c − 1) × f(o)` per (effective type, redefined member) reached by
//! `c >= 2` redefiners, summed once per redefining edge. Phase 4 runs only
//! once every phase 2/3 charge is admitted, so a refusal never hides a
//! charge a later stage owes.
#![allow(
    clippy::large_enum_variant,
    reason = "cold refusal path; ModelRefusalCause carries DeclarationKeys inline"
)]
#![allow(
    clippy::result_large_err,
    reason = "cold refusal path; ModelRefusalCause carries DeclarationKeys inline for typed model-admission failures"
)]

use filament_semantic_value::catalog::render_identity;
use ix_trace_rs::implements;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet};
use std::sync::Arc;

use crate::model::accounting::{
    Charge, ModelNormalizationLimits, NormalizationChargePoint, NormalizationIncomplete,
    NormalizationLimitKind, NormalizationMeter,
};
use crate::model::domain_package::{
    DomainPackage, DomainPackageRecord, Multiplicity, NativeValueType, PopulationRecord,
    ScalarValueDomain, ValueTypeRef,
};
use crate::model::index::{DeclIdx, ModelIndex, RecordIndex};
use crate::model::key::{effective_id_of, EffectiveDeclarationPreimage, EffectiveId};
use crate::model::view_declarations::{Declarations, StoredDeclarations};
use crate::model::view_rows::{Row, RowStore, Segment, StoredFact};
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::{length_amount, Cancel, Presence};
use fsl_foundation::diagnostic::{Code, JsonPointer};

/// Re-exported from [`crate::model::refusal`] (#141 finding 4): that module
/// is lower-level than this one so [`crate::model::key`] can depend on the
/// cause type without a cycle. This path is unchanged for every caller.
pub use crate::model::refusal::{
    EffectiveParameterType, IntakeLimit, MemberPath, MemberRoot, ModelRefusalCause,
    OfferedSelection, OwnedMemberPath,
};

/// A refusal FR-150 normalization returns for a real defect (never a
/// resource limit; see [`NormalizationIncomplete`] for that).
///
/// filament:canonical
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelRefusal {
    /// The stable top-level code.
    pub code: Code,
    /// The FR-150-specific cause tag (#141: a closed enum, not a bare
    /// string literal constructed independently at each call site).
    pub cause: ModelRefusalCause,
    /// A human-readable detail naming the offending declaration(s).
    pub detail: String,
}

impl ModelRefusal {
    /// ADR-013 O-17 (FR-090-AC-8): this refusal's catalog code, its cause's
    /// own [`ModelRefusalCause::catalog_code`]. Reads the cause alone, never
    /// the native-v1 `code` (ADR-013 R-09).
    pub fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        self.cause.catalog_code()
    }

    /// FR-090 `lookup`: a reference of type `actual` does not conform to the
    /// queried type `required` (`ill_typed`/`type-mismatch`).
    pub fn type_mismatch(actual: String, required: String) -> Self {
        Self {
            code: Code::IllTyped,
            cause: ModelRefusalCause::TypeMismatch,
            detail: format!("{actual} does not conform to {required}"),
        }
    }

    /// FR-090 `lookup` with absence `Refused`: `key`, an object identity's
    /// bytes, names no member of the population `binding`.
    pub fn absent_key(binding: String, key: Vec<u8>) -> Self {
        let display = render_identity(&key);
        Self {
            code: Code::InvalidRuntimeInput,
            cause: ModelRefusalCause::AbsentKey { binding, key },
            detail: format!("{display} is not a member of the bound population"),
        }
    }
}

/// A non-empty [`ModelRefusal`] list (L1 finding, PR #228 review):
/// `value-accounting.md:505-511`'s "every refusal that work exposes is
/// reported, in charge order, when its stage ends" means a real defect
/// always exposes at least one refusal -- checked by the compiler at
/// construction (a `first` refusal plus the `rest`, not a bare
/// `Vec<ModelRefusal>` a caller could pass empty), not merely documented as
/// the previous `Vec<ModelRefusal>` shape left it. Supports every read a
/// charge-order assertion needs -- `Index<usize>`, `iter`/`IntoIterator`
/// (both by value and by reference), and `len` -- and compares equal to a
/// plain `Vec<ModelRefusal>` of the same refusals in the same order (in
/// either direction), so existing charge-order assertions read and compare
/// it exactly as before. Not `Deref<Target = [ModelRefusal]>`: `first` and
/// `rest` are two separate fields, not one contiguous allocation, so there
/// is no real `&[ModelRefusal]` to hand back without first materializing an
/// owned copy.
#[derive(Clone, Eq, PartialEq)]
pub struct Refusals {
    first: ModelRefusal,
    rest: Vec<ModelRefusal>,
}

impl Refusals {
    /// Builds this type directly from its own non-empty shape: a `first`
    /// refusal a caller already has in hand, plus the `rest` in original
    /// order. The only public production constructor (M2 finding, PR #228
    /// round 2 review) -- unlike the previous sole `from_vec`, this cannot be
    /// called with an empty collection at all, so there is nothing left to
    /// panic over.
    pub fn new(first: ModelRefusal, rest: Vec<ModelRefusal>) -> Self {
        Self { first, rest }
    }

    /// Splits a non-empty `Vec` into this type's own `first`/`rest` shape --
    /// the shape every crate-internal producer already builds. Panics on an
    /// empty `Vec`: every real producer already has at least one refusal in
    /// hand (this type's own doc). Test-only (M2 finding, PR #228 round 2
    /// review): a fixture builds its expected refusals as a plain `Vec` far
    /// more often than as a `first`/`rest` pair, and a test's own panic on an
    /// empty fixture is a fixture bug worth failing loudly on, not a
    /// production caller's concern -- production code builds a `Refusals`
    /// through [`Self::new`] or [`TryFrom`] instead, neither of which can
    /// panic. Follows `DeclarationKey::fixture`'s identical
    /// `test`/`test-support` gate.
    #[cfg(any(test, feature = "test-support"))]
    pub fn from_vec(refusals: Vec<ModelRefusal>) -> Self {
        let mut iter = refusals.into_iter();
        let first = iter
            .next()
            .expect("Refusals::from_vec called with an empty Vec");
        Self {
            first,
            rest: iter.collect(),
        }
    }

    /// The number of refusals (always at least one).
    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize {
        1 + self.rest.len()
    }

    /// Every refusal, in original order.
    pub fn iter(&self) -> impl Iterator<Item = &ModelRefusal> {
        std::iter::once(&self.first).chain(self.rest.iter())
    }

    /// The first refusal by value, discarding the rest -- for a caller whose
    /// own outcome shape (like FR-153 admission's `AdmissionOutcome::Refused`)
    /// surfaces only one refusal (M2 finding, PR #228 round 2 review): a
    /// guaranteed-present read with no `.expect()` of its own, since
    /// `Refusals` is non-empty by construction.
    pub fn into_first(self) -> ModelRefusal {
        self.first
    }
}

impl From<ModelRefusal> for Refusals {
    fn from(refusal: ModelRefusal) -> Self {
        Self::new(refusal, Vec::new())
    }
}

/// [`Refusals::new`]'s own empty-collection counterpart: `TryFrom<Vec<_>>`
/// fails, rather than panics, on an empty `Vec` (M2 finding, PR #228 round 2
/// review) -- for a caller that already holds a `Vec` and does not know,
/// until it checks, whether it is empty.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EmptyRefusals;

impl TryFrom<Vec<ModelRefusal>> for Refusals {
    type Error = EmptyRefusals;

    fn try_from(refusals: Vec<ModelRefusal>) -> Result<Self, EmptyRefusals> {
        let mut iter = refusals.into_iter();
        let first = iter.next().ok_or(EmptyRefusals)?;
        Ok(Self {
            first,
            rest: iter.collect(),
        })
    }
}

impl std::fmt::Debug for Refusals {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl PartialEq<Vec<ModelRefusal>> for Refusals {
    fn eq(&self, other: &Vec<ModelRefusal>) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}

impl PartialEq<Refusals> for Vec<ModelRefusal> {
    fn eq(&self, other: &Refusals) -> bool {
        other == self
    }
}

impl IntoIterator for Refusals {
    type Item = ModelRefusal;
    type IntoIter =
        std::iter::Chain<std::iter::Once<ModelRefusal>, std::vec::IntoIter<ModelRefusal>>;
    fn into_iter(self) -> Self::IntoIter {
        std::iter::once(self.first).chain(self.rest)
    }
}

impl<'a> IntoIterator for &'a Refusals {
    type Item = &'a ModelRefusal;
    type IntoIter =
        std::iter::Chain<std::iter::Once<&'a ModelRefusal>, std::slice::Iter<'a, ModelRefusal>>;
    fn into_iter(self) -> Self::IntoIter {
        std::iter::once(&self.first).chain(self.rest.iter())
    }
}

impl std::ops::Index<usize> for Refusals {
    type Output = ModelRefusal;
    fn index(&self, index: usize) -> &ModelRefusal {
        if index == 0 {
            &self.first
        } else {
            &self.rest[index - 1]
        }
    }
}

/// The outcome of one normalization attempt.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NormalizeOutcome {
    /// Normalization completed within the given limits.
    Completed(EffectiveView),
    /// A real defect refused normalization outright; no effective view.
    /// `value-accounting.md:505-511`: "every refusal that work exposes is
    /// reported, in charge order, when its stage ends" -- every refusal a
    /// stage exposes is reported together, never only the first
    /// ([`Refusals`], L1 finding, PR #228 review).
    Refused(Refusals),
    /// A `ModelNormalizationLimitsV1` counter was exhausted; no effective view.
    Incomplete(NormalizationIncomplete),
}

/// One entry of an [`EffectiveView`]: `{effective_id, preimage}`, plus this
/// pass's own `visible` bit.
///
/// `visible` is never part of `preimage`'s identity bytes — the effective
/// view's serialized shape and every `filament.model.effective-view/v2`
/// identity this rung already ships (TC-195 N01/N02) are unchanged by phase
/// 4. A phase-4 redefinition contest can still mark an entry hidden: the
/// member is a real effective declaration FR-150 requires the view to
/// retain for provenance, but it lost the redefinition contest for its
/// (owner, original) key, so it is not the declaration a name resolves to.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ViewEntry {
    /// This declaration's computed identity.
    pub effective_id: EffectiveId,
    /// The preimage that identity was computed from.
    pub preimage: EffectiveDeclarationPreimage,
    /// Whether this declaration is the active one for its `(owner,
    /// original)` key. `false` only for a member phase 4 dominated away by
    /// a redefinition elsewhere reaching the same owner.
    pub visible: bool,
}

/// A `filament.model.effective-view/v2` result: every declaration selected by a
/// normalization rule, sorted ascending by effective identity, together with
/// the exact original inventory in the domain package it was normalized from.
///
/// Every field is private and [`normalize`]/[`normalize_shared`] are this
/// type's only constructors, so a view always carries the exact
/// [`DomainPackage`] its declarations, type identities and object universes
/// were computed from. A caller cannot pair a view with some other package:
/// population admission reads the package from the view itself, so
/// there is no second package whose correspondence to the view would need
/// checking or re-normalizing.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EffectiveView {
    /// The domain package this view was normalized from, together with the
    /// [`ModelIndex`] this normalization built over it. Shared,
    /// never copied, by every [`crate::model::population::PopulationBinding`]
    /// admitted against this view.
    index: Arc<ModelIndex>,
    /// Everything else normalization computed from the package.
    body: ViewBody,
}

/// What normalization computes for an [`EffectiveView`], apart from the
/// package itself. `build` produces this alone, so a normalization that is
/// refused or runs out of limits never copies or retains the package.
#[derive(Clone, Debug, Eq, PartialEq)]
struct ViewBody {
    /// Every effective declaration, ascending by [`EffectiveId`].
    declarations: StoredDeclarations,
    /// Every top-level declaration's effective identity, keyed by its
    /// original producer [`DeclarationKey`], and the reverse: exactly the
    /// `declarations` entries with no owner effective type. Derived from
    /// `declarations` at construction, so it adds no identity of its own.
    /// Shared, never copied, by every population binding admitted against
    /// the view.
    types: Arc<TypeCatalog>,
    /// The object universes this normalization produced, one per connected
    /// component of the object-type supertype graph (ADR-013 §8 OQ-E),
    /// ascending by each universe's own first root type identity
    /// (`value-accounting.md`:495).
    /// Non-empty by type: a domain package with no declared object type
    /// still gets one universe, with empty `root_types`. Not part of the
    /// view's own preimage (`wire`), so it adds no identity of its own.
    universes: ObjectUniverses,
    /// Every declared object type's position in `universes`: its own
    /// connected component's universe.
    universe_index_by_type: BTreeMap<DeclarationKey, usize>,
    /// Every `Population` record of the package, keyed by its own
    /// declaration key.
    populations: BTreeMap<DeclarationKey, PopulationEntry>,
    /// The limits this view was normalized under.
    limits: ModelNormalizationLimits,
}

/// Every declared type's effective identity, keyed both ways: by its
/// original producer [`DeclarationKey`], and by the [`EffectiveId`] a checked
/// `Reference<T>` carries for `T` (ADR-013 O-05). Built once per
/// normalization.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct TypeCatalog {
    by_key: BTreeMap<DeclarationKey, EffectiveId>,
    by_identity: BTreeMap<EffectiveId, DeclarationKey>,
}

impl TypeCatalog {
    fn new(by_key: BTreeMap<DeclarationKey, EffectiveId>) -> Self {
        let by_identity = by_key
            .iter()
            .map(|(key, identity)| (identity.clone(), key.clone()))
            .collect();
        Self {
            by_key,
            by_identity,
        }
    }

    /// Every declared type's effective identity, by producer key.
    pub(crate) fn by_key(&self) -> &BTreeMap<DeclarationKey, EffectiveId> {
        &self.by_key
    }

    /// The producer key of the declared type whose effective identity is
    /// `identity`.
    pub(crate) fn key_of(&self, identity: &EffectiveId) -> Option<&DeclarationKey> {
        self.by_identity.get(identity)
    }
}

/// One `Population` record of a view's package, with the position in the
/// view's universes of the universe its bindings are admitted into
/// (ADR-013 §8 OQ-E: its first member type's component, or the first
/// universe when it declares no member type).
#[derive(Clone, Debug, Eq, PartialEq)]
struct PopulationEntry {
    record: PopulationRecord,
    universe_index: usize,
}

/// A population declaration as an [`EffectiveView`] resolves it for
/// admission: the package's own record and the object universe its bindings
/// are admitted into.
#[derive(Clone, Copy, Debug)]
pub struct ViewPopulation<'a> {
    /// The package's own `Population` record.
    pub record: &'a PopulationRecord,
    /// The object universe this population's bindings are admitted into.
    pub universe: &'a ObjectUniverse,
}

/// A non-empty, ordered list of object universes: the first, then the rest.
#[derive(Clone, Debug, Eq, PartialEq)]
struct ObjectUniverses {
    first: ObjectUniverse,
    rest: Vec<ObjectUniverse>,
}

impl ObjectUniverses {
    /// The universe at `index` in ascending order, if any.
    fn get(&self, index: usize) -> Option<&ObjectUniverse> {
        match index.checked_sub(1) {
            None => Some(&self.first),
            Some(rest_index) => self.rest.get(rest_index),
        }
    }

    fn iter(&self) -> impl Iterator<Item = &ObjectUniverse> {
        std::iter::once(&self.first).chain(&self.rest)
    }
}

/// A resolved source member's element type and outer multiplicity.
pub(crate) type SourceMemberType = (ValueTypeRef, Multiplicity);
/// Resolved source operation parameter and result records.
pub(crate) type SourceOperationTypes = (Vec<SourceMemberType>, Option<SourceMemberType>);

impl EffectiveView {
    /// This source-model view with the exact member types resolved by the
    /// unit assembler. Source-object structural normalization runs before
    /// the unit's type namespace is complete; replacing only member value
    /// refs leaves every identity and derivation fact intact while rebuilding
    /// the index consumed by conformance.
    pub(crate) fn with_resolved_source_member_types(
        &self,
        fields: &BTreeMap<DeclarationKey, SourceMemberType>,
        operations: &BTreeMap<DeclarationKey, SourceOperationTypes>,
        reference_models: Vec<Arc<ModelIndex>>,
        spellings: Arc<crate::model::spelling::SourceSpellings>,
    ) -> Self {
        let mut package = self.domain_package().clone();
        for record in &mut package.records {
            match record {
                DomainPackageRecord::FieldMember(field) => {
                    if let Some((value_type, multiplicity)) = fields.get(&field.key) {
                        field.value_type = value_type.clone();
                        field.multiplicity = *multiplicity;
                    }
                }
                DomainPackageRecord::OperationMember(operation) => {
                    if let Some((parameters, result)) = operations.get(&operation.key) {
                        for (parameter, (value_type, multiplicity)) in
                            operation.parameters.iter_mut().zip(parameters)
                        {
                            parameter.value_type = value_type.clone();
                            parameter.multiplicity = *multiplicity;
                        }
                        if let (Some(result), Some((value_type, multiplicity))) =
                            (&mut operation.result, result)
                        {
                            result.value_type = value_type.clone();
                            result.multiplicity = *multiplicity;
                        }
                    }
                }
                _ => {}
            }
        }
        Self {
            index: Arc::new(
                ModelIndex::build(package)
                    .with_reference_models(reference_models)
                    .with_source_spellings(spellings),
            ),
            body: self.body.clone(),
        }
    }

    /// This view with each operation record's `has_body` set from `bodies`:
    /// true for an operation whose key is in it, false for every other
    /// (FR-103, FR-302). Only that flag changes, so no identity, record
    /// position or normalization charge does: the view is re-indexed over
    /// the same records.
    #[must_use]
    pub fn with_operation_bodies(&self, bodies: &BTreeSet<DeclarationKey>) -> Self {
        let mut package = self.domain_package().clone();
        for record in &mut package.records {
            if let DomainPackageRecord::OperationMember(operation) = record {
                operation.has_body = bodies.contains(&operation.key);
            }
        }
        Self {
            index: Arc::new(self.index.reindex(package)),
            body: self.body.clone(),
        }
    }

    /// The domain package this view was normalized from.
    pub fn domain_package(&self) -> &DomainPackage {
        self.index.package()
    }

    /// The shared [`ModelIndex`] over [`EffectiveView::domain_package`],
    /// built once by the normalization that produced this view.
    pub fn model_index(&self) -> &ModelIndex {
        &self.index
    }

    /// The shared handle to [`EffectiveView::model_index`], for a binding
    /// that keeps the index alive beyond this view.
    pub(crate) fn shared_model_index(&self) -> &Arc<ModelIndex> {
        &self.index
    }

    /// The shared handle to this view's type catalog, for a binding that
    /// reads it beyond this view.
    pub(crate) fn shared_type_catalog(&self) -> &Arc<TypeCatalog> {
        &self.body.types
    }

    /// The strict reader of this view's parent links, which expands the
    /// retained facts into path form on demand (FR-081).
    pub fn links(&self) -> Result<crate::model::links::Links<'_>, ModelRefusal> {
        crate::model::links::Links::new(self.declarations())
    }

    /// The model selection this view was normalized under.
    pub fn model_selection(&self) -> &DomainPackageRef {
        &self.domain_package().model_selection
    }

    /// The limits this view was normalized under: the caller's, as given,
    /// or [`ModelNormalizationLimits::default`]'s finite ceilings.
    pub fn effective_limits(&self) -> &ModelNormalizationLimits {
        &self.body.limits
    }

    /// Every effective declaration, ascending by [`EffectiveId`].
    pub fn declarations(&self) -> Declarations<'_> {
        self.body.declarations.view()
    }

    /// Every top-level declaration's effective identity, keyed by its
    /// original producer [`DeclarationKey`]; member declarations (those with
    /// an owner effective type) are excluded. This is the one
    /// `DeclarationKey` -> [`EffectiveId`] correspondence for declared types:
    /// FR-143's reference type component (ADR-013 O-05) and FR-153's
    /// population type catalog both read it. Normalization computes it once.
    pub fn type_identities(&self) -> &BTreeMap<DeclarationKey, EffectiveId> {
        self.body.types.by_key()
    }

    /// Every object universe this view's normalization produced, one per
    /// connected component of the object-type supertype graph (ADR-013 §8
    /// OQ-E), ascending by each universe's own first root type identity.
    /// Always yields at least one universe.
    pub fn object_universes(&self) -> impl Iterator<Item = &ObjectUniverse> {
        self.body.universes.iter()
    }

    /// `type_key`'s own object universe (ADR-013 §8 OQ-E): the universe of
    /// the connected component of the object-type supertype graph that
    /// contains `type_key`. `None` when `type_key` names no declared object
    /// type of the normalized domain package.
    pub fn object_universe_of(&self, type_key: &DeclarationKey) -> Option<&ObjectUniverse> {
        self.body
            .universe_index_by_type
            .get(type_key)
            .and_then(|index| self.body.universes.get(*index))
    }

    /// Borrow a declared object's universe with admission before every lookup
    /// visit and complete declaration-key comparison.
    ///
    /// # Errors
    /// Returns the caller's first work refusal unchanged.
    pub fn object_universe_with_work<E>(
        &self,
        type_key: &DeclarationKey,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<&ObjectUniverse>, E> {
        for (candidate, index) in &self.body.universe_index_by_type {
            work(1)?;
            if crate::model::key::declaration_equal_with_work(candidate, type_key, work)? {
                return Ok(self.body.universes.get(*index));
            }
        }
        Ok(None)
    }

    /// The first object universe, ascending by first root type identity:
    /// the sole universe of a domain package whose object-type supertype
    /// graph has exactly one connected component. A domain package with
    /// more than one component still yields a single universe here rather
    /// than refusing; callers that need a *specific* type's universe call
    /// [`EffectiveView::object_universe_of`], and callers that need every
    /// universe call [`EffectiveView::object_universes`].
    pub fn object_universe(&self) -> &ObjectUniverse {
        &self.body.universes.first
    }

    /// The `Population` record of this view's domain package declared under
    /// `key`, with the object universe its bindings are admitted into, or
    /// `None` when the package declares no population under `key`.
    pub fn population(&self, key: &DeclarationKey) -> Option<ViewPopulation<'_>> {
        let entry = self.body.populations.get(key)?;
        Some(ViewPopulation {
            record: &entry.record,
            universe: self.body.universes.get(entry.universe_index)?,
        })
    }

    /// Whether `declarations` is correctly sorted ascending by effective
    /// identity — TC-195 N10's `unsorted-view` mutation, "refused by the
    /// semantic check" over an already-constructed view (PR #140 F5).
    pub fn validate_order(&self) -> Result<(), ModelRefusal> {
        let mut previous: Option<EffectiveId> = None;
        for declaration in self.declarations() {
            let at = declaration.effective_id();
            if previous.as_ref().is_some_and(|previous| *previous > at) {
                return Err(ModelRefusal {
                    code: Code::InvalidModelBinding,
                    detail: format!(
                        "view declarations are not sorted ascending by effective identity at {at:?}"
                    ),
                    cause: ModelRefusalCause::UnsortedView { at },
                });
            }
            previous = Some(at);
        }
        Ok(())
    }
}

/// A `filament.model.object-universe/v2` result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObjectUniverse {
    /// The model selection this universe was normalized under.
    pub model_selection: DomainPackageRef,
    /// Every root effective type (no generalization ancestor) of this
    /// universe's own connected component of the object-type supertype
    /// graph (ADR-013 §8 OQ-E), ascending by [`EffectiveId`] -- never every
    /// root type in the domain package.
    pub root_types: Vec<EffectiveId>,
}

impl ObjectUniverse {
    /// This universe's structural identity: the node identity of its least
    /// root object type (FSpec FR-142's `UniverseId`).
    ///
    /// # Errors
    ///
    /// [`UniverseIdentityError::NoRootType`] for the empty universe of a
    /// package that declares no object type, and
    /// [`UniverseIdentityError::Key`] when the root type has no valid node
    /// identity.
    pub fn identity(&self) -> Result<filament_exact::UniverseId, UniverseIdentityError> {
        self.identity_view()?
            .to_node_key()
            .map(filament_exact::UniverseId::new)
            .map_err(UniverseIdentityError::Key)
    }

    /// Borrow this universe's structural node identity without constructing an
    /// owned key. The shared model-node projection is also used by [`Self::identity`].
    ///
    /// # Errors
    ///
    /// The same shape refusal as [`Self::identity`], without storage allocation.
    pub fn identity_view(
        &self,
    ) -> Result<crate::model::key::ModelNodeIdentity<'_>, UniverseIdentityError> {
        let root = self
            .root_types
            .first()
            .ok_or(UniverseIdentityError::NoRootType)?;
        let original = root.original();
        crate::model::key::ModelNodeIdentity::new(
            original.package(),
            "model",
            "object_type",
            original.node(),
        )
        .map_err(UniverseIdentityError::Key)
    }
}

/// Why an [`ObjectUniverse`] has no [`filament_exact::UniverseId`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UniverseIdentityError {
    /// The universe has no root object type to name it.
    NoRootType,
    /// The root object type's node identity is not a valid structural key.
    Key(filament_exact::InvalidNodeKey),
}

/// Every declared object type's connected-component id in the undirected
/// supertype graph restricted to object types (ADR-013 §8 OQ-E:
/// `model-complete.md`'s "Object universe" -- "the connected component of
/// `T` in the supertype graph restricted to object types"). `supertypes[]`
/// edges are read in both directions. The index also retains record ancestry,
/// so only edges whose two ends are actual object types enter this graph.
/// `type_keys` contains only object types. A type with no supertype and no
/// subtype is its own singleton component. Component ids are assigned in
/// `type_keys`' own ascending order and carry no meaning beyond grouping --
/// callers needing a stable, spec-meaningful order sort the resulting
/// universes by their own first root type identity instead (`build`'s own
/// call site does exactly that).
fn connected_components(
    type_keys: &[DeclarationKey],
    index: &RecordIndex,
) -> HashMap<DeclarationKey, usize> {
    let mut adjacency: HashMap<&DeclarationKey, Vec<&DeclarationKey>> = HashMap::new();
    for key in type_keys {
        adjacency.entry(key).or_default();
    }
    for (specific, general) in index.generalization_edges() {
        if !index.is_object_type(specific) || !index.is_object_type(general) {
            continue;
        }
        adjacency.entry(specific).or_default().push(general);
        adjacency.entry(general).or_default().push(specific);
    }
    let mut component_of: HashMap<DeclarationKey, usize> = HashMap::new();
    let mut next_component = 0usize;
    for start in type_keys {
        if component_of.contains_key(start) {
            continue;
        }
        let mut stack = vec![start];
        component_of.insert(start.clone(), next_component);
        while let Some(node) = stack.pop() {
            if let Some(neighbors) = adjacency.get(node) {
                for &neighbor in neighbors {
                    if !component_of.contains_key(neighbor) {
                        component_of.insert(neighbor.clone(), next_component);
                        stack.push(neighbor);
                    }
                }
            }
        }
        next_component += 1;
    }
    component_of
}

/// One generalization cycle a `root_key`'s own ancestor walk closes: the
/// cycle's keys (path order, rotated to the least key) and the extended path
/// that closes it. `directed_edges` is the same rotated cycle represented as
/// ordered supertype edges, kept structured here so refusals found by
/// different types' own walks that close the identical directed cycle can be
/// recognized as the same cycle and deduplicated (a cycle is identified by
/// its set of supertype edges).
struct ClosingCycle {
    /// The cycle's keys in path order, rotated to start at the least key.
    cycle: Vec<DeclarationKey>,
    /// The extended path that closes this cycle: this closing extension's
    /// own phase-3 charge-order key, so it sorts into
    /// `normalize.cycle-check`/`normalize.fact` charge order
    /// (`value-accounting.md`) exactly like an ordinary extension from the
    /// same type.
    path: Vec<DeclarationKey>,
    directed_edges: Vec<(DeclarationKey, DeclarationKey)>,
}

/// One [`ClosingCycle`] collected build-wide across `build`'s own per-type
/// loop, tagged with the type whose walk found it. Sorted by `(type_key,
/// path)`, then deduplicated by canonical directed edges only after every
/// type has been walked (a declaration is refused once per cycle it lies on;
/// see the module docs).
struct CycleCandidate {
    type_key: DeclarationKey,
    path: Vec<DeclarationKey>,
    cycle: Vec<DeclarationKey>,
    directed_edges: Vec<(DeclarationKey, DeclarationKey)>,
}

/// One `specialization-cycle` refusal per declaration on `cycle`, in
/// declaration-key order, each listing the whole cycle (path order, rotated to
/// start at the least key).
fn specialization_cycle_refusals(cycle: &[DeclarationKey]) -> Vec<ModelRefusal> {
    let listing: Vec<&str> = cycle.iter().map(|key| key.node.as_str()).collect();
    let listing = listing.join(", ");
    let mut declarations: Vec<&DeclarationKey> = cycle.iter().collect();
    declarations.sort();
    declarations
        .into_iter()
        .map(|declaration| ModelRefusal {
            code: Code::InvalidModelBinding,
            cause: ModelRefusalCause::SpecializationCycle {
                declaration: declaration.clone(),
                cycle: cycle.to_vec(),
            },
            detail: format!(
                "{} lies on the specialization cycle [{listing}]",
                declaration.node
            ),
        })
        .collect()
}

/// Every extension of `root_key`'s supertype paths, in DFS pre-order over
/// ascending-key direct generalizations, charged as the walk finds it. Run
/// only for a type the topological pass does not place (one on or below a
/// supertype cycle): an acyclic package never reaches it.
///
/// DFS pre-order over ascending keys is ascending path order, which is
/// phase 3's `normalize.cycle-check`/`normalize.fact` charge order for one
/// type. Each extension is charged its `normalize.cycle-check`
/// (`work_units += L`, `L` the extension's edge count) and its
/// `normalize.fact` before the walk extends it, and the first denied charge
/// stops the walk. A closing extension is charged its `normalize.cycle-check`
/// only (it derives no fact), and the walk keeps going past it -- to this
/// frame's remaining siblings, every frame still on the stack and, in
/// `build`'s own per-type loop, every remaining type -- so every closing
/// extension is charged, not only the first. Explicit stack, not native
/// recursion: domain package data is caller-supplied and may describe a
/// cycle.
///
/// `max_steps` is the caller's
/// [`crate::model::accounting::ModelNormalizationLimits::ancestor_steps`],
/// used as given: it bounds how many distinct `supertypes` edges this one
/// walk follows, each charged before it is followed. Following one edge more
/// refuses [`ModelRefusalCause::AncestorSteps`] naming `root_key` and the
/// bound. The result is the cycles the walk closed, one per closing
/// extension.
fn cycle_walk(
    root_key: &DeclarationKey,
    index: &RecordIndex,
    max_steps: u64,
    charges: &mut Charges<'_>,
) -> Result<Vec<ClosingCycle>, Denial> {
    struct Frame {
        directs: Vec<DeclarationKey>,
        next: usize,
        path: Vec<DeclarationKey>,
        visited: Vec<DeclarationKey>,
    }

    let mut stack = vec![Frame {
        directs: index.sorted_generals(root_key),
        next: 0,
        path: Vec::new(),
        visited: vec![root_key.clone()],
    }];
    let mut closing_cycles: Vec<ClosingCycle> = Vec::new();
    let mut followed: HashSet<(DeclarationKey, DeclarationKey)> = HashSet::new();
    while let Some(frame) = stack.last_mut() {
        if frame.next >= frame.directs.len() {
            stack.pop();
            continue;
        }
        work_step();
        // The type whose own `supertypes[]` this frame walks: a refusal
        // cites this owning node's own key.
        let specific_key = frame
            .visited
            .last()
            .cloned()
            .unwrap_or_else(|| root_key.clone());
        let ancestor_key = frame.directs[frame.next].clone();
        frame.next += 1;
        // The owning cycle work admits first, so a simultaneous work denial
        // wins; the edge ceiling adds no work and refunds none. Each distinct
        // edge of the walk costs one step, however many paths reach it.
        charges.cycle_check(frame.path.len().saturating_add(1))?;
        if followed.insert((specific_key, ancestor_key.clone()))
            && u64::try_from(followed.len()).unwrap_or(u64::MAX) > max_steps
        {
            return Err(Denial::Incomplete(NormalizationIncomplete {
                limit_kind: NormalizationLimitKind::AncestorSteps,
                limit: max_steps,
                consumed: max_steps,
                next_charge: 1,
                charge_point: NormalizationChargePoint::ModelAncestorEdge,
            }));
        }
        let mut new_path = frame.path.clone();
        new_path.push(ancestor_key.clone());
        if frame.visited.contains(&ancestor_key) {
            // Every contributing declaration in the cycle itself, not the
            // whole path from the walk's root: `frame.visited` is that whole
            // path, so it is first trimmed to start at `ancestor_key`'s own
            // first occurrence (everything before that is how the walk
            // *reached* the cycle, not part of it), then rotated to start at
            // its least key so the same cycle reports identically regardless
            // of which type's own walk closes it first (TC-196 R01: "listing
            // [A, B], rotated to start at the least key A"). E.g. A -> C,
            // C -> B, B -> C lists `[model.B, model.C]`, not
            // `[model.A, model.C, model.B]`.
            let mut chain = frame.visited.clone();
            if let Some(start) = chain.iter().position(|key| key == &ancestor_key) {
                chain.drain(..start);
            }
            if let Some(least) = chain
                .iter()
                .enumerate()
                .min_by_key(|(_, key)| *key)
                .map(|(index, _)| index)
            {
                chain.rotate_left(least);
            }
            let directed_edges = chain
                .iter()
                .enumerate()
                .map(|(index, from)| (from.clone(), chain[(index + 1) % chain.len()].clone()))
                .collect();
            closing_cycles.push(ClosingCycle {
                cycle: chain,
                path: new_path,
                directed_edges,
            });
            continue;
        }
        charges.fact()?;
        let mut new_visited = frame.visited.clone();
        new_visited.push(ancestor_key.clone());
        stack.push(Frame {
            directs: index.sorted_generals(&ancestor_key),
            next: 0,
            path: new_path,
            visited: new_visited,
        });
    }
    Ok(closing_cycles)
}

/// Refuses a [`DomainPackageRecord`] that names a type key absent from the domain package's
/// own `ObjectType` records, so a dangling `owner`, `specific` or `general`
/// reference is a typed refusal rather than a panic or a silently dropped
/// record — `domain_package` is caller-supplied, not validated on the way in
/// except for this function's own empty-component and colliding-key checks
/// above, which run first. Membership is checked by the record's whole
/// [`DeclarationKey`] (`package`/`node`, #131): a reference matching some
/// declared type's `node` but naming a different `package` is exactly as
/// dangling as one matching nothing.
fn validate_selection(domain_package: &DomainPackage) -> Result<(), ModelRefusal> {
    // FR-321: "Missing required properties, duplicate keys, out-of-domain
    // values and non-canonical encodings refuse before consumption." An
    // empty `identity` string is schema `minLength`-invalid (out
    // of domain) under FR-321's own `ModelSelectionArtifact` shape.
    // `value-accounting.md:507-508`: "a refusal decided by an intake
    // admission check before a stage's first charge is reported first" --
    // this selection check precedes every `normalize.record` charge
    // (`model-complete.md`:72: intake reads each IR node only "then",
    // after admitting the package and its selection), so it refuses
    // immediately, with no charge at all, unlike the per-node checks
    // `validate_references` runs once node reading has begun.
    if domain_package.model_selection.identity.is_empty() {
        // The unit `MalformedDeclaration` carries no node on purpose: the
        // selection is a field of the package reference, not an IR
        // declaration, so no node identity or origin exists to retain
        // (FR-056, node-less refusals).
        return Err(ModelRefusal {
            code: Code::InvalidModelBinding,
            cause: ModelRefusalCause::MalformedDeclaration,
            detail: format!(
                "domain package selection has an empty identity: {:?}",
                domain_package.model_selection
            ),
        });
    }
    Ok(())
}

/// FR-208 record-value constraints that are semantic binder decisions rather
/// than reader-shape errors. `build` calls this only after admitting every
/// `normalize.record` charge, so a refusal retains the meter for the exact
/// records already processed.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-208-AC-5", "FSpec-FR-208-AC-12")]
fn validate_record_value_meanings(domain_package: &DomainPackage) -> Vec<ModelRefusal> {
    let mut record_types: Vec<_> = domain_package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::RecordValueType(record) => Some(record),
            _ => None,
        })
        .collect();
    record_types.sort_by(|left, right| left.key.cmp(&right.key));

    let mut refusals = Vec::new();
    for record_type in record_types {
        if !record_type.identity_fields.is_empty() {
            refusals.push(ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: malformed_at(
                    domain_package,
                    &record_type.key,
                    MemberPath::type_definition().name("identityFields"),
                ),
                detail: format!(
                    "{}: TypeDefinition.identityFields: a record value type has no identity field",
                    record_type.key.node
                ),
            });
            continue;
        }

        // Records keep the order the reader read the declaration's
        // operations in, so the position is the operation's own.
        for (position, operation) in declared_operations(domain_package, &record_type.key) {
            refusals.push(ModelRefusal {
                code: Code::UnsupportedConstruct,
                cause: ModelRefusalCause::UnsupportedDeclarationForm {
                    node: operation.key.node.clone(),
                    what: format!(
                        "{}:operations",
                        crate::model::intake::meaning::RECORD_VALUE_TYPE
                    ),
                    member: MemberPath::type_definition()
                        .name("operations")
                        .index(position),
                },
                detail: format!(
                    "{}: TypeDefinition.operations[{position}]: a record value type declares no operations",
                    operation.key.node
                ),
            });
        }
    }

    let mut event_types: Vec<_> = domain_package
        .records
        .iter()
        .filter_map(|record| {
            if let DomainPackageRecord::EventType(event) = record {
                Some(event)
            } else {
                None
            }
        })
        .collect();
    event_types.sort_by(|left, right| left.key.cmp(&right.key));
    for event in event_types {
        let malformed = |path: MemberPath, reason: &str| ModelRefusal {
            code: Code::InvalidModelBinding,
            cause: malformed_at(domain_package, &event.key, path.clone()),
            detail: format!("{}: {path}: {reason}", event.key.node),
        };
        if !event.identity_fields.is_empty() {
            refusals.push(malformed(
                MemberPath::type_definition().name("identityFields"),
                "an event type has no identity fields",
            ));
            continue;
        }
        let mut has_operation = false;
        for (position, operation) in declared_operations(domain_package, &event.key) {
            has_operation = true;
            // TC-235 M04 / FR-208-AC-4: malformed-declaration naming the
            // operation node, not the event type.
            refusals.push(ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: malformed_at(
                    domain_package,
                    &operation.key,
                    MemberPath::type_definition()
                        .name("operations")
                        .index(position),
                ),
                detail: format!(
                    "{}: TypeDefinition.operations[{position}]: an event type declares no operations",
                    operation.key.node
                ),
            });
        }
        if has_operation {
            continue;
        }
        let field = event.occurrence_field.as_ref().and_then(|key| {
            domain_package.records.iter().find_map(|record| {
                if let DomainPackageRecord::FieldMember(field) = record {
                    if &field.key == key {
                        return Some(field);
                    }
                }
                None
            })
        });
        let timestamp = field.is_some_and(|field| match &field.value_type {
            ValueTypeRef::Native(NativeValueType::Timestamp) => true,
            ValueTypeRef::Package(key) => domain_package.records.iter().any(|record| {
                matches!(record,
                DomainPackageRecord::ScalarType(scalar) if &scalar.key == key
                    && scalar.domain == ScalarValueDomain::Native(NativeValueType::Timestamp))
            }),
            _ => false,
        });
        if !timestamp {
            refusals.push(malformed(
                MemberPath::type_definition().name("occurrenceField"),
                "the occurrence field must resolve to native Timestamp",
            ));
        }
        for (position, general) in event.supertypes.iter().enumerate() {
            let ancestor = domain_package
                .records
                .iter()
                .find_map(|record| match record {
                    DomainPackageRecord::EventType(ancestor) if ancestor.key == *general => {
                        Some(ancestor)
                    }
                    _ => None,
                });
            let Some(ancestor) = ancestor else {
                // AC-17 reports the invalid event meaning at the occurrence binding
                // before reporting the offending supertype reference.
                refusals.push(malformed(
                    MemberPath::type_definition().name("occurrenceField"),
                    "event occurrence inheritance requires event-type supertypes",
                ));
                refusals.push(malformed(
                    MemberPath::type_definition()
                        .name("supertypes")
                        .index(position),
                    "an event type generalizes only an event type",
                ));
                continue;
            };
            if let (Some(child), Some(parent)) =
                (&event.occurrence_field, &ancestor.occurrence_field)
            {
                if child != parent {
                    refusals.push(ModelRefusal {
                        code: Code::InvalidModelBinding,
                        cause: ModelRefusalCause::DerivationConflict {
                            type_: event.key.clone(),
                            member: parent.clone(),
                            redefiners: vec![child.clone()],
                            paths: vec![
                                owned_member(
                                    &event.key,
                                    MemberPath::type_definition().name("occurrenceField"),
                                ),
                                owned_member(
                                    &ancestor.key,
                                    MemberPath::type_definition().name("occurrenceField"),
                                ),
                            ],
                        },
                        detail: format!(
                            "{}.occurrenceField conflicts with inherited {}.occurrenceField",
                            event.key.node, ancestor.key.node
                        ),
                    });
                }
            }
        }
    }

    let mut machines: Vec<_> = domain_package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::StateMachine(machine) => Some(machine),
            _ => None,
        })
        .collect();
    machines.sort_by(|left, right| left.key.cmp(&right.key));
    for machine in machines {
        let malformed = |path: MemberPath, reason: &str| ModelRefusal {
            code: Code::InvalidModelBinding,
            cause: malformed_at(domain_package, &machine.key, path.clone()),
            detail: format!("{}: {path}: {reason}", machine.key.node),
        };
        let mut operations: Vec<_> = domain_package
            .records
            .iter()
            .filter_map(|record| match record {
                DomainPackageRecord::OperationMember(operation)
                    if operation.owner == machine.key =>
                {
                    Some(operation)
                }
                _ => None,
            })
            .collect();
        operations.sort_by(|left, right| left.key.cmp(&right.key));
        refusals.extend(state_machine_required_members(
            domain_package,
            machine,
            operations.is_empty(),
        ));

        let mut machine_chain = HashSet::from([machine.key.clone()]);
        let mut effective_states: HashSet<DeclarationKey> = machine
            .states
            .iter()
            .map(|state| state.key.clone())
            .collect();
        let mut ancestors: Vec<&crate::model::domain_package::StateMachineRecord> = Vec::new();
        let mut pending_ancestors = machine.supertypes.clone();
        while let Some(ancestor_key) = pending_ancestors.pop() {
            if !machine_chain.insert(ancestor_key.clone()) {
                continue;
            }
            if let Some(ancestor) = domain_package
                .records
                .iter()
                .find_map(|record| match record {
                    DomainPackageRecord::StateMachine(ancestor) if ancestor.key == ancestor_key => {
                        Some(ancestor)
                    }
                    _ => None,
                })
            {
                effective_states.extend(ancestor.states.iter().map(|state| state.key.clone()));
                pending_ancestors.extend(ancestor.supertypes.iter().cloned());
                ancestors.push(ancestor);
            }
        }
        ancestors.sort_by(|left, right| left.key.cmp(&right.key));

        let mut state_names = HashMap::<&str, &DeclarationKey>::new();
        for (position, state) in machine.states.iter().enumerate() {
            if let Some(previous) = state_names.insert(&state.name, &state.key) {
                refusals.push(ModelRefusal {
                    code: Code::InvalidModelBinding,
                    cause: ModelRefusalCause::ConflictingBinding {
                        key: state.key.clone(),
                        member: Some(MemberPath::type_definition().name("states").index(position)),
                    },
                    detail: format!(
                        "{}: TypeDefinition.states[{position}] conflicts with {}",
                        machine.key.node, previous.node
                    ),
                });
            }
        }
        let has_state = |key: &DeclarationKey| effective_states.contains(key);
        // A trigger names an operation of the machine or of an ancestor.
        let has_operation = |key: &DeclarationKey| {
            domain_package.records.iter().any(|record| {
                matches!(record, DomainPackageRecord::OperationMember(operation)
                    if &operation.key == key && machine_chain.contains(&operation.owner))
            })
        };
        let has_event = |key: &DeclarationKey| {
            domain_package.records.iter().any(|record| {
                matches!(record, DomainPackageRecord::EventType(event) if &event.key == key)
            })
        };
        // FR-208: only a state machine's own operations and clauses make a
        // reference "declared elsewhere"; any other owner leaves it missing.
        let owned_by_a_machine = |owner: &DeclarationKey| {
            domain_package.records.iter().any(|record| {
                matches!(record, DomainPackageRecord::StateMachine(other) if &other.key == owner)
            })
        };
        let missing = |transition: &crate::model::domain_package::StateMachineTransitionRecord,
                       position: usize,
                       field: &str,
                       reference: &DeclarationKey| {
            let path: JsonPointer = format!("{}/{field}", transition.path)
                .parse()
                .expect("reader builds a JSON pointer for each transition");
            ModelRefusal {
                code: Code::MissingDeclaration,
                cause: ModelRefusalCause::IntakeMissingDeclaration {
                    node: machine.key.node.clone(),
                    reference: reference.node.clone(),
                    origin: transition.origin.clone(),
                    path,
                    member: MemberPath::type_definition()
                        .name("transitions")
                        .index(position)
                        .name(field),
                },
                detail: format!(
                    "{}: TypeDefinition.transitions.{field}: absent {}",
                    machine.key.node, reference.node
                ),
            }
        };
        let mut transition_shapes =
            HashMap::<(&DeclarationKey, &DeclarationKey, &DeclarationKey), &DeclarationKey>::new();
        for (position, transition) in machine.transitions.iter().enumerate() {
            for (member, reference, valid) in [
                ("from", &transition.from, has_state(&transition.from)),
                ("to", &transition.to, has_state(&transition.to)),
                (
                    "trigger",
                    &transition.trigger,
                    has_operation(&transition.trigger),
                ),
            ] {
                if valid {
                    continue;
                }
                // FR-208: a reference that names a state or operation of some
                // other machine, but no effective one of its own, is a
                // phase-3 malformed declaration; one naming nothing is missing.
                let declared_elsewhere = domain_package.records.iter().any(|record| match record {
                    DomainPackageRecord::StateMachine(other) if member != "trigger" => {
                        other.states.iter().any(|state| &state.key == reference)
                    }
                    DomainPackageRecord::OperationMember(operation) if member == "trigger" => {
                        &operation.key == reference && owned_by_a_machine(&operation.owner)
                    }
                    _ => false,
                });
                if declared_elsewhere {
                    refusals.push(malformed(
                        MemberPath::type_definition()
                            .name("transitions")
                            .index(position)
                            .name(member),
                        "names no effective state or operation of this machine",
                    ));
                } else {
                    refusals.push(missing(transition, position, member, reference));
                }
            }
            for (emit_position, emitted) in transition.emits.iter().enumerate() {
                if !has_event(emitted) {
                    let member_path = MemberPath::type_definition()
                        .name("transitions")
                        .index(position)
                        .name("emits")
                        .index(emit_position);
                    if domain_package
                        .records
                        .iter()
                        .any(|record| record.key() == emitted)
                    {
                        refusals.push(malformed(
                            member_path,
                            "emitted reference names a non-event type",
                        ));
                    } else {
                        let path: JsonPointer =
                            format!("{}/emits/{emit_position}", transition.path)
                                .parse()
                                .expect("reader builds a JSON pointer for each emitted type");
                        refusals.push(ModelRefusal {
                            code: Code::MissingDeclaration,
                            cause: ModelRefusalCause::IntakeMissingDeclaration {
                                node: machine.key.node.clone(),
                                reference: emitted.node.clone(),
                                origin: transition.origin.clone(),
                                path,
                                member: member_path.clone(),
                            },
                            detail: format!(
                                "{}: {member_path}: absent {}",
                                machine.key.node, emitted.node
                            ),
                        });
                    }
                }
            }
            if let Some(guard) = &transition.guard {
                let clause = domain_package
                    .records
                    .iter()
                    .find_map(|record| match record {
                        DomainPackageRecord::Clause(clause)
                            if machine_chain.contains(&clause.owner)
                                && clause
                                    .key
                                    .node
                                    .strip_prefix(&format!("{}/", clause.owner.node))
                                    == Some(guard.as_str()) =>
                        {
                            Some(clause)
                        }
                        _ => None,
                    });
                let Some(clause) = clause else {
                    let names_other_clause = domain_package.records.iter().any(|record| {
                        matches!(record, DomainPackageRecord::Clause(other)
                            if owned_by_a_machine(&other.owner)
                                && other.key.node.strip_prefix(&format!("{}/", other.owner.node))
                                    == Some(guard.as_str()))
                    });
                    if names_other_clause {
                        refusals.push(malformed(
                            MemberPath::type_definition()
                                .name("transitions")
                                .index(position)
                                .name("guard"),
                            "names no effective clause of this machine",
                        ));
                        continue;
                    }
                    let clause_key = DeclarationKey {
                        package: machine.key.package.clone(),
                        node: format!("{}/{guard}", machine.key.node),
                    };
                    refusals.push(missing(transition, position, "guard", &clause_key));
                    continue;
                };
                let path = MemberPath::type_definition()
                    .name("transitions")
                    .index(position)
                    .name("guard");
                if clause.language != "filament" {
                    refusals.push(malformed(
                        path.clone(),
                        "guard must name a Filament clause used by a transition",
                    ));
                } else if !machine_chain.iter().any(|owner_key| {
                    *owner_key == clause.owner
                        && domain_package.records.iter().any(|record| {
                            matches!(record, DomainPackageRecord::StateMachine(owner)
                                if owner.key == *owner_key
                                    && owner.transitions.iter().any(|candidate| candidate.guard.as_deref() == Some(guard)))
                        })
                }) {
                    // FR-208-AC-12: the guard would remove an ancestor's
                    // invariant from this machine.
                    refusals.push(malformed(
                        path.clone(),
                        "guard must name a Filament clause used by a transition",
                    ));
                }
            }
            if let Some(previous) = transition_shapes.insert(
                (&transition.from, &transition.to, &transition.trigger),
                &transition.key,
            ) {
                refusals.push(ModelRefusal {
                    code: Code::InvalidModelBinding,
                    cause: ModelRefusalCause::ConflictingBinding {
                        key: transition.key.clone(),
                        member: Some(
                            MemberPath::type_definition()
                                .name("transitions")
                                .index(position),
                        ),
                    },
                    detail: format!(
                        "{}: TypeDefinition.transitions[{position}] conflicts with {}",
                        machine.key.node, previous.node
                    ),
                });
            }
        }
        for (position, general) in machine.supertypes.iter().enumerate() {
            let is_machine = domain_package.records.iter().any(|record| {
                matches!(record, DomainPackageRecord::StateMachine(parent) if &parent.key == general)
            });
            if !is_machine {
                if domain_package
                    .records
                    .iter()
                    .any(|record| record.key() == general)
                {
                    refusals.push(malformed(
                        MemberPath::type_definition()
                            .name("supertypes")
                            .index(position),
                        "a state machine generalizes only a state machine",
                    ));
                } else {
                    refusals.push(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownGeneral {
                            supertype: machine.key.clone(),
                            general: general.clone(),
                        },
                        detail: format!(
                            "{}: TypeDefinition.supertypes[{position}]: absent {}",
                            machine.key.node, general.node
                        ),
                    });
                }
            }
        }
        // FR-208: a state name, or a transition's `from`, `to` and `trigger`,
        // declared by two distinct owners reaching the subtype is a
        // derivation conflict; every ancestor is checked, once.
        for ancestor in &ancestors {
            for (position, state) in machine.states.iter().enumerate() {
                if let Some((inherited_position, inherited)) = ancestor
                    .states
                    .iter()
                    .enumerate()
                    .find(|(_, other)| other.name == state.name)
                {
                    refusals.push(ModelRefusal {
                        code: Code::InvalidModelBinding,
                        cause: ModelRefusalCause::DerivationConflict {
                            type_: machine.key.clone(),
                            member: inherited.key.clone(),
                            redefiners: vec![state.key.clone()],
                            paths: vec![
                                owned_member(
                                    &machine.key,
                                    MemberPath::type_definition().name("states").index(position),
                                ),
                                owned_member(
                                    &ancestor.key,
                                    MemberPath::type_definition()
                                        .name("states")
                                        .index(inherited_position),
                                ),
                            ],
                        },
                        detail: format!(
                            "{}.states[{position}] conflicts with {}.states[{inherited_position}]",
                            machine.key.node, ancestor.key.node
                        ),
                    });
                }
            }
            for (position, transition) in machine.transitions.iter().enumerate() {
                if let Some((inherited_position, inherited)) =
                    ancestor.transitions.iter().enumerate().find(|(_, other)| {
                        other.from == transition.from
                            && other.to == transition.to
                            && other.trigger == transition.trigger
                    })
                {
                    refusals.push(ModelRefusal {
                        code: Code::InvalidModelBinding,
                        cause: ModelRefusalCause::DerivationConflict {
                            type_: machine.key.clone(),
                            member: inherited.key.clone(),
                            redefiners: vec![transition.key.clone()],
                            paths: vec![
                                owned_member(
                                    &machine.key,
                                    MemberPath::type_definition()
                                        .name("transitions")
                                        .index(position),
                                ),
                                owned_member(
                                    &ancestor.key,
                                    MemberPath::type_definition()
                                        .name("transitions")
                                        .index(inherited_position),
                                ),
                            ],
                        },
                        detail: format!(
                            "{}.transitions[{position}] conflicts with {}.transitions[{inherited_position}]",
                            machine.key.node, ancestor.key.node
                        ),
                    });
                }
            }
        }
    }
    refusals
}

/// FSpec FR-154 option validity is a package-level check because `inner` and
/// field `typeRef` may name declarations that appear later in the document.
/// Presence stays independent of the value type, except that a required
/// option value cannot be made optional a second time at `[1,1]`.
fn validate_option_types(domain_package: &DomainPackage) -> Vec<ModelRefusal> {
    let records: BTreeMap<_, _> = domain_package
        .records
        .iter()
        .map(|record| (record.key(), record))
        .collect();
    let mut refusals = Vec::new();

    for record in &domain_package.records {
        match record {
            DomainPackageRecord::OptionType(option) => {
                let resolved = crate::model::domain_package::unaliased(&option.inner, |key| {
                    records.get(key).copied()
                });
                let invalid = resolved.is_none_or(|(inner, sequences)| {
                    sequences == 0
                        && (matches!(inner, ValueTypeRef::Clock)
                            || matches!(inner, ValueTypeRef::Package(key)
                                if matches!(records.get(key), Some(DomainPackageRecord::OptionType(_)))))
                });
                if invalid {
                    refusals.push(ModelRefusal {
                        code: Code::InvalidModelBinding,
                        cause: malformed_at(
                            domain_package,
                            &option.key,
                            MemberPath::type_definition().name("inner"),
                        ),
                        detail: format!(
                            "{}: TypeDefinition.inner: Option<Option<T>> and Option<Clock> are not admitted",
                            option.key.node
                        ),
                    });
                }
            }
            DomainPackageRecord::FieldMember(field)
                if field.presence == Presence::Optional
                    && field.multiplicity.lower == 1
                    && field.multiplicity.upper == Some(1) =>
            {
                let is_option = crate::model::domain_package::unaliased(&field.value_type, |key| {
                    records.get(key).copied()
                })
                .is_some_and(|(value_type, sequences)| {
                    sequences == 0
                        && matches!(value_type, ValueTypeRef::Package(key)
                            if matches!(records.get(key), Some(DomainPackageRecord::OptionType(_))))
                });
                if is_option {
                    refusals.push(ModelRefusal {
                        code: Code::InvalidModelBinding,
                        cause: malformed_at(
                            domain_package,
                            &field.key,
                            MemberPath::new(MemberRoot::Field).name("presence"),
                        ),
                        detail: format!(
                            "{}: Field.presence: an Option<T> field cannot also be optional at multiplicity [1,1]",
                            field.key.node
                        ),
                    });
                }
            }
            DomainPackageRecord::OperationMember(operation) => {
                for (index, parameter) in operation.parameters.iter().enumerate() {
                    if parameter.presence != Presence::Optional
                        || parameter.multiplicity.lower != 1
                        || parameter.multiplicity.upper != Some(1)
                    {
                        continue;
                    }
                    let is_option = crate::model::domain_package::unaliased(
                        &parameter.value_type,
                        |key| records.get(key).copied(),
                    )
                    .is_some_and(|(value_type, sequences)| {
                        sequences == 0
                            && matches!(value_type, ValueTypeRef::Package(key)
                                if matches!(records.get(key), Some(DomainPackageRecord::OptionType(_))))
                    });
                    if is_option {
                        refusals.push(ModelRefusal {
                            code: Code::InvalidModelBinding,
                            cause: malformed_at(
                                domain_package,
                                &parameter.key,
                                MemberPath::new(MemberRoot::Operation)
                                    .name("params")
                                    .index(index)
                                    .name("presence"),
                            ),
                            detail: format!(
                                "{}: Operation.params[].presence: an Option<T> parameter cannot also be optional at multiplicity [1,1]",
                                parameter.key.node
                            ),
                        });
                    }
                }
            }
            _ => {}
        }
    }
    refusals.sort_by(|left, right| {
        crate::model::intake::refusal_node(left).cmp(&crate::model::intake::refusal_node(right))
    });
    refusals
}

/// FR-208-AC-5: a state machine declares at least one operation, state and
/// transition. Each missing member is `invalid_model_binding`/
/// `malformed-declaration` naming the machine.
fn state_machine_required_members(
    domain_package: &DomainPackage,
    machine: &crate::model::domain_package::StateMachineRecord,
    no_operations: bool,
) -> Vec<ModelRefusal> {
    let malformed = |path: MemberPath, reason: &str| ModelRefusal {
        code: Code::InvalidModelBinding,
        cause: malformed_at(domain_package, &machine.key, path.clone()),
        detail: format!("{}: {path}: {reason}", machine.key.node),
    };
    let mut refusals = Vec::new();
    if no_operations {
        refusals.push(malformed(
            MemberPath::type_definition().name("operations"),
            "a state machine declares at least one operation",
        ));
    }
    if machine.states.is_empty() {
        refusals.push(malformed(
            MemberPath::type_definition().name("states"),
            "a state machine declares at least one state",
        ));
    }
    if machine.transitions.is_empty() {
        refusals.push(malformed(
            MemberPath::type_definition().name("transitions"),
            "a state machine declares at least one transition",
        ));
    }
    refusals
}

/// The required-member refusals of every state machine, for the intake
/// phase: intake reports every refusal in node order, so a machine's missing
/// members precede its own unresolved references.
fn intake_state_machine_refusals(domain_package: &DomainPackage) -> Vec<ModelRefusal> {
    let mut machines: Vec<_> = domain_package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::StateMachine(machine) => Some(machine),
            _ => None,
        })
        .collect();
    machines.sort_by(|left, right| left.key.cmp(&right.key));
    machines
        .into_iter()
        .flat_map(|machine| {
            let no_operations = !domain_package.records.iter().any(|record| {
                matches!(record, DomainPackageRecord::OperationMember(operation)
                    if operation.owner == machine.key)
            });
            state_machine_required_members(domain_package, machine, no_operations)
        })
        .collect()
}

/// Process subtype identity and ancestry checks are normalization decisions:
/// an empty authored identity list inherits from a process supertype, while a
/// missing list and a cross-meaning supertype retain their ordered loci.
fn validate_process_meanings(domain_package: &DomainPackage) -> Vec<ModelRefusal> {
    let mut processes: Vec<_> = domain_package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::Process(process) => Some(process),
            _ => None,
        })
        .collect();
    processes.sort_by(|left, right| left.key.cmp(&right.key));
    let process_keys: std::collections::HashSet<_> = processes
        .iter()
        .map(|process| process.key.clone())
        .collect();
    let declared_kinds: std::collections::HashMap<_, _> = domain_package
        .records
        .iter()
        .map(|record| (record.key().clone(), record))
        .collect();
    let mut refusals = Vec::new();
    for process in processes {
        let has_process_supertype = process
            .supertypes
            .iter()
            .any(|supertype| process_keys.contains(supertype));
        if !process.identity_fields_declared
            || (process.identity_fields.is_empty() && !has_process_supertype)
        {
            refusals.push(ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: malformed_at(
                    domain_package,
                    &process.key,
                    MemberPath::type_definition().name("identityFields"),
                ),
                detail: format!(
                    "{}: TypeDefinition.identityFields: a process declaration must supply identityFields or inherit them from a process supertype",
                    process.key.node
                ),
            });
        }
        for (position, supertype) in process.supertypes.iter().enumerate() {
            if process_keys.contains(supertype) {
                continue;
            }
            let detail = match declared_kinds.get(supertype) {
                Some(DomainPackageRecord::ObjectType(_)) => format!(
                    "{}: TypeDefinition.supertypes[{position}]: {} resolves to a non-process type",
                    process.key.node, supertype.node
                ),
                Some(record) => format!(
                    "{}: TypeDefinition.supertypes[{position}]: {} resolves to {:?}, a process may generalize only a process",
                    process.key.node,
                    supertype.node,
                    record.key()
                ),
                None => format!(
                    "{}: TypeDefinition.supertypes[{position}]: {} names no type of this domain package",
                    process.key.node, supertype.node
                ),
            };
            refusals.push(ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: malformed_at(
                    domain_package,
                    &process.key,
                    MemberPath::type_definition()
                        .name("supertypes")
                        .index(position),
                ),
                detail,
            });
        }
    }
    refusals
}

/// The operations `owner` declares, with each one's position in the
/// declaration's `operations` array (the order the reader recorded them).
fn declared_operations<'a>(
    domain_package: &'a DomainPackage,
    owner: &'a DeclarationKey,
) -> impl Iterator<
    Item = (
        usize,
        &'a crate::model::domain_package::OperationMemberRecord,
    ),
> {
    domain_package
        .records
        .iter()
        .filter_map(move |record| match record {
            DomainPackageRecord::OperationMember(operation) if &operation.owner == owner => {
                Some(operation)
            }
            _ => None,
        })
        .enumerate()
}

fn owned_member(owner: &DeclarationKey, member: MemberPath) -> OwnedMemberPath {
    OwnedMemberPath {
        owner: owner.clone(),
        member,
    }
}

/// A `malformed-declaration` cause at `key`'s node and `member`, retaining the
/// node's FCD origin when the package kept one (FR-154: every declaration
/// refusal keeps the node identity and its origin). A package built without
/// the reader has no origin, so artifact and span are then `None`.
pub(crate) fn malformed_at(
    package: &DomainPackage,
    key: &DeclarationKey,
    member: MemberPath,
) -> ModelRefusalCause {
    let (artifact, span) = origin_of(package, key);
    ModelRefusalCause::IntakeMalformedDeclaration {
        node: key.node.clone(),
        artifact,
        span,
        member,
    }
}

/// `key`'s retained FCD source artifact and position; both `None` for a node
/// the package holds no origin for.
fn origin_of(
    package: &DomainPackage,
    key: &DeclarationKey,
) -> (Option<String>, Option<fsl_foundation::source::LocatedSpan>) {
    package.original(key).map_or((None, None), |original| {
        crate::model::intake::origin_locus(&original.origin)
    })
}

/// Whether `value_type` names a declaration whose model meaning is no value
/// type: an event type, state machine, process, persistence interface,
/// namespace or systems interface (FR-208-AC-9).
#[implements("FR-056-AC-22")]
fn names_forbidden_value_meaning(index: &RecordIndex, value_type: &ValueTypeRef) -> bool {
    value_type.as_package().is_some_and(|key| {
        index.is_event_type(key)
            || index.is_state_machine(key)
            || index.is_process(key)
            || index.is_persistence_interface(key)
            || index.is_namespace(key)
            || index.is_interface_object_type(key)
    })
}

fn signature_type_refusal(
    index: &RecordIndex,
    package: &DomainPackage,
    operation: &DeclarationKey,
    parameter: Option<(usize, &DeclarationKey)>,
    value_type: &ValueTypeRef,
) -> ModelRefusal {
    let forbidden_meaning = names_forbidden_value_meaning(index, value_type);
    let position = parameter.map_or_else(
        || "result".to_owned(),
        |(_, key)| format!("parameter {}", key.node),
    );
    // FR-056 "Variant types": every signature type refusal sits at the
    // operation node, at the `typeRef` of the parameter or the result.
    let member = parameter.map_or_else(
        || {
            MemberPath::new(MemberRoot::Operation)
                .name("returns")
                .name("typeRef")
        },
        |(index, _)| {
            MemberPath::new(MemberRoot::Operation)
                .name("params")
                .index(index)
                .name("typeRef")
        },
    );
    let (code, cause, reason) = if forbidden_meaning {
        (
            Code::InvalidModelBinding,
            malformed_at(package, operation, member),
            "has a meaning forbidden as a signature value type",
        )
    } else {
        let (artifact, span) = origin_of(package, operation);
        (
            Code::DanglingReference,
            ModelRefusalCause::UnknownValueType {
                operation: operation.clone(),
                parameter: parameter.map(|(_, key)| key.clone()),
                value_type: value_type.clone(),
                site: Box::new(crate::model::refusal::SignatureSite {
                    member,
                    artifact,
                    span,
                }),
            },
            "is not a declared type",
        )
    };
    ModelRefusal {
        code,
        cause,
        detail: format!(
            "operation {} {position} names value type {value_type}, which {reason}",
            operation.node
        ),
    }
}

/// FCD ClauseLanguage's closed vocabulary and namespaced-language pattern.
#[implements("FR-366-AC-12", "FR-103-AC-14")]
fn admitted_clause_language(language: &str) -> bool {
    matches!(language, "filament" | "ocl" | "sysml" | "fretish")
        || language.split_once(':').is_some_and(|(namespace, name)| {
            namespace
                .as_bytes()
                .first()
                .is_some_and(|first| first.is_ascii_lowercase() || first.is_ascii_digit())
                && namespace.bytes().all(|byte| {
                    byte.is_ascii_lowercase()
                        || byte.is_ascii_digit()
                        || matches!(byte, b'.' | b'-')
                })
                && name
                    .as_bytes()
                    .first()
                    .is_some_and(u8::is_ascii_alphanumeric)
                && name
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'_' | b'-'))
        })
}

/// Every FR-154 per-node check for one already-key-validated node, in
/// FR-154's own table order, the object id check first
/// (`model-complete.md`:81). Returns every failing check for this node, in
/// that table order -- not only the first -- `model-complete.md`:80-82:
/// "Intake reports every such refusal in node order... Within one node,
/// every failing check reports in FR-154's table order." (H1 finding, PR
/// #228 review; the previous single-`Option` shape stopped at this node's
/// own first failing check, silently dropping every later one). The
/// `seen_keys` collision check always runs, after every other check for
/// this node, regardless of whether an earlier check on this same node
/// already failed -- a node's own dangling references do not exempt it from
/// also being reported as a duplicate key.
#[ix_trace_rs::string_edge]
#[implements(
    "FR-056-AC-1",
    "FSpec-FR-208-AC-7",
    "FSpec-FR-208-AC-8",
    "FR-366-AC-12",
    "FR-103-AC-14"
)]
fn check_node<'a>(
    record: &'a DomainPackageRecord,
    index: &RecordIndex,
    domain_package: &DomainPackage,
    seen_keys: &mut std::collections::HashSet<&'a DeclarationKey>,
) -> Vec<ModelRefusal> {
    let key = record.key();
    // `model-complete.md`:81: within a node, the malformed-declaration
    // check is that node's own first check, ahead of any
    // dangling-reference or collision check for that same node -- an
    // empty `package`/`node` is schema `minLength`-invalid (FR-321,
    // out of domain) so it refuses before this node's own key is ever
    // looked up in `index` or compared against `seen_keys`, and no other
    // check for this node can run: every later check assumes a
    // well-formed key to look up or insert.
    if key.package.is_empty() || key.node.is_empty() {
        // The unit `MalformedDeclaration` carries no node on purpose: a key
        // with an empty component names no IR node, and an empty `node` has
        // no identity to report (FR-056, node-less refusals).
        return vec![ModelRefusal {
            code: Code::InvalidModelBinding,
            cause: ModelRefusalCause::MalformedDeclaration,
            detail: format!("declaration key has an empty package or node: {key:?}"),
        }];
    }
    let mut refusals = Vec::new();
    match record {
        DomainPackageRecord::ObjectType(t) => {
            // `specific` is always this same record's own `t.key`,
            // already an object type of `index` from this identical
            // record under FSpec's inline `supertypes[]` shape
            // (`model-complete.md`:155) -- so an "unknown specific" is
            // structurally unreachable and there is no matching
            // `ModelRefusalCause` variant for it.
            for general in &t.supertypes {
                if !index.is_object_type(general) {
                    refusals.push(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownGeneral {
                            supertype: t.key.clone(),
                            general: general.clone(),
                        },
                        detail: format!(
                            "object type {} names supertype {}, which is not a declared object type",
                            t.key.node, general.node
                        ),
                    });
                }
            }
        }
        DomainPackageRecord::Enum(_) => {}
        DomainPackageRecord::TupleValueType(_) => {}
        DomainPackageRecord::TuplePosition(position) => {
            if !index.is_tuple_value_type(&position.owner) {
                refusals.push(ModelRefusal {
                    code: Code::DanglingReference,
                    cause: ModelRefusalCause::UnknownOwner {
                        member: position.key.clone(),
                        owner: position.owner.clone(),
                    },
                    detail: format!(
                        "tuple position {} names owner {}, which is not a tuple value type",
                        position.key.node, position.owner.node
                    ),
                });
            }
        }
        DomainPackageRecord::Variant(case) => {
            if !index.is_variant_type(&case.owner) {
                refusals.push(ModelRefusal {
                    code: Code::DanglingReference,
                    cause: ModelRefusalCause::UnknownOwner {
                        member: case.key.clone(),
                        owner: case.owner.clone(),
                    },
                    detail: format!(
                        "variant case {} names owner {}, which is not a declared variant type",
                        case.key.node, case.owner.node
                    ),
                });
            }
        }
        DomainPackageRecord::FieldMember(member) => {
            if !index.is_object_type(&member.owner)
                && !index.is_record_value_type(&member.owner)
                && !index.is_event_type(&member.owner)
                && !index.is_state_machine(&member.owner)
            {
                refusals.push(ModelRefusal {
                    code: Code::DanglingReference,
                    cause: ModelRefusalCause::UnknownOwner {
                        member: member.key.clone(),
                        owner: member.owner.clone(),
                    },
                    detail: format!(
                        "field member {} names owner {}, which is not a declared object, record value, event, or state-machine type",
                        member.key.node, member.owner.node
                    ),
                });
            }
            if names_forbidden_value_meaning(index, &member.value_type) {
                refusals.push(ModelRefusal {
                    code: Code::InvalidModelBinding,
                    cause: malformed_at(
                        domain_package,
                        &member.key,
                        MemberPath::new(MemberRoot::Field).name("typeRef"),
                    ),
                    detail: format!(
                        "field member {} names value type {}, which has a meaning forbidden as a field type",
                        member.key.node, member.value_type
                    ),
                });
            }
            if let Some(redefines) = &member.redefines {
                if !index.is_field_member(redefines) && !index.is_operation_member(redefines) {
                    refusals.push(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownMember {
                            record: member.key.clone(),
                            member: redefines.clone(),
                        },
                        detail: format!(
                            "field member {} redefines {}, which is not a declared field or operation member",
                            member.key.node, redefines.node
                        ),
                    });
                }
            }
            for subsetted in &member.subsets {
                if !index.is_field_member(subsetted) && !index.is_operation_member(subsetted) {
                    refusals.push(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownMember {
                            record: member.key.clone(),
                            member: subsetted.clone(),
                        },
                        detail: format!(
                            "field member {} subsets {}, which is not a declared field or operation member",
                            member.key.node, subsetted.node
                        ),
                    });
                }
            }
        }
        DomainPackageRecord::RecordValueType(record) => {
            for general in &record.supertypes {
                if !index.is_record_value_type(general) {
                    refusals.push(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownGeneral {
                            supertype: record.key.clone(),
                            general: general.clone(),
                        },
                        detail: format!(
                            "record value type {} names no record ancestor {}",
                            record.key.node, general.node
                        ),
                    });
                }
            }
        }
        DomainPackageRecord::EventType(event) => {
            for general in &event.supertypes {
                if !index.is_event_type(general) {
                    refusals.push(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownGeneral {
                            supertype: event.key.clone(),
                            general: general.clone(),
                        },
                        detail: format!(
                            "event type {} names no event ancestor {}",
                            event.key.node, general.node
                        ),
                    });
                }
            }
        }
        DomainPackageRecord::StateMachine(machine) => {
            for general in &machine.supertypes {
                if !index.is_state_machine(general) {
                    refusals.push(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownGeneral {
                            supertype: machine.key.clone(),
                            general: general.clone(),
                        },
                        detail: format!(
                            "state machine {} names no state-machine ancestor {}",
                            machine.key.node, general.node
                        ),
                    });
                }
            }
        }
        DomainPackageRecord::Process(_) => {}
        DomainPackageRecord::Clause(clause) => {
            let operation_owner = index
                .is_operation_member(&clause.owner)
                .then(|| index.member_owner(&clause.owner))
                .flatten();
            let contract_owner = operation_owner.unwrap_or(&clause.owner);
            let container_meaning = if index.is_namespace(contract_owner) {
                Some(crate::model::intake::meaning::NAMESPACE)
            } else if index.is_persistence_interface(contract_owner) {
                Some(crate::model::intake::meaning::PERSISTENCE_INTERFACE)
            } else {
                None
            };
            if let Some(meaning) = container_meaning.filter(|_| clause.language == "filament") {
                refusals.push(ModelRefusal {
                    code: Code::UnsupportedConstruct,
                    cause: ModelRefusalCause::UnsupportedDeclarationForm {
                        node: clause.key.node.clone(),
                        what: format!("{meaning}:clauses"),
                        member: {
                            let position = domain_package
                                .records
                                .iter()
                                .take_while(|record| record.key() != &clause.key)
                                .filter(|record| {
                                    matches!(record, DomainPackageRecord::Clause(other)
                                        if other.owner == clause.owner)
                                })
                                .count();
                            if operation_owner.is_some() {
                                // A clause record does not say whether it is
                                // the operation's `pre` or `post`, so the
                                // path names the operation only.
                                MemberPath::new(MemberRoot::Operation)
                            } else {
                                MemberPath::type_definition()
                                    .name("clauses")
                                    .index(position)
                            }
                        },
                    },
                    detail: format!(
                        "clause {}: {meaning} owns no quire invariant",
                        clause.key.node
                    ),
                });
            } else if !index.is_record_value_type(&clause.owner)
                && !index.is_event_type(&clause.owner)
                && !index.is_state_machine(&clause.owner)
                && container_meaning.is_none()
                && !operation_owner.is_some_and(|owner| {
                    index.is_ordinary_object_type(owner)
                        || index.is_state_machine(owner)
                        || index.is_process(owner)
                })
                && !index.is_ordinary_object_type(&clause.owner)
                && !index.is_process(&clause.owner)
            {
                refusals.push(ModelRefusal {
                    code: Code::DanglingReference,
                    cause: ModelRefusalCause::UnknownOwner {
                        member: clause.key.clone(),
                        owner: clause.owner.clone(),
                    },
                    detail: format!(
                        "clause {} names no admitted business owner {}",
                        clause.key.node, clause.owner.node
                    ),
                });
            }
            if !admitted_clause_language(&clause.language) {
                let position = domain_package
                    .records
                    .iter()
                    .take_while(|record| record.key() != &clause.key)
                    .filter(|record| {
                        matches!(record, DomainPackageRecord::Clause(other)
                            if other.owner == clause.owner)
                    })
                    .count();
                refusals.push(ModelRefusal {
                    code: Code::InvalidModelBinding,
                    cause: malformed_at(
                        domain_package,
                        &clause.key,
                        MemberPath::type_definition()
                            .name("clauses")
                            .index(position)
                            .name("language"),
                    ),
                    detail: format!(
                        "clause {} has an invalid language {:?}",
                        clause.key.node, clause.language
                    ),
                });
            }
        }
        DomainPackageRecord::Namespace(namespace) => {
            for (position, member) in namespace.members.iter().enumerate() {
                if index.is_namespace(member) {
                    refusals.push(ModelRefusal {
                        code: Code::InvalidModelBinding,
                        cause: malformed_at(
                            domain_package,
                            &namespace.key,
                            MemberPath::type_definition()
                                .name("members")
                                .index(position),
                        ),
                        detail: format!(
                            "namespace {} contains namespace {}",
                            namespace.key.node, member.node
                        ),
                    });
                } else if !index.declares(member) {
                    refusals.push(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownMember {
                            record: namespace.key.clone(),
                            member: member.clone(),
                        },
                        detail: format!(
                            "namespace {} names absent member {}",
                            namespace.key.node, member.node
                        ),
                    });
                }
            }
        }
        DomainPackageRecord::PersistenceInterface(_) => {}
        DomainPackageRecord::ScalarType(_)
        | DomainPackageRecord::SequenceType(_)
        | DomainPackageRecord::OptionType(_)
        | DomainPackageRecord::MapType(_)
        | DomainPackageRecord::AliasType(_)
        | DomainPackageRecord::ValueBound(_) => {}
        DomainPackageRecord::OperationMember(op) => {
            // FR-208:48,217-219 gives a persistence interface its own
            // operation signatures, distinct from object-type operations.
            if !index.is_object_type(&op.owner)
                && !index.is_state_machine(&op.owner)
                && !index.is_persistence_interface(&op.owner)
            {
                refusals.push(ModelRefusal {
                    code: Code::DanglingReference,
                    cause: ModelRefusalCause::UnknownOwner {
                        member: op.key.clone(),
                        owner: op.owner.clone(),
                    },
                    detail: format!(
                        "operation member {} names owner {}, which is not a declared object type",
                        op.key.node, op.owner.node
                    ),
                });
            }
            // A native value type ([`ValueTypeRef::Native`]) names no
            // node of any package, so it has nothing to dangle against
            // here; only a package value type is checked.
            for (position, parameter) in op.parameters.iter().enumerate() {
                if let Some(value_type) = parameter.value_type.as_package() {
                    if !index.is_ordinary_object_type(value_type)
                        && !domain_package.foreign.contains(value_type)
                        && !index.is_scalar_type(value_type)
                        && !index.is_variant_type(value_type)
                        && !index.is_record_value_type(value_type)
                        && !index.is_tuple_value_type(value_type)
                        && !index.is_alias_or_sequence_type(value_type)
                    {
                        refusals.push(signature_type_refusal(
                            index,
                            domain_package,
                            &op.key,
                            Some((position, &parameter.key)),
                            &parameter.value_type,
                        ));
                    }
                }
            }
            if let Some(result) = &op.result {
                if let Some(value_type) = result.value_type.as_package() {
                    if !index.is_ordinary_object_type(value_type)
                        && !domain_package.foreign.contains(value_type)
                        && !index.is_scalar_type(value_type)
                        && !index.is_variant_type(value_type)
                        && !index.is_record_value_type(value_type)
                        && !index.is_tuple_value_type(value_type)
                        && !index.is_alias_or_sequence_type(value_type)
                    {
                        refusals.push(signature_type_refusal(
                            index,
                            domain_package,
                            &op.key,
                            None,
                            &result.value_type,
                        ));
                    }
                }
            }
            // A `modifies` entry names a field or a navigation relationship
            // (FR-103); a receiver-scoped entry names a field only.
            let writes = op
                .effect
                .modifies
                .iter()
                .map(|write| (write, index.is_navigation_relationship(write)))
                .chain(
                    op.effect
                        .receiver_modifies
                        .iter()
                        .map(|write| (write, false)),
                );
            for (field, is_relationship) in writes {
                if !is_relationship && !index.is_field_member(field) {
                    refusals.push(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownFieldWrite {
                            operation: op.key.clone(),
                            field: field.clone(),
                        },
                        detail: format!(
                            "operation {} effect writes {}, which is not a declared field member \
                             or navigation relationship",
                            op.key.node, field.node
                        ),
                    });
                }
            }
            // FR-013: an every-object entry and a receiver-scoped entry for
            // one field cannot both be authored; the frame is refused, never
            // merged.
            for field in &op.effect.receiver_modifies {
                if op.effect.modifies.contains(field) {
                    refusals.push(ModelRefusal {
                        code: Code::InvalidModelBinding,
                        cause: ModelRefusalCause::ConflictingBinding {
                            key: field.clone(),
                            member: None,
                        },
                        detail: format!(
                            "operation {} frame holds both `modifies {name}` and `modifies \
                             self.{name}` for {}",
                            op.key.node,
                            field.node,
                            name = field.node.rsplit('/').next().unwrap_or(&field.node),
                        ),
                    });
                }
            }
            for target in op.effect.creates.iter().chain(&op.effect.deletes) {
                if !index.is_object_type(target) {
                    refusals.push(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownEffectType {
                            operation: op.key.clone(),
                            type_name: target.clone(),
                        },
                        detail: format!(
                            "operation {} effect names type {}, which is not a declared object type",
                            op.key.node, target.node
                        ),
                    });
                }
            }
            if let Some(redefines) = &op.redefines {
                if !index.is_field_member(redefines) && !index.is_operation_member(redefines) {
                    refusals.push(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownMember {
                            record: op.key.clone(),
                            member: redefines.clone(),
                        },
                        detail: format!(
                            "operation member {} redefines {}, which is not a declared field or operation member",
                            op.key.node, redefines.node
                        ),
                    });
                }
            }
            for (member, clauses) in [("pre", &op.requires), ("post", &op.ensures)] {
                for clause in clauses {
                    if !admitted_clause_language(&clause.language) {
                        refusals.push(ModelRefusal {
                            code: Code::InvalidModelBinding,
                            cause: ModelRefusalCause::IntakeMalformedDeclaration {
                                node: op.key.node.clone(),
                                artifact: clause.artifact.clone(),
                                span: clause.span,
                                member: MemberPath::new(MemberRoot::Operation)
                                    .name(member)
                                    .index(clause.position)
                                    .name("language"),
                            },
                            detail: format!(
                                "operation {} has an invalid {member} clause language {:?}",
                                op.key.node, clause.language
                            ),
                        });
                    }
                }
            }
        }
        // FR-152 systems-model records validate their own references
        // independently (crate::model::systems); FR-150's phase 1 does
        // not concern itself with them.
        DomainPackageRecord::Relationship(relationship) => {
            // A systems-model connection has no source role and no slot in a
            // declaring type's `relationships` array; its ends are resolved
            // by the systems boundary rather than this business-relationship
            // rule. A dangling end of a business relationship is refused here
            // once per end (FR-085-AC-1), naming that end alone.
            let is_business =
                relationship.source.role.is_some() || relationship.declared_at.is_some();
            if is_business {
                for (label, end) in [
                    ("source", &relationship.source),
                    ("target", &relationship.target),
                ] {
                    if index.is_object_type(&end.type_identity) {
                        continue;
                    }
                    if !index.declares(&end.type_identity) {
                        let member = MemberPath::new(MemberRoot::Relationship).name(label);
                        refusals.push(ModelRefusal {
                            code: Code::MissingDeclaration,
                            cause: ModelRefusalCause::UnknownRelationshipEnd {
                                relationship: relationship.key.clone(),
                                missing: end.type_identity.clone(),
                                member: member.clone(),
                            },
                            detail: format!(
                                "{}: {member}: {} is not a declared type",
                                relationship.key.node, end.type_identity.node
                            ),
                        });
                        continue;
                    }
                    // The end names a declaration of another meaning. The
                    // source is read at the declaring type's slot; the target
                    // at the relationship's own `target` member.
                    let (member, detail) = if label == "source" {
                        let member = relationship.declared_at.as_ref().map_or_else(
                            || MemberPath::new(MemberRoot::Relationship),
                            |slot| {
                                MemberPath::type_definition()
                                    .name("relationships")
                                    .index(slot.index)
                            },
                        );
                        let detail = format!(
                            "{}: {member}: relationship source owner {} is not an object type",
                            relationship.key.node, end.type_identity.node
                        );
                        (member, detail)
                    } else {
                        (
                            MemberPath::new(MemberRoot::Relationship).name("target"),
                            format!(
                                "{}: Relationship.target: {} is not a declared object type",
                                relationship.key.node, end.type_identity.node
                            ),
                        )
                    };
                    refusals.push(ModelRefusal {
                        code: Code::InvalidModelBinding,
                        cause: malformed_at(domain_package, &relationship.key, member),
                        detail,
                    });
                }
            }
        }
        DomainPackageRecord::Component(_)
        | DomainPackageRecord::Endpoint(_)
        | DomainPackageRecord::Allocation(_) => {}
        // model-complete.md's "Populations" row: each member type names
        // a declared object type; a member naming a declaration of another
        // meaning refuses `malformed-declaration` (TC-235 M10 run 10, FR-208-AC-9)
        // and one naming nothing refuses `missing_declaration`/`missing-name`.
        DomainPackageRecord::Population(population) => {
            for (position, type_name) in population.member_types.iter().enumerate() {
                if !index.is_object_type(type_name) && index.declares(type_name) {
                    refusals.push(ModelRefusal {
                        code: Code::InvalidModelBinding,
                        cause: malformed_at(
                            domain_package,
                            &population.key,
                            MemberPath::new(MemberRoot::PopulationDefinition)
                                .name("members")
                                .index(position),
                        ),
                        detail: format!(
                            "population {} names member type {}, a declaration of another meaning, not an object type",
                            population.key.node, type_name.node
                        ),
                    });
                } else if !index.is_object_type(type_name) {
                    refusals.push(ModelRefusal {
                        code: Code::MissingDeclaration,
                        cause: ModelRefusalCause::UnknownPopulationMemberType {
                            population: population.key.clone(),
                            type_name: type_name.clone(),
                        },
                        detail: format!(
                            "population {} names member type {}, which is not a declared object type",
                            population.key.node, type_name.node
                        ),
                    });
                }
            }
        }
    }
    // Always runs, even when an earlier check above already pushed a
    // refusal for this node (H1 finding, PR #228 review): a node whose own
    // reference checks already fail is not exempted from also being a
    // duplicate key, and skipping this insert on an earlier failure left a
    // later node with the same key believing it saw that key for the first
    // time, silently losing `conflicting-binding` for the later node.
    if !seen_keys.insert(key) {
        refusals.push(ModelRefusal {
            code: Code::InvalidModelBinding,
            cause: ModelRefusalCause::ConflictingBinding {
                key: key.clone(),
                member: None,
            },
            detail: format!(
                "{} is declared by more than one record in this domain package",
                key.node
            ),
        });
    }
    refusals
}

/// Every FR-154 refusal the domain package's own nodes expose, in node
/// order (`model-complete.md`:73: "Nodes are read ascending by declaration
/// key"), then in FR-154's table order within that node (`check_node`'s own
/// doc: every failing check for that node, not only the first). Never stops
/// at the first failing node -- TC-195 N08's own two refusals, reported
/// together in node order, are exactly this shape
/// (`model-complete.md`:80). `domain_package` is caller-supplied, not
/// validated on the way in except for this function's own empty-component
/// and colliding-key checks, which run first per node. Membership is
/// checked by the record's whole [`DeclarationKey`] (`package`/`node`,
/// #131): a reference matching some declared type's `node` but naming a
/// different `package` is exactly as dangling as one matching nothing.
fn validate_references(domain_package: &DomainPackage, index: &RecordIndex) -> Vec<ModelRefusal> {
    // `model-complete.md`:73: "Nodes are read ascending by declaration key."
    // Every following check -- the per-node malformed-key check, the
    // dangling-reference checks, and the collision check -- runs over this
    // sorted order, not `domain_package.records`' own input order, so two
    // domain packages that differ only in record order refuse identically.
    let mut records: Vec<&DomainPackageRecord> = domain_package.records.iter().collect();
    records.sort_by(|a, b| a.key().cmp(b.key()));
    // FR-154's own row order: node (declaration) order first, then table
    // order within one node -- `missing-name` (row 4) before
    // `conflicting-binding` (row 6). Folded into one pass over the sorted
    // `records`, not several: a standalone collision pre-pass over every
    // record before any dangling-reference check ran would report a *later*
    // node's duplicate key ahead of an *earlier* node's own dangling
    // reference, applying FR-154's table order globally instead of within
    // each node -- the wrong axis. `DeclarationKey` is `package`/`node`
    // only, so two records sharing one key collide for real and must
    // refuse here, not silently let the later record replace or shadow the
    // earlier one in `Index`'s by-key maps/sets.
    let mut seen_keys: std::collections::HashSet<&DeclarationKey> =
        std::collections::HashSet::new();
    let mut refusals = Vec::new();
    for record in records {
        refusals.extend(check_node(record, index, domain_package, &mut seen_keys));
    }
    refusals
}

#[cfg(all(test, not(feature = "test-heavy")))]
thread_local! {
    /// How many times [`build`] has run on this thread. Observation only: it
    /// changes no result. Unit tests read it through [`build_calls`] to
    /// count how often a caller normalizes a package.
    static BUILD_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// How many units of per-declaration work [`build`] has done on this
    /// thread: ancestor-walk steps, inherited-member facts and member
    /// identity hashes. Observation only; unit tests read it through
    /// [`work_steps`] to show a refused normalization's work is bounded by
    /// the limit, not by the package.
    static WORK_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// How many times [`build`] has run on the current thread (test-only).
#[cfg(all(test, not(feature = "test-heavy")))]
pub(crate) fn build_calls() -> usize {
    BUILD_CALLS.with(std::cell::Cell::get)
}

/// How many units of per-declaration work [`build`] has done on the
/// current thread (test-only; see `WORK_STEPS`).
#[cfg(all(test, not(feature = "test-heavy")))]
fn work_steps() -> u64 {
    WORK_STEPS.with(std::cell::Cell::get)
}

/// Counts one unit of per-declaration work in a test build; a no-op
/// otherwise.
#[inline]
fn work_step() {
    #[cfg(all(test, not(feature = "test-heavy")))]
    WORK_STEPS.with(|steps| steps.set(steps.get() + 1));
}

/// Resolve the type that owns a systems end. A port belongs to its part's
/// owning type, while a part and an operation name their owning type directly.
fn element_owner<'a>(
    key: &DeclarationKey,
    records: &HashMap<&DeclarationKey, &'a DomainPackageRecord>,
) -> Option<&'a DeclarationKey> {
    match records.get(key)? {
        DomainPackageRecord::ObjectType(record) => Some(&record.key),
        DomainPackageRecord::Process(record) => Some(&record.key),
        DomainPackageRecord::Component(record) => Some(&record.owning_type),
        DomainPackageRecord::OperationMember(record) => Some(&record.owner),
        DomainPackageRecord::Endpoint(record) => match records.get(&record.owning_component)? {
            DomainPackageRecord::Component(component) => Some(&component.owning_type),
            _ => None,
        },
        _ => None,
    }
}

/// Phase-2 member owners of the records that are not fields, clauses or
/// operations: a variant case's type, and systems members in source-end order. A connection or allocation has
/// a qualify fact at each end, even when both ends resolve to the same type.
fn record_member_owners<'a>(
    record: &'a DomainPackageRecord,
    records: &HashMap<&DeclarationKey, &'a DomainPackageRecord>,
) -> Vec<&'a DeclarationKey> {
    match record {
        DomainPackageRecord::Component(part) => vec![&part.owning_type],
        DomainPackageRecord::Endpoint(port) => element_owner(&port.owning_component, records)
            .into_iter()
            .collect(),
        DomainPackageRecord::Relationship(relationship) => {
            let source = element_owner(&relationship.source.type_identity, records);
            if relationship.source.role.is_some()
                || !matches!(
                    records.get(&relationship.source.type_identity),
                    Some(DomainPackageRecord::Endpoint(_))
                )
            {
                source.into_iter().collect()
            } else {
                source
                    .into_iter()
                    .chain(element_owner(&relationship.target.type_identity, records))
                    .collect()
            }
        }
        DomainPackageRecord::Allocation(allocation) => {
            element_owner(&allocation.source_element, records)
                .into_iter()
                .chain(element_owner(&allocation.target_element, records))
                .collect()
        }
        // A variant case is a member of its variant type (FR-081).
        DomainPackageRecord::Variant(case) => vec![&case.owner],
        _ => Vec::new(),
    }
}

/// Every type in topological order (parents before children, ties by
/// ascending index), and which types that order places. A type on or below a
/// supertype cycle is not placed.
fn topological_order(parents: &[Vec<usize>]) -> (Vec<usize>, Vec<bool>) {
    let mut pending: Vec<usize> = parents.iter().map(Vec::len).collect();
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); parents.len()];
    for (child, direct) in parents.iter().enumerate() {
        for &parent in direct {
            children[parent].push(child);
        }
    }
    let mut ready: BinaryHeap<Reverse<usize>> = pending
        .iter()
        .enumerate()
        .filter(|(_, count)| **count == 0)
        .map(|(at, _)| Reverse(at))
        .collect();
    let mut order = Vec::with_capacity(parents.len());
    let mut placed = vec![false; parents.len()];
    while let Some(Reverse(at)) = ready.pop() {
        placed[at] = true;
        order.push(at);
        for &child in &children[at] {
            pending[child] -= 1;
            if pending[child] == 0 {
                ready.push(Reverse(child));
            }
        }
    }
    (order, placed)
}

/// Every effective member, by type index and then ascending original key: one
/// segment of the view's row store per type.
struct MemberStore<'t> {
    segments: Vec<Segment>,
    type_keys: &'t [DeclarationKey],
}

impl<'t> MemberStore<'t> {
    fn new(type_keys: &'t [DeclarationKey]) -> Self {
        Self {
            segments: vec![Segment::default(); type_keys.len()],
            type_keys,
        }
    }

    /// How many effective members `type_key` has.
    fn member_count(&self, type_key: &DeclarationKey) -> u64 {
        self.type_keys
            .binary_search(type_key)
            .map_or(0, |at| length_amount(self.segments[at].rows().len()))
    }

    /// Whether `member` is an effective member of the type at `at`.
    fn contains(&self, at: usize, member: DeclIdx) -> bool {
        self.segments[at].position(member).is_some()
    }

    /// Marks `(at, member)` as not the member a name resolves to.
    fn hide(&mut self, at: usize, member: DeclIdx) {
        self.segments[at].hide(member);
    }
}

/// The member segment of the type whose directly declared members are
/// `direct`, ascending with repeats, and whose direct parents are `parents`:
/// the linear merge of the parents' segments and `direct`. Each member holds
/// one qualify fact per direct declaration of it and one inherit fact per
/// direct parent that has it, each inherit fact charged as it forms.
struct MemberMerge {
    rows: Vec<Row>,
    facts: Vec<StoredFact>,
    /// The next unmerged row of each direct parent.
    cursors: Vec<usize>,
}

impl MemberMerge {
    fn run(
        &mut self,
        direct: &[DeclIdx],
        parents: &[usize],
        store: &MemberStore<'_>,
        charges: &mut Charges<'_>,
    ) -> Result<Segment, NormalizationIncomplete> {
        self.rows.clear();
        self.facts.clear();
        self.cursors.clear();
        self.cursors.resize(parents.len(), 0);
        let mut declared = 0;
        loop {
            let inherited = self
                .cursors
                .iter()
                .zip(parents)
                .filter_map(|(&cursor, &parent)| store.segments[parent].rows().get(cursor))
                .map(|row| row.original)
                .min();
            let Some(member) = direct
                .get(declared)
                .copied()
                .into_iter()
                .chain(inherited)
                .min()
            else {
                break;
            };
            while direct.get(declared) == Some(&member) {
                self.facts.push(StoredFact::Qualify);
                declared += 1;
            }
            for (cursor, &parent) in self.cursors.iter_mut().zip(parents) {
                let at_member = store.segments[parent]
                    .rows()
                    .get(*cursor)
                    .is_some_and(|row| row.original == member);
                if !at_member {
                    continue;
                }
                work_step();
                charges.fact()?;
                self.facts.push(StoredFact::Inherit {
                    parent,
                    position: *cursor,
                });
                *cursor += 1;
            }
            self.rows.push(Row {
                original: member,
                facts_end: self.facts.len(),
            });
        }
        Ok(Segment::new(&self.rows, &self.facts))
    }
}

/// The placed supertype graph, for the two questions phase 4 asks of it:
/// whether one type is a proper ancestor of another, and the least path
/// between them. Both are answered on demand for the types a contested
/// redefinition names, never for every type.
struct Lineage<'t> {
    type_keys: &'t [DeclarationKey],
    type_ix: &'t HashMap<DeclarationKey, usize>,
    parents: &'t [Vec<usize>],
    /// Each queried type's proper ancestors.
    proper: HashMap<usize, HashSet<usize>>,
}

impl<'t> Lineage<'t> {
    fn new(
        type_keys: &'t [DeclarationKey],
        type_ix: &'t HashMap<DeclarationKey, usize>,
        parents: &'t [Vec<usize>],
    ) -> Self {
        Self {
            type_keys,
            type_ix,
            parents,
            proper: HashMap::new(),
        }
    }

    /// Whether `descendant` is a proper descendant of `ancestor`.
    fn dominates(&mut self, descendant: &DeclarationKey, ancestor: &DeclarationKey) -> bool {
        let (Some(&descendant), Some(&ancestor)) =
            (self.type_ix.get(descendant), self.type_ix.get(ancestor))
        else {
            return false;
        };
        descendant != ancestor && self.proper_ancestors(descendant).contains(&ancestor)
    }

    fn proper_ancestors(&mut self, at: usize) -> &HashSet<usize> {
        let parents = self.parents;
        self.proper.entry(at).or_insert_with(|| {
            let mut found: HashSet<usize> = HashSet::new();
            let mut stack: Vec<usize> = parents[at].clone();
            while let Some(next) = stack.pop() {
                if found.insert(next) {
                    stack.extend(parents[next].iter().copied());
                }
            }
            found
        })
    }

    /// The types on the least path from `from` (exclusive) to `to`
    /// (inclusive): the first path in ascending-key depth-first order, empty
    /// when `from` is `to` or no path exists.
    fn least_path(&self, from: &DeclarationKey, to: &DeclarationKey) -> Vec<DeclarationKey> {
        let (Some(&from), Some(&to)) = (self.type_ix.get(from), self.type_ix.get(to)) else {
            return Vec::new();
        };
        if from == to {
            return Vec::new();
        }
        let mut dead: HashSet<usize> = HashSet::new();
        // Each frame is a type on the current path and the next parent to try.
        let mut stack: Vec<(usize, usize)> = vec![(from, 0)];
        while let Some(&(at, next)) = stack.last() {
            let Some(&parent) = self.parents[at].get(next) else {
                dead.insert(at);
                stack.pop();
                continue;
            };
            if let Some(frame) = stack.last_mut() {
                frame.1 += 1;
            }
            if parent == to {
                let mut path: Vec<DeclarationKey> = stack
                    .iter()
                    .skip(1)
                    .map(|(visited, _)| self.type_keys[*visited].clone())
                    .collect();
                path.push(self.type_keys[to].clone());
                return path;
            }
            if !dead.contains(&parent) {
                stack.push((parent, 0));
            }
        }
        Vec::new()
    }
}

/// Normalize `domain_package`, charging `meter` inside each phase as the
/// work happens (see the module docs). Every charge is made in
/// `value-accounting.md`'s charge order before the work it prices grows any
/// further, and the first denied charge stops normalization.
#[implements("FR-056-AC-2")]
fn build(
    domain_package: &DomainPackage,
    meter: &mut NormalizationMeter,
) -> Result<(ViewBody, RecordIndex), Denial> {
    #[cfg(all(test, not(feature = "test-heavy")))]
    BUILD_CALLS.with(|calls| calls.set(calls.get() + 1));
    validate_selection(domain_package)?;
    // `normalize.record` charges once per IR node, in node order
    // (`value-accounting.md`:489), before the index over those nodes is
    // built. Under FSpec's inline shape (`model-complete.md`:155/159/160,
    // :270/271) a supertype, redefinition or subsetting relationship is a
    // property of the declaration record that owns it, never a record of
    // its own, so `records.len()` is the exact IR node count. Only the
    // running position is charged (#141 F11).
    let declared_record_count = domain_package
        .declared_record_count
        .unwrap_or(domain_package.records.len());
    let retained_records = meter.consumed(NormalizationLimitKind::DeclarationRecords);
    for position in 0..declared_record_count {
        meter.charge(Charge::new(NormalizationChargePoint::NormalizeRecord).size(
            NormalizationLimitKind::DeclarationRecords,
            retained_records.saturating_add(length_amount(position + 1)),
        ))?;
    }
    if !domain_package.intake_refusals.is_empty() {
        let mut refusals = intake_state_machine_refusals(domain_package);
        let preserves_reader_constraint_order = refusals.is_empty()
            && domain_package.intake_refusals.iter().all(|refusal| {
                matches!(
                    &refusal.cause,
                    ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
                        if member
                            .to_string()
                            .starts_with("TypeDefinition.constraints[")
                )
            });

        refusals.extend(domain_package.intake_refusals.iter().cloned());
        if !preserves_reader_constraint_order {
            // Stable: other refusal groups keep node order and machine missing members stay before references.
            refusals.sort_by(|left, right| {
                crate::model::intake::refusal_node(left)
                    .cmp(&crate::model::intake::refusal_node(right))
            });
        }
        if let Ok(refusals) = Refusals::try_from(refusals) {
            return Err(Denial::Refused(refusals));
        }
    }
    if let Ok(refusals) = Refusals::try_from(validate_record_value_meanings(domain_package)) {
        return Err(Denial::Refused(refusals));
    }
    if let Ok(refusals) = Refusals::try_from(validate_option_types(domain_package)) {
        return Err(Denial::Refused(refusals));
    }
    if let Ok(refusals) = Refusals::try_from(validate_process_meanings(domain_package)) {
        return Err(Denial::Refused(refusals));
    }
    let index = RecordIndex::build(domain_package);
    // FSL #199: every `normalize.record` charge above is admitted before any
    // intake refusal is reported. `model-complete.md`:80: "Intake reports
    // every such refusal in node order, and then no later phase runs".
    if let Ok(refusals) = Refusals::try_from(validate_references(domain_package, &index)) {
        return Err(Denial::Refused(refusals));
    }
    let limits = *meter.limits();
    let mut charges = Charges::new(meter);
    let type_keys: Vec<DeclarationKey> = index.normalizable_types().cloned().collect();

    // Phase 2: owner-less type facts first, then each owner's member facts
    // in key order. The owners of systems members (resolved through the
    // admitted declarations) and of variant cases are found before any
    // effective identity is minted.
    let records_by_key: HashMap<_, _> = domain_package
        .records
        .iter()
        .map(|record| (record.key(), record))
        .collect();
    let mut systems_by_owner: HashMap<DeclarationKey, Vec<DeclarationKey>> = HashMap::new();
    for record in &domain_package.records {
        for owner in record_member_owners(record, &records_by_key) {
            systems_by_owner
                .entry(owner.clone())
                .or_default()
                .push(record.key().clone());
        }
    }
    let mut direct_members = Vec::with_capacity(type_keys.len());
    for type_key in &type_keys {
        let mut members: Vec<DeclarationKey> = index
            .sorted_direct_fields(&domain_package.records, type_key)
            .iter()
            .map(|field| field.key.clone())
            .collect();
        members.extend(
            index
                .sorted_direct_clauses(&domain_package.records, type_key)
                .iter()
                .map(|clause| clause.key.clone()),
        );
        members.extend(
            index
                .direct_operations(type_key)
                .iter()
                .map(|operation| index.key(*operation).clone()),
        );
        members.extend(systems_by_owner.remove(type_key).unwrap_or_default());
        // Handle order is key order, so the merge below compares integers.
        let mut members: Vec<DeclIdx> = members
            .iter()
            .map(|member| index.interned(member))
            .collect();
        members.sort_unstable();
        direct_members.push(members);
    }
    for _ in &type_keys {
        charges.fact()?;
    }
    for members in &direct_members {
        for _ in members {
            charges.fact()?;
        }
    }

    // Phase 3, type level. A type is placed by a topological pass over the
    // direct supertype edges; one on or below a cycle is not. A placed type
    // charges one `normalize.cycle-check` (`L = 1`) and one `normalize.fact`
    // per direct edge, however many paths reach its target. An unplaced type
    // is explored by path (`cycle_walk`), only to report its cycles.
    let type_ix: HashMap<DeclarationKey, usize> = type_keys
        .iter()
        .enumerate()
        .map(|(at, key)| (key.clone(), at))
        .collect();
    let parents: Vec<Vec<usize>> = type_keys
        .iter()
        .map(|key| {
            let mut direct: Vec<usize> = index
                .sorted_generals(key)
                .iter()
                .filter_map(|general| type_ix.get(general).copied())
                .collect();
            direct.dedup();
            direct
        })
        .collect();
    let (topological, placed) = topological_order(&parents);
    // FSL #193: every generalization cycle any unplaced type's own walk
    // closes, tagged with its charge-order key `(type_key, path)`,
    // deduplicated by edge set only once every type is walked (a declaration
    // is refused once per cycle it lies on; see the module docs).
    let mut cycle_candidates: Vec<CycleCandidate> = Vec::new();
    let mut edges_followed: u64 = 0;
    for (at, type_key) in type_keys.iter().enumerate() {
        if placed[at] {
            for _ in &parents[at] {
                work_step();
                charges.cycle_check(1)?;
                edges_followed = edges_followed.saturating_add(1);
                if edges_followed > limits.ancestor_steps {
                    return Err(Denial::Incomplete(NormalizationIncomplete {
                        limit_kind: NormalizationLimitKind::AncestorSteps,
                        limit: limits.ancestor_steps,
                        consumed: limits.ancestor_steps,
                        next_charge: 1,
                        charge_point: NormalizationChargePoint::ModelAncestorEdge,
                    }));
                }
                charges.fact()?;
            }
        } else {
            for closing in cycle_walk(type_key, &index, limits.ancestor_steps, &mut charges)? {
                cycle_candidates.push(CycleCandidate {
                    type_key: type_key.clone(),
                    path: closing.path,
                    cycle: closing.cycle,
                    directed_edges: closing.directed_edges,
                });
            }
        }
    }

    // Every type's identity: its structural identity is its own original
    // key, so it is known before any member links to it.
    let type_ids: Vec<EffectiveId> = type_keys
        .iter()
        .map(|key| effective_id_of(None, key))
        .collect();

    // Phase 3, member level, in topological order: each type's directly
    // declared members (their qualify facts were charged in phase 2) and the
    // members it inherits. An inherited effective member records one inherit
    // fact per direct parent that has the member, linked to that parent's
    // member, and no qualify fact (TC-195 N01). The charges are all
    // `normalize.fact`, so charging as each member forms is the charge order.
    let mut store = MemberStore::new(&type_keys);
    let mut merge = MemberMerge {
        rows: Vec::new(),
        facts: Vec::new(),
        cursors: Vec::new(),
    };
    for &at in &topological {
        let segment = merge.run(&direct_members[at], &parents[at], &store, &mut charges)?;
        store.segments[at] = segment;
    }
    drop(merge);
    drop(direct_members);

    // FSL #193: keep each distinct cycle's own first (charge-order-earliest)
    // closing extension, refused at each declaration on it and reported once
    // every phase 2/3 charge is admitted; `value-accounting.md:509`: "a stage that
    // reports a refusal ends checking: no later stage runs or charges".
    cycle_candidates.sort_by(|a, b| {
        a.type_key
            .cmp(&b.type_key)
            .then_with(|| a.path.cmp(&b.path))
    });
    let mut seen_edge_sets: HashSet<Vec<(DeclarationKey, DeclarationKey)>> = HashSet::new();
    let mut phase3_refusals: Vec<ModelRefusal> = Vec::new();
    for candidate in cycle_candidates {
        if seen_edge_sets.insert(candidate.directed_edges) {
            phase3_refusals.extend(specialization_cycle_refusals(&candidate.cycle));
        }
    }
    if let Ok(refusals) = Refusals::try_from(phase3_refusals) {
        return Err(Denial::Refused(refusals));
    }
    let type_effective_ids: HashMap<DeclarationKey, EffectiveId> = type_keys
        .iter()
        .cloned()
        .zip(type_ids.iter().cloned())
        .collect();

    // Phase 4: every type's own field-redefinition conflicts, run only now
    // that every type's phase 2/3 has finished (see the module docs): a
    // redefinition's owner can sort after `type_key` in `type_keys`'
    // ascending order, and its own effective member count (`m`,
    // `value-accounting.md:455`) and type derivation-fact count (`f(o)`,
    // `:456`) must already exist regardless of which type's turn happens to
    // reach it first.
    let mut reaching = Reaching::classify(&index, &type_keys, &parents, &topological, &store);
    let mut lineage = Lineage::new(&type_keys, &type_ix, &parents);

    // `normalize.redefinition-check` (`value-accounting.md:455`) charges
    // `m + r` once per redefining member in the *entire domain package* --
    // field and operation alike -- ascending by the member's own key (there
    // is no separate redefinition-record key under FSpec's inline
    // `redefines` property), `r` the count of members already checked
    // before it in this same domain-package-wide sequence. Each redefining
    // member is the spec's own priced unit, tested once against its own
    // owning type, never once per (member, effective type reaching it) pair.
    let mut all_redefining_members: Vec<(&DeclarationKey, &DeclarationKey)> = domain_package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::FieldMember(member) if member.redefines.is_some() => {
                Some((&member.key, &member.owner))
            }
            DomainPackageRecord::OperationMember(operation) if operation.redefines.is_some() => {
                Some((&operation.key, &operation.owner))
            }
            _ => None,
        })
        .collect();
    all_redefining_members.sort_by(|a, b| a.0.cmp(b.0));
    for (r, (_key, owner)) in all_redefining_members.iter().enumerate() {
        // `store` holds every effective field, clause and operation, so its
        // count is the complete `m` used by redefinition accounting.
        let m = store.member_count(owner);
        charges.charge(
            Charge::new(NormalizationChargePoint::NormalizeRedefinitionCheck)
                .work(m.saturating_add(length_amount(r))),
        )?;
    }

    // Phase-4 redefine facts are derivation facts too
    // (`value-accounting.md:453`), charged as `normalize.fact`, continuing
    // phase 2/3's running count, strictly between every
    // `normalize.redefinition-check` ("before its first `normalize.fact`",
    // `:455`) and every `normalize.conflict-check` ("after its last
    // `normalize.fact`", `:456`). Their charges differ only in the running
    // count, so each type's are charged as soon as that type's plan counts
    // them. Nothing is resolved until every phase-4 charge is admitted:
    // planning counts each type's facts and prices its contested groups, the
    // charges run in charge order, and only then are each type's edges
    // gathered again and resolved.
    //
    // Each `normalize.conflict-check` charge is `(type, target, work_units)`;
    // type index order is effective-identity order and handle order is key
    // order, so sorting by them is `value-accounting.md:456`'s "ascending by
    // effective member key" (FSL #195).
    let mut conflict_charges: Vec<(usize, DeclIdx, u64)> = Vec::new();
    let mut phase4_fact_count: u64 = 0;
    let mut phase4_facts_charged: u64 = 0;
    for at in 0..type_keys.len() {
        reaching.gather(at);
        plan_redefinitions(
            at,
            &reaching,
            &store,
            &mut phase4_fact_count,
            &mut conflict_charges,
        );
        while phase4_facts_charged < phase4_fact_count {
            charges.fact()?;
            phase4_facts_charged += 1;
        }
    }
    conflict_charges.sort_by_key(|&(at, target, _)| (at, target));
    for &(_, _, work) in &conflict_charges {
        charges.charge(Charge::new(NormalizationChargePoint::NormalizeConflictCheck).work(work))?;
    }
    drop(conflict_charges);
    let types = TypeNames {
        index: &index,
        keys: &type_keys,
        ids: &type_ids,
    };
    let mut phase4_refusal_candidates: Vec<(Phase4Rank, ModelRefusal)> = Vec::new();
    for at in 0..type_keys.len() {
        reaching.gather(at);
        resolve_redefinitions(
            at,
            &reaching,
            &types,
            &mut store,
            &mut lineage,
            &mut phase4_refusal_candidates,
        );
    }
    phase4_refusal_candidates.sort_by(|a, b| a.0.cmp(&b.0));
    // A `normalize.redefinition-check` refusal's rank is the redefining
    // member's own key alone (`Phase4Rank::RedefinitionCheck`), matching its
    // domain-package-wide, once-per-record charge above: every descendant
    // type that independently reaches the same broken redefining member
    // derives the identical rank and an identical refusal, so a dedup by
    // rank keeps each reported exactly once. A `normalize.conflict-check`
    // refusal's rank also carries the resolving type's own effective
    // identity, so two different types' own conflicts never collapse here.
    phase4_refusal_candidates.dedup_by(|a, b| a.0 == b.0);
    // `value-accounting.md:481`'s "checking is exhaustive within a stage":
    // every phase-4 charge above is admitted before these refusals are
    // reported, and `:482`'s "a stage that reports a refusal ends checking"
    // keeps phase 5 from charging.
    if let Ok(refusals) = Refusals::try_from(
        phase4_refusal_candidates
            .into_iter()
            .map(|(_, refusal)| refusal)
            .collect::<Vec<_>>(),
    ) {
        return Err(Denial::Refused(refusals));
    }

    // Phase 5: `normalize.declaration` per effective declaration --
    // "effective types, then effective members, each ascending by effective
    // member key" (`value-accounting.md:494`, FSL #195): `(owner effective
    // type identity, original declaration key)` (`model-complete.md`:206).
    for _ in &type_keys {
        charges.declaration()?;
    }
    // Every `normalize.declaration` charge is the same unit, and the rows are
    // already in effective-identity order, so members are charged by count.
    let members: usize = store
        .segments
        .iter()
        .map(|segment| segment.rows().len())
        .sum();
    for _ in 0..members {
        charges.declaration()?;
        work_step();
    }
    let type_rows = type_segment(
        &type_keys
            .iter()
            .map(|key| index.interned(key))
            .collect::<Vec<_>>(),
        &parents,
    );
    let declarations = StoredDeclarations::Rows(Arc::new(RowStore::new(
        index.shared_keys(),
        type_rows,
        store.segments,
    )));

    // ADR-013 §8 OQ-E: one universe per connected component of the
    // object-type supertype graph, never one universe over every root type
    // in the domain package (`model-complete.md`'s "Object universe").
    let object_keys: Vec<DeclarationKey> = index.object_types().cloned().collect();
    let component_of = connected_components(&object_keys, &index);
    let mut members_by_component: HashMap<usize, Vec<DeclarationKey>> = HashMap::new();
    for key in &object_keys {
        members_by_component
            .entry(component_of[key])
            .or_default()
            .push(key.clone());
    }
    let mut components: Vec<(Vec<DeclarationKey>, ObjectUniverse)> = members_by_component
        .into_values()
        .map(|members| {
            let mut root_types: Vec<EffectiveId> = members
                .iter()
                .filter(|key| !index.is_non_root(key))
                .map(|key| type_effective_ids[key].clone())
                .collect();
            root_types.sort();
            let universe = ObjectUniverse {
                model_selection: domain_package.model_selection.clone(),
                root_types,
            };
            (members, universe)
        })
        .collect();
    // Universes ascend by their first root type identity (`None`, a component
    // with no root type, arises only on a package already refused above).
    components.sort_by_key(|(_, universe)| universe.root_types.first().cloned());
    let mut universe_index_by_type: BTreeMap<DeclarationKey, usize> = BTreeMap::new();
    for (component_index, (members, _)) in components.iter().enumerate() {
        for member in members {
            universe_index_by_type.insert(member.clone(), component_index);
        }
    }
    let mut ordered = components.into_iter().map(|(_, universe)| universe);
    // A domain package with no declared object type at all still produces
    // exactly one (empty) universe.
    let first = ordered.next().unwrap_or_else(|| ObjectUniverse {
        model_selection: domain_package.model_selection.clone(),
        root_types: Vec::new(),
    });
    let universes = ObjectUniverses {
        first,
        rest: ordered.collect(),
    };
    // Each population's bindings are admitted into its first member type's
    // universe, or the first universe when it declares no member type.
    // Intake has already refused a member type that is not a declared
    // object type (`UnknownPopulationMemberType`), so every member type
    // here has a universe.
    let populations = domain_package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::Population(population) => Some(population),
            _ => None,
        })
        .map(|population| {
            let universe_index = population
                .member_types
                .first()
                .map_or(0, |type_key| universe_index_by_type[type_key]);
            (
                population.key.clone(),
                PopulationEntry {
                    record: population.clone(),
                    universe_index,
                },
            )
        })
        .collect();

    let type_identities = type_keys
        .iter()
        .map(|key| (key.clone(), type_effective_ids[key].clone()))
        .collect();
    let view = ViewBody {
        declarations,
        types: Arc::new(TypeCatalog::new(type_identities)),
        universes,
        universe_index_by_type,
        populations,
        limits,
    };
    Ok((view, index))
}

/// The effective types segment: each type's qualify fact and one inherit
/// fact per direct parent, linked to that parent's row.
fn type_segment(handles: &[DeclIdx], parents: &[Vec<usize>]) -> Segment {
    let mut rows = Vec::with_capacity(handles.len());
    let mut facts = Vec::new();
    for (&original, direct) in handles.iter().zip(parents) {
        facts.push(StoredFact::Qualify);
        facts.extend(direct.iter().map(|&parent| StoredFact::Inherit {
            parent,
            position: parent,
        }));
        rows.push(Row {
            original,
            facts_end: facts.len(),
        });
    }
    Segment::new(&rows, &facts)
}

/// One redefining member's contest for its `redefines` target, reachable
/// at a type from `owner`, the type itself or one of its ancestors, as a
/// refusal or a dominance contest reads it. `redefining` is both this edge's
/// identity and the node F1 requires every refusal to cite -- there is no
/// separate redefinition-record key under FSpec's inline shape
/// (`model-complete.md`:159/160/270/271).
struct RedefinitionEdge {
    owner: DeclarationKey,
    redefining: DeclarationKey,
}

/// One `redefines` property, classified once: everything about it that does
/// not depend on the type it reaches.
#[derive(Clone, Copy)]
struct Redefinition {
    /// The type index of the redefining member's owner.
    owner: usize,
    redefining: DeclIdx,
    target: DeclIdx,
    /// `true` for an operation redefining an operation, `false` for a field
    /// redefining a field.
    is_operation: bool,
    /// Whether the target is an effective member the owner inherits.
    inherited: bool,
}

/// Phase 4's inputs and the edges reaching one type at a time. Nothing is
/// retained per (type, redefiner) pair: [`Reaching::gather`] walks a type's
/// ancestors each time it is asked.
struct Reaching<'t> {
    parents: &'t [Vec<usize>],
    /// Each type's own redefinitions.
    redefinitions: Vec<Vec<Redefinition>>,
    /// Each type's own `(subsetting, target)` entries.
    subsettings: Vec<Vec<(DeclIdx, DeclIdx)>>,
    /// Whether the type or an ancestor has a redefinition or subsetting.
    reached: Vec<bool>,
    /// The walk that last visited each type.
    visited: Vec<usize>,
    walk: usize,
    stack: Vec<usize>,
    owners: Vec<usize>,
    /// The gathered type's redefinitions: fields, then operations, each
    /// ascending by (target, owner, redefining member).
    edges: Vec<Redefinition>,
    /// The gathered type's subsetting entries.
    subsets: Vec<(DeclIdx, DeclIdx)>,
}

impl<'t> Reaching<'t> {
    /// Classifies every type's `redefines` and `subsets` properties, in one
    /// pass over them.
    fn classify(
        index: &RecordIndex,
        type_keys: &[DeclarationKey],
        parents: &'t [Vec<usize>],
        topological: &[usize],
        store: &MemberStore<'_>,
    ) -> Self {
        let redefinitions: Vec<Vec<Redefinition>> = type_keys
            .iter()
            .enumerate()
            .map(|(at, owner)| {
                index
                    .redefiners_of_owner(owner)
                    .iter()
                    .filter_map(|redefiner| {
                        let redefining = index.key(redefiner.member);
                        let redefines = index.key(redefiner.target);
                        let is_field = redefiner.is_field
                            && index.is_field_member(redefining)
                            && index.is_field_member(redefines);
                        let is_operation = !redefiner.is_field
                            && index.is_operation_member(redefining)
                            && index.is_operation_member(redefines);
                        (is_field || is_operation).then(|| Redefinition {
                            owner: at,
                            redefining: redefiner.member,
                            target: redefiner.target,
                            is_operation,
                            inherited: index.member_owner(redefines) != Some(owner)
                                && store.contains(at, redefiner.target),
                        })
                    })
                    .collect()
            })
            .collect();
        // `model-complete.md` phase 4: one subset fact on `(T, s)` per
        // `subsets[]` entry of each field `s` whose owner is `T` or a
        // supertype of `T`. Subsetting derives no replacement, so it is never
        // contested and is priced whether or not the subsetted feature is
        // reachable at `T`.
        let subsettings: Vec<Vec<(DeclIdx, DeclIdx)>> = type_keys
            .iter()
            .map(|owner| {
                index
                    .subsetters_of_owner(owner)
                    .iter()
                    .map(|subsetter| (subsetter.member, subsetter.target))
                    .collect()
            })
            .collect();
        let mut reached = vec![false; type_keys.len()];
        for &at in topological {
            reached[at] = !redefinitions[at].is_empty()
                || !subsettings[at].is_empty()
                || parents[at].iter().any(|&parent| reached[parent]);
        }
        Self {
            parents,
            redefinitions,
            subsettings,
            reached,
            visited: vec![0; type_keys.len()],
            walk: 0,
            stack: Vec::new(),
            owners: Vec::new(),
            edges: Vec::new(),
            subsets: Vec::new(),
        }
    }

    /// Gathers the redefinitions and subsetting entries of the type at `at`
    /// and each of its ancestors, each ancestor once, over an explicit stack.
    fn gather(&mut self, at: usize) {
        self.walk += 1;
        self.owners.clear();
        self.edges.clear();
        self.subsets.clear();
        if !self.reached[at] {
            return;
        }
        self.visited[at] = self.walk;
        self.stack.push(at);
        while let Some(next) = self.stack.pop() {
            self.owners.push(next);
            for &parent in &self.parents[next] {
                if self.reached[parent] && self.visited[parent] != self.walk {
                    self.visited[parent] = self.walk;
                    self.stack.push(parent);
                }
            }
        }
        self.owners.sort_unstable();
        for &owner in &self.owners {
            self.edges.extend_from_slice(&self.redefinitions[owner]);
            self.subsets.extend_from_slice(&self.subsettings[owner]);
        }
        self.edges.sort_unstable_by_key(|edge| {
            (edge.is_operation, edge.target, edge.owner, edge.redefining)
        });
    }

    /// The gathered target groups: every redefinition of one member kind
    /// naming one target.
    fn groups(&self) -> impl Iterator<Item = &[Redefinition]> {
        self.edges.chunk_by(|left, right| {
            (left.is_operation, left.target) == (right.is_operation, right.target)
        })
    }
}

/// The names phase 4's refusals read for a type index.
struct TypeNames<'a> {
    index: &'a RecordIndex,
    keys: &'a [DeclarationKey],
    ids: &'a [EffectiveId],
}

/// Charge-order rank of one phase-4 refusal candidate: lower sorts earlier.
/// `normalize.redefinition-check` charges every redefining member before
/// phase 4's own `normalize.fact` charges, which in turn precede every
/// `normalize.conflict-check` charge (`value-accounting.md:455`, `:456`), so
/// every `RedefinitionCheck` variant sorts ahead of every `ConflictCheck`
/// variant (`#[derive(Ord)]` on an enum ranks earlier-declared variants
/// first). `RedefinitionCheck` carries the redefining member's own key alone
/// (`:455`: "ascending by declaration key"); `ConflictCheck` carries the
/// contested group's own effective member key — `(owner effective type
/// identity, target key)` (`:456`: "ascending by effective member key",
/// `model-complete.md`:206) — not the owning type's producer `DeclarationKey`
/// (FSL #195).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Phase4Rank {
    RedefinitionCheck(DeclarationKey),
    ConflictCheck(EffectiveId, DeclarationKey),
}

/// Counts the phase-4 facts of the type at `at`, whose edges `reaching` has
/// gathered, and prices its contested target groups. Nothing about the type
/// is retained beyond those.
///
/// `value-accounting.md:456`: a group of `c >= 2` redefinitions of one
/// target charges `Σ (c − 1) × f(o)` over the `c` redefining owners `o` --
/// once per edge, repeating a shared owner's own `f(o)` for every edge it
/// owns -- reachable or not (PR #228 round 2 review). A single redefiner has
/// nothing to contest and owes no charge (FSL #145). `model-complete.md:231`:
/// a reachable target derives one redefine fact on the redefining feature and
/// one on the redefined feature per inherited edge, contested or not.
fn plan_redefinitions(
    at: usize,
    reaching: &Reaching<'_>,
    store: &MemberStore<'_>,
    facts: &mut u64,
    conflict_charges: &mut Vec<(usize, DeclIdx, u64)>,
) {
    *facts += length_amount(reaching.subsets.len());
    for group in reaching.groups() {
        let target = group[0].target;
        if group.len() >= 2 {
            let fact_total: u64 = group
                .iter()
                .map(|edge| length_amount(reaching.parents[edge.owner].len() + 1))
                .sum();
            conflict_charges.push((
                at,
                target,
                fact_total.saturating_mul(length_amount(group.len() - 1)),
            ));
        }
        // An unreachable target has no member for a redefinition to resolve
        // *to* (H1 finding, PR #228 round 2 review): it derives no fact.
        let inherited = group.iter().filter(|edge| edge.inherited).count();
        if inherited > 0 && store.contains(at, target) {
            *facts += 2 * length_amount(inherited);
        }
    }
}

/// Resolves the phase-4 work of the type at `at`, whose edges `reaching` has
/// gathered, once every phase-4 charge is admitted: each target group's
/// dominance contest, its redefine facts and hidden members, and the type's
/// subset facts. A group whose owners none dominates has no winner, still
/// derives both facts per edge (`model-complete.md:231`), and is refused once
/// phase 4's charges finish (`value-accounting.md:481`). Every refusal goes to
/// `refusals`, ranked for charge order, and every remaining group is still
/// resolved (see the module docs).
#[implements("FR-081-AC-3", "FR-081-AC-6")]
fn resolve_redefinitions(
    at: usize,
    reaching: &Reaching<'_>,
    types: &TypeNames<'_>,
    store: &mut MemberStore<'_>,
    lineage: &mut Lineage<'_>,
    refusals: &mut Vec<(Phase4Rank, ModelRefusal)>,
) {
    let mut added: Vec<(DeclIdx, StoredFact)> = Vec::new();
    for group in reaching.groups() {
        let target = group[0].target;
        let target_key = types.index.key(target);
        let named = |edge: &Redefinition| RedefinitionEdge {
            owner: types.keys[edge.owner].clone(),
            redefining: types.index.key(edge.redefining).clone(),
        };
        let reachable = store.contains(at, target) && group.iter().any(|edge| edge.inherited);
        let unreachable: Vec<RedefinitionEdge> = group
            .iter()
            .filter(|edge| !(reachable && edge.inherited))
            .map(named)
            .collect();
        record_unreachable_redefinition_target(target_key, &unreachable, refusals);
        if !reachable {
            continue;
        }
        let inherited = || group.iter().filter(|edge| edge.inherited);
        // A single redefiner has nothing to dominate: no ancestor closure is
        // computed for it (FSL #145). The contenders are in (owner,
        // redefining) order, the order `resolve_redefinition_contest` sorts
        // by, so its winning position is the position in `inherited`.
        let winner = if inherited().nth(1).is_none() {
            Some(0)
        } else {
            let contenders: Vec<RedefinitionEdge> = inherited().map(named).collect();
            match resolve_redefinition_contest(
                lineage,
                &types.ids[at],
                &types.keys[at],
                target_key,
                &contenders,
            ) {
                Ok(position) => Some(position),
                Err(refusal) => {
                    refusals.push(refusal);
                    None
                }
            }
        };
        for (position, edge) in inherited().enumerate() {
            let fact = StoredFact::Redefine {
                redefining: edge.redefining,
                target,
            };
            added.push((edge.redefining, fact));
            if winner != Some(position) {
                store.hide(at, edge.redefining);
            }
            added.push((target, fact));
        }
        store.hide(at, target);
    }
    for &(subsetting, target) in &reaching.subsets {
        added.push((subsetting, StoredFact::Subset { subsetting, target }));
    }
    // One phase-4 sequence for the type: subset and redefine facts sorted
    // together, so each member's derivation takes them in that order. A
    // phase-4 fact's member is an effective member of the type: its owner is
    // the type or an ancestor, and phase 3 formed it.
    added.sort_unstable_by_key(|(member, fact)| (*member, fact.phase4_order()));
    store.segments[at].append_facts(&added);
}

/// Record each original owner's unreachable redefinition claim once. Ranking
/// by its least redefining member preserves the package-wide charge order and
/// deduplicates the identical claim reached again through a descendant.
fn record_unreachable_redefinition_target(
    target_key: &DeclarationKey,
    edges: &[RedefinitionEdge],
    refusals: &mut Vec<(Phase4Rank, ModelRefusal)>,
) {
    let mut owners: Vec<DeclarationKey> = edges.iter().map(|edge| edge.owner.clone()).collect();
    owners.sort();
    owners.dedup();
    for owner in owners {
        let mut redefiners: Vec<DeclarationKey> = edges
            .iter()
            .filter(|edge| edge.owner == owner)
            .map(|edge| edge.redefining.clone())
            .collect();
        redefiners.sort();
        let least = redefiners[0].clone();
        let redefiner_names: Vec<&str> = redefiners.iter().map(|key| key.node.as_str()).collect();
        refusals.push((
            Phase4Rank::RedefinitionCheck(least),
            ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::RedefinitionTarget {
                    redefiners: redefiners.clone(),
                    target: target_key.clone(),
                },
                detail: format!(
                    "{} redefine{} {}, which is not a member {} inherits",
                    redefiner_names.join(", "),
                    if redefiners.len() == 1 { "s" } else { "" },
                    target_key.node,
                    owner.node
                ),
            },
        ));
    }
}

/// The dominance rule `plan_redefinitions` applies to a contested
/// `target_key`'s `edges` (`c >= 2`, already checked by every caller):
/// `Ok(i)` names the unique edge whose owner strictly dominates every other
/// edge's owner. `Err` when no edge does, carrying the FR-272 refusal to
/// report -- shared between field and operation redefiners (#173 applies the
/// identical dominance rule to both) since the rule itself does not depend
/// on member kind, only on the contending edges' own owners.
///
/// `Err` distinguishes TC-196 R07's two ambiguity shapes. Restricted to the
/// most-derived owners, not every edge's owner: a less-derived owner's edge
/// (e.g. `C/w` where `B <= C`) has already lost to any more-derived owner's
/// edge (`B`'s) in the winner search above exactly as it would if `B` had
/// only one redefiner, so it takes no part in deciding whether the
/// *remaining* ambiguity is "one owner, several redefiners" or "two
/// genuinely different lineages":
///
/// - `redefinition-target` when every most-derived owner among `edges`
///   (those no *other* edge's owner properly descends from) is the identical
///   owner -- several redefining members of one type contending for the same
///   inherited target (e.g. `B/z` and `B/z2` both `redefines: A/x`), naming
///   every contending redefiner and the one contended target.
/// - `derivation-conflict` when the most-derived owners are not all the same
///   owner -- a genuine diamond of distinct sibling lineages, neither
///   dominating the other, naming every contending edge's own path.
///
/// A caller cannot resolve either shape by an arbitrary pick.
///
/// Sorted here, once, by `(owner, redefining)` (M1, #204 round 1) so the
/// refusal payload built below (`DerivationConflict`'s own `redefiners`/
/// `detail`, and `RedefinitionTarget`'s `detail`) is deterministic.
/// Both callers sort their edges in the same order before calling, so the
/// returned `Ok(i)` indexes the caller's slice for visibility bookkeeping.
///
/// `Err`'s own [`Phase4Rank`] travels with its refusal (MEDIUM finding, PR
/// #228 round 2 review): both callers used to re-derive it from the returned
/// cause with an identical `match`, one of them behind a wildcard arm that
/// silently absorbed any cause this function does not actually return.
/// Computing the rank here, the one place that already knows which of the
/// two shapes it built, makes each caller's own match exhaustive over a
/// `(Phase4Rank, ModelRefusal)` pair with nothing left to wildcard.
fn resolve_redefinition_contest(
    lineage: &mut Lineage<'_>,
    owner_effective_id: &EffectiveId,
    type_key: &DeclarationKey,
    target_key: &DeclarationKey,
    edges: &[RedefinitionEdge],
) -> Result<usize, (Phase4Rank, ModelRefusal)> {
    let mut edges: Vec<&RedefinitionEdge> = edges.iter().collect();
    edges.sort_by(|a, b| {
        a.owner
            .cmp(&b.owner)
            .then_with(|| a.redefining.cmp(&b.redefining))
    });
    let edges = edges;
    // L2, #204 round 1: `iter().position` in place of a raw `0..len()`
    // index loop; `std::ptr::eq` stands in for the original `i == j`
    // self-skip, comparing each edge's own identity (its slot in this
    // group), not its value -- two structurally identical edges at
    // different slots must still each get their own turn as `candidate`.
    if let Some(winner) = edges.iter().position(|candidate| {
        edges.iter().all(|other| {
            std::ptr::eq(*candidate, *other) || lineage.dominates(&candidate.owner, &other.owner)
        })
    }) {
        return Ok(winner);
    }

    let mut most_derived: Vec<&RedefinitionEdge> = Vec::new();
    for edge in edges.iter().copied() {
        let dominated_by_another = edges
            .iter()
            .any(|other| other.owner != edge.owner && lineage.dominates(&other.owner, &edge.owner));
        if !dominated_by_another {
            most_derived.push(edge);
        }
    }
    let same_owner = !most_derived.is_empty()
        && most_derived
            .iter()
            .all(|edge| edge.owner == most_derived[0].owner);

    Err(if same_owner {
        let mut redefiners: Vec<String> = most_derived
            .iter()
            .map(|edge| edge.redefining.node.clone())
            .collect();
        redefiners.sort();
        let mut redefiner_keys: Vec<DeclarationKey> = most_derived
            .iter()
            .map(|edge| edge.redefining.clone())
            .collect();
        redefiner_keys.sort();
        // `redefiner_keys.get(1)` is always `Some`, never the fallback a
        // previous round's `.unwrap_or_else(|| redefiners[0].clone())`
        // covered at both call sites (dead code, MEDIUM finding, PR #228
        // round 2 review): `same_owner` is only reachable once the winner
        // search above has already failed, and a finite poset with a unique
        // maximal element also has a unique maximum (that element would
        // dominate every other edge, so the winner search would have
        // returned `Ok` instead) -- so `most_derived`, and therefore
        // `redefiner_keys`, always has at least two elements here.
        let rank_key = redefiner_keys
            .get(1)
            .cloned()
            .expect("a same-owner ambiguity's most_derived set always has at least two elements");
        // `value-accounting.md:492`'s "ascending by redefining-member key"
        // ranks this group by one of its own redefining members' keys; the
        // second-checked one (ascending order) is used rather than the
        // least, which the unreachable-target `RedefinitionTarget` shape
        // uses for its own rank -- keeping the two `redefinition-target`
        // shapes distinguishable by rank when they tie on every other
        // component.
        let rank = Phase4Rank::RedefinitionCheck(rank_key);
        (
            rank,
            ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::RedefinitionTarget {
                    redefiners: redefiner_keys,
                    target: target_key.clone(),
                },
                detail: format!(
                    "{} declares {} redefining members ({}) that all redefine {}, with no single valid target",
                    most_derived[0].owner.node,
                    most_derived.len(),
                    redefiners.join(", "),
                    target_key.node
                ),
            },
        )
    } else {
        let edge_paths: Vec<String> = edges
            .iter()
            .map(|edge| {
                let mut path: Vec<String> = lineage
                    .least_path(type_key, &edge.owner)
                    .iter()
                    .map(|key| key.node.clone())
                    .collect();
                path.push(edge.redefining.node.clone());
                path.push(target_key.node.clone());
                format!("[{}]", path.join(", "))
            })
            .collect();
        // `:493`'s "ascending by effective member key"
        // (`model-complete.md:206`: owner effective type identity, then
        // original declaration key) -- this group's own resolving type's
        // effective identity, genuinely distinct per resolving type (FSL
        // #195).
        let rank = Phase4Rank::ConflictCheck(owner_effective_id.clone(), target_key.clone());
        (
            rank,
            ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::DerivationConflict {
                    type_: type_key.clone(),
                    member: target_key.clone(),
                    redefiners: edges.iter().map(|edge| edge.redefining.clone()).collect(),
                    paths: Vec::new(),
                },
                detail: format!(
                    "type {} has {} undominated redefinitions of {}: {}",
                    type_key.node,
                    edges.len(),
                    target_key.node,
                    edge_paths.join(" and ")
                ),
            },
        )
    })
}

/// Why [`build`] stopped before completing: a counted limit ran out, or a
/// stage exposed its refusals, each reported only once every charge its own
/// stage admits (see the module docs). `From<NormalizationIncomplete>` lets
/// `charges.fact()?` and friends propagate a denial directly.
enum Denial {
    Incomplete(NormalizationIncomplete),
    Refused(Refusals),
}

impl From<NormalizationIncomplete> for Denial {
    fn from(incomplete: NormalizationIncomplete) -> Self {
        Denial::Incomplete(incomplete)
    }
}

impl From<ModelRefusal> for Denial {
    fn from(refusal: ModelRefusal) -> Self {
        Denial::Refused(Refusals::new(refusal, Vec::new()))
    }
}

/// The meter one normalization charges as it works, with the running counts
/// its high-water charges size: `normalize.fact`'s `derivation_facts` and
/// `normalize.declaration`'s `effective_declarations`.
struct Charges<'m> {
    meter: &'m mut NormalizationMeter,
    facts: u64,
    declarations: u64,
}

impl<'m> Charges<'m> {
    fn new(meter: &'m mut NormalizationMeter) -> Self {
        // A meter shared across selections already holds the earlier
        // selections' facts and declarations.
        let facts = meter.consumed(NormalizationLimitKind::DerivationFacts);
        let declarations = meter.consumed(NormalizationLimitKind::EffectiveDeclarations);
        Self {
            meter,
            facts,
            declarations,
        }
    }

    fn charge(&mut self, charge: Charge) -> Result<(), NormalizationIncomplete> {
        self.meter.charge(charge)
    }

    /// One `normalize.fact`: one more derivation fact.
    fn fact(&mut self) -> Result<(), NormalizationIncomplete> {
        let next = self.facts.saturating_add(1);
        self.charge(
            Charge::new(NormalizationChargePoint::NormalizeFact)
                .size(NormalizationLimitKind::DerivationFacts, next),
        )?;
        self.facts = next;
        Ok(())
    }

    /// One `normalize.cycle-check` over an ancestor path of `path_len`
    /// steps (`work_units += L`, `value-accounting.md:491`).
    fn cycle_check(&mut self, path_len: usize) -> Result<(), NormalizationIncomplete> {
        self.charge(
            Charge::new(NormalizationChargePoint::NormalizeCycleCheck)
                .work(length_amount(path_len)),
        )
    }

    /// One `normalize.declaration`: one more effective declaration.
    fn declaration(&mut self) -> Result<(), NormalizationIncomplete> {
        let next = self.declarations.saturating_add(1);
        self.charge(
            Charge::new(NormalizationChargePoint::NormalizeDeclaration)
                .size(NormalizationLimitKind::EffectiveDeclarations, next),
        )?;
        self.declarations = next;
        Ok(())
    }
}

/// Normalize `domain_package` under `limits`: FR-150 phases 1, 2, 3, 4 and 5.
///
/// This entry point takes an already-parsed [`DomainPackage`]: the FR-154
/// byte-level intake checks (digest domain, package digest and
/// ModelSelection identity/version against admitted package bytes) run
/// before a caller builds one, and are not repeated here (Remaining work:
/// #131 wires a real Semantic IR 2.0.0 intake in front of this entry point).
/// `validate_references`'s own phase-1 checks -- FR-321's empty-component
/// (`minLength`) and FR-154's colliding-key checks -- are schema-shape
/// checks over the already-parsed [`DomainPackage`] itself, not byte-level
/// digest checks against admitted package bytes, so they run here rather
/// than waiting on that future intake.
///
/// A completed view owns a copy of `domain_package`; only a completed
/// normalization makes that copy. A caller that already holds the package in
/// an [`Arc`] calls [`normalize_shared`] instead, which makes none.
pub fn normalize(
    domain_package: &DomainPackage,
    limits: ModelNormalizationLimits,
) -> NormalizeOutcome {
    normalize_with_cancel(domain_package, limits, &Cancel::new())
}

/// [`normalize`] under the caller's [`Cancel`] handle, polled at every meter
/// charge (FR-276). A cancelled handle stops it as `Incomplete`; the caller
/// that owns the handle reports the cancellation.
pub fn normalize_with_cancel(
    domain_package: &DomainPackage,
    limits: ModelNormalizationLimits,
    cancel: &Cancel,
) -> NormalizeOutcome {
    let (body, _meter) = normalize_body(domain_package, limits, cancel);
    into_outcome(body, || Arc::new(domain_package.clone()))
}

/// [`normalize`] over a package the caller already shares: a completed view
/// holds `domain_package` itself, with no copy.
pub fn normalize_shared(
    domain_package: Arc<DomainPackage>,
    limits: ModelNormalizationLimits,
) -> NormalizeOutcome {
    let (body, _meter) = normalize_body(&domain_package, limits, &Cancel::new());
    into_outcome(body, || domain_package)
}

/// [`normalize`], also returning the meter that ran `domain_package` under
/// `limits`, for tests that assert the charges alongside the result.
///
/// Normalization charges the meter inside each phase as it works:
/// the first denied charge stops it, so the counted limits bound the work
/// done, not only what normalization admits.
pub fn normalize_with_meter(
    domain_package: &DomainPackage,
    limits: ModelNormalizationLimits,
) -> (NormalizeOutcome, NormalizationMeter) {
    let (body, meter) = normalize_body(domain_package, limits, &Cancel::new());
    (
        into_outcome(body, || Arc::new(domain_package.clone())),
        meter,
    )
}

/// [`build`] under a fresh meter: the completed view's body and the record
/// index it was built through, or the denial that stopped it.
fn normalize_body(
    domain_package: &DomainPackage,
    limits: ModelNormalizationLimits,
    cancel: &Cancel,
) -> (Result<(ViewBody, RecordIndex), Denial>, NormalizationMeter) {
    let mut meter = NormalizationMeter::new(limits).with_cancel(cancel.clone());
    let body = build(domain_package, &mut meter);
    (body, meter)
}

/// The outcome of a normalization whose completed body is paired with the
/// package `package` supplies, called only when normalization completed.
fn completed_view(
    (body, records): (ViewBody, RecordIndex),
    package: Arc<DomainPackage>,
) -> EffectiveView {
    let type_fact_counts = body
        .declarations
        .view()
        .types()
        .map(|declaration| {
            (
                declaration.original().clone(),
                length_amount(declaration.derivation().len()),
            )
        })
        .collect();
    EffectiveView {
        index: Arc::new(ModelIndex::from_parts(package, records, type_fact_counts)),
        body,
    }
}

/// Normalize `domain_package` on the caller's `meter`, which keeps every
/// charge it already holds: the one model-admission meter shared by all of a
/// unit's selections.
pub(crate) fn normalize_on(
    domain_package: &DomainPackage,
    meter: &mut NormalizationMeter,
) -> NormalizeOutcome {
    into_outcome(build(domain_package, meter), || {
        Arc::new(domain_package.clone())
    })
}

fn into_outcome(
    body: Result<(ViewBody, RecordIndex), Denial>,
    package: impl FnOnce() -> Arc<DomainPackage>,
) -> NormalizeOutcome {
    match body {
        Ok(body) => NormalizeOutcome::Completed(completed_view(body, package())),
        Err(Denial::Incomplete(incomplete)) => NormalizeOutcome::Incomplete(incomplete),
        // `Denial::Refused` already carries `Refusals` (L1
        // finding, PR #228 round 2 review): every raise site builds it
        // directly from an already-checked non-empty source, so there is
        // nothing left to convert, and nothing left to panic over, here.
        Err(Denial::Refused(refusals)) => NormalizeOutcome::Refused(refusals),
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use crate::model::domain_package_fixture::DomainPackageRefFixture as _;
    use ix_trace_rs::trace;

    use crate::model::key::{RULE_INHERIT, RULE_QUALIFY};

    use crate::model::domain_package::{
        AliasTypeRecord, ClauseRecord, FieldMemberRecord, Multiplicity, NamespaceRecord,
        NativeValueType, OperationMemberRecord, OperationParameterRecord, OptionTypeRecord,
        ValueTypeRef,
    };
    use filament_checked::model::domain_package::OperationEffect;

    use super::*;

    #[trace("FSpec-FR-154-AC-40")]
    #[test]
    fn option_validation_refuses_double_wrapping_and_optional_presence() {
        let option_key = DeclarationKey::fixture("model.OptInt");
        let nested_key = DeclarationKey::fixture("model.OptOptInt");
        let alias_key = DeclarationKey::fixture("model.AliasOptInt");
        let nested_alias_key = DeclarationKey::fixture("model.OptAliasOptInt");
        let self_key = DeclarationKey::fixture("model.OptSelf");
        let clock_key = DeclarationKey::fixture("model.OptClock");
        let field_key = DeclarationKey::fixture("model.Holder/value");
        let operation_key = DeclarationKey::fixture("model.Holder/check");
        let parameter_key = DeclarationKey::fixture("model.Holder/check/value");
        let records = vec![
            DomainPackageRecord::OptionType(OptionTypeRecord {
                key: option_key.clone(),
                inner: ValueTypeRef::Native(NativeValueType::Integer),
            }),
            DomainPackageRecord::OptionType(OptionTypeRecord {
                key: nested_key.clone(),
                inner: ValueTypeRef::Package(option_key.clone()),
            }),
            DomainPackageRecord::AliasType(AliasTypeRecord {
                key: alias_key.clone(),
                target: ValueTypeRef::Package(option_key.clone()),
            }),
            DomainPackageRecord::OptionType(OptionTypeRecord {
                key: nested_alias_key.clone(),
                inner: ValueTypeRef::Package(alias_key),
            }),
            DomainPackageRecord::OptionType(OptionTypeRecord {
                key: self_key.clone(),
                inner: ValueTypeRef::Package(self_key.clone()),
            }),
            DomainPackageRecord::OptionType(OptionTypeRecord {
                key: clock_key.clone(),
                inner: ValueTypeRef::Clock,
            }),
            DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: field_key.clone(),
                owner: DeclarationKey::fixture("model.Holder"),
                value_type: ValueTypeRef::Package(option_key.clone()),
                multiplicity: Multiplicity {
                    lower: 1,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
                presence: Presence::Optional,
                subsets: Vec::new(),
                redefines: None,
                position: 0,
            }),
            DomainPackageRecord::OperationMember(OperationMemberRecord {
                key: operation_key,
                owner: DeclarationKey::fixture("model.Holder"),
                parameters: vec![OperationParameterRecord {
                    key: parameter_key.clone(),
                    value_type: ValueTypeRef::Package(option_key),
                    multiplicity: Multiplicity {
                        lower: 1,
                        upper: Some(1),
                        ordered: false,
                        unique: true,
                    },
                    presence: Presence::Optional,
                }],
                result: None,
                effect: OperationEffect::default(),
                requires: Vec::new(),
                ensures: Vec::new(),
                has_body: false,
                redefines: None,
            }),
        ];
        let package = DomainPackage::new(DomainPackageRef::fixture("model"), records);
        let refusals = validate_option_types(&package);
        assert_eq!(refusals.len(), 6);
        assert!(refusals.iter().any(|refusal| matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if node == &nested_key.node
                    && *member == MemberPath::type_definition().name("inner")
        )));
        for invalid_key in [&nested_alias_key, &self_key, &clock_key] {
            assert!(refusals.iter().any(|refusal| matches!(
                &refusal.cause,
                ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                    if node == &invalid_key.node
                        && *member == MemberPath::type_definition().name("inner")
            )));
        }
        assert!(refusals.iter().any(|refusal| matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if node == &field_key.node
                    && *member == MemberPath::new(MemberRoot::Field).name("presence")
        )));
        assert!(refusals.iter().any(|refusal| matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if node == &parameter_key.node
                    && *member == MemberPath::new(MemberRoot::Operation)
                        .name("params")
                        .index(0)
                        .name("presence")
        )));
    }

    /// A synthetic type-level [`ViewEntry`] whose own effective identity is
    /// `byte` repeated 32 times, for a hand-built [`EffectiveView`] that
    /// exercises [`EffectiveView::validate_order`] directly. Unit-test-only:
    /// `EffectiveView`'s fields are private outside this module, so a
    /// deliberately unsorted view can only be built here, in-module, never
    /// by an integration test simulating an external caller.
    fn entry(byte: u8) -> ViewEntry {
        ViewEntry {
            effective_id: EffectiveId::new(
                None,
                filament_exact::OriginalDeclarationKey::new("test", format!("n{byte}")),
            ),
            preimage: EffectiveDeclarationPreimage {
                owner_effective_type: None,
                original: DeclarationKey::fixture("model.A"),
                derivation: Vec::new(),
            },
            visible: true,
        }
    }

    /// TC-195 N10: a view whose declarations are not ascending by effective
    /// identity refuses `invalid_model_binding`/`unsorted-view`, naming the
    /// first out-of-order entry's own effective identity.
    #[trace("FSpec-TC-195")]
    #[test]
    fn n10_unsorted_view_refuses_by_the_semantic_check() {
        let view = EffectiveView {
            index: Arc::new(ModelIndex::build(DomainPackage::new(
                DomainPackageRef::fixture("test/orders"),
                Vec::new(),
            ))),
            body: ViewBody {
                declarations: StoredDeclarations::Entries(vec![entry(2), entry(1)]),
                types: Arc::default(),
                universes: ObjectUniverses {
                    first: ObjectUniverse {
                        model_selection: DomainPackageRef::fixture("test/orders"),
                        root_types: Vec::new(),
                    },
                    rest: Vec::new(),
                },
                universe_index_by_type: BTreeMap::new(),
                populations: BTreeMap::new(),
                limits: ModelNormalizationLimits::UNLIMITED,
            },
        };
        let refusal = view
            .validate_order()
            .expect_err("a view whose declarations are no longer ascending must be refused");
        assert_eq!(
            refusal.cause,
            ModelRefusalCause::UnsortedView {
                at: view
                    .declarations()
                    .get(1)
                    .expect("two entries")
                    .effective_id(),
            }
        );
        assert_eq!(refusal.code, Code::InvalidModelBinding);
    }

    /// `normalize_shared` puts the caller's
    /// own `Arc` into the completed view instead of copying the package, and
    /// yields the same view as the borrowing `normalize`.
    #[test]
    #[trace("FSpec-TC-195")]
    fn normalize_shared_keeps_the_callers_package_without_copying() {
        let domain_package = Arc::new(DomainPackage::new(
            DomainPackageRef::fixture("test/orders"),
            vec![DomainPackageRecord::ObjectType(
                crate::model::domain_package::ObjectTypeRecord {
                    key: DeclarationKey::fixture("model.A"),
                    interface_features: None,
                    abstract_type: false,
                    supertypes: Vec::new(),
                },
            )],
        ));
        let NormalizeOutcome::Completed(shared) = normalize_shared(
            Arc::clone(&domain_package),
            ModelNormalizationLimits::UNLIMITED,
        ) else {
            panic!("the one-type package normalizes");
        };
        assert!(std::ptr::eq(shared.domain_package(), &*domain_package));
        let NormalizeOutcome::Completed(borrowed) =
            normalize(&domain_package, ModelNormalizationLimits::UNLIMITED)
        else {
            panic!("the one-type package normalizes");
        };
        assert!(!std::ptr::eq(borrowed.domain_package(), &*domain_package));
        assert_eq!(shared, borrowed);
    }

    /// Re-indexing a view over resolved member types moves key positions in
    /// the new index. The view's declarations still read the keys they were
    /// normalized with, and the same identities.
    #[trace("FR-081-AC-1", "FSpec-TC-195")]
    #[test]
    fn resolving_source_member_types_leaves_every_original_and_identity() {
        let package = package(vec![
            object_type("model.A", &[]),
            field("model.A.f", "model.A"),
        ]);
        let NormalizeOutcome::Completed(view) =
            normalize(&package, ModelNormalizationLimits::UNLIMITED)
        else {
            panic!("one type and one field normalize");
        };
        let read = |view: &EffectiveView| -> Vec<(DeclarationKey, EffectiveId)> {
            view.declarations()
                .iter()
                .map(|declaration| (declaration.original().clone(), declaration.effective_id()))
                .collect()
        };
        let before = read(&view);
        assert_eq!(
            before
                .iter()
                .map(|(original, _)| original.clone())
                .collect::<Vec<_>>(),
            [
                DeclarationKey::fixture("model.A"),
                DeclarationKey::fixture("model.A.f")
            ]
        );
        // A key sorting before every key of the package, so every position
        // after it moves.
        let resolved = view.with_resolved_source_member_types(
            &BTreeMap::from([(
                DeclarationKey::fixture("model.A.f"),
                (
                    crate::model::domain_package::ValueTypeRef::Package(DeclarationKey::fixture(
                        "model.0",
                    )),
                    crate::model::domain_package::Multiplicity {
                        lower: 1,
                        upper: Some(1),
                        ordered: false,
                        unique: true,
                    },
                ),
            )]),
            &BTreeMap::new(),
            Vec::new(),
            Arc::default(),
        );
        assert_ne!(resolved.domain_package(), view.domain_package());
        assert_eq!(read(&resolved), before);
    }

    fn object_type(name: &str, supertypes: &[String]) -> DomainPackageRecord {
        DomainPackageRecord::ObjectType(crate::model::domain_package::ObjectTypeRecord {
            key: DeclarationKey::fixture(name),
            interface_features: None,
            abstract_type: false,
            supertypes: supertypes.iter().map(DeclarationKey::fixture).collect(),
        })
    }

    fn field(name: &str, owner: &str) -> DomainPackageRecord {
        DomainPackageRecord::FieldMember(crate::model::domain_package::FieldMemberRecord {
            key: DeclarationKey::fixture(name),
            owner: DeclarationKey::fixture(owner),
            value_type: crate::model::domain_package::ValueTypeRef::Package(
                DeclarationKey::fixture(owner),
            ),
            multiplicity: crate::model::domain_package::Multiplicity {
                lower: 0,
                upper: Some(1),
                ordered: false,
                unique: true,
            },
            presence: filament_exact::Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
        })
    }

    fn package(records: Vec<DomainPackageRecord>) -> DomainPackage {
        DomainPackage::new(DomainPackageRef::fixture("test/bounded"), records)
    }

    /// Directed cycles over the same node set remain distinct: A→B→C→A and
    /// A→C→B→A have different edge orderings even though their members match.
    #[trace("FSpec-TC-196")]
    #[test]
    fn distinct_directed_cycles_with_the_same_nodes_are_not_deduplicated() {
        let package = DomainPackage::new(
            DomainPackageRef::fixture("test/orders"),
            vec![
                object_type("A", &["B".to_owned(), "C".to_owned()]),
                object_type("B", &["A".to_owned(), "C".to_owned()]),
                object_type("C", &["A".to_owned(), "B".to_owned()]),
            ],
        );
        let NormalizeOutcome::Refused(refusals) =
            normalize(&package, ModelNormalizationLimits::UNLIMITED)
        else {
            panic!("the directed cycle graph must be refused");
        };
        let details: Vec<_> = refusals
            .iter()
            .filter(|refusal| refusal.cause.as_str() == "specialization-cycle")
            .map(|refusal| refusal.detail.as_str())
            .collect();
        assert!(details.iter().any(|detail| detail.contains("A, B, C")));
        assert!(details.iter().any(|detail| detail.contains("A, C, B")));
    }

    #[trace("FR-366-AC-12", "FSpec-FR-154-AC-54")]
    #[test]
    fn public_normalization_refuses_invalid_clause_languages_before_classification() {
        use crate::model::domain_package::OriginalDeclaration;
        use crate::model::type_invariant::ClauseRole;

        let invalid = [
            "quire",
            "fsl",
            "Filament",
            "QUIRE",
            "",
            "unknown",
            "acme:",
            ":tla",
            "acme:tla:extra",
        ];
        for language in invalid {
            for mixed in [false, true] {
                let key = DeclarationKey::fixture("model.Order/Invalid");
                let mut records = vec![object_type("model.Order", &[])];
                if mixed {
                    records.push(DomainPackageRecord::Clause(ClauseRecord {
                        key: DeclarationKey::fixture("model.Order/Valid"),
                        owner: DeclarationKey::fixture("model.Order"),
                        language: "filament".to_owned(),
                        text: "true".to_owned(),
                    }));
                }
                records.push(DomainPackageRecord::Clause(ClauseRecord {
                    key: key.clone(),
                    owner: DeclarationKey::fixture("model.Order"),
                    language: language.to_owned(),
                    text: "  retained text".to_owned(),
                }));
                let mut input = package(records);
                input.originals.insert(key.clone(), OriginalDeclaration {
                    meaning: None,
                    origin: serde_json::json!({"source": {"sourceIdentity": "ix://test/authored", "startLine": 7, "startColumn": 3}}),
                    member_name: Some("Invalid".to_owned()),
                });
                let (outcome, meter) =
                    normalize_with_meter(&input, ModelNormalizationLimits::UNLIMITED);
                let NormalizeOutcome::Refused(refusals) = outcome else {
                    panic!("invalid language {language:?}, mixed={mixed} must refuse");
                };
                assert_eq!(refusals.len(), 1);
                assert_eq!(refusals[0].code, Code::InvalidModelBinding);
                let ModelRefusalCause::IntakeMalformedDeclaration {
                    node,
                    artifact,
                    span,
                    member,
                } = &refusals[0].cause
                else {
                    panic!("language must retain the typed malformed-declaration refusal");
                };
                assert_eq!(node, &key.node);
                assert_eq!(artifact.as_deref(), Some("ix://test/authored"));
                assert_eq!(span.unwrap().start.line, 7);
                assert_eq!(span.unwrap().start.column, 3);
                assert_eq!(
                    member.to_string(),
                    format!("TypeDefinition.clauses[{}].language", usize::from(mixed))
                );
                assert_eq!(
                    meter.consumed(NormalizationLimitKind::DeclarationRecords),
                    input.records.len() as u64
                );
                assert_eq!(meter.admission_count(), input.records.len() as u64);
            }
        }
        for language in [
            "filament",
            "ocl",
            "sysml",
            "fretish",
            "acme:tla",
            "ix:native",
            "0.a-b:A_1.z-",
        ] {
            let key = DeclarationKey::fixture("model.Order/Clause");
            let input = package(vec![
                object_type("model.Order", &[]),
                DomainPackageRecord::Clause(ClauseRecord {
                    key: key.clone(),
                    owner: DeclarationKey::fixture("model.Order"),
                    language: language.to_owned(),
                    text: "  retained text".to_owned(),
                }),
            ]);
            let NormalizeOutcome::Completed(view) =
                normalize(&input, ModelNormalizationLimits::UNLIMITED)
            else {
                panic!("admitted language {language:?} must complete");
            };
            assert_eq!(
                view.type_clause_roles().role(&key),
                Some(if language == "filament" {
                    ClauseRole::Invariant
                } else {
                    ClauseRole::Unevaluated
                })
            );
            assert_eq!(view.domain_package(), &input);
        }
        let invalid = DomainPackageRecord::Clause(ClauseRecord {
            key: DeclarationKey::fixture("model.Absent/Invalid"),
            owner: DeclarationKey::fixture("model.Absent"),
            language: "quire".to_owned(),
            text: "true".to_owned(),
        });
        let input = package(vec![invalid.clone(), invalid]);
        let NormalizeOutcome::Refused(refusals) =
            normalize(&input, ModelNormalizationLimits::UNLIMITED)
        else {
            panic!("invalid owners, languages and a duplicate must all refuse");
        };
        assert_eq!(refusals.len(), 5);
        assert!(matches!(
            refusals[0].cause,
            ModelRefusalCause::UnknownOwner { .. }
        ));
        assert!(matches!(
            refusals[1].cause,
            ModelRefusalCause::IntakeMalformedDeclaration { .. }
        ));
        assert!(matches!(
            refusals[2].cause,
            ModelRefusalCause::UnknownOwner { .. }
        ));
        assert!(matches!(
            refusals[3].cause,
            ModelRefusalCause::IntakeMalformedDeclaration { .. }
        ));
        assert!(matches!(
            refusals[4].cause,
            ModelRefusalCause::ConflictingBinding { .. }
        ));
    }

    #[trace("FR-103-AC-14")]
    #[test]
    fn public_normalization_admits_operation_clause_languages_in_both_lists() {
        use crate::model::domain_package::OperationContractClause;
        use fsl_foundation::source::{LocatedSpan, Position};

        let authored_span = LocatedSpan {
            start: Position {
                byte: 17,
                line: 4,
                column: 3,
            },
            end: Position {
                byte: 24,
                line: 5,
                column: 2,
            },
        };

        for language in [
            "quire",
            "fsl",
            "Filament",
            "QUIRE",
            "",
            "unknown",
            "acme:",
            ":tla",
            "acme:tla:extra",
            "filament",
            "ocl",
            "sysml",
            "fretish",
            "acme:tla",
            "ix:native",
        ] {
            for post in [false, true] {
                for mixed in [false, true] {
                    let key = DeclarationKey::fixture("model.Order/place");
                    let clause = |language: &str, position| OperationContractClause {
                        operation: key.clone(),
                        position,
                        clause: DeclarationKey::fixture(format!("model.Order/Clause{position}")),
                        language: language.to_owned(),
                        text: "  retained text".to_owned(),
                        artifact: Some("ix://test/contract".to_owned()),
                        span: Some(authored_span),
                    };
                    let mut clauses = Vec::new();
                    if mixed {
                        clauses.push(clause("filament", 0));
                    }
                    clauses.push(clause(language, usize::from(mixed)));
                    let input = package(vec![
                        object_type("model.Order", &[]),
                        DomainPackageRecord::OperationMember(OperationMemberRecord {
                            key: key.clone(),
                            owner: DeclarationKey::fixture("model.Order"),
                            parameters: Vec::new(),
                            result: None,
                            effect: OperationEffect::default(),
                            requires: if post { Vec::new() } else { clauses.clone() },
                            ensures: if post { clauses } else { Vec::new() },
                            has_body: false,
                            redefines: None,
                        }),
                    ]);
                    let (outcome, meter) =
                        normalize_with_meter(&input, ModelNormalizationLimits::UNLIMITED);
                    if matches!(
                        language,
                        "filament" | "ocl" | "sysml" | "fretish" | "acme:tla" | "ix:native"
                    ) {
                        let NormalizeOutcome::Completed(view) = outcome else {
                            panic!("admitted operation language must complete");
                        };
                        assert_eq!(view.domain_package(), &input);
                    } else {
                        let NormalizeOutcome::Refused(refusals) = outcome else {
                            panic!("invalid operation language must refuse");
                        };
                        assert_eq!(refusals.len(), 1);
                        assert_eq!(refusals[0].code, Code::InvalidModelBinding);
                        let ModelRefusalCause::IntakeMalformedDeclaration {
                            node,
                            artifact,
                            span,
                            member,
                        } = &refusals[0].cause
                        else {
                            panic!("expected malformed-declaration");
                        };
                        assert_eq!(node, &key.node);
                        assert_eq!(artifact.as_deref(), Some("ix://test/contract"));
                        assert_eq!(*span, Some(authored_span));
                        assert_eq!(meter.admission_count(), input.records.len() as u64);
                        assert_eq!(
                            member.to_string(),
                            format!(
                                "Operation.{}[{}].language",
                                if post { "post" } else { "pre" },
                                usize::from(mixed)
                            )
                        );
                    }
                }
            }
        }
    }

    /// A clause with an absent owner or a field, relationship or population as owner is dangling.
    /// A namespace cannot contain another namespace.
    #[trace("FR-056-AC-1", "FSpec-TC-235")]
    #[test]
    fn invalid_clause_owner_and_nested_namespace_are_refused() {
        use crate::model::domain_package::{
            Extent, Multiplicity, RelationshipDirection, RelationshipEnd, RelationshipRecord,
        };
        for owner_name in [
            "model.Absent",
            "model.Order/id",
            "model.Related",
            "model.Orders",
            "model.Interface",
            "model.Number",
        ] {
            let clause_owner = DeclarationKey::fixture(owner_name);
            let clause_key = DeclarationKey::fixture(format!("{owner_name}/InvalidOwner"));
            let clause_package = package(vec![
                object_type("model.Order", &[]),
                DomainPackageRecord::ObjectType(crate::model::domain_package::ObjectTypeRecord {
                    key: DeclarationKey::fixture("model.Interface"),
                    interface_features: Some(Vec::new()),
                    abstract_type: false,
                    supertypes: Vec::new(),
                }),
                DomainPackageRecord::ScalarType(crate::model::domain_package::ScalarTypeRecord {
                    key: DeclarationKey::fixture("model.Number"),
                    domain: ScalarValueDomain::Native(NativeValueType::Integer),
                }),
                field("model.Order/id", "model.Order"),
                DomainPackageRecord::Relationship(RelationshipRecord {
                    key: DeclarationKey::fixture("model.Related"),
                    declared_at: None,
                    source: RelationshipEnd {
                        type_identity: DeclarationKey::fixture("model.Order"),
                        role: Some("source".to_owned()),
                        multiplicity: Some(Multiplicity {
                            lower: 0,
                            upper: None,
                            ordered: false,
                            unique: true,
                        }),
                    },
                    target: RelationshipEnd {
                        type_identity: DeclarationKey::fixture("model.Order"),
                        role: Some("target".to_owned()),
                        multiplicity: Some(Multiplicity {
                            lower: 0,
                            upper: None,
                            ordered: false,
                            unique: true,
                        }),
                    },
                    direction: RelationshipDirection::SourceToTarget,
                }),
                DomainPackageRecord::Population(PopulationRecord {
                    key: DeclarationKey::fixture("model.Orders"),
                    member_types: vec![DeclarationKey::fixture("model.Order")],
                    extent: Extent::Closed,
                    symmetric: false,
                }),
                DomainPackageRecord::Clause(ClauseRecord {
                    key: clause_key.clone(),
                    owner: clause_owner.clone(),
                    language: "filament".to_owned(),
                    text: "true".to_owned(),
                }),
            ]);
            let NormalizeOutcome::Refused(clause_refusals) =
                normalize(&clause_package, ModelNormalizationLimits::UNLIMITED)
            else {
                panic!("clause owner {owner_name} must be refused");
            };
            assert!(clause_refusals.iter().any(|refusal| {
                refusal.code == Code::DanglingReference
                    && matches!(
                        &refusal.cause,
                        ModelRefusalCause::UnknownOwner { member, owner }
                            if member == &clause_key && owner == &clause_owner
                    )
            }));
        }

        let outer = DeclarationKey::fixture("model/Outer");
        let inner = DeclarationKey::fixture("model/Inner");
        let nested_namespaces = package(vec![
            DomainPackageRecord::Namespace(NamespaceRecord {
                key: outer.clone(),
                members: vec![DeclarationKey::fixture("model/Leaf"), inner.clone()],
                vocabulary: Vec::new(),
            }),
            DomainPackageRecord::Namespace(NamespaceRecord {
                key: inner.clone(),
                members: Vec::new(),
                vocabulary: Vec::new(),
            }),
        ]);
        let NormalizeOutcome::Refused(namespace_refusals) =
            normalize(&nested_namespaces, ModelNormalizationLimits::UNLIMITED)
        else {
            panic!("a namespace containing a namespace must be refused");
        };
        assert!(namespace_refusals.iter().any(|refusal| {
            refusal.code == Code::InvalidModelBinding
                && refusal.cause
                    == (ModelRefusalCause::IntakeMalformedDeclaration {
                        node: outer.node.clone(),
                        artifact: None,
                        span: None,
                        member: MemberPath::type_definition().name("members").index(1),
                    })
        }));
    }

    /// A refused relationship is named at the position the reader recorded in
    /// its declaring type's `relationships` array, not at a count of the
    /// relationships sharing a source end.
    #[test]
    fn a_refused_relationship_names_its_declared_slot() {
        use crate::model::domain_package::{
            DeclaredSlot, Multiplicity, RelationshipDirection, RelationshipEnd, RelationshipRecord,
        };
        let end = |role: Option<&str>| RelationshipEnd {
            type_identity: DeclarationKey::fixture("model.Number"),
            role: role.map(str::to_owned),
            multiplicity: Some(Multiplicity {
                lower: 0,
                upper: None,
                ordered: false,
                unique: true,
            }),
        };
        let relationship = |name: &str, index: usize| {
            DomainPackageRecord::Relationship(RelationshipRecord {
                key: DeclarationKey::fixture(name),
                declared_at: Some(DeclaredSlot {
                    owner: DeclarationKey::fixture("model.Number"),
                    index,
                }),
                source: end(Some("source")),
                target: end(None),
                direction: RelationshipDirection::SourceToTarget,
            })
        };
        let package = package(vec![
            DomainPackageRecord::ScalarType(crate::model::domain_package::ScalarTypeRecord {
                key: DeclarationKey::fixture("model.Number"),
                domain: ScalarValueDomain::Native(NativeValueType::Integer),
            }),
            relationship("model.Number/first", 4),
            relationship("model.Number/second", 7),
        ]);
        let NormalizeOutcome::Refused(refusals) =
            normalize(&package, ModelNormalizationLimits::UNLIMITED)
        else {
            panic!("a relationship owned by a scalar must be refused");
        };
        let members: Vec<_> = refusals
            .iter()
            .filter_map(|refusal| match &refusal.cause {
                ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                    if member.root() == MemberRoot::TypeDefinition =>
                {
                    Some((node.as_str(), member.to_string()))
                }
                _ => None,
            })
            .collect();
        assert!(members.contains(&(
            "model.Number/first",
            "TypeDefinition.relationships[4]".to_owned()
        )));
        assert!(members.contains(&(
            "model.Number/second",
            "TypeDefinition.relationships[7]".to_owned()
        )));
    }

    /// A refused Filament clause on a namespace names its own position among
    /// the owner's clauses, not the first.
    #[test]
    fn a_refused_clause_names_its_position_among_the_owners_clauses() {
        let scope = DeclarationKey::fixture("model/Scope");
        let package = package(vec![
            object_type("model.Order", &[]),
            DomainPackageRecord::Namespace(NamespaceRecord {
                key: scope.clone(),
                members: vec![DeclarationKey::fixture("model.Order")],
                vocabulary: Vec::new(),
            }),
            DomainPackageRecord::Clause(ClauseRecord {
                key: DeclarationKey::fixture("model/Scope/First"),
                owner: scope.clone(),
                language: "ocl".to_owned(),
                text: "true".to_owned(),
            }),
            DomainPackageRecord::Clause(ClauseRecord {
                key: DeclarationKey::fixture("model/Scope/Second"),
                owner: scope,
                language: "filament".to_owned(),
                text: "true".to_owned(),
            }),
        ]);
        let NormalizeOutcome::Refused(refusals) =
            normalize(&package, ModelNormalizationLimits::UNLIMITED)
        else {
            panic!("a Filament clause on a namespace must be refused");
        };
        let members: Vec<_> = refusals
            .iter()
            .filter_map(|refusal| match &refusal.cause {
                ModelRefusalCause::UnsupportedDeclarationForm { node, member, .. } => {
                    Some((node.as_str(), member.to_string()))
                }
                _ => None,
            })
            .collect();
        assert_eq!(
            members,
            [("model/Scope/Second", "TypeDefinition.clauses[1]".to_owned())]
        );
    }

    /// The model-complete Invariant row permits an operation owner.
    #[trace("FR-056-AC-1")]
    #[test]
    fn operation_clause_owner_is_admitted() {
        use crate::model::domain_package::OperationMemberRecord;
        use filament_checked::model::domain_package::OperationEffect;
        let owner = DeclarationKey::fixture("model.Order/place");
        let clause_key = DeclarationKey::fixture("model.Order/place/Contract");
        let package = package(vec![
            object_type("model.Order", &[]),
            DomainPackageRecord::OperationMember(OperationMemberRecord {
                key: owner.clone(),
                owner: DeclarationKey::fixture("model.Order"),
                parameters: Vec::new(),
                result: None,
                effect: OperationEffect::default(),
                requires: Vec::new(),
                ensures: Vec::new(),
                has_body: false,
                redefines: None,
            }),
            DomainPackageRecord::Clause(ClauseRecord {
                key: clause_key.clone(),
                owner,
                language: "filament".to_owned(),
                text: "true".to_owned(),
            }),
        ]);
        let NormalizeOutcome::Completed(view) =
            normalize(&package, ModelNormalizationLimits::UNLIMITED)
        else {
            panic!("the declared operation may own its contract clause");
        };
        assert!(view
            .domain_package()
            .records
            .iter()
            .any(|record| record.key() == &clause_key));
    }

    /// Quire container clauses refuse even when constructed after intake.
    #[trace("FSpec-TC-235")]
    #[test]
    fn business_container_quire_clause_normalization_is_unsupported() {
        use crate::model::domain_package::PersistenceInterfaceRecord;
        for (owner_name, meaning) in [
            ("model.Scope", crate::model::intake::meaning::NAMESPACE),
            (
                "model.Store",
                crate::model::intake::meaning::PERSISTENCE_INTERFACE,
            ),
        ] {
            let owner = DeclarationKey::fixture(owner_name);
            let clause_key = DeclarationKey::fixture(format!("{owner_name}/Forbidden"));
            let package = package(vec![
                object_type("model.Order", &[]),
                DomainPackageRecord::Namespace(NamespaceRecord {
                    key: DeclarationKey::fixture("model.Scope"),
                    members: vec![DeclarationKey::fixture("model.Order")],
                    vocabulary: Vec::new(),
                }),
                DomainPackageRecord::PersistenceInterface(PersistenceInterfaceRecord {
                    key: DeclarationKey::fixture("model.Store"),
                    persists: vec![DeclarationKey::fixture("model.Order")],
                }),
                DomainPackageRecord::Clause(ClauseRecord {
                    key: clause_key.clone(),
                    owner,
                    language: "filament".to_owned(),
                    text: "true".to_owned(),
                }),
            ]);
            let NormalizeOutcome::Refused(refusals) =
                normalize(&package, ModelNormalizationLimits::UNLIMITED)
            else {
                panic!("Filament clause on {owner_name} must refuse");
            };
            assert!(refusals.iter().any(|refusal| {
                refusal.code == Code::UnsupportedConstruct
                    && matches!(&refusal.cause,
                    ModelRefusalCause::UnsupportedDeclarationForm { node, what, .. }
                    if node == &clause_key.node && what == &format!("{meaning}:clauses"))
            }));
        }
    }

    /// Record values are operation signature types; declaration members are not.
    #[trace("FR-056-AC-22", "FR-103-AC-6", "FSpec-TC-235")]
    #[test]
    fn operation_signature_admits_records_and_refuses_non_type_names() {
        use crate::model::domain_package::{
            Multiplicity, OperationMemberRecord, OperationParameterRecord, OperationResult,
            RecordValueTypeRecord, RelationshipDirection, RelationshipEnd, RelationshipRecord,
        };
        use filament_checked::model::domain_package::OperationEffect;
        let operation_key = DeclarationKey::fixture("model.Order/change");
        let parameter_key = DeclarationKey::fixture("model.Order/change/value");
        let multiplicity = Multiplicity {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        };
        for type_name in [
            "model.Amount",
            "model.Absent",
            "model.Order/id",
            "model.Related",
            "model.Interface",
        ] {
            let value_type = ValueTypeRef::Package(DeclarationKey::fixture(type_name));
            let end = RelationshipEnd {
                type_identity: DeclarationKey::fixture("model.Order"),
                role: None,
                multiplicity: Some(multiplicity),
            };
            let package = package(vec![
                object_type("model.Order", &[]),
                DomainPackageRecord::ObjectType(crate::model::domain_package::ObjectTypeRecord {
                    key: DeclarationKey::fixture("model.Interface"),
                    interface_features: Some(Vec::new()),
                    abstract_type: false,
                    supertypes: Vec::new(),
                }),
                field("model.Order/id", "model.Order"),
                DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
                    key: DeclarationKey::fixture("model.Amount"),
                    identity_fields: Vec::new(),
                    supertypes: Vec::new(),
                }),
                DomainPackageRecord::FieldMember(crate::model::domain_package::FieldMemberRecord {
                    key: DeclarationKey::fixture("model.Amount/value"),
                    owner: DeclarationKey::fixture("model.Amount"),
                    value_type: ValueTypeRef::Native(NativeValueType::Integer),
                    multiplicity,
                    presence: filament_exact::Presence::Required,
                    subsets: Vec::new(),
                    redefines: None,
                    position: 0,
                }),
                DomainPackageRecord::Relationship(RelationshipRecord {
                    key: DeclarationKey::fixture("model.Related"),
                    declared_at: None,
                    source: end.clone(),
                    target: end,
                    direction: RelationshipDirection::SourceToTarget,
                }),
                DomainPackageRecord::OperationMember(OperationMemberRecord {
                    key: operation_key.clone(),
                    owner: DeclarationKey::fixture("model.Order"),
                    parameters: vec![OperationParameterRecord {
                        key: parameter_key.clone(),
                        value_type: value_type.clone(),
                        multiplicity,
                        presence: Presence::Required,
                    }],
                    result: Some(OperationResult {
                        value_type: value_type.clone(),
                        multiplicity,
                    }),
                    effect: OperationEffect::default(),
                    requires: Vec::new(),
                    ensures: Vec::new(),
                    has_body: false,
                    redefines: None,
                }),
            ]);
            let outcome = normalize(&package, ModelNormalizationLimits::UNLIMITED);
            if type_name == "model.Amount" {
                let NormalizeOutcome::Completed(view) = outcome else {
                    panic!("record-valued parameter and result must normalize: {outcome:?}");
                };
                assert_eq!(view.domain_package().records, package.records);
            } else {
                let NormalizeOutcome::Refused(refusals) = outcome else {
                    panic!("signature type {type_name} must refuse");
                };
                if type_name == "model.Interface" {
                    assert!(
                        refusals
                            .iter()
                            .filter(|refusal| {
                                matches!(&refusal.cause, ModelRefusalCause::UnknownValueType { .. })
                            })
                            .count()
                            == 0
                    );
                    assert_eq!(refusals.len(), 2);
                    assert!(refusals
                        .iter()
                        .all(|refusal| { refusal.code == Code::InvalidModelBinding }));
                    continue;
                }
                for parameter in [Some(parameter_key.clone()), None] {
                    assert!(refusals.iter().any(|refusal| {
                        refusal.code == Code::DanglingReference && matches!(&refusal.cause,
                            ModelRefusalCause::UnknownValueType { operation, parameter: actual_parameter, value_type: actual_type, .. }
                            if operation == &operation_key && actual_parameter == &parameter && actual_type == &value_type)
                    }));
                }
            }
        }
    }

    #[trace("FSpec-TC-235")]
    #[test]
    fn persistence_interface_owns_its_declared_operations() {
        use crate::model::domain_package::{OperationMemberRecord, PersistenceInterfaceRecord};
        use filament_checked::model::domain_package::OperationEffect;

        let interface = DeclarationKey::fixture("model.Store");
        let order = DeclarationKey::fixture("model.Order");
        let operation = |owner: DeclarationKey| {
            DomainPackageRecord::OperationMember(OperationMemberRecord {
                key: DeclarationKey::fixture("model.Store.get"),
                owner,
                parameters: Vec::new(),
                result: None,
                effect: OperationEffect::default(),
                requires: Vec::new(),
                ensures: Vec::new(),
                has_body: false,
                redefines: None,
            })
        };
        let valid = package(vec![
            object_type("model.Order", &[]),
            DomainPackageRecord::PersistenceInterface(PersistenceInterfaceRecord {
                key: interface.clone(),
                persists: vec![order],
            }),
            operation(interface),
        ]);
        assert!(matches!(
            normalize(&valid, ModelNormalizationLimits::UNLIMITED),
            NormalizeOutcome::Completed(_)
        ));

        for language in ["filament", "ocl"] {
            let clause_key = DeclarationKey::fixture("model.Store.get/Contract");
            let mut records = valid.records.clone();
            records.push(DomainPackageRecord::Clause(ClauseRecord {
                key: clause_key.clone(),
                owner: DeclarationKey::fixture("model.Store.get"),
                language: language.to_owned(),
                text: "true".to_owned(),
            }));
            let outcome = normalize(&package(records), ModelNormalizationLimits::UNLIMITED);
            if language == "filament" {
                let NormalizeOutcome::Refused(refusals) = outcome else {
                    panic!("a persistence operation declares no Filament contract");
                };
                assert!(refusals.iter().any(|refusal| {
                    refusal.code == Code::UnsupportedConstruct && matches!(&refusal.cause,
                        ModelRefusalCause::UnsupportedDeclarationForm { node, what, .. }
                        if node == &clause_key.node && what == &format!("{}:clauses", crate::model::intake::meaning::PERSISTENCE_INTERFACE))
                }));
            } else {
                let NormalizeOutcome::Completed(view) = outcome else {
                    panic!("a foreign-language clause is retained: {outcome:?}");
                };
                assert!(view
                    .domain_package()
                    .records
                    .iter()
                    .any(|record| record.key() == &clause_key));
            }
        }

        let unknown_owner = package(vec![operation(DeclarationKey::fixture("model.Missing"))]);
        let NormalizeOutcome::Refused(refusals) =
            normalize(&unknown_owner, ModelNormalizationLimits::UNLIMITED)
        else {
            panic!("an undeclared operation owner must be refused");
        };
        assert!(refusals.iter().any(|refusal| {
            refusal.code == Code::DanglingReference
                && matches!(
                    &refusal.cause,
                    ModelRefusalCause::UnknownOwner { owner, .. }
                        if owner == &DeclarationKey::fixture("model.Missing")
                )
                && refusal.detail.contains("not a declared object type")
        }));
    }

    /// `A` declaring `fields` fields, and `B` generalizing `A`, so `B`
    /// inherits every one of them.
    fn wide(fields: usize) -> DomainPackage {
        let mut records = vec![
            object_type("model.A", &[]),
            object_type("model.B", &["model.A".to_owned()]),
        ];
        records.extend((0..fields).map(|i| field(&format!("model.A.f{i:05}"), "model.A")));
        package(records)
    }

    /// `depth` levels of two types each, every type generalizing both types
    /// of the level above: the bottom type has `2^depth` ancestor paths.
    fn diamond_lattice(depth: usize) -> DomainPackage {
        let name = |level: usize, side: char| format!("model.L{level:03}{side}");
        let mut records = vec![
            object_type(&name(0, 'a'), &[]),
            object_type(&name(0, 'b'), &[]),
        ];
        for level in 1..=depth {
            let parents = [name(level - 1, 'a'), name(level - 1, 'b')];
            records.push(object_type(&name(level, 'a'), &parents));
            records.push(object_type(&name(level, 'b'), &parents));
        }
        package(records)
    }

    /// Normalizes `domain_package` under `limits` and counts the
    /// per-declaration work that normalization did on this thread.
    fn incomplete_with_steps(
        domain_package: &DomainPackage,
        limits: ModelNormalizationLimits,
    ) -> (NormalizationIncomplete, u64) {
        let before = work_steps();
        let outcome = normalize(domain_package, limits);
        let steps = work_steps() - before;
        match outcome {
            NormalizeOutcome::Incomplete(incomplete) => (incomplete, steps),
            other => panic!("expected Incomplete, got {other:?}"),
        }
    }

    /// A package past a normalization limit is refused after
    /// work bounded by that limit, not by the package. Hashing member
    /// identities stops at `effective_declarations`, inheriting members stops
    /// at `derivation_facts`, and a diamond lattice's exponentially many
    /// ancestor paths are never walked at all. Growing each package tenfold
    /// leaves the refusal's work flat.
    #[trace("TC-434")]
    #[test]
    fn a_refused_normalization_does_work_bounded_by_the_limit_not_the_package() {
        let declarations = ModelNormalizationLimits {
            effective_declarations: 6,
            ..ModelNormalizationLimits::UNLIMITED
        };
        let (small, small_steps) = incomplete_with_steps(&wide(100), declarations);
        let (large, large_steps) = incomplete_with_steps(&wide(1_000), declarations);
        assert_eq!(
            small.limit_kind,
            NormalizationLimitKind::EffectiveDeclarations
        );
        assert_eq!(
            small.charge_point,
            NormalizationChargePoint::NormalizeDeclaration
        );
        assert_eq!(small, large);
        // One edge step (B to A) and the n inherited members are admitted
        // under unlimited facts; the member hashes are what the limit
        // bounds: two type declarations and four member declarations are
        // admitted, so four member identities are charged, never n.
        assert_eq!(small_steps, 1 + 100 + 4);
        assert_eq!(large_steps, 1 + 1_000 + 4);

        // Phase 2 charges 2 + n facts. Of three more, one admits B's edge
        // and two admit inherited members; the third inherited member is
        // denied. One edge step and three member attempts, whatever n is.
        let facts = |fields: u64| ModelNormalizationLimits {
            derivation_facts: 2 + fields + 3,
            ..ModelNormalizationLimits::UNLIMITED
        };
        let (small, small_steps) = incomplete_with_steps(&wide(100), facts(100));
        let (large, large_steps) = incomplete_with_steps(&wide(1_000), facts(1_000));
        assert_eq!(small.limit_kind, NormalizationLimitKind::DerivationFacts);
        assert_eq!(large.limit_kind, NormalizationLimitKind::DerivationFacts);
        assert_eq!((small_steps, large_steps), (4, 4));

        // A lattice of two types per level, each generalizing both types of
        // the level above, holds one fact per edge: 10 levels are 56 retained
        // facts and 18 levels 104, although the deeper has 2^17 paths from
        // its bottom type.
        let lattice = ModelNormalizationLimits {
            derivation_facts: 200,
            ..ModelNormalizationLimits::UNLIMITED
        };
        let retained = |levels: usize, limits: ModelNormalizationLimits| match normalize(
            &diamond_lattice(levels - 1),
            limits,
        ) {
            NormalizeOutcome::Completed(view) => view
                .declarations()
                .iter()
                .map(|entry| entry.derivation().len())
                .sum::<usize>(),
            other => panic!("the lattice completes within its facts, got {other:?}"),
        };
        assert_eq!(retained(10, lattice), 56);
        assert_eq!(retained(18, lattice), 104);
        let (tight, steps) = incomplete_with_steps(
            &diamond_lattice(17),
            ModelNormalizationLimits {
                derivation_facts: 103,
                ..ModelNormalizationLimits::UNLIMITED
            },
        );
        assert_eq!(tight.limit_kind, NormalizationLimitKind::DerivationFacts);
        assert!(steps <= 103, "{steps} steps");
    }

    /// A chain `C000 <- C001 <- ... <- C{depth}` with `fields` fields
    /// declared on the root `C000`: type `Ci` inherits every field.
    fn deep_chain_with_wide_root(depth: usize, fields: usize) -> DomainPackage {
        let name = |level: usize| format!("model.C{level:03}");
        let mut records = vec![object_type(&name(0), &[])];
        records.extend((1..=depth).map(|level| object_type(&name(level), &[name(level - 1)])));
        records.extend((0..fields).map(|i| field(&format!("model.C000.f{i:04}"), &name(0))));
        package(records)
    }

    /// At the default limits, a 120-deep chain whose root declares 20 fields
    /// normalizes with 2,661 retained facts (241 for the types, 2,420 for the
    /// members), and every inherited member holds exactly one inherit fact,
    /// no qualify fact, linked to the same member in the preceding type.
    #[trace("TC-434")]
    #[test]
    fn every_inherited_member_links_to_the_same_member_of_the_preceding_type() {
        let depth = 120;
        let fields = 20;
        let NormalizeOutcome::Completed(view) = normalize(
            &deep_chain_with_wide_root(depth, fields),
            ModelNormalizationLimits::default(),
        ) else {
            panic!("a 120-deep chain over 20 root fields normalizes at the defaults");
        };
        let facts: usize = view
            .declarations()
            .iter()
            .map(|entry| entry.derivation().len())
            .sum();
        assert_eq!(facts, 2_661);
        let by_id: HashMap<EffectiveId, ViewEntry> = view
            .declarations()
            .iter()
            .map(|entry| (entry.effective_id(), entry.to_entry()))
            .collect();
        let root = DeclarationKey::fixture("model.C000");
        let mut inherited = 0;
        for entry in view.declarations().to_vec() {
            let Some(owner) = entry.preimage.owner_effective_type.as_ref() else {
                continue;
            };
            if by_id[owner].preimage.original == root {
                assert_eq!(entry.preimage.derivation.len(), 1);
                assert_eq!(entry.preimage.derivation[0].rule, RULE_QUALIFY);
                continue;
            }
            let [fact] = entry.preimage.derivation.as_slice() else {
                panic!("an inherited member holds exactly one fact");
            };
            assert_eq!(fact.rule, RULE_INHERIT);
            let parent = &by_id[fact.parent.as_ref().expect("an inherit fact links")];
            assert_eq!(parent.preimage.original, entry.preimage.original);
            let parent_type = &by_id[parent
                .preimage
                .owner_effective_type
                .as_ref()
                .expect("a member")];
            assert_eq!(fact.inputs[0], parent_type.preimage.original);
            inherited += 1;
        }
        assert_eq!(inherited, depth * fields);
    }

    /// `ancestor_steps` is read, not charged, so its
    /// refusal and a counted limit are ordered by charge order. Every
    /// `normalize.record` charge precedes the ancestor walk: one record short
    /// of a 10-deep chain's 11 records is incomplete on
    /// `declaration_records`, even though the walk would pass
    /// `ancestor_steps` 5. With records unlimited, the walk reaches that
    /// ceiling and stops at the ancestor-edge ceiling.
    #[trace("TC-434")]
    #[test]
    fn a_counted_limit_denied_first_wins_over_ancestor_steps() {
        let chain = deep_chain_with_wide_root(10, 0);
        let short = ModelNormalizationLimits {
            declaration_records: 10,
            ancestor_steps: 5,
            ..ModelNormalizationLimits::UNLIMITED
        };
        match normalize(&chain, short) {
            NormalizeOutcome::Incomplete(incomplete) => {
                assert_eq!(
                    incomplete.limit_kind,
                    NormalizationLimitKind::DeclarationRecords
                );
                assert_eq!(
                    incomplete.charge_point,
                    NormalizationChargePoint::NormalizeRecord
                );
                assert_eq!((incomplete.limit, incomplete.next_charge), (10, 11));
            }
            other => panic!("expected Incomplete(DeclarationRecords), got {other:?}"),
        }
        let records_unlimited = ModelNormalizationLimits {
            declaration_records: u64::MAX,
            ..short
        };
        match normalize(&chain, records_unlimited) {
            NormalizeOutcome::Incomplete(incomplete) => {
                assert_eq!(
                    incomplete,
                    NormalizationIncomplete {
                        limit_kind: NormalizationLimitKind::AncestorSteps,
                        limit: 5,
                        consumed: 5,
                        next_charge: 1,
                        charge_point: NormalizationChargePoint::ModelAncestorEdge,
                    }
                );
            }
            other => panic!("expected Incomplete(AncestorSteps), got {other:?}"),
        }
    }

    /// The default limits are the requirement's finite ceilings, and a
    /// completed view records the limits it was normalized under: the
    /// defaults, or a caller's limits as given.
    #[trace("TC-434")]
    #[test]
    fn the_default_limits_are_finite_and_recorded_with_the_view() {
        assert_eq!(
            ModelNormalizationLimits::default(),
            ModelNormalizationLimits {
                declaration_records: 100_000,
                derivation_facts: 1_600_000,
                effective_declarations: 1_600_000,
                dispatch_candidates: 1_600_000,
                work_units: 16_777_216,
                ancestor_steps: 16_777_216,
                family_steps: 16_777_216,
                intake: fsl_foundation::IntakeLimits::default(),
            }
        );
        let NormalizeOutcome::Completed(view) =
            normalize(&wide(3), ModelNormalizationLimits::default())
        else {
            panic!("a small package normalizes at the defaults");
        };
        assert_eq!(
            view.effective_limits(),
            &ModelNormalizationLimits::default()
        );
        let raised = ModelNormalizationLimits {
            work_units: u64::MAX,
            ..ModelNormalizationLimits::default()
        };
        let NormalizeOutcome::Completed(view) = normalize(&wide(3), raised) else {
            panic!("a small package normalizes under raised limits");
        };
        assert_eq!(view.effective_limits(), &raised);
    }
}
