// SPDX-License-Identifier: AGPL-3.0-or-later
//! The claims of a `Value` function declaration and their requirement
//! records (FR-062 "Requirement records of a value function", FR-057's
//! claim-form table, ADR-014 §4 "Operation application claims").
//!
//! A function body carries one `value-validity` claim for each scalar
//! operation application in it: the application is defined and its result
//! lies in its result bound, for every assignment of its extent roots under
//! which its path condition holds. `check` finds each claim site in the
//! checked body and classifies its extent there ([`claims_of`]), before any
//! node is lowered. Once lowering has keyed every node, [`key_claims`]
//! pairs each site with the `expression` occurrence recorded at the site's
//! own [`Location`], names each extent root by its parameter node, and
//! writes one [`RequirementRecord`] per site.
//!
//! **Scalar operation application.** An application whose operation
//! identity is in the `integer`, `rational`, `decimal`, `ieee`, `quantity`,
//! `numeric`, `text` or `enum` family, other than `filament.op.numeric.narrow`.
//! [`claims_of`] decides it from the checked node's kind, and [`key_claims`]
//! from the lowered node's operation identity; the two must agree on every
//! site, or keying faults.
//!
//! **Result bound.** The target range of the narrow that directly wraps the
//! application, otherwise the application's checked result type, including
//! the exact interval when an integer division lowers at Integer.
//!
//! **Path condition.** The guards the occurrence is checked under, outermost
//! first: an enclosing `if`'s condition (true in `then`, false in
//! `otherwise`), and the left operand of an enclosing `and`, `or` or
//! `implies` whose right operand holds the occurrence (true for `and` and
//! `implies`, false for `or`). A query filter is no guard.
//!
//! **Extent roots.** Each function parameter and each query, `count`,
//! `sum`, `fold` (accumulator and element) or `reduce` binder read in the
//! application's operand subtrees or in a guard of its path condition,
//! other than a binder bound inside the application's own subtree. A read
//! of a `let` binder contributes the roots its bound value reads; a
//! literal contributes none.

use filament_checked::node::{Connective, NodeKind, Visit};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::ControlFlow;
use std::sync::Arc;

use filament_exact::{EffectiveId, NodeKey, Origin, Stop, StorageBox, ValueType};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::node_table::{
    standalone, DebugTable, DebugWith, NodeKeyDebug, NodeList, With,
};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;

use super::exact_ops::Exact;
use super::family::{DeclarationOccurrences, OccurrenceRole};
use super::ir::{coerce_builds_narrow, scalar_conversion_target};
use super::lowering::SemanticGraph;
use super::node_key::{ApplicationTerm, BodyTerm, LeafTerm, MemberTerm, NodeKeyRefusal};
use super::references::{read_object, ModelReferences};
use super::refusal::KeyFault;
use super::source_facts::SourceFactsCell;
use crate::family::{classify_domains, ClaimExtent, ClassifyFailure, Requirements};
use filament_checked::model::capability::Capability;
use filament_checked::node::Slot;
use filament_checked::CheckedNode;
use filament_semantic_value::declaration::{
    CompositeShape, TypeEnvironment, UnionMemberDeclaration,
};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as CheckOrigin,
};
use fsl_foundation::bound::DomainKind;

/// The fault stage name this module reports.
const STAGE: &str = "check.requirements";

/// The narrowing conversion: never a claim of its own.
const NARROW: &str = "filament.op.numeric.narrow";

/// The operation families whose applications are claims.
const SCALAR_FAMILIES: [&str; 8] = [
    "filament.op.integer.",
    "filament.op.rational.",
    "filament.op.decimal.",
    "filament.op.ieee.",
    "filament.op.quantity.",
    "filament.op.numeric.",
    "filament.op.text.",
    "filament.op.enum.",
];

/// The IEEE relations. Each yields a `Boolean` over operands that carry no
/// unbounded domain, and an ordering lowers to several of them at one
/// location, so none is a claim site.
const IEEE_RELATIONS: [&str; 3] = [
    "filament.op.ieee.numeric_equal",
    "filament.op.ieee.total_order",
    "filament.op.ieee.bit_identical",
];

/// The role a lowered application's operation identity plays in claim
/// classification (ADR-012 section 9). This is a classification mark, not a
/// one-time conversion: [`operation_role`] re-derives it from the identity
/// string on every call, the way [`is_scalar_identity`] and the narrow
/// lookup in [`key_claims`] each call it independently. Nothing in
/// this module resolves it once and threads a stored value; every call
/// re-runs the same `==`/`starts_with` compares against [`NARROW`] and
/// [`SCALAR_FAMILIES`] (SR-758 FND-005).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum OperationRole {
    /// The narrowing conversion itself: never a claim of its own.
    Narrow,
    /// A scalar operation-family application: a claim site.
    Scalar,
    /// Neither: not a claim site.
    Other,
}

/// Classifies a lowered application's operation identity into an
/// [`OperationRole`] (ADR-012 section 9). Marked `#[string_edge]` because it
/// is the one place these identity strings are compared to decide
/// narrow/scalar status; it is called once per site, not resolved once for
/// the whole checked graph.
#[ix_trace_rs::string_edge]
fn operation_role(identity: &str) -> OperationRole {
    if identity == NARROW {
        OperationRole::Narrow
    } else if IEEE_RELATIONS.contains(&identity) {
        OperationRole::Other
    } else if identity.starts_with("filament.op.text.to_") {
        // FR-478 text conversion is runtime partial: malformed text is
        // undefined, so it carries no value-validity body obligation.
        OperationRole::Other
    } else if SCALAR_FAMILIES
        .iter()
        .any(|family| identity.starts_with(family))
    {
        OperationRole::Scalar
    } else {
        OperationRole::Other
    }
}

/// Whether a lowered application of `identity` is a scalar operation
/// application.
fn is_scalar_identity(identity: &str) -> bool {
    operation_role(identity) == OperationRole::Scalar
}

/// A binder of a checked body: the node that binds it, by location, and the
/// slot it binds. A function's parameters are bound at its body's root
/// location, each at its own slot.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct BinderSite {
    /// The location of the binding node.
    pub(crate) binder: Location,
    /// The bound slot.
    pub(crate) slot: Slot,
}

/// One guard of a claim site's path condition, as `check` walked it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SiteGuard {
    location: Location,
    holds: bool,
}

impl SiteGuard {
    /// The guard node's location.
    pub fn location(&self) -> &Location {
        &self.location
    }

    /// The outcome the guard is required to have.
    pub fn holds(&self) -> bool {
        self.holds
    }
}

/// A persistent path whose prefixes share their parent nodes.
#[derive(Clone, Debug)]
pub(super) struct SharedPath<T> {
    tail: Option<Arc<PathNode<T>>>,
    len: usize,
}

/// One item in a persistent path.
#[derive(Clone)]
struct PathNode<T> {
    parent: Option<Arc<PathNode<T>>>,
    value: T,
    len: usize,
}

/// A node of [`PathNode`]'s derived-form walk: a node, or the `Some` that
/// holds its parent.
enum Shown<'a, T> {
    Node(&'a PathNode<T>),
    Parent(&'a PathNode<T>),
}

impl<T: std::fmt::Debug> std::fmt::Debug for PathNode<T> {
    /// The derived form, written from a heap stack: a path as long as the
    /// source nests is written on a small fixed native stack.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        debug_tree(f, Shown::Node(self), |shown| match shown {
            Shown::Parent(parent) => {
                DebugNode::tuple("Some", [DebugField::Node(Shown::Node(parent))])
            }
            Shown::Node(node) => DebugNode::record(
                "PathNode",
                [
                    (
                        "parent",
                        match node.parent.as_deref() {
                            Some(parent) => DebugField::Node(Shown::Parent(parent)),
                            None => DebugField::Value(&None::<()>),
                        },
                    ),
                    ("value", DebugField::Value(&node.value)),
                    ("len", DebugField::Value(&node.len)),
                ],
            ),
        })
    }
}

impl<T> Drop for PathNode<T> {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        let mut parent = self.parent.take();
        while let Some(node) = parent {
            match Arc::try_unwrap(node) {
                Ok(mut node) => parent = node.parent.take(),
                Err(_) => break,
            }
        }
    }
}

impl<T> Default for SharedPath<T> {
    fn default() -> Self {
        Self { tail: None, len: 0 }
    }
}

impl<T> SharedPath<T> {
    #[implements("FR-062-AC-13")]
    fn push(&self, value: T) -> Self {
        Self {
            tail: Some(Arc::new(PathNode {
                parent: self.tail.clone(),
                value,
                len: self.len + 1,
            })),
            len: self.len + 1,
        }
    }

    fn len(&self) -> usize {
        self.len
    }

    fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn tail(&self) -> Option<&Arc<PathNode<T>>> {
        self.tail.as_ref()
    }

    fn from_tail(tail: Option<Arc<PathNode<T>>>) -> Self {
        let len = tail.as_ref().map_or(0, |node| node.len);
        Self { tail, len }
    }

    fn iter(&self) -> std::vec::IntoIter<&T> {
        let mut values = Vec::with_capacity(self.len);
        let mut node = self.tail.as_deref();
        while let Some(current) = node {
            values.push(&current.value);
            node = current.parent.as_deref();
        }
        values.reverse();
        values.into_iter()
    }
}

impl<T: PartialEq> PartialEq for SharedPath<T> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl<T: Eq> Eq for SharedPath<T> {}

/// Interns equal guard prefixes so each retained guard node has one owner.
#[derive(Default)]
pub(super) struct PathConditionBuilder {
    interned: HashMap<(usize, PathGuard), Arc<PathNode<PathGuard>>>,
}

impl PathConditionBuilder {
    #[implements("FR-062-AC-13")]
    pub(super) fn intern(
        &mut self,
        guards: impl IntoIterator<Item = PathGuard>,
    ) -> SharedPath<PathGuard> {
        let mut path = SharedPath::default();
        for guard in guards {
            path = self.append(path, guard);
        }
        path
    }

    #[implements("FR-062-AC-13")]
    pub(super) fn intern_path(&mut self, path: &SharedPath<PathGuard>) -> SharedPath<PathGuard> {
        self.intern(path.iter().cloned())
    }

    #[implements("FR-062-AC-13")]
    fn append(&mut self, parent: SharedPath<PathGuard>, guard: PathGuard) -> SharedPath<PathGuard> {
        let parent_identity = parent.tail().map_or(0, |tail| Arc::as_ptr(tail) as usize);
        let key = (parent_identity, guard.clone());
        let node = self
            .interned
            .entry(key)
            .or_insert_with(|| {
                Arc::new(PathNode {
                    parent: parent.tail.clone(),
                    value: guard,
                    len: parent.len + 1,
                })
            })
            .clone();
        SharedPath::from_tail(Some(node))
    }
}

/// A borrowed view of a requirement record's shared guard path.
#[derive(Clone, Copy, Debug)]
pub struct PathConditionView<'a>(&'a SharedPath<PathGuard>);

impl PartialEq for PathConditionView<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<'a> PartialEq<PathConditionView<'a>> for &[PathGuard] {
    fn eq(&self, other: &PathConditionView<'a>) -> bool {
        self.iter().eq(other.iter())
    }
}

impl<'a> PathConditionView<'a> {
    /// Number of guards in the path.
    pub fn len(self) -> usize {
        self.0.len()
    }

    /// Whether the path has no guards.
    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }

    /// The path's guards, outermost first.
    pub fn iter(self) -> std::vec::IntoIter<&'a PathGuard> {
        self.0.iter()
    }

    /// The guard at the requested position, when present.
    pub fn get(self, index: usize) -> Option<&'a PathGuard> {
        if index >= self.0.len {
            return None;
        }
        let mut node = self.0.tail.as_deref();
        while let Some(current) = node {
            if current.len == index + 1 {
                return Some(&current.value);
            }
            node = current.parent.as_deref();
        }
        None
    }

    /// An owned path, outermost first.
    pub fn to_vec(self) -> Vec<PathGuard> {
        self.iter().cloned().collect()
    }
}

impl<'a> IntoIterator for PathConditionView<'a> {
    type Item = &'a PathGuard;
    type IntoIter = std::vec::IntoIter<&'a PathGuard>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// A borrowed view of a checked site's shared guard path.
#[derive(Clone, Copy, Debug)]
pub struct SitePathConditionView<'a>(&'a SharedPath<SiteGuard>);

impl<'a> SitePathConditionView<'a> {
    /// Number of guards in the path.
    pub fn len(self) -> usize {
        self.0.len()
    }

    /// Whether the path has no guards.
    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }

    /// The path's guards, outermost first.
    pub fn iter(self) -> std::vec::IntoIter<&'a SiteGuard> {
        self.0.iter()
    }
}

impl<'a> IntoIterator for SitePathConditionView<'a> {
    type Item = &'a SiteGuard;
    type IntoIter = std::vec::IntoIter<&'a SiteGuard>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Where a claim site's result bound comes from.
#[derive(Clone, Debug, Eq, PartialEq)]
enum SiteBound {
    /// The target range of the narrow that directly wraps the application,
    /// as its `Int[..]` type.
    Narrowed(StorageBox<ValueType>),
    /// An authored conversion has its own location, outside the scalar's span.
    ExplicitNarrowed {
        value_type: StorageBox<ValueType>,
        location: Location,
    },
    /// The application's own result type.
    Own(StorageBox<ValueType>),
}

/// The checked site a claim covers (ADR-012 §2's `ClaimSite`): the
/// application's location, its result bound and its path condition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClaimSite {
    location: Location,
    bound: SiteBound,
    path_condition: SharedPath<SiteGuard>,
}

impl ClaimSite {
    /// The checked application's location.
    pub fn location(&self) -> &Location {
        &self.location
    }

    /// The application's result bound: the target range of the narrow that
    /// wraps it, otherwise its own result type.
    pub fn result_bound(&self) -> &ValueType {
        self.retained_bound()
    }

    /// The retained result bound, shared by the record keyed from this site.
    fn retained_bound(&self) -> &StorageBox<ValueType> {
        match &self.bound {
            SiteBound::Narrowed(value_type)
            | SiteBound::ExplicitNarrowed { value_type, .. }
            | SiteBound::Own(value_type) => value_type,
        }
    }

    /// The path condition, outermost guard first.
    #[implements("FR-062-AC-13")]
    pub fn path_condition(&self) -> SitePathConditionView<'_> {
        SitePathConditionView(&self.path_condition)
    }
}

/// One `value-validity` claim of a `Value` function declaration: its site
/// and its extent, classified by `check`, each unbounded domain keyed by
/// the binder that carries it until `check` names the binder's parameter
/// node, once lowering has keyed it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValueClaim {
    site: ClaimSite,
    domains: BTreeMap<(BinderSite, Vec<u32>), DomainKind>,
    /// FR-062 "Extent": every extent root of the claim, whether or not its
    /// type adds an unbounded domain.
    roots: Vec<BinderSite>,
    /// ADR-017 AR-4: the object types the claim's operands and guards read
    /// model members of.
    objects: BTreeSet<EffectiveId>,
    /// FR-062 "Owner": the `Value` function declaration whose body holds the
    /// site, set by `check` from the function it was checking.
    owner: Option<String>,
}

impl ValueClaim {
    /// The claim owned by the function `owner` (FR-062 "Owner").
    #[must_use]
    pub(crate) fn owned_by(mut self, owner: &str) -> Self {
        self.owner = Some(owner.to_owned());
        self
    }

    /// The site the claim covers.
    pub fn site(&self) -> &ClaimSite {
        &self.site
    }

    /// The claim's capability kind (FR-057): always `value-validity`.
    pub fn kind(&self) -> Capability {
        Capability::ValueValidity
    }

    /// Whether the claim has no unbounded domain.
    pub fn is_bounded(&self) -> bool {
        self.domains.is_empty()
    }
}

/// A claim's result bound in its record: the checked type and its FR-092
/// type node.
#[derive(Clone, Eq, PartialEq)]
pub struct ResultBound {
    value_type: StorageBox<ValueType>,
    node: NodeKey,
}

impl DebugWith for ResultBound {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("ResultBound")
            .field("value_type", &self.value_type)
            .field("node", &NodeKeyDebug(&self.node, table))
            .finish()
    }
}

impl std::fmt::Debug for ResultBound {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl ResultBound {
    /// The result bound's checked type.
    pub fn value_type(&self) -> &ValueType {
        &self.value_type
    }

    /// The result bound's type node.
    pub fn node(&self) -> NodeKey {
        self.node.clone()
    }
}

/// One guard of a record's path condition: the guard node's `expression`
/// occurrence and its required outcome.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct PathGuard {
    occurrence: OccurrenceKey,
    holds: bool,
}

impl PathGuard {
    /// A guard requiring the node at `occurrence` to evaluate to `holds`.
    /// Neither the node nor the role of `occurrence` is checked against a
    /// graph; a guard is the node's `expression` occurrence, and the caller
    /// is responsible for supplying one.
    #[must_use]
    pub fn new(occurrence: OccurrenceKey, holds: bool) -> Self {
        Self { occurrence, holds }
    }

    /// The guard node's occurrence.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// The outcome the guard is required to have.
    pub fn holds(&self) -> bool {
        self.holds
    }
}

/// One requirement record of the checked package (ADR-012 §13.5, ADR-011
/// E7), keyed in [`super::SourceCheckedGraph::requirements`] by its application's
/// `expression` occurrence.
#[derive(Clone, Eq, PartialEq)]
pub struct RequirementRecord {
    requirements: Requirements,
    result_bound: ResultBound,
    conversion_context: Option<OccurrenceKey>,
    path_condition: SharedPath<PathGuard>,
    references: ModelReferences,
    /// FR-062 "Owner": the name of the `Value` function declaration whose
    /// body holds the claim site; `None` for a record no function holds.
    owner: Option<String>,
    /// FR-062 "Extent": the parameter and binder nodes the claim's extent
    /// is rooted at, including roots whose type adds no unbounded domain.
    extent_roots: BTreeSet<NodeKey>,
}

impl DebugWith for RequirementRecord {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("RequirementRecord")
            .field("requirements", &self.requirements)
            .field("result_bound", &With(&self.result_bound, table))
            .field("conversion_context", &self.conversion_context)
            .field("path_condition", &self.path_condition)
            .field("references", &self.references)
            .field("owner", &self.owner)
            .field("extent_roots", &NodeList(self.extent_roots.iter(), table))
            .finish()
    }
}

impl std::fmt::Debug for RequirementRecord {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl RequirementRecord {
    /// The record with its requirements marked as an `invariant` state
    /// clause's ([`Requirements::of_invariant_clause`]).
    #[must_use]
    pub(crate) fn of_invariant_clause(mut self) -> Self {
        self.requirements = self.requirements.of_invariant_clause();
        self
    }

    /// The record with its path condition replaced: the seam a test uses to
    /// build a record whose guard sits at an occurrence that is not a
    /// checked node.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn with_path_condition(mut self, path_condition: Vec<PathGuard>) -> Self {
        self.path_condition = path_condition
            .into_iter()
            .fold(SharedPath::default(), |path, guard| path.push(guard));
        self
    }

    /// The record with its owner replaced: the seam a test uses to build a
    /// record map with a missing or unknown owner (FR-395-AC-10).
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn with_owner(mut self, owner: Option<String>) -> Self {
        self.owner = owner;
        self
    }

    /// FR-062 "Owner": the name of the `Value` function declaration whose
    /// body holds this record's claim site, as the checked graph holds that
    /// name. `None` for an `operation-contract` or `temporal-satisfaction`
    /// record, which no function holds.
    pub fn owner(&self) -> Option<&str> {
        self.owner.as_deref()
    }

    /// An unguarded record of an item whose result is a `value_type` typed
    /// at the type node `node`: a state clause's or an operation frame's
    /// `operation-contract` record (FR-104), which has no path condition.
    /// The bound is retained under `exact`.
    ///
    /// # Errors
    ///
    /// The [`Stop`] of retaining the bound.
    pub(crate) fn unguarded(
        requirements: Requirements,
        value_type: ValueType,
        node: NodeKey,
        references: ModelReferences,
        exact: Exact<'_>,
    ) -> Result<Self, Stop> {
        Ok(Self {
            requirements,
            result_bound: ResultBound {
                value_type: exact.retain(value_type)?,
                node,
            },
            conversion_context: None,
            path_condition: SharedPath::default(),
            references,
            owner: None,
            extent_roots: BTreeSet::new(),
        })
    }

    /// The record of a model-level claim keyed by its own claim node
    /// (FR-195 "Requirement record", as FR-165 writes a state-graph claim's):
    /// `requirements` (for a probabilistic claim,
    /// [`probabilistic_claim_requirements`](super::probabilistic::probabilistic_claim_requirements)),
    /// the `Boolean` result bound at the type node `boolean`, no direct
    /// conversion context, an empty path condition and no owner. The bound
    /// is retained under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The [`Stop`] of retaining the bound.
    pub fn model_claim(
        requirements: Requirements,
        boolean: NodeKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, Stop> {
        Self::unguarded(
            requirements,
            ValueType::Boolean,
            boolean,
            ModelReferences::default(),
            Exact::new(bounds, storage),
        )
    }

    /// The model elements the record's claim references (ADR-017 AR-4).
    pub(crate) fn references(&self) -> &ModelReferences {
        &self.references
    }

    /// FR-062 "Extent": the nodes of the claim's extent roots. A function
    /// parameter outside this set is read nowhere by the application or by
    /// the guards of its path condition (FR-098 "unread parameters").
    pub fn extent_roots(&self) -> &BTreeSet<NodeKey> {
        &self.extent_roots
    }

    /// The claim's capability kind and extent, each unbounded domain keyed
    /// by its root's parameter node.
    pub fn requirements(&self) -> &Requirements {
        &self.requirements
    }

    /// The application's result bound.
    pub fn result_bound(&self) -> &ResultBound {
        &self.result_bound
    }

    /// The direct narrow occurrence that supplies this scalar application's
    /// result bound, or `None` when the bound is the application's own type.
    /// This context belongs to this requirement occurrence, not only to its
    /// shared scalar node.
    pub fn conversion_context(&self) -> Option<&OccurrenceKey> {
        self.conversion_context.as_ref()
    }

    /// The path condition, outermost guard first.
    #[implements("FR-062-AC-13")]
    pub fn path_condition(&self) -> PathConditionView<'_> {
        PathConditionView(&self.path_condition)
    }
}

/// Whether checked `node` lowers to a scalar operation application, a
/// conversion classified under `exact`.
#[deny(clippy::wildcard_enum_match_arm)]
fn is_scalar_application(node: CheckedNode<'_>, exact: Exact<'_>) -> Result<bool, Stop> {
    Ok(match node.kind() {
        NodeKind::Arithmetic(..)
        | NodeKind::IntegerDivision { .. }
        | NodeKind::Negate(_)
        | NodeKind::Divide { .. }
        | NodeKind::Rational { .. }
        | NodeKind::RationalNegate(..)
        | NodeKind::Decimal { .. }
        | NodeKind::DecimalNegate(..)
        | NodeKind::Ieee(..)
        | NodeKind::IeeeSquareRoot(..)
        | NodeKind::IeeeFloat32Fma(..)
        | NodeKind::IeeeFloat64Fma(..)
        | NodeKind::Quantity(..)
        | NodeKind::QuantityScale { .. }
        | NodeKind::QuantityScaleDiv { .. }
        | NodeKind::QuantityNegate(..)
        | NodeKind::QuantityPower(..)
        | NodeKind::ConvertDecimal(..)
        | NodeKind::Order(..)
        | NodeKind::IeeeToRational(..) => true,
        NodeKind::ConvertScalar(target, operand) => {
            let source = node.at(*operand).value_type();
            match scalar_conversion_target(target, source) {
                Some(target) => !matches!(
                    super::numeric_conversion::classify(source, target, exact)?,
                    Some(super::numeric_conversion::Class::RangeNarrowing)
                ),
                None => false,
            }
        }
        NodeKind::Equality(_, _, left, _) => scalar_equality(node.at(*left).value_type()),
        // A Text size lowers to `filament.op.text.size`, a scalar application;
        // a collection size lowers to a collection operation.
        NodeKind::Size(operand) => matches!(node.at(*operand).value_type(), ValueType::Text(_)),
        NodeKind::IeeeNumericEquality(..)
        | NodeKind::IeeeTotalOrder(..)
        | NodeKind::IeeeBitIdentical(..)
        | NodeKind::Literal(_)
        | NodeKind::ReferenceLiteral { .. }
        | NodeKind::Coerce(..)
        | NodeKind::Local(_)
        | NodeKind::Let { .. }
        | NodeKind::If { .. }
        | NodeKind::Connective(..)
        | NodeKind::Not(_)
        | NodeKind::Field { .. }
        | NodeKind::Attribute { .. }
        | NodeKind::History { .. }
        | NodeKind::Navigate { .. }
        | NodeKind::Present(_)
        | NodeKind::PlaceReference { .. }
        | NodeKind::PlacePresence { .. }
        | NodeKind::SlotPresence { .. }
        | NodeKind::Value(_)
        | NodeKind::OptionSome(_)
        | NodeKind::Call { .. }
        | NodeKind::ImportedCall { .. }
        | NodeKind::Tuple { .. }
        | NodeKind::UnionValue { .. }
        | NodeKind::Record { .. }
        | NodeKind::Collection { .. }
        | NodeKind::Map { .. }
        | NodeKind::ConvertCollection { .. }
        | NodeKind::ConvertText(..)
        | NodeKind::Query { .. }
        | NodeKind::Flatten(_)
        | NodeKind::Fold { .. }
        | NodeKind::Contains(..)
        | NodeKind::DropFirst(_)
        | NodeKind::RemoveOne(..)
        | NodeKind::AllInstances { .. }
        | NodeKind::Lookup { .. }
        | NodeKind::Dispatch { .. }
        | NodeKind::Pre(_)
        | NodeKind::Reaches { .. }
        | NodeKind::ReachesEnd { .. }
        | NodeKind::ProtocolReference { .. }
        | NodeKind::StepRead { .. }
        | NodeKind::PopulationObjects { .. }
        | NodeKind::NamedPopulation { .. }
        | NodeKind::Seq { .. }
        | NodeKind::Case { .. } => false,
        NodeKind::TupleProject { .. }
        | NodeKind::StepIdentityProject { .. }
        | NodeKind::Index { .. }
        | NodeKind::BytesLength(_)
        | NodeKind::BytesConcat(..) => false,
        #[cfg(seam_probe)]
        NodeKind::__SeamProbe => unreachable!("never constructed outside the probe build"),
    })
}

/// Whether an equality over `compared` operands is in a scalar family
/// (FR-093 `Equality` row): Boolean, reference, structural and native
/// scalar equality are not.
fn scalar_equality(compared: &ValueType) -> bool {
    match compared {
        ValueType::Integer
        | ValueType::Int(_)
        | ValueType::Rational(_)
        | ValueType::Decimal(_)
        | ValueType::Text(_)
        | ValueType::Enum(_)
        | ValueType::Quantity(_)
        | ValueType::BoundedQuantity(_) => true,
        // FR-497-AC-2: `=` refuses a carried quantity operand at check, so
        // no scalar equality family holds one.
        ValueType::CarriedQuantity(_)
        | ValueType::Boolean
        | ValueType::Reference(_)
        | ValueType::ClockReference
        | ValueType::Option(_)
        | ValueType::Composite(_)
        | ValueType::Collection(_)
        | ValueType::Map(_)
        | ValueType::Float(_)
        | ValueType::Population(_)
        // The native scalar families (`filament.op.string.*`, `.uuid.*`,
        // `.timestamp.*`) are not claim families (`SCALAR_FAMILIES`): their
        // equality carries no bound to prove.
        | ValueType::String
        | ValueType::Uuid
        | ValueType::Timestamp
        | ValueType::Bytes
        | ValueType::JsonObject => false,
    }
}

/// One guard in the walk's arena, linked to the guard enclosing it.
struct Guard {
    path_condition: SharedPath<SiteGuard>,
    reads: BTreeSet<BinderSite>,
    /// The object types the guard's condition reads model members of.
    objects: BTreeSet<EffectiveId>,
    outer: Option<usize>,
}

/// One node the walk has entered and not yet left.
struct Frame<'n> {
    node: CheckedNode<'n>,
    /// The innermost guard the node is walked under.
    guard: Option<usize>,
    /// How many children the node has.
    child_count: usize,
    /// How many of its children have been left.
    left: usize,
    /// The guard its next child is walked under.
    child_guard: Option<usize>,
    /// The binders the node's finished children read.
    reads: BTreeSet<BinderSite>,
    /// The binders the first child reads, once it is finished: an `if`'s
    /// condition, a connective's left operand, a `let`'s bound value.
    first_reads: BTreeSet<BinderSite>,
    /// The object types the node's subtree reads model members of.
    objects: BTreeSet<EffectiveId>,
    /// The object types the first child's subtree reads model members of.
    first_objects: BTreeSet<EffectiveId>,
    /// Where a binder this node binds is located: its own location, or an
    /// enclosing `flatten`'s, whose `flat_map` node binds it (FR-093).
    binding: Location,
}

/// The extent roots of a body's binders.
#[derive(Default)]
struct Roots<'n> {
    /// Each root binder's checked type.
    types: BTreeMap<BinderSite, &'n ValueType>,
    /// The roots a read of each slot contributes: a root binder's slot
    /// itself, a `let` slot the roots its bound value reads.
    slots: BTreeMap<Slot, BTreeSet<BinderSite>>,
    /// The object types a `let` slot's bound value reads model members of,
    /// which a read of the slot references too.
    slot_objects: BTreeMap<Slot, BTreeSet<EffectiveId>>,
}

impl<'n> Roots<'n> {
    /// Bind `slot` as a root binder at `binder`, typed `value_type`.
    fn bind(&mut self, slot: Slot, binder: &Location, value_type: &'n ValueType) {
        let site = BinderSite {
            binder: binder.clone(),
            slot,
        };
        self.types.insert(site.clone(), value_type);
        self.slots.insert(slot, BTreeSet::from([site]));
    }
}

/// The binder sites `node` binds, at `binding`: a query's slot, a fold's
/// accumulator and element. A read of one of them is a root only of the
/// applications inside `node`.
fn bound_by(node: CheckedNode<'_>, binding: &Location) -> Vec<BinderSite> {
    let site = |slot: Slot| BinderSite {
        binder: binding.clone(),
        slot,
    };
    match node.kind() {
        NodeKind::Query { slot, .. } => vec![site(*slot)],
        NodeKind::Fold {
            accumulator,
            binder,
            ..
        } => vec![site(*accumulator), site(*binder)],
        NodeKind::Case { arms, .. } => arms
            .iter()
            .flat_map(|arm| arm.binders.iter().map(|slot| site(*slot)))
            .collect(),
        _ => Vec::new(),
    }
}

/// The walk state a claim reads: the guard arena, each root's type, the
/// type environment and the position ceiling of one classification.
struct Classify<'w> {
    guards: &'w [Guard],
    root_types: &'w BTreeMap<BinderSite, &'w ValueType>,
    types: &'w TypeEnvironment,
    position_limit: u64,
    exact: Exact<'w>,
}

/// The element type of a query or fold source.
fn element_type(source: CheckedNode<'_>) -> Result<&ValueType, ClassifyFailure> {
    match source.value_type() {
        ValueType::Collection(collection) => Ok(collection.element()),
        _ => Err(ClassifyFailure::Fault(InternalFault::new(
            STAGE,
            "binder-source-is-a-collection",
        ))),
    }
}

/// The claims of a function whose checked body is `body`, whose parameters
/// are `parameters` and whose body root is at `location`: one per scalar
/// operation application in the body, in the order the walk leaves them,
/// each extent classified over `types` with at most `position_limit` type
/// positions per claim.
///
/// The walk runs on the walker toolkit.
#[implements("FR-062-AC-13")]
pub(crate) fn claims_of<'n>(
    body: CheckedNode<'n>,
    parameters: &'n [(String, ValueType)],
    location: &Location,
    types: &'n TypeEnvironment,
    facts: &'n SourceFactsCell,
    position_limit: u64,
    exact: Exact<'n>,
) -> Result<Vec<ValueClaim>, ClassifyFailure> {
    let mut roots = Roots::default();
    for (slot, (_, value_type)) in parameters.iter().enumerate() {
        roots.bind(slot, location, value_type);
    }
    let mut walk = ClaimsWalk {
        roots,
        guards: Vec::new(),
        claims: Vec::new(),
        frames: Vec::new(),
        types,
        facts,
        position_limit,
        exact,
    };
    match filament_walk::walk(&mut walk, ClaimNode::Visit(body)) {
        ControlFlow::Continue(()) => Ok(walk.claims),
        ControlFlow::Break(failure) => Err(failure),
    }
}

/// [`claims_of`]'s walk. It keeps the entered nodes' [`Frame`]s on a stack of
/// its own, pushed when a node is entered and popped when it is exited.
struct ClaimsWalk<'n> {
    roots: Roots<'n>,
    guards: Vec<Guard>,
    claims: Vec<ValueClaim>,
    frames: Vec<Frame<'n>>,
    types: &'n TypeEnvironment,
    facts: &'n SourceFactsCell,
    position_limit: u64,
    exact: Exact<'n>,
}

/// A node of the claims walk.
enum ClaimNode<'n> {
    /// A node of the body.
    Visit(CheckedNode<'n>),
    /// Child `index` of the innermost entered node is about to be visited:
    /// the guard it runs under and the binders it makes known.
    Before(usize),
}

impl<'n> ClaimsWalk<'n> {
    /// What walking child `index` of the innermost frame decides: the guard
    /// the child runs under, and the roots it binds (the outer body's
    /// bookkeeping the recursive walk did between two children).
    #[implements("FR-062-AC-13")]
    fn before(&mut self, index: usize) -> Result<(), ClassifyFailure> {
        let Some(frame) = self.frames.last_mut() else {
            return Ok(());
        };
        let node = frame.node;
        let mut guard = frame.guard;
        let mut guard_on = |location: &Location,
                            holds: bool,
                            reads: &BTreeSet<BinderSite>,
                            objects: &BTreeSet<EffectiveId>| {
            let path_condition = frame
                .guard
                .and_then(|outer| self.guards.get(outer))
                .map_or_else(SharedPath::default, |outer| outer.path_condition.clone())
                .push(SiteGuard {
                    location: location.clone(),
                    holds,
                });
            self.guards.push(Guard {
                path_condition,
                reads: reads.clone(),
                objects: objects.clone(),
                outer: frame.guard,
            });
            guard = Some(self.guards.len() - 1);
        };
        match (node.kind(), index) {
            (NodeKind::If { condition, .. }, 1 | 2) => {
                guard_on(
                    node.at(*condition).location(),
                    index == 1,
                    &frame.first_reads,
                    &frame.first_objects,
                );
            }
            (NodeKind::Connective(connective, _, left, _), 1) => {
                let holds = !matches!(connective, Connective::Or);
                guard_on(
                    node.at(*left).location(),
                    holds,
                    &frame.first_reads,
                    &frame.first_objects,
                );
            }
            (NodeKind::Let { slot, .. }, 1) => {
                self.roots.slots.insert(*slot, frame.first_reads.clone());
                self.roots
                    .slot_objects
                    .insert(*slot, frame.first_objects.clone());
            }
            (NodeKind::Query { slot, source, .. }, 1) => {
                self.roots
                    .bind(*slot, &frame.binding, element_type(node.at(*source))?);
            }
            // Child `index` of a `case` is the arm body of arm `index - 1`:
            // its payload binders are roots typed by the member's payload.
            (
                NodeKind::Case {
                    declaration, arms, ..
                },
                1..,
            ) => {
                let types = self.types;
                let payload = types
                    .composite(declaration, self.exact.bounds(), self.exact.storage())
                    .map_err(ClassifyFailure::Stopped)?
                    .and_then(|union| match union.shape() {
                        CompositeShape::Union(members) => members.get(arms.get(index - 1)?.member),
                        CompositeShape::Record(_) | CompositeShape::Tuple(_) => None,
                    })
                    .map(UnionMemberDeclaration::positions);
                let (Some(arm), Some(payload)) = (arms.get(index - 1), payload) else {
                    return Err(ClassifyFailure::Fault(InternalFault::new(
                        STAGE,
                        "case-arm-payload",
                    )));
                };
                for (slot, value_type) in arm.binders.iter().zip(payload) {
                    self.roots.bind(*slot, &frame.binding, value_type);
                }
            }
            (
                NodeKind::Fold {
                    accumulator,
                    binder,
                    source,
                    ..
                },
                _,
            ) if index + 1 == frame.child_count => {
                self.roots
                    .bind(*accumulator, &frame.binding, node.value_type());
                self.roots
                    .bind(*binder, &frame.binding, element_type(node.at(*source))?);
            }
            _ => {}
        }
        frame.child_guard = guard;
        Ok(())
    }

    /// The node `node` is left: its claim, if it is a scalar application, and
    /// its reads handed to its parent.
    fn leave(&mut self) -> Result<(), ClassifyFailure> {
        let Some(frame) = self.frames.pop() else {
            return Ok(());
        };
        let mut reads = frame.reads;
        let mut objects = frame.objects;
        objects.extend(read_object(frame.node));
        if let NodeKind::Local(slot) = frame.node.kind() {
            let Some(read) = self.roots.slots.get(slot) else {
                return Err(ClassifyFailure::Fault(InternalFault::new(
                    STAGE,
                    "local-slot-bound",
                )));
            };
            reads.extend(read.iter().cloned());
            if let Some(read_objects) = self.roots.slot_objects.get(slot) {
                objects.extend(read_objects.iter().cloned());
            }
        }
        let exact = self.exact;
        let stopped = ClassifyFailure::Stopped;
        if is_scalar_application(frame.node, exact).map_err(stopped)? {
            let retained = |value_type: &ValueType| {
                value_type
                    .checked_copy(exact.bounds(), exact.storage())
                    .and_then(|copy| exact.retain(copy))
                    .map_err(stopped)
            };
            let narrow = match self
                .frames
                .last()
                .map(|parent| (parent, parent.node.kind()))
            {
                Some((parent, NodeKind::Coerce(operand, interval)))
                    if coerce_builds_narrow(
                        self.facts.lowered_value_type(parent.node.at(*operand)),
                        interval,
                        exact,
                    )
                    .map_err(stopped)? =>
                {
                    let interval = interval
                        .checked_copy(exact.bounds(), exact.storage())
                        .map_err(stopped)?;
                    Some(SiteBound::Narrowed(
                        exact.retain(ValueType::Int(interval)).map_err(stopped)?,
                    ))
                }
                Some((parent, NodeKind::ConvertScalar(_, operand)))
                    if matches!(
                        super::numeric_conversion::classify(
                            parent.node.at(*operand).value_type(),
                            parent.node.value_type(),
                            exact,
                        )
                        .map_err(stopped)?,
                        Some(super::numeric_conversion::Class::RangeNarrowing)
                    ) =>
                {
                    Some(SiteBound::ExplicitNarrowed {
                        value_type: retained(parent.node.value_type())?,
                        location: parent.node.location().clone(),
                    })
                }
                _ => None,
            };
            let walk = Classify {
                guards: &self.guards,
                root_types: &self.roots.types,
                types: self.types,
                position_limit: self.position_limit,
                exact: self.exact,
            };
            self.claims
                .push(walk.claim(frame.node, narrow, frame.guard, &reads, &objects)?);
        }
        for bound in bound_by(frame.node, &frame.binding) {
            reads.remove(&bound);
        }
        if let Some(parent) = self.frames.last_mut() {
            if parent.left == 0 {
                parent.first_reads.clone_from(&reads);
                parent.first_objects.clone_from(&objects);
            }
            parent.left += 1;
            parent.reads.extend(reads);
            parent.objects.extend(objects);
        }
        Ok(())
    }
}

/// What the claims walk keeps for an entered node.
enum ClaimFrame {
    /// A body node, whose [`Frame`] is on the walk's stack.
    Visited,
    /// A [`ClaimNode::Before`] hook, which has nothing to leave.
    Hook,
}

impl<'n> filament_walk::Walk for ClaimsWalk<'n> {
    type Node = ClaimNode<'n>;
    type Frame = ClaimFrame;
    type Stop = ClassifyFailure;

    fn enter(
        &mut self,
        node: ClaimNode<'n>,
        children: &mut filament_walk::Children<'_, ClaimNode<'n>>,
    ) -> ControlFlow<ClassifyFailure, ClaimFrame> {
        let node = match node {
            ClaimNode::Before(index) => {
                return match self.before(index) {
                    Ok(()) => ControlFlow::Continue(ClaimFrame::Hook),
                    Err(failure) => ControlFlow::Break(failure),
                };
            }
            ClaimNode::Visit(node) => node,
        };
        let (guard, binding) = match self.frames.last() {
            None => (None, node.location().clone()),
            Some(parent) => (
                parent.child_guard,
                match (parent.node.kind(), node.kind()) {
                    (
                        NodeKind::Flatten(_),
                        NodeKind::Query {
                            visit: Visit::Map, ..
                        },
                    ) => parent.node.location().clone(),
                    _ => node.location().clone(),
                },
            ),
        };
        let kids = node.children_iter();
        self.frames.push(Frame {
            node,
            guard,
            child_count: kids.len(),
            left: 0,
            child_guard: guard,
            reads: BTreeSet::new(),
            first_reads: BTreeSet::new(),
            objects: BTreeSet::new(),
            first_objects: BTreeSet::new(),
            binding,
        });
        for (index, child) in kids.enumerate() {
            children.push(ClaimNode::Before(index));
            children.push(ClaimNode::Visit(child));
        }
        ControlFlow::Continue(ClaimFrame::Visited)
    }

    fn exit(&mut self, frame: ClaimFrame) -> ControlFlow<ClassifyFailure> {
        match frame {
            ClaimFrame::Hook => ControlFlow::Continue(()),
            ClaimFrame::Visited => match self.leave() {
                Ok(()) => ControlFlow::Continue(()),
                Err(failure) => ControlFlow::Break(failure),
            },
        }
    }
}

impl Classify<'_> {
    /// The claim at scalar application `node`, wrapped by a narrow into
    /// `narrow` when one wraps it, under the innermost guard `guard`, whose
    /// operand subtrees read `reads`.
    #[implements("FR-062-AC-13")]
    fn claim(
        &self,
        node: CheckedNode<'_>,
        narrow: Option<SiteBound>,
        guard: Option<usize>,
        reads: &BTreeSet<BinderSite>,
        operand_objects: &BTreeSet<EffectiveId>,
    ) -> Result<ValueClaim, ClassifyFailure> {
        let fault = |invariant| ClassifyFailure::Fault(InternalFault::new(STAGE, invariant));
        let mut roots = reads.clone();
        let mut objects = operand_objects.clone();
        let path_condition = guard
            .and_then(|index| self.guards.get(index))
            .map_or_else(SharedPath::default, |guard| guard.path_condition.clone());
        let mut at = guard;
        while let Some(index) = at {
            let guard = self
                .guards
                .get(index)
                .ok_or_else(|| fault("guard-in-arena"))?;
            roots.extend(guard.reads.iter().cloned());
            objects.extend(guard.objects.iter().cloned());
            at = guard.outer;
        }
        let roots: Vec<BinderSite> = roots.into_iter().collect();
        let mut typed = Vec::with_capacity(roots.len());
        for root in &roots {
            typed.push(
                *self
                    .root_types
                    .get(root)
                    .ok_or_else(|| fault("extent-root-typed"))?,
            );
        }
        let mut domains = BTreeMap::new();
        for ((root, path), kind) in classify_domains(
            &typed,
            self.types,
            self.position_limit,
            self.exact.bounds(),
            self.exact.storage(),
        )? {
            let root = roots
                .get(root)
                .ok_or_else(|| fault("domain-root-classified"))?;
            domains.insert((root.clone(), path), kind);
        }
        let bound = match narrow {
            Some(bound) => bound,
            None => SiteBound::Own(
                node.value_type()
                    .checked_copy(self.exact.bounds(), self.exact.storage())
                    .and_then(|copy| self.exact.retain(copy))
                    .map_err(ClassifyFailure::Stopped)?,
            ),
        };
        Ok(ValueClaim {
            site: ClaimSite {
                location: node.location().clone(),
                bound,
                path_condition,
            },
            domains,
            roots,
            objects,
            owner: None,
        })
    }
}

/// The source-map id of lowered node `key`: the structural id itself.
pub(crate) fn wire(key: NodeKey) -> NodeKey {
    key
}
/// Select the sole candidate narrow that directly references `scalar`.
/// The predicate examines the candidate's lowered operation and operand;
/// enclosing narrows are excluded because they reference another narrow.
fn unique_direct_narrow(
    candidates: &[(NodeKey, Origin)],
    scalar: NodeKey,
    graph: &SemanticGraph,
) -> Result<(NodeKey, Origin), KeyFault> {
    let mut matches = candidates.iter().filter(|(candidate, _)| {
        matches!(
            graph.node(candidate.clone()).map(|node| node.body()),
            Some(BodyTerm::Application(ApplicationTerm { operation, arguments, .. }))
                if operation_role(operation.identity()) == OperationRole::Narrow
                    && matches!(arguments.as_slice(), [MemberTerm::Leaf(LeafTerm::Reference { target })] if target.admitted() == Some(&scalar))
        )
    });
    let (node, origin) = matches.next().ok_or(KeyFault::UnkeyableRequirements)?;
    if matches.next().is_some() {
        return Err(KeyFault::UnkeyableRequirements);
    }
    Ok((node.clone(), origin.clone()))
}

/// Key each claim of `claims` by the `expression` occurrence of its scalar
/// application recorded at its site's own location, and write its record
/// (ADR-012 §13.5, ADR-013 O-07): its extent's roots named by the parameter
/// nodes `binders` holds, its result bound's type node and its guards'
/// occurrences, all read from `graph` and `occurrences` after lowering.
///
/// A site is paired by location, never by the order sites or occurrences
/// were produced. A claim is never dropped: a site with no scalar
/// application occurrence at its location (one with only a `generated`
/// occurrence included), a narrowed site with no narrow over its
/// application, a guard or root with no node, two claims at one occurrence,
/// or a scalar application occurrence in a function body that no claim
/// names, is `KeyFault::UnkeyableRequirements`.
#[implements("FR-062-AC-13")]
pub(crate) fn key_claims(
    claims: Vec<ValueClaim>,
    occurrences: &DeclarationOccurrences<Location>,
    graph: &SemanticGraph,
    binders: &BTreeMap<BinderSite, NodeKey>,
    exact: Exact<'_>,
) -> Result<Result<HashMap<OccurrenceKey, RequirementRecord>, KeyFault>, Stop> {
    // FR-341-AC-10: a `value`/`parameter` node's own occurrence carries role
    // `expression` too, recorded at the same [`Location`] as the binder
    // form that introduces it (a binder name has no [`Expression::children`]
    // index of its own to be located at). That occurrence never represents
    // a scalar application or a guard condition -- `binders` names exactly
    // which (node, location) pairs are a binder's own declaration site, so
    // they are excluded here rather than left to collide with the
    // enclosing form's own occurrence at that location.
    let own_declarations: BTreeSet<(NodeKey, &Location)> = binders
        .iter()
        .map(|(site, key)| (key.clone(), &site.binder))
        .collect();
    let mut at: BTreeMap<&Location, Vec<(NodeKey, Origin)>> = BTreeMap::new();
    for (node, origin, location) in occurrences.iter_role(OccurrenceRole::Expression, exact)? {
        if own_declarations.contains(&(node.clone(), location)) {
            continue;
        }
        at.entry(location).or_default().push((node, origin));
    }
    Ok(key_sites(claims, &at, graph, binders))
}

/// [`key_claims`] over the `expression` occurrences `at` each location.
fn key_sites(
    claims: Vec<ValueClaim>,
    at: &BTreeMap<&Location, Vec<(NodeKey, Origin)>>,
    graph: &SemanticGraph,
    binders: &BTreeMap<BinderSite, NodeKey>,
) -> Result<HashMap<OccurrenceKey, RequirementRecord>, KeyFault> {
    let unkeyable = || KeyFault::UnkeyableRequirements;
    let application = |key: NodeKey| match graph.node(key).map(|node| node.body()) {
        Some(BodyTerm::Application(ApplicationTerm {
            operation,
            arguments,
            ..
        })) => Some((operation.identity(), arguments.as_slice())),
        _ => None,
    };
    let scalar =
        |key: NodeKey| application(key).is_some_and(|(identity, _)| is_scalar_identity(identity));
    // Keyed by hash while claims are keyed; ranked once at the end
    // (`super::key_order`), so no insertion compares node keys.
    let mut records = HashMap::new();
    let mut path_conditions = PathConditionBuilder::default();
    for claim in claims {
        let site = claim.site;
        // FR-062 "Owner": a claim `check` found in a function body always
        // carries that function; one without is an unkeyable requirement.
        let owner = claim.owner.ok_or_else(unkeyable)?;
        let here = at.get(&site.location).map_or(&[][..], Vec::as_slice);
        let mut applications = here.iter().filter(|(key, _)| scalar(key.clone()));
        let (Some((key, origin)), None) = (applications.next(), applications.next()) else {
            return Err(unkeyable());
        };
        let narrow_candidates = match &site.bound {
            SiteBound::Narrowed(_) => Some(here),
            SiteBound::ExplicitNarrowed { location, .. } => {
                Some(at.get(location).map_or(&[][..], Vec::as_slice))
            }
            SiteBound::Own(_) => None,
        };
        let (bound_type, conversion_context) = if let Some(candidates) = narrow_candidates {
            let (narrow, narrow_origin) = unique_direct_narrow(candidates, key.clone(), graph)?;
            (
                graph
                    .node(narrow.clone())
                    .and_then(|node| node.semantic_type())
                    .ok_or_else(unkeyable)?,
                Some(OccurrenceKey::new(wire(narrow), narrow_origin)),
            )
        } else {
            (
                match site.result_bound() {
                    ValueType::Int(interval) => graph.integer_interval_node(interval),
                    _ => graph
                        .node(key.clone())
                        .and_then(|node| node.semantic_type()),
                }
                .ok_or_else(unkeyable)?,
                None,
            )
        };
        let mut keyed_guards = Vec::with_capacity(site.path_condition.len());
        for guard in site.path_condition.iter() {
            let here = at.get(&guard.location).map_or(&[][..], Vec::as_slice);
            let (node, origin) = outermost(here, graph)
                .map_err(|_| unkeyable())?
                .ok_or_else(unkeyable)?;
            keyed_guards.push(PathGuard {
                occurrence: OccurrenceKey::new(wire(node), origin),
                holds: guard.holds,
            });
        }
        let path_condition = path_conditions.intern(keyed_guards);
        let mut domains = BTreeMap::new();
        for ((root, path), kind) in claim.domains {
            let node = binders.get(&root).ok_or_else(unkeyable)?;
            domains.insert(
                DomainKey::Node {
                    node: wire(node.clone()),
                    path,
                },
                kind,
            );
        }
        let mut extent_roots = BTreeSet::new();
        for root in &claim.roots {
            extent_roots.insert(wire(binders.get(root).ok_or_else(unkeyable)?.clone()));
        }
        let record = RequirementRecord {
            requirements: Requirements::new(
                Capability::ValueValidity,
                ClaimExtent::from_domains(domains),
            ),
            result_bound: ResultBound {
                value_type: site.retained_bound().clone(),
                node: wire(bound_type),
            },
            conversion_context,
            path_condition,
            references: ModelReferences::new(claim.objects, [], None),
            owner: Some(owner),
            extent_roots,
        };
        if records
            .insert(
                OccurrenceKey::new(wire(key.clone()), origin.clone()),
                record,
            )
            .is_some()
        {
            return Err(unkeyable());
        }
    }
    for (location, here) in at {
        if !matches!(location.origin, CheckOrigin::Body { .. }) {
            continue;
        }
        for (key, origin) in here {
            if scalar(key.clone())
                && !records.contains_key(&OccurrenceKey::new(wire(key.clone()), origin.clone()))
            {
                return Err(unkeyable());
            }
        }
    }
    // Unranked: the check adds its other records, then ranks the whole
    // map once ([`RequirementMap`]).
    Ok(records)
}

/// The one occurrence in `here` whose node no other node in `here` names:
/// the node lowered from the checked node at that location, when a node
/// lowered with it (a `deref` under its `record.project`) shares it.
fn outermost(
    here: &[(NodeKey, Origin)],
    graph: &SemanticGraph,
) -> Result<Option<(NodeKey, Origin)>, NodeKeyRefusal> {
    let names = |outer: NodeKey, inner: NodeKey| {
        let mut named = false;
        if let Some(node) = graph.node(outer) {
            node.body().for_each_key(&mut |key| named |= key == inner)?;
        }
        Ok::<_, NodeKeyRefusal>(named)
    };
    let mut outer = None;
    for (inner, origin) in here {
        let mut named = false;
        for (other, _) in here {
            if other != inner && names(other.clone(), inner.clone())? {
                named = true;
                break;
            }
        }
        if !named {
            if outer.is_some() {
                return Ok(None);
            }
            outer = Some((inner.clone(), origin.clone()));
        }
    }
    Ok(outer)
}

mod map;
pub use map::RequirementMap;

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;

#[cfg(all(test, not(feature = "test-heavy")))]
mod carried_quantity_tests {
    use super::scalar_equality;
    use ix_trace_rs::trace;

    fn carried() -> filament_exact::ValueType {
        use crate::check::test_exact::{carried_quantity_of, exact, node_key_of};
        let unit = filament_exact::UnitId::Declared(
            node_key_of(
                "fixture",
                vec![filament_exact::PathSegment::Text("unit".into())],
                5,
            )
            .expect("a key"),
        );
        let domain = exact()
            .interval(
                filament_exact::Integer::from(-2_i64),
                filament_exact::Integer::from(2_i64),
            )
            .expect("a domain");
        carried_quantity_of(filament_exact::CarriedQuantityType::new(
            unit,
            filament_exact::QuantityCarrier::Integer {
                domain,
                rounding: filament_exact::RoundingMode::Exact,
            },
        ))
    }

    /// FR-497-AC-2: `=` refuses a carried quantity, so it is in no scalar
    /// equality family.
    #[trace("FR-497-AC-2")]
    #[test]
    fn a_carried_quantity_is_in_no_scalar_equality_family() {
        assert!(!scalar_equality(&carried()));
    }
}

#[cfg(test)]
mod stack_safe_tests {
    use std::sync::Arc;

    use ix_trace_rs::trace;

    use super::{PathNode, SharedPath};
    use crate::small_stack::on_small_stack;

    /// What the derived `Debug` of [`PathNode`] was, as a mirror to compare
    /// the hand-written text against.
    mod derived {
        use std::sync::Arc;

        #[derive(Debug)]
        #[allow(dead_code)]
        pub(super) struct PathNode {
            pub(super) parent: Option<Arc<PathNode>>,
            pub(super) value: u32,
            pub(super) len: usize,
        }
    }
    use derived::PathNode as MirrorNode;

    fn mirror(depth: usize) -> Option<Arc<MirrorNode>> {
        (0..depth).fold(None, |parent, at| {
            Some(Arc::new(MirrorNode {
                parent,
                value: 250 + at as u32,
                len: at + 1,
            }))
        })
    }

    fn path(depth: usize) -> SharedPath<u32> {
        (0..depth).fold(SharedPath::default(), |path, at| path.push(250 + at as u32))
    }

    /// FR-356-AC-11: a path node writes the text the derived `Debug` wrote,
    /// in the plain, alternate and hexadecimal forms, and a path 100,000
    /// nodes deep writes its text on a 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_debug_path_node() {
        shallow_text_matches();
        deep_text_is_written();
    }

    fn shallow_text_matches() {
        for depth in 1..5 {
            let shared = path(depth);
            let node: &Arc<PathNode<u32>> = shared.tail().expect("a non-empty path");
            let expected = mirror(depth).expect("a non-empty mirror");
            assert_eq!(format!("{node:?}"), format!("{expected:?}"));
            assert_eq!(format!("{node:#?}"), format!("{expected:#?}"));
            assert_eq!(format!("{node:x?}"), format!("{expected:x?}"));
            assert_eq!(format!("{node:X?}"), format!("{expected:X?}"));
        }
    }

    fn deep_text_is_written() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let shared = path(DEPTH);
            let text = format!("{:?}", shared.tail().expect("a non-empty path"));
            assert_eq!(text.matches("PathNode").count(), DEPTH);
        });
    }
}
