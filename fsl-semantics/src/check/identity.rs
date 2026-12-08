// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-013 O-04, O-09 to O-11, O-14 and C-26 (FR-088): model
//! correspondence, clause identity, clause kind, qualified names and checked
//! type descriptors. Frame identity (the former O-08) lived here as a third,
//! dead representation nothing but its own test read; ADR-017 §6 TK-3
//! deleted it -- the two live frame representations are
//! `super::state_clause::CheckedOperationFrame` (what S6a compares) and
//! `SemanticTerm::Frame` (what S4 emits and keys). FR-088's own scope note
//! applies throughout: this module builds the identity and resolution shapes
//! S-3b owns; it does not build the ADR-013 O-09 obligation identity (CG
//! computes that digest, FR-088-CON-1), FR-340's frame semantics (#210, FR-088-CON-2), the
//! occurrence-key-keyed source map (S-4, FR-088-CON-3) or the `replay`
//! facade's E9 lookup (FR-088-CON-4).
//!
//! # Naming: `CheckedClauseKind`, not `ClauseKind`
//!
//! `fsl_forms::ClauseKind` already names a different, pre-existing
//! concept this same `check` module imports: the value-expression dispatch
//! context (`Invariant`/`Precondition`/`Postcondition`/`Body`, FR-151). This
//! module's [`CheckedClauseKind`] (ADR-013 O-10) is not a variant or a
//! replacement of that type -- it is the canonical native-runtime clause
//! kind (claim/temporal/protocol/state-transition) ADR-013 §3 O-10 names.
//! `syntax::ClauseKind` (native-v1, three variants: `Invariant`,
//! `Precondition`, `Postcondition`) is the third, lane-private clause-kind
//! enum ADR-013 §6 names; it is untouched and gains no new variant or
//! consumer here (FR-088-CON-5).
//!
//! # Confinement (R-06)
//!
//! This module (`identity`) is a private submodule of `check` (declared
//! `mod identity;`, not `pub mod`), so no path outside `crate::check` can
//! name anything in it directly. [`check::mod`](super) re-exports the
//! public shapes below at `crate::check`'s own surface. `FslCheckedGraph`
//! itself (`super::FslCheckedGraph`) exposes only a node-id-keyed accessor for
//! the model correspondence ([`FslCheckedGraph::resolve_declaration`](super::FslCheckedGraph::resolve_declaration)), never a
//! name-keyed one, matching R-06's "no name -> identity lookup exists after
//! the check stage" (FR-088-AC-5).
//!
//! # PR #300 review: wiring, and round 2's HIGH-1 correction
//!
//! [`to_kernel_value_type`] is called from real `check` production code
//! (`super::PackageDeclarations::check`), not only from this module's own
//! unit tests (round 1 finding 1): every admitted composite and enum
//! declaration in a checked package's `TypeEnvironment` becomes a real
//! [`CheckedTypeNode`], and `FslCheckedGraph` exposes them by node id
//! (`FslCheckedGraph::checked_type_node`).
//!
//! **One id per declaration.** A composite's checked type node id is its
//! FR-092 node key, the key `check` mints for the record or tuple's
//! `filament.structural-node/v1` node (FR-092-AC-12,
//! `CheckedTypeNode::Composite { node, .. }`). The declaration's kernel
//! identity is a second key: the handle the package's `TypeEnvironment`
//! gives it in `CompositeDeclaration::new`, which every
//! `ValueType::Composite` of the declaration and every replayed composite
//! value carries (`CheckedTypeNode::Composite { declaration, .. }`). An enum's id is its `AdmittedEnumDeclaration::key()`, verified
//! against its own content-addressed FSpec preimage at `admit`
//! (`value/enumeration.rs`): `Sum { node: binding.declaration.key(), .. }`.
//! [`mint_variant_id`] computes AC-10's `VariantId` from that key and the
//! member.
//!
//! The model correspondence ([`ModelCorrespondence`]) has one writer,
//! `check` (FR-094): lowering records each model declaration node it keys
//! from the package's admitted domain packages
//! (`PackageDeclarations::models`), and `FslCheckedGraph::resolve_declaration`
//! reads it back.

use std::collections::{BTreeMap, BTreeSet};

use filament_semantic_value::node_table::{
    standalone, DebugTable, DebugWith, NodeKeyDebug, NodeMap,
};

use filament_exact::{
    DecimalType, EnumShape, FloatType, Identifier, IntegerInterval, NodeKey, RationalDomain,
    TextType, UnitId, ValueType,
};

use filament_semantic_value::declaration::CompositeShape;

use crate::value::enumeration::mint_variant_id;
use filament_checked::key::DeclarationKey;

// ---------------------------------------------------------------------
// O-10: clause kind
// ---------------------------------------------------------------------

/// ADR-013 O-10: one closed checked clause-kind enum, defined once in the
/// layer-3 `check` core (FR-088-AC-1, amended by FR-105). See this
/// module's own doc for why it is not named `ClauseKind`.
///
/// FR-105 splits the frame-anchored `state`/`frame` spelling this enum used
/// to carry into two things: `StateTransition` now names the `state`/
/// `transition` node (FSpec STD-111 item 5), and the three state-clause
/// kinds -- invariant, precondition, postcondition -- get their own
/// variants, each spelled with the node pair (`state`, `state_clause`), the
/// clause operation `filament.op.state.clause` and their own `clause` member.
/// The three share one `node_tag`/`semantic_form` pair and one clause
/// operation identity: only the member's `clause` value tells them apart, so
/// totality and injectivity hold over the full (node pair, operation
/// identity, member) triple, not over any one of its parts alone
/// (FR-105-AC-5).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CheckedClauseKind {
    /// A `claim` node: a native-runtime boolean claim.
    Claim,
    /// A `temporal` node: a native-runtime temporal formula.
    Temporal,
    /// A `protocol` node: a native-runtime protocol control.
    Protocol,
    /// A `state`/`state_clause` node whose `clause` member is `invariant`.
    Invariant,
    /// A `state`/`state_clause` node whose `clause` member is
    /// `precondition`.
    Precondition,
    /// A `state`/`state_clause` node whose `clause` member is
    /// `postcondition`.
    Postcondition,
    /// A `state` node with `semantic_form: "transition"` (FSpec STD-111).
    StateTransition,
}

impl CheckedClauseKind {
    /// `kind`'s own successor in `all()`'s enumeration order, or the first
    /// variant when `kind` is `None`, or `None` after the last variant.
    /// Exhaustive over `Self` with no `_` arm (PR #300 review finding 8/
    /// round 2 L6): adding an eighth variant to the enum without adding its
    /// own arm here is a missing-match-arm compile error, not merely a
    /// match that stays green while a *separate* array literal silently
    /// forgets it -- this chain is the one place a variant's position in
    /// `all()` comes from.
    fn next(kind: Option<Self>) -> Option<Self> {
        match kind {
            None => Some(Self::Claim),
            Some(Self::Claim) => Some(Self::Temporal),
            Some(Self::Temporal) => Some(Self::Protocol),
            Some(Self::Protocol) => Some(Self::Invariant),
            Some(Self::Invariant) => Some(Self::Precondition),
            Some(Self::Precondition) => Some(Self::Postcondition),
            Some(Self::Postcondition) => Some(Self::StateTransition),
            Some(Self::StateTransition) => None,
        }
    }

    /// Every variant, for a totality/injectivity scan over the whole
    /// vocabulary, walked from `Self::next`'s own exhaustive chain (private,
    /// so not linked here). The
    /// trailing `debug_assert` closes the one gap `next`'s exhaustiveness
    /// alone cannot: a variant added to the chain but not to this walk
    /// would leave `next(Some(g))` still `Some(_)`, which fails loudly
    /// (in every debug-mode test that calls `all()`, starting with TC-462's
    /// own totality test below) rather than silently returning a
    /// seven-element array one short of the real vocabulary.
    pub fn all() -> [Self; 7] {
        let a = Self::next(None).expect("Self::next(None) is always Some(Self::Claim)");
        let b = Self::next(Some(a)).expect("Claim is always followed by Temporal");
        let c = Self::next(Some(b)).expect("Temporal is always followed by Protocol");
        let d = Self::next(Some(c)).expect("Protocol is always followed by Invariant");
        let e = Self::next(Some(d)).expect("Invariant is always followed by Precondition");
        let f = Self::next(Some(e)).expect("Precondition is always followed by Postcondition");
        let g = Self::next(Some(f)).expect("Postcondition is always followed by StateTransition");
        debug_assert!(
            Self::next(Some(g)).is_none(),
            "CheckedClauseKind::next has a variant after StateTransition that \
             CheckedClauseKind::all does not walk to -- extend this walk to match"
        );
        [a, b, c, d, e, f, g]
    }

    /// This variant's v2 clause-operation identity (ADR-013 O-10's own wire
    /// vocabulary: `filament.op.claim.clause`, `filament.op.temporal.clause`,
    /// `filament.op.protocol.control`, `filament.op.state.clause` (shared by the
    /// three state-clause variants) and `filament.op.state.transition`). Not
    /// injective alone since FR-105: the three state-clause variants share
    /// this identity and differ only in [`Self::kind_member`] -- see this
    /// type's own doc.
    pub fn wire_operation_identity(self) -> &'static str {
        match self {
            Self::Claim => "filament.op.claim.clause",
            Self::Temporal => "filament.op.temporal.clause",
            Self::Protocol => "filament.op.protocol.control",
            Self::Invariant | Self::Precondition | Self::Postcondition => {
                "filament.op.state.clause"
            }
            Self::StateTransition => "filament.op.state.transition",
        }
    }

    /// This variant's own v2 syntax `node_tag`, with a `semantic_form` where
    /// the node kind is overloaded (ADR-013 O-08/O-10): `claim`, `temporal`
    /// and `protocol` are each their own dedicated node kind with no
    /// `semantic_form` disambiguation needed; the three state-clause
    /// variants share the `state`/`state_clause` pair (FR-341); a
    /// [`Self::StateTransition`] is the `state`/`transition` case (FSpec
    /// STD-111). Not injective alone -- the three state-clause variants
    /// share this pair too; see [`Self::kind_member`].
    pub fn node_tag_and_semantic_form(self) -> (&'static str, Option<&'static str>) {
        match self {
            Self::Claim => ("claim", None),
            Self::Temporal => ("temporal", None),
            Self::Protocol => ("protocol", None),
            Self::Invariant | Self::Precondition | Self::Postcondition => {
                ("state", Some("state_clause"))
            }
            Self::StateTransition => ("state", Some("transition")),
        }
    }

    /// The `clause` value of a `state`/`state_clause` node's `state_clause`
    /// operation member (FR-341): `Some` for exactly the three state-clause
    /// variants, `None` for every variant that carries no such member. This
    /// is the one part of the wire vocabulary that tells the three
    /// state-clause variants apart, since [`Self::wire_operation_identity`]
    /// and [`Self::node_tag_and_semantic_form`] are equal across all three
    /// (FR-105-AC-5).
    pub fn kind_member(self) -> Option<&'static str> {
        match self {
            Self::Claim | Self::Temporal | Self::Protocol | Self::StateTransition => None,
            Self::Invariant => Some("invariant"),
            Self::Precondition => Some("precondition"),
            Self::Postcondition => Some("postcondition"),
        }
    }

    /// The variant whose ([`Self::node_tag_and_semantic_form`],
    /// [`Self::wire_operation_identity`], [`Self::kind_member`]) triple is
    /// exactly this one, or `None` when no variant matches: backward
    /// totality over the closed vocabulary (FR-105-AC-5), not an open triple
    /// of strings. `(("state", Some("frame")), _, _)` -- the pre-FR-105
    /// spelling -- decodes to no variant: a frame node's body holds no
    /// clause application (FR-341 "Node forms and body roots"), so no
    /// `CheckedClauseKind` variant is ever keyed at a frame node.
    pub fn from_triple(
        node_tag_and_semantic_form: (&str, Option<&str>),
        wire_operation_identity: &str,
        kind_member: Option<&str>,
    ) -> Option<Self> {
        match (
            node_tag_and_semantic_form,
            wire_operation_identity,
            kind_member,
        ) {
            (("claim", None), "filament.op.claim.clause", None) => Some(Self::Claim),
            (("temporal", None), "filament.op.temporal.clause", None) => Some(Self::Temporal),
            (("protocol", None), "filament.op.protocol.control", None) => Some(Self::Protocol),
            (("state", Some("state_clause")), "filament.op.state.clause", Some("invariant")) => {
                Some(Self::Invariant)
            }
            (("state", Some("state_clause")), "filament.op.state.clause", Some("precondition")) => {
                Some(Self::Precondition)
            }
            (
                ("state", Some("state_clause")),
                "filament.op.state.clause",
                Some("postcondition"),
            ) => Some(Self::Postcondition),
            (("state", Some("transition")), "filament.op.state.transition", None) => {
                Some(Self::StateTransition)
            }
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------
// O-04: model correspondence
// ---------------------------------------------------------------------

/// ADR-013 O-04: the checked-node-id -> domain-declaration correspondence
/// the S3 checker records as it processes a package.
/// [`FslCheckedGraph::resolve_declaration`](super::FslCheckedGraph::resolve_declaration)
/// (FR-088-AC-2) reads it and nothing else: no consumer re-derives a
/// `NodeKey`'s `DeclarationKey` by searching source or a collection whose
/// order no declaration defines (R-05).
///
/// One-to-one in both directions (FR-303, ADR-016 §2): a node has at most
/// one declaration and a declaration at most one node.
#[derive(Clone, Default, Eq, PartialEq)]
pub struct ModelCorrespondence {
    entries: BTreeMap<NodeKey, DeclarationKey>,
    nodes: BTreeMap<DeclarationKey, NodeKey>,
}

impl DebugWith for ModelCorrespondence {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("ModelCorrespondence")
            .field("entries", &NodeMap(self.entries.iter(), table))
            .field(
                "nodes",
                &self
                    .nodes
                    .iter()
                    .map(|(declaration, node)| (declaration, NodeKeyDebug(node, table)))
                    .collect::<BTreeMap<_, _>>(),
            )
            .finish()
    }
}

impl std::fmt::Debug for ModelCorrespondence {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// A second, different correspondence entry for a node or a declaration
/// already recorded (FR-303): the recorded pair and the offered pair. The
/// correspondence keeps the recorded pair. Boxed where it is returned: it
/// names two `DeclarationKey`s.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum CorrespondenceConflict {
    /// `(node, offered)` offered while `(node, recorded)` is recorded.
    NodeRebound {
        /// The node both pairs name.
        node: NodeKey,
        /// The declaration already recorded for `node`.
        recorded: DeclarationKey,
        /// The different declaration offered for `node`.
        offered: DeclarationKey,
    },
    /// `(offered, declaration)` offered while `(recorded, declaration)` is
    /// recorded.
    DeclarationRebound {
        /// The declaration both pairs name.
        declaration: DeclarationKey,
        /// The node already recorded for `declaration`.
        recorded: NodeKey,
        /// The different node offered for `declaration`.
        offered: NodeKey,
    },
}

impl ModelCorrespondence {
    /// Record one checked node's own domain declaration. The S3 checker is
    /// the only writer (ADR-013 O-04), so this is `pub(super)`: only
    /// `check` and its lowering record an entry. Recording a pair already
    /// present changes nothing; a pair that would give `node` a second
    /// declaration, or `declaration` a second node, is refused and leaves
    /// the correspondence unchanged (FR-303).
    pub(super) fn record(
        &mut self,
        node: NodeKey,
        declaration: DeclarationKey,
    ) -> Result<(), Box<CorrespondenceConflict>> {
        if let Some(recorded) = self.entries.get(&node) {
            if *recorded == declaration {
                return Ok(());
            }
            return Err(Box::new(CorrespondenceConflict::NodeRebound {
                node,
                recorded: recorded.clone(),
                offered: declaration,
            }));
        }
        if let Some(recorded) = self.nodes.get(&declaration) {
            return Err(Box::new(CorrespondenceConflict::DeclarationRebound {
                declaration,
                recorded: recorded.clone(),
                offered: node,
            }));
        }
        self.nodes.insert(declaration.clone(), node.clone());
        self.entries.insert(node, declaration);
        Ok(())
    }

    /// `node`'s `DeclarationKey`, read only from this recorded
    /// correspondence -- absent if `node` was never recorded, and never
    /// re-derived by another means (R-05).
    pub fn resolve(&self, node: NodeKey) -> Option<&DeclarationKey> {
        self.entries.get(&node)
    }
}

// ---------------------------------------------------------------------
// O-11: qualified names
// ---------------------------------------------------------------------
//
// ADR-013 O-11 already has one canonical implementation in this workspace:
// `fsl_eval::value::QualifiedName` (layer 5, ADR-011),
// which predates FR-088 (it is the layer-6 `replay`/`CheckedPackage::call`
// function-selection key, FR-062/FR-065). This module does not define a
// second `QualifiedName` type: FR-068-AC-3 forbids `check` (layer 3) from
// importing `value::expression` (layer 5) at all, so a `check`-owned type
// could never be the same type as that one, and a same-named but distinct
// type here would only invite the two to be confused. `Identifier`
// (`filament_exact::Identifier`, imported above) is this module's own
// name-*segment* use -- a single component, never a declared name sequence
// claiming the O-11 name itself; PR #300 review round 2 (HIGH-1) removed the
// one caller that used to build a `&[Identifier]` name sequence from it
// (`mint_type_declaration_identity`), so today `Identifier` names only a
// `SumVariant`'s own single declared case. `filament_exact` is the kernel K
// layer itself, so this is not a `value` import at all, and FR-068-AC-6's
// tier bound on `check`'s `value` imports does not apply to it.
//
// PR #300 review finding 2: the checker's own name -> node id resolution
// function already exists and is exercised in production --
// `FslCheckedGraph::function`/`function_identity`/`callable` (`check/mod.rs`),
// reached from outside `check` only through `CheckedPackage::call`'s
// (`fsl_package::CheckedPackage`, via `CheckedPackageEvaluation`)
// `QualifiedName` lookup (the
// one O-11/R-06 lookup this crate builds outside `replay`'s own E9
// exception). TC-251 and TC-257 (`tests/it/name_resolution_confinement.rs`,
// `tests/it/clause_kind_canonical.rs`) are the whole-crate scans that verify
// that confinement and this module's own single-canonical-enum claim.

// ---------------------------------------------------------------------
// O-14/C-26: checked type descriptors and the kernel `ValueType` conversion
// ---------------------------------------------------------------------

/// A `scalar_type` checked node's own declared shape (ADR-013 O-14).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScalarShape {
    /// `Boolean`.
    Boolean,
    /// The unbounded mathematical `Integer`.
    Integer,
    /// A `Rational[..]` domain.
    Rational(RationalDomain),
    /// A `Decimal[..]` domain.
    Decimal(DecimalType),
    /// `Float32`/`Float64`.
    Float(FloatType),
    /// A quantity in exactly this unit.
    Quantity(UnitId),
    /// A `Text[..]` domain.
    Text(TextType),
}

/// One declared member of a sum-type checked node: its own name, which
/// [`crate::value::enumeration::mint_variant_id`] combines with the
/// declaring sum's node id to compute the member's `VariantId` (ADR-013 O-14
/// "Sum types", QC-15).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SumVariant {
    name: Identifier,
}

impl SumVariant {
    /// Declare a sum variant by its own name.
    pub(super) fn new(name: Identifier) -> Self {
        Self { name }
    }

    /// This variant's own declared name.
    pub fn name(&self) -> &str {
        self.name.as_str()
    }
}

/// [`CheckedTypeNode::Sum`]'s own declared variants (PR #300 review finding
/// 6), plus whether the declaration selects `ordered enum` semantics
/// (ADR-013 O-14/OQ-D). Private fields: the only way to build one is
/// [`Self::new`], which refuses two variants sharing one declared name
/// rather than silently admitting both (a duplicate would make two different
/// `VariantId`s answer to the same case name, or -- worse -- collapse under
/// some future name-keyed lookup; O-06 member identity is declared,
/// `(declaring node id, name)`, so a name collision within one declaring sum
/// is exactly the case that identity rule cannot resolve), and, when
/// `ordered` is `false`, refuses a declared order that is not already sorted
/// by name -- the same invariant `value::enumeration::AdmittedEnumDeclaration::admit`
/// enforces over the same FR-141 canonical-member-list rule (declaration
/// order for an ordered enum, case-identifier byte order otherwise).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SumVariants {
    ordered: bool,
    variants: Vec<SumVariant>,
}

/// [`SumVariants::new`]'s refusal.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum InvalidSumVariants {
    /// Two variants declared the same name.
    #[error("duplicate sum variant name: {0}")]
    Duplicate(String),
    /// An unordered sum's declared variants are not sorted by name (ADR-013
    /// O-14/OQ-D: the FR-141 canonical member list of an unordered
    /// declaration is case-identifier byte order).
    #[error("unordered sum variants are not sorted by name")]
    Unsorted,
}

impl SumVariants {
    /// Admit `variants` as one sum's declared members, refusing a duplicate
    /// declared name and, for `ordered: false`, a declared order that is not
    /// already sorted by name (ADR-013 O-14/OQ-D).
    pub fn new(variants: Vec<SumVariant>, ordered: bool) -> Result<Self, InvalidSumVariants> {
        let mut seen = BTreeSet::new();
        for variant in &variants {
            if !seen.insert(variant.name()) {
                return Err(InvalidSumVariants::Duplicate(variant.name().to_owned()));
            }
        }
        if !ordered && !variants.is_sorted_by(|a, b| a.name() <= b.name()) {
            return Err(InvalidSumVariants::Unsorted);
        }
        Ok(Self { ordered, variants })
    }

    /// The declared variants, in FR-141 canonical order (declaration order
    /// when [`Self::is_ordered`], case-identifier byte order otherwise --
    /// [`Self::new`] already refused an unordered declaration whose variants
    /// arrived in any other order).
    pub fn iter(&self) -> impl Iterator<Item = &SumVariant> {
        self.variants.iter()
    }

    /// Whether this sum selects `ordered enum` semantics.
    pub fn is_ordered(&self) -> bool {
        self.ordered
    }

    /// The declared variant count.
    pub fn len(&self) -> usize {
        self.variants.len()
    }

    /// Whether this sum declares no variant (never a real sum in practice,
    /// but not this type's own concern to refuse).
    pub fn is_empty(&self) -> bool {
        self.variants.is_empty()
    }
}

/// Which composite a [`CheckedTypeNode::Composite`] declaration is, read from
/// the admitted declaration's shape.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompositeForm {
    /// A record: named fields.
    Record,
    /// A tuple: positions.
    Tuple,
    /// A union: members.
    Union,
}

impl From<&CompositeShape> for CompositeForm {
    fn from(shape: &CompositeShape) -> Self {
        match shape {
            CompositeShape::Record(_) => Self::Record,
            CompositeShape::Tuple(_) => Self::Tuple,
            CompositeShape::Union(_) => Self::Union,
        }
    }
}

/// ADR-013 O-14: a package type declaration, identified by its checked node
/// id -- one checked graph node per `scalar_type`, `composite_type`,
/// `bounded_domain` or sum form. A record, tuple or union is found by that
/// node id (FR-143-AC-6), and [`Self::Composite`] also carries the
/// declaration's kernel key -- the `TypeEnvironment` handle
/// (`composite.key()`) that `ValueType::Composite`, the type of a field of
/// the declaration's type and a replayed composite value all carry, and
/// that differs from the node id -- and its [`CompositeForm`].
#[derive(Clone, Eq, PartialEq)]
pub enum CheckedTypeNode {
    /// A `scalar_type` node.
    Scalar {
        /// This declaration's own checked node id.
        node: NodeKey,
        /// The declared scalar shape.
        shape: ScalarShape,
    },
    /// A `composite_type` node: a record, a tuple or a union.
    Composite {
        /// This declaration's own checked node id.
        node: NodeKey,
        /// The declaration's kernel key: its `TypeEnvironment` handle, the
        /// key `ValueType::Composite` of it carries.
        declaration: NodeKey,
        /// Which composite the declaration is.
        form: CompositeForm,
    },
    /// A `bounded_domain` node: a declared bounded integer domain.
    BoundedDomain {
        /// This declaration's own checked node id.
        node: NodeKey,
        /// The declared `Int[lo, hi]` bound.
        bound: IntegerInterval,
    },
    /// The sum-type checked node form (ADR-013 O-14 "Sum types"): its own
    /// node id, plus its declared variants as O-06 members.
    Sum {
        /// This declaration's own checked node id.
        node: NodeKey,
        /// The declared variants, in source order (their `VariantId`s are
        /// position-independent regardless, ADR-013 O-14/QC-15).
        variants: SumVariants,
    },
}

impl DebugWith for CheckedTypeNode {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Scalar { node, shape } => f
                .debug_struct("Scalar")
                .field("node", &NodeKeyDebug(node, table))
                .field("shape", shape)
                .finish(),
            Self::Composite {
                node,
                declaration,
                form,
            } => f
                .debug_struct("Composite")
                .field("node", &NodeKeyDebug(node, table))
                .field("declaration", &NodeKeyDebug(declaration, table))
                .field("form", form)
                .finish(),
            Self::BoundedDomain { node, bound } => f
                .debug_struct("BoundedDomain")
                .field("node", &NodeKeyDebug(node, table))
                .field("bound", bound)
                .finish(),
            Self::Sum { node, variants } => f
                .debug_struct("Sum")
                .field("node", &NodeKeyDebug(node, table))
                .field("variants", variants)
                .finish(),
        }
    }
}

impl std::fmt::Debug for CheckedTypeNode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl CheckedTypeNode {
    /// This declaration's own checked node id, whichever form it is.
    pub fn node(&self) -> NodeKey {
        match self {
            Self::Scalar { node, .. }
            | Self::Composite { node, .. }
            | Self::BoundedDomain { node, .. }
            | Self::Sum { node, .. } => node.clone(),
        }
    }
}

/// ADR-013 C-26: the total conversion, checked type node -> kernel
/// `ValueType`, over every checked type-node form with no `_` arm
/// (FR-088-AC-9): a checked type-node form added without a corresponding
/// arm here fails to compile -- enforced at compile time, not only by
/// convention, by PR #300 review finding 11's `#[deny]` below. For the sum
/// form, the source node's own id is never re-minted (it simply is not read
/// into the kernel shape at all, so there is nothing here that could
/// re-mint it), and each variant's `VariantId` is computed by
/// [`crate::value::enumeration::mint_variant_id`] from the declaring sum and
/// that variant's own name (OQ-F ruling), never from its position in
/// `variants` (FR-088-AC-10). The kernel `EnumShape` additionally carries
/// each variant's canonical rank (ADR-013 O-14/OQ-D): `variants` is already
/// in FR-141 canonical order ([`SumVariants::new`] refused any other order
/// for an unordered sum), so the rank is exactly each variant's index here.
// PR #300 review finding 11: a checked-in `deny`, not only ADR-011 §5's
// documented convention -- adding a `CheckedTypeNode` form without a
// matching arm below now fails `cargo clippy` (and `-D warnings` promotes
// that to a build failure), not only a human reviewer's attention.
#[deny(clippy::wildcard_enum_match_arm)]
pub fn to_kernel_value_type(type_node: &CheckedTypeNode) -> ValueType {
    match type_node {
        CheckedTypeNode::Scalar { shape, .. } => match shape {
            ScalarShape::Boolean => ValueType::Boolean,
            ScalarShape::Integer => ValueType::Integer,
            ScalarShape::Rational(domain) => ValueType::Rational(domain.clone()),
            ScalarShape::Decimal(decimal) => ValueType::Decimal(decimal.clone()),
            ScalarShape::Float(float) => ValueType::Float(*float),
            ScalarShape::Quantity(unit) => ValueType::Quantity(unit.clone()),
            ScalarShape::Text(text) => ValueType::Text(*text),
        },
        CheckedTypeNode::Composite { declaration, .. } => ValueType::Composite(declaration.clone()),
        CheckedTypeNode::BoundedDomain { bound, .. } => ValueType::Int(bound.clone()),
        CheckedTypeNode::Sum { node, variants } => ValueType::Enum(EnumShape::new(
            variants.is_ordered(),
            variants.iter().map(|variant| {
                mint_variant_id(node.clone(), variant.name())
                    .expect("an admitted sum variant has a nonempty name")
            }),
        )),
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use filament_exact::{Integer, Origin, Value};
    use ix_trace_rs::trace;

    use super::*;
    use crate::check::family::{OccurrenceMap, OccurrenceRole};

    fn node_key(fill: u8) -> NodeKey {
        NodeKey::new(
            "test-package".to_owned(),
            vec![filament_exact::PathSegment::Text(format!("node-{fill}"))],
            0,
        )
        .expect("a nonempty structural fixture key")
    }

    fn identifier(name: &str) -> Identifier {
        Identifier::new(name).unwrap()
    }

    // -- O-04: model correspondence (FR-303) -----------------------------

    fn declaration(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "acme/orders".to_owned(),
            node: node.to_owned(),
        }
    }

    /// TC-796 step 1 (FR-303-AC-1): `(n, d1)` then `(n, d2)` refuses
    /// naming `n`, `d1` and `d2`, and `n` still resolves to `d1`.
    #[trace("TC-796", "FR-303-AC-1")]
    #[test]
    fn a_second_declaration_for_a_node_is_refused() {
        let (n, d1, d2) = (node_key(1), declaration("d1"), declaration("d2"));
        let mut correspondence = ModelCorrespondence::default();
        assert_eq!(correspondence.record(n.clone(), d1.clone()), Ok(()));
        assert_eq!(
            correspondence.record(n.clone(), d2.clone()),
            Err(Box::new(CorrespondenceConflict::NodeRebound {
                node: n.clone(),
                recorded: d1.clone(),
                offered: d2,
            }))
        );
        assert_eq!(correspondence.resolve(n), Some(&d1));
    }

    /// TC-796 step 2 (FR-303-AC-2): `(n1, d)` then `(n2, d)` refuses
    /// naming `n1`, `n2` and `d`, and `n2` resolves to no declaration.
    #[trace("TC-796", "FR-303-AC-2")]
    #[test]
    fn a_second_node_for_a_declaration_is_refused() {
        let (n1, n2, d) = (node_key(1), node_key(2), declaration("d"));
        let mut correspondence = ModelCorrespondence::default();
        assert_eq!(correspondence.record(n1.clone(), d.clone()), Ok(()));
        let conflict = correspondence.record(n2.clone(), d.clone());
        assert_eq!(
            conflict,
            Err(Box::new(CorrespondenceConflict::DeclarationRebound {
                declaration: d.clone(),
                recorded: n1.clone(),
                offered: n2.clone(),
            }))
        );
        // The S3 fault this conflict becomes, through the same mapping as
        // `NodeRebound` (lowering's `model_node`).
        let Err(conflict) = conflict else {
            panic!("the second record refuses");
        };
        let cause = crate::check::refusal::CheckCause::InternalFault(Box::new(
            crate::check::refusal::KeyFault::CorrespondenceConflict(conflict),
        ));
        assert_eq!(
            cause.code(),
            fsl_foundation::diagnostic::Code::RuntimeInvariant
        );
        assert_eq!(cause.cause(), Some("established-invariant-broken"));
        assert_eq!(correspondence.resolve(n2), None);
        assert_eq!(correspondence.resolve(n1), Some(&d));
    }

    /// TC-796 step 3 (FR-303-AC-3): recording `(n, d)` twice succeeds and
    /// leaves one entry for `n`: the correspondence equals one with the pair
    /// recorded once.
    #[trace("TC-796", "FR-303-AC-3")]
    #[test]
    fn recording_the_same_pair_twice_keeps_one_entry() {
        let (n, d) = (node_key(1), declaration("d"));
        let mut once = ModelCorrespondence::default();
        assert_eq!(once.record(n.clone(), d.clone()), Ok(()));
        let mut twice = once.clone();
        assert_eq!(twice.record(n.clone(), d.clone()), Ok(()));
        assert_eq!(twice, once);
        assert_eq!(twice.resolve(n), Some(&d));
    }

    // -- O-10: clause kind ------------------------------------------------

    /// TC-250 (FR-088-AC-4): the per-variant `node_tag`/`semantic_form` and
    /// wire-operation-identity spellings match a fixed table (written
    /// independently of [`CheckedClauseKind::wire_operation_identity`] and
    /// [`CheckedClauseKind::node_tag_and_semantic_form`] themselves), for
    /// every one of the four non-state-clause variants each of which is
    /// already unique on its own.
    #[trace("TC-250", "FR-088-AC-4")]
    #[test]
    fn wire_mapping_matches_fixed_table_for_the_non_state_clause_variants() {
        let expected = [
            (
                CheckedClauseKind::Claim,
                ("claim", None),
                "filament.op.claim.clause",
            ),
            (
                CheckedClauseKind::Temporal,
                ("temporal", None),
                "filament.op.temporal.clause",
            ),
            (
                CheckedClauseKind::Protocol,
                ("protocol", None),
                "filament.op.protocol.control",
            ),
            (
                CheckedClauseKind::StateTransition,
                ("state", Some("transition")),
                "filament.op.state.transition",
            ),
        ];
        for (kind, pair, wire) in expected {
            assert_eq!(kind.node_tag_and_semantic_form(), pair, "{kind:?}");
            assert_eq!(kind.wire_operation_identity(), wire, "{kind:?}");
            assert_eq!(kind.kind_member(), None, "{kind:?}");
            assert_eq!(CheckedClauseKind::from_triple(pair, wire, None), Some(kind));
        }
    }

    /// TC-462 step 4 (FR-105-AC-5): the mapping is total and injective over
    /// all seven variants of the full (node pair, wire operation identity,
    /// `clause` member) triple -- the three state-clause variants share a
    /// node pair and an operation identity, so only the triple as a whole is
    /// injective; each variant gives exactly one triple, no two variants
    /// share one, every triple decodes back to its variant, `(("state",
    /// Some("frame")), _, _)` decodes to no variant, and `StateTransition`
    /// gives `(("state", Some("transition")), "filament.op.state.transition",
    /// None)`.
    #[trace("TC-462", "FR-105-AC-5")]
    #[trace("TC-250", "FR-088-AC-4")]
    #[test]
    fn triple_mapping_is_total_and_injective_over_all_seven_variants() {
        let expected = [
            (
                CheckedClauseKind::Invariant,
                ("state", Some("state_clause")),
                "filament.op.state.clause",
                Some("invariant"),
            ),
            (
                CheckedClauseKind::Precondition,
                ("state", Some("state_clause")),
                "filament.op.state.clause",
                Some("precondition"),
            ),
            (
                CheckedClauseKind::Postcondition,
                ("state", Some("state_clause")),
                "filament.op.state.clause",
                Some("postcondition"),
            ),
        ];
        for (kind, pair, wire, member) in expected {
            assert_eq!(kind.node_tag_and_semantic_form(), pair, "{kind:?}");
            assert_eq!(kind.wire_operation_identity(), wire, "{kind:?}");
            assert_eq!(kind.kind_member(), member, "{kind:?}");
            assert_eq!(
                CheckedClauseKind::from_triple(pair, wire, member),
                Some(kind)
            );
        }

        type Triple<'a> = ((&'a str, Option<&'a str>), &'a str, Option<&'a str>);
        let triples: Vec<Triple<'_>> = CheckedClauseKind::all()
            .iter()
            .map(|kind| {
                (
                    kind.node_tag_and_semantic_form(),
                    kind.wire_operation_identity(),
                    kind.kind_member(),
                )
            })
            .collect();
        let mut sorted = triples.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(
            sorted.len(),
            triples.len(),
            "forward collision over the full triple: {triples:?}"
        );
        for kind in CheckedClauseKind::all() {
            let triple = (
                kind.node_tag_and_semantic_form(),
                kind.wire_operation_identity(),
                kind.kind_member(),
            );
            assert_eq!(
                CheckedClauseKind::from_triple(triple.0, triple.1, triple.2),
                Some(kind),
                "{kind:?} does not decode back from its own triple"
            );
        }

        // The pre-FR-105 spelling decodes to no variant: a frame node's
        // body holds no clause application.
        assert_eq!(
            CheckedClauseKind::from_triple(
                ("state", Some("frame")),
                "filament.op.state.clause",
                None
            ),
            None
        );
        assert_eq!(
            CheckedClauseKind::from_triple(
                ("state", Some("state_clause")),
                "filament.op.state.clause",
                None
            ),
            None,
            "a state_clause pair and operation with no clause member names no variant"
        );
        assert_eq!(
            CheckedClauseKind::from_triple(("not-a-real-node-tag", None), "not-a-real-wire", None),
            None
        );
    }

    // -- O-09 (clause half): clause identity and the occurrence key -------

    /// TC-249: two occurrences of a structurally identical clause (the same
    /// checked node id, since node ids are content-addressed) get distinct
    /// occurrence keys; a lookup keyed on (node id, occurrence key)
    /// distinguishes them where node id alone cannot, and neither
    /// occurrence's identity depends on the order the pair is iterated in.
    /// See `check::mod::tests::call_occurrences_of_the_same_callee_share_an_identity_and_disambiguate_by_occurrence_key`
    /// (PR #300 review finding 7) for the real-checker adverse case this
    /// unit test's own mechanics feed into: this crate has no `claim`/
    /// `temporal`/`protocol` clause syntax yet (FR-088-CON-1 scopes this
    /// requirement to the identity and occurrence-key mechanism only), so
    /// the closest *real*, checker-produced case of "one identity, two
    /// occurrences" is a repeated call to the same function -- both use the
    /// same real `OccurrenceMap` this test exercises directly.
    #[trace("TC-249", "FR-088-AC-3")]
    #[test]
    fn clause_occurrence_keys_disambiguate_structurally_identical_clauses() {
        let clause_node = node_key(9);
        let mut occurrences: OccurrenceMap<()> = OccurrenceMap::default();
        let first = occurrences.record(clause_node.clone(), OccurrenceRole::Claim, ());
        let second = occurrences.record(clause_node.clone(), OccurrenceRole::Claim, ());

        // Step 3: equal node ids (both occurrences of the one clause),
        // distinct occurrence keys.
        assert_eq!(first.role(), second.role());
        assert_ne!(first.ordinal(), second.ordinal());

        // Step 4: (node id, occurrence key) disambiguates what node id
        // alone cannot.
        let mut by_pair: BTreeMap<(NodeKey, Origin), &str> = BTreeMap::new();
        by_pair.insert((clause_node.clone(), first.clone()), "occurrence A");
        by_pair.insert((clause_node.clone(), second.clone()), "occurrence B");
        assert_eq!(
            by_pair.len(),
            2,
            "node id alone would have collapsed these to one entry"
        );

        // Step 5 (adverse, R-05): inserting the same two pairs in the
        // opposite order produces the identical map -- (node id, occurrence
        // key) is what determines identity/membership, not the order the
        // pairs happened to be built or read in.
        let mut inserted_in_reverse = BTreeMap::new();
        inserted_in_reverse.insert((clause_node.clone(), second), "occurrence B");
        inserted_in_reverse.insert((clause_node, first), "occurrence A");
        assert_eq!(by_pair, inserted_in_reverse);
    }

    // -- O-14/C-26: type descriptors and the kernel conversion -------------
    //
    // PR #300 review round 2 (HIGH-1): the former TC-258/TC-259 tests here
    // exercised `mint_type_declaration_identity`, a second, parallel type
    // identity nothing else in the checker read -- deleted along with the
    // minter itself (see this module's own doc). AC-7's package-scoping
    // claim and AC-6's "not an identity in its own right" claim are now
    // properties of `composite.key()`/`AdmittedEnumDeclaration::key()`, the
    // pre-existing identities `check` reuses unchanged (see
    // `crate::check::mod::tests` for the real-`check()` coverage of AC-7),
    // not of anything this module mints; TC-258's own coverage lives at
    // `value::expression::family`'s `QualifiedName` (that type's own
    // `#[trace("TC-258", ...)]` test), the O-11 type this ADR-013 note
    // itself names as canonical.

    /// `mint_variant_id` carries the declaration's structural key and the
    /// exact case name. Both fields are inspected independently, and either
    /// field changing must change the resulting identity.
    #[trace("TC-252", "FR-088-AC-10")]
    #[trace("TC-409", "FR-088-AC-11")]
    #[test]
    fn mint_variant_id_carries_declaration_and_case() {
        let sum = node_key(7);
        let variant_id = mint_variant_id(sum.clone(), "Active").unwrap();
        assert_eq!(variant_id.owner(), &sum);
        assert_eq!(variant_id.case(), "Active");
        // A different case or declaration is a different identity.
        assert_ne!(variant_id, mint_variant_id(sum, "Closed").unwrap());
        assert_ne!(variant_id, mint_variant_id(node_key(8), "Active").unwrap());
    }

    /// TC-252 (FR-088-AC-9): every non-sum checked type-node form converts
    /// to the matching kernel `ValueType`, with no panic.
    #[trace("TC-252", "FR-088-AC-9")]
    #[test]
    fn c26_converts_every_non_sum_form() {
        let scalar = CheckedTypeNode::Scalar {
            node: node_key(1),
            shape: ScalarShape::Boolean,
        };
        assert_eq!(to_kernel_value_type(&scalar), ValueType::Boolean);

        let composite = CheckedTypeNode::Composite {
            node: node_key(2),
            declaration: node_key(3),
            form: CompositeForm::Record,
        };
        assert_eq!(
            to_kernel_value_type(&composite),
            ValueType::Composite(node_key(3))
        );

        let bound = IntegerInterval::new(Integer::zero(), Integer::from(10_i64)).unwrap();
        let bounded = CheckedTypeNode::BoundedDomain {
            node: node_key(3),
            bound: bound.clone(),
        };
        assert_eq!(to_kernel_value_type(&bounded), ValueType::Int(bound));
    }

    /// TC-252 (FR-088-AC-10): the sum form's own node id is unaffected by
    /// conversion, each variant's `VariantId` is computed from the declaring
    /// sum and that variant's name -- not its position -- and the converted
    /// kernel shape carries no `NodeKey`. A sum value carries its
    /// `(VariantId, rank)` pair (ADR-013 O-14/OQ-D), never a bare index.
    ///
    /// Also TC-409 steps 2 and 5 (FR-088-AC-11): each variant's `VariantId`
    /// is the FR-141 member node key, its rank is its canonical-list
    /// position, and admission refuses a well-formed `VariantId` paired
    /// with the wrong rank.
    #[trace("TC-252", "FR-088-AC-10")]
    #[trace("TC-409", "FR-088-AC-11")]
    #[test]
    fn c26_sum_preserves_node_id_and_mints_name_derived_variant_ids() {
        let sum_node = node_key(4);
        let active = SumVariant::new(identifier("Active"));
        let closed = SumVariant::new(identifier("Closed"));
        let sum = CheckedTypeNode::Sum {
            node: sum_node.clone(),
            variants: SumVariants::new(vec![active.clone(), closed.clone()], false).unwrap(),
        };

        let converted = to_kernel_value_type(&sum);

        // The source node's own id is unchanged by conversion.
        assert_eq!(sum.node(), sum_node);

        let ValueType::Enum(shape) = &converted else {
            panic!("sum form must convert to ValueType::Enum: {converted:?}");
        };
        let active_id = mint_variant_id(sum_node.clone(), active.name()).unwrap();
        let closed_id = mint_variant_id(sum_node, closed.name()).unwrap();
        assert!(shape.contains(&active_id));
        assert!(shape.contains(&closed_id));

        // A sum value carries its (VariantId, rank) pair, at the rank the
        // (already case-sorted, unordered) shape assigns it -- never a bare
        // index of its own choosing.
        assert_eq!(shape.rank(&active_id), Some(0));
        assert_eq!(shape.rank(&closed_id), Some(1));
        assert!(
            converted.admits(&Value::Enum(filament_exact::EnumMember::new(
                active_id.clone(),
                0
            )))
        );
        assert!(!converted.admits(&Value::Enum(filament_exact::EnumMember::new(active_id, 1))));
    }

    /// ADR-013 O-14/OQ-D (mutation proof): identity (`VariantId`) never
    /// depends on declared order, but *rank* does, for an ordered sum --
    /// exactly the property `filament_exact::compare_keys`'s FR-144
    /// canonical-key ordering now relies on. An implementation that dropped
    /// `SumVariants`' `ordered` flag and always case-sorted (the bug this
    /// test catches) would give both declared orders the same rank for
    /// "Active", making this assertion fail.
    ///
    /// Also TC-409 step 3 (FR-088-AC-11): an ordered enum's ranks follow
    /// declaration order.
    #[trace("TC-252", "FR-088-AC-10")]
    #[trace("TC-409", "FR-088-AC-11")]
    #[test]
    fn c26_ordered_sum_rank_follows_declared_order_not_identity() {
        let sum_node = node_key(4);
        let active = SumVariant::new(identifier("Active"));
        let closed = SumVariant::new(identifier("Closed"));
        let declared = CheckedTypeNode::Sum {
            node: sum_node.clone(),
            variants: SumVariants::new(vec![active.clone(), closed.clone()], true).unwrap(),
        };
        let reversed = CheckedTypeNode::Sum {
            node: sum_node.clone(),
            variants: SumVariants::new(vec![closed, active], true).unwrap(),
        };

        let ValueType::Enum(ref declared_shape) = to_kernel_value_type(&declared) else {
            panic!("sum form must convert to ValueType::Enum");
        };
        let ValueType::Enum(ref reversed_shape) = to_kernel_value_type(&reversed) else {
            panic!("sum form must convert to ValueType::Enum");
        };

        let active_id = mint_variant_id(sum_node.clone(), "Active").unwrap();
        let closed_id = mint_variant_id(sum_node, "Closed").unwrap();

        // Identity never depends on declared order.
        assert!(declared_shape.contains(&active_id) && reversed_shape.contains(&active_id));
        assert!(declared_shape.contains(&closed_id) && reversed_shape.contains(&closed_id));

        // Rank does, for an ordered sum.
        assert_eq!(declared_shape.rank(&active_id), Some(0));
        assert_eq!(declared_shape.rank(&closed_id), Some(1));
        assert_eq!(reversed_shape.rank(&closed_id), Some(0));
        assert_eq!(reversed_shape.rank(&active_id), Some(1));
        assert_ne!(declared_shape, reversed_shape);
    }

    /// ADR-013 O-14/OQ-D: an unordered sum's declared variants must already
    /// be sorted by name -- the same invariant
    /// `value::enumeration::AdmittedEnumDeclaration::admit` enforces -- so a caller
    /// cannot silently mis-rank an unordered enum by declaring it out of
    /// order.
    ///
    /// Also TC-409 step 4 (FR-088-AC-11): an unordered enum's canonical
    /// order is case-identifier byte order, enforced here at construction.
    #[trace("TC-252", "FR-088-AC-10")]
    #[trace("TC-409", "FR-088-AC-11")]
    #[test]
    fn sum_variants_refuses_an_unsorted_unordered_declaration() {
        let closed = SumVariant::new(identifier("Closed"));
        let active = SumVariant::new(identifier("Active"));
        let refusal = SumVariants::new(vec![closed, active], false).unwrap_err();
        assert_eq!(refusal, InvalidSumVariants::Unsorted);
    }

    /// TC-409 step 6 (FR-088-AC-11): two declarations that differ only in
    /// identity (here, two distinct declaration `NodeKey`s standing in for
    /// a rename) mint different `VariantId`s for the same case
    /// name, at the same rank, under the same declared order. This tests
    /// what FR-141's member identity `(declaration node, case)`
    /// guarantees -- unlike TC-409's own procedure
    /// text, which frames step 6 as a package *version* bump; SR-511
    /// FND-007 found that framing unsupported by FSpec (a version bump only
    /// changes the key through `owner`, not directly), so this test uses a
    /// declaration-identity change instead, which is what FR-141 actually
    /// keys on.
    #[trace("TC-409", "FR-088-AC-11")]
    #[test]
    fn c26_declaration_identity_change_mints_new_variant_ids_at_the_same_ranks() {
        let original_node = node_key(4);
        let renamed_node = node_key(5);
        assert_ne!(original_node, renamed_node);

        let variants = || {
            SumVariants::new(
                vec![
                    SumVariant::new(identifier("Active")),
                    SumVariant::new(identifier("Closed")),
                ],
                true,
            )
            .unwrap()
        };
        let original = CheckedTypeNode::Sum {
            node: original_node.clone(),
            variants: variants(),
        };
        let renamed = CheckedTypeNode::Sum {
            node: renamed_node.clone(),
            variants: variants(),
        };
        let ValueType::Enum(ref original_shape) = to_kernel_value_type(&original) else {
            panic!("sum form must convert to ValueType::Enum");
        };
        let ValueType::Enum(ref renamed_shape) = to_kernel_value_type(&renamed) else {
            panic!("sum form must convert to ValueType::Enum");
        };

        let original_active = mint_variant_id(original_node.clone(), "Active").unwrap();
        let renamed_active = mint_variant_id(renamed_node.clone(), "Active").unwrap();
        let original_closed = mint_variant_id(original_node, "Closed").unwrap();
        let renamed_closed = mint_variant_id(renamed_node, "Closed").unwrap();

        // Every VariantId changes with the declaration's own identity.
        assert_ne!(original_active, renamed_active);
        assert_ne!(original_closed, renamed_closed);

        // Ranks and canonical order do not: both shapes still rank "Active"
        // 0 and "Closed" 1, the same declared order in both.
        assert_eq!(original_shape.rank(&original_active), Some(0));
        assert_eq!(original_shape.rank(&original_closed), Some(1));
        assert_eq!(renamed_shape.rank(&renamed_active), Some(0));
        assert_eq!(renamed_shape.rank(&renamed_closed), Some(1));
    }

    /// PR #300 review finding 6: two variants sharing one declared name
    /// refuse at construction rather than silently collapsing.
    #[trace("TC-252", "FR-088-AC-10")]
    #[test]
    fn sum_variants_refuses_a_duplicate_declared_name() {
        let first = SumVariant::new(identifier("Active"));
        let duplicate = SumVariant::new(identifier("Active"));
        let refusal = SumVariants::new(vec![first, duplicate], false).unwrap_err();
        assert_eq!(refusal, InvalidSumVariants::Duplicate("Active".to_owned()));
    }
}
