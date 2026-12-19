// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-013 O-06: checked member identity.
//!
//! [`Member`] mirrors the v2 `OperationMember` union exactly
//! (`node-identity-preimage.schema.json` `$defs.OperationMember`, resolved
//! from `agent-ix/filament-specification`'s `checked-package-v2` proposal,
//! which ADR-013 O-06 names as this type's serialized authority alongside
//! FSpec FR-322). `declaration` is a [`NodeKey`], unique across packages
//! (O-04); the kernel itself carries a member only as an opaque `MemberId`
//! digest (QC-15, `filament_exact::MemberId`) -- this structured type
//! is FSL's own, not the kernel's.
//!
//! No production caller constructs a [`Member`] yet: the layer-3 check stage
//! that resolves members (O-06's own "Owner" row) is `SourceCheckedGraph`, ADR-013
//! T-1, which is S-3's row. This type and its total wire mapping (its
//! `Serialize`, C-18) are S-2's to land regardless -- ADR-013 §7 gates S-2 on S-1 and the
//! FSpec tickets only, not on S-3 -- exactly as the kernel identity newtypes in
//! `filament-exact::identity` landed in S-1 ahead of the checker that will use
//! them, with tests as their only caller until then.

use crate::value::identity::NodeRef;
use filament_contract_model::ExecutionPoint;
use filament_exact::Identifier;
use filament_exact::NodeKey;
use filament_exact::{Bounds, Rational, Stop, StorageBox, StorageBudget};
use filament_semantic_value::bound::TemporalInterval;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug};
use filament_semantic_value::temporal::StateClauseKind;

/// Whether FSpec FR-402's slot decoder, which is contract-ir's, accepts
/// `name` as a slot parameter.
pub fn is_slot_parameter_name(name: &str) -> bool {
    filament_contract_model::is_slot_parameter_name(name)
}

/// The accepted `ClauseBinding.execution_point` (FSpec FR-322-AC-131) as the
/// IR's closed four-variant [`ExecutionPoint`], which the IR owns: this
/// wrapper adds only the `Hash` the IR type lacks, over the variant and its
/// anchor name, so a [`Member`] and a node body stay hashable. Equality and
/// the wire form are the IR type's own.
///
/// filament:canonical
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AcceptedPoint(ExecutionPoint);

impl AcceptedPoint {
    /// The accepted point `point`.
    pub fn new(point: ExecutionPoint) -> Self {
        Self(point)
    }

    /// The IR point.
    pub fn point(&self) -> &ExecutionPoint {
        &self.0
    }

    /// The point's variant and anchor name.
    pub fn view(&self) -> PointView<'_> {
        match &self.0 {
            ExecutionPoint::Initialization { name } => PointView::Initialization(name.as_str()),
            ExecutionPoint::Handler { name } => PointView::Handler(name.as_str()),
            ExecutionPoint::Pre { operation } => PointView::Pre(operation.as_str()),
            ExecutionPoint::Post { operation } => PointView::Post(operation.as_str()),
        }
    }

    /// The accepted point `view` names, or `None` when its name is no anchor
    /// name.
    pub fn from_view(view: PointView<'_>) -> Option<Self> {
        let name = |text: &str| {
            filament_contract_model::AnchorName::new(text)
                .ok()
                .map(filament_contract_model::ExecutionPointName::from)
        };
        Some(Self(match view {
            PointView::Initialization(text) => ExecutionPoint::Initialization { name: name(text)? },
            PointView::Handler(text) => ExecutionPoint::Handler { name: name(text)? },
            PointView::Pre(text) => ExecutionPoint::Pre {
                operation: name(text)?,
            },
            PointView::Post(text) => ExecutionPoint::Post {
                operation: name(text)?,
            },
        }))
    }
}

/// An [`AcceptedPoint`] as a reader of its variant and anchor name sees it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PointView<'a> {
    /// An initialization's name.
    Initialization(&'a str),
    /// A handler's name.
    Handler(&'a str),
    /// The operation a precondition point names.
    Pre(&'a str),
    /// The operation a postcondition point names.
    Post(&'a str),
}

impl std::hash::Hash for AcceptedPoint {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match &self.0 {
            ExecutionPoint::Initialization { name } => (0_u8, name.as_str()).hash(state),
            ExecutionPoint::Handler { name } => (1_u8, name.as_str()).hash(state),
            ExecutionPoint::Pre { operation } => (2_u8, operation.as_str()).hash(state),
            ExecutionPoint::Post { operation } => (3_u8, operation.as_str()).hash(state),
        }
    }
}

/// One closed checked-member identity (ADR-013 O-06).
///
/// Equality is `derive`d, which already gives ADR-013's own "declared"
/// equality rule -- "(declaring node id, identifier or declared position)"
/// -- directly: two `Member`s are equal only when they are the same variant
/// (the wire union's own `kind` discriminant) with equal fields, so a
/// `Field` and an `Operation` sharing a declaration and name are never
/// confused, matching the schema's own discriminated-union shape.
///
/// The original declaration key `{package, node}` of the type alias a
/// `type_argument` member's source wrote (FSpec FR-322 "Named type
/// arguments"): a printing label no check reads.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TypeArgumentAlias {
    /// The identity of the package that declares the alias.
    pub package: String,
    /// The alias declaration's key, `ix://<package>/<path>`.
    pub node: String,
}

/// filament:canonical
#[derive(Clone, Eq, Hash, PartialEq)]
pub enum Member {
    /// A Delivery identity's `index` or `message` component (FSpec FR-322).
    StepIdentityComponent {
        /// The component's reserved name.
        name: Identifier,
    },
    /// A composite type's named field.
    Field {
        /// The declaring composite type.
        declaration: NodeKey,
        /// The field's own identifier.
        name: Identifier,
        /// Source explicitness for a model-object projection. `None` for an
        /// ordinary record projection; `Some` is admitted by IR as its typed
        /// `CheckedFieldReadForm` member projection.
        explicit_deref: Option<bool>,
        /// The `bounded_domain`/`model_population` node of the population a
        /// field-edge reachability over this field walks, when the unit
        /// bounds that population (FR-380 "Field-edge reachability").
        /// Absent from the wire form, not `null`, when it is `None`.
        population: Option<NodeKey>,
    },
    /// A tuple's positional element.
    Position {
        /// The declaring tuple type.
        declaration: NodeKey,
        /// The zero-based position.
        position: u64,
    },
    /// A collection's element (position-independent).
    Element {
        /// The declaring collection type.
        declaration: NodeKey,
    },
    /// A relationship's named end.
    RelationshipEnd {
        /// The declaring relationship.
        declaration: NodeKey,
        /// The end's own identifier.
        name: Identifier,
        /// The model declaration node of the destination end's object type
        /// (FR-322): the type a navigation or reachability over this end
        /// arrives at.
        destination_type: NodeKey,
        /// The `bounded_domain`/`model_population` node of the population a
        /// reachability over this end walks, when the unit bounds that
        /// population (FR-365 "The population link", FR-380). Absent from
        /// the wire form, not `null`, when it is `None`.
        population: Option<NodeKey>,
    },
    /// A type's named operation.
    Operation {
        /// The declaring type.
        declaration: NodeKey,
        /// The operation's own identifier.
        name: Identifier,
    },
    /// A refinement's history field (FSpec FR-322 "Refinement row
    /// expressions"): `{kind: "history", declaration, name}`, with
    /// `declaration` the model declaration node of the history's concrete
    /// object type.
    History {
        /// The concrete object type the history is added to.
        declaration: NodeKey,
        /// The history field's name.
        name: Identifier,
    },
    /// A generic declaration's type argument (position-independent: a
    /// declaration has at most one type argument in this catalog).
    TypeArgument {
        /// The declaring generic type.
        declaration: NodeKey,
        /// The alias the source wrote for the argument, when it wrote one.
        alias: Option<TypeArgumentAlias>,
    },
    /// A semantic profile's operator, named directly rather than through a
    /// declaring node (the schema's own shape:
    /// `{"kind": "profile_operator", "operator": ...}`, no
    /// `declaration` member).
    ProfileOperator {
        /// The operator's own identifier, e.g. `"add"`.
        operator: Identifier,
    },
    /// A `filament.op.state.clause` application's own clause kind (FSpec
    /// STD-111, FR-341): the only difference between an invariant's,
    /// precondition's and postcondition's spellings. Like
    /// [`Self::ProfileOperator`], this variant carries no `declaration` --
    /// the schema's shape is `{"kind": "state_clause", "clause": ...}`.
    StateClause {
        /// Invariant, precondition or postcondition -- an invalid kind is
        /// unrepresentable, since [`StateClauseKind`] is itself a closed enum.
        clause: StateClauseKind,
        /// The accepted `ClauseBinding.execution_point` (FSpec FR-341,
        /// FR-322-AC-131), in the IR's closed four-variant shape; `None`
        /// only when the checked clause has no point. It is part of the
        /// member, so it enters the node's application preimage and key.
        execution_point: Option<AcceptedPoint>,
    },
    /// An interval-capable temporal operator's interval (FSpec FR-370):
    /// `{kind: "temporal_interval", interval}`, with `interval` `null` for
    /// an unbounded operator. Carries no `declaration`.
    TemporalInterval {
        /// The checked interval; `None` for an unbounded operator.
        interval: Option<TemporalInterval>,
    },
    /// A hybrid claim's timed-form interval (FSpec FR-370 timed form,
    /// FR-481 "Hybrid claims"): `{kind: "temporal_interval", interval:
    /// {lower, lower_end, upper, upper_end}}`. Boxed: two exact rationals
    /// would make every member as large.
    TimedInterval(Box<TimedMember>),
    /// One member of a clause's resolved fairness set (FSpec FR-370). The
    /// target is a closed union and each protocol target retains its emitted
    /// node identity rather than a display path.
    Fairness {
        /// `weak` or `strong`.
        kind: FairnessKind,
        /// `whole` or `each`.
        granularity: FairnessGranularity,
        /// The selected target.
        target: FairnessTarget,
    },
}

/// The closed FR-370 target union for checked temporal fairness members.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum FairnessTarget {
    /// A model operation.
    Operation {
        /// The declaring model type.
        declaration: NodeKey,
        /// The operation's name.
        name: Identifier,
    },
    /// A protocol's root thread.
    ProtocolRoot {
        /// The emitted protocol clause node.
        node: NodeRef,
    },
    /// A protocol attempt node.
    AttemptNode {
        /// The emitted attempt control node.
        node: NodeKey,
    },
    /// One branch of a parallel node.
    ParallelBranch {
        /// The emitted parallel control node.
        parallel: NodeKey,
        /// The branch label.
        branch: Identifier,
    },
    /// A compensation template.
    CompensationTemplate {
        /// The emitted compensation template node.
        node: NodeKey,
    },
    /// A hybrid mode transition.
    HybridTransition {
        /// The declaring hybrid mode.
        declaration: NodeKey,
        /// The transition's name.
        name: Identifier,
    },
}

impl DebugWith for Member {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::StepIdentityComponent { name } => f
                .debug_struct("StepIdentityComponent")
                .field("name", name)
                .finish(),
            Self::Field {
                declaration,
                name,
                explicit_deref,
                population,
            } => f
                .debug_struct("Field")
                .field("declaration", &NodeKeyDebug(declaration, table))
                .field("name", &name)
                .field("explicit_deref", &explicit_deref)
                .field(
                    "population",
                    &population.as_ref().map(|key| NodeKeyDebug(key, table)),
                )
                .finish(),
            Self::Position {
                declaration,
                position,
            } => f
                .debug_struct("Position")
                .field("declaration", &NodeKeyDebug(declaration, table))
                .field("position", &position)
                .finish(),
            Self::Element { declaration } => f
                .debug_struct("Element")
                .field("declaration", &NodeKeyDebug(declaration, table))
                .finish(),
            Self::RelationshipEnd {
                declaration,
                name,
                destination_type,
                population,
            } => f
                .debug_struct("RelationshipEnd")
                .field("declaration", &NodeKeyDebug(declaration, table))
                .field("name", &name)
                .field("destination_type", &NodeKeyDebug(destination_type, table))
                .field(
                    "population",
                    &population.as_ref().map(|key| NodeKeyDebug(key, table)),
                )
                .finish(),
            Self::Operation { declaration, name } => f
                .debug_struct("Operation")
                .field("declaration", &NodeKeyDebug(declaration, table))
                .field("name", &name)
                .finish(),
            Self::History { declaration, name } => f
                .debug_struct("History")
                .field("declaration", &NodeKeyDebug(declaration, table))
                .field("name", &name)
                .finish(),
            Self::TypeArgument { declaration, alias } => f
                .debug_struct("TypeArgument")
                .field("declaration", &NodeKeyDebug(declaration, table))
                .field("alias", alias)
                .finish(),
            Self::ProfileOperator { operator } => f
                .debug_struct("ProfileOperator")
                .field("operator", &operator)
                .finish(),
            Self::StateClause {
                clause,
                execution_point,
            } => f
                .debug_struct("StateClause")
                .field("clause", &clause)
                .field("execution_point", &execution_point)
                .finish(),
            Self::TemporalInterval { interval } => f
                .debug_struct("TemporalInterval")
                .field("interval", &interval)
                .finish(),
            Self::TimedInterval(value0) => f.debug_tuple("TimedInterval").field(&value0).finish(),
            Self::Fairness {
                kind,
                granularity,
                target,
            } => f
                .debug_struct("Fairness")
                .field("kind", &kind)
                .field("granularity", &granularity)
                .field("target", &target)
                .finish(),
        }
    }
}

impl std::fmt::Debug for Member {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// The bounds of a [`Member::TimedInterval`], exact rationals in seconds.
/// `upper` is `None`, with an open upper end, for `[q, *]`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct TimedMember {
    /// The lower bound, a shared retained payload.
    pub lower: StorageBox<Rational>,
    /// Whether the lower end is closed.
    pub lower_closed: bool,
    /// The upper bound; `None` for `*`.
    pub upper: Option<StorageBox<Rational>>,
    /// Whether the upper end is closed.
    pub upper_closed: bool,
}

impl TimedMember {
    /// The interval of `lower` and `upper`, each bound retained as one shared
    /// allocation under the caller's bounds and storage.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn new(
        lower: Rational,
        lower_closed: bool,
        upper: Option<Rational>,
        upper_closed: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self {
            lower: StorageBox::admitted(lower, bounds, storage)?,
            lower_closed,
            upper: upper
                .map(|upper| StorageBox::admitted(upper, bounds, storage))
                .transpose()?,
            upper_closed,
        })
    }
}

impl Member {
    /// The closed wire spelling of a state clause member's kind (FR-341):
    /// `invariant`, `constraint`, `precondition` or `postcondition`; `None`
    /// for any other member kind.
    pub fn state_clause_wire_kind(&self) -> Option<&'static str> {
        match self {
            Self::StateClause { clause, .. } => Some(match clause {
                StateClauseKind::Invariant => "invariant",
                StateClauseKind::Constraint => "constraint",
                StateClauseKind::Precondition => "precondition",
                StateClauseKind::Postcondition => "postcondition",
            }),
            _ => None,
        }
    }

    /// The declaring node this member names, or `None` for a member kind
    /// that names none.
    pub fn declaration(&self) -> Option<NodeKey> {
        match self {
            Self::Field { declaration, .. }
            | Self::Position { declaration, .. }
            | Self::Element { declaration }
            | Self::RelationshipEnd { declaration, .. }
            | Self::Operation { declaration, .. }
            | Self::History { declaration, .. }
            | Self::TypeArgument { declaration, .. } => Some(declaration.clone()),
            Self::Fairness { target, .. } => target.node().cloned(),
            Self::ProfileOperator { .. }
            | Self::StepIdentityComponent { .. }
            | Self::StateClause { .. }
            | Self::TemporalInterval { .. }
            | Self::TimedInterval(_) => None,
        }
    }

    /// The destination type node a relationship end names, when this member
    /// is one.
    pub fn destination_type(&self) -> Option<NodeKey> {
        match self {
            Self::RelationshipEnd {
                destination_type, ..
            } => Some(destination_type.clone()),
            _ => None,
        }
    }

    /// The population node this member links, when it links one.
    pub fn population(&self) -> Option<NodeKey> {
        match self {
            Self::RelationshipEnd { population, .. } | Self::Field { population, .. } => {
                population.clone()
            }
            Self::Position { .. }
            | Self::StepIdentityComponent { .. }
            | Self::Element { .. }
            | Self::Operation { .. }
            | Self::History { .. }
            | Self::TypeArgument { .. }
            | Self::ProfileOperator { .. }
            | Self::StateClause { .. }
            | Self::TemporalInterval { .. }
            | Self::TimedInterval(_)
            | Self::Fairness { .. } => None,
        }
    }
}

impl FairnessTarget {
    /// A target's primary exact node identity.
    pub fn node(&self) -> Option<&NodeKey> {
        match self {
            Self::Operation { declaration, .. } | Self::HybridTransition { declaration, .. } => {
                Some(declaration)
            }
            Self::ProtocolRoot { node } => node.admitted(),
            Self::AttemptNode { node } | Self::CompensationTemplate { node } => Some(node),
            Self::ParallelBranch { parallel, .. } => Some(parallel),
        }
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;

    fn node(fill: u8) -> NodeKey {
        crate::test_context::simple_key("test", &fill.to_string())
    }

    /// A field and an operation of one name on one declaration are unequal:
    /// they are different variants of the discriminated union -- not merely
    /// different `(declaration, name)` tuples.
    #[test]
    fn field_and_operation_of_the_same_name_are_unequal() {
        let field = Member::Field {
            declaration: node(7),
            name: crate::test_context::identifier("same"),
            explicit_deref: None,
            population: None,
        };
        let operation = Member::Operation {
            declaration: node(7),
            name: crate::test_context::identifier("same"),
        };
        assert_ne!(field, operation);
    }

    #[test]
    fn field_debug_reports_explicit_deref() {
        let field = Member::Field {
            declaration: node(7),
            name: crate::test_context::identifier("same"),
            explicit_deref: Some(true),
            population: None,
        };

        assert!(format!("{field:?}").contains("explicit_deref: Some(true)"));
    }
}
