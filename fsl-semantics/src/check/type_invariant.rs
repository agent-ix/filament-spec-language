// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-366: the invariant clauses a domain package attaches to its types,
//! parsed by the caller and checked here.
//!
//! Intake keeps each type-level clause's text. The compile driver parses the
//! text of each clause classified `Invariant` with the unit clause production
//! and hands the [`Expression`] to the assembler through
//! [`SelectedModel::type_invariants`], so this layer takes no dependency on
//! S1. The assembler resolves each clause's owner into a
//! [`TypeInvariantDeclaration`]; S3 checks it as a Boolean invariant whose
//! `self` is a value of the owner. A checked invariant adds no declaration,
//! claim or requirement record: the graph keeps its checked body for
//! evaluation per value ([`CheckedTypeInvariant`]).
//!
//! [`Expression`]: fsl_forms::Expression
//! [`SelectedModel::type_invariants`]: crate::model::intake::SelectedModel::type_invariants

use crate::check::Edge;
use filament_exact::{EffectiveId, NodeKey, ValueType};
use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug};
use filament_semantic_value::temporal::StateClauseKind;
use ix_trace_rs::implements;

use super::refusal::{CheckCause, SemanticCheckRefusal};
use super::state_clause::ClauseView;
use crate::model::domain_package::ParsedTypeInvariant;
use crate::model::refusal::MemberPath;
use filament_checked::key::DeclarationKey;
use filament_checked::CheckedBody;
use filament_checked::CheckedNode;

/// The type whose values an invariant ranges over, as a value shows it: a
/// record or event value shows the declaration node of its most-specific
/// type, an object its effective identity.
#[derive(Clone, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum TypeSlot {
    /// A record value type or an event type, by its composite declaration.
    Composite(NodeKey),
    /// An object type, a state machine or a process, by its effective
    /// identity.
    Object(EffectiveId),
}

impl DebugWith for TypeSlot {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Composite(value0) => f
                .debug_tuple("Composite")
                .field(&NodeKeyDebug(value0, table))
                .finish(),
            Self::Object(value0) => f.debug_tuple("Object").field(&value0).finish(),
        }
    }
}

impl std::fmt::Debug for TypeSlot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// A [`ParsedTypeInvariant`] with its owner resolved by the assembler.
#[derive(Clone, Debug)]
pub struct TypeInvariantDeclaration {
    /// The clause as the driver parsed it.
    pub invariant: ParsedTypeInvariant,
    /// The type of `self`: a composite of the owner for a record value type
    /// or an event type, a reference to the owner otherwise.
    pub self_type: ValueType,
    /// The owner's effective identity.
    pub context: EffectiveId,
    /// Every type the clause is an effective invariant of: its owner and
    /// each descendant of the owner that does not make it a guard.
    pub applies_to: Vec<TypeSlot>,
    /// Whether the shared checked-package carrier holds this clause: a clause
    /// of a persistence interface is not one of its eligible owners.
    pub carried: bool,
    /// The program span of the model selection that carries the clause: the
    /// only region of the unit its occurrences can honestly be located at.
    pub span: fsl_foundation::Span,
}

impl TypeInvariantDeclaration {
    /// What the family check reads: an invariant with no profile selected.
    pub(crate) fn view(&self) -> ClauseView<'_> {
        ClauseView {
            source_owner: None,
            kind: StateClauseKind::Invariant,
            complete_value: false,
            context: Some(self.context.clone()),
            receiver: Some(("self", self.self_type.clone())),
            operation: None,
            authored_operation: None,
            context_population: None,
            frame_population: None,
            binders: &[],
            presence_places: &[],
            body: &self.invariant.expression,
        }
    }

    /// A refusal of this clause's checking, located at
    /// `TypeDefinition.clauses[k]` of its owner.
    pub(crate) fn refusal(&self, refusal: SemanticCheckRefusal) -> SemanticCheckRefusal {
        SemanticCheckRefusal {
            location: refusal.location,
            cause: Box::new(CheckCause::TypeInvariant(Edge::new(TypeInvariantRefusal {
                clause: self.invariant.clause.clone(),
                position: self.invariant.position,
                cause: *refusal.cause,
            }))),
        }
    }

    /// The clause's original identity within its owner's selected document:
    /// its `clauseId`, the member name its declaration identity ends in
    /// (intake rejects any other `clauseId`). `None` for a key that is not a
    /// member of its owner.
    pub(crate) fn clause_id(&self) -> Option<&str> {
        crate::model::intake::member_identity_name(
            &self.invariant.owner.node,
            &self.invariant.clause.node,
        )
    }
}

/// A refusal of a type invariant's checking: the clause it is about and the
/// refusal itself (FR-366 "Parse and check").
pub struct TypeInvariantRefusal {
    /// The clause's declaration key.
    pub clause: DeclarationKey,
    /// The clause's position among its owner's clauses, the `k` of
    /// `TypeDefinition.clauses[k]`.
    pub position: usize,
    /// The checking refusal.
    pub cause: CheckCause,
}

impl TypeInvariantRefusal {
    /// `TypeDefinition.clauses[k]`.
    #[must_use]
    pub fn member(&self) -> MemberPath {
        MemberPath::type_definition()
            .name("clauses")
            .index(self.position)
    }
}

impl SemanticCheckRefusal {
    /// The type invariant a refusal is about, by its declaration key; `None`
    /// for a refusal located anywhere else.
    #[must_use]
    pub fn type_invariant_clause(&self) -> Option<&DeclarationKey> {
        match self.cause.as_ref() {
            CheckCause::TypeInvariant(refusal) => Some(&refusal.clause),
            _ => None,
        }
    }

    /// The member a refusal in a type invariant is located at,
    /// `TypeDefinition.clauses[k]`; `None` for a refusal located anywhere
    /// else.
    #[must_use]
    pub fn type_invariant_member(&self) -> Option<MemberPath> {
        match self.cause.as_ref() {
            CheckCause::TypeInvariant(refusal) => Some(refusal.member()),
            _ => None,
        }
    }

    /// The cause of a refusal in a type invariant, without the clause it is
    /// about.
    #[must_use]
    pub fn type_invariant_cause(&self) -> Option<&CheckCause> {
        match self.cause.as_ref() {
            CheckCause::TypeInvariant(refusal) => Some(&refusal.cause),
            _ => None,
        }
    }
}

/// One checked type invariant: its owner's clause, the types it is an
/// effective invariant of, and the checked Boolean body evaluation runs with
/// `self` bound to a value of the type.
pub struct CheckedTypeInvariant {
    pub(crate) clause: DeclarationKey,
    pub(crate) owner: DeclarationKey,
    pub(crate) applies_to: Vec<TypeSlot>,
    pub(crate) parameters: Vec<(String, ValueType)>,
    pub(crate) body: CheckedBody,
    pub(crate) slots: usize,
    /// The name each evaluation slot was bound under.
    pub(crate) slot_names: Vec<String>,
    /// The clause's original identity in its owner's selected document.
    pub(crate) clause_id: Option<String>,
    /// The graph nodes lowering gave the clause; `None` for a clause the
    /// shared carrier does not hold.
    pub(crate) lowered: Option<LoweredTypeInvariant>,
}

/// The graph nodes of one lowered type invariant: its original declaring
/// type, level-zero receiver, checked Boolean body and every effective type
/// it applies to (FSpec FR-832).
#[derive(Clone)]
pub struct LoweredTypeInvariant {
    pub(crate) owner: NodeKey,
    pub(crate) self_parameter: NodeKey,
    pub(crate) body: NodeKey,
    pub(crate) applies_to: Vec<NodeKey>,
}

impl LoweredTypeInvariant {
    /// The model node of the type that originally declares the clause.
    pub fn owner(&self) -> &NodeKey {
        &self.owner
    }

    /// The `self` parameter node, bound at lexical level zero.
    pub fn self_parameter(&self) -> &NodeKey {
        &self.self_parameter
    }

    /// The checked Boolean body's root node.
    pub fn body(&self) -> &NodeKey {
        &self.body
    }

    /// The model node of each type the clause is an effective invariant of.
    pub fn applies_to(&self) -> &[NodeKey] {
        &self.applies_to
    }
}

impl DebugWith for LoweredTypeInvariant {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("LoweredTypeInvariant")
            .field("owner", &NodeKeyDebug(&self.owner, table))
            .field("self_parameter", &NodeKeyDebug(&self.self_parameter, table))
            .field("body", &NodeKeyDebug(&self.body, table))
            .field("applies_to", &self.applies_to.len())
            .finish()
    }
}

filament_semantic_value::debug_with_struct!(CheckedTypeInvariant, "CheckedTypeInvariant" { clause: plain, owner: plain, applies_to: with, parameters: plain, body: plain, slots: plain, lowered: with });

impl CheckedTypeInvariant {
    /// Project evaluator values while retaining the FSL type and source
    /// records on the checked graph.
    #[implements("FR-400-AC-2")]
    pub fn evaluator_view(&self) -> filament_checked::model::type_invariant::CheckedTypeInvariant {
        use filament_checked::construct;
        use filament_checked::model::type_invariant::TypeSlot as EvaluatorTypeSlot;

        let applies_to = self
            .applies_to
            .iter()
            .map(|slot| match slot {
                TypeSlot::Composite(node) => EvaluatorTypeSlot::Composite(node.clone()),
                TypeSlot::Object(identity) => EvaluatorTypeSlot::Object(identity.clone()),
            })
            .collect();
        construct::checked_type_invariant(
            self.clause.clone(),
            self.owner.clone(),
            applies_to,
            self.parameters.clone(),
            self.body.clone(),
            self.slots,
        )
    }

    /// The clause's declaration key.
    pub fn clause(&self) -> &DeclarationKey {
        &self.clause
    }

    /// The type that owns the clause.
    pub fn owner(&self) -> &DeclarationKey {
        &self.owner
    }

    /// Whether the clause is an effective invariant of the type `slot`.
    pub fn applies_to(&self, slot: TypeSlot) -> bool {
        self.applies_to.contains(&slot)
    }

    /// `self` with its type: the one slot the body is checked over.
    pub fn parameters(&self) -> &[(String, ValueType)] {
        &self.parameters
    }

    /// The checked Boolean body.
    pub fn body(&self) -> CheckedNode<'_> {
        self.body.root()
    }

    /// The number of evaluation slots of the body.
    pub fn slots(&self) -> usize {
        self.slots
    }

    /// The clause's original identity in its owner's selected document.
    pub fn clause_id(&self) -> Option<&str> {
        self.clause_id.as_deref()
    }

    /// The graph nodes the clause was lowered to, when the shared carrier
    /// holds it.
    pub fn lowered(&self) -> Option<&LoweredTypeInvariant> {
        self.lowered.as_ref()
    }

    /// The effective types the clause applies to.
    pub fn applicable_types(&self) -> &[TypeSlot] {
        &self.applies_to
    }
}
