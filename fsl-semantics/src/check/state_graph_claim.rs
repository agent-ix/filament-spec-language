// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-165: the `StateGraph` family's S3 check of one state-graph claim
//! (ADR-022 SG-1 to SG-4; ADR-012 §12.2 Check row; ADR-014 §5 A-3).
//!
//! The FR-091 assembler resolves a [`StateGraphClaimForm`]'s profile alias and
//! its `over` object type into a [`StateGraphDeclaration`].
//! [`StateGraphFamily::check`] then:
//!
//! - refuses, at the earliest offending span, a fairness constraint, a
//!   temporal operator in a predicate, and a predicate read of an operation
//!   anchor (`self`), a result or a pre-state, each
//!   `unsupported_construct`/`expression-form` (ADR-022 GM-3, GM-7);
//! - checks each predicate as a Boolean state clause over the `over`
//!   parameter, through the clause checker invariants use (FR-104), so a
//!   predicate that type-checks is exactly an invariant body that does;
//! - records the claim's form ([`StateGraphForm`]) beside its requirement
//!   record ([`StateGraphClaim::requirements`]).
//!
//! The checked claim is retained on the [`FslCheckedGraph`](super::FslCheckedGraph)
//! with its `claim` occurrence (FR-410): S4 writes it as one
//! `claim`/`state_graph` node (`lowering::state_graph`), and its requirement
//! record is keyed by that node.

use crate::check::Edge;
use std::collections::BTreeMap;

use filament_exact::{EffectiveId, NodeKey, ValueType};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_forms::{
    ExprNode, Expression, ExpressionBuilder, ExpressionForm, StateGraphClaimForm,
    StateGraphClaimKind, StateGraphPredicateForm,
};
use fsl_foundation::bound::DomainKind;
use fsl_foundation::diagnostic::{StageFailure, Staged};
use fsl_foundation::selection::AuthoredProfileSelection;
use fsl_foundation::Span;

use super::refusal::{CheckCause, PredicateRole, SemanticCheckRefusal, StateGraphCause};
use super::state_clause::{check_clause, ClauseDeclarations, ClauseView};
use crate::family::{CheckContext, CheckOutcome, ClaimExtent, FamilyContract, Requirements};
use crate::value::layer::HeaderLayer;
use filament_checked::model::capability::Capability;
use filament_checked::CheckedBody;
use filament_checked::CheckedNode;

/// A state-graph claim as the assembler hands it to the check: its form, its
/// `using` alias resolved to one of the unit's profile selections and its
/// `over` type resolved to an object type of an admitted domain package.
#[derive(Clone, Debug)]
pub struct StateGraphDeclaration {
    /// The claim's index among the unit's state-graph claims: the site its
    /// nodes are located at.
    pub index: usize,
    /// The claim as S2 built it.
    pub form: StateGraphClaimForm,
    /// The profile selection the claim's `using` alias resolved to.
    pub selection: AuthoredProfileSelection,
    /// The object type the `over` parameter ranges over; `None` for a claim
    /// with no `over` binding.
    pub context: Option<EffectiveId>,
}

/// The `StateGraph` family's claim production (ADR-012 §15.2, FR-165).
pub struct StateGraphFamily;

/// A checked Boolean state predicate of a claim (FR-165 "Outputs").
#[derive(Debug)]
pub enum CheckedStatePredicate {
    /// The `from` of an `always possible` claim written without one:
    /// the constant `true` (ADR-022 SG-2).
    ConstantTrue,
    /// A written predicate, checked as an invariant body is.
    Checked(CheckedPredicateBody),
    /// A written predicate of a claim a checked package carries (FR-940
    /// "Package form of a state-graph claim"): its node and slot count, and
    /// no source-checked body (FR-087 R-10).
    Package(PackagePredicate),
}

/// A predicate expression projected from an admitted package, its number of
/// evaluation slots, and the package parameter nodes that bind those slots.
/// The package route evaluates it through the model-check evaluator port,
/// never through a source-checked body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackagePredicate {
    node: NodeKey,
    slots: usize,
    binders: Vec<NodeKey>,
    state_clause_owner: Option<(String, usize)>,
    type_declaration_owner: Option<String>,
}

impl PackagePredicate {
    /// An admitted package expression and its evaluation-slot count.
    pub fn new(node: NodeKey, slots: usize) -> Self {
        Self {
            node,
            slots,
            binders: Vec::new(),
            state_clause_owner: None,
            type_declaration_owner: None,
        }
    }

    /// An admitted package expression with its ordered parameter nodes.
    pub fn with_binders(mut self, binders: Vec<NodeKey>) -> Self {
        self.binders = binders;
        self
    }

    /// Use the admitted state-clause site when projecting this package body.
    pub fn with_state_clause_owner(mut self, clause: String, index: usize) -> Self {
        self.state_clause_owner = Some((clause, index));
        self
    }

    /// Use a named type-declaration site when projecting this package body.
    pub fn with_type_declaration_owner(mut self, name: String) -> Self {
        self.type_declaration_owner = Some(name);
        self
    }

    /// The predicate's `expression` node.
    pub fn node(&self) -> &NodeKey {
        &self.node
    }

    /// The number of evaluation slots of the predicate's projection.
    pub fn slots(&self) -> usize {
        self.slots
    }

    /// The ordered package parameter nodes used by this expression.
    pub fn binders(&self) -> &[NodeKey] {
        &self.binders
    }

    /// The state-clause projection site, when this is an operation predicate.
    pub fn state_clause_owner(&self) -> Option<(&str, usize)> {
        self.state_clause_owner
            .as_ref()
            .map(|(clause, index)| (clause.as_str(), *index))
    }

    /// The type-declaration projection site, when this body belongs to one.
    pub fn type_declaration_owner(&self) -> Option<&str> {
        self.type_declaration_owner.as_deref()
    }
}

/// A written predicate after the clause checker: its Boolean body over the
/// slots the `over` parameter binds.
#[derive(Debug)]
pub struct CheckedPredicateBody {
    parameters: Vec<(String, ValueType)>,
    body: CheckedBody,
    slots: usize,
    slot_names: Vec<String>,
    formed_units: filament_semantic_value::quantity::UnitTable,
}

impl CheckedPredicateBody {
    /// The checked Boolean body.
    pub fn body(&self) -> CheckedNode<'_> {
        self.body.root()
    }

    /// The slots the body is typed over: the `over` parameter first.
    pub fn parameters(&self) -> &[(String, ValueType)] {
        &self.parameters
    }

    /// The number of evaluation slots of the body.
    pub fn slots(&self) -> usize {
        self.slots
    }

    /// The name each slot of the body was bound under.
    pub(crate) fn slot_names(&self) -> &[String] {
        &self.slot_names
    }

    /// Hand the compound units typing formed to lowering, which keys them.
    pub(crate) fn take_formed_units(&mut self) -> filament_semantic_value::quantity::UnitTable {
        std::mem::take(&mut self.formed_units)
    }
}

/// A checked Boolean predicate over the slots a claim's `over` parameter
/// binds, evaluated at one model state through the one clause evaluator
/// (FR-107): a state-graph claim's ([`CheckedPredicateBody`]) or a
/// probabilistic claim's ([`CheckedPredicate`](super::CheckedPredicate)).
pub trait StatePredicate {
    /// The source-checked Boolean body, absent for a predicate read from a
    /// checked package.
    fn body(&self) -> Option<CheckedNode<'_>>;

    /// The owning probabilistic claim for a predicate read from a checked
    /// package. Such a predicate is evaluated by its admitted package node,
    /// never by a source-checked body.
    fn package_claim(&self) -> Option<&OccurrenceKey> {
        None
    }

    /// The admitted package node for a package-backed probabilistic predicate.
    fn package_predicate_node(&self) -> Option<&NodeKey> {
        None
    }

    /// The package expression when this predicate is a timed-model predicate
    /// projected from admitted package nodes.
    fn package_expression(&self) -> Option<&PackagePredicate> {
        None
    }

    /// The number of evaluation slots of the body.
    fn slots(&self) -> usize;
}

impl StatePredicate for CheckedPredicateBody {
    fn body(&self) -> Option<CheckedNode<'_>> {
        Some(Self::body(self))
    }

    fn slots(&self) -> usize {
        Self::slots(self)
    }
}

impl CheckedStatePredicate {
    /// Whether the predicate is the constant `true` an omitted `from` stands
    /// for.
    pub fn is_constant_true(&self) -> bool {
        matches!(self, Self::ConstantTrue)
    }

    /// Whether the predicate is written: a checked body or a package node,
    /// and not the constant `true`.
    pub fn is_written(&self) -> bool {
        !self.is_constant_true()
    }

    /// The checked body of a written predicate; `None` for the constant
    /// `true` and for a package predicate, which holds no checked body.
    pub fn body(&self) -> Option<CheckedNode<'_>> {
        match self {
            Self::ConstantTrue | Self::Package(_) => None,
            Self::Checked(checked) => Some(checked.body()),
        }
    }

    /// The checked predicate body when this predicate was written.
    pub fn predicate_body(&self) -> Option<&CheckedPredicateBody> {
        self.written()
    }

    /// The package node and slot count of a package-route predicate.
    pub fn package(&self) -> Option<&PackagePredicate> {
        match self {
            Self::Package(package) => Some(package),
            Self::ConstantTrue | Self::Checked(_) => None,
        }
    }

    /// The written predicate's checked body with its slot names, or `None`
    /// for the constant `true` and a package predicate.
    pub fn written(&self) -> Option<&CheckedPredicateBody> {
        match self {
            Self::ConstantTrue | Self::Package(_) => None,
            Self::Checked(checked) => Some(checked),
        }
    }

    fn written_mut(&mut self) -> Option<&mut CheckedPredicateBody> {
        match self {
            Self::ConstantTrue | Self::Package(_) => None,
            Self::Checked(checked) => Some(checked),
        }
    }
}

/// The form a claim checked to (ADR-022 SG-1 to SG-3).
#[derive(Debug)]
pub enum StateGraphForm {
    /// SG-1 `possible`.
    Possible {
        /// `P`.
        target: CheckedStatePredicate,
    },
    /// SG-2 `always possible`.
    AlwaysPossible {
        /// `Q`: the written `from`, or the constant `true`.
        from: CheckedStatePredicate,
        /// `P`.
        target: CheckedStatePredicate,
    },
    /// SG-3 `unique path`.
    UniquePath {
        /// `X`.
        from: CheckedStatePredicate,
        /// `Y`.
        to: CheckedStatePredicate,
    },
}

/// The `over (x: T)` parameter of a checked claim.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OverParameter {
    /// The parameter's name.
    pub name: String,
    /// The object type it ranges over.
    pub object: EffectiveId,
}

/// The `temporal-satisfaction` claim of a state-graph claim (ADR-022 SG-4),
/// before the checked node it is keyed by exists.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateGraphClaim {
    kind: Capability,
}

impl StateGraphClaim {
    /// The capability kind the claim requests.
    pub fn kind(&self) -> Capability {
        self.kind
    }

    /// The claim's requirement record (FR-165 "Requirement record"):
    /// `temporal-satisfaction` over an unbounded extent whose one domain names
    /// the claim's checked node. A finite prefix of paths never decides
    /// whether some path exists past it, so the extent is the same unbounded
    /// kind an infinite-trace formula has.
    pub fn requirements(&self, claim: NodeKey) -> Requirements {
        let domains = BTreeMap::from([(
            DomainKey::Node {
                node: claim,
                path: Vec::new(),
            },
            DomainKind::InfiniteTrace,
        )]);
        Requirements::new(self.kind, ClaimExtent::from_domains(domains)).over_model_subject()
    }
}

/// A state-graph claim checked by [`StateGraphFamily::check`] (FR-165
/// "Outputs").
#[derive(Debug)]
pub struct CheckedStateGraphClaim {
    name: String,
    span: Span,
    over: Option<OverParameter>,
    form: StateGraphForm,
    claim: StateGraphClaim,
    /// The `claim` occurrence of the claim's node, set when a package is
    /// assembled (FR-410 "Outputs").
    occurrence: Option<OccurrenceKey>,
    /// The package's running expression-node total after this claim.
    pub(crate) nodes_used: u64,
}

impl CheckedStateGraphClaim {
    /// The declared claim name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The span of the claim's declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// The `over` binding: `Some` when written, `None` when absent. S3 does
    /// not instantiate it; FR-125 does.
    pub fn over(&self) -> Option<&OverParameter> {
        self.over.as_ref()
    }

    /// The form the claim checked to, with its checked predicates.
    pub fn form(&self) -> &StateGraphForm {
        &self.form
    }

    /// The claim's requirement, to key by the claim's checked node.
    pub fn claim(&self) -> &StateGraphClaim {
        &self.claim
    }

    /// The `claim` occurrence `[node, "claim", ordinal]` (ADR-013 O-07) of
    /// the claim's `claim`/`state_graph` node (FR-410 "Outputs"): `None` for
    /// a claim checked outside an assembled package.
    pub fn occurrence(&self) -> Option<&OccurrenceKey> {
        self.occurrence.as_ref()
    }

    /// The same claim, assembled into a package at `occurrence`.
    pub(crate) fn assembled_at(mut self, occurrence: OccurrenceKey) -> Self {
        self.occurrence = Some(occurrence);
        self
    }

    /// The predicates in the order `from`, `target`: the predicates the node
    /// references, each with the site it is located at.
    pub fn node_predicates(&self) -> (Option<&CheckedStatePredicate>, &CheckedStatePredicate) {
        match &self.form {
            StateGraphForm::Possible { target } => (None, target),
            StateGraphForm::AlwaysPossible { from, target } => (Some(from), target),
            StateGraphForm::UniquePath { from, to } => (Some(from), to),
        }
    }

    /// Hand the compound units typing formed to lowering, which keys them.
    pub(crate) fn take_formed_units(
        &mut self,
    ) -> Vec<filament_semantic_value::quantity::UnitTable> {
        let predicates: Vec<&mut CheckedStatePredicate> = match &mut self.form {
            StateGraphForm::Possible { target } => vec![target],
            StateGraphForm::AlwaysPossible { from, target } => vec![from, target],
            StateGraphForm::UniquePath { from, to } => vec![from, to],
        };
        predicates
            .into_iter()
            .filter_map(CheckedStatePredicate::written_mut)
            .map(CheckedPredicateBody::take_formed_units)
            .collect()
    }
}

/// The nodes a state-graph claim's lowering locates occurrences at: the
/// claim's declared name, its `over` parameter and its two predicates.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Site {
    /// The claim's declared name: its `claim` occurrence.
    Claim,
    /// The `over` parameter.
    Over,
    /// The `from` predicate (`unique path`'s `X`).
    From,
    /// The `target` predicate (`unique path`'s `Y`).
    Target,
}

/// The `Origin::TypeDeclaration` name of `site` of the state-graph claim at
/// `claim`. Spaced, so it names no declared type.
pub(crate) fn state_graph_site(claim: usize, site: Site) -> String {
    match site {
        Site::Claim => format!("state graph {claim}"),
        Site::Over => format!("state graph {claim} over"),
        Site::From => format!("state graph {claim} from"),
        Site::Target => format!("state graph {claim} target"),
    }
}

/// The root location of `site` of the state-graph claim at `claim`.
pub(crate) fn state_graph_location(claim: usize, site: Site) -> Location {
    Location::root(Origin::TypeDeclaration {
        name: state_graph_site(claim, site),
    })
}

impl PredicateRole {
    /// The site the predicate of this role is located at.
    pub(crate) fn site(self) -> Site {
        match self {
            Self::From => Site::From,
            Self::Target => Site::Target,
        }
    }
}

impl FamilyContract for StateGraphFamily {
    type Form = StateGraphDeclaration;
    type Checked = CheckedStateGraphClaim;
    type Cause = SemanticCheckRefusal;
    type Declarations<'a> = ClauseDeclarations<'a>;
    type Claim = StateGraphClaim;

    fn check<'a>(
        form: &StateGraphDeclaration,
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> CheckOutcome<CheckedStateGraphClaim, SemanticCheckRefusal> {
        let declarations = cx.declarations();
        check_claim(form, declarations, cx).map(Staged::new)
    }

    fn requirements(checked: &CheckedStateGraphClaim) -> Vec<StateGraphClaim> {
        vec![checked.claim.clone()]
    }
}

fn refuse(cause: StateGraphCause) -> StageFailure<SemanticCheckRefusal> {
    StageFailure::Refused(refusal(cause))
}

fn refusal(cause: StateGraphCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        // The cause names its own span; `region::DeclarationRegions::
        // refusal_region` reads it directly, so this `Location` is never
        // resolved.
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::StateGraph(Edge::new(cause))),
    }
}

/// The predicates of a claim form, each with its role, in source order.
pub(crate) fn predicates(
    kind: &StateGraphClaimKind,
) -> Vec<(PredicateRole, &StateGraphPredicateForm)> {
    match kind {
        StateGraphClaimKind::Possible { target } => vec![(PredicateRole::Target, target)],
        StateGraphClaimKind::AlwaysPossible { from, target } => from
            .iter()
            .map(|from| (PredicateRole::From, from))
            .chain([(PredicateRole::Target, target)])
            .collect(),
        StateGraphClaimKind::UniquePath { from, to } => {
            vec![(PredicateRole::From, from), (PredicateRole::Target, to)]
        }
    }
}

/// The spans of every read in `operand` of the caller-side anchors a state
/// predicate may not read: `self`, `result` and `pre(e)`.
fn anchor_reads(operand: &ExpressionForm) -> Vec<Span> {
    let mut found = Vec::new();
    let spans = &operand.spans;
    let mut pending = vec![(operand.expression.root(), Some(spans.root()))];
    while let Some((node, located)) = pending.pop() {
        if matches!(
            node.node(),
            ExprNode::SelfRef | ExprNode::Result | ExprNode::Pre(_)
        ) {
            found.extend(located.and_then(|id| spans.span(id)));
        }
        for (index, child) in node.children().into_iter().enumerate() {
            pending.push((child, located.and_then(|id| spans.child(id, index))));
        }
    }
    found
}

/// The first refusal in source order among the claim's fairness constraints,
/// temporal operators and anchor reads.
fn syntactic_refusal(form: &StateGraphClaimForm) -> Option<StateGraphCause> {
    let fairness = form
        .fairness
        .iter()
        .map(|constraint| StateGraphCause::Fairness {
            span: constraint.span,
        });
    let predicate_causes = predicates(&form.kind)
        .into_iter()
        .flat_map(|(_, predicate)| {
            let operators = predicate.temporal_operators.iter().map(|operator| {
                StateGraphCause::TemporalOperator {
                    span: operator.span,
                }
            });
            let reads = predicate
                .operands
                .iter()
                .flat_map(anchor_reads)
                .map(|span| StateGraphCause::ReadsBeyondState { span });
            operators.chain(reads).collect::<Vec<_>>()
        });
    fairness
        .chain(predicate_causes)
        .filter_map(|cause| Some((cause.span()?.start, cause)))
        .min_by_key(|(start, _)| *start)
        .map(|(_, cause)| cause)
}

/// The span of the node `path` reaches in `operand`.
fn location_span(operand: &ExpressionForm, path: &[usize]) -> Option<Span> {
    let spans = &operand.spans;
    let mut node = spans.root();
    for index in path {
        node = spans.child(node, *index)?;
    }
    spans.span(node)
}

/// The span of the node `location` reaches in `operand`.
fn span_at(operand: &ExpressionForm, location: &Location) -> Option<Span> {
    operand.spans.span_at(location)
}

/// The view the clause checker reads of a predicate operand under the claim's
/// `over` binding.
fn view_of<'v>(declaration: &'v StateGraphDeclaration, body: &'v Expression) -> ClauseView<'v> {
    ClauseView {
        source_owner: None,
        kind: StateClauseKind::Invariant,
        complete_value: super::state_clause::is_complete_value(&declaration.selection),
        context: declaration.context.clone(),
        receiver: declaration
            .form
            .over
            .as_ref()
            .zip(declaration.context.clone())
            .map(|(over, context)| (over.name.name.as_str(), ValueType::Reference(context))),
        operation: None,
        authored_operation: None,
        // The claim names no population domain: FR-125 instantiates it over
        // every population that overlaps the `over` type.
        context_population: None,
        frame_population: None,
        binders: &[],
        presence_places: &[],
        body,
    }
}

/// `operand` wrapped in the `let` bindings it sits under, outermost first, so
/// the clause checker resolves a bound name as the source scopes it. `None`
/// when the wrapper cannot be built.
fn scoped(operand: &ExpressionForm, scope: &[(String, ExpressionForm)]) -> Option<Expression> {
    let mut inner = operand.expression.clone();
    for (name, value) in scope.iter().rev() {
        let mut builder = ExpressionBuilder::new();
        let value = builder.graft(value.expression.clone());
        let body = builder.graft(inner);
        builder
            .push(ExprNode::Let {
                name: name.clone(),
                annotation: None,
                value,
                body,
            })
            .ok()?;
        inner = builder.build().ok()?;
    }
    Some(inner)
}

/// The span of the node `path` reaches in the operand wrapped by `scope`
/// `let`s: each wrapper's body is child 1 and its value child 0.
fn scoped_span(
    operand: &ExpressionForm,
    scope: &[(String, ExpressionForm)],
    path: &[usize],
) -> Option<Span> {
    let mut depth = 0;
    while depth < scope.len() && path.get(depth) == Some(&1) {
        depth += 1;
    }
    if depth == scope.len() {
        return location_span(operand, &path[depth..]);
    }
    if path.get(depth) == Some(&0) {
        let (_, value) = &scope[depth];
        return location_span(value, &path[depth + 1..]);
    }
    None
}

/// The first name of a predicate's operands that resolves to nothing: a name
/// refusal outranks a temporal operator or fairness constraint, so a claim
/// that holds both reports the name. Only a missing name counts, since an
/// operand read alone may lack the context its operator supplies. Each
/// operand is checked under the `let`s it sits in, so a name a `let` binds
/// resolves only in that `let`'s body; `self` (refused as an anchor read)
/// resolves.
fn unresolved_name<'a>(
    declaration: &StateGraphDeclaration,
    declarations: &ClauseDeclarations<'a>,
    cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
) -> Option<StateGraphCause> {
    let mut earliest: Option<(usize, StateGraphCause)> = None;
    for (role, predicate) in predicates(&declaration.form.kind) {
        for (operand, scope) in predicate.operands.iter().zip(&predicate.scopes) {
            let Some(wrapped) = scoped(operand, scope) else {
                continue;
            };
            let view = view_of(declaration, &wrapped);
            let Err(inner) =
                check_clause(&view, declarations, &mut cx.reborrow(declarations.scope))
            else {
                continue;
            };
            if !matches!(
                inner.cause.as_ref(),
                CheckCause::MissingName(_) | CheckCause::MissingQualifiedName(_)
            ) {
                continue;
            }
            let span = scoped_span(operand, scope, &inner.location.path())
                .or_else(|| operand.spans.span(operand.spans.root()))
                .unwrap_or(declaration.form.span);
            if earliest
                .as_ref()
                .is_none_or(|(start, _)| span.start < *start)
            {
                earliest = Some((
                    span.start,
                    StateGraphCause::Predicate {
                        role,
                        span,
                        cause: Box::new(*inner.cause),
                    },
                ));
            }
        }
    }
    earliest.map(|(_, cause)| cause)
}

fn check_predicate<'a>(
    role: PredicateRole,
    predicate: &StateGraphPredicateForm,
    declaration: &StateGraphDeclaration,
    declarations: &ClauseDeclarations<'a>,
    nodes_used: u64,
    cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
) -> Result<(CheckedStatePredicate, u64), StageFailure<SemanticCheckRefusal>> {
    // The syntactic refusals ran first: what reaches here is one operand.
    let [operand] = predicate.operands.as_slice() else {
        return Err(StageFailure::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                STAGE,
                "predicate-has-one-operand",
            ),
        ));
    };
    let body: &Expression = &operand.expression;
    // Each predicate continues from the nodes the claim's earlier ones used,
    // so the node limit applies to the claim's cumulative total.
    let location = state_graph_location(declaration.index, role.site());
    let declarations = &ClauseDeclarations {
        unit: declarations.unit,
        scope: declarations.scope,
        signatures: declarations.signatures,
        dispatch_tables: declarations.dispatch_tables,
        models: declarations.models,
        checking_limits: declarations.checking_limits,
        location: &location,
        nodes_used,
        cancel: declarations.cancel,
        staged: declarations.staged,
        preconditions: &[],
    };
    let view = view_of(declaration, body);
    let typed = check_clause(&view, declarations, &mut cx.reborrow(declarations.scope))
        .and_then(|typed| {
            match super::layer::typed_equalities(
                &typed.body,
                Some(&declaration.selection),
                declarations.scope.types(),
                Some(&operand.spans),
            ) {
                Some(refusal) => Err(refusal),
                None => Ok(typed),
            }
        })
        .map_err(|inner| {
            let operator = match inner.cause.as_ref() {
                CheckCause::LayerEquality { span, .. } => *span,
                _ => None,
            };
            let span = operator
                .or_else(|| span_at(operand, &inner.location))
                .or_else(|| operand.spans.span(operand.spans.root()))
                .unwrap_or(declaration.form.span);
            refuse(StateGraphCause::Predicate {
                role,
                span,
                cause: Box::new(*inner.cause),
            })
        })?;
    Ok((
        CheckedStatePredicate::Checked(CheckedPredicateBody {
            parameters: typed.parameters,
            body: typed.body,
            slots: typed.slots,
            slot_names: typed.slot_names,
            formed_units: typed.formed_units,
        }),
        typed.nodes_used,
    ))
}

/// The stage name this module's faults report.
const STAGE: &str = "check.state-graph";

fn check_claim<'a>(
    declaration: &StateGraphDeclaration,
    declarations: &ClauseDeclarations<'a>,
    cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
) -> Result<CheckedStateGraphClaim, StageFailure<SemanticCheckRefusal>> {
    let form = &declaration.form;
    // FR-165-AC-7: the alias precedes every predicate and constraint, so an
    // identity outside the state-bearing header layers is the claim's first
    // refusal.
    if HeaderLayer::from_identity(&declaration.selection.selection.identity).is_none() {
        return Err(refuse(StateGraphCause::NotStateLayer {
            alias: form.profile.alias.clone(),
            identity: declaration.selection.selection.identity.clone(),
            span: form.profile.span,
        }));
    }
    if let Some(cause) = syntactic_refusal(form) {
        let cause = unresolved_name(declaration, declarations, cx).unwrap_or(cause);
        return Err(refuse(cause));
    }
    let mut nodes_used = declarations.nodes_used;
    let mut check = |role, predicate: &StateGraphPredicateForm| {
        let (checked, used) =
            check_predicate(role, predicate, declaration, declarations, nodes_used, cx)?;
        nodes_used = used;
        Ok::<_, StageFailure<SemanticCheckRefusal>>(checked)
    };
    let checked_form = match &form.kind {
        StateGraphClaimKind::Possible { target } => StateGraphForm::Possible {
            target: check(PredicateRole::Target, target)?,
        },
        StateGraphClaimKind::AlwaysPossible { from, target } => StateGraphForm::AlwaysPossible {
            from: match from {
                Some(from) => check(PredicateRole::From, from)?,
                None => CheckedStatePredicate::ConstantTrue,
            },
            target: check(PredicateRole::Target, target)?,
        },
        StateGraphClaimKind::UniquePath { from, to } => StateGraphForm::UniquePath {
            from: check(PredicateRole::From, from)?,
            to: check(PredicateRole::Target, to)?,
        },
    };
    Ok(CheckedStateGraphClaim {
        name: form.name.name.clone(),
        span: form.span,
        over: form
            .over
            .as_ref()
            .zip(declaration.context.clone())
            .map(|(over, object)| OverParameter {
                name: over.name.name.clone(),
                object,
            }),
        form: checked_form,
        claim: StateGraphClaim {
            kind: Capability::TemporalSatisfaction,
        },
        occurrence: None,
        nodes_used,
    })
}

/// The form of a state-graph claim as a checked package spells it (FSpec
/// FR-475 `kind`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackageStateGraphKind {
    /// `possible`.
    Possible,
    /// `always-possible`.
    AlwaysPossible,
    /// `unique-path`.
    UniquePath,
}

/// One predicate of a package state-graph claim, under its FR-475 role.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PackageStatePredicate {
    /// A written predicate: the `expression` node the role's binding
    /// references and the slot count of its reader projection.
    Written {
        /// The FR-475 slot, `from` or `target`.
        role: PredicateRole,
        /// The `expression` node.
        node: NodeKey,
        /// The evaluation slots, the `over` parameter first.
        slots: usize,
        /// The package parameter nodes binding those slots.
        binders: Vec<NodeKey>,
        /// The type-declaration site used to project the expression.
        owner: String,
    },
    /// The Boolean `true` literal node: the constant predicate.
    ConstantTrue {
        /// The FR-475 slot.
        role: PredicateRole,
    },
}

impl PackageStatePredicate {
    fn role(&self) -> PredicateRole {
        match self {
            Self::Written { role, .. } | Self::ConstantTrue { role } => *role,
        }
    }

    fn checked(&self) -> CheckedStatePredicate {
        match self {
            Self::Written {
                node,
                slots,
                binders,
                owner,
                ..
            } => CheckedStatePredicate::Package(
                PackagePredicate::new(node.clone(), *slots)
                    .with_binders(binders.clone())
                    .with_type_declaration_owner(owner.clone()),
            ),
            Self::ConstantTrue { .. } => CheckedStatePredicate::ConstantTrue,
        }
    }
}

/// What a checked package carries of one state-graph claim (FR-940 "Package
/// form of a state-graph claim"): the facts
/// [`CheckedStateGraphClaim::of_package_form`] rebuilds the claim from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageStateGraphForm {
    /// The declared name, from the claim's `claim_names` row.
    pub name: String,
    /// The whole declaration, from the row's `declaration_region`.
    pub span: Span,
    /// The claim's `claim` occurrence.
    pub occurrence: OccurrenceKey,
    /// The claim's form.
    pub kind: PackageStateGraphKind,
    /// The `over` parameter's name and object type.
    pub over: Option<(String, EffectiveId)>,
    /// The predicates in order `from` (when the form has one), `target`.
    pub predicates: Vec<PackageStatePredicate>,
}

impl CheckedStateGraphClaim {
    /// FR-940: the claim a checked package carries, rebuilt from `form` as
    /// S3 builds it from source: the same name, span, `over`, form,
    /// capability, requirements and occurrence. A written predicate holds
    /// its package node and slot count, and no checked body. `types` is the
    /// package's type environment and `position_limit` S3's domain limit,
    /// within which the `over` type must classify.
    ///
    /// # Errors
    ///
    /// [`super::PackageClauseRefusal`] when the predicates do not fit the
    /// form's roles or the `over` type does not classify.
    pub fn of_package_form(
        form: PackageStateGraphForm,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        position_limit: u64,
    ) -> Result<Self, super::PackageClauseRefusal> {
        use super::PackageClauseRefusal::{Domains, Shape};
        if let Some((_, object)) = &form.over {
            let over = ValueType::Reference(object.clone());
            crate::family::requirements::classify_domains(&[&over], types, position_limit)
                .map_err(Domains)?;
        }
        let roles: Vec<PredicateRole> = form.predicates.iter().map(|p| p.role()).collect();
        let mut predicates = form.predicates.iter().map(PackageStatePredicate::checked);
        let mut next = || predicates.next().ok_or(Shape);
        let checked_form = match (form.kind, roles.as_slice()) {
            (PackageStateGraphKind::Possible, [PredicateRole::Target]) => {
                StateGraphForm::Possible { target: next()? }
            }
            (
                PackageStateGraphKind::AlwaysPossible,
                [PredicateRole::From, PredicateRole::Target],
            ) => StateGraphForm::AlwaysPossible {
                from: next()?,
                target: next()?,
            },
            (PackageStateGraphKind::UniquePath, [PredicateRole::From, PredicateRole::Target]) => {
                StateGraphForm::UniquePath {
                    from: next()?,
                    to: next()?,
                }
            }
            _ => return Err(Shape),
        };
        Ok(Self {
            name: form.name,
            span: form.span,
            over: form
                .over
                .map(|(name, object)| OverParameter { name, object }),
            form: checked_form,
            claim: StateGraphClaim {
                kind: Capability::TemporalSatisfaction,
            },
            occurrence: Some(form.occurrence),
            nodes_used: 0,
        })
    }
}

/// The `TypeDeclaration` owner name the predicate of `role` of the
/// state-graph claim at `index` is located under, on either route.
pub fn state_graph_predicate_site(index: usize, role: PredicateRole) -> String {
    state_graph_site(index, role.site())
}
