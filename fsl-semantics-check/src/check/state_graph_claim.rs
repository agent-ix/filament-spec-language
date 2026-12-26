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
//! The checked claim is retained on the [`SourceCheckedGraph`](super::SourceCheckedGraph)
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
use ix_trace_rs::implements;

use super::refusal::{CheckCause, SemanticCheckRefusal, StateGraphCause};
use super::source_facts::StateGraphClaimFacts;
use super::state_clause::{check_clause_named, ClauseDeclarations, ClauseView, TypedStateClause};
use crate::family::{CheckContext, CheckOutcome, ClaimExtent, FamilyContract, Requirements};
use crate::value::layer::HeaderLayer;
use filament_checked::model::capability::Capability;
use filament_checked::model::state_graph::PredicateRole;
use filament_checked::model::state_graph::{
    CheckedStateGraphClaim, CheckedStatePredicate, OverParameter, StateGraphClaim, StateGraphForm,
    StateGraphFormView,
};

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
pub(crate) struct StateGraphFamily;

/// What the checker holds of one written predicate beside the provider's
/// record: the name each slot of its body was bound under and the compound
/// units its typing formed, which lowering keys once.
#[derive(Debug, Default)]
pub(crate) struct PredicateData {
    slot_names: Vec<String>,
    formed_units: filament_semantic_value::quantity::UnitTable,
}

/// A state-graph claim while checking and lowering: the provider's pieces,
/// the predicates' slot names lowering binds and the span the facts keep.
/// Published once as the provider [`CheckedStateGraphClaim`] with its
/// [`StateGraphClaimFacts`] when the graph is assembled.
#[derive(Debug)]
pub(crate) struct StateGraphClaimDraft {
    name: String,
    span: Span,
    over: Option<OverParameter>,
    form: StateGraphForm,
    claim: StateGraphClaim,
    from: PredicateData,
    target: PredicateData,
    /// The package's running expression-node total after this claim.
    pub(crate) nodes_used: u64,
}

impl StateGraphClaimDraft {
    /// The `over` binding: `Some` when written, `None` when absent.
    pub(crate) fn over(&self) -> Option<&OverParameter> {
        self.over.as_ref()
    }

    /// The form the claim checked to, with its checked predicates.
    pub(crate) fn form(&self) -> &StateGraphForm {
        &self.form
    }

    /// The claim's requirement, to key by the claim's checked node.
    pub(crate) fn claim(&self) -> &StateGraphClaim {
        &self.claim
    }

    /// The name each slot of the `from` (or `unique path` `X`) body was
    /// bound under; empty for a constant `true` or an absent `from`.
    pub(crate) fn source_slot_names(&self) -> &[String] {
        &self.from.slot_names
    }

    /// The name each slot of the `target` body was bound under.
    pub(crate) fn target_slot_names(&self) -> &[String] {
        &self.target.slot_names
    }

    /// Hand the compound units typing formed to lowering, which keys them.
    pub(crate) fn take_formed_units(
        &mut self,
    ) -> Vec<filament_semantic_value::quantity::UnitTable> {
        vec![
            std::mem::take(&mut self.from.formed_units),
            std::mem::take(&mut self.target.formed_units),
        ]
    }

    /// The provider claim assembled into a package at `occurrence`, with the
    /// facts the provider omits.
    pub(crate) fn publish(
        self,
        occurrence: OccurrenceKey,
    ) -> (CheckedStateGraphClaim, StateGraphClaimFacts) {
        let facts = StateGraphClaimFacts { span: self.span };
        (
            filament_checked::construct::checked_state_graph_claim(
                self.name,
                self.over,
                self.form,
                self.claim,
                Some(occurrence),
            ),
            facts,
        )
    }
}

/// The predicates of a checked form in the order `from`, `target`: the
/// predicates the claim's node references.
pub fn node_predicates(
    form: &StateGraphForm,
) -> (Option<&CheckedStatePredicate>, &CheckedStatePredicate) {
    match form.view() {
        StateGraphFormView::Possible { target } => (None, target),
        StateGraphFormView::AlwaysPossible { from, target } => (Some(from), target),
        StateGraphFormView::UniquePath { from, to } => (Some(from), to),
    }
}

/// The requirement record of a state-graph claim (FR-165 "Requirement
/// record"): `temporal-satisfaction` over an unbounded extent whose one
/// domain names the claim's checked node. A finite prefix of paths never
/// decides whether some path exists past it, so the extent is the same
/// unbounded kind an infinite-trace formula has.
pub fn state_graph_requirements(claim: &StateGraphClaim, node: NodeKey) -> Requirements {
    let domains = BTreeMap::from([(
        DomainKey::Node {
            node,
            path: Vec::new(),
        },
        DomainKind::InfiniteTrace,
    )]);
    Requirements::new(claim.kind(), ClaimExtent::from_domains(domains)).over_model_subject()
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

/// The site the predicate of `role` is located at.
fn role_site(role: PredicateRole) -> Site {
    match role {
        PredicateRole::From => Site::From,
        PredicateRole::Target => Site::Target,
    }
}

impl FamilyContract for StateGraphFamily {
    type Form = StateGraphDeclaration;
    type Checked = StateGraphClaimDraft;
    type Cause = SemanticCheckRefusal;
    type Declarations<'a> = ClauseDeclarations<'a>;
    type Claim = StateGraphClaim;

    fn check<'a>(
        form: &StateGraphDeclaration,
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> CheckOutcome<StateGraphClaimDraft, SemanticCheckRefusal> {
        let declarations = cx.declarations();
        check_claim(form, declarations, cx).map(Staged::new)
    }

    fn requirements(checked: &StateGraphClaimDraft) -> Vec<StateGraphClaim> {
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
        domain_owner: None,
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

/// Check a predicate's `view` as a state clause in a population position
/// (FR-391): it may name the populations of the unit's models.
#[implements("FR-391-AC-12")]
fn check_state_predicate<'a: 'd, 'd>(
    view: &ClauseView<'_>,
    declarations: &ClauseDeclarations<'d>,
    cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
) -> Result<TypedStateClause, SemanticCheckRefusal> {
    let named =
        super::check::NamedScope::of(declarations.models, declarations.scope, declarations.unit);
    check_clause_named(
        view,
        declarations,
        &mut cx.reborrow(declarations.scope),
        named,
    )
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
            let Err(inner) = check_state_predicate(&view, declarations, cx) else {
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
) -> Result<(CheckedStatePredicate, PredicateData, u64), StageFailure<SemanticCheckRefusal>> {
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
    let location = state_graph_location(declaration.index, role_site(role));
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
    let typed = check_state_predicate(&view, declarations, cx)
        .and_then(|typed| {
            match super::layer::typed_equalities(
                &typed.body,
                Some(&declaration.selection),
                declarations.scope.types(),
                Some(&operand.spans),
                crate::check::exact_ops::Exact::new(cx.exec.bounds(), cx.exec.storage()),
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
        filament_checked::construct::checked_state_predicate_checked(
            filament_checked::construct::checked_predicate_body(
                typed.parameters,
                typed.body,
                typed.slots,
            ),
        ),
        PredicateData {
            slot_names: typed.slot_names,
            formed_units: typed.formed_units,
        },
        typed.nodes_used,
    ))
}

/// The stage name this module's faults report.
const STAGE: &str = "check.state-graph";

fn check_claim<'a>(
    declaration: &StateGraphDeclaration,
    declarations: &ClauseDeclarations<'a>,
    cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
) -> Result<StateGraphClaimDraft, StageFailure<SemanticCheckRefusal>> {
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
        let (checked, data, used) =
            check_predicate(role, predicate, declaration, declarations, nodes_used, cx)?;
        nodes_used = used;
        Ok::<_, StageFailure<SemanticCheckRefusal>>((checked, data))
    };
    let (checked_form, from, target) = match &form.kind {
        StateGraphClaimKind::Possible { target } => {
            let (target, data) = check(PredicateRole::Target, target)?;
            (
                filament_checked::construct::state_graph_form_possible(target),
                PredicateData::default(),
                data,
            )
        }
        StateGraphClaimKind::AlwaysPossible { from, target } => {
            let (from, from_data) = match from {
                Some(from) => check(PredicateRole::From, from)?,
                None => (
                    filament_checked::construct::checked_state_predicate_constant_true(),
                    PredicateData::default(),
                ),
            };
            let (target, data) = check(PredicateRole::Target, target)?;
            (
                filament_checked::construct::state_graph_form_always_possible(from, target),
                from_data,
                data,
            )
        }
        StateGraphClaimKind::UniquePath { from, to } => {
            let (from, from_data) = check(PredicateRole::From, from)?;
            let (to, data) = check(PredicateRole::Target, to)?;
            (
                filament_checked::construct::state_graph_form_unique_path(from, to),
                from_data,
                data,
            )
        }
    };
    Ok(StateGraphClaimDraft {
        name: form.name.name.clone(),
        span: form.span,
        over: form
            .over
            .as_ref()
            .zip(declaration.context.clone())
            .map(|(over, object)| {
                filament_checked::construct::over_parameter(over.name.name.clone(), object)
            }),
        form: checked_form,
        claim: filament_checked::construct::state_graph_claim(Capability::TemporalSatisfaction),
        from,
        target,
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
            } => filament_checked::construct::checked_state_predicate_package(
                filament_checked::construct::package_predicate(
                    node.clone(),
                    *slots,
                    binders.clone(),
                    None,
                    Some(owner.clone()),
                ),
            ),
            Self::ConstantTrue { .. } => {
                filament_checked::construct::checked_state_predicate_constant_true()
            }
        }
    }
}

/// What a checked package carries of one state-graph claim (FR-940 "Package
/// form of a state-graph claim"): the facts [`package_state_graph_claim`]
/// rebuilds the claim from.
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
/// form's roles or the `over` type does not classify, which it does under
/// `bounds` and `storage`.
pub fn package_state_graph_claim(
    form: PackageStateGraphForm,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    position_limit: u64,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<(CheckedStateGraphClaim, StateGraphClaimFacts), super::PackageClauseRefusal> {
    use super::PackageClauseRefusal::{Domains, Shape};
    use filament_checked::construct;
    if let Some((_, object)) = &form.over {
        let over = ValueType::Reference(object.clone());
        crate::family::requirements::classify_domains(&[&over], types, position_limit, bounds, storage)
            .map_err(Domains)?;
    }
    let roles: Vec<PredicateRole> = form.predicates.iter().map(|p| p.role()).collect();
    let mut predicates = form.predicates.iter().map(PackageStatePredicate::checked);
    let mut next = || predicates.next().ok_or(Shape);
    let checked_form = match (form.kind, roles.as_slice()) {
        (PackageStateGraphKind::Possible, [PredicateRole::Target]) => {
            construct::state_graph_form_possible(next()?)
        }
        (PackageStateGraphKind::AlwaysPossible, [PredicateRole::From, PredicateRole::Target]) => {
            construct::state_graph_form_always_possible(next()?, next()?)
        }
        (PackageStateGraphKind::UniquePath, [PredicateRole::From, PredicateRole::Target]) => {
            construct::state_graph_form_unique_path(next()?, next()?)
        }
        _ => return Err(Shape),
    };
    Ok((
        construct::checked_state_graph_claim(
            form.name,
            form.over
                .map(|(name, object)| construct::over_parameter(name, object)),
            checked_form,
            construct::state_graph_claim(Capability::TemporalSatisfaction),
            Some(form.occurrence),
        ),
        StateGraphClaimFacts { span: form.span },
    ))
}

/// The `TypeDeclaration` owner name the predicate of `role` of the
/// state-graph claim at `index` is located under, on either route.
pub fn state_graph_predicate_site(index: usize, role: PredicateRole) -> String {
    state_graph_site(index, role_site(role))
}
