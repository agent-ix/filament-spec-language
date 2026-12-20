// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230: a timed state model's clocks, guards, resets, time invariants
//! and urgency, checked at S3 (ADR-026 CK-2 to CK-9; FSpec FR-415).
//!
//! A clock is a field of a model object type that the admitted domain
//! package types `ix://filament/native/Clock`. It is a place in the timed
//! model, never a value of the value kernel: S3 confines every read of a
//! clock to the clock operand of an atomic clock constraint `self.x ~ c`,
//! and every write to a reset `self.x = c` in a postcondition, `c` an exact
//! non-negative time quantity converted exactly to the model's unit.
//!
//! The check runs in two steps. [`prepare`] reads every clock out of the
//! unit's state clauses before they are typed: a precondition's clock
//! constraints become the operation's guard, a disjunction of convex parts,
//! each a conjunction of atomic clock constraints with the data predicate
//! of its part; a postcondition's resets become the operation's resets.
//! Each clock constraint and reset in a clause is replaced in the clause by
//! the Boolean it contributes to the clause's data reading (`true` where it
//! is read positively, `false` under a negation), so the clause the value
//! kernel types and evaluates reads data alone. [`check`] then types each
//! guard part's data predicate, and each time invariant's and `urgent
//! when`'s predicate, with the one clause checker (FR-104), and records one
//! [`TimedModelDraft`] for each dense time source.
//!
//! The predicate of a time invariant and of `urgent when` reads the model's
//! state object as `self`. An explicit owner selects that type without
//! narrowing the populations visible to the predicate.

use crate::check::Edge;
use filament_checked::construct;
use filament_checked::model::operation::ClauseOperation;
use filament_checked::model::task::ClockOp;
use filament_checked::model::timed::{
    CheckedClockAlternative, CheckedClockCollectionWrite, CheckedClockGuard, CheckedClockGuardPart,
    CheckedClockParameterRange, CheckedClockResets, CheckedTimedPredicate, CheckedUrgency,
    ClockCollectionShape, ClockElementBinding, ClockId, ClockPlaceStep, ClockSlotRef,
};
use filament_semantic_value::node_table::{
    standalone, DebugTable, DebugWith, NodeKeyDebug, NodeList, With,
};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::exact_ops::Exact;
use super::stage_exec::StageExec;
use filament_checked::key::DeclarationKey;
use filament_exact::{EffectiveId, NodeKey, Rational, ValueType};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::temporal::StateClauseKind;
use filament_walk::drop_children;
use fsl_forms::{
    BinaryOperator, ExprId, ExprNode, ExpressionForm, QuantityForm, TimeInvariantForm,
    TypeFormHead, UrgentForm, UrgentTarget,
};
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use fsl_foundation::Span;
use ix_trace_rs::implements;

pub use self::collection_write::written_of_pre_state;
use super::assemble::TimedDeclaration;
use super::check::NamedScope;
use super::lowering::{strictly_below, AdmittedModel};
use super::refusal::TimedConstruct;
use super::refusal::{
    CheckCause, ExcludedClauseForm, SemanticCheckRefusal, TemporalCause, TimedOmission,
};
use super::state_clause::{
    check_clause, check_clause_named, population_of, ClauseDeclarations, ClauseView,
    StateClauseDeclaration,
};
use super::temporal_clause::timed::{time_source_of, timed_model_of};
use super::temporal_clause::ModelTimeSource;
use super::time_units::{TimeScale, TimeUnits};
use crate::family::CheckContext;
use crate::value::member::AcceptedPoint;
use filament_checked::model::population::PopulationDomain;
use filament_checked::model::temporal::TimeSourceKind;

mod collection_write;
mod draft;
mod guard_form;
mod package;
mod quantified;
mod reading;
#[cfg(all(test, not(feature = "test-heavy")))]
mod stack_safe_fixture;

/// Whether `source` is the time source of `model`.
pub fn timed_by(
    model: &filament_checked::model::timed::CheckedTimedModel,
    source: &ModelTimeSource,
) -> bool {
    source.model == model.model() && source.model_node == *model.model_node()
}

pub use crate::check::source_facts::TimedSite;
use crate::check::source_facts::{
    GuardFacts, InvariantFacts, PartFacts, PredicateFacts, ResetFacts, ResetsFacts, SelectionFacts,
    TimedModelFacts, UrgencyFacts,
};
pub use draft::{ClockConstraintDraft, ClockFieldDraft, TimedModelDraft};
pub use package::*;
pub(crate) use reading::site as clock_reading_site;

/// The comparison a written operator denotes, `None` for an operator that
/// is no clock comparison.
fn clock_op_of(operator: BinaryOperator) -> Option<ClockOp> {
    Some(match operator {
        BinaryOperator::Less => ClockOp::Less,
        BinaryOperator::LessOrEqual => ClockOp::LessOrEqual,
        BinaryOperator::Equal => ClockOp::Equal,
        BinaryOperator::GreaterOrEqual => ClockOp::GreaterOrEqual,
        BinaryOperator::Greater => ClockOp::Greater,
        BinaryOperator::Add
        | BinaryOperator::Subtract
        | BinaryOperator::Multiply
        | BinaryOperator::Divide
        | BinaryOperator::IntegerDiv
        | BinaryOperator::IntegerRem
        | BinaryOperator::IntegerMod
        | BinaryOperator::NotEqual
        | BinaryOperator::And
        | BinaryOperator::Or
        | BinaryOperator::Implies => return None,
    })
}

/// `c ~ x` read as `x ~' c`.
const fn clock_op_mirrored(op: ClockOp) -> ClockOp {
    match op {
        ClockOp::Less => ClockOp::Greater,
        ClockOp::LessOrEqual => ClockOp::GreaterOrEqual,
        ClockOp::Equal => ClockOp::Equal,
        ClockOp::GreaterOrEqual => ClockOp::LessOrEqual,
        ClockOp::Greater => ClockOp::Less,
    }
}

/// The convex constraints whose union is `not (x ~ c)`: one, except for
/// `=`, whose negation is `x < c` or `x > c`.
fn clock_op_negated(op: ClockOp) -> Vec<ClockOp> {
    match op {
        ClockOp::Less => vec![ClockOp::GreaterOrEqual],
        ClockOp::LessOrEqual => vec![ClockOp::Greater],
        ClockOp::Equal => vec![ClockOp::Less, ClockOp::Greater],
        ClockOp::GreaterOrEqual => vec![ClockOp::Less],
        ClockOp::Greater => vec![ClockOp::LessOrEqual],
    }
}

/// Whether a part of `guard` always holds: it reads no data and no
/// presence and each of its constraints is `x >= 0`, which every clock meets
/// (FSpec `GJ-03`). Such a guard is that part alone: a disjunct that
/// constrains no clock adds nothing to it, and S4 writes it as built rather
/// than excluding it.
pub(crate) fn guard_covered(guard: &CheckedClockGuard) -> bool {
    guard.parts().iter().any(|part| {
        part.data().is_none()
            && part.presences().is_empty()
            && part.elements().is_empty()
            && part.element_presences().is_empty()
            && part.families().is_empty()
            && !part.empty_collection_branch()
            && !part.clocks().is_empty()
            && part.clocks().iter().all(|constraint| {
                constraint.op() == ClockOp::GreaterOrEqual && constraint.bound().is_zero()
            })
    })
}

/// A guarded clock place `present(r.f)` may name on an object `r` other
/// than the receiver (FR-230 "Presence is derived"): the object type
/// declaring the field, the field's name and the union case whose payload
/// is the place (`None` for an `Option<Clock>`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PresencePlace {
    pub(crate) owner: EffectiveId,
    pub(crate) field: String,
    pub(crate) case: Option<String>,
    /// The full non-collection path, allowing `present(self.s.0.Case)` to
    /// identify a nested union clock without flattening its tuple/record path.
    pub(crate) path: Vec<ClockPlaceStep>,
    /// Whether the place is the element of a `Sequence<Option<Clock>>`
    /// field, whose presences `forall(e in r.f: present(e))` reads.
    pub(crate) slot: bool,
}

/// `forall(e in c: present(e))` or `exists(e in c: present(e))` at
/// `query`: whether it is `forall`, its collection operand and its binder.
pub(crate) fn slot_presence_query(query: fsl_forms::ExprRef<'_>) -> Option<(bool, ExprId, &str)> {
    let ExprNode::Query {
        query: kind,
        binder,
        source,
        body,
    } = query.node()
    else {
        return None;
    };
    let all = match kind {
        fsl_forms::BinderQuery::Forall => true,
        fsl_forms::BinderQuery::Exists => false,
        _ => return None,
    };
    let ExprNode::Present(operand) = query.at(*body).node() else {
        return None;
    };
    let ExprNode::Name(name) = query.at(*operand).node() else {
        return None;
    };
    (name.segments.len() == 1 && name.name == *binder).then_some((all, *source, binder.as_str()))
}

/// Whether a place with a presence bit at `path` is one the timed
/// system holds the bit of: an `Option<Clock>` field, or an element of a
/// `Sequence<Option<Clock>>` field with a declared maximum, one bit for each
/// slot (FR-230 "Presence bit", FR-230-AC-41/42).
fn bit_path(path: &[ClockPlaceStep]) -> bool {
    match path {
        [ClockPlaceStep::Field(_)] => true,
        [ClockPlaceStep::Field(_), ClockPlaceStep::Slot(shape)] => {
            (shape.ordered() && !shape.unique() || shape.is_map()) && (*shape).max().is_some()
        }
        _ => false,
    }
}

fn slot_presence_path(path: &[ClockPlaceStep]) -> bool {
    matches!(
        path,
        [ClockPlaceStep::Field(_), ClockPlaceStep::Slot(shape)]
            if (shape.ordered() && !shape.unique() || shape.is_map()) && (*shape).max().is_some()
    )
}

/// The guarded places of `clocks` a predicate names `r.f` or `r.f.c`:
/// an `Option<Clock>` field of the object, or a clock case of its union
/// field.
pub(crate) fn presence_places(clocks: &[ClockFieldDraft]) -> Vec<PresencePlace> {
    clocks
        .iter()
        .filter(|clock| clock.guarded)
        .filter_map(|clock| {
            let (field, case, slot) = match clock.path.as_slice() {
                [ClockPlaceStep::Field(field)] if clock.bit => (field.clone(), None, false),
                [ClockPlaceStep::Field(field), ClockPlaceStep::Slot(_)]
                    if clock.bit || slot_presence_path(&clock.path) =>
                {
                    (field.clone(), None, true)
                }
                _ => {
                    let (field, case) = place_presence_key(&clock.path)?;
                    (field, case, false)
                }
            };
            Some(PresencePlace {
                owner: clock.owner.clone(),
                field,
                case,
                path: clock.path.clone(),
                slot,
            })
        })
        .collect()
}

/// The key an expression and an evaluation environment use for one guarded
/// clock path: its root object field, and an optional case key. Direct paths
/// retain their existing field/case form; deeper paths carry an opaque suffix
/// derived from their checked steps.
pub(super) fn place_presence_key(path: &[ClockPlaceStep]) -> Option<(String, Option<String>)> {
    let [ClockPlaceStep::Field(field), suffix @ ..] = path else {
        return None;
    };
    if suffix.is_empty() {
        return Some((field.clone(), None));
    }
    if suffix
        .iter()
        .any(|step| matches!(step, ClockPlaceStep::Slot(_)))
        || !suffix
            .iter()
            .any(|step| matches!(step, ClockPlaceStep::Union(_)))
    {
        return None;
    }
    if let [ClockPlaceStep::Union(case)] = suffix {
        return Some((field.clone(), Some(case.clone())));
    }
    Some((field.clone(), Some(format!("@clock-path:{suffix:?}"))))
}

/// The `urgent when` predicate S3 lowers to a checked expression node
/// (FSpec FR-322 "Timed-model nodes": an `urgency` of kind `when` references
/// its predicate): each alternative's data predicate typed at its own site
/// so that its nodes are located.
#[derive(Clone)]
pub(crate) struct UrgencyPredicate {
    /// Each alternative's site ([`urgency_site`]) with its data predicate's
    /// source spans, which locate the site.
    pub(crate) sites: Vec<(String, fsl_forms::ExpressionSpans)>,
    /// The predicate's expression node, once lowered.
    pub(crate) node: Option<NodeKey>,
}

impl DebugWith for UrgencyPredicate {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self { sites, node } = self;
        f.debug_struct("UrgencyPredicate")
            .field("sites", &sites)
            .field("node", &node.as_ref().map(|key| NodeKeyDebug(key, table)))
            .finish()
    }
}

impl std::fmt::Debug for UrgencyPredicate {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// The `Origin::TypeDeclaration` name of the data predicate of the
/// alternative `alternative` of the `urgent when` predicate at `index`
/// among the urgency declarations of the timed model `model`. Spaced, so it
/// names no declared type.
pub(crate) fn urgency_site(model: &str, index: usize, alternative: usize) -> String {
    format!("urgency {model} {index} {alternative}")
}

/// The checked nodes a timed model's guards, resets and time invariants
/// name, which S3 lowers for S4's clause nodes (FSpec FR-322 "Clause
/// nodes"): one [`GuardNodes`] for each guarded operation, one
/// [`ResetNodes`] for each reset, one [`InvariantNodes`] for each time
/// invariant, each in the order the model lists them.
#[derive(Default, Eq, PartialEq)]
pub struct TimedClauseNodes {
    /// The guards, in `TimedModelDraft::guards` order.
    pub guards: Vec<GuardNodes>,
    /// The resets, in `TimedModelDraft::resets` order, each postcondition's in
    /// source order.
    pub resets: Vec<ResetNodes>,
    /// The time invariants, in `TimedModelDraft::invariants` order.
    pub invariants: Vec<InvariantNodes>,
}

filament_semantic_value::debug_with_struct!(TimedClauseNodes, "TimedClauseNodes" { guards: with, resets: with, invariants: with });

/// The nodes of one operation's guard.
#[derive(Eq, PartialEq)]
pub struct GuardNodes {
    /// The operation's no-point `state`/`operation_anchor` node.
    pub operation: NodeKey,
    /// The point-qualified `operation_anchor` of a point-bound guard (FSpec
    /// FR-342-AC-13), its final `point_anchor` binding.
    pub point_anchor: Option<NodeKey>,
    /// The guarding preconditions' declaration span.
    pub span: Span,
    /// The parts, in the precondition's disjunctive-form order.
    pub parts: Vec<PartNodes>,
}

impl DebugWith for GuardNodes {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            operation,
            point_anchor,
            span,
            parts,
        } = self;
        f.debug_struct("GuardNodes")
            .field("operation", &NodeKeyDebug(operation, table))
            .field(
                "point_anchor",
                &point_anchor.as_ref().map(|key| NodeKeyDebug(key, table)),
            )
            .field("span", &span)
            .field("parts", &With(parts, table))
            .finish()
    }
}

impl std::fmt::Debug for GuardNodes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// The nodes of one guard part.
#[derive(Eq, PartialEq)]
pub struct PartNodes {
    /// The part's Boolean `expression` node.
    pub predicate: NodeKey,
    /// The typed slot parameters quantified by this part, in slot order.
    pub binders: Vec<NodeKey>,
    /// The quantifier of an admitted atomic unbounded family.
    pub quantifier: Option<fsl_forms::QuantifierKind>,
    /// The part's constraints, in source order.
    pub constraints: Vec<ConstraintNodes>,
}

impl DebugWith for PartNodes {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            predicate,
            binders,
            quantifier,
            constraints,
        } = self;
        let mut debug = f.debug_struct("PartNodes");
        debug
            .field("predicate", &NodeKeyDebug(predicate, table))
            .field("binders", &NodeList(binders.iter(), table))
            .field("constraints", &constraints);
        if quantifier.is_some() {
            debug.field("quantifier", quantifier);
        }
        debug.finish()
    }
}

impl std::fmt::Debug for PartNodes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// The nodes of one clock constraint.
#[derive(Eq, PartialEq)]
pub struct ConstraintNodes {
    /// What it constrains.
    pub target: ConstraintTargetNodes,
    /// The comparison.
    pub comparison: ClockOp,
    /// The bound, in the model's unit.
    pub bound: Rational,
    /// The constraint's span as written.
    pub span: Span,
}

filament_semantic_value::debug_with_struct!(ConstraintNodes, "ConstraintNodes" { target: with, comparison: plain, bound: plain, span: plain });

impl ConstraintNodes {
    /// An exact copy, its bound copied under `exact`.
    pub(crate) fn copy(&self, exact: Exact<'_>) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            target: self.target.clone(),
            comparison: self.comparison,
            bound: exact.copy_rational(&self.bound)?,
            span: self.span,
        })
    }
}

/// What a clock constraint constrains.
#[derive(Clone, Eq, PartialEq)]
pub enum ConstraintTargetNodes {
    /// The clock of place `clock` of the owner term's object.
    Place {
        /// The place.
        clock: ClockId,
        /// The owner term's node.
        owner: NodeKey,
        /// One term node for each slot step of the place's path.
        slots: Vec<NodeKey>,
    },
    /// The clock an operation's `Clock` parameter binds.
    Parameter {
        /// The operation's no-point `state`/`operation_anchor` node.
        operation: NodeKey,
        /// The parameter's declared name.
        parameter: String,
    },
}

impl DebugWith for ConstraintTargetNodes {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Place {
                clock,
                owner,
                slots,
            } => f
                .debug_struct("Place")
                .field("clock", &clock)
                .field("owner", &NodeKeyDebug(owner, table))
                .field("slots", &NodeList(slots.iter(), table))
                .finish(),
            Self::Parameter {
                operation,
                parameter,
            } => f
                .debug_struct("Parameter")
                .field("operation", &NodeKeyDebug(operation, table))
                .field("parameter", &parameter)
                .finish(),
        }
    }
}

impl std::fmt::Debug for ConstraintTargetNodes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// The nodes of one reset.
#[derive(Eq, PartialEq)]
pub struct ResetNodes {
    /// The operation's no-point `state`/`operation_anchor` node.
    pub operation: NodeKey,
    /// The point-qualified `operation_anchor` of a point-bound reset (FSpec
    /// FR-342-AC-13), its final `point_anchor` binding.
    pub point_anchor: Option<NodeKey>,
    /// What it resets.
    pub target: ResetTargetNodes,
    /// The value, in the model's unit.
    pub value: Rational,
    /// The reset's span as written.
    pub span: Span,
}

impl DebugWith for ResetNodes {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            operation,
            point_anchor,
            target,
            value,
            span,
        } = self;
        f.debug_struct("ResetNodes")
            .field("operation", &NodeKeyDebug(operation, table))
            .field(
                "point_anchor",
                &point_anchor.as_ref().map(|key| NodeKeyDebug(key, table)),
            )
            .field("target", &With(target, table))
            .field("value", &value)
            .field("span", &span)
            .finish()
    }
}

impl std::fmt::Debug for ResetNodes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// What a reset writes.
#[derive(Clone, Eq, PartialEq)]
pub enum ResetTargetNodes {
    /// The clock of place `clock` of the owner term's object, at each slot
    /// the binders select where the condition holds.
    Place {
        /// The place.
        clock: ClockId,
        /// The owner term's node.
        owner: NodeKey,
        /// One term node for each slot step of the place's path.
        slots: Vec<NodeKey>,
        /// The `parameter` nodes the reset quantifies, each one of `slots`.
        binders: Vec<NodeKey>,
        /// The Boolean `expression` node of the condition.
        condition: NodeKey,
    },
    /// The clock an operation's `Clock` parameter binds.
    Parameter {
        /// The parameter's declared name.
        parameter: String,
    },
}

impl DebugWith for ResetTargetNodes {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Place {
                clock,
                owner,
                slots,
                binders,
                condition,
            } => f
                .debug_struct("Place")
                .field("clock", &clock)
                .field("owner", &NodeKeyDebug(owner, table))
                .field("slots", &NodeList(slots.iter(), table))
                .field("binders", &NodeList(binders.iter(), table))
                .field("condition", &NodeKeyDebug(condition, table))
                .finish(),
            Self::Parameter { parameter } => f
                .debug_struct("Parameter")
                .field("parameter", &parameter)
                .finish(),
        }
    }
}

impl std::fmt::Debug for ResetTargetNodes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// The nodes of one time invariant.
#[derive(Eq, PartialEq)]
pub struct InvariantNodes {
    /// The Boolean `expression` node where the bounds hold.
    pub predicate: NodeKey,
    /// The typed slot parameters that scope this invariant, in path order.
    pub binders: Vec<NodeKey>,
    /// The upper bounds, in declared order.
    pub bounds: Vec<ConstraintNodes>,
    /// The declaration's span.
    pub span: Span,
}

impl DebugWith for InvariantNodes {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            predicate,
            binders,
            bounds,
            span,
        } = self;
        f.debug_struct("InvariantNodes")
            .field("predicate", &NodeKeyDebug(predicate, table))
            .field("binders", &NodeList(binders.iter(), table))
            .field("bounds", &bounds)
            .field("span", &span)
            .finish()
    }
}

impl std::fmt::Debug for InvariantNodes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// The `Origin::TypeDeclaration` name of the data predicate of part `part`
/// of the guard at `guard` among the guards of the timed model `model`.
/// Spaced, so it names no declared type.
pub(crate) fn guard_part_site(model: &str, guard: usize, part: usize) -> String {
    format!("timed {model} guard {guard} part {part}")
}

/// The `Origin::TypeDeclaration` name of the data predicate of the
/// alternative `alternative` of the time invariant at `invariant` among the
/// invariants of the timed model `model`. Spaced, so it names no declared
/// type.
pub fn invariant_site(model: &str, invariant: usize, alternative: usize) -> String {
    format!("timed {model} invariant {invariant} {alternative}")
}

/// The site of an authored clock selector retained after its comparison
/// has been cut from the clause's data predicate.
pub(crate) fn clock_selector_site(owner: &EffectiveId, span: Span) -> String {
    let original = owner.original();
    format!(
        "timed {} {} selector {} {}",
        original.package(),
        original.node(),
        span.start,
        span.end,
    )
}

fn retain_selector_sites(
    sites: &mut Vec<(String, fsl_forms::ExpressionSpans)>,
    owner: &EffectiveId,
    constraints: &[ClockConstraintDraft],
) {
    for span in constraints
        .iter()
        .flat_map(|constraint| constraint.site.selector_spans())
    {
        if let Ok(spans) = fsl_forms::ExpressionSpans::new(*span) {
            sites.push((clock_selector_site(owner, *span), spans));
        }
    }
}

/// The root location of the predicate site `site`.
pub(crate) fn site_location(site: &str) -> filament_semantic_value::location::ExpressionLocation {
    filament_semantic_value::location::ExpressionLocation::root(
        filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
            name: site.to_owned(),
        },
    )
}

/// One guard part before its data predicate is typed.
#[derive(Default)]
struct PartDraft {
    data: Option<ExpressionForm>,
    /// Each `Option<Clock>` place's presence the part requires, and whether
    /// present.
    presences: Vec<(ClockId, bool)>,
    /// Each element the data predicate reads, with its quantifier's span.
    elements: Vec<(ClockElementBinding, Span)>,
    /// Each element place whose presence the part requires, and whether
    /// present (FR-930 "Shared binder").
    element_presences: Vec<(ClockId, ClockElementBinding, bool)>,
    empty_collection_branch: bool,
    clocks: Vec<ClockConstraintDraft>,
    /// Each quantifier family the part conjoins: its field, whether every
    /// slot must enable a part, and its template parts.
    family_names: Vec<String>,
    families: Vec<(Vec<String>, bool, Vec<PartDraft>)>,
}

impl Drop for PartDraft {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        // Quantifier families nest as deep as the guard does: drop the parts
        // from an explicit stack, not one native frame per level.
        drop_children(self, |part, pending| {
            for (_, _, parts) in part.families.drain(..) {
                pending.extend(parts);
            }
        });
    }
}

/// An unbounded quantifier's body read at [`ClockSlotRef::Family`]:
/// the family of its entries indexed by size (FR-230 "Quantified reads").
#[derive(Debug)]
struct FamilyDraft {
    binder: String,
    forall: bool,
    path: Vec<String>,
    positive: Dnf,
    negative: Dnf,
}

/// A predicate over the model's state object, before it is typed.
struct PredicateDraft {
    context: EffectiveId,
    population: Option<PopulationDomain>,
    predicate: ExpressionForm,
}

enum UrgencyDraft {
    When {
        name: String,
        span: Span,
        /// The declaring source unit, whose model aliases the predicate's
        /// type names resolve through (FR-480).
        source_owner: Option<RawSourceRef>,
        alternatives: Vec<AlternativeDraft>,
    },
    Operation {
        name: String,
        span: Span,
        operation: DeclarationKey,
        operation_name: String,
    },
}

struct InvariantDraft {
    name: String,
    /// The declaring source unit, whose model aliases the predicate's type
    /// names resolve through (FR-480); `None` for a package `max` bound.
    source_owner: Option<RawSourceRef>,
    alternatives: Vec<AlternativeDraft>,
    bounds: Vec<ClockConstraintDraft>,
    binders: Vec<ClockElementBinding>,
    span: Span,
    from_bound: bool,
}

/// A [`CheckedClockAlternative`] before its data predicate is typed.
struct AlternativeDraft {
    presences: Vec<(ClockId, bool)>,
    predicate: PredicateDraft,
}

struct ModelDraft {
    model: String,
    model_node: NodeKey,
    clocks: Vec<ClockFieldDraft>,
    clock_parameters: Vec<CheckedClockParameterRange>,
    dimensions: Vec<(EffectiveId, Option<u64>)>,
    /// Each guarded precondition, by its index among the unit's state clauses.
    guards: Vec<(usize, Vec<PartDraft>)>,
    resets: Vec<ResetsDraft>,
    invariants: Vec<InvariantDraft>,
    urgency: Vec<UrgencyDraft>,
}

/// One reset before the data predicate of its slot selection is typed.
struct ResetDraft {
    clock: ClockId,
    value: Rational,
    span: Span,
    /// The collection field, the element's parameter name, its binder as
    /// written and the data predicate over it, of a reset by selection.
    selection: Option<SelectionDraft>,
    /// The `Clock` parameter's position, of a reset of one.
    parameter: Option<usize>,
    /// The literal slot of each collection level of a reset of a selected
    /// element, outermost first (`self.ts[0].ys[1] = 0 ms`).
    slots: Vec<SlotTerm>,
}

/// One literal slot a selector `p[i]` names, with the collection it selects
/// from and the span of the index as written.
#[derive(Clone, Debug)]
struct SlotTerm {
    value: u64,
    span: Span,
    /// The collection's place key: its field names and the literal slots
    /// above it.
    collection: Vec<String>,
}

impl ResetDraft {
    /// A reset of one clock.
    fn single(clock: ClockId, value: Rational, span: Span) -> Self {
        Self {
            clock,
            value,
            span,
            selection: None,
            parameter: None,
            slots: Vec::new(),
        }
    }
}

/// One `Clock` parameter of a clause's operation (FR-230 "Operation
/// parameters"): its position among the operation's declared parameters,
/// its name and its range, the clock fields whose places an instance binds
/// it to.
#[derive(Clone, Debug)]
struct ClockParameter {
    position: usize,
    name: String,
    range: Vec<ClockId>,
    /// The fields of `range` the frame names for the receiver only.
    receiver: Vec<ClockId>,
}

/// The resets of one postcondition before they are typed.
struct ResetsDraft {
    clause: String,
    /// The postcondition's index among the unit's state clauses.
    index: usize,
    /// The postcondition's declaration span.
    span: Span,
    /// The execution point the postcondition is bound to.
    point: Option<AcceptedPoint>,
    operation: ClauseOperation,
    context: EffectiveId,
    resets: Vec<ResetDraft>,
    writes: Vec<(CheckedClockCollectionWrite, Span)>,
    drops: Vec<ClockId>,
    /// Each drop's span, beside `drops`.
    drop_spans: Vec<Span>,
    requires: Vec<(ClockId, bool)>,
    /// Each requirement's span, beside `requires`.
    require_spans: Vec<Span>,
}

/// A reset by selection before its condition is typed.
struct SelectionDraft {
    /// The path of field names from the receiver to the collection.
    path: Vec<String>,
    /// The parameter name the condition reads the element by.
    name: String,
    /// The binder as written.
    binder: String,
    /// The condition, with its span; `None` selects every held slot.
    condition: Option<(ExpressionForm, Span)>,
}

/// What [`prepare`] read out of a unit: one draft per dense time source.
pub(crate) struct TimedDrafts {
    models: Vec<ModelDraft>,
}

/// What [`prepare`] reads.
pub(crate) struct Inputs<'a> {
    pub(crate) models: &'a [AdmittedModel],
    pub(crate) types: &'a TypeEnvironment,
    pub(crate) time_sources: &'a [ModelTimeSource],
    pub(crate) timed_forms: &'a [TimedDeclaration],
    /// Each declaration's source unit, by declared name (FR-480).
    pub(crate) source_owners: &'a BTreeMap<String, RawSourceRef>,
    /// Each unit's model aliases bound to their packages (FR-480).
    pub(crate) spellings: &'a super::model_spelling::ModelSpellings,
    /// The unit's clock-reading declarations (FR-230 "Clock-reading
    /// declarations").
    pub(crate) clock_reading: &'a [super::assemble::ClockReadingDeclaration],
    /// The unit's operation bodies, which S3 does not type: a call of a
    /// clock-reading declaration in one is refused here.
    pub(crate) operation_bodies: &'a [super::OperationBodyDeclaration],
    pub(crate) units: &'a TimeUnits,
    pub(crate) rational_bits: u64,
    /// The package's expression-node limit, which bounds each guard's
    /// disjunctive form.
    pub(crate) nodes: u64,
    /// Each selected model alias's declaration span, which locates a clock
    /// field of an untimed model that no clause reads.
    pub(crate) model_spans: &'a std::collections::BTreeMap<String, Span>,
    /// The source region a span of the unit names.
    pub(crate) locate: &'a dyn Fn(Span) -> Option<SourceRegion>,
    /// The stage's bounded exact arithmetic and the cancellation it observes.
    pub(crate) exact: Exact<'a>,
}

/// `cause`, located by the span it carries.
fn refusal(cause: CheckCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: filament_semantic_value::location::ExpressionLocation::root(
            filament_semantic_value::location::ExpressionOwner::Expression,
        ),
        cause: Box::new(cause),
    }
}

/// The clocks of one model and how its quantities convert.
struct Clocks<'a> {
    model: &'a AdmittedModel,
    fields: Vec<ClockFieldDraft>,
    units: &'a TimeUnits,
    target: Option<TimeScale>,
    rational_bits: u64,
    /// The unit's clock-reading declarations, whose calls read clocks.
    declarations: &'a reading::Declarations<'a>,
    /// The stage's bounded exact arithmetic.
    exact: Exact<'a>,
}

impl Clocks<'_> {
    /// The clock place the path `self.f.g…` reads at `id` of `form`, for a
    /// clause about `context`.
    fn read(&self, form: &ExpressionForm, id: ExprId, context: &EffectiveId) -> Option<ClockId> {
        // `value(self.v)` reads an `Option<Clock>`'s clock; `self.v` alone
        // is its option, no clock.
        let (path, bit) = match form.expression.get(id)?.node() {
            ExprNode::Value(operand) => (self_path(form, *operand)?, true),
            _ => (self_path(form, id)?, false),
        };
        self.fields
            .iter()
            .position(|clock| {
                same_place(&clock.path, &path)
                    && clock.guarded == bit
                    && self.model.conforms(context.clone(), clock.owner.clone())
            })
            .map(ClockId::from_index)
    }

    /// The clock place of an element selected by literal positions,
    /// `self.ts[0].ys[1]`, with the slot each selector names (FR-230
    /// "Selection"); `None` when `id` selects no element by literals.
    #[implements("FR-230-AC-67")]
    fn selected(
        &self,
        form: &ExpressionForm,
        id: ExprId,
        context: &EffectiveId,
    ) -> Option<(ClockId, Vec<SlotTerm>)> {
        let (path, slots) = selection_path(form, id)?;
        self.fields
            .iter()
            .position(|clock| {
                same_place(&clock.path, &path)
                    && !clock.guarded
                    && self.model.conforms(context.clone(), clock.owner.clone())
            })
            .map(|at| (ClockId::from_index(at), slots))
    }

    /// A literal positional clock read whose slot presence can be justified
    /// by collection size. A map key needs evidence for that key itself.
    #[implements("FR-230-AC-69")]
    fn positional_read(
        &self,
        form: &ExpressionForm,
        id: ExprId,
        context: &EffectiveId,
    ) -> Option<(ClockId, Vec<SlotTerm>)> {
        let (clock, slots) = self.selected(form, id, context)?;
        self.fields[clock.index()]
            .path
            .iter()
            .all(|step| match step {
                ClockPlaceStep::Slot(shape) => shape.ordered() && !shape.is_map(),
                _ => true,
            })
            .then_some((clock, slots))
    }

    /// The `Option<Clock>` place the path `self.v` names at `id` of `form`,
    /// for a clause about `context`: the option, read by `present`, written
    /// by a reset or `absent` (FR-230 "Presence bit").
    fn option(&self, form: &ExpressionForm, id: ExprId, context: &EffectiveId) -> Option<ClockId> {
        let path = self_path(form, id)?;
        self.fields
            .iter()
            .position(|clock| {
                clock.guarded
                    && same_place(&clock.path, &path)
                    && self.model.conforms(context.clone(), clock.owner.clone())
            })
            .map(ClockId::from_index)
    }

    /// The collection operand of `id` of `form` when it is `forall(e in
    /// r.q: present(e))` or `exists(e in r.q: present(e))`, `q` a
    /// `Sequence<Option<Clock>>` field of some object type of the model.
    fn slot_presences(&self, form: &ExpressionForm, id: ExprId) -> Option<ExprId> {
        slot_presence_query(form.expression.at(id))
            .and_then(|(_, source, _)| self.bit_slots(form, source).then_some(source))
    }

    /// Whether `source` of `form` is `r.q`, `q` a `Sequence<Option<Clock>>`
    /// or a bounded `Map<K, Clock>` field of some object type of the model:
    /// a map's membership supplies the presence of its slots.
    fn bit_slots(&self, form: &ExpressionForm, source: ExprId) -> bool {
        let Some(ExprNode::Field { field, .. }) =
            form.expression.get(source).map(|node| node.node())
        else {
            return false;
        };
        self.fields.iter().any(|clock| {
            matches!(clock.path.as_slice(),
                [ClockPlaceStep::Field(name), ClockPlaceStep::Slot(shape)]
                    if name == field && (clock.bit || shape.is_map() && (*shape).max().is_some()))
        })
    }

    /// Whether `id` of `form` is `forall(e in r.q: B)` or `exists(..)`
    /// over a `Sequence<Option<Clock>>` whose body `B` reads `present(e)`
    /// other than as the whole body: a presence read of the elements this
    /// slice does not read yet (SR-1763001 FND-003).
    fn slot_presence_body(&self, form: &ExpressionForm, id: ExprId) -> bool {
        let Some(ExprNode::Query {
            query: fsl_forms::BinderQuery::Forall | fsl_forms::BinderQuery::Exists,
            binder,
            source,
            body,
        }) = form.expression.get(id).map(|node| node.node())
        else {
            return false;
        };
        if !self.bit_slots(form, *source) {
            return false;
        }
        let is_binder = |at: ExprId| {
            matches!(form.expression.get(at).map(|node| node.node()),
                Some(ExprNode::Name(name)) if name.segments.len() == 1 && name.name == *binder)
        };
        let mut presence = false;
        // The binder as the operand of a comparison, a clock constraint of
        // the element; any other read of it is not read yet.
        let mut constrained = false;
        let mut other_read = false;
        let mut pending = vec![*body];
        while let Some(at) = pending.pop() {
            let Some(node) = form.expression.get(at).map(|node| node.node()) else {
                continue;
            };
            match node {
                ExprNode::Present(operand) if is_binder(*operand) => presence = true,
                ExprNode::Binary {
                    operator:
                        BinaryOperator::Less
                        | BinaryOperator::LessOrEqual
                        | BinaryOperator::Greater
                        | BinaryOperator::GreaterOrEqual
                        | BinaryOperator::Equal
                        | BinaryOperator::NotEqual,
                    left,
                    right,
                } => {
                    for side in [*left, *right] {
                        if is_binder(side) {
                            constrained = true;
                        } else {
                            pending.push(side);
                        }
                    }
                }
                _ if is_binder(at) => other_read = true,
                _ => pending.extend(node.children()),
            }
        }
        // A body that also constrains the binder's clock (`present(e)
        // implies e >= 1 ms`) is a quantified guard part read at each slot
        // of a bounded collection (FR-930 "Shared binder"); only the
        // unbounded family is still a presence read this slice does not
        // take.
        let bounded = matches!(
            form.expression.get(*source).map(|node| node.node()),
            Some(ExprNode::Field { field, .. })
                if self.fields.iter().any(|clock| matches!(clock.path.as_slice(),
                    [ClockPlaceStep::Field(name), ClockPlaceStep::Slot(shape)]
                        if name == field && (*shape).max().is_some()))
        );
        presence && !(constrained && !other_read && bounded)
    }

    /// Whether `id` of `form` is `r.f`, `f` an `Option<Clock>` field, or
    /// `r.f.c`, `c` a clock case of the union field `f`, of some object
    /// type of the model.
    fn names_guarded(&self, form: &ExpressionForm, id: ExprId) -> bool {
        if self_path(form, id).is_some_and(|path| {
            self.fields
                .iter()
                .any(|clock| clock.guarded && same_place(&clock.path, &path))
        }) {
            return true;
        }
        let Some(ExprNode::Field { operand, field, .. }) =
            form.expression.get(id).map(|node| node.node())
        else {
            return false;
        };
        let union = match form.expression.get(*operand).map(|node| node.node()) {
            Some(ExprNode::Field { field: union, .. }) => Some(union),
            _ => None,
        };
        self.fields.iter().any(|clock| {
            clock.guarded
                && match clock.path.as_slice() {
                    [ClockPlaceStep::Field(name)] => name == field,
                    [ClockPlaceStep::Field(name), ClockPlaceStep::Union(case)] => {
                        case == field && union == Some(name)
                    }
                    _ => false,
                }
        })
    }

    /// Whether the path `self.f…` at `id` of `form` is a value holding clock
    /// places below it: a clock-bearing record or union value.
    fn bears(&self, form: &ExpressionForm, id: ExprId, context: &EffectiveId) -> bool {
        self_path(form, id).is_some_and(|path| self.bears_path(&path, context))
    }

    /// Whether this path ends at the collection immediately enclosing a clock.
    #[implements("FSpec-FR-772-AC-5")]
    fn names_slot_domain(&self, form: &ExpressionForm, id: ExprId, context: &EffectiveId) -> bool {
        let Some(path) = slot_domain_path(form, id).or_else(|| self_path(form, id)) else {
            return false;
        };
        self.fields.iter().any(|clock| {
            let Some((ClockPlaceStep::Slot(_), prefix)) = clock.path.split_last() else {
                return false;
            };
            same_place(prefix, &path) && self.model.conforms(context.clone(), clock.owner.clone())
        })
    }

    /// Whether `path` (its slots open) is a clock place of an object of type
    /// `context`, or a clock-bearing value: a clock place lies at or below
    /// it.
    fn reaches(&self, path: &[ClockPlaceStep], context: &EffectiveId) -> bool {
        self.fields.iter().any(|clock| {
            clock.path.len() >= path.len()
                && same_place(&clock.path[..path.len()], path)
                && self.model.conforms(context.clone(), clock.owner.clone())
        })
    }

    /// Whether the value an object of type `context` holds at `path` is
    /// clock-bearing: a clock place lies strictly below it.
    fn bears_path(&self, path: &[ClockPlaceStep], context: &EffectiveId) -> bool {
        self.fields.iter().any(|clock| {
            strictly_below(&clock.path, path)
                && self.model.conforms(context.clone(), clock.owner.clone())
        })
    }

    /// Whether node `id` of `form` reads a clock through a path other than
    /// `self`, `o.x`: a read no clock constraint admits (FR-230). The field
    /// is looked up on the operand's object type; when that type is not
    /// known, `.x` reads a clock when every package field named `x` is one.
    #[implements("FR-230-AC-11")]
    #[implements("FR-230-AC-54")]
    fn foreign(
        &self,
        form: &ExpressionForm,
        id: ExprId,
        context: &EffectiveId,
        parents: &[Option<ExprId>],
    ) -> bool {
        let Some(ExprNode::Field { operand, field, .. }) =
            form.expression.get(id).map(|n| n.node())
        else {
            return false;
        };
        if matches!(
            form.expression.get(*operand).map(|n| n.node()),
            Some(ExprNode::SelfRef)
        ) {
            return false;
        }
        match self.object_of(form, *operand, context, parents) {
            Some(object) => self.model.clock_field(object, field).is_some(),
            None => self.model.names_only_clocks(field),
        }
    }

    /// The object type node `id` of `form` denotes an object of, when it is
    /// `self` or the binder of an enclosing query over `allInstances<T>`.
    fn object_of(
        &self,
        form: &ExpressionForm,
        id: ExprId,
        context: &EffectiveId,
        parents: &[Option<ExprId>],
    ) -> Option<EffectiveId> {
        let name = match form.expression.get(id)?.node() {
            ExprNode::SelfRef => return Some(context.clone()),
            ExprNode::Name(name) if name.segments.len() == 1 => name.name.as_str(),
            _ => return None,
        };
        // The nearest enclosing binding of `name` whose scope holds `id`.
        let mut child = id;
        while let Some(parent) = parents.get(child.index()).copied().flatten() {
            let (binder, source) = match form.expression.get(parent)?.node() {
                ExprNode::Query { binder, source, .. }
                | ExprNode::Count { binder, source, .. }
                | ExprNode::Sum { binder, source, .. } => (binder.as_str(), Some(*source)),
                ExprNode::Accumulate {
                    binder,
                    accumulator,
                    source,
                    ..
                } => {
                    if accumulator == name && *source != child {
                        return None;
                    }
                    (binder.as_str(), Some(*source))
                }
                ExprNode::Let { name: bound, .. } | ExprNode::Seq { binder: bound, .. } => {
                    (bound.as_str(), None)
                }
                ExprNode::Population { binder, .. } => (binder.as_str(), None),
                _ => ("", None),
            };
            if binder == name && source != Some(child) {
                let ExprNode::AllInstances { target, .. } = form.expression.get(source?)?.node()
                else {
                    return None;
                };
                let TypeFormHead::Name(written) = &target.head else {
                    return None;
                };
                return self.model.object_type_named(written);
            }
            child = parent;
        }
        None
    }

    /// The exact value of the time quantity `quantity`, in the model's unit.
    fn quantity(&self, quantity: &QuantityForm) -> Result<Rational, TemporalCause> {
        let magnitude =
            super::probabilistic::exact_value(&quantity.magnitude, self.rational_bits, self.exact)
                .map_err(|fault| match fault {
                    super::probabilistic::ExactFault::Stopped(stop) => TemporalCause::Stopped(stop),
                    super::probabilistic::ExactFault::ZeroDenominator
                    | super::probabilistic::ExactFault::AboveCeiling { .. } => {
                        TemporalCause::ClockBoundNotConstant {
                            span: quantity.span,
                        }
                    }
                })?;
        let Some(target) = &self.target else {
            return Err(TemporalCause::ClockBoundNotConstant {
                span: quantity.span,
            });
        };
        let value = self
            .units
            .convert(&magnitude, &quantity.unit.name, target, self.exact)
            .map_err(|cause| {
                if let super::refusal::TimeUnitCause::Stopped(stop) = cause {
                    return TemporalCause::Stopped(stop);
                }
                // A unit of another time dimension refuses at the constant;
                // a unit that is no time unit, at the unit.
                let span = if matches!(
                    cause,
                    super::refusal::TimeUnitCause::OtherTimeDimension { .. }
                ) {
                    quantity.span
                } else {
                    quantity.unit.span
                };
                TemporalCause::TimeQuantity {
                    cause: Box::new(cause),
                    span,
                }
            })?;
        if value.numerator().is_negative() {
            return Err(TemporalCause::NegativeClockConstant {
                span: quantity.span,
            });
        }
        Ok(value)
    }
}

/// The clock fields of `model`'s clock places.
pub(crate) fn clock_fields(model: &AdmittedModel) -> Vec<ClockFieldDraft> {
    AdmittedModel::clock_places(model)
        .iter()
        .map(|place| ClockFieldDraft {
            owner: place.owner.clone(),
            field: place.field.clone(),
            name: place.name(),
            path: place.path.clone(),
            aliases: place.aliases.clone(),
            bit: place.bit,
            guarded: place.bit || place.case || slot_presence_path(&place.path),
            rows: place.rows(),
        })
        .collect()
}

/// FSpec FR-430: the span of the first clock read in `form`, an expression
/// about an object of `model`'s type `context`, by FR-230's reading of the
/// clock places of the object: `self.x` for a clock place `x`, a
/// clock-bearing value read whole, a call of one of `clock_reading`, or a
/// clock read through another object; never a data field of a
/// clock-bearing record (`self.t.n`), nor a field that is a clock of no
/// place of the object. `None` when it reads none.
pub(crate) fn first_clock_read(
    form: &ExpressionForm,
    model: &AdmittedModel,
    models: &[AdmittedModel],
    clock_reading: &[super::assemble::ClockReadingDeclaration],
    scope: &super::check::Scope,
    context: &EffectiveId,
    exact: Exact<'_>,
) -> Option<Span> {
    let units = TimeUnits::default();
    let declarations = reading::Declarations::new(
        clock_reading,
        models,
        scope.model_spellings(),
        scope.source_owners(),
    );
    let clocks = Clocks {
        model,
        fields: clock_fields(model),
        units: &units,
        target: None,
        rational_bits: 0,
        declarations: &declarations,
        exact,
    };
    Located::of(form, &clocks, context)?.first(form.expression.root_id())
}

/// [`first_clock_read`] for a claim expression whose object is the binder
/// `binder` (the claim's `over` or `on each` binder), not `self`: each free occurrence of the binder reads as
/// `self` (FSpec FR-420 "Windows on an idle tail" names the claim predicates
/// and guards that read a clock).
#[expect(
    clippy::too_many_arguments,
    reason = "the reading inputs of first_clock_read and the binder that reads as self"
)]
pub(crate) fn first_clock_read_of_binder(
    form: &ExpressionForm,
    binder: Option<&str>,
    model: &AdmittedModel,
    models: &[AdmittedModel],
    clock_reading: &[super::assemble::ClockReadingDeclaration],
    scope: &super::check::Scope,
    context: &EffectiveId,
    exact: Exact<'_>,
) -> Option<Span> {
    let Some(binder) = binder else {
        return first_clock_read(form, model, models, clock_reading, scope, context, exact);
    };
    let names = BTreeSet::from([binder]);
    let root = form.expression.root_id();
    let leaves: BTreeMap<ExprId, ExprNode> =
        reading::free_occurrences(&form.expression, root, &names)
            .into_iter()
            .map(|(id, _)| (id, ExprNode::SelfRef))
            .collect();
    let rebound = form.cut(root, &leaves)?;
    first_clock_read(
        &rebound,
        model,
        models,
        clock_reading,
        scope,
        context,
        exact,
    )
}

/// One convex part of a claim predicate that reads a clock: its data
/// predicate over the claim's `over` binder, `None` for `true`, and its
/// atomic constraints over that object's own clocks.
pub(crate) struct ClaimPartDraft {
    pub(crate) data: Option<ExpressionForm>,
    pub(crate) clocks: Vec<ClockConstraintDraft>,
}

/// What [`claim_clock_parts`] reads: a claim expression, the `over` binder
/// it reads its object by, and the object's timed model.
pub(crate) struct ClaimClockInput<'a> {
    pub(crate) form: &'a ExpressionForm,
    pub(crate) binder: &'a str,
    /// The binder's object type.
    pub(crate) context: &'a EffectiveId,
    /// The model alias, as a refusal names it.
    pub(crate) alias: &'a str,
    pub(crate) model: &'a AdmittedModel,
    pub(crate) models: &'a [AdmittedModel],
    pub(crate) clock_reading: &'a [super::assemble::ClockReadingDeclaration],
    pub(crate) scope: &'a super::check::Scope,
    pub(crate) units: &'a TimeUnits,
    /// The model's time source, `None` for an untimed model.
    pub(crate) source: Option<&'a ModelTimeSource>,
    pub(crate) rational_bits: u64,
    pub(crate) nodes: u64,
    pub(crate) locate: &'a dyn Fn(Span) -> Option<SourceRegion>,
}

/// FSpec FR-322 "Clock-reading predicate expression", FR-230 "Clock
/// constraints and guards": the disjunctive form of a claim predicate that
/// reads a clock, one part for each disjunct. `None` when it reads none.
///
/// A part constrains the `over` object's own clocks. A read through another
/// object or a collection, or a presence read, is not checked yet; a
/// disjunct that constrains no clock has no package form.
#[implements("FR-254-AC-14", "FR-254-AC-15")]
#[implements("FR-254-AC-18")]
#[implements("FR-254-AC-19")]
pub(crate) fn claim_clock_parts(
    input: &ClaimClockInput<'_>,
    exec: &mut StageExec,
) -> Result<Option<Vec<ClaimPartDraft>>, CheckCause> {
    let form = input.form;
    let exact = Exact::new(exec.bounds(), exec.storage());
    let Some(read) = first_clock_read_of_binder(
        form,
        Some(input.binder),
        input.model,
        input.models,
        input.clock_reading,
        input.scope,
        input.context,
        exact,
    ) else {
        return Ok(None);
    };
    let not_checked = || CheckCause::TimedNotChecked {
        construct: TimedConstruct::ClockReadingPredicate,
        span: read,
    };
    // A `clock_predicate` constrains a `time dense` model's clocks.
    if !input
        .source
        .is_some_and(|source| matches!(source.source, TimeSourceKind::Dense))
    {
        return Err(not_checked());
    }
    let root = form.expression.root_id();
    let names = BTreeSet::from([input.binder]);
    // The binder reads as `self`, so an authored `self` would be taken for
    // it; a claim predicate has none.
    if form
        .expression
        .iter()
        .any(|node| matches!(node.node(), ExprNode::SelfRef))
    {
        return Err(not_checked());
    }
    let occurrences = reading::free_occurrences(&form.expression, root, &names);
    let Some(written) = occurrences
        .first()
        .and_then(|(id, _)| form.expression.get(*id))
        .map(|node| node.node().clone())
    else {
        return Err(not_checked());
    };
    let leaves: BTreeMap<ExprId, ExprNode> = occurrences
        .into_iter()
        .map(|(id, _)| (id, ExprNode::SelfRef))
        .collect();
    let rebound = form.cut(root, &leaves).ok_or_else(not_checked)?;
    let declarations = reading::Declarations::new(
        input.clock_reading,
        input.models,
        input.scope.model_spellings(),
        input.scope.source_owners(),
    );
    let target = match input.source {
        Some(source) => match input.units.target(&source.unit, exact) {
            Ok(target) => target,
            Err(super::refusal::TimeUnitCause::Stopped(stop)) => {
                return Err(CheckCause::Stopped(stop));
            }
            Err(_) => None,
        },
        None => None,
    };
    let clocks = Clocks {
        model: input.model,
        fields: clock_fields(input.model),
        units: input.units,
        target,
        rational_bits: input.rational_bits,
        declarations: &declarations,
        exact,
    };
    let located = Located::of(&rebound, &clocks, input.context).ok_or_else(not_checked)?;
    if located.data_presence.contains(&true) {
        return Err(not_checked());
    }
    let mut budget = PartBudget {
        limit: input.nodes,
        used: 0,
        exact,
        locate: input.locate,
    };
    // A read the guard reading cannot place is a misused clock only where it
    // reads a clock place of the object itself; through a reference, a
    // collection or a population it is a read not written yet.
    let within_body = |span: Span| {
        located.form.expression.iter().any(|node| {
            traversal(node.node()).is_some_and(|(_, source)| {
                node.node().children().into_iter().any(|child| {
                    child != source
                        && located
                            .spans
                            .get(child.index())
                            .is_some_and(|body| body.start <= span.start && span.end <= body.end)
                })
            })
        })
    };
    // A traversal that reads a clock has no claim part. Only its body is
    // tested: an own-clock constraint outside it does not make a data-only
    // traversal a clock read.
    if located.form.expression.iter().any(|node| {
        traversal(node.node()).is_some_and(|(_, source)| {
            node.node()
                .children()
                .into_iter()
                .any(|child| child != source && located.reads_clock(child))
        })
    }) {
        return Err(not_checked());
    }
    let own_place = |span: Span| {
        !within_body(span)
            && located.spans.iter().enumerate().any(|(at, at_span)| {
                *at_span == span
                    && (located.clock.get(at).copied().flatten().is_some()
                        || located.option.get(at).copied().flatten().is_some())
            })
    };
    let placed = |cause: CheckCause| match &cause {
        CheckCause::Temporal(temporal) => match temporal.as_ref() {
            TemporalCause::ClockReadOutsideConstraint { span } if !own_place(*span) => {
                not_checked()
            }
            _ => cause,
        },
        _ => cause,
    };
    let (dnf, _) = guard(&located, &clocks, input.context, &mut budget).map_err(placed)?;
    let mut parts = Vec::with_capacity(dnf.len());
    for (literals, constraints) in dnf {
        let mut part = draft_part(&located, literals, constraints, exact).map_err(placed)?;
        let own = part.presences.is_empty()
            && part.element_presences.is_empty()
            && part.elements.is_empty()
            && part.families.is_empty()
            && !part.empty_collection_branch
            && part.clocks.iter().all(|constraint| {
                constraint.via.is_empty()
                    && constraint.slots.is_empty()
                    && constraint.binding.is_none()
                    && constraint.parameter.is_none()
                    && clocks
                        .fields
                        .get(constraint.clock.index())
                        .is_some_and(|field| !field.bit && !field.guarded)
            });
        if !own {
            return Err(not_checked());
        }
        if part.clocks.is_empty() {
            return Err(timed(TemporalCause::ExcludedClauseForm {
                model: input.alias.to_owned(),
                form: ExcludedClauseForm::DataOnlyPredicateDisjunct,
                span: read,
            }));
        }
        let data = match part.data.take() {
            None => None,
            Some(data) => {
                let selves: BTreeMap<ExprId, ExprNode> = data
                    .expression
                    .iter()
                    .filter(|node| matches!(node.node(), ExprNode::SelfRef))
                    .map(|node| (node.id(), written.clone()))
                    .collect();
                Some(
                    data.cut(data.expression.root_id(), &selves)
                        .ok_or_else(not_checked)?,
                )
            }
        };
        parts.push(ClaimPartDraft {
            data,
            clocks: std::mem::take(&mut part.clocks),
        });
    }
    Ok(Some(parts))
}

/// The record-field path `f.g…` of `self.f.g…` at `id` of `form`, the
/// object's field first; `None` when `id` is no such path.
fn self_path(form: &ExpressionForm, id: ExprId) -> Option<Vec<ClockPlaceStep>> {
    let mut path = Vec::new();
    let mut at = id;
    loop {
        match form.expression.get(at)?.node() {
            ExprNode::Field { operand, field, .. } => {
                path.push(ClockPlaceStep::Field(field.clone()));
                at = *operand;
            }
            ExprNode::Index { operand, index } => {
                let ExprNode::Integer(position) = form.expression.get(*index)?.node() else {
                    return None;
                };
                path.push(ClockPlaceStep::Field(position.to_u64()?.to_string()));
                at = *operand;
            }
            ExprNode::SelfRef if !path.is_empty() => {
                path.reverse();
                return Some(path);
            }
            _ => return None,
        }
    }
}

/// The binder a traversal node binds and the collection it ranges over.
fn traversal(node: &ExprNode) -> Option<(&str, ExprId)> {
    match node {
        ExprNode::Query { binder, source, .. }
        | ExprNode::Count { binder, source, .. }
        | ExprNode::Sum { binder, source, .. }
        | ExprNode::Accumulate { binder, source, .. } => Some((binder.as_str(), *source)),
        _ => None,
    }
}

/// Whether node `id` is the operand of `size` or the collection a traversal
/// ranges over: a position that reads no element whole.
fn traversed(form: &ExpressionForm, id: ExprId, parents: &[Option<ExprId>]) -> bool {
    let Some(parent) = parents.get(id.index()).copied().flatten() else {
        return false;
    };
    match form.expression.get(parent).map(|node| node.node()) {
        Some(ExprNode::Size { operand, .. }) => *operand == id,
        Some(node) => traversal(node).is_some_and(|(_, source)| source == id),
        None => false,
    }
}

/// The place path node `id` reads when it is a part of an element of a
/// collection `self.f…`, through the binder of a traversal over it:
/// `e.g…` is the collection's path, a slot, then `g…`. The slot's shape is
/// left open ([`same_place`] matches any).
fn element_path(
    form: &ExpressionForm,
    id: ExprId,
    parents: &[Option<ExprId>],
) -> Option<Vec<ClockPlaceStep>> {
    let mut steps = Vec::new();
    let mut at = id;
    let name = loop {
        match form.expression.get(at)?.node() {
            ExprNode::Field { operand, field, .. } => {
                steps.push(ClockPlaceStep::Field(field.clone()));
                at = *operand;
            }
            ExprNode::Name(name) if name.segments.len() == 1 => break name.name.as_str(),
            _ => return None,
        }
    };
    steps.reverse();
    // The nearest enclosing traversal binding `name` whose body holds `at`.
    let mut child = at;
    while let Some(parent) = parents.get(child.index()).copied().flatten() {
        if let Some((binder, source)) = form
            .expression
            .get(parent)
            .and_then(|node| traversal(node.node()))
        {
            if binder == name && source != child {
                let mut path = self_path(form, source)?;
                path.push(ClockPlaceStep::Slot(OPEN_SLOT));
                path.extend(steps);
                return Some(path);
            }
        }
        child = parent;
    }
    None
}

/// The slot shape [`element_path`] writes, which [`same_place`] does not
/// compare.
const OPEN_SLOT: ClockCollectionShape =
    filament_checked::construct::clock_collection_shape(false, false, 0, None, false);

/// Find the declared clock collection without evaluating its selectors.
fn slot_domain_path(form: &ExpressionForm, mut at: ExprId) -> Option<Vec<ClockPlaceStep>> {
    let mut path = Vec::new();
    loop {
        match form.expression.get(at)?.node() {
            ExprNode::Field { operand, field, .. } => {
                path.push(ClockPlaceStep::Field(field.clone()));
                at = *operand;
            }
            ExprNode::Index { operand, .. } => {
                path.push(ClockPlaceStep::Slot(OPEN_SLOT));
                at = *operand;
            }
            ExprNode::SelfRef if !path.is_empty() => {
                path.reverse();
                return Some(path);
            }
            _ => return None,
        }
    }
}

/// The place path of `self.f[i].g[j]…` at `id` with each literal selector a
/// slot step, and the slot each names: at least one, every index an integer
/// literal.
#[implements("FR-230-AC-67")]
fn selection_path(
    form: &ExpressionForm,
    id: ExprId,
) -> Option<(Vec<ClockPlaceStep>, Vec<SlotTerm>)> {
    let mut steps = Vec::new();
    let mut selectors = Vec::new();
    let mut at = id;
    loop {
        match form.expression.get(at)?.node() {
            ExprNode::Field { operand, field, .. } => {
                steps.push(ClockPlaceStep::Field(field.clone()));
                at = *operand;
            }
            ExprNode::Index { operand, index } => {
                let ExprNode::Integer(position) = form.expression.get(*index)?.node() else {
                    return None;
                };
                steps.push(ClockPlaceStep::Slot(OPEN_SLOT));
                selectors.push((position.to_u64()?, *index));
                at = *operand;
            }
            ExprNode::SelfRef if !selectors.is_empty() => break,
            _ => return None,
        }
    }
    // Located probes every expression node; build all spans only for a
    // complete indexed path.
    let spans = form.spans.of_nodes(&form.expression)?;
    steps.reverse();
    selectors.reverse();
    // The collection each selector selects from: the names and slots above.
    let mut key = Vec::new();
    let mut slots = Vec::with_capacity(selectors.len());
    let mut next = selectors.into_iter();
    for step in &steps {
        match step {
            ClockPlaceStep::Field(name) | ClockPlaceStep::Union(name) => key.push(name.clone()),
            ClockPlaceStep::Slot(_) => {
                let (value, index) = next.next()?;
                slots.push(SlotTerm {
                    value,
                    span: spans.get(index.index()).copied()?,
                    collection: key.clone(),
                });
                key.push(value.to_string());
            }
        }
    }
    Some((steps, slots))
}

/// The place key of `self.f[i].g` at `id`, its names and literal slots, in
/// path order; `None` for anything else.
fn place_key(form: &ExpressionForm, id: ExprId) -> Option<Vec<String>> {
    let mut key = Vec::new();
    let mut at = id;
    loop {
        match form.expression.get(at)?.node() {
            ExprNode::Field { operand, field, .. } => {
                key.push(field.clone());
                at = *operand;
            }
            ExprNode::Index { operand, index } => {
                let ExprNode::Integer(position) = form.expression.get(*index)?.node() else {
                    return None;
                };
                key.push(position.to_u64()?.to_string());
                at = *operand;
            }
            ExprNode::SelfRef if !key.is_empty() => break,
            _ => return None,
        }
    }
    key.reverse();
    Some(key)
}

/// The least size the top-level conjuncts of `form` establish for the
/// collection at place key `collection`: `size(p) >= n`, `size(p) > n`,
/// `size(p) = n` and their mirrors.
fn established_size(form: &ExpressionForm, collection: &[String]) -> u64 {
    let mut least = 0_u64;
    let mut pending = vec![form.expression.root_id()];
    while let Some(id) = pending.pop() {
        let Some(node) = form.expression.get(id).map(|node| node.node()) else {
            continue;
        };
        let ExprNode::Binary {
            operator,
            left,
            right,
        } = node
        else {
            continue;
        };
        if *operator == BinaryOperator::And {
            pending.extend([*left, *right]);
            continue;
        }
        let integer = |side: ExprId| match form.expression.get(side).map(|node| node.node()) {
            Some(ExprNode::Integer(value)) => value.to_u64(),
            _ => None,
        };
        let size_of = |side: ExprId| match form.expression.get(side).map(|node| node.node()) {
            Some(ExprNode::Size { operand, .. }) => {
                place_key(form, *operand).filter(|key| key == collection)
            }
            _ => None,
        };
        // `size(p) ~ n`, else the mirrored `n ~ size(p)`.
        let (operator, bound) = match (size_of(*left), integer(*right)) {
            (Some(_), Some(bound)) => (*operator, bound),
            _ => match (integer(*left), size_of(*right)) {
                (Some(bound), Some(_)) => (
                    match operator {
                        BinaryOperator::Less => BinaryOperator::Greater,
                        BinaryOperator::LessOrEqual => BinaryOperator::GreaterOrEqual,
                        BinaryOperator::Greater => BinaryOperator::Less,
                        BinaryOperator::GreaterOrEqual => BinaryOperator::LessOrEqual,
                        other => *other,
                    },
                    bound,
                ),
                _ => continue,
            },
        };
        let least_of = match operator {
            BinaryOperator::GreaterOrEqual | BinaryOperator::Equal => bound,
            BinaryOperator::Greater => bound.saturating_add(1),
            _ => continue,
        };
        least = least.max(least_of);
    }
    least
}

/// Check each literal slot of a guard read against the size of the
/// collection that actually holds it.
#[implements("FR-230-AC-69")]
fn proved_read_slots(
    predicate: &ExpressionForm,
    slots: &[SlotTerm],
) -> Result<Vec<ClockSlotRef>, TemporalCause> {
    slots
        .iter()
        .map(|slot| {
            if established_size(predicate, &slot.collection) > slot.value {
                Ok(ClockSlotRef::Held(slot.value))
            } else {
                Err(TemporalCause::UnprovedPresence { span: slot.span })
            }
        })
        .collect()
}

/// Whether two place paths name one place: equal steps, any slot matching
/// any slot.
fn same_place(left: &[ClockPlaceStep], right: &[ClockPlaceStep]) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).all(|steps| match steps {
            // A read path names a union case as a field (`self.state.Armed`).
            (
                ClockPlaceStep::Field(left) | ClockPlaceStep::Union(left),
                ClockPlaceStep::Field(right) | ClockPlaceStep::Union(right),
            ) => left == right,
            (ClockPlaceStep::Slot(_), ClockPlaceStep::Slot(_)) => true,
            _ => false,
        })
}

/// One expression form with the span of each node and what each node reads
/// of the clocks.
struct Located<'f> {
    form: &'f ExpressionForm,
    /// The span of each node, by id.
    spans: Vec<Span>,
    /// The binder name spans each node declares, by id.
    binders: Vec<Vec<Span>>,
    /// The clock a node reads directly, `self.x`.
    clock: Vec<Option<ClockId>>,
    /// The `Option<Clock>` place a node `self.v` names (FR-230 "Presence
    /// bit").
    option: Vec<Option<ClockId>>,
    /// The model's `Option<Clock>` places.
    bits: Vec<ClockId>,
    /// The `Clock` parameter a node names, by its index in `parameters`.
    parameter: Vec<Option<usize>>,
    /// The clause's operation's `Clock` parameters.
    parameters: Vec<ClockParameter>,
    /// The span of the first clock read under each node.
    first: Vec<Option<Span>>,
    /// Whether the first read under each node is a presence read of an
    /// `Option<Clock>` place (`present(p)`, `p = absent`, `p != absent`):
    /// a data read of its presence, never a clock read.
    presence_first: Vec<bool>,
    /// Whether every read under each node is `present(r.f)` of another
    /// object's place: a data predicate of the guard's convex part,
    /// typed through the place identity (FR-230-AC-51), never a clock read.
    data_presence: Vec<bool>,
    /// For each node of a quantifier [`Clocks::slot_presence_body`]
    /// accepts, the quantifier included: the quantifier.
    unread: Vec<Option<ExprId>>,
}

impl<'f> Located<'f> {
    /// `form`'s clock reads, for a clause about `context`; `None` when its
    /// spans do not fit it.
    fn of(form: &'f ExpressionForm, clocks: &Clocks<'_>, context: &EffectiveId) -> Option<Self> {
        Self::with_parameters(form, clocks, context, Vec::new())
    }

    /// [`Self::of`] for a clause of an operation with the `Clock`
    /// parameters `parameters`, each a place the clause reads by its name.
    fn with_parameters(
        form: &'f ExpressionForm,
        clocks: &Clocks<'_>,
        context: &EffectiveId,
        parameters: Vec<ClockParameter>,
    ) -> Option<Self> {
        let spans = form.spans.of_nodes(&form.expression)?;
        let binders = form.spans.binders_of_nodes(&form.expression)?;
        let mut clock = vec![None; form.expression.len()];
        let mut parameter = vec![None; form.expression.len()];
        let mut option = vec![None; form.expression.len()];
        let mut first: Vec<Option<Span>> = vec![None; form.expression.len()];
        let mut presence_first = vec![false; form.expression.len()];
        let mut data_presence = vec![false; form.expression.len()];
        let mut unread = vec![None; form.expression.len()];
        let mut parents: Vec<Option<ExprId>> = vec![None; form.expression.len()];
        for node in form.expression.iter() {
            for child in node.node().children() {
                if let Some(slot) = parents.get_mut(child.index()) {
                    *slot = Some(node.id());
                }
            }
        }
        // The place path of a `ref(p)` operand names a place and reads no
        // clock; a selector inside it is an ordinary expression.
        let mut under_ref = BTreeSet::new();
        for node in form.expression.iter() {
            let ExprNode::Ref(operand) = node.node() else {
                continue;
            };
            let mut at = Some(*operand);
            while let Some(id) = at.take() {
                under_ref.insert(id);
                at = match form.expression.get(id).map(|node| node.node()) {
                    Some(ExprNode::Field { operand, .. } | ExprNode::Index { operand, .. }) => {
                        Some(*operand)
                    }
                    Some(ExprNode::Select { place, .. }) => Some(*place),
                    _ => None,
                };
            }
        }
        // Children precede their parents, so each child is final when its
        // parent is reached.
        for node in form.expression.iter() {
            let id = node.id();
            if let ExprNode::Size { operand, .. } = node.node() {
                if clocks.names_slot_domain(form, *operand, context) {
                    // The authenticated carrier contributes only its held
                    // shape. The selector expressions still read normally.
                    let mut path = *operand;
                    while let Some(node) = form.expression.get(path) {
                        match node.node() {
                            ExprNode::Field { operand, .. } => path = *operand,
                            ExprNode::Index { operand, index } => {
                                if let Some(span) = first.get(index.index()).copied().flatten() {
                                    let at = &mut first[id.index()];
                                    if at.is_none_or(|earlier| span.start < earlier.start) {
                                        *at = Some(span);
                                    }
                                }
                                path = *operand;
                            }
                            _ => break,
                        }
                    }
                    continue;
                }
            }
            // Another object's guarded place: a field read already taken
            // as a clock read, named like an `Option<Clock>` field or a
            // clock case of a union field.
            let foreign_place = |operand: ExprId| {
                first.get(operand.index()).copied().flatten().is_some()
                    && clocks.names_guarded(form, operand)
            };
            // A presence read of an `Option<Clock>` place, of `self` or of
            // another object (FR-230 "Presence bit").
            let option_place = |operand: ExprId| {
                option.get(operand.index()).copied().flatten().is_some()
                    || clocks.option(form, operand, context).is_some()
                    || foreign_place(operand)
            };
            // `forall(e in r.q: present(e))` / `exists(..)` over a
            // `Sequence<Option<Clock>>`: a data read of its elements'
            // presences, never a clock read (FSpec FR-415-AC-20, STD-526
            // PR-03).
            if clocks.slot_presences(form, id).is_some() {
                first[id.index()] = spans.get(id.index()).copied();
                presence_first[id.index()] = true;
                data_presence[id.index()] = true;
                continue;
            }
            // Any other body reading `present(e)` of such an element: a
            // presence read this slice does not read yet.
            if clocks.slot_presence_body(form, id) {
                first[id.index()] = spans.get(id.index()).copied();
                presence_first[id.index()] = true;
                let mut pending = vec![id];
                while let Some(at) = pending.pop() {
                    if let Some(slot) = unread.get_mut(at.index()) {
                        *slot = Some(id);
                    }
                    if let Some(node) = form.expression.get(at) {
                        pending.extend(node.node().children());
                    }
                }
                continue;
            }
            // `present(r.f)` of another object's place is a data read of its
            // presence, the typer's place presence: it reads no clock
            // (FR-230 "Presence is derived", FSpec FR-322-AC-155). It is
            // located like a presence read, so a clause that cannot take it
            // as a data predicate refuses it at the read.
            if let ExprNode::Present(operand) = node.node() {
                if foreign_place(*operand)
                    && option.get(operand.index()).copied().flatten().is_none()
                    && clocks.option(form, *operand, context).is_none()
                {
                    first[id.index()] = spans.get(id.index()).copied();
                    presence_first[id.index()] = true;
                    data_presence[id.index()] = true;
                    continue;
                }
            }
            let presence = match node.node() {
                ExprNode::Present(operand) => option_place(*operand),
                ExprNode::Binary {
                    operator: BinaryOperator::Equal | BinaryOperator::NotEqual,
                    left,
                    right,
                } => {
                    let absent = |side: ExprId| {
                        matches!(
                            form.expression.get(side).map(|node| node.node()),
                            Some(ExprNode::Absent)
                        )
                    };
                    (option_place(*left) && absent(*right))
                        || (absent(*left) && option_place(*right))
                }
                _ => false,
            };
            if presence {
                first[id.index()] = spans.get(id.index()).copied();
                presence_first[id.index()] = true;
                continue;
            }
            // A call of a clock-reading declaration reads its clocks, at the
            // call.
            if clocks.declarations.is_call(&form.expression, id) {
                first[id.index()] = spans.get(id.index()).copied();
                continue;
            }
            if let Some(read) = clocks.read(form, id, context) {
                clock[id.index()] = Some(read);
                first[id.index()] = spans.get(id.index()).copied();
                continue;
            }
            // An element selected by literal positions is a clock read at
            // the selector (FR-230 "Selection"); `resets` takes it as a
            // reset target.
            if clocks.selected(form, id, context).is_some() {
                first[id.index()] = spans.get(id.index()).copied();
                continue;
            }
            if let Some(read) = clocks.option(form, id, context) {
                option[id.index()] = Some(read);
                first[id.index()] = spans.get(id.index()).copied();
                continue;
            }
            if let ExprNode::Name(name) = node.node() {
                if let (1, Some(at)) = (
                    name.segments.len(),
                    parameters
                        .iter()
                        .position(|declared| declared.name == name.name),
                ) {
                    parameter[id.index()] = Some(at);
                    first[id.index()] = spans.get(id.index()).copied();
                    continue;
                }
            }
            // A part of an element of a clock collection, read through a
            // traversal's binder (`e.n`, `e.x`): a clock or a clock-bearing
            // value is a read no constraint takes; a data part reads none.
            if let Some(path) = element_path(form, id, &parents) {
                // When the binder is the receiver of a field read, classify
                // the whole field path below. Treating `e` as a read of the
                // clock-bearing element first would also mark a data field
                // such as `e.n` as a clock read.
                let binder_is_field_receiver = matches!(node.node(), ExprNode::Name(_))
                    && parents
                        .get(id.index())
                        .copied()
                        .flatten()
                        .is_some_and(|parent| {
                            matches!(
                                form.expression.get(parent).map(|node| node.node()),
                                Some(ExprNode::Field { operand, .. }) if *operand == id
                            )
                        });
                // A clock field of an object an element of a reference
                // collection names (`c.v` of `c in self.peers`) is another
                // object's place, as through any other path.
                if !binder_is_field_receiver
                    && (clocks.reaches(&path, context)
                        || clocks.foreign(form, id, context, &parents))
                {
                    first[id.index()] = spans.get(id.index()).copied();
                }
                continue;
            }
            // A `filter` over a clock collection is a collection of its
            // clock-bearing elements: read whole, outside `size` or another
            // traversal's source, it compares or passes them as values
            // (FR-230 "Element identity"; SR-1655001 FND-001).
            if let ExprNode::Query {
                query: fsl_forms::BinderQuery::Filter,
                source,
                ..
            } = node.node()
            {
                if clocks.bears(form, *source, context) && !traversed(form, id, &parents) {
                    first[id.index()] = spans.get(id.index()).copied();
                    continue;
                }
            }
            let bound_value_or_root = match parents[id.index()] {
                Some(parent) => matches!(
                    form.expression.at(parent).node(),
                    ExprNode::Let { value, .. } if *value == id
                ),
                None => id == form.expression.root_id(),
            };
            // Aliasing or returning the slot domain is an ineligible value
            // use at the operand. Leave it to the expression type checker.
            if bound_value_or_root && clocks.names_slot_domain(form, id, context) {
                continue;
            }
            // A clock-bearing value read whole is a read no constraint takes,
            // except a clock collection whose size is read or which a
            // traversal ranges over: its elements are read through the
            // binder. A data field of one (`self.t.n`) reads no clock.
            if clocks.bears(form, id, context) {
                if !traversed(form, id, &parents) {
                    first[id.index()] = spans.get(id.index()).copied();
                }
                continue;
            }
            // A data field of a clock-bearing record (`self.t.n`) reads no
            // clock; any other path is decided below.
            if self_path(form, id).is_some_and(|path| {
                path.split_last().is_some_and(|(_, record)| {
                    !record.is_empty() && clocks.bears_path(record, context)
                })
            }) {
                continue;
            }
            // FR-230 "Clock references": `ref(p)` names the place `p` and reads
            // no clock, so its operand is no clock read.
            if matches!(node.node(), ExprNode::Ref(_)) {
                continue;
            }
            // A clock read through another path is a read, though no
            // constraint can take it.
            if !under_ref.contains(&id)
                && !traversed(form, id, &parents)
                && clocks.foreign(form, id, context, &parents)
            {
                first[id.index()] = spans.get(id.index()).copied();
                continue;
            }
            let reading = node
                .node()
                .children()
                .into_iter()
                .find(|child| first.get(child.index()).copied().flatten().is_some());
            if let Some(child) = reading {
                first[id.index()] = first.get(child.index()).copied().flatten();
                presence_first[id.index()] =
                    presence_first.get(child.index()).copied().unwrap_or(false);
                data_presence[id.index()] = node
                    .node()
                    .children()
                    .into_iter()
                    .filter(|child| first.get(child.index()).copied().flatten().is_some())
                    .all(|child| data_presence.get(child.index()).copied().unwrap_or(false));
            }
        }
        Some(Self {
            form,
            spans,
            binders,
            clock,
            option,
            bits: clocks
                .fields
                .iter()
                .enumerate()
                .filter(|(_, field)| field.guarded)
                .map(|(index, _)| ClockId::from_index(index))
                .collect(),
            parameter,
            parameters,
            first,
            presence_first,
            data_presence,
            unread,
        })
    }

    /// The quantifier over a `Sequence<Option<Clock>>` holding `id` whose
    /// body reads its elements' presences in a form this slice does not
    /// read yet (SR-1763001 FND-003).
    fn unread(&self, id: ExprId) -> Option<ExprId> {
        self.unread.get(id.index()).copied().flatten()
    }

    /// Whether every read under `id` is `present(r.f)` of another object's
    /// place: a data predicate, read through the place identity.
    fn data_presence(&self, id: ExprId) -> bool {
        self.data_presence.get(id.index()).copied().unwrap_or(false)
    }

    /// Whether `clock` is an `Option<Clock>` place.
    fn bit(&self, clock: ClockId) -> bool {
        self.bits.contains(&clock)
    }

    /// The `Option<Clock>` place node `id` names, `self.v`.
    fn option(&self, id: ExprId) -> Option<ClockId> {
        self.option.get(id.index()).copied().flatten()
    }

    /// The `Option<Clock>` place `present(self.v)` at `id` reads.
    fn presence(&self, id: ExprId) -> Option<ClockId> {
        match self.node(id)? {
            ExprNode::Present(operand) => self.option(*operand),
            _ => None,
        }
    }

    /// The `Clock` parameter node `id` names.
    fn parameter(&self, id: ExprId) -> Option<&ClockParameter> {
        let at = self.parameter.get(id.index()).copied().flatten()?;
        self.parameters.get(at)
    }

    fn node(&self, id: ExprId) -> Option<&'f ExprNode> {
        self.form.expression.get(id).map(|node| node.node())
    }

    fn root(&self) -> ExprId {
        self.form.expression.root_id()
    }

    /// The span of the first binder name token node `id` declares, or the
    /// node's own span when the tree records none.
    fn binder_span(&self, id: ExprId) -> Span {
        self.binders
            .get(id.index())
            .and_then(|binders| binders.first())
            .copied()
            .unwrap_or_else(|| self.span(id))
    }

    fn span(&self, id: ExprId) -> Span {
        self.spans
            .get(id.index())
            .copied()
            .unwrap_or(Span { start: 0, end: 0 })
    }

    fn reads_clock(&self, id: ExprId) -> bool {
        self.first(id).is_some()
    }

    fn first(&self, id: ExprId) -> Option<Span> {
        self.first.get(id.index()).copied().flatten()
    }

    fn clock(&self, id: ExprId) -> Option<ClockId> {
        self.clock.get(id.index()).copied().flatten()
    }

    /// A clock read under `id` where no constraint may read it, at the read.
    fn outside(&self, id: ExprId) -> TemporalCause {
        let span = self.first(id).unwrap_or_else(|| self.span(id));
        // A presence read where this slice reads none: no clock is read.
        if self
            .presence_first
            .get(id.index())
            .copied()
            .unwrap_or(false)
        {
            return TemporalCause::PresenceNotChecked { span };
        }
        TemporalCause::ClockReadOutsideConstraint { span }
    }

    /// The `Option<Clock>` place and the presence `p = absent` or
    /// `p != absent` at `id` tests: present for `!=`.
    fn absent_test(&self, id: ExprId) -> Option<(ClockId, bool)> {
        let Some(ExprNode::Binary {
            operator,
            left,
            right,
        }) = self.node(id)
        else {
            return None;
        };
        let present = match operator {
            BinaryOperator::Equal => false,
            BinaryOperator::NotEqual => true,
            _ => return None,
        };
        let place = match (self.node(*left), self.node(*right)) {
            (_, Some(ExprNode::Absent)) => self.option(*left)?,
            (Some(ExprNode::Absent), _) => self.option(*right)?,
            _ => return None,
        };
        Some((place, present))
    }

    /// The non-negative constant `id` denotes: a time quantity literal. A
    /// negated literal is negative.
    fn constant(&self, id: ExprId, clocks: &Clocks<'_>) -> Result<Rational, TemporalCause> {
        let span = self.span(id);
        match self.node(id) {
            Some(ExprNode::Quantity(quantity)) => clocks.quantity(quantity),
            Some(ExprNode::Negate(operand))
                if matches!(self.node(*operand), Some(ExprNode::Quantity(_))) =>
            {
                Err(TemporalCause::NegativeClockConstant { span })
            }
            _ => Err(TemporalCause::ClockBoundNotConstant { span }),
        }
    }
}

/// A data literal of a guard part (FR-230 "Clock constraints and guards").
#[derive(Clone, Debug)]
enum DataLiteral {
    /// A clock-free node of the precondition itself.
    Site(ExprId),
    /// A data predicate or data argument of a clock-reading declaration's
    /// body, read at the call: its parameters replaced by the call's
    /// arguments, every node located at the call.
    Formed(std::rc::Rc<ExpressionForm>),
    /// The `size(collection) = 0` branch of a bounded universal read. Its
    /// data expression is ordinary, but its empty clock body is valid by
    /// vacuous truth and must not be rejected as an arbitrary data-only
    /// disjunct.
    EmptyCollection(ExpressionForm),
    /// A data predicate of a quantifier's body read at one slot: the binder
    /// renamed to the element binding's name.
    /// The span is the quantifier's.
    Element(std::rc::Rc<ExpressionForm>, ClockElementBinding, Span),
    /// A quantifier over a collection with no declared maximum, read as the
    /// family of its entries indexed by size: it holds or fails at a state.
    Family(std::rc::Rc<FamilyDraft>),
    /// `present(self.v)` of an `Option<Clock>` place: its presence bit
    /// (FR-230 "Presence bit").
    Presence(ClockId),
    /// `present(e)` of a quantifier's binder at one slot: the presence of
    /// the element place at the binding's slot.
    ElementPresence(ClockId, ClockElementBinding),
}

impl DataLiteral {
    /// The literal's own form, `None` for a node of the clause.
    fn form(&self) -> Option<&ExpressionForm> {
        match self {
            Self::Site(_) | Self::Family(_) | Self::Presence(_) | Self::ElementPresence(..) => None,
            Self::Formed(form) | Self::Element(form, ..) => Some(form),
            Self::EmptyCollection(form) => Some(form),
        }
    }
}

impl PartialEq for DataLiteral {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Site(left), Self::Site(right)) => left == right,
            (Self::Formed(left), Self::Formed(right)) => std::rc::Rc::ptr_eq(left, right),
            (Self::EmptyCollection(left), Self::EmptyCollection(right)) => {
                left.expression == right.expression
            }
            // One element's literal: the same binding and the same
            // predicate over it. Two literals of one slot are distinct.
            (Self::Element(left, left_binding, _), Self::Element(right, right_binding, _)) => {
                left_binding == right_binding && left.expression == right.expression
            }
            (Self::Family(left), Self::Family(right)) => std::rc::Rc::ptr_eq(left, right),
            (Self::Presence(left), Self::Presence(right)) => left == right,
            (
                Self::ElementPresence(left, left_binding),
                Self::ElementPresence(right, right_binding),
            ) => left == right && left_binding == right_binding,
            _ => false,
        }
    }
}

/// A disjunctive form: each part a list of data literals (literal,
/// positive) and a conjunction of clock constraints.
type Dnf = Vec<(Vec<(DataLiteral, bool)>, Vec<ClockConstraintDraft>)>;

/// The parts of a guard's disjunctive forms, counted against the package's
/// node limit: a guard whose disjunctive form grows past it is refused, as
/// a body with that many nodes would be. It also admits each unfolding of
/// a clock-reading declaration in progress against that limit.
struct PartBudget<'m> {
    limit: u64,
    used: u64,
    exact: Exact<'m>,
    /// The source region of a span, for a refusal located at a call.
    locate: &'m dyn Fn(Span) -> Option<SourceRegion>,
}

impl PartBudget<'_> {
    fn charge(&mut self, parts: usize) -> Result<(), CheckCause> {
        let actual = self
            .used
            .saturating_add(u64::try_from(parts).unwrap_or(u64::MAX));
        if actual > self.limit {
            return Err(CheckCause::ResourceExhausted(Box::new(
                super::refusal::StageLimitCause {
                    stage: super::refusal::CheckingStage::Typing,
                    kind: super::refusal::CheckingLimitKind::Nodes,
                    limit: self.limit,
                    actual: u128::from(actual),
                    region: None,
                },
            )));
        }
        self.used = actual;
        Ok(())
    }

    /// Admit one more unfolding of a clock-reading declaration, the
    /// `live`th of the chain its outermost call at `call` has in progress.
    /// Each unfolding in progress holds an expansion of the called body,
    /// so the chain takes its place beside the parts against the node
    /// limit: an unfolding that never reaches a base case is refused at
    /// that call, as a body that many nodes deep would be. The stage's
    /// cancellation is observed first.
    fn unfold(&self, live: u64, call: Span) -> Result<(), CheckCause> {
        self.exact.bounds().poll().map_err(CheckCause::Stopped)?;
        let actual = self.used.saturating_add(live);
        if actual > self.limit {
            return Err(limit_exceeded(
                super::refusal::CheckingLimitKind::Nodes,
                self.limit,
                u128::from(actual),
                (self.locate)(call),
            ));
        }
        Ok(())
    }

    /// The refusal of a constant of `bits` bits past the rational-bit
    /// ceiling `limit`, located at `at`.
    fn too_wide(&self, limit: u64, bits: u64, at: Span) -> CheckCause {
        limit_exceeded(
            super::refusal::CheckingLimitKind::RationalBits,
            limit,
            u128::from(bits),
            (self.locate)(at),
        )
    }

    fn product(&mut self, left: &Dnf, right: &Dnf) -> Result<Dnf, CheckCause> {
        self.charge(left.len().saturating_mul(right.len()))?;
        let mut parts = Vec::with_capacity(left.len().saturating_mul(right.len()));
        for (data, clocks) in left {
            for (more_data, more_clocks) in right {
                let mut clocks =
                    copy_constraints(clocks, self.exact).map_err(CheckCause::Stopped)?;
                clocks.extend(
                    copy_constraints(more_clocks, self.exact).map_err(CheckCause::Stopped)?,
                );
                parts.push((data.iter().chain(more_data).cloned().collect(), clocks));
            }
        }
        Ok(parts)
    }
}

/// The disjunctive form whose parts are those of `left`, then those of
/// `right`.
fn union(mut left: Dnf, right: Dnf) -> Dnf {
    left.extend(right);
    left
}

/// An exact copy of each of `constraints`.
fn copy_constraints(
    constraints: &[ClockConstraintDraft],
    exact: Exact<'_>,
) -> Result<Vec<ClockConstraintDraft>, filament_exact::Stop> {
    constraints
        .iter()
        .map(|constraint| constraint.copy(exact))
        .collect()
}

fn limit_exceeded(
    kind: super::refusal::CheckingLimitKind,
    limit: u64,
    actual: u128,
    region: Option<SourceRegion>,
) -> CheckCause {
    CheckCause::ResourceExhausted(Box::new(super::refusal::StageLimitCause {
        stage: super::refusal::CheckingStage::Typing,
        kind,
        limit,
        actual,
        region,
    }))
}

fn timed(cause: TemporalCause) -> CheckCause {
    CheckCause::Temporal(Edge::new(cause))
}

/// The disjunctive forms, read positively and negated, of the atomic clock
/// reading at node `id`: a comparison of a place expression with a
/// constant, or a call of a clock-reading predicate, expanded. `None` when
/// the node is neither.
fn clock_atom(
    located: &Located<'_>,
    id: ExprId,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
    budget: &mut PartBudget,
) -> Result<Option<(Dnf, Dnf)>, CheckCause> {
    // `present(self.v)`, `self.v != absent` and `self.v = absent`: a data
    // predicate over the place's presence bit.
    let presence = located
        .presence(id)
        .map(|clock| (clock, true))
        .or_else(|| located.absent_test(id));
    if let Some((clock, present)) = presence {
        let literal = |positive: bool| {
            vec![(
                vec![(DataLiteral::Presence(clock), positive == present)],
                Vec::new(),
            )]
        };
        return Ok(Some((literal(true), literal(false))));
    }
    if let Some(read) = quantified::read(located, id, clocks, context, budget)? {
        return Ok(Some(read));
    }
    let expansion = reading::Expansion {
        located,
        clocks,
        declarations: clocks.declarations,
        context: context.clone(),
    };
    if let Some(read) = expansion.predicate(id, budget)? {
        return Ok(Some(read));
    }
    let Some(ExprNode::Binary {
        operator,
        left,
        right,
    }) = located.node(id)
    else {
        return Ok(None);
    };
    let Some(op) = clock_op_of(*operator) else {
        return Ok(None);
    };
    let span = located.span(id);
    let selected = clocks
        .positional_read(located.form, *left, context)
        .map(|(clock, slots)| (clock, slots, op, *right))
        .or_else(|| {
            clocks
                .positional_read(located.form, *right, context)
                .map(|(clock, slots)| (clock, slots, clock_op_mirrored(op), *left))
        });
    if let Some((clock, slots, op, constant)) = selected {
        if located.reads_clock(constant) {
            return Err(timed(TemporalCause::ClockComparison { span }));
        }
        let selectors = slots.iter().map(|slot| slot.span).collect();
        let slots = proved_read_slots(located.form, &slots).map_err(timed)?;
        let bound = located.constant(constant, clocks).map_err(timed)?;
        let constraint = ClockConstraintDraft {
            clock,
            via: Vec::new(),
            slots,
            binding: None,
            op,
            bound,
            site: TimedSite::source_with_selectors(span, selectors),
            parameter: None,
        };
        let negative = clock_op_negated(op)
            .into_iter()
            .map(|op| Ok((Vec::new(), vec![constraint.with_op(op, budget.exact)?])))
            .collect::<Result<_, _>>()
            .map_err(CheckCause::Stopped)?;
        return Ok(Some((vec![(Vec::new(), vec![constraint])], negative)));
    }
    let (places, op, constant) = match (
        expansion.site_places(*left, budget)?,
        expansion.site_places(*right, budget)?,
    ) {
        (Some(_), Some(_)) => return Err(timed(TemporalCause::ClockComparison { span })),
        (Some(places), None) => (places, op, *right),
        (None, Some(places)) => (places, clock_op_mirrored(op), *left),
        (None, None) => return Ok(None),
    };
    if located.reads_clock(constant) {
        return Err(timed(TemporalCause::ClockComparison { span }));
    }
    let bound = located.constant(constant, clocks).map_err(timed)?;
    Ok(Some(
        reading::constraints(places, op, &bound, span, budget.exact)
            .map_err(CheckCause::Stopped)?,
    ))
}

/// A precondition body's guard: its disjunctive form over clock constraints
/// and maximal clock-free data subterms, and the polarity of each clock
/// constraint node (true where read positively).
fn guard(
    located: &Located<'_>,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
    budget: &mut PartBudget,
) -> Result<(Dnf, BTreeMap<ExprId, bool>), CheckCause> {
    let len = located.form.expression.len();
    let mut positive: Vec<Option<Dnf>> = std::iter::repeat_with(|| None).take(len).collect();
    let mut negative: Vec<Option<Dnf>> = std::iter::repeat_with(|| None).take(len).collect();
    let mut atoms = BTreeSet::new();
    // Each node is the operand of one parent, which takes its forms.
    let take = |dnf: &mut [Option<Dnf>], id: ExprId| dnf.get_mut(id.index()).and_then(Option::take);
    // A quantifier over a clock collection reads its own body.
    let quantified = quantified::bodies(located, clocks, context);
    for node in located.form.expression.iter() {
        let id = node.id();
        if let Some(query) = located.unread(id) {
            return Err(timed(located.outside(query)));
        }
        if quantified.contains(&id) {
            continue;
        }
        // A data predicate whose only reads are another object's presences
        // is a data literal of the part, and leaves the clause the data
        // reading takes (FR-230-AC-51).
        let presence = located.data_presence(id);
        if presence {
            atoms.insert(id);
        }
        let (pos, neg) = if !located.reads_clock(id) || presence {
            (
                vec![(vec![(DataLiteral::Site(id), true)], Vec::new())],
                vec![(vec![(DataLiteral::Site(id), false)], Vec::new())],
            )
        } else if let Some(read) = clock_atom(located, id, clocks, context, budget)? {
            atoms.insert(id);
            read
        } else {
            match node.node() {
                ExprNode::Binary {
                    operator:
                        operator @ (BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Implies),
                    left,
                    right,
                } => {
                    let (Some(lp), Some(ln), Some(rp), Some(rn)) = (
                        take(&mut positive, *left),
                        take(&mut negative, *left),
                        take(&mut positive, *right),
                        take(&mut negative, *right),
                    ) else {
                        return Err(timed(located.outside(id)));
                    };
                    match operator {
                        BinaryOperator::And => (budget.product(&lp, &rp)?, union(ln, rn)),
                        BinaryOperator::Or => (union(lp, rp), budget.product(&ln, &rn)?),
                        _ => (union(ln, rp), budget.product(&lp, &rn)?),
                    }
                }
                ExprNode::Not(operand) => {
                    let (Some(pos), Some(neg)) =
                        (take(&mut positive, *operand), take(&mut negative, *operand))
                    else {
                        return Err(timed(located.outside(id)));
                    };
                    (neg, pos)
                }
                // Not a Boolean of the guard's structure: an error only where
                // the structure reads it.
                _ => continue,
            }
        };
        positive[id.index()] = Some(pos);
        negative[id.index()] = Some(neg);
    }
    let root = located.root();
    let dnf = take(&mut positive, root).ok_or_else(|| timed(located.outside(root)))?;
    Ok((dnf, polarity(located, &atoms)))
}

/// Each of `atoms` with whether it is read positively: under an even number
/// of `not`s and `implies` premises.
fn polarity(located: &Located<'_>, atoms: &BTreeSet<ExprId>) -> BTreeMap<ExprId, bool> {
    let mut found = BTreeMap::new();
    let mut pending = vec![(located.root(), true)];
    while let Some((id, positive)) = pending.pop() {
        if atoms.contains(&id) {
            found.insert(id, positive);
            continue;
        }
        match located.node(id) {
            Some(ExprNode::Not(operand)) => pending.push((*operand, !positive)),
            Some(ExprNode::Binary {
                operator: BinaryOperator::Implies,
                left,
                right,
            }) => {
                pending.push((*left, !positive));
                pending.push((*right, positive));
            }
            Some(ExprNode::Binary {
                operator: BinaryOperator::And | BinaryOperator::Or,
                left,
                right,
            }) => {
                pending.push((*left, positive));
                pending.push((*right, positive));
            }
            _ => {}
        }
    }
    found
}

/// The conjuncts of the top-level `and` chain, in source order.
fn conjuncts(located: &Located<'_>) -> Vec<ExprId> {
    let mut found = Vec::new();
    let mut pending = vec![located.root()];
    while let Some(id) = pending.pop() {
        match located.node(id) {
            Some(ExprNode::Binary {
                operator: BinaryOperator::And,
                left,
                right,
            }) => {
                pending.push(*right);
                pending.push(*left);
            }
            _ => found.push(id),
        }
    }
    found
}

/// The data predicate of one guard part: its literals, each cut from the
/// clause body or read at its call, in source order.
fn part_predicate(
    located: &Located<'_>,
    literals: &[(DataLiteral, bool)],
) -> Option<ExpressionForm> {
    let mut literals: Vec<(DataLiteral, bool)> = literals.to_vec();
    let start = |literal: &DataLiteral| match literal.form() {
        None => match literal {
            DataLiteral::Site(id) => located.span(*id).start,
            _ => 0,
        },
        Some(form) => form
            .spans
            .span(form.spans.root())
            .map_or(0, |span| span.start),
    };
    literals.sort_by_key(|(literal, _)| start(literal));
    literals.dedup();
    let operands = literals
        .into_iter()
        .map(|(literal, positive)| {
            let cut = match &literal {
                DataLiteral::Site(id) => located.form.cut(*id, &BTreeMap::new())?,
                DataLiteral::Formed(form) | DataLiteral::Element(form, ..) => (**form).clone(),
                DataLiteral::EmptyCollection(form) => form.clone(),
                // A family and a presence bit are read at the state, not by
                // the data predicate.
                DataLiteral::Family(_)
                | DataLiteral::Presence(_)
                | DataLiteral::ElementPresence(..) => return None,
            };
            if positive {
                Some(cut)
            } else {
                cut.negated()
            }
        })
        .collect::<Option<Vec<_>>>()?;
    ExpressionForm::conjunction(operands)
}

/// The guard part `literals` and `clocks` state: its data predicate, the
/// elements it reads, and each quantifier family it conjoins, read with the
/// template parts of the polarity it takes.
fn draft_part(
    located: &Located<'_>,
    literals: Vec<(DataLiteral, bool)>,
    clocks: Vec<ClockConstraintDraft>,
    exact: Exact<'_>,
) -> Result<PartDraft, CheckCause> {
    fold(&mut DraftWalk { located, exact }, (literals, clocks))
}

/// The walk of [`draft_part`]: one guard part at a time, so the nesting of
/// quantifier families is not the depth of the native stack.
struct DraftWalk<'a, 'f> {
    located: &'a Located<'f>,
    exact: Exact<'a>,
}

/// What an open guard part keeps until the parts of its families are
/// drafted.
struct DraftFrame {
    data: Option<ExpressionForm>,
    presences: Vec<(ClockId, bool)>,
    elements: Vec<(ClockElementBinding, Span)>,
    element_presences: Vec<(ClockId, ClockElementBinding, bool)>,
    empty_collection_branch: bool,
    clocks: Vec<ClockConstraintDraft>,
    /// Each family's field, whether every slot must enable a part, and how
    /// many template parts it has: the parts are the next children.
    family_names: Vec<String>,
    families: Vec<(Vec<String>, bool, usize)>,
}

impl Fold for DraftWalk<'_, '_> {
    type Node = (Vec<(DataLiteral, bool)>, Vec<ClockConstraintDraft>);
    type Frame = DraftFrame;
    type Out = PartDraft;
    type Err = CheckCause;

    #[implements("FR-230-AC-70")]
    fn enter(
        &mut self,
        (literals, clocks): Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<DraftFrame, PartDraft>, CheckCause> {
        let located = self.located;
        let (element_presences, literals): (Vec<_>, Vec<_>) = literals
            .into_iter()
            .partition(|(literal, _)| matches!(literal, DataLiteral::ElementPresence(..)));
        let mut element_presences: Vec<(ClockId, ClockElementBinding, bool)> = element_presences
            .into_iter()
            .filter_map(|(literal, positive)| match literal {
                DataLiteral::ElementPresence(clock, binding) => Some((clock, binding, positive)),
                _ => None,
            })
            .collect();
        element_presences
            .sort_by_key(|(clock, binding, positive)| (*clock, binding.slot(), *positive));
        element_presences.dedup();
        let (presences, literals): (Vec<_>, Vec<_>) = literals
            .into_iter()
            .partition(|(literal, _)| matches!(literal, DataLiteral::Presence(_)));
        let mut presences: Vec<(ClockId, bool)> = presences
            .into_iter()
            .filter_map(|(literal, positive)| match literal {
                DataLiteral::Presence(clock) => Some((clock, positive)),
                _ => None,
            })
            .collect();
        // A part requiring a place both present and absent is never enabled:
        // no state meets both requirements.
        presences.sort();
        presences.dedup();
        // FR-230-AC-39: a constraint on an `Option<Clock>` reads its clock only
        // where the part establishes its presence, of the place or of the
        // element at the constraint's own slot.
        if let Some(unproved) = clocks.iter().find(|constraint| {
            located.bit(constraint.clock)
                && !presences.contains(&(constraint.clock, true))
                && !element_presences.iter().any(|(clock, binding, present)| {
                    *present && *clock == constraint.clock && constraint.binding() == Some(binding)
                })
        }) {
            return Err(timed(TemporalCause::UnprovedPresence {
                span: unproved
                    .span()
                    .unwrap_or_else(|| located.span(located.root())),
            }));
        }
        let (families, literals): (Vec<_>, Vec<_>) = literals
            .into_iter()
            .partition(|(literal, _)| matches!(literal, DataLiteral::Family(_)));
        let empty_collection_branch = literals
            .iter()
            .any(|(literal, _)| matches!(literal, DataLiteral::EmptyCollection(_)));
        let data = if literals.is_empty() {
            None
        } else {
            Some(
                part_predicate(located, &literals)
                    .ok_or_else(|| timed(located.outside(located.root())))?,
            )
        };
        let mut elements: Vec<(ClockElementBinding, Span)> = Vec::new();
        for (literal, _) in &literals {
            if let DataLiteral::Element(_, binding, span) = literal {
                if !elements.iter().any(|(held, _)| held == binding) {
                    elements.push((binding.clone(), *span));
                }
            }
        }
        elements.sort_by_key(|(binding, _)| binding.slot());
        // Each family's template parts are the next children, in the order
        // of the families.
        let mut shape = Vec::new();
        let mut family_names = Vec::new();
        for (literal, positive) in families {
            let DataLiteral::Family(family) = literal else {
                continue;
            };
            family_names.push(family.binder.clone());
            let template = if positive {
                &family.positive
            } else {
                &family.negative
            };
            for (literals, clocks) in template {
                let clocks = copy_constraints(clocks, self.exact).map_err(CheckCause::Stopped)?;
                kids.push((literals.clone(), clocks));
            }
            shape.push((
                family.path.clone(),
                family.forall == positive,
                template.len(),
            ));
        }
        Ok(Entered::Open(DraftFrame {
            data,
            presences,
            elements,
            element_presences,
            empty_collection_branch,
            clocks,
            family_names,
            families: shape,
        }))
    }

    #[implements("FR-230-AC-70")]
    fn exit(&mut self, frame: DraftFrame, kids: &mut [PartDraft]) -> Result<PartDraft, CheckCause> {
        let mut parts = kids.iter_mut().map(std::mem::take);
        let families = frame
            .families
            .into_iter()
            .map(|(path, each, count)| (path, each, parts.by_ref().take(count).collect()))
            .collect();
        Ok(PartDraft {
            data: frame.data,
            presences: frame.presences,
            element_presences: frame.element_presences,
            elements: frame.elements,
            empty_collection_branch: frame.empty_collection_branch,
            clocks: frame.clocks,
            family_names: frame.family_names,
            families,
        })
    }
}

/// What one state clause contributes to its operation's timing.
enum ClauseClocks {
    /// The clause reads no clock.
    None,
    /// A precondition's guard parts, and the first quantifier over a clock
    /// collection it reads.
    Guard(Vec<PartDraft>),
    /// A postcondition's resets.
    Resets(Box<ResetCut>),
}

/// What a postcondition's resets cut from its body: each reset conjunct,
/// replaced by `true`, and each clock component of a record literal written
/// whole, removed from the literal.
#[derive(Default)]
struct ResetCut {
    leaves: BTreeMap<ExprId, ExprNode>,
    removed: BTreeSet<ExprId>,
    /// The clock-bearing record literals the resets consumed.
    literals: BTreeSet<ExprId>,
    resets: Vec<ResetDraft>,
    writes: Vec<(CheckedClockCollectionWrite, Span)>,
    /// The `Option<Clock>` places the postcondition drops.
    drops: Vec<ClockId>,
    /// Each drop's span, beside `drops`.
    drop_spans: Vec<Span>,
    /// The guarded places written so far, by a reset or a drop: an
    /// `Option<Clock>`, or each clock case of a union field written whole.
    option_writes: BTreeSet<ClockId>,
    /// The post-state presences the postcondition requires.
    requires: Vec<(ClockId, bool)>,
    /// Each requirement's span, beside `requires`.
    require_spans: Vec<Span>,
    // Captured by the original conjunct classifier, never reconstructed at S4.
    presence_only: bool,
}

/// FR-230 "Selection": each literal slot a reset names keeps its own
/// presence obligation, `i < size(p)` of the collection it selects from,
/// which a top-level conjunct of a precondition of the same operation must
/// establish (`size(p) >= n`, `size(p) > n`, `size(p) = n`); otherwise the
/// reset refuses `unproved-presence` at the selector.
fn selection_presence(
    resets: &[ResetsDraft],
    state_clauses: &[StateClauseDeclaration],
) -> Result<(), TemporalCause> {
    for written in resets {
        for slot in written.resets.iter().flat_map(|reset| &reset.slots) {
            let established = state_clauses
                .iter()
                .filter(|clause| {
                    clause.kind == StateClauseKind::Precondition
                        && clause.operation.as_ref().is_some_and(|operation| {
                            operation.declaring() == written.operation.declaring()
                                && operation.declaration().name()
                                    == written.operation.declaration().name()
                        })
                })
                .any(|clause| {
                    let form = ExpressionForm {
                        expression: clause.body.clone(),
                        spans: clause.spans.body.clone(),
                    };
                    established_size(&form, &slot.collection) > slot.value
                });
            if !established {
                return Err(TemporalCause::UnprovedPresence { span: slot.span });
            }
        }
    }
    Ok(())
}

/// FSpec FR-415-AC-21: a postcondition that requires `present(p)` of a
/// guarded place it does not write has no successor from a state where `p`
/// is absent; where the operation's precondition establishes `p` absent
/// (every part of one of its guards requires `p` absent), that is decided
/// here and refuses `invalid_timed_model`/`clock-presence-unwritten` at the
/// requirement.
fn unwritten_presence(
    resets: &[ResetsDraft],
    guards: &[(usize, Vec<PartDraft>)],
    state_clauses: &[StateClauseDeclaration],
) -> Result<(), TemporalCause> {
    for written in resets {
        for (&(clock, present), &span) in written.requires.iter().zip(&written.require_spans) {
            // A reset of a `Clock` parameter whose range holds the place
            // writes it for the instance binding the parameter there.
            let writes = written
                .resets
                .iter()
                .any(|reset| reset.clock == clock && reset.selection.is_none());
            if !present || writes {
                continue;
            }
            let absent = guards.iter().any(|(index, parts)| {
                let same = state_clauses
                    .get(*index)
                    .and_then(|clause| clause.operation.as_ref())
                    .is_some_and(|operation| {
                        operation.declaring() == written.operation.declaring()
                            && operation.declaration().name()
                                == written.operation.declaration().name()
                    });
                same && !parts.is_empty()
                    && parts
                        .iter()
                        .all(|part| part.presences.contains(&(clock, false)))
            });
            if absent {
                return Err(TemporalCause::ClockPresenceUnwritten { span });
            }
        }
    }
    Ok(())
}

/// The post-state presence the top-level postcondition conjunct `id`
/// requires of a guarded place of the receiver: `present(p)`, `p !=
/// absent` and `not (p = absent)` present, `not present(p)` and `not (p !=
/// absent)` absent. `p = absent` is a drop, not a requirement.
fn post_presence(located: &Located<'_>, id: ExprId) -> Option<(ClockId, bool)> {
    if let Some(clock) = located.presence(id) {
        return Some((clock, true));
    }
    if let Some((clock, true)) = located.absent_test(id) {
        return Some((clock, true));
    }
    match located.node(id)? {
        // `not present(p)`, and `not (p = absent)` / `not (p != absent)`,
        // the negation of the test.
        ExprNode::Not(operand) => located
            .presence(*operand)
            .map(|clock| (clock, false))
            .or_else(|| {
                located
                    .absent_test(*operand)
                    .map(|(clock, present)| (clock, !present))
            }),
        _ => None,
    }
}

/// The resets of a postcondition: each top-level conjunct `self.x = c` that
/// writes a clock of the operation's frame, and each `self.f = R { … }`
/// writing a clock-bearing record whole, whose clock components are resets
/// and whose data components stay a data write (FR-230 "Records, tuples
/// and unions").
#[implements("FR-230-AC-11")]
#[implements("FR-230-AC-67")]
#[implements("FSpec-FR-322-AC-267")]
fn resets(
    located: &Located<'_>,
    clause: &StateClauseDeclaration,
    clocks: &Clocks<'_>,
) -> Result<ResetCut, TemporalCause> {
    let written: BTreeSet<&DeclarationKey> = clause
        .operation
        .iter()
        .flat_map(|operation| operation.declaration().effect().written_fields())
        .collect();
    // A quantifier reading its elements' presences in a form this slice
    // does not read: a requirement, never a write (FSpec FR-415-AC-21).
    let top = conjuncts(located);
    let conjunct_count = top.len();
    if let Some(query) = located
        .form
        .expression
        .iter()
        .filter_map(|node| located.unread(node.id()))
        .find(|query| !(top.contains(query) && quantified::presence_selection(located, *query)))
    {
        return Err(located.outside(query));
    }
    let mut cut = ResetCut::default();
    for conjunct in top {
        if !located.reads_clock(conjunct) {
            continue;
        }
        // Another object's presence in a postcondition is a reading of the
        // post-state this slice does not take.
        if located.data_presence(conjunct) {
            return Err(located.outside(conjunct));
        }
        // `present(self.v)`, `self.v != absent` or `not present(self.v)`: a
        // requirement on the post-state's presence (FR-230 "Presence bit"),
        // which the step's presence bits follow. `present(self.v)` and its
        // negation stay in the postcondition, a `presence_read` with no
        // clause node (FSpec FR-322 `CW-05`), and a comparison with `absent`
        // types as the same presence read.
        if let Some(required) = post_presence(located, conjunct) {
            cut.requires.push(required);
            cut.require_spans.push(located.span(conjunct));
            continue;
        }
        if let Some(reset) =
            quantified::reset(located, conjunct, clocks, &clause.context, &written)?
        {
            cut.leaves.insert(conjunct, ExprNode::Boolean(true));
            cut.resets.push(reset);
            continue;
        }
        let span = located.span(conjunct);
        let Some(ExprNode::Binary {
            operator: BinaryOperator::Equal,
            left,
            right,
        }) = located.node(conjunct)
        else {
            return Err(nested_write(located, conjunct, clocks, &clause.context));
        };
        if let Some((field, element)) =
            collection_write::collection_field(located, *left, clocks, &clause.context)
        {
            let key = clocks
                .fields
                .iter()
                .find(|clock| {
                    clock.path.first() == element.first()
                        && clocks
                            .model
                            .conforms(clause.context.clone(), clock.owner.clone())
                })
                .map(|clock| &clock.field);
            let writing = collection_write::Writing {
                record: RecordWrite {
                    located,
                    context: clause.context.clone(),
                    clocks,
                    written: &written,
                    span,
                },
                element,
            };
            let write = writing.write(field, key, *right, &mut cut)?;
            if cut
                .writes
                .iter()
                .any(|earlier| earlier.0.field() == write.0.field())
            {
                return Err(TemporalCause::ConflictingClockWrite { span });
            }
            cut.writes.push(write);
            continue;
        }
        if let Some(write) = union_write(located, *left, *right, clocks, &clause.context) {
            let write = write?;
            if !written.contains(write.field) {
                return Err(TemporalCause::ClockWrite { span });
            }
            // A second write of the union field, another case or the same
            // one, gives its clock cases no one presence and value.
            let places: Vec<ClockId> = write
                .reset
                .iter()
                .map(|(clock, _)| *clock)
                .chain(write.drops.iter().copied())
                .collect();
            if places.iter().any(|clock| cut.option_writes.contains(clock)) {
                return Err(TemporalCause::ConflictingClockWrite { span });
            }
            cut.option_writes.extend(places);
            if let Some(name) = write.nullary {
                cut.leaves.insert(*right, ExprNode::Name(name));
            }
            if let Some((clock, value)) = write.reset {
                cut.resets.push(ResetDraft::single(clock, value, span));
            }
            cut.drop_spans.extend(write.drops.iter().map(|_| span));
            cut.drops.extend(write.drops);
            continue;
        }
        if clocks.bears(located.form, *left, &clause.context) {
            let Some(ExprNode::Record { .. }) = located.node(*right) else {
                return Err(located.outside(*right));
            };
            let Some(path) = self_path(located.form, *left) else {
                return Err(located.outside(*left));
            };
            RecordWrite {
                located,
                context: clause.context.clone(),
                clocks,
                written: &written,
                span,
            }
            .resets(path, *right, &mut cut)?;
            continue;
        }
        // FR-230 "Presence bit": `self.v = c` of an `Option<Clock>` makes
        // the place present and resets its clock to `c`.
        if let Some(clock) = located.option(*left) {
            let in_frame = clocks
                .fields
                .get(clock.index())
                .is_some_and(|field| written.contains(&field.field));
            // A second write of the place, a reset and a drop or two
            // resets, gives it no one presence and value.
            if !cut.option_writes.insert(clock) {
                return Err(TemporalCause::ConflictingClockWrite { span });
            }
            // `self.v = absent` drops the place: absent, its clock
            // unconstrained, and no reset.
            if matches!(located.node(*right), Some(ExprNode::Absent)) {
                if !in_frame {
                    return Err(TemporalCause::ClockWrite { span });
                }
                cut.leaves.insert(conjunct, ExprNode::Boolean(true));
                cut.drops.push(clock);
                cut.drop_spans.push(span);
                continue;
            }
            if located.reads_clock(*right) {
                return Err(TemporalCause::ClockWrite { span });
            }
            let value = match located.constant(*right, clocks) {
                Ok(value) => value,
                Err(TemporalCause::ClockBoundNotConstant { .. }) => {
                    return Err(TemporalCause::ClockWrite { span });
                }
                Err(cause) => return Err(cause),
            };
            let in_frame = clocks
                .fields
                .get(clock.index())
                .is_some_and(|field| written.contains(&field.field));
            if !in_frame {
                return Err(TemporalCause::ClockWrite { span });
            }
            cut.leaves.insert(conjunct, ExprNode::Boolean(true));
            cut.resets.push(ResetDraft::single(clock, value, span));
            continue;
        }
        if let Some(parameter) = located.parameter(*left) {
            if located.reads_clock(*right) {
                return Err(TemporalCause::ClockWrite { span });
            }
            let value = match located.constant(*right, clocks) {
                Ok(value) => value,
                Err(TemporalCause::ClockBoundNotConstant { .. }) => {
                    return Err(TemporalCause::ClockWrite { span });
                }
                Err(cause) => return Err(cause),
            };
            // FR-230 "Operation parameters": a reset of the parameter
            // writes the places of the clock fields the frame names.
            if parameter.range.is_empty() {
                return Err(TemporalCause::ClockWrite { span });
            }
            cut.leaves.insert(conjunct, ExprNode::Boolean(true));
            for clock in &parameter.range {
                let copy = clocks
                    .exact
                    .copy_rational(&value)
                    .map_err(TemporalCause::Stopped)?;
                let mut reset = ResetDraft::single(*clock, copy, span);
                reset.parameter = Some(parameter.position);
                cut.resets.push(reset);
            }
            continue;
        }
        // `self.ts[0].ys[1] = c`: the clock of the element each literal
        // selector names, reset to the exact constant `c`.
        if let Some((clock, slots)) = clocks.selected(located.form, *left, &clause.context) {
            if located.reads_clock(*right) {
                return Err(TemporalCause::ClockWrite { span });
            }
            let value = match located.constant(*right, clocks) {
                Ok(value) => value,
                Err(TemporalCause::ClockBoundNotConstant { .. }) => {
                    return Err(TemporalCause::ClockWrite { span });
                }
                Err(cause) => return Err(cause),
            };
            let in_frame = clocks
                .fields
                .get(clock.index())
                .is_some_and(|field| written.contains(&field.field));
            if !in_frame {
                return Err(TemporalCause::ClockWrite { span });
            }
            cut.leaves.insert(conjunct, ExprNode::Boolean(true));
            let mut reset = ResetDraft::single(clock, value, span);
            reset.slots = slots;
            cut.resets.push(reset);
            continue;
        }
        let Some(clock) = located.clock(*left) else {
            if !located.reads_clock(*left) && located.reads_clock(*right) {
                return Err(located.outside(*right));
            }
            return Err(nested_write(located, conjunct, clocks, &clause.context));
        };
        if located.reads_clock(*right) {
            return Err(TemporalCause::ClockWrite { span });
        }
        let value = match located.constant(*right, clocks) {
            Ok(value) => value,
            Err(TemporalCause::ClockBoundNotConstant { .. }) => {
                return Err(TemporalCause::ClockWrite { span });
            }
            Err(cause) => return Err(cause),
        };
        let in_frame = clocks
            .fields
            .get(clock.index())
            .is_some_and(|field| written.contains(&field.field));
        if !in_frame {
            return Err(TemporalCause::ClockWrite { span });
        }
        cut.leaves.insert(conjunct, ExprNode::Boolean(true));
        cut.resets.push(ResetDraft::single(clock, value, span));
    }
    cut.presence_only = !cut.requires.is_empty() && cut.requires.len() == conjunct_count;
    Ok(cut)
}

/// A postcondition write `self.f = M::T::C(c)` or `self.f = M::T::D` of a
/// variant field whose cases hold clocks (FR-230 "Records, tuples and
/// unions"): the field it writes, the reset of the written case's clock to
/// `c`, which makes it present, the drops of every other case's clock, and
/// the nullary member the data write keeps in place of `M::T::C(c)`, whose
/// clock is no data payload.
struct UnionWrite<'c> {
    field: &'c DeclarationKey,
    reset: Option<(ClockId, Rational)>,
    drops: Vec<ClockId>,
    nullary: Option<fsl_forms::NameForm>,
}

/// The [`UnionWrite`] the conjunct `left = right` is, `None` when `left` is
/// no variant field holding a case's clock.
fn union_write<'c>(
    located: &Located<'_>,
    left: ExprId,
    right: ExprId,
    clocks: &'c Clocks<'_>,
    context: &EffectiveId,
) -> Option<Result<UnionWrite<'c>, TemporalCause>> {
    let path = self_path(located.form, left)?;
    let cases: Vec<(ClockId, &ClockFieldDraft)> = clocks
        .fields
        .iter()
        .enumerate()
        .filter(|(_, clock)| {
            clock.path.len() == path.len() + 1
                && same_place(&clock.path[..path.len()], &path)
                && matches!(clock.path.last(), Some(ClockPlaceStep::Union(_)))
                && clocks.model.conforms(context.clone(), clock.owner.clone())
        })
        .map(|(index, clock)| (ClockId::from_index(index), clock))
        .collect();
    let (_, first) = cases.first()?;
    let span = located.span(right);
    let (name, arguments) = match located.node(right) {
        Some(ExprNode::Call { name, arguments }) => (name, arguments.as_slice()),
        Some(ExprNode::Name(name)) => (name, &[][..]),
        _ => return Some(Err(located.outside(right))),
    };
    let case = name.segments.last()?;
    let mut write = UnionWrite {
        field: &first.field,
        reset: None,
        drops: Vec::new(),
        nullary: None,
    };
    for (clock, field) in &cases {
        let Some(ClockPlaceStep::Union(held)) = field.path.last() else {
            continue;
        };
        if held != case {
            write.drops.push(*clock);
            continue;
        }
        let [argument] = arguments else {
            return Some(Err(TemporalCause::ClockWrite { span }));
        };
        if located.reads_clock(*argument) {
            return Some(Err(TemporalCause::ClockWrite { span }));
        }
        let value = match located.constant(*argument, clocks) {
            Ok(value) => value,
            Err(TemporalCause::ClockBoundNotConstant { .. }) => {
                return Some(Err(TemporalCause::ClockWrite { span }));
            }
            Err(cause) => return Some(Err(cause)),
        };
        write.reset = Some((*clock, value));
        write.nullary = Some(name.clone());
    }
    Some(Ok(write))
}

/// One postcondition conjunct `self.f = literal` writing a clock-bearing
/// record: the clause, the receiver's type, the model's clocks, the fields
/// the operation's frame writes and the conjunct's span.
struct RecordWrite<'w, 'f, 'c> {
    located: &'w Located<'f>,
    context: EffectiveId,
    clocks: &'w Clocks<'c>,
    written: &'w BTreeSet<&'w DeclarationKey>,
    span: Span,
}

impl RecordWrite<'_, '_, '_> {
    /// The clock places of the receiver at `path` or strictly below it.
    fn places_below<'p>(
        &'p self,
        path: &'p [ClockPlaceStep],
    ) -> impl Iterator<Item = (usize, &'p ClockFieldDraft)> + 'p {
        self.clocks
            .fields
            .iter()
            .enumerate()
            .filter(move |(_, clock)| {
                strictly_below(&clock.path, path)
                    && self
                        .clocks
                        .model
                        .conforms(self.context.clone(), clock.owner.clone())
            })
    }

    /// The resets of `self.<path> = literal`: each clock component of the
    /// record literal a reset of its place to its constant, each
    /// clock-bearing component a literal read the same way, each data
    /// component kept. A literal that leaves out a clock component writes
    /// that clock no constant, which no reset admits (`clock-write`).
    fn resets(
        &self,
        path: Vec<ClockPlaceStep>,
        literal: ExprId,
        cut: &mut ResetCut,
    ) -> Result<(), TemporalCause> {
        let mut components = Vec::new();
        self.components(path, literal, cut, &mut components)?;
        cut.resets.extend(
            components
                .into_iter()
                .map(|(clock, value, span)| ResetDraft::single(clock, value, span)),
        );
        Ok(())
    }

    /// The clock components of the record literal `literal` written at
    /// `self.<path>`, each clock with its constant and the constant's span,
    /// as [`Self::resets`] reads them; the constants are cut from the
    /// literal, which stays a data write.
    fn components(
        &self,
        path: Vec<ClockPlaceStep>,
        literal: ExprId,
        cut: &mut ResetCut,
        out: &mut Vec<(ClockId, Rational, Span)>,
    ) -> Result<(), TemporalCause> {
        fold(
            &mut ComponentWalk {
                write: self,
                cut,
                out,
            },
            ComponentNode::Record(Rc::new(path), literal),
        )
    }
}

/// The walk of [`RecordWrite::components`]: one record literal and one of
/// its fields at a time, so the nesting of the literals is not the depth of
/// the native stack.
struct ComponentWalk<'a, 'w, 'f, 'c> {
    write: &'a RecordWrite<'w, 'f, 'c>,
    cut: &'a mut ResetCut,
    out: &'a mut Vec<(ClockId, Rational, Span)>,
}

/// A node of the walk of [`RecordWrite::components`].
enum ComponentNode<'f> {
    /// The record literal `1` written at the path `0`.
    Record(Rc<Vec<ClockPlaceStep>>, ExprId),
    /// The field `name` of a record literal written at `path`, with its
    /// initializer: read in the order of the record's fields, so each
    /// field's refusals and effects come before those of the next field.
    Field {
        path: Rc<Vec<ClockPlaceStep>>,
        name: &'f str,
        initializer: &'f fsl_forms::FieldInitializer,
    },
}

impl<'f> Fold for ComponentWalk<'_, '_, 'f, '_> {
    type Node = ComponentNode<'f>;
    type Frame = ();
    type Out = ();
    type Err = TemporalCause;

    fn enter(
        &mut self,
        node: ComponentNode<'f>,
        kids: &mut Kids<'_, '_, ComponentNode<'f>>,
    ) -> Result<Entered<(), ()>, TemporalCause> {
        let write = self.write;
        let located = write.located;
        match node {
            ComponentNode::Record(path, literal) => {
                let Some(ExprNode::Record { fields, .. }) = located.node(literal) else {
                    return Err(TemporalCause::ClockWrite {
                        span: located.span(literal),
                    });
                };
                self.cut.literals.insert(literal);
                let named: BTreeSet<&str> = fields.iter().map(|(name, _)| name.as_str()).collect();
                let omitted = write.places_below(&path).any(|(_, clock)| {
                    clock.path.get(path.len()).is_some_and(|step| match step {
                        ClockPlaceStep::Field(component) => !named.contains(component.as_str()),
                        ClockPlaceStep::Slot(_) | ClockPlaceStep::Union(_) => false,
                    })
                });
                if omitted {
                    return Err(TemporalCause::ClockWrite {
                        span: located.span(literal),
                    });
                }
                kids.extend(
                    fields
                        .iter()
                        .map(|(name, initializer)| ComponentNode::Field {
                            path: path.clone(),
                            name: name.as_str(),
                            initializer,
                        }),
                );
                Ok(Entered::Open(()))
            }
            ComponentNode::Field {
                path,
                name,
                initializer,
            } => {
                let mut below = path.to_vec();
                below.push(ClockPlaceStep::Field(name.to_owned()));
                let place = write
                    .places_below(&path)
                    .find(|(_, clock)| clock.path == below)
                    .map(|(index, _)| index);
                let bears = write.places_below(&below).next().is_some();
                let fsl_forms::FieldInitializer::Value(value) = initializer else {
                    if place.is_some() || bears {
                        return Err(TemporalCause::ClockWrite { span: write.span });
                    }
                    return Ok(Entered::Done(()));
                };
                if let Some(index) = place {
                    if located.reads_clock(*value) {
                        return Err(TemporalCause::ClockWrite { span: write.span });
                    }
                    let value_span = located.span(*value);
                    let constant = match located.constant(*value, write.clocks) {
                        Ok(constant) => constant,
                        Err(TemporalCause::ClockBoundNotConstant { .. }) => {
                            return Err(TemporalCause::ClockWrite { span: value_span });
                        }
                        Err(cause) => return Err(cause),
                    };
                    let in_frame = write
                        .clocks
                        .fields
                        .get(index)
                        .is_some_and(|field| write.written.contains(&field.field));
                    if !in_frame {
                        return Err(TemporalCause::ClockWrite { span: write.span });
                    }
                    self.cut.removed.insert(*value);
                    self.out
                        .push((ClockId::from_index(index), constant, value_span));
                    Ok(Entered::Done(()))
                } else if bears {
                    kids.push(ComponentNode::Record(Rc::new(below), *value));
                    Ok(Entered::Open(()))
                } else {
                    Ok(Entered::Done(()))
                }
            }
        }
    }

    fn exit(&mut self, (): (), _kids: &mut [()]) -> Result<(), TemporalCause> {
        Ok(())
    }
}

/// A postcondition's clock read under `conjunct` that is no top-level reset:
/// `clock-write` at an equation `self.x = e` that sets a clock, such as one nested under
/// `implies`, and otherwise `clock-read-outside-constraint` at the read.
fn nested_write(
    located: &Located<'_>,
    conjunct: ExprId,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
) -> TemporalCause {
    let mut pending = vec![conjunct];
    while let Some(id) = pending.pop() {
        if let Some(ExprNode::Binary {
            operator: BinaryOperator::Equal,
            left,
            ..
        }) = located.node(id)
        {
            // A clock, or a clock collection written whole (FR-230
            // "Collection-valued writes").
            if located.clock(*left).is_some()
                || collection_write::collection_field(located, *left, clocks, context).is_some()
            {
                return TemporalCause::ClockWrite {
                    span: located.span(id),
                };
            }
        }
        if let Some(node) = located.node(id) {
            pending.extend(node.children());
        }
    }
    located.outside(conjunct)
}

/// The span of the first record literal of a clock-bearing type that is not
/// one of `consumed`, the literals a reset writes: a literal with a clock
/// component is checked only as a reset (FR-230 "Records, tuples and
/// unions").
fn stray_literal(
    located: &Located<'_>,
    clocks: &Clocks<'_>,
    consumed: &BTreeSet<ExprId>,
) -> Option<Span> {
    located
        .form
        .expression
        .iter()
        .filter(|node| !consumed.contains(&node.id()))
        .filter(|node| {
            matches!(node.node(), ExprNode::Record { name, .. } if clocks.model.literal_bears_clock(name))
        })
        .map(|node| located.span(node.id()))
        .min_by_key(|span| span.start)
}

/// The names a postcondition's top-level conjuncts `name = c` write: the
/// `Clock` parameters it may reset.
fn reset_names(clause: &StateClauseDeclaration) -> Vec<String> {
    let body = &clause.body;
    let mut pending = vec![body.root_id()];
    let mut names = Vec::new();
    while let Some(id) = pending.pop() {
        match body.get(id).map(|node| node.node()) {
            Some(ExprNode::Binary {
                operator: BinaryOperator::And,
                left,
                right,
            }) => pending.extend([*left, *right]),
            Some(ExprNode::Binary {
                operator: BinaryOperator::Equal,
                left,
                ..
            }) => {
                if let Some(ExprNode::Name(name)) = body.get(*left).map(|node| node.node()) {
                    if name.segments.len() == 1 {
                        names.push(name.name.clone());
                    }
                }
            }
            _ => {}
        }
    }
    names
}

/// The `Clock` parameters of `clause`'s operation (FR-230 "Operation
/// parameters"), each with its range: the clock fields the operation's
/// frame names when a postcondition of it resets the parameter (in
/// `resets`), every clock field of the model otherwise. A field the frame
/// names only by a receiver-scoped entry (`modifies self.f`, FR-103) is
/// written on the receiver alone, so its places bind on the receiver.
#[implements("FR-230-AC-13", "FR-230-AC-16")]
fn clock_parameters(
    clause: &StateClauseDeclaration,
    clocks: &Clocks<'_>,
    resets: &BTreeSet<(DeclarationKey, String)>,
) -> Vec<ClockParameter> {
    let (Some(operation), Some(key)) = (&clause.operation, &clause.operation_key) else {
        return Vec::new();
    };
    operation_clock_parameters(operation, &clocks.fields, |_, name| {
        resets.contains(&(key.clone(), name.to_owned()))
    })
}

#[implements("FR-230-AC-13", "FR-230-AC-16", "FR-940-AC-6")]
fn operation_clock_parameters(
    operation: &ClauseOperation,
    fields: &[ClockFieldDraft],
    resets: impl Fn(usize, &str) -> bool,
) -> Vec<ClockParameter> {
    let effect = operation.declaration().effect();
    let written: BTreeSet<&DeclarationKey> = effect.written_fields().collect();
    operation
        .declaration()
        .clock_parameters()
        .iter()
        .map(|(position, name)| {
            let reset = resets(*position, name);
            let range: Vec<ClockId> = fields
                .iter()
                .enumerate()
                .filter(|(_, field)| !reset || written.contains(&field.field))
                .map(|(index, _)| ClockId::from_index(index))
                .collect();
            let receiver = if reset {
                range
                    .iter()
                    .copied()
                    .filter(|clock| {
                        fields
                            .get(clock.index())
                            .is_some_and(|field| !effect.modifies.contains(&field.field))
                    })
                    .collect()
            } else {
                Vec::new()
            };
            ClockParameter {
                position: *position,
                name: name.clone(),
                range,
                receiver,
            }
        })
        .collect()
}

/// The span of the first selector `p[s]` in `form` outside a checked use
/// of the selected place (FR-230 "Selection").
fn unchecked_selector(
    form: &ExpressionForm,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
    kind: StateClauseKind,
) -> Option<Span> {
    let mut under_ref = BTreeSet::new();
    let mut permit_path = |operand| {
        let mut at = Some(operand);
        while let Some(id) = at.take() {
            under_ref.insert(id);
            at = match form.expression.get(id).map(|node| node.node()) {
                Some(ExprNode::Field { operand, .. } | ExprNode::Index { operand, .. }) => {
                    Some(*operand)
                }
                _ => None,
            };
        }
    };
    // A clock collection size reads an authenticated collection and leaves
    // its outer selectors to the ordinary index typing and presence proof.
    for node in form.expression.iter() {
        let ExprNode::Size { operand, .. } = node.node() else {
            continue;
        };
        if place_key(form, *operand).is_none() && !clocks.names_slot_domain(form, *operand, context)
        {
            continue;
        }
        permit_path(*operand);
    }
    // A postcondition conjunct `self.ts[0].x = c` resets the element its
    // literal selectors name (FR-230 "Resets by selection"): the selectors
    // of its left side are checked with the reset.
    if kind == StateClauseKind::Postcondition {
        for node in form.expression.iter() {
            let ExprNode::Binary {
                operator: BinaryOperator::Equal,
                left,
                ..
            } = node.node()
            else {
                continue;
            };
            if clocks.selected(form, *left, context).is_none() {
                continue;
            }
            permit_path(*left);
        }
    } else if kind == StateClauseKind::Precondition {
        for node in form.expression.iter() {
            let ExprNode::Binary {
                operator,
                left,
                right,
            } = node.node()
            else {
                continue;
            };
            if clock_op_of(*operator).is_none() {
                continue;
            }
            for operand in [*left, *right] {
                if clocks.positional_read(form, operand, context).is_some() {
                    permit_path(operand);
                }
            }
        }
    }
    for node in form.expression.iter() {
        if matches!(node.node(), ExprNode::Ref(_)) {
            let mut pending = node.children();
            while let Some(child) = pending.pop() {
                if under_ref.insert(child.id()) {
                    pending.extend(child.children());
                }
            }
        }
    }
    let spans = form.spans.of_nodes(&form.expression)?;
    form.expression
        .iter()
        .find(|node| {
            matches!(
                node.node(),
                ExprNode::Select { .. } | ExprNode::Index { .. }
            ) && !under_ref.contains(&node.id())
                && !self_path(form, node.id()).is_some_and(|path| {
                    let Some((ClockPlaceStep::Field(_), parent)) = path.split_last() else {
                        return false;
                    };
                    clocks.fields.iter().any(|clock| {
                        clock.path.len() > parent.len()
                            && same_place(&clock.path[..parent.len()], parent)
                            && matches!(&clock.path[parent.len()], ClockPlaceStep::Field(_))
                            && clocks.model.conforms(context.clone(), clock.owner.clone())
                    })
                })
        })
        .and_then(|node| spans.get(node.id().index()).copied())
}

/// One state clause, its clocks read out: a precondition's guard parts or a
/// postcondition's resets, and the clause body with each clock constraint
/// and reset replaced by the Boolean it contributes to the data reading.
#[implements("FSpec-FR-322-AC-267")]
fn read_clause(
    clause: &mut StateClauseDeclaration,
    clocks: &Clocks<'_>,
    parameters: Vec<ClockParameter>,
    budget: &mut PartBudget,
) -> Result<ClauseClocks, CheckCause> {
    let form = ExpressionForm {
        expression: clause.body.clone(),
        spans: clause.spans.body.clone(),
    };
    if let Some(span) = unchecked_selector(&form, clocks, &clause.context, clause.kind) {
        return Err(timed(TemporalCause::SelectionNotChecked { span }));
    }
    let Some(located) = Located::with_parameters(&form, clocks, &clause.context, parameters) else {
        return Ok(ClauseClocks::None);
    };
    let root = located.root();
    if !located.reads_clock(root) {
        if let Some(span) = stray_literal(&located, clocks, &BTreeSet::new()) {
            return Err(timed(TemporalCause::ClockWrite { span }));
        }
        return Ok(ClauseClocks::None);
    }
    let mut removed = BTreeSet::new();
    let (leaves, read) = match clause.kind {
        StateClauseKind::Invariant | StateClauseKind::Constraint => {
            // A clock collection written whole anywhere but in a
            // postcondition (FR-230 "Collection-valued writes").
            let written = located.form.expression.iter().find(|node| {
                matches!(node.node(), ExprNode::Binary { operator: BinaryOperator::Equal, left, .. }
                    if collection_write::collection_field(&located, *left, clocks, &clause.context).is_some())
            });
            if let Some(node) = written {
                return Err(timed(TemporalCause::ClockWrite {
                    span: located.span(node.id()),
                }));
            }
            return Err(timed(located.outside(root)));
        }
        StateClauseKind::Precondition => {
            if let Some(span) = stray_literal(&located, clocks, &BTreeSet::new()) {
                return Err(timed(TemporalCause::ClockWrite { span }));
            }
            let (dnf, polarity) = guard(&located, clocks, &clause.context, budget)?;
            let parts = dnf
                .into_iter()
                .map(|(literals, clocks)| draft_part(&located, literals, clocks, budget.exact))
                .collect::<Result<Vec<_>, CheckCause>>()?;
            let leaves = polarity
                .into_iter()
                .map(|(id, positive)| (id, ExprNode::Boolean(positive)))
                .collect();
            (leaves, ClauseClocks::Guard(parts))
        }
        StateClauseKind::Postcondition => {
            let mut cut = resets(&located, clause, clocks).map_err(timed)?;
            if let Some(span) = stray_literal(&located, clocks, &cut.literals) {
                return Err(timed(TemporalCause::ClockWrite { span }));
            }
            // A collection written whole and a clock of it reset in one
            // postcondition give that clock no one value.
            if let Some(reset) = cut.resets.iter().find(|reset| {
                let Some(first) = clocks
                    .fields
                    .get(reset.clock.index())
                    .and_then(|clock| clock.path.first())
                else {
                    return false;
                };
                cut.writes.iter().any(
                    |write| matches!(first, ClockPlaceStep::Field(field) if field == write.0.field()),
                )
            }) {
                return Err(timed(TemporalCause::ConflictingClockWrite {
                    span: reset.span,
                }));
            }
            removed = std::mem::take(&mut cut.removed);
            (
                std::mem::take(&mut cut.leaves),
                ClauseClocks::Resets(Box::new(cut)),
            )
        }
    };
    let rewritten = form
        .cut_removing(root, &leaves, &removed)
        .ok_or_else(|| timed(located.outside(root)))?;
    clause.body = rewritten.expression;
    clause.spans.body = rewritten.spans;
    // A postcondition's presence requirement stays in its body, read
    // through its place (FSpec FR-322 `CW-05`).
    if let ClauseClocks::Resets(cut) = &read {
        clause.presence_only_postcondition = cut.presence_only;
        if !cut.requires.is_empty() {
            clause.presence_places = presence_places(&clocks.fields);
        }
    }
    Ok(read)
}

/// The type of `self` for ownership evidence, before requiring its population.
#[implements("FR-230-AC-75", "FR-230-AC-76")]
fn state_context(
    model: &AdmittedModel,
    inputs: &Inputs<'_>,
    span: Span,
) -> Result<EffectiveId, TemporalCause> {
    // A source-object spelling names only the root. A selected model
    // binds self to the root's declaration, keeping all other populations
    // available to named reads and operation contexts.
    let objects: Vec<EffectiveId> = if model.source_package().is_some() {
        model.population_objects().into_iter().collect()
    } else {
        let source = time_source_of(inputs.time_sources, model, inputs.exact)
            .map_err(TemporalCause::Stopped)?
            .ok_or(TemporalCause::TimedStateObject {
                ambiguous: false,
                span,
            })?;
        let mut objects = Vec::new();
        for (key, id) in model.object_types() {
            let node = model
                .model_node_key(key, inputs.exact)
                .map_err(TemporalCause::Stopped)?;
            if node.as_ref() == Some(&source.model_node) {
                objects.push(id);
            }
        }
        objects
    };
    let [context] = objects.as_slice() else {
        return Err(TemporalCause::TimedStateObject {
            ambiguous: !objects.is_empty(),
            span,
        });
    };
    Ok(context.clone())
}

/// The state object of `model` and its population, which a time invariant
/// or `urgent when` predicate reads as `self`.
#[implements("FR-230-AC-75")]
fn state_object(
    model: &AdmittedModel,
    inputs: &Inputs<'_>,
    span: Span,
) -> Result<(EffectiveId, Option<PopulationDomain>), TemporalCause> {
    let context = state_context(model, inputs, span)?;
    let population = population_of(inputs.models, context.clone(), inputs.types, inputs.exact)
        .map_err(TemporalCause::Stopped)?
        .map_err(|_| TemporalCause::TimedStateObject {
            ambiguous: true,
            span,
        })?;
    if population.is_none() {
        return Err(TemporalCause::TimedStateObject {
            ambiguous: false,
            span,
        });
    }
    Ok((context, population))
}

/// A predicate over the state object that reads no clock.
fn state_predicate(
    predicate: &ExpressionForm,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
    population: Option<PopulationDomain>,
) -> Result<PredicateDraft, TemporalCause> {
    if let Some(located) = Located::of(predicate, clocks, context) {
        if located.reads_clock(located.root()) {
            return Err(located.outside(located.root()));
        }
    }
    Ok(PredicateDraft {
        context: context.clone(),
        population,
        predicate: predicate.clone(),
    })
}

fn time_invariant(
    form: &TimeInvariantForm,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
    population: Option<PopulationDomain>,
    budget: &mut PartBudget,
) -> Result<InvariantDraft, CheckCause> {
    let has_ordinary_bound = form
        .bounds
        .iter()
        .any(|bound| matches!(bound, fsl_forms::TimeInvariantBoundForm::Clock(_)));
    let has_quantified_bound = form
        .bounds
        .iter()
        .any(|bound| matches!(bound, fsl_forms::TimeInvariantBoundForm::Quantified(_)));
    if has_ordinary_bound && has_quantified_bound {
        return Err(timed(TemporalCause::TimeInvariantShape { span: form.span }));
    }
    let alternatives = state_alternatives(&form.guard, clocks, context, population, budget)?;
    let mut bounds = Vec::with_capacity(form.bounds.len());
    let mut binders = Vec::new();
    for form_bound in &form.bounds {
        match form_bound {
            fsl_forms::TimeInvariantBoundForm::Clock(bound) => {
                let root = bound.clock.expression.root_id();
                let (clock, slots, site) = if let Some((clock, slots)) =
                    clocks.positional_read(&bound.clock, root, context)
                {
                    (
                        clock,
                        proved_read_slots(&form.guard, &slots).map_err(timed)?,
                        TimedSite::source_with_selectors(
                            bound.span,
                            slots.iter().map(|slot| slot.span).collect(),
                        ),
                    )
                } else {
                    let clock = clocks
                        .read(&bound.clock, root, context)
                        .ok_or(TemporalCause::UnknownClock {
                            span: bound
                                .clock
                                .spans
                                .span(bound.clock.spans.root())
                                .unwrap_or(bound.span),
                        })
                        .map_err(timed)?;
                    (clock, Vec::new(), TimedSite::Source(bound.span))
                };
                bounds.push(ClockConstraintDraft {
                    parameter: None,
                    clock,
                    via: Vec::new(),
                    slots,
                    binding: None,
                    op: if bound.strict {
                        ClockOp::Less
                    } else {
                        ClockOp::LessOrEqual
                    },
                    bound: clocks.quantity(&bound.bound).map_err(timed)?,
                    site,
                });
            }
            fsl_forms::TimeInvariantBoundForm::Quantified(bound) => {
                if bound.quantifier == fsl_forms::QuantifierKind::Exists {
                    return Err(timed(TemporalCause::TimeInvariantShape { span: form.span }));
                }
                let (binding, constraint) = quantified::invariant_bound(bound, clocks, context)?;
                if !binders.contains(&binding) {
                    binders.push(binding);
                }
                bounds.push(constraint);
            }
        }
    }
    // FR-230 "Guarded places": `when P { value(p) <= c }` bounds `p` where
    // `P` establishes `present(p)`.
    if let Some(unproved) = bounds.iter().find(|bound| {
        clocks
            .fields
            .get(bound.clock.index())
            .is_some_and(|field| field.guarded)
            && alternatives
                .iter()
                .any(|alternative| !alternative.presences.contains(&(bound.clock, true)))
    }) {
        return Err(timed(TemporalCause::UnprovedPresence {
            span: unproved.span().unwrap_or(form.span),
        }));
    }
    Ok(InvariantDraft {
        name: form.name.name.clone(),
        source_owner: None,
        alternatives,
        bounds,
        binders,
        span: form.span,
        from_bound: false,
    })
}

/// The alternatives of the state predicate `predicate` about `context`
/// (FR-230 "Presence bit"): the predicate itself, with no presences, when it
/// reads no presence of an `Option<Clock>` place; otherwise its disjunctive
/// form over those presences, `present(self.v)`, `self.v = absent` and
/// `self.v != absent` under `and`, `or` and `not`, each disjunct its
/// presences and its data literals, a disjunct requiring a place both
/// present and absent left out.
///
/// # Errors
///
/// A clock read anywhere in the predicate, or a presence read this slice
/// does not read (another object's place, a quantifier body).
fn state_alternatives(
    predicate: &ExpressionForm,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
    population: Option<PopulationDomain>,
    budget: &mut PartBudget,
) -> Result<Vec<AlternativeDraft>, CheckCause> {
    let located = Located::of(predicate, clocks, context);
    let Some(located) = located.filter(|located| located.presence_first.contains(&true)) else {
        return Ok(vec![AlternativeDraft {
            presences: Vec::new(),
            predicate: state_predicate(predicate, clocks, context, population).map_err(timed)?,
        }]);
    };
    let (dnf, _) = guard(&located, clocks, context, budget)?;
    let mut alternatives = Vec::new();
    for (literals, constraints) in dnf {
        if let Some(constraint) = constraints.first() {
            return Err(timed(TemporalCause::ClockReadOutsideConstraint {
                span: constraint
                    .span()
                    .unwrap_or_else(|| located.span(located.root())),
            }));
        }
        let (presences, literals): (Vec<_>, Vec<_>) = literals
            .into_iter()
            .partition(|(literal, _)| matches!(literal, DataLiteral::Presence(_)));
        let mut presences: Vec<(ClockId, bool)> = presences
            .into_iter()
            .filter_map(|(literal, positive)| match literal {
                DataLiteral::Presence(clock) => Some((clock, positive)),
                _ => None,
            })
            .collect();
        presences.sort();
        presences.dedup();
        if presences.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            continue;
        }
        let data = if literals.is_empty() {
            // `true`, spanning the whole predicate: the site the
            // alternative's presences are located at.
            let span = located.span(located.root());
            let expression = fsl_forms::Expression::boolean(true);
            let spans = fsl_forms::ExpressionSpans::new(span)
                .map_err(|_| timed(located.outside(located.root())))?;
            ExpressionForm { expression, spans }
        } else {
            part_predicate(&located, &literals)
                .ok_or_else(|| timed(located.outside(located.root())))?
        };
        alternatives.push(AlternativeDraft {
            presences,
            predicate: PredicateDraft {
                context: context.clone(),
                population: population.clone(),
                predicate: data,
            },
        });
    }
    Ok(alternatives)
}

/// The time invariants the package's `max` constraints on clocks state
/// (FR-230 "Clock constraints on a type"): for each constraint and each
/// object type holding a clock it bounds, `true` with the bound `x <= c` on
/// each such clock, read at every live place of it (each held slot of a
/// collection, a present optional member). A constraint on a clock alias
/// bounds the clocks typed by the alias; one on `ix://filament/native/Clock`
/// every clock of the model.
///
/// # Errors
///
/// `time-invariant-shape` for a `min` constraint, which no conjunction of
/// upper bounds states.
fn clock_bounds(
    model: &AdmittedModel,
    clocks: &Clocks<'_>,
    inputs: &Inputs<'_>,
    span: Span,
) -> Result<Vec<InvariantDraft>, CheckCause> {
    let mut drafts = Vec::new();
    for bound in model.clock_bounds() {
        if !bound.upper {
            return Err(timed(TemporalCause::TimeInvariantShape { span }));
        }
        let mut by_owner: BTreeMap<EffectiveId, Vec<ClockConstraintDraft>> = BTreeMap::new();
        for (index, field) in clocks.fields.iter().enumerate() {
            if bound
                .alias
                .as_ref()
                .is_some_and(|alias| !field.aliases.contains(alias))
            {
                continue;
            }
            let slots = field
                .path
                .iter()
                .filter(|step| matches!(step, ClockPlaceStep::Slot(_)))
                .map(|_| ClockSlotRef::Family)
                .collect();
            by_owner
                .entry(field.owner.clone())
                .or_default()
                .push(ClockConstraintDraft {
                    parameter: None,
                    clock: ClockId::from_index(index),
                    via: Vec::new(),
                    slots,
                    binding: None,
                    op: ClockOp::LessOrEqual,
                    bound: inputs
                        .exact
                        .copy_rational(&bound.value)
                        .map_err(CheckCause::Stopped)?,
                    site: TimedSite::Source(span),
                });
        }
        for (owner, bounds) in by_owner {
            let population =
                population_of(inputs.models, owner.clone(), inputs.types, inputs.exact)
                    .map_err(CheckCause::Stopped)?
                    .map_err(|_| {
                        timed(TemporalCause::TimedStateObject {
                            ambiguous: true,
                            span,
                        })
                    })?;
            let expression = fsl_forms::Expression::boolean(true);
            let spans = fsl_forms::ExpressionSpans::at_point(&expression, span.start)
                .map_err(|_| timed(TemporalCause::TimeInvariantShape { span }))?;
            drafts.push(InvariantDraft {
                name: bound.key.node.clone(),
                source_owner: None,
                // A bound reads a guarded place only where it is live.
                alternatives: vec![AlternativeDraft {
                    presences: Vec::new(),
                    predicate: PredicateDraft {
                        context: owner,
                        population,
                        predicate: ExpressionForm { expression, spans },
                    },
                }],
                bounds,
                binders: Vec::new(),
                span,
                from_bound: true,
            });
        }
    }
    Ok(drafts)
}

fn urgency(
    form: &UrgentForm,
    source_owner: Option<RawSourceRef>,
    model: &AdmittedModel,
    clocks: &Clocks<'_>,
    state: impl FnOnce() -> Result<(EffectiveId, Option<PopulationDomain>), TemporalCause>,
    guarded: &BTreeMap<DeclarationKey, String>,
    budget: &mut PartBudget,
) -> Result<UrgencyDraft, CheckCause> {
    match &form.target {
        UrgentTarget::When(predicate) => {
            let (context, population) = state().map_err(timed)?;
            Ok(UrgencyDraft::When {
                name: form.name.name.clone(),
                span: form.span,
                source_owner,
                alternatives: state_alternatives(predicate, clocks, &context, population, budget)?,
            })
        }
        UrgentTarget::Operation(operation) => {
            let keys = model.tick_operation_keys(operation);
            let [key] = keys.as_slice() else {
                return Err(timed(TemporalCause::UrgentOperation {
                    name: operation.name.clone(),
                    ambiguous: !keys.is_empty(),
                    span: operation.span,
                }));
            };
            if let Some(clock) = guarded.get(*key) {
                return Err(timed(TemporalCause::UrgentGuardReadsClock {
                    clock: clock.clone(),
                    span: form.span,
                }));
            }
            Ok(UrgencyDraft::Operation {
                name: form.name.name.clone(),
                span: form.span,
                operation: (*key).clone(),
                operation_name: operation
                    .segments
                    .last()
                    .cloned()
                    .unwrap_or_else(|| operation.name.clone()),
            })
        }
    }
}

/// FR-230's first step: read every clock out of the unit's state clauses,
/// and resolve every time invariant and `urgent` declaration, before the
/// clauses are typed.
///
/// # Errors
///
/// The located refusal of the first ill-formed timed member: a clock of a
/// model that is not dense, then, clause by clause, a clock read outside an
/// atomic clock constraint or a clock write other than a reset of the
/// frame, then a time invariant or `urgent` declaration with no timed
/// model or an ill-formed bound, operation or predicate. A guard whose
/// disjunctive form outgrows the node limit is refused as resource
/// exhausted.
pub(crate) fn prepare(
    inputs: &Inputs<'_>,
    state_clauses: &mut [StateClauseDeclaration],
) -> Result<TimedDrafts, SemanticCheckRefusal> {
    // FR-146 over the clock-reading declarations, which have no function
    // node for the value checker's measure check to reach (FR-091-AC-30).
    if let Some((cycle, name)) = reading::unmeasured_cycle(inputs.clock_reading) {
        return Err(SemanticCheckRefusal {
            location: filament_semantic_value::location::ExpressionLocation::root(
                filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
                    name: clock_reading_site(name),
                },
            ),
            cause: Box::new(CheckCause::UnprovedDecrease {
                cycle,
                obligation: super::refusal::MeasureObligation::MissingMeasure,
            }),
        });
    }
    prepare_models(inputs, state_clauses)
}

/// A timed predicate's spans are relative to the declaration's own unit.
#[implements("FR-230-AC-2", "FR-900-AC-8")]
#[implements("FR-230-AC-61", "FR-230-AC-75")]
fn declaration_refusal(form: &TimedDeclaration, cause: CheckCause) -> SemanticCheckRefusal {
    use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
    SemanticCheckRefusal {
        location: ExpressionLocation::root(ExpressionOwner::TypeDeclaration {
            name: form.source_owner().to_owned(),
        }),
        cause: Box::new(cause),
    }
}

/// The name of one timed declaration, used to bind it to the time source
/// selected by FR-230's owning-time-source rule.
fn timed_declaration_name(declaration: &TimedDeclaration) -> &str {
    match declaration {
        TimedDeclaration::TimeInvariant(form) => &form.name.name,
        TimedDeclaration::Urgent(form) => &form.name.name,
        TimedDeclaration::TimeSource { .. } | TimedDeclaration::ClockType(_) => "",
    }
}

/// Select a timed declaration's source from the models named by its reads.
#[implements("FR-230-AC-2", "FR-900-AC-8")]
#[implements("FR-230-AC-75")]
fn timed_declaration_owner(
    declaration: &TimedDeclaration,
    inputs: &Inputs<'_>,
    timed_models: &[(&str, &AdmittedModel)],
) -> Result<String, TemporalCause> {
    let declaration_span = match declaration {
        TimedDeclaration::TimeInvariant(form) if inputs.time_sources.is_empty() => {
            return Err(TemporalCause::TimeInvariantWithoutTimeSource { span: form.span });
        }
        TimedDeclaration::Urgent(form) if inputs.time_sources.is_empty() => {
            return Err(TemporalCause::UrgencyWithoutTimeSource { span: form.span });
        }
        TimedDeclaration::TimeInvariant(form) => form.span,
        TimedDeclaration::Urgent(form) => form.span,
        TimedDeclaration::TimeSource { .. } | TimedDeclaration::ClockType(_) => {
            return Err(TemporalCause::AmbiguousTimedDeclaration {
                span: declaration.span(),
            });
        }
    };
    if let [only] = timed_models {
        return Ok(only.0.to_owned());
    }
    let mut expressions = Vec::new();
    let mut operation_alias = None;
    let mut operation_span = declaration_span;
    match declaration {
        TimedDeclaration::TimeInvariant(form) => {
            expressions.push(&form.guard);
            for bound in &form.bounds {
                match bound {
                    fsl_forms::TimeInvariantBoundForm::Clock(bound) => {
                        expressions.push(&bound.clock);
                    }
                    fsl_forms::TimeInvariantBoundForm::Quantified(bound) => {
                        expressions.push(&bound.collection);
                        expressions.push(&bound.clock);
                    }
                }
            }
        }
        TimedDeclaration::Urgent(form) => match &form.target {
            UrgentTarget::When(expression) => expressions.push(expression),
            UrgentTarget::Operation(operation) => {
                operation_alias = operation.segments.first().map(String::as_str);
                operation_span = operation.span;
            }
        },
        TimedDeclaration::TimeSource { .. } | TimedDeclaration::ClockType(_) => {
            return Err(TemporalCause::AmbiguousTimedDeclaration {
                span: declaration.span(),
            });
        }
    }

    let mut evidence: Vec<(Vec<String>, Span)> = Vec::new();
    if let Some(alias) = operation_alias {
        let owners = timed_models
            .iter()
            .filter(|(candidate, _)| *candidate == alias)
            .map(|(candidate, _)| (*candidate).to_owned())
            .collect::<Vec<_>>();
        if !owners.is_empty() {
            evidence.push((owners, operation_span));
        }
    }
    for expression in expressions {
        for node in expression.expression.iter() {
            match node.node() {
                ExprNode::Name(name) if name.segments.len() > 1 => {
                    let owners = timed_models
                        .iter()
                        .filter(|(candidate, _)| **candidate == name.segments[0])
                        .map(|(candidate, _)| (*candidate).to_owned())
                        .collect::<Vec<_>>();
                    if !owners.is_empty() {
                        evidence.push((owners, name.span));
                    }
                }
                ExprNode::Field { .. } => {
                    let Some(path) = self_path(expression, node.id()) else {
                        continue;
                    };
                    let names: Vec<&str> = path
                        .iter()
                        .filter_map(|step| match step {
                            ClockPlaceStep::Field(name) => Some(name.as_str()),
                            ClockPlaceStep::Slot(_) | ClockPlaceStep::Union(_) => None,
                        })
                        .collect();
                    let mut owners = Vec::new();
                    for (candidate, model) in timed_models.iter() {
                        let context = match state_context(model, inputs, declaration_span) {
                            Ok(context) => context,
                            Err(cause @ TemporalCause::Stopped(_)) => return Err(cause),
                            Err(_) => continue,
                        };
                        let declared =
                            model_declares_field_path(inputs.types, &context, &names, inputs.exact)
                                .map_err(TemporalCause::Stopped)?;
                        if declared
                            || clock_fields(model).iter().any(|clock| {
                                model.conforms(context.clone(), clock.owner.clone())
                                    && clock
                                        .path
                                        .iter()
                                        .filter_map(|step| match step {
                                            ClockPlaceStep::Field(name) => Some(name.as_str()),
                                            ClockPlaceStep::Slot(_) | ClockPlaceStep::Union(_) => {
                                                None
                                            }
                                        })
                                        .eq(names.iter().copied())
                            })
                        {
                            owners.push((*candidate).to_owned());
                        }
                    }
                    if !owners.is_empty() {
                        let span = match node.node() {
                            ExprNode::Field {
                                member_span: Some(span),
                                ..
                            } => *span,
                            _ => declaration_span,
                        };
                        evidence.push((owners, span));
                    }
                }
                _ => {}
            }
        }
    }

    evidence.sort_by_key(|(_, span)| span.start);

    let mut possible: BTreeSet<String> = timed_models
        .iter()
        .map(|(alias, _)| (*alias).to_owned())
        .collect();
    let mut evidence_span = declaration_span;
    for (owners, span) in evidence {
        let next: BTreeSet<String> = owners.into_iter().collect();
        possible = possible.intersection(&next).cloned().collect();
        evidence_span = span;
        if possible.is_empty() {
            return Err(TemporalCause::AmbiguousTimedDeclaration { span });
        }
    }
    match possible.iter().next() {
        Some(owner) if possible.len() == 1 && evidence_span != declaration_span => {
            Ok(owner.clone())
        }
        _ => Err(TemporalCause::AmbiguousTimedDeclaration {
            span: declaration_span,
        }),
    }
}

/// Whether `context` declares every field in the self-rooted path.
fn model_declares_field_path(
    types: &TypeEnvironment,
    context: &EffectiveId,
    path: &[&str],
    exact: Exact<'_>,
) -> Result<bool, filament_exact::Stop> {
    let Some((first, rest)) = path.split_first() else {
        return Ok(false);
    };
    let Some(attribute) = types.attribute(context.clone(), first) else {
        return Ok(false);
    };
    let composite = |key: &NodeKey| types.composite(key, exact.bounds(), exact.storage());
    let mut value_type = attribute.field().value_type();
    for name in rest {
        let field_type = match value_type {
            ValueType::Reference(object) => types
                .attribute(object.clone(), name)
                .map(|attribute| attribute.field().value_type()),
            ValueType::Composite(key) => {
                composite(key)?.and_then(|composite| match composite.shape() {
                    CompositeShape::Record(fields) => fields
                        .iter()
                        .find(|field| field.name() == *name)
                        .map(|field| field.value_type()),
                    CompositeShape::Union(members) => members
                        .iter()
                        .find(|member| member.identifier() == *name)
                        .and_then(|member| member.positions().first()),
                    CompositeShape::Tuple(_) => None,
                })
            }
            ValueType::Option(inner) => match inner.payload() {
                ValueType::Reference(object) => types
                    .attribute(object.clone(), name)
                    .map(|attribute| attribute.field().value_type()),
                ValueType::Composite(key) => {
                    composite(key)?.and_then(|composite| match composite.shape() {
                        CompositeShape::Record(fields) => fields
                            .iter()
                            .find(|field| field.name() == *name)
                            .map(|field| field.value_type()),
                        CompositeShape::Union(_) | CompositeShape::Tuple(_) => None,
                    })
                }
                _ => None,
            },
            _ => None,
        };
        let Some(field_type) = field_type else {
            return Ok(false);
        };
        value_type = field_type;
    }
    Ok(true)
}

/// Record each `Clock` parameter of `operation` once among `ranges`.
fn note_parameter_ranges(
    ranges: &mut Vec<CheckedClockParameterRange>,
    operation: &ClauseOperation,
    parameters: &[ClockParameter],
    exact: Exact<'_>,
) -> Result<(), filament_exact::Stop> {
    for parameter in parameters {
        let listed = ranges.iter().any(|listed| {
            listed.position() == parameter.position
                && listed.operation().declaring() == operation.declaring()
                && listed.operation().declaration().name() == operation.declaration().name()
        });
        if !listed {
            ranges.push(construct::checked_clock_parameter_range(
                super::declaration_copy::clause_operation(
                    operation,
                    exact.bounds(),
                    exact.storage(),
                )?,
                parameter.position,
                parameter.range.clone(),
                parameter.receiver.clone(),
            ));
        }
    }
    Ok(())
}

#[implements("FR-480-AC-22")]
#[implements("FR-254-AC-19")]
#[implements("FR-230-AC-2", "FR-900-AC-8")]
#[implements("FR-230-AC-61", "FR-230-AC-75")]
#[implements("FR-230-AC-73")]
fn prepare_models(
    inputs: &Inputs<'_>,
    state_clauses: &mut [StateClauseDeclaration],
) -> Result<TimedDrafts, SemanticCheckRefusal> {
    let mut budget = PartBudget {
        limit: inputs.nodes,
        used: 0,
        exact: inputs.exact,
        locate: inputs.locate,
    };
    // FR-230 "Clock-reading declarations": each body is checked once. A call
    // this check does not expand reaches the value checker, which refuses it
    // (`CheckCause::ClockReadingCall`).
    let declarations = reading::Declarations::new(
        inputs.clock_reading,
        inputs.models,
        inputs.spellings,
        inputs.source_owners,
    );
    for declaration in inputs.clock_reading {
        reading::check_declaration(declaration, &declarations)
            .map_err(|cause| refusal(timed(cause)))?;
    }
    for body in inputs.operation_bodies {
        if let Some(span) = reading::first_call(&declarations, &body.body, &body.spans.body) {
            return Err(refusal(timed(TemporalCause::ClockReadOutsideConstraint {
                span,
            })));
        }
    }
    let stopped = |stop| refusal(CheckCause::Stopped(stop));
    let source_of = |model: &AdmittedModel| {
        inputs
            .time_sources
            .iter()
            .find_map(
                |source| match source.covers_clocks_of(model, inputs.exact) {
                    Ok(true) => Some(Ok(source)),
                    Ok(false) => None,
                    Err(stop) => Some(Err(stop)),
                },
            )
            .transpose()
    };
    let clocks_of = |model| {
        let fields = clock_fields(model);
        let target = match source_of(model)? {
            Some(source) => match inputs.units.target(&source.unit, inputs.exact) {
                Ok(target) => target,
                Err(super::refusal::TimeUnitCause::Stopped(stop)) => return Err(stop),
                Err(_) => None,
            },
            None => None,
        };
        Ok::<_, filament_exact::Stop>(Clocks {
            model,
            fields,
            units: inputs.units,
            target,
            rational_bits: inputs.rational_bits,
            declarations: &declarations,
            exact: inputs.exact,
        })
    };
    // A clock of a tick model refuses at its time declaration; one of an
    // untimed model at its first read, or at the model's declaration when no
    // clause reads it.
    for model in inputs.models {
        let clocks = clocks_of(model).map_err(stopped)?;
        let source_field = model.first_source_clock();
        // A clock, or a bound on clocks (FR-230-AC-25), needs dense time.
        let field = match (clocks.fields.first(), model.clock_bounds().next()) {
            (Some(field), _) => source_field
                .as_ref()
                .map_or_else(|| field.name.clone(), |(name, _)| name.clone()),
            (None, Some(bound)) => bound.key.node.clone(),
            (None, None) => continue,
        };
        let span = match source_of(model).map_err(stopped)? {
            Some(source) if matches!(source.source, TimeSourceKind::Dense) => {
                // A place under an optional member is guarded by a presence
                // FR-230 does not yet give S3 a reading of (STD-493 item
                // 17), except an `Option<Clock>`, a union case and an
                // element of a bounded `Sequence<Option<Clock>>`, whose
                // presences are bits or data.
                if AdmittedModel::clock_places(model).iter().any(|place| {
                    place.optional && !((place.bit && bit_path(&place.path)) || place.case)
                }) {
                    return Err(refusal(CheckCause::TimedNotChecked {
                        construct: TimedConstruct::Clock,
                        span: source.span,
                    }));
                }
                continue;
            }
            Some(source) => Some(source_field.as_ref().map_or(source.span, |(_, span)| *span)),
            None => source_field.as_ref().map(|(_, span)| *span).or_else(|| {
                state_clauses
                    .iter()
                    .find_map(|clause| {
                        let form = ExpressionForm {
                            expression: clause.body.clone(),
                            spans: clause.spans.body.clone(),
                        };
                        Located::of(&form, &clocks, &clause.context)
                            .and_then(|located| located.first(located.root()))
                    })
                    .or_else(|| {
                        model
                            .alias()
                            .and_then(|alias| inputs.model_spans.get(alias))
                            .copied()
                    })
            }),
        };
        if let Some(span) = span {
            return Err(refusal(timed(TemporalCause::ClockWithoutDenseTime {
                field,
                span,
            })));
        }
    }
    let declarations: Vec<&TimedDeclaration> = inputs
        .timed_forms
        .iter()
        .filter(|form| {
            matches!(
                form,
                TimedDeclaration::TimeInvariant(_) | TimedDeclaration::Urgent(_)
            )
        })
        .collect();
    let mut timed_models: Vec<(&str, &AdmittedModel)> = Vec::new();
    for source in inputs.time_sources {
        let model = timed_model_of(source, inputs.models, inputs.exact).map_err(stopped)?;
        if let Some((alias, model)) =
            model.and_then(|model| model.alias().map(|alias| (alias, model)))
        {
            timed_models.push((alias, model));
        }
    }
    let declaration_owners: BTreeMap<String, String> = declarations
        .iter()
        .map(|form| {
            let owner = timed_declaration_owner(form, inputs, &timed_models)
                .map_err(|cause| declaration_refusal(form, timed(cause)))?;
            Ok((timed_declaration_name(form).to_owned(), owner))
        })
        .collect::<Result<_, SemanticCheckRefusal>>()?;
    let mut models = Vec::new();
    for source in inputs.time_sources {
        let Some(model) = timed_model_of(source, inputs.models, inputs.exact).map_err(stopped)?
        else {
            continue;
        };
        let declarations: Vec<&TimedDeclaration> = declarations
            .iter()
            .copied()
            .filter(|form| {
                // FR-480-AC-22: a declaration belongs to the model its own
                // unit binds the alias to, not to every model of the alias.
                inputs.spellings.reads(
                    inputs.source_owners.get(timed_declaration_name(form)),
                    model,
                ) && model.alias().is_some_and(|alias| {
                    declaration_owners
                        .get(timed_declaration_name(form))
                        .map(String::as_str)
                        == Some(alias)
                })
            })
            .collect();
        let clocks = clocks_of(model).map_err(stopped)?;
        // The `Clock` parameters some postcondition of their operation
        // resets, by the operation's key and the parameter's name.
        let operation_resets: BTreeSet<(DeclarationKey, String)> = state_clauses
            .iter()
            .filter(|clause| clause.kind == StateClauseKind::Postcondition)
            .filter_map(|clause| Some((clause.operation_key.clone()?, clause)))
            .flat_map(|(key, clause)| {
                reset_names(clause)
                    .into_iter()
                    .map(move |name| (key.clone(), name))
            })
            .collect();
        let mut guards = Vec::new();
        let mut resets = Vec::new();
        let mut parameter_ranges = Vec::new();
        // The clock each guarded operation's guard reads first, for
        // `urgent O`.
        let mut guarded = BTreeMap::new();
        for (index, clause) in state_clauses.iter_mut().enumerate() {
            if model.type_key(clause.context.clone()).is_none() {
                continue;
            }
            let parameters = clock_parameters(clause, &clocks, &operation_resets);
            if let Some(operation) = &clause.operation {
                note_parameter_ranges(&mut parameter_ranges, operation, &parameters, inputs.exact)
                    .map_err(stopped)?;
            }
            match read_clause(clause, &clocks, parameters, &mut budget).map_err(refusal)? {
                ClauseClocks::None => {}
                ClauseClocks::Guard(parts) => {
                    let first = parts
                        .iter()
                        .flat_map(|part| &part.clocks)
                        .next()
                        .and_then(|constraint| clocks.fields.get(constraint.clock.index()));
                    if let (Some(key), Some(clock)) = (&clause.operation_key, first) {
                        guarded
                            .entry(key.clone())
                            .or_insert_with(|| clock.name.clone());
                    }
                    guards.push((index, parts));
                }
                ClauseClocks::Resets(cut) => {
                    let cut = *cut;
                    if let (false, Some(operation)) = (
                        cut.resets.is_empty()
                            && cut.writes.is_empty()
                            && cut.drops.is_empty()
                            && cut.requires.is_empty(),
                        &clause.operation,
                    ) {
                        resets.push(ResetsDraft {
                            clause: clause.name.clone(),
                            index,
                            span: clause.spans.declaration,
                            point: clause.execution_point.clone(),
                            operation: super::declaration_copy::clause_operation(
                                operation,
                                inputs.exact.bounds(),
                                inputs.exact.storage(),
                            )
                            .map_err(stopped)?,
                            context: clause.context.clone(),
                            resets: cut.resets,
                            writes: cut.writes,
                            drops: cut.drops,
                            drop_spans: cut.drop_spans,
                            requires: cut.requires,
                            require_spans: cut.require_spans,
                        });
                    }
                }
            }
        }
        selection_presence(&resets, state_clauses).map_err(|cause| refusal(timed(cause)))?;
        unwritten_presence(&resets, &guards, state_clauses)
            .map_err(|cause| refusal(timed(cause)))?;
        let mut invariants = Vec::new();
        let mut urgency_drafts = Vec::new();
        for form in &declarations {
            let span = match form {
                TimedDeclaration::TimeInvariant(form) => form.span,
                TimedDeclaration::Urgent(form) => form.span,
                TimedDeclaration::TimeSource { .. } | TimedDeclaration::ClockType(_) => continue,
            };
            let state = || state_object(model, inputs, span);
            let at_declaration = |cause| declaration_refusal(form, cause);
            match form {
                TimedDeclaration::TimeInvariant(form) => {
                    let (context, population) = state().map_err(timed).map_err(at_declaration)?;
                    let mut invariant =
                        time_invariant(form, &clocks, &context, population, &mut budget)
                            .map_err(at_declaration)?;
                    invariant.source_owner = inputs.source_owners.get(&form.name.name).cloned();
                    invariants.push(invariant);
                }
                TimedDeclaration::Urgent(form) => {
                    urgency_drafts.push(
                        urgency(
                            form,
                            inputs.source_owners.get(&form.name.name).cloned(),
                            model,
                            &clocks,
                            state,
                            &guarded,
                            &mut budget,
                        )
                        .map_err(at_declaration)?,
                    );
                }
                TimedDeclaration::TimeSource { .. } | TimedDeclaration::ClockType(_) => {}
            }
        }
        invariants.extend(clock_bounds(model, &clocks, inputs, source.span).map_err(refusal)?);
        let dimensions = model
            .object_types()
            .map(|(_, object)| {
                let dimension = clocks
                    .fields
                    .iter()
                    .filter(|clock| model.conforms(object.clone(), clock.owner.clone()))
                    .filter_map(ClockFieldDraft::bound)
                    .try_fold(0_u64, u64::checked_add);
                (object, dimension)
            })
            .collect();
        models.push(ModelDraft {
            model: source.model.clone(),
            model_node: source.model_node.clone(),
            clocks: clocks.fields,
            clock_parameters: parameter_ranges,
            dimensions,
            guards,
            resets,
            invariants,
            urgency: urgency_drafts,
        });
    }
    Ok(TimedDrafts { models })
}

/// What [`check`] reads of the unit beside the drafts.
pub(crate) struct Checking<'d, 'a> {
    pub(crate) declarations: &'d ClauseDeclarations<'a>,
    pub(crate) state_clauses: &'d [StateClauseDeclaration],
    pub(crate) complete_value: bool,
    /// The guarded clock places of the model being checked, whose presence
    /// a predicate reads as data (FR-230 "Presence is derived").
    pub(crate) presence_places: &'d [PresencePlace],
}

/// The element type of the collection field `field` of `context`, as the
/// clause checker types it.
fn element_type(
    checking: &Checking<'_, '_>,
    context: &EffectiveId,
    path: &[String],
    span: Span,
    exact: Exact<'_>,
) -> Result<ValueType, SemanticCheckRefusal> {
    let not_checked = || {
        refusal(CheckCause::TimedNotChecked {
            construct: TimedConstruct::Clock,
            span,
        })
    };
    let stopped = |stop| refusal(CheckCause::Stopped(stop));
    let types = checking.declarations.scope.types();
    let (first, below) = path.split_first().ok_or_else(not_checked)?;
    let mut value_type = types
        .attribute(context.clone(), first)
        .map(|attribute| attribute.field().value_type())
        .ok_or_else(not_checked)?;
    // Each record field on the way to the collection.
    for name in below {
        let ValueType::Composite(key) = value_type else {
            return Err(not_checked());
        };
        let Some(CompositeShape::Record(fields)) = types
            .composite(key, exact.bounds(), exact.storage())
            .map_err(stopped)?
            .map(|declaration| declaration.shape())
        else {
            return Err(not_checked());
        };
        value_type = fields
            .iter()
            .find(|field| field.name() == name)
            .map(|field| field.value_type())
            .ok_or_else(not_checked)?;
    }
    match value_type {
        ValueType::Collection(collection) => collection
            .element()
            .checked_copy(exact.bounds(), exact.storage())
            .map_err(stopped),
        _ => Err(not_checked()),
    }
}

/// One predicate typed by the clause checker, its refusal located in its
/// own spans.
fn typed(
    view: &ClauseView<'_>,
    form: &ExpressionForm,
    checking: &Checking<'_, '_>,
    cx: &mut CheckContext<'_, ClauseDeclarations<'_>>,
) -> Result<((CheckedTimedPredicate, PredicateFacts), u64), SemanticCheckRefusal> {
    typed_in(view, form, checking.declarations, cx, None)
}

/// [`typed`] against `declarations`; a population position (FR-391) when
/// `named` is given, which then scopes the populations the predicate names.
fn typed_in(
    view: &ClauseView<'_>,
    form: &ExpressionForm,
    declarations: &ClauseDeclarations<'_>,
    cx: &mut CheckContext<'_, ClauseDeclarations<'_>>,
    named: Option<NamedScope>,
) -> Result<((CheckedTimedPredicate, PredicateFacts), u64), SemanticCheckRefusal> {
    let reborrowed = &mut cx.reborrow(declarations.scope);
    let typed = match named {
        Some(named) => check_clause_named(view, declarations, reborrowed, named),
        None => check_clause(view, declarations, reborrowed),
    }
    .map_err(|refused| {
        let located = form
            .spans
            .span_at(&refused.location)
            .or_else(|| form.spans.span(form.spans.root()))
            .unwrap_or(Span { start: 0, end: 0 });
        // A population name that names nothing is located at its second
        // segment (FR-391 "Resolution").
        let span = match refused.cause.as_ref() {
            CheckCause::MissingSegment { offset, span, .. } => {
                let name = span.unwrap_or(located);
                Span {
                    start: name.start.saturating_add(*offset).min(name.end),
                    end: name.end,
                }
            }
            _ => located,
        };
        refusal(timed(TemporalCause::TimedPredicate {
            cause: refused.cause,
            span,
        }))
    })?;
    Ok((
        (
            {
                // Whether the predicate reads `self`, its first slot (FR-230
                // "Time invariants and urgency").
                let reads_self = typed.body.reads_local(0);
                construct::checked_timed_predicate(
                    typed.parameters,
                    Some(typed.body),
                    None,
                    reads_self,
                    typed.slots,
                )
            },
            PredicateFacts::new(typed.slot_names),
        ),
        typed.nodes_used,
    ))
}

/// `alternative` with its data predicate typed as a state predicate.
fn typed_alternative(
    alternative: AlternativeDraft,
    source_owner: Option<&RawSourceRef>,
    checking: &Checking<'_, '_>,
    named: &NamedScope,
    cx: &mut CheckContext<'_, ClauseDeclarations<'_>>,
    nodes_used: &mut u64,
) -> Result<(CheckedClockAlternative, PredicateFacts), SemanticCheckRefusal> {
    typed_alternative_in(
        alternative,
        source_owner,
        checking,
        checking.declarations,
        named,
        cx,
        nodes_used,
    )
}

/// [`typed_alternative`] against `declarations`, whose location roots the
/// typed predicate's nodes.
fn typed_alternative_in(
    alternative: AlternativeDraft,
    source_owner: Option<&RawSourceRef>,
    checking: &Checking<'_, '_>,
    declarations: &ClauseDeclarations<'_>,
    named: &NamedScope,
    cx: &mut CheckContext<'_, ClauseDeclarations<'_>>,
    nodes_used: &mut u64,
) -> Result<(CheckedClockAlternative, PredicateFacts), SemanticCheckRefusal> {
    let (predicate, used) = typed_in(
        &state_view(
            &alternative.predicate,
            source_owner,
            checking.complete_value,
            checking.presence_places,
        ),
        &alternative.predicate.predicate,
        declarations,
        cx,
        Some(named.clone()),
    )?;
    *nodes_used = (*nodes_used).max(used);
    let (predicate, facts) = predicate;
    Ok((
        construct::checked_clock_alternative(alternative.presences, predicate),
        facts,
    ))
}

fn state_view<'v>(
    draft: &'v PredicateDraft,
    source_owner: Option<&'v RawSourceRef>,
    complete_value: bool,
    presence_places: &'v [PresencePlace],
) -> ClauseView<'v> {
    ClauseView {
        source_owner,
        domain_owner: None,
        kind: StateClauseKind::Invariant,
        complete_value,
        context: Some(draft.context.clone()),
        receiver: Some(("self", ValueType::Reference(draft.context.clone()))),
        operation: None,
        authored_operation: None,
        context_population: draft.population.clone(),
        frame_population: None,
        binders: &[],
        presence_places,
        body: &draft.predicate.expression,
    }
}

/// FR-230's second step: type each guard part's data predicate and each
/// time invariant's and `urgent when`'s predicate, and record one
/// [`TimedModelDraft`] per dense time source. Returns the models with the
/// package's running node total after them.
///
/// # Errors
///
/// The clause checker's refusal of a predicate, located at the node it
/// names.
/// The guard part `part` of the precondition `clause` with its data
/// predicate typed, each element it reads typed as an element of the
/// receiver's collection field, and its families' template parts typed
/// alike.
fn check_part(
    part: PartDraft,
    clause: &StateClauseDeclaration,
    operation: &ClauseOperation,
    checking: &Checking<'_, '_>,
    declarations: &ClauseDeclarations<'_>,
    cx: &mut CheckContext<'_, ClauseDeclarations<'_>>,
    nodes_used: &mut u64,
) -> Result<(CheckedClockGuardPart, PartFacts), SemanticCheckRefusal> {
    fold(
        &mut PartCheck {
            clause,
            operation,
            checking,
            declarations,
            cx,
            nodes_used,
        },
        (part, true),
    )
}

/// The walk of [`check_part`]: one guard part at a time, so the nesting of
/// quantifier families is not the depth of the native stack.
struct PartCheck<'a, 'c, 'e> {
    clause: &'a StateClauseDeclaration,
    operation: &'a ClauseOperation,
    checking: &'a Checking<'a, 'a>,
    /// The declarations of the outermost part.
    declarations: &'a ClauseDeclarations<'a>,
    cx: &'a mut CheckContext<'c, ClauseDeclarations<'e>>,
    nodes_used: &'a mut u64,
}

/// What an open guard part keeps until the parts of its families are typed.
struct PartFrame {
    data: Option<(CheckedTimedPredicate, PredicateFacts)>,
    presences: Vec<(ClockId, bool)>,
    element_presences: Vec<(ClockId, ClockElementBinding, bool)>,
    elements: Vec<ClockElementBinding>,
    binders: Vec<ClockElementBinding>,
    empty_collection_branch: bool,
    clocks: Vec<ClockConstraintDraft>,
    /// Each family's field, whether every slot must enable a part, and how
    /// many template parts it has: the parts are the next children.
    family_names: Vec<String>,
    families: Vec<(Vec<String>, bool, usize)>,
}

impl Fold for PartCheck<'_, '_, '_> {
    /// A part, and whether it is the outermost one.
    type Node = (PartDraft, bool);
    type Frame = PartFrame;
    type Out = (CheckedClockGuardPart, PartFacts);
    type Err = SemanticCheckRefusal;

    #[implements("FR-230-AC-70")]
    fn enter(
        &mut self,
        (mut part, outermost): Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<PartFrame, (CheckedClockGuardPart, PartFacts)>, SemanticCheckRefusal> {
        let (clause, operation, checking) = (self.clause, self.operation, self.checking);
        // The parts of a family are typed against the declarations of the
        // checking context, not those of the outermost part.
        let declarations = if outermost {
            self.declarations
        } else {
            checking.declarations
        };
        let mut clock_binders = Vec::new();
        for binding in part.clocks.iter().filter_map(ClockConstraintDraft::binding) {
            if !clock_binders.contains(binding) {
                clock_binders.push(binding.clone());
            }
        }
        let binders = part
            .elements
            .iter()
            .map(|(binding, span)| {
                let element = element_type(
                    checking,
                    &clause.context,
                    binding.path(),
                    *span,
                    Exact::new(self.cx.exec.bounds(), self.cx.exec.storage()),
                )?;
                Ok((binding.name().to_owned(), element))
            })
            .collect::<Result<Vec<_>, SemanticCheckRefusal>>()?;
        let data = match &part.data {
            None => None,
            Some(form) => {
                let view = ClauseView {
                    source_owner: clause.source_owner.as_ref(),
                    domain_owner: None,
                    kind: StateClauseKind::Precondition,
                    complete_value: super::state_clause::is_complete_value(&clause.selection),
                    context: Some(clause.context.clone()),
                    receiver: Some(("self", ValueType::Reference(clause.context.clone()))),
                    operation: Some(operation),
                    authored_operation: clause.authored_operation.as_deref(),
                    context_population: clause.context_population.clone(),
                    frame_population: clause.frame_population.clone(),
                    binders: &binders,
                    presence_places: checking.presence_places,
                    body: &form.expression,
                };
                // FR-391: a data predicate cut from a timed state-clause guard
                // retains the same selected-model population names as the
                // clause body. Without this scope, a `count`/quantifier over
                // `Config::calls` is re-read as an unresolved segment here.
                let named =
                    NamedScope::of(declarations.models, declarations.scope, declarations.unit);
                let (predicate, used) =
                    typed_in(&view, form, declarations, &mut *self.cx, Some(named))?;
                *self.nodes_used = (*self.nodes_used).max(used);
                Some(predicate)
            }
        };
        // Each family's parts are the next children, in the order of the
        // families.
        let mut shape = Vec::new();
        for (path, each, parts) in std::mem::take(&mut part.families) {
            shape.push((path, each, parts.len()));
            kids.extend(parts.into_iter().map(|part| (part, false)));
        }
        Ok(Entered::Open(PartFrame {
            data,
            presences: std::mem::take(&mut part.presences),
            element_presences: std::mem::take(&mut part.element_presences),
            elements: std::mem::take(&mut part.elements)
                .into_iter()
                .map(|(binding, _)| binding)
                .collect(),
            binders: clock_binders,
            empty_collection_branch: part.empty_collection_branch,
            clocks: std::mem::take(&mut part.clocks),
            family_names: std::mem::take(&mut part.family_names),
            families: shape,
        }))
    }

    #[implements("FR-230-AC-70")]
    fn exit(
        &mut self,
        frame: PartFrame,
        kids: &mut [(CheckedClockGuardPart, PartFacts)],
    ) -> Result<(CheckedClockGuardPart, PartFacts), SemanticCheckRefusal> {
        let mut parts = kids
            .iter_mut()
            .map(|(part, facts)| (std::mem::replace(part, empty_part()), std::mem::take(facts)));
        let mut families = Vec::with_capacity(frame.families.len());
        let mut family_facts = Vec::with_capacity(frame.families.len());
        for (path, each, count) in frame.families {
            let (members, member_facts): (Vec<_>, Vec<_>) = parts.by_ref().take(count).unzip();
            families.push(construct::checked_clock_family(path, each, members));
            family_facts.push(member_facts);
        }
        let (data, data_facts) = match frame.data {
            Some((data, facts)) => (Some(data), Some(facts)),
            None => (None, None),
        };
        let (clocks, sites) = ClockConstraintDraft::split(frame.clocks);
        let mut facts = PartFacts::new(data_facts, sites, family_facts);
        facts.family_names = frame.family_names;
        Ok((
            construct::checked_clock_guard_part(
                data,
                frame.presences,
                frame.element_presences,
                frame.elements,
                frame.binders,
                frame.empty_collection_branch,
                clocks,
                families,
            ),
            facts,
        ))
    }
}

/// A part with nothing in it, left where a family's part was taken.
fn empty_part() -> CheckedClockGuardPart {
    construct::checked_clock_guard_part(
        None,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        false,
        Vec::new(),
        Vec::new(),
    )
}

type UrgencyChecked = (
    Vec<CheckedUrgency>,
    Vec<UrgencyFacts>,
    Vec<Option<UrgencyPredicate>>,
);

/// Type each `urgent` declaration of the model `model` (FR-230).
fn check_urgency(
    drafted: Vec<UrgencyDraft>,
    model: &str,
    checking: &Checking<'_, '_>,
    named: &NamedScope,
    cx: &mut CheckContext<'_, ClauseDeclarations<'_>>,
    nodes_used: &mut u64,
) -> Result<UrgencyChecked, SemanticCheckRefusal> {
    let mut urgency = Vec::with_capacity(drafted.len());
    let mut urgency_facts = Vec::with_capacity(drafted.len());
    let mut urgency_predicates = Vec::with_capacity(drafted.len());
    for declared in drafted {
        let index = urgency.len();
        let (declared, facts, predicate) = match declared {
            UrgencyDraft::When {
                name,
                span,
                source_owner,
                alternatives,
            } => {
                let Some(context) = alternatives
                    .first()
                    .map(|alternative| alternative.predicate.context.clone())
                else {
                    continue;
                };
                // Each alternative's data predicate is typed at its own
                // site so S3 lowers it located.
                let mut sites = Vec::with_capacity(alternatives.len());
                let mut typed = Vec::with_capacity(alternatives.len());
                for (at, alternative) in alternatives.into_iter().enumerate() {
                    let site = urgency_site(model, index, at);
                    let location = site_location(&site);
                    sites.push((site, alternative.predicate.predicate.spans.clone()));
                    let declarations = ClauseDeclarations {
                        location: &location,
                        ..checking.declarations.at()
                    };
                    typed.push(typed_alternative_in(
                        alternative,
                        source_owner.as_ref(),
                        checking,
                        &declarations,
                        named,
                        cx,
                        nodes_used,
                    )?);
                }
                let (alternatives, alternative_facts): (Vec<_>, Vec<_>) = typed.into_iter().unzip();
                let written = Some(UrgencyPredicate { sites, node: None });
                (
                    CheckedUrgency::When {
                        name,
                        context,
                        alternatives,
                    },
                    UrgencyFacts::new(span, alternative_facts),
                    written,
                )
            }
            UrgencyDraft::Operation {
                name,
                span,
                operation,
                operation_name,
            } => (
                CheckedUrgency::Operation {
                    name,
                    operation,
                    operation_name,
                },
                UrgencyFacts::new(span, Vec::new()),
                None,
            ),
        };
        urgency.push(declared);
        urgency_facts.push(facts);
        urgency_predicates.push(predicate);
    }
    Ok((urgency, urgency_facts, urgency_predicates))
}

/// Type the data predicate of each reset's slot selection (FR-230).
fn check_resets(
    drafted: Vec<ResetsDraft>,
    checking: &Checking<'_, '_>,
    cx: &mut CheckContext<'_, ClauseDeclarations<'_>>,
    nodes_used: &mut u64,
) -> Result<(Vec<CheckedClockResets>, Vec<ResetsFacts>), SemanticCheckRefusal> {
    let mut resets = Vec::with_capacity(drafted.len());
    let mut reset_tables = Vec::with_capacity(drafted.len());
    for written in drafted {
        let mut checked = Vec::with_capacity(written.resets.len());
        let mut checked_facts = Vec::with_capacity(written.resets.len());
        for reset in written.resets {
            let (selection, selection_facts) = match reset.selection {
                None => (None, None),
                Some(SelectionDraft {
                    path,
                    name,
                    binder,
                    condition: predicate,
                }) => {
                    let condition = predicate.as_ref().map(|(form, span)| {
                        // `present(e)` of the selected element alone.
                        let presence =
                            form.expression
                                .get(form.expression.root_id())
                                .is_some_and(|root| match root.node() {
                                    ExprNode::Present(operand) => matches!(
                                        root.at(*operand).node(),
                                        ExprNode::Name(read)
                                            if read.segments.len() == 1 && read.name == name
                                    ),
                                    _ => false,
                                });
                        (*span, presence)
                    });
                    // A presence condition is the element place's
                    // `presence_read`, not a data predicate to type.
                    let presence_only = matches!(condition, Some((_, true)));
                    let predicate = match predicate.map(|(form, _)| form).filter(|_| !presence_only)
                    {
                        None => None,
                        Some(form) => {
                            let element = element_type(
                                checking,
                                &written.context,
                                &path,
                                reset.span,
                                Exact::new(cx.exec.bounds(), cx.exec.storage()),
                            )?;
                            let binders = [(name.clone(), element)];
                            let view = ClauseView {
                                domain_owner: None,
                                source_owner: checking
                                    .state_clauses
                                    .get(written.index)
                                    .and_then(|clause| clause.source_owner.as_ref()),
                                kind: StateClauseKind::Precondition,
                                complete_value: checking.complete_value,
                                context: Some(written.context.clone()),
                                receiver: Some((
                                    "self",
                                    ValueType::Reference(written.context.clone()),
                                )),
                                operation: None,
                                authored_operation: None,
                                context_population: None,
                                frame_population: None,
                                binders: &binders,
                                presence_places: checking.presence_places,
                                body: &form.expression,
                            };
                            let (predicate, used) = typed(&view, &form, checking, cx)?;
                            *nodes_used = (*nodes_used).max(used);
                            Some(predicate)
                        }
                    };
                    let (predicate, predicate_facts) = match predicate {
                        Some((predicate, facts)) => (Some(predicate), Some(facts)),
                        None => (None, None),
                    };
                    (
                        Some(construct::checked_clock_selection(
                            path,
                            name,
                            binder,
                            predicate,
                            matches!(condition, Some((_, true))),
                        )),
                        Some(SelectionFacts::new(
                            condition.map(|(span, _)| span),
                            predicate_facts,
                        )),
                    )
                }
            };
            checked.push(construct::checked_clock_reset(
                reset.clock,
                reset.value,
                selection,
                reset.parameter,
                reset.slots.iter().map(|slot| slot.value).collect(),
            ));
            checked_facts.push(ResetFacts::new(
                TimedSite::Source(reset.span),
                selection_facts,
            ));
        }
        let (writes, write_spans): (Vec<_>, Vec<_>) = written.writes.into_iter().unzip();
        resets.push(construct::checked_clock_resets(
            written.clause,
            written.operation,
            checked,
            writes,
            written.drops,
            written.requires,
        ));
        reset_tables.push(ResetsFacts::new(
            written.index,
            written.context,
            TimedSite::Source(written.span),
            written.point,
            checked_facts,
            write_spans,
            written.drop_spans,
        ));
    }
    Ok((resets, reset_tables))
}

#[implements("FR-230-AC-58")]
pub(crate) fn check(
    drafts: TimedDrafts,
    checking: &Checking<'_, '_>,
    cx: &mut CheckContext<'_, ClauseDeclarations<'_>>,
) -> Result<(Vec<TimedModelDraft>, u64), SemanticCheckRefusal> {
    let mut nodes_used = checking.declarations.nodes_used;
    let mut models = Vec::with_capacity(drafts.models.len());
    for draft in drafts.models {
        let places = presence_places(&draft.clocks);
        let checking = &Checking {
            presence_places: &places,
            ..*checking
        };
        // FR-230-AC-58: a time invariant or `urgent when` predicate names
        // the populations of its own timed model's alias.
        let named = NamedScope::of(
            checking.declarations.models,
            checking.declarations.scope,
            checking.declarations.unit,
        )
        .of_alias(&draft.model)
        .of_package(draft.model_node.package());
        let mut sites = Vec::new();
        let mut guards = Vec::with_capacity(draft.guards.len());
        let mut guard_facts = Vec::with_capacity(draft.guards.len());
        for (index, parts) in draft.guards {
            let Some(clause) = checking.state_clauses.get(index) else {
                continue;
            };
            let Some(operation) = &clause.operation else {
                continue;
            };
            let mut checked = Vec::with_capacity(parts.len());
            let mut checked_facts = Vec::with_capacity(parts.len());
            for (at, part) in parts.into_iter().enumerate() {
                retain_selector_sites(&mut sites, &clause.context, &part.clocks);
                // Each part's data predicate is typed at its own site, so
                // that S3 lowers it located (FSpec FR-322 "Clause nodes").
                let site = guard_part_site(&draft.model, guards.len(), at);
                if let Some(form) = &part.data {
                    sites.push((site.clone(), form.spans.clone()));
                }
                let location = site_location(&site);
                let declarations = ClauseDeclarations {
                    location: &location,
                    ..checking.declarations.at()
                };
                let (part, facts) = check_part(
                    part,
                    clause,
                    operation,
                    checking,
                    &declarations,
                    cx,
                    &mut nodes_used,
                )?;
                checked.push(part);
                checked_facts.push(facts);
            }
            let operation = super::declaration_copy::clause_operation(
                operation,
                cx.exec.bounds(),
                cx.exec.storage(),
            )
            .map_err(|stop| refusal(CheckCause::Stopped(stop)))?;
            guards.push(construct::checked_clock_guard(
                clause.name.clone(),
                operation,
                checked,
            ));
            guard_facts.push(GuardFacts::new(
                index,
                clause.context.clone(),
                TimedSite::Source(clause.spans.declaration),
                clause.execution_point.clone(),
                checked_facts,
            ));
        }
        let mut invariants = Vec::with_capacity(draft.invariants.len());
        let mut invariant_facts = Vec::with_capacity(draft.invariants.len());
        for invariant in draft.invariants {
            let context = invariant
                .alternatives
                .first()
                .map(|alternative| alternative.predicate.context.clone());
            // Each alternative's data predicate is typed at its own site so
            // that S3 lowers it located; a bound of a `max` constraint has
            // the predicate `true` and no source of its own.
            let alternatives = if invariant.from_bound {
                invariant
                    .alternatives
                    .into_iter()
                    .map(|alternative| {
                        typed_alternative(
                            alternative,
                            invariant.source_owner.as_ref(),
                            checking,
                            &named,
                            cx,
                            &mut nodes_used,
                        )
                    })
                    .collect::<Result<Vec<_>, SemanticCheckRefusal>>()?
            } else {
                let mut typed = Vec::with_capacity(invariant.alternatives.len());
                for (at, alternative) in invariant.alternatives.into_iter().enumerate() {
                    let site = invariant_site(&draft.model, invariants.len(), at);
                    sites.push((site.clone(), alternative.predicate.predicate.spans.clone()));
                    let location = site_location(&site);
                    let declarations = ClauseDeclarations {
                        location: &location,
                        ..checking.declarations.at()
                    };
                    typed.push(typed_alternative_in(
                        alternative,
                        invariant.source_owner.as_ref(),
                        checking,
                        &declarations,
                        &named,
                        cx,
                        &mut nodes_used,
                    )?);
                }
                typed
            };
            let Some(context) = context else {
                continue;
            };
            retain_selector_sites(&mut sites, &context, &invariant.bounds);
            let (alternatives, alternative_facts): (Vec<_>, Vec<_>) =
                alternatives.into_iter().unzip();
            let (bounds, bound_sites) = ClockConstraintDraft::split(invariant.bounds);
            invariants.push(construct::checked_time_invariant(
                invariant.name.clone(),
                context,
                alternatives,
                bounds,
                invariant.binders,
                invariant.from_bound,
            ));
            invariant_facts.push(InvariantFacts::new(
                Some(invariant.name),
                TimedSite::Source(invariant.span),
                alternative_facts,
                bound_sites,
            ));
        }
        let (urgency, urgency_facts, urgency_predicates) = check_urgency(
            draft.urgency,
            &draft.model,
            checking,
            &named,
            cx,
            &mut nodes_used,
        )?;
        let (resets, reset_tables) = check_resets(draft.resets, checking, cx, &mut nodes_used)?;
        models.push(TimedModelDraft {
            model: draft.model,
            model_node: draft.model_node,
            clocks: draft.clocks,
            clock_parameters: draft.clock_parameters,
            dimensions: draft.dimensions,
            guards,
            resets,
            invariants,
            urgency,
            place_nodes: Vec::new(),
            facts: TimedModelFacts {
                guards: guard_facts,
                resets: reset_tables,
                invariants: invariant_facts,
                urgency: urgency_facts,
                predicate_sites: sites,
                urgency_predicates,
                clause_nodes: None,
                claim_constraints: Vec::new(),
                clocks: Vec::new(),
            },
        });
    }
    Ok((models, nodes_used))
}

/// The refusal for a timed model that checks but has a member no S4
/// emission writes yet (FR-230): refused at the member rather than
/// compiled and silently missing from the package's identity. `None` when
/// S4 writes the whole model.
pub(crate) fn not_emitted(model: &TimedModelDraft) -> Option<SemanticCheckRefusal> {
    let (omission, site) = model.unwritten()?;
    let span = site.source_span()?;
    let model = model.model.clone();
    Some(refusal(timed(match omission {
        TimedOmission::Unwritten(member) => TemporalCause::TimedModelNotEmitted {
            model,
            member,
            span,
        },
        TimedOmission::Excluded(form) => TemporalCause::ExcludedClauseForm { model, form, span },
    })))
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use fsl_forms::{parse_clause_text, ExpressionForm, ExpressionSpans};
    use ix_trace_rs::trace;

    use super::DataLiteral;

    /// FR-940-AC-39: a source guard cannot be constructed from an empty
    /// disjunction; package-only fallible clause attachment cannot narrow it.
    #[trace("FR-940-AC-39")]
    #[test]
    fn source_guard_constructor_rejects_empty_alternatives() {
        let context = crate::check::test_exact::effective_id(
            None,
            "source/test",
            "ix://source/test/Call",
        );
        let operation = filament_checked::construct::clause_operation(
            context.clone(),
            filament_checked::construct::operation_declaration(
                "send",
                Vec::new(),
                None,
                filament_checked::model::domain_package::OperationEffect::default(),
            ),
        );

        let origin = crate::check::test_exact::node_key_of(
            "source/test",
            vec![filament_exact::PathSegment::Text("node".to_owned())],
            0,
        )
        .expect("a fixture node key is well formed");
        let guard = super::package_guard(
            "Send".to_owned(),
            operation,
            Vec::new(),
            0,
            context,
            origin,
            None,
        );

        assert!(guard.is_none(), "an empty guard disjunction is refused");
    }

    /// The data literal that the clause text `text` spells.
    fn literal(parser: &fsl_cst::ParserContext, text: &str) -> (DataLiteral, bool) {
        let expression =
            parse_clause_text(parser, text, fsl_cst::SyntaxLimits::default()).expect("one clause");
        let spans = ExpressionSpans::at_point(&expression, 0).expect("spans fit");
        (
            DataLiteral::EmptyCollection(ExpressionForm { expression, spans }),
            true,
        )
    }

    /// FR-091-AC-70: two spellings of one text are one data literal, because a
    /// literal compares by the text it spells and not by its spelling; a
    /// different text stays a second literal.
    #[trace("FR-091-AC-70", "TC-1052", "NFR-141-AC-10")]
    #[test]
    fn two_spellings_of_one_text_dedup_to_one_data_literal() {
        let parser = fsl_cst::ParserContext::new();
        let mut same = vec![
            literal(&parser, "x = \"\u{e9}\""),
            literal(&parser, "x = \"\\u00e9\""),
        ];
        same.dedup();
        assert_eq!(same.len(), 1);
        let mut different = vec![
            literal(&parser, "x = \"\u{e9}\""),
            literal(&parser, "x = \"e\\u0301\""),
        ];
        different.dedup();
        assert_eq!(different.len(), 2);
    }

    // ---- stack-safe walks of the timed-model checker (FR-356-AC-8,
    // FR-356-AC-11, TC-902) ----

    use super::stack_safe_fixture::{located, with_checking, Fixture, Tree};
    use super::*;
    use filament_exact::Integer;

    fn assert_temporal_result_eq<T: PartialEq + std::fmt::Debug>(
        old: Result<T, TemporalCause>,
        new: Result<T, TemporalCause>,
        label: &str,
    ) {
        match (old, new) {
            (Ok(old), Ok(new)) => assert_eq!(old, new, "{label}"),
            (
                Err(TemporalCause::ClockWrite { span: old }),
                Err(TemporalCause::ClockWrite { span: new }),
            ) => assert_eq!(old, new, "{label}"),
            (old, new) => {
                panic!("{label}: recursive/new temporal outcomes differ: {old:?} / {new:?}")
            }
        }
    }
    use crate::small_stack::on_small_stack;

    /// How deep the deep tests nest: a native frame per level overflows the
    /// 512 KiB stack long before it.
    const DEEP: usize = 100_000;

    fn point(at: usize) -> Span {
        Span { start: at, end: at }
    }

    fn name(text: &str) -> fsl_forms::NameForm {
        fsl_forms::NameForm {
            name: text.to_owned(),
            segments: Box::new([text.to_owned()]),
            span: point(0),
        }
    }

    /// A draft with no clock, element or data, holding the families
    /// `families`.
    fn draft(families: Vec<(Vec<String>, bool, Vec<PartDraft>)>) -> PartDraft {
        PartDraft {
            data: None,
            presences: Vec::new(),
            element_presences: Vec::new(),
            elements: Vec::new(),
            empty_collection_branch: false,
            clocks: Vec::new(),
            family_names: Vec::new(),
            families,
        }
    }

    /// FR-356-AC-8: a guard part draft 100,000 families deep drops on a 512
    /// KiB stack.
    #[trace("FR-356-AC-8", "FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_drop_part_draft() {
        on_small_stack(|| {
            let mut part = draft(Vec::new());
            for _ in 0..DEEP {
                part = draft(vec![(vec!["g".to_owned()], true, vec![part])]);
            }
            drop(part);
        });
    }

    // -- `draft_part` --

    /// The body of `draft_part` before it was made stack-safe.
    fn draft_part_recursive(
        located: &Located<'_>,
        literals: Vec<(DataLiteral, bool)>,
        clocks: Vec<ClockConstraintDraft>,
    ) -> Result<PartDraft, CheckCause> {
        let (element_presences, literals): (Vec<_>, Vec<_>) = literals
            .into_iter()
            .partition(|(literal, _)| matches!(literal, DataLiteral::ElementPresence(..)));
        let mut element_presences: Vec<(ClockId, ClockElementBinding, bool)> = element_presences
            .into_iter()
            .filter_map(|(literal, positive)| match literal {
                DataLiteral::ElementPresence(clock, binding) => Some((clock, binding, positive)),
                _ => None,
            })
            .collect();
        element_presences
            .sort_by_key(|(clock, binding, positive)| (*clock, binding.slot(), *positive));
        element_presences.dedup();
        let (presences, literals): (Vec<_>, Vec<_>) = literals
            .into_iter()
            .partition(|(literal, _)| matches!(literal, DataLiteral::Presence(_)));
        let mut presences: Vec<(ClockId, bool)> = presences
            .into_iter()
            .filter_map(|(literal, positive)| match literal {
                DataLiteral::Presence(clock) => Some((clock, positive)),
                _ => None,
            })
            .collect();
        presences.sort();
        presences.dedup();
        if let Some(unproved) = clocks.iter().find(|constraint| {
            located.bit(constraint.clock)
                && !presences.contains(&(constraint.clock, true))
                && !element_presences.iter().any(|(clock, binding, present)| {
                    *present && *clock == constraint.clock && constraint.binding() == Some(binding)
                })
        }) {
            return Err(timed(TemporalCause::UnprovedPresence {
                span: unproved
                    .span()
                    .unwrap_or_else(|| located.span(located.root())),
            }));
        }
        let (families, literals): (Vec<_>, Vec<_>) = literals
            .into_iter()
            .partition(|(literal, _)| matches!(literal, DataLiteral::Family(_)));
        let empty_collection_branch = literals
            .iter()
            .any(|(literal, _)| matches!(literal, DataLiteral::EmptyCollection(_)));
        let data = if literals.is_empty() {
            None
        } else {
            Some(
                part_predicate(located, &literals)
                    .ok_or_else(|| timed(located.outside(located.root())))?,
            )
        };
        let mut elements: Vec<(ClockElementBinding, Span)> = Vec::new();
        for (literal, _) in &literals {
            if let DataLiteral::Element(_, binding, span) = literal {
                if !elements.iter().any(|(held, _)| held == binding) {
                    elements.push((binding.clone(), *span));
                }
            }
        }
        elements.sort_by_key(|(binding, _)| binding.slot());
        let family_names = families
            .iter()
            .filter_map(|(literal, _)| match literal {
                DataLiteral::Family(family) => Some(family.binder.clone()),
                _ => None,
            })
            .collect();
        let families = families
            .into_iter()
            .filter_map(|(literal, positive)| match literal {
                DataLiteral::Family(family) => Some((family, positive)),
                _ => None,
            })
            .map(|(family, positive)| {
                let template = if positive {
                    &family.positive
                } else {
                    &family.negative
                };
                let parts = template
                    .iter()
                    .map(|(literals, clocks)| {
                        draft_part_recursive(located, literals.clone(), copy_clocks(clocks))
                    })
                    .collect::<Result<Vec<_>, CheckCause>>()?;
                Ok((family.path.clone(), family.forall == positive, parts))
            })
            .collect::<Result<Vec<_>, CheckCause>>()?;
        Ok(PartDraft {
            data,
            presences,
            element_presences,
            elements,
            empty_collection_branch,
            clocks,
            family_names,
            families,
        })
    }

    /// The draft `part` as text, its families read recursively (shallow
    /// drafts only).
    fn described(part: &PartDraft) -> String {
        let families: Vec<String> = part
            .families
            .iter()
            .map(|(path, each, parts)| {
                let parts: Vec<String> = parts.iter().map(described).collect();
                format!("{path:?} {each} [{}]", parts.join(", "))
            })
            .collect();
        format!(
            "data={} presences={:?} element_presences={:?} elements={:?} empty={} clocks={:?} families=[{}]",
            part.data.is_some(),
            part.presences,
            part.element_presences,
            part.elements,
            part.empty_collection_branch,
            part.clocks,
            families.join("; ")
        )
    }

    fn bound(value: u64) -> Rational {
        crate::check::test_exact::exact()
            .of_integer(&Integer::from(value))
            .expect("within the fixture limits")
    }

    /// An exact copy of the clock constraints `clocks`.
    fn copy_clocks(clocks: &[ClockConstraintDraft]) -> Vec<ClockConstraintDraft> {
        clocks
            .iter()
            .map(|clock| {
                clock
                    .copy(crate::check::test_exact::exact())
                    .expect("within the fixture limits")
            })
            .collect()
    }

    /// An exact copy of `template`; its families are shared.
    fn copy_template(template: &Template) -> Template {
        (template.0.clone(), copy_clocks(&template.1))
    }

    /// A constraint of the clock `clock` at `at`.
    fn constraint(clock: usize, at: usize) -> ClockConstraintDraft {
        ClockConstraintDraft::from_parts(
            ClockId::from_index(clock),
            Vec::new(),
            Vec::new(),
            None,
            ClockOp::Less,
            bound(1),
            point(at),
            None,
        )
    }

    type Template = (Vec<(DataLiteral, bool)>, Vec<ClockConstraintDraft>);

    fn family(
        forall: bool,
        path: &str,
        positive: Vec<Template>,
        negative: Vec<Template>,
    ) -> DataLiteral {
        DataLiteral::Family(Rc::new(FamilyDraft {
            binder: path.to_owned(),
            forall,
            path: vec![path.to_owned()],
            positive,
            negative,
        }))
    }

    /// Parts of up to `depth` levels of families. Clock 0 is an
    /// `Option<Clock>` place, so a constraint on it with no presence is a
    /// refusal at its own span.
    fn templates(depth: usize) -> Vec<Template> {
        let mut all: Vec<Template> = vec![
            (
                vec![(DataLiteral::Presence(ClockId::from_index(0)), true)],
                vec![constraint(0, 11)],
            ),
            (
                vec![
                    (DataLiteral::Presence(ClockId::from_index(1)), false),
                    (DataLiteral::Presence(ClockId::from_index(1)), true),
                    (DataLiteral::Presence(ClockId::from_index(1)), false),
                ],
                vec![constraint(1, 12)],
            ),
            (Vec::new(), vec![constraint(0, 13)]),
            (Vec::new(), vec![constraint(0, 14)]),
            (Vec::new(), vec![constraint(2, 15)]),
        ];
        for _ in 0..depth {
            let below: Vec<Template> = all.iter().map(copy_template).collect();
            for first in &below {
                for second in &below {
                    for polarity in [true, false] {
                        all.push((
                            vec![
                                (
                                    family(
                                        true,
                                        "g",
                                        vec![copy_template(first), copy_template(second)],
                                        vec![copy_template(second)],
                                    ),
                                    polarity,
                                ),
                                (
                                    family(
                                        false,
                                        "h",
                                        vec![copy_template(second)],
                                        vec![copy_template(first), copy_template(first)],
                                    ),
                                    !polarity,
                                ),
                            ],
                            Vec::new(),
                        ));
                    }
                }
            }
            // Keep the next level to the parts of this one that differ.
            all.truncate(all.len().min(60));
        }
        all
    }

    /// Run `body` over a located tree whose clock 0 is an `Option<Clock>`.
    fn with_located<R>(body: impl FnOnce(&Located<'_>) -> R) -> R {
        let mut tree = Tree::new();
        tree.push(ExprNode::Boolean(true));
        let form = tree.form();
        let mut located = located(&form);
        located.bits = vec![ClockId::from_index(0)];
        body(&located)
    }

    /// FR-356-AC-11: the stack-safe `draft_part` drafts what the recursive
    /// body does, and refuses at the node it refuses at, over parts of up to
    /// three levels.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_draft_part_matches_recursive() {
        let all = templates(2);
        assert!(all.len() > 50);
        let (mut accepted, mut refused) = (0, 0);
        with_located(|located| {
            for (literals, clocks) in &all {
                let old = draft_part_recursive(located, literals.clone(), copy_clocks(clocks));
                let new = draft_part(
                    located,
                    literals.clone(),
                    copy_clocks(clocks),
                    crate::check::test_exact::exact(),
                );
                match (old, new) {
                    (Ok(old), Ok(new)) => {
                        assert_eq!(described(&old), described(&new));
                        accepted += 1;
                    }
                    (Err(old), Err(new)) => {
                        assert_eq!(format!("{old:?}"), format!("{new:?}"));
                        refused += 1;
                    }
                    (old, new) => panic!("{:?} against {:?}", old.is_ok(), new.is_ok()),
                }
            }
        });
        assert!(accepted > 10 && refused > 10, "{accepted} {refused}");
    }

    /// FR-356-AC-11: `draft_part` of a part 100,000 families deep runs on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_draft_part_deep() {
        on_small_stack(|| {
            let mut part: Template = (
                vec![(DataLiteral::Presence(ClockId::from_index(1)), true)],
                Vec::new(),
            );
            for _ in 0..DEEP {
                part = (
                    vec![(family(true, "g", vec![part], Vec::new()), true)],
                    Vec::new(),
                );
            }
            // Dropping the input would walk its families one native frame
            // each, and the input is not what this test is about: keep a
            // reference to every level, so none is dropped.
            std::mem::forget(copy_template(&part));
            let drafted = with_located(|located| {
                draft_part(
                    located,
                    part.0,
                    part.1,
                    crate::check::test_exact::exact(),
                )
            })
                .expect("a part of presences");
            let mut levels = 0;
            let mut at = &drafted;
            while let Some((_, each, parts)) = at.families.first() {
                assert!(*each);
                at = &parts[0];
                levels += 1;
            }
            assert_eq!(levels, DEEP);
            assert_eq!(at.presences, [(ClockId::from_index(1), true)]);
        });
    }

    // -- `check_part` --

    /// The body of `check_part` before it was made stack-safe.
    fn check_part_recursive(
        part: PartDraft,
        clause: &StateClauseDeclaration,
        operation: &ClauseOperation,
        checking: &Checking<'_, '_>,
        declarations: &ClauseDeclarations<'_>,
        cx: &mut CheckContext<'_, ClauseDeclarations<'_>>,
        nodes_used: &mut u64,
    ) -> Result<(CheckedClockGuardPart, PartFacts), SemanticCheckRefusal> {
        let mut clock_binders = Vec::new();
        for binding in part.clocks.iter().filter_map(ClockConstraintDraft::binding) {
            if !clock_binders.contains(binding) {
                clock_binders.push(binding.clone());
            }
        }
        let binders = part
            .elements
            .iter()
            .map(|(binding, span)| {
                let element = element_type(
                    checking,
                    &clause.context,
                    binding.path(),
                    *span,
                    crate::check::test_exact::exact(),
                )?;
                Ok((binding.name().to_owned(), element))
            })
            .collect::<Result<Vec<_>, SemanticCheckRefusal>>()?;
        let data = match &part.data {
            None => None,
            Some(form) => {
                let view = ClauseView {
                    source_owner: clause.source_owner.as_ref(),
                    domain_owner: None,
                    kind: StateClauseKind::Precondition,
                    complete_value: crate::check::state_clause::is_complete_value(
                        &clause.selection,
                    ),
                    context: Some(clause.context.clone()),
                    receiver: Some(("self", ValueType::Reference(clause.context.clone()))),
                    operation: Some(operation),
                    authored_operation: clause.authored_operation.as_deref(),
                    context_population: clause.context_population.clone(),
                    frame_population: clause.frame_population.clone(),
                    binders: &binders,
                    presence_places: checking.presence_places,
                    body: &form.expression,
                };
                let named =
                    NamedScope::of(declarations.models, declarations.scope, declarations.unit);
                let (predicate, used) = typed_in(&view, form, declarations, cx, Some(named))?;
                *nodes_used = (*nodes_used).max(used);
                Some(predicate)
            }
        };
        let mut part = part;
        let mut families = Vec::new();
        let mut family_facts = Vec::new();
        for (path, each, parts) in std::mem::take(&mut part.families) {
            let (members, facts): (Vec<_>, Vec<_>) = parts
                .into_iter()
                .map(|part| {
                    check_part_recursive(
                        part,
                        clause,
                        operation,
                        checking,
                        checking.declarations,
                        cx,
                        nodes_used,
                    )
                })
                .collect::<Result<Vec<_>, SemanticCheckRefusal>>()?
                .into_iter()
                .unzip();
            families.push(construct::checked_clock_family(path, each, members));
            family_facts.push(facts);
        }
        let (data, data_facts) = match data {
            Some((data, facts)) => (Some(data), Some(facts)),
            None => (None, None),
        };
        let (clocks, sites) = ClockConstraintDraft::split(std::mem::take(&mut part.clocks));
        let mut facts = PartFacts::new(data_facts, sites, family_facts);
        facts.family_names = std::mem::take(&mut part.family_names);
        Ok((
            construct::checked_clock_guard_part(
                data,
                std::mem::take(&mut part.presences),
                std::mem::take(&mut part.element_presences),
                std::mem::take(&mut part.elements)
                    .into_iter()
                    .map(|(binding, _)| binding)
                    .collect(),
                clock_binders,
                part.empty_collection_branch,
                clocks,
                families,
            ),
            facts,
        ))
    }

    fn binding(slot: u64) -> ClockElementBinding {
        filament_checked::construct::clock_element_binding(
            "e".to_owned(),
            vec!["g".to_owned()],
            ClockSlotRef::Held(slot),
        )
    }

    /// A constraint of the element `binding`.
    fn element_constraint(slot: u64, at: usize) -> ClockConstraintDraft {
        ClockConstraintDraft::from_parts(
            ClockId::from_index(0),
            Vec::new(),
            vec![ClockSlotRef::Held(slot)],
            Some(binding(slot)),
            ClockOp::Less,
            bound(1),
            point(at),
            None,
        )
    }

    /// Drafts of up to `depth` levels of families, some of whose leaves read
    /// a data predicate. A part that reads an element is refused: the scope
    /// has no such collection.
    fn drafts(depth: usize) -> Vec<PartDraft> {
        let leaf =
            |presence: bool, elements: Vec<usize>, clocks: Vec<ClockConstraintDraft>| PartDraft {
                data: None,
                presences: vec![(ClockId::from_index(0), presence)],
                element_presences: Vec::new(),
                elements: elements
                    .into_iter()
                    .map(|at| (binding(0), point(at)))
                    .collect(),
                empty_collection_branch: false,
                clocks,
                family_names: Vec::new(),
                families: Vec::new(),
            };
        let mut all = vec![
            leaf(true, Vec::new(), Vec::new()),
            leaf(
                false,
                Vec::new(),
                vec![element_constraint(0, 1), element_constraint(1, 2)],
            ),
            leaf(true, vec![21], Vec::new()),
            leaf(true, vec![22], Vec::new()),
            data_leaf(data_form(Data::Literal)),
            data_leaf(data_form(Data::Negated)),
            data_leaf(data_form(Data::Unknown)),
            data_leaf(data_form(Data::Equal)),
            data_leaf(data_form(Data::Integer)),
        ];
        for _ in 0..depth {
            let below: Vec<PartDraft> = all.iter().map(clone_draft).collect();
            for first in &below {
                for second in &below {
                    all.push(draft(vec![
                        (
                            vec!["g".to_owned()],
                            true,
                            vec![clone_draft(first), clone_draft(second)],
                        ),
                        (vec!["h".to_owned()], false, vec![clone_draft(second)]),
                    ]));
                }
            }
            all.truncate(all.len().min(40));
        }
        all
    }

    /// A data predicate of each kind: one that types, one that types at a
    /// greater node count, and one the clause checker refuses.
    enum Data {
        Literal,
        Negated,
        Unknown,
        Equal,
        Integer,
    }

    fn data_form(kind: Data) -> ExpressionForm {
        let mut tree = Tree::new();
        match kind {
            Data::Literal => {
                tree.push(ExprNode::Boolean(true));
            }
            Data::Negated => {
                let inner = tree.push(ExprNode::Boolean(true));
                let inner = tree.push(ExprNode::Not(inner));
                tree.push(ExprNode::Not(inner));
            }
            Data::Unknown => {
                tree.name("unknown_name");
            }
            Data::Equal => {
                let one = tree.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_i64)));
                let two = tree.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_i64)));
                tree.push(ExprNode::Binary {
                    operator: BinaryOperator::Equal,
                    left: one,
                    right: two,
                });
            }
            Data::Integer => {
                tree.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(5_i64)));
            }
        }
        tree.form()
    }

    /// A part that reads only the data predicate `form`.
    fn data_leaf(form: ExpressionForm) -> PartDraft {
        PartDraft {
            data: Some(form),
            presences: Vec::new(),
            element_presences: Vec::new(),
            elements: Vec::new(),
            empty_collection_branch: false,
            clocks: Vec::new(),
            family_names: Vec::new(),
            families: Vec::new(),
        }
    }

    fn clone_draft(part: &PartDraft) -> PartDraft {
        PartDraft {
            data: part.data.clone(),
            presences: part.presences.clone(),
            element_presences: part.element_presences.clone(),
            elements: part.elements.clone(),
            empty_collection_branch: part.empty_collection_branch,
            clocks: copy_clocks(&part.clocks),
            family_names: part.family_names.clone(),
            families: part
                .families
                .iter()
                .map(|(path, each, parts)| {
                    (path.clone(), *each, parts.iter().map(clone_draft).collect())
                })
                .collect(),
        }
    }

    /// The literal values of every data predicate under `part`, in order.
    fn literals<'p>(part: &'p CheckedClockGuardPart, out: &mut Vec<&'p filament_exact::Value>) {
        use filament_checked::model::state_graph::StatePredicate;
        let mut nodes: Vec<_> = part
            .data()
            .and_then(StatePredicate::body)
            .into_iter()
            .collect();
        while let Some(node) = nodes.pop() {
            if let filament_checked::node::NodeKind::Literal(literal) = node.kind() {
                out.push(&literal.0);
            }
            nodes.extend(node.children());
        }
        for family in part.families() {
            for inner in family.parts() {
                literals(inner, out);
            }
        }
    }

    fn assert_same_literals(old: &CheckedClockGuardPart, new: &CheckedClockGuardPart) {
        let (mut old_values, mut new_values) = (Vec::new(), Vec::new());
        literals(old, &mut old_values);
        literals(new, &mut new_values);
        assert_eq!(old_values.len(), new_values.len());
        let exact = crate::check::test_exact::exact();
        for (old, new) in old_values.iter().zip(&new_values) {
            assert!(matches!(
                filament_exact::member_equal(old, new, exact.bounds(), exact.storage()),
                filament_exact::Outcome::Completed(true)
            ));
        }
    }

    /// FR-356-AC-11: the stack-safe `check_part` types what the recursive
    /// body does, refusing at the same element, over parts of up to three
    /// levels. A family's parts are typed against the declarations of the
    /// checking context, as the recursive body types them.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_check_part_matches_recursive() {
        let fixture = Fixture::new();
        let all = drafts(2);
        assert!(all.len() > 20);
        let (mut most_nodes, mut data_refused) = (0, 0);
        let (mut accepted, mut refused) = (0, 0);
        with_checking(&fixture, |checking, clause, operation, declarations, cx| {
            for part in &all {
                let mut old_used = 0;
                let old = check_part_recursive(
                    clone_draft(part),
                    clause,
                    operation,
                    checking,
                    declarations,
                    cx,
                    &mut old_used,
                );
                let mut new_used = 0;
                let new = check_part(
                    clone_draft(part),
                    clause,
                    operation,
                    checking,
                    declarations,
                    cx,
                    &mut new_used,
                );
                assert_eq!(format!("{old:?}"), format!("{new:?}"));
                // A literal's `Value` prints its kind only, so the literals
                // are compared as values.
                if let (Ok((old, _)), Ok((new, _))) = (&old, &new) {
                    assert_same_literals(old, new);
                }
                assert_eq!(old_used, new_used);
                most_nodes = most_nodes.max(new_used);
                if part.data.is_some() && old.is_err() {
                    data_refused += 1;
                }
                if old.is_ok() {
                    accepted += 1;
                } else {
                    refused += 1;
                }
            }
        });
        assert!(accepted > 5 && refused > 5, "{accepted} {refused}");
        // The data predicates were typed, and refused at the clause checker:
        // the fixture's empty scope has no type for the receiver, so none
        // types (the success path of data typing is not reached here).
        assert!(data_refused >= 5, "{data_refused} {most_nodes}");
    }

    /// FR-356-AC-11: `check_part` of a part 100,000 families deep runs on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_check_part_deep() {
        on_small_stack(|| {
            let mut part = draft(Vec::new());
            part.presences = vec![(ClockId::from_index(0), true)];
            for _ in 0..DEEP {
                part = draft(vec![(vec!["g".to_owned()], true, vec![part])]);
            }
            let fixture = Fixture::new();
            let checked =
                with_checking(&fixture, |checking, clause, operation, declarations, cx| {
                    let mut used = 0;
                    check_part(
                        part,
                        clause,
                        operation,
                        checking,
                        declarations,
                        cx,
                        &mut used,
                    )
                    .expect("a part of presences")
                });
            let (checked, facts) = checked;
            let mut levels = 0;
            let mut at = &checked;
            while let Some(family) = at.families().first() {
                assert!(family.each());
                at = &family.parts()[0];
                levels += 1;
            }
            assert_eq!(levels, DEEP);
            assert_eq!(at.presences(), [(ClockId::from_index(0), true)]);
            // The provider's part has no stack-safe drop (reported gap): a
            // part this deep is not dropped.
            std::mem::forget(checked);
            drop(facts);
        });
    }

    // -- `RecordWrite::components` --

    /// A record literal write at `[]` over the places `places` of the
    /// fixture's `Call`, the fields of which the frame writes being
    /// `framed`.
    fn with_write<R>(
        fixture: &Fixture,
        form: &ExpressionForm,
        reads: &[ExprId],
        places: Vec<ClockFieldDraft>,
        body: impl FnOnce(&RecordWrite<'_, '_, '_>) -> R,
    ) -> R {
        let mut located = located(form);
        located.first = vec![None; form.expression.len()];
        for read in reads {
            located.first[read.index()] = Some(point(1_000_000));
        }
        let written: BTreeSet<&DeclarationKey> = places.iter().map(|place| &place.field).collect();
        let written = written.into_iter().cloned().collect::<Vec<_>>();
        let written: BTreeSet<&DeclarationKey> = written.iter().collect();
        fixture.with_clocks(&[], places, |clocks| {
            body(&RecordWrite {
                located: &located,
                context: fixture.context.clone(),
                clocks,
                written: &written,
                span: point(2_000_000),
            })
        })
    }

    /// The body of `RecordWrite::components` before it was made stack-safe.
    fn components_recursive(
        write: &RecordWrite<'_, '_, '_>,
        path: Vec<ClockPlaceStep>,
        literal: ExprId,
        cut: &mut ResetCut,
        out: &mut Vec<(ClockId, Rational, Span)>,
    ) -> Result<(), TemporalCause> {
        let located = write.located;
        let Some(ExprNode::Record { fields, .. }) = located.node(literal) else {
            return Err(TemporalCause::ClockWrite {
                span: located.span(literal),
            });
        };
        cut.literals.insert(literal);
        let named: BTreeSet<&str> = fields.iter().map(|(name, _)| name.as_str()).collect();
        let omitted = write.places_below(&path).any(|(_, clock)| {
            clock.path.get(path.len()).is_some_and(|step| match step {
                ClockPlaceStep::Field(component) => !named.contains(component.as_str()),
                ClockPlaceStep::Slot(_) | ClockPlaceStep::Union(_) => false,
            })
        });
        if omitted {
            return Err(TemporalCause::ClockWrite {
                span: located.span(literal),
            });
        }
        for (name, initializer) in fields {
            let mut below = path.clone();
            below.push(ClockPlaceStep::Field(name.clone()));
            let place = write
                .places_below(&path)
                .find(|(_, clock)| clock.path == below)
                .map(|(index, _)| index);
            let bears = write.places_below(&below).next().is_some();
            let fsl_forms::FieldInitializer::Value(value) = initializer else {
                if place.is_some() || bears {
                    return Err(TemporalCause::ClockWrite { span: write.span });
                }
                continue;
            };
            if let Some(index) = place {
                if located.reads_clock(*value) {
                    return Err(TemporalCause::ClockWrite { span: write.span });
                }
                let value_span = located.span(*value);
                let constant = match located.constant(*value, write.clocks) {
                    Ok(constant) => constant,
                    Err(TemporalCause::ClockBoundNotConstant { .. }) => {
                        return Err(TemporalCause::ClockWrite { span: value_span });
                    }
                    Err(cause) => return Err(cause),
                };
                let in_frame = write
                    .clocks
                    .fields
                    .get(index)
                    .is_some_and(|field| write.written.contains(&field.field));
                if !in_frame {
                    return Err(TemporalCause::ClockWrite { span: write.span });
                }
                cut.removed.insert(*value);
                out.push((ClockId::from_index(index), constant, value_span));
            } else if bears {
                components_recursive(write, below, *value, cut, out)?;
            }
        }
        Ok(())
    }

    /// FR-356-AC-11: the stack-safe `components` returns, and cuts, what the
    /// recursive body does over record literals that refuse at each point of
    /// the walk.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_record_components_matches_recursive() {
        let fixture = Fixture::new();
        let field = |names: &[&str]| -> Vec<ClockPlaceStep> {
            names
                .iter()
                .map(|name| ClockPlaceStep::Field((*name).to_owned()))
                .collect()
        };
        let places = |fixture: &Fixture| {
            vec![
                fixture.place("a_c", field(&["a", "c"])),
                fixture.place("b", field(&["b"])),
            ]
        };
        type Build = Box<dyn Fn(&mut Tree) -> (Vec<ExprId>, bool)>;
        // Each case: a record literal tree, the nodes that read a clock and
        // whether the places exist.
        let record = |t: &mut Tree, fields: Vec<(&str, Option<ExprId>)>| {
            t.push(ExprNode::Record {
                name: name("R"),
                fields: fields
                    .into_iter()
                    .map(|(field, value)| {
                        (
                            field.to_owned(),
                            value.map_or(
                                fsl_forms::FieldInitializer::Null,
                                fsl_forms::FieldInitializer::Value,
                            ),
                        )
                    })
                    .collect(),
            })
        };
        let cases: Vec<(&str, bool, Build)> = vec![
            (
                "empty literal",
                true,
                Box::new(move |t| {
                    record(t, vec![]);
                    (vec![], true)
                }),
            ),
            (
                "a field left out",
                true,
                Box::new(move |t| {
                    let one = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_u64)));
                    let c = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_u64)));
                    let inner = record(t, vec![("c", Some(c))]);
                    record(t, vec![("a", Some(inner)), ("z", Some(one))]);
                    (vec![], true)
                }),
            ),
            (
                "an inner field left out",
                true,
                Box::new(move |t| {
                    let b = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_u64)));
                    let inner = record(t, vec![]);
                    record(t, vec![("a", Some(inner)), ("b", Some(b))]);
                    (vec![], true)
                }),
            ),
            (
                "a null clock component",
                true,
                Box::new(move |t| {
                    let b = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_u64)));
                    record(t, vec![("a", None), ("b", Some(b))]);
                    (vec![], true)
                }),
            ),
            (
                "a clock-bearing component that is no record",
                true,
                Box::new(move |t| {
                    let a = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_u64)));
                    let b = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_u64)));
                    record(t, vec![("a", Some(a)), ("b", Some(b))]);
                    (vec![], true)
                }),
            ),
            (
                "a clock component that reads a clock",
                true,
                Box::new(move |t| {
                    let c = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_u64)));
                    let inner = record(t, vec![("c", Some(c))]);
                    let b = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(2_u64)));
                    record(t, vec![("a", Some(inner)), ("b", Some(b))]);
                    (vec![b], true)
                }),
            ),
            (
                "a clock component that is no constant, nested",
                true,
                Box::new(move |t| {
                    let c = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_u64)));
                    let inner = record(t, vec![("c", Some(c))]);
                    let b = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(2_u64)));
                    record(t, vec![("a", Some(inner)), ("b", Some(b))]);
                    (vec![], true)
                }),
            ),
            (
                "no clock component, data only",
                false,
                Box::new(move |t| {
                    let x = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_u64)));
                    let y = t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(2_u64)));
                    let inner = record(t, vec![("y", Some(y))]);
                    record(
                        t,
                        vec![("x", Some(x)), ("inner", Some(inner)), ("nothing", None)],
                    );
                    (vec![], false)
                }),
            ),
            (
                "not a record",
                true,
                Box::new(move |t| {
                    t.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(1_u64)));
                    (vec![], true)
                }),
            ),
        ];
        let (mut accepted, mut refused) = (0, 0);
        for (label, with_places, build) in &cases {
            let mut tree = Tree::new();
            let (reads, _) = build(&mut tree);
            let form = tree.form();
            let root = form.expression.root_id();
            let places = if *with_places {
                places(&fixture)
            } else {
                Vec::new()
            };
            let old = with_write(&fixture, &form, &reads, places.clone(), |write| {
                let (mut cut, mut out) = (ResetCut::default(), Vec::new());
                let result = components_recursive(write, Vec::new(), root, &mut cut, &mut out);
                (result, cut.literals, cut.removed, out)
            });
            let new = with_write(&fixture, &form, &reads, places, |write| {
                let (mut cut, mut out) = (ResetCut::default(), Vec::new());
                let result = write.components(Vec::new(), root, &mut cut, &mut out);
                (result, cut.literals, cut.removed, out)
            });
            let accepted_case = old.0.is_ok();
            assert_eq!(accepted_case, new.0.is_ok(), "{label}");
            assert_temporal_result_eq(old.0, new.0, label);
            assert_eq!(old.1, new.1, "{label}: literal cut");
            assert_eq!(old.2, new.2, "{label}: removed cut");
            assert_eq!(old.3, new.3, "{label}: components");
            if accepted_case {
                accepted += 1;
            } else {
                refused += 1;
            }
        }
        assert!(accepted >= 1 && refused >= 7, "{accepted} {refused}");
    }

    /// FR-356-AC-11: `components` of record literals 5,000 levels deep runs
    /// on a 512 KiB stack and refuses at the innermost literal, which is
    /// left empty. (The cost grows with the square of the depth, as each
    /// level builds the path to its field.)
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_record_components_deep() {
        const LEVELS: usize = 5_000;
        on_small_stack(|| {
            let fixture = Fixture::new();
            let mut tree = Tree::new();
            let mut at = tree.push(ExprNode::Record {
                name: name("R"),
                fields: Vec::new(),
            });
            let innermost = at;
            for _ in 0..LEVELS {
                at = tree.push(ExprNode::Record {
                    name: name("R"),
                    fields: vec![("a".to_owned(), fsl_forms::FieldInitializer::Value(at))],
                });
            }
            let form = tree.form();
            let root = form.expression.root_id();
            // One place, `a` repeated `LEVELS` times and then `c`: every
            // literal but the innermost holds a clock-bearing field `a`.
            let mut path: Vec<ClockPlaceStep> = vec![ClockPlaceStep::Field("a".to_owned()); LEVELS];
            path.push(ClockPlaceStep::Field("c".to_owned()));
            let place = fixture.place("deep", path);
            let refusal = with_write(&fixture, &form, &[], vec![place], |write| {
                let (mut cut, mut out) = (ResetCut::default(), Vec::new());
                let result = write.components(Vec::new(), root, &mut cut, &mut out);
                assert_eq!(cut.literals.len(), LEVELS + 1);
                result
            });
            assert!(matches!(
                refusal,
                Err(TemporalCause::ClockWrite { span })
                    if span == point(innermost.index())
            ));
        });
    }
}
