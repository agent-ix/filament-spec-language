// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts of the checked timed models (FR-400, FR-230).
//!
//! The provider's timed records carry no source sites, no execution points,
//! no clause indexes and none of the checker's reading aids. They are kept
//! here, beside each model, by position: the record at position `i` of a
//! provider list has the facts at position `i` of the matching list, a
//! constraint has the site at its position among its part's constraints, and
//! a family's parts follow the family's order. A model is named by its alias
//! and model node, the identity the provider's `is_timed_by` compares.
//!
//! Nothing here depends on a node location, and no fact is keyed by an
//! iteration order of a map.

use filament_checked::key::DeclarationKey;
use filament_checked::model::timed::{
    CheckedClockConstraint, CheckedClockGuardPart, CheckedTimedModel,
};
use filament_exact::{EffectiveId, NodeKey};
use filament_walk::drop_children;
use fsl_forms::ExpressionSpans;
use fsl_foundation::Span;
use ix_trace_rs::implements;

use crate::check::lowering::PlaceRow;
use crate::check::timed_model::{ConstraintNodes, TimedClauseNodes, UrgencyPredicate};
use crate::value::member::AcceptedPoint;

/// Stable identity of one timed form's source or package origin.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TimedSite {
    /// A form read from source, located by byte span.
    Source(Span),
    /// A clock constraint and the authored literals selecting its slots.
    SourceWithSelectors(Box<SelectedClockSource>),
    /// A form read from an admitted package, located by its checked node.
    PackageOrigin(NodeKey),
}

/// The authored spans of a constraint and its literal clock selectors.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedClockSource {
    span: Span,
    selectors: Vec<Span>,
}

impl SelectedClockSource {
    /// The authored location of the whole constraint.
    pub const fn span(&self) -> Span {
        self.span
    }
}

impl TimedSite {
    pub(crate) fn source_with_selectors(span: Span, selectors: Vec<Span>) -> Self {
        Self::SourceWithSelectors(Box::new(SelectedClockSource { span, selectors }))
    }

    /// The source location when the form originated in source.
    pub const fn source_span(&self) -> Option<Span> {
        match self {
            Self::Source(span) => Some(*span),
            Self::SourceWithSelectors(source) => Some(source.span()),
            Self::PackageOrigin(_) => None,
        }
    }

    /// The authored source location of each positional selector.
    pub(crate) fn selector_spans(&self) -> &[Span] {
        match self {
            Self::SourceWithSelectors(source) => &source.selectors,
            _ => &[],
        }
    }
}

/// What the checker knows of one clock place beside the provider's record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockFieldFacts {
    pub(crate) aliases: Vec<DeclarationKey>,
    pub(crate) guarded: bool,
    pub(crate) rows: Vec<PlaceRow>,
}

impl ClockFieldFacts {
    /// The clock aliases the clock is typed by, each alias of an alias on
    /// the chain.
    pub fn aliases(&self) -> &[DeclarationKey] {
        &self.aliases
    }

    /// Whether reading the place needs its presence: an `Option<Clock>`, or a
    /// union case's payload, present while the value is that case.
    pub fn guarded(&self) -> bool {
        self.guarded
    }

    /// The `resolved_path` rows of the place's `clock_place` template node,
    /// one for each path step (FSpec FR-322 "Timed-model nodes").
    pub fn resolved_path(&self) -> &[PlaceRow] {
        &self.rows
    }
}

/// What the checker knows of one timed predicate beside the provider's
/// record: each slot's binder name, for the parameter nodes lowering writes.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PredicateFacts {
    pub(crate) slot_names: Vec<String>,
}

impl PredicateFacts {
    /// Facts of a predicate whose slots are named `slot_names`.
    pub(crate) fn new(slot_names: Vec<String>) -> Self {
        Self { slot_names }
    }

    /// Each slot's binder name.
    pub(crate) fn slot_names(&self) -> &[String] {
        &self.slot_names
    }
}

/// The facts of one guard part: the site of each constraint, the data
/// predicate's facts, and the facts of each family's parts, in the order of
/// the provider part's `clocks`, `data` and `families`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PartFacts {
    pub(crate) data: Option<PredicateFacts>,
    pub(crate) clocks: Vec<TimedSite>,
    pub(crate) families: Vec<Vec<PartFacts>>,
    /// Original authored names, beside the unbounded families in source order.
    pub(crate) family_names: Vec<String>,
}

impl PartFacts {
    /// Facts of a part.
    #[implements("FR-230-AC-70")]
    pub(crate) fn new(
        data: Option<PredicateFacts>,
        clocks: Vec<TimedSite>,
        families: Vec<Vec<PartFacts>>,
    ) -> Self {
        Self {
            data,
            clocks,
            families,
            family_names: Vec::new(),
        }
    }

    /// The data predicate's facts.
    pub fn data(&self) -> Option<&PredicateFacts> {
        self.data.as_ref()
    }

    /// The site of each constraint, beside the provider part's `clocks`.
    pub fn clocks(&self) -> &[TimedSite] {
        &self.clocks
    }

    /// The facts of each family's parts, beside the provider part's
    /// `families`.
    pub fn families(&self) -> &[Vec<PartFacts>] {
        &self.families
    }
}

impl Drop for PartFacts {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        // Families nest as deep as the guard does: drop the parts from an
        // explicit stack, not one native frame per level.
        drop_children(self, |part, pending| {
            for family in part.families.drain(..) {
                pending.extend(family);
            }
        });
    }
}

/// The facts of one operation guard.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GuardFacts {
    pub(crate) index: usize,
    pub(crate) context: EffectiveId,
    pub(crate) site: TimedSite,
    pub(crate) point: Option<AcceptedPoint>,
    pub(crate) parts: Vec<PartFacts>,
}

impl GuardFacts {
    /// Facts of a guard.
    pub(crate) fn new(
        index: usize,
        context: EffectiveId,
        site: TimedSite,
        point: Option<AcceptedPoint>,
        parts: Vec<PartFacts>,
    ) -> Self {
        Self {
            index,
            context,
            site,
            point,
            parts,
        }
    }

    /// The precondition's index among the unit's state clauses.
    pub(crate) fn index(&self) -> usize {
        self.index
    }

    /// The precondition's context type, which `self` ranges over.
    pub(crate) fn context(&self) -> &EffectiveId {
        &self.context
    }

    /// The precondition's declaration span.
    pub fn site(&self) -> &TimedSite {
        &self.site
    }

    /// The source location when the guard originated in source.
    pub fn span(&self) -> Option<Span> {
        self.site.source_span()
    }

    /// The execution point the precondition is bound to, if any.
    pub fn point(&self) -> Option<&AcceptedPoint> {
        self.point.as_ref()
    }

    /// The facts of each convex part, beside the provider guard's `parts`.
    pub fn parts(&self) -> &[PartFacts] {
        &self.parts
    }
}

/// The facts of a reset's slot selection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectionFacts {
    pub(crate) condition: Option<Span>,
    pub(crate) predicate: Option<PredicateFacts>,
}

impl SelectionFacts {
    /// Facts of a selection.
    pub(crate) fn new(condition: Option<Span>, predicate: Option<PredicateFacts>) -> Self {
        Self {
            condition,
            predicate,
        }
    }

    /// The span of the selection's condition, when it has one.
    pub fn condition(&self) -> Option<Span> {
        self.condition
    }

    /// The facts of the selection predicate.
    pub fn predicate(&self) -> Option<&PredicateFacts> {
        self.predicate.as_ref()
    }
}

/// The facts of one reset.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResetFacts {
    pub(crate) site: TimedSite,
    pub(crate) selection: Option<SelectionFacts>,
}

impl ResetFacts {
    /// Facts of a reset.
    pub(crate) fn new(site: TimedSite, selection: Option<SelectionFacts>) -> Self {
        Self { site, selection }
    }

    /// The span of the reset conjunct.
    pub fn site(&self) -> &TimedSite {
        &self.site
    }

    /// The source location when the reset originated in source.
    pub fn span(&self) -> Option<Span> {
        self.site.source_span()
    }

    /// The facts of the reset's selection.
    pub fn selection(&self) -> Option<&SelectionFacts> {
        self.selection.as_ref()
    }
}

/// The facts of one postcondition's reset table.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResetsFacts {
    pub(crate) index: usize,
    pub(crate) context: EffectiveId,
    pub(crate) site: TimedSite,
    pub(crate) point: Option<AcceptedPoint>,
    pub(crate) resets: Vec<ResetFacts>,
    pub(crate) write_spans: Vec<Span>,
    pub(crate) drop_spans: Vec<Span>,
}

impl ResetsFacts {
    /// Facts of a reset table: `write_spans` beside the provider table's
    /// `writes`, `drop_spans` beside its `drops`. A table whose spans do not
    /// match its provider lists is not constructed.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-940-AC-39")]
    pub(crate) fn new(
        index: usize,
        context: EffectiveId,
        site: TimedSite,
        point: Option<AcceptedPoint>,
        resets: Vec<ResetFacts>,
        write_spans: Vec<Span>,
        drop_spans: Vec<Span>,
    ) -> Self {
        Self {
            index,
            context,
            site,
            point,
            resets,
            write_spans,
            drop_spans,
        }
    }

    /// The postcondition's index among the unit's state clauses.
    pub(crate) fn index(&self) -> usize {
        self.index
    }

    /// The postcondition's context type, which `self` ranges over.
    pub(crate) fn context(&self) -> &EffectiveId {
        &self.context
    }

    /// The postcondition's declaration span.
    pub fn site(&self) -> &TimedSite {
        &self.site
    }

    /// The source location when the table originated in source.
    pub fn span(&self) -> Option<Span> {
        self.site.source_span()
    }

    /// The execution point the postcondition is bound to, if any.
    pub fn point(&self) -> Option<&AcceptedPoint> {
        self.point.as_ref()
    }

    /// The facts of each reset, beside the provider table's `resets`.
    pub fn resets(&self) -> &[ResetFacts] {
        &self.resets
    }

    /// The span of each collection write, beside the provider table's
    /// `writes`.
    pub fn write_spans(&self) -> &[Span] {
        &self.write_spans
    }

    /// The span of each drop, beside the provider table's `drops`.
    pub fn drop_spans(&self) -> &[Span] {
        &self.drop_spans
    }
}

/// The facts of one time invariant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InvariantFacts {
    pub(crate) name: Option<String>,
    pub(crate) site: TimedSite,
    pub(crate) alternatives: Vec<PredicateFacts>,
    pub(crate) bounds: Vec<TimedSite>,
}

impl InvariantFacts {
    /// Facts of a time invariant.
    pub(crate) fn new(
        name: Option<String>,
        site: TimedSite,
        alternatives: Vec<PredicateFacts>,
        bounds: Vec<TimedSite>,
    ) -> Self {
        Self {
            name,
            site,
            alternatives,
            bounds,
        }
    }

    /// The declared name; `None` for an invariant read from an admitted
    /// package node, which the provider record labels `time invariant`.
    pub fn declared_name(&self) -> Option<&str> {
        self.name.as_deref()
    }

    /// The declaration's span.
    pub fn site(&self) -> &TimedSite {
        &self.site
    }

    /// The source location when the invariant originated in source.
    pub fn span(&self) -> Option<Span> {
        self.site.source_span()
    }

    /// The facts of each alternative's predicate, beside the provider
    /// invariant's `alternatives`.
    pub fn alternatives(&self) -> &[PredicateFacts] {
        &self.alternatives
    }

    /// The site of each bound, beside the provider invariant's `bounds`.
    pub fn bounds(&self) -> &[TimedSite] {
        &self.bounds
    }
}

/// The facts of one urgency declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UrgencyFacts {
    pub(crate) span: Span,
    pub(crate) alternatives: Vec<PredicateFacts>,
}

impl UrgencyFacts {
    /// Facts of an urgency declaration.
    pub(crate) fn new(span: Span, alternatives: Vec<PredicateFacts>) -> Self {
        Self { span, alternatives }
    }

    /// The declaration's span.
    pub fn span(&self) -> Span {
        self.span
    }

    /// The facts of each alternative's predicate of an `urgent when`.
    pub(crate) fn alternatives(&self) -> &[PredicateFacts] {
        &self.alternatives
    }
}

/// Everything the checker keeps beside one provider timed model.
#[derive(Clone, Default)]
pub struct TimedModelFacts {
    pub(crate) clocks: Vec<ClockFieldFacts>,
    pub(crate) guards: Vec<GuardFacts>,
    pub(crate) resets: Vec<ResetsFacts>,
    pub(crate) invariants: Vec<InvariantFacts>,
    pub(crate) urgency: Vec<UrgencyFacts>,
    pub(crate) predicate_sites: Vec<(String, ExpressionSpans)>,
    pub(crate) urgency_predicates: Vec<Option<UrgencyPredicate>>,
    pub(crate) clause_nodes: Option<TimedClauseNodes>,
    pub(crate) claim_constraints: Vec<(ConstraintNodes, NodeKey)>,
}

impl std::fmt::Debug for TimedModelFacts {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TimedModelFacts")
            .field("clocks", &self.clocks.len())
            .field("guards", &self.guards.len())
            .field("resets", &self.resets.len())
            .field("invariants", &self.invariants.len())
            .field("urgency", &self.urgency.len())
            .finish_non_exhaustive()
    }
}

impl TimedModelFacts {
    /// The facts of the clock at `index`.
    pub fn clock(&self, index: usize) -> Option<&ClockFieldFacts> {
        self.clocks.get(index)
    }

    /// The facts of each clock, beside the provider model's `clocks`.
    pub fn clocks(&self) -> &[ClockFieldFacts] {
        &self.clocks
    }

    /// The facts of each guard, beside the provider model's `guards`.
    pub fn guards(&self) -> &[GuardFacts] {
        &self.guards
    }

    /// The facts of each reset table, beside the provider model's `resets`.
    pub fn resets(&self) -> &[ResetsFacts] {
        &self.resets
    }

    /// The facts of each time invariant, beside the provider model's
    /// `invariants`.
    pub fn invariants(&self) -> &[InvariantFacts] {
        &self.invariants
    }

    /// The facts of each urgency declaration, beside the provider model's
    /// `urgency`.
    pub fn urgency(&self) -> &[UrgencyFacts] {
        &self.urgency
    }

    /// The nodes of the model's guards, resets and time invariants, once S3
    /// lowered them: `Some` exactly for a model whose emission omits
    /// nothing.
    pub fn clause_nodes(&self) -> Option<&TimedClauseNodes> {
        self.clause_nodes.as_ref()
    }

    /// The expression node of the urgency at `index`'s `when` predicate,
    /// once S3 lowered it.
    pub fn urgency_predicate_node(&self, index: usize) -> Option<NodeKey> {
        self.urgency_predicates
            .get(index)
            .and_then(Option::as_ref)
            .and_then(|predicate| predicate.node.clone())
    }

    /// The constraints the claims' `clock_predicate`s name on the model's
    /// clocks, each with its node.
    pub fn claim_constraints(&self) -> &[(ConstraintNodes, NodeKey)] {
        &self.claim_constraints
    }
}

/// Each constraint of `part` with its site, in order: the paired walk of a
/// provider part and its facts.
pub fn part_constraints<'a>(
    part: &'a CheckedClockGuardPart,
    facts: &'a PartFacts,
) -> impl Iterator<Item = (&'a CheckedClockConstraint, &'a TimedSite)> {
    part.clocks().iter().zip(facts.clocks())
}

/// Each bound of the time invariant at `index` of `model` with its site, in
/// order.
pub fn invariant_bounds<'a>(
    model: &'a CheckedTimedModel,
    facts: &'a TimedModelFacts,
    index: usize,
) -> impl Iterator<Item = (&'a CheckedClockConstraint, &'a TimedSite)> {
    let bounds = model
        .invariants()
        .get(index)
        .map(|invariant| invariant.bounds());
    let sites = facts.invariants().get(index).map(InvariantFacts::bounds);
    bounds
        .into_iter()
        .flatten()
        .zip(sites.into_iter().flatten())
}

/// Each constraint of every top-level part of every guard of `model`, with
/// its site, in guard, part and constraint order. Family parts are not
/// entered.
pub fn guard_constraints<'a>(
    model: &'a CheckedTimedModel,
    facts: &'a TimedModelFacts,
) -> impl Iterator<Item = (&'a CheckedClockConstraint, &'a TimedSite)> {
    model
        .guards()
        .iter()
        .zip(facts.guards())
        .flat_map(|(guard, guard_facts)| {
            guard
                .parts()
                .iter()
                .zip(guard_facts.parts())
                .flat_map(|(part, part_facts)| part_constraints(part, part_facts))
        })
}
