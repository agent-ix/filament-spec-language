// SPDX-License-Identifier: AGPL-3.0-or-later
//! Package admission of timed clauses (FR-940-AC-39): free functions that
//! build the provider's records and the FSL facts beside them, as one entry.
//!
//! A package node carries no source span, so each entry's site is the
//! package origin node. The entries a reader builds are handed to
//! [`crate::model::state::ModelState::package_dense_model`], which attaches them
//! to the dense model and publishes it.

use filament_checked::construct;
use filament_checked::model::operation::ClauseOperation;
use filament_checked::model::state_graph::PackagePredicate;
use filament_checked::model::task::ClockOp;
use filament_checked::model::timed::{
    CheckedClockAlternative, CheckedClockConstraint, CheckedClockGuard, CheckedClockGuardPart,
    CheckedClockReset, CheckedClockResets, CheckedTimeInvariant, CheckedTimedPredicate,
    CheckedUrgency, ClockElementBinding, ClockId, ClockPlaceStep, ClockSlotRef,
};
use filament_exact::{EffectiveId, NodeKey, Rational, ValueType};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use crate::check::source_facts::{
    GuardFacts, InvariantFacts, PartFacts, PredicateFacts, ResetFacts, ResetsFacts, TimedSite,
    UrgencyFacts,
};
use crate::value::member::AcceptedPoint;

/// An admitted urgency predicate and its original captured source span.
#[implements("FR-940-AC-6", "FR-230-AC-53")]
pub fn package_urgency_when(
    name: String,
    context: EffectiveId,
    alternatives: Vec<AlternativeEntry>,
    span: Span,
) -> (CheckedUrgency, UrgencyFacts) {
    let (alternatives, facts) = alternatives
        .into_iter()
        .map(|entry| (entry.alternative, entry.facts))
        .unzip();
    (
        CheckedUrgency::When {
            name,
            context,
            alternatives,
        },
        UrgencyFacts::new(span, facts),
    )
}

/// An admitted operation urgency and its original captured source span.
#[implements("FR-940-AC-6", "FR-230-AC-53")]
pub fn package_urgency_operation(
    name: String,
    operation: filament_checked::key::DeclarationKey,
    operation_name: String,
    span: Span,
) -> (CheckedUrgency, UrgencyFacts) {
    (
        CheckedUrgency::Operation {
            name,
            operation,
            operation_name,
        },
        UrgencyFacts::new(span, Vec::new()),
    )
}

/// A constraint read from an admitted package and the node it came from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConstraintEntry {
    /// The provider's constraint.
    pub(crate) constraint: CheckedClockConstraint,
    /// Where the constraint was read.
    pub(crate) site: TimedSite,
}

/// A timed predicate and the facts beside it.
#[derive(Debug)]
pub struct PredicateEntry {
    /// The provider's predicate.
    pub(crate) predicate: CheckedTimedPredicate,
    /// The predicate's slot names.
    pub(crate) facts: PredicateFacts,
}

/// A guard part and the facts beside it.
#[derive(Debug)]
pub struct PartEntry {
    /// The provider's part.
    pub(crate) part: CheckedClockGuardPart,
    /// The part's facts.
    pub(crate) facts: PartFacts,
}

/// An operation guard and the facts beside it.
#[derive(Debug)]
pub struct GuardEntry {
    /// The provider's guard.
    pub guard: CheckedClockGuard,
    /// The guard's facts.
    pub facts: GuardFacts,
}

/// A reset and the facts beside it.
#[derive(Debug)]
pub struct ResetEntry {
    /// The provider's reset.
    pub(crate) reset: CheckedClockReset,
    /// The reset's facts.
    pub(crate) facts: ResetFacts,
}

/// A postcondition's reset table and the facts beside it.
#[derive(Debug)]
pub struct ResetsEntry {
    /// The provider's reset table.
    pub resets: CheckedClockResets,
    /// The table's facts.
    pub facts: ResetsFacts,
}

/// A predicate alternative and the facts of its predicate.
#[derive(Debug)]
pub struct AlternativeEntry {
    /// The provider's alternative.
    pub(crate) alternative: CheckedClockAlternative,
    /// The alternative's predicate facts.
    pub(crate) facts: PredicateFacts,
}

/// A time invariant and the facts beside it.
#[derive(Debug)]
pub struct InvariantEntry {
    /// The provider's invariant.
    pub invariant: CheckedTimeInvariant,
    /// The invariant's facts.
    pub facts: InvariantFacts,
}

/// A live element binding authenticated by an admitted clause's slot terms.
#[implements("FR-940-AC-6", "FR-230-AC-56")]
pub fn package_clock_element_binding(
    name: String,
    path: Vec<String>,
    slot: ClockSlotRef,
) -> ClockElementBinding {
    construct::clock_element_binding(name, path, slot)
}

/// A clock constraint whose origin is an admitted package node.
#[allow(clippy::too_many_arguments)]
#[implements("FR-940-AC-39")]
pub fn package_constraint(
    clock: ClockId,
    via: Vec<ClockPlaceStep>,
    slots: Vec<ClockSlotRef>,
    binding: Option<ClockElementBinding>,
    op: ClockOp,
    bound: Rational,
    origin: NodeKey,
    parameter: Option<usize>,
) -> ConstraintEntry {
    ConstraintEntry {
        constraint: construct::checked_clock_constraint(
            clock, via, slots, binding, op, bound, parameter,
        ),
        site: TimedSite::PackageOrigin(origin),
    }
}

/// A constraint on the operation's declared Clock parameter. The provider
/// resolves its clock from that parameter at instantiation, not a place row.
#[implements("FR-230-AC-13", "FR-230-AC-54", "FR-940-AC-6")]
pub fn package_parameter_constraint(
    parameter: usize,
    op: ClockOp,
    bound: Rational,
    origin: NodeKey,
) -> ConstraintEntry {
    package_constraint(
        ClockId::from_index(0),
        Vec::new(),
        Vec::new(),
        None,
        op,
        bound,
        origin,
        Some(parameter),
    )
}

/// A timed predicate backed by an admitted package expression.
#[implements("FR-940-AC-39")]
pub fn package_predicate(
    parameters: Vec<(String, ValueType)>,
    package: PackagePredicate,
    reads_self: bool,
) -> PredicateEntry {
    let slot_names = parameters.iter().map(|(name, _)| name.clone()).collect();
    let slots = filament_checked::model::state_graph::StatePredicate::slots(&package);
    PredicateEntry {
        predicate: construct::checked_timed_predicate(
            parameters,
            None,
            Some(package),
            reads_self,
            slots,
        ),
        facts: PredicateFacts::new(slot_names),
    }
}

/// One normalized guard part read from an admitted package; `None` when it
/// claims the empty-collection branch with no family to enable it.
#[allow(clippy::too_many_arguments)]
#[implements("FR-940-AC-39")]
pub fn package_part(
    data: Option<PredicateEntry>,
    presences: Vec<(ClockId, bool)>,
    element_presences: Vec<(ClockId, ClockElementBinding, bool)>,
    elements: Vec<ClockElementBinding>,
    binders: Vec<ClockElementBinding>,
    empty_collection_branch: bool,
    clocks: Vec<ConstraintEntry>,
) -> Option<PartEntry> {
    if empty_collection_branch {
        return None;
    }
    let (data, data_facts) = match data {
        Some(PredicateEntry { predicate, facts }) => (Some(predicate), Some(facts)),
        None => (None, None),
    };
    let (clocks, sites): (Vec<_>, Vec<_>) = clocks
        .into_iter()
        .map(|entry| (entry.constraint, entry.site))
        .unzip();
    Some(PartEntry {
        part: construct::checked_clock_guard_part(
            data,
            presences,
            element_presences,
            elements,
            binders,
            empty_collection_branch,
            clocks,
            Vec::new(),
        ),
        facts: PartFacts::new(data_facts, sites, Vec::new()),
    })
}

/// One atomic quantified family, retaining its original body and facts.
#[implements("FR-230-AC-70", "FR-940-AC-6")]
pub fn package_family_part(path: Vec<String>, each: bool, child: PartEntry) -> PartEntry {
    PartEntry {
        part: construct::checked_clock_guard_part(
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            false,
            Vec::new(),
            vec![construct::checked_clock_family(
                path,
                each,
                vec![child.part],
            )],
        ),
        facts: PartFacts::new(None, Vec::new(), vec![vec![child.facts]]),
    }
}

/// One operation guard read from an admitted package; `None` for a guard
/// with no part.
#[implements("FR-940-AC-39")]
pub fn package_guard(
    clause: String,
    operation: ClauseOperation,
    parts: Vec<PartEntry>,
    index: usize,
    context: EffectiveId,
    origin: NodeKey,
    point: Option<AcceptedPoint>,
) -> Option<GuardEntry> {
    if parts.is_empty() {
        return None;
    }
    let (parts, part_facts): (Vec<_>, Vec<_>) = parts
        .into_iter()
        .map(|entry| (entry.part, entry.facts))
        .unzip();
    Some(GuardEntry {
        guard: construct::checked_clock_guard(clause, operation, parts),
        facts: GuardFacts::new(
            index,
            context,
            TimedSite::PackageOrigin(origin),
            point,
            part_facts,
        ),
    })
}

/// A reset whose origin is an admitted package node.
#[implements("FR-940-AC-39")]
pub fn package_reset(
    clock: ClockId,
    value: Rational,
    origin: NodeKey,
    parameter: Option<usize>,
    slots: Vec<u64>,
) -> ResetEntry {
    ResetEntry {
        reset: construct::checked_clock_reset(clock, value, None, parameter, slots),
        facts: ResetFacts::new(TimedSite::PackageOrigin(origin), None),
    }
}

/// A reset of the operation's declared Clock parameter, whose physical place
/// comes from the original operation-frame range at instantiation.
#[implements("FR-230-AC-13", "FR-230-AC-54", "FR-940-AC-6")]
pub fn package_parameter_reset(parameter: usize, value: Rational, origin: NodeKey) -> ResetEntry {
    package_reset(
        ClockId::from_index(0),
        value,
        origin,
        Some(parameter),
        Vec::new(),
    )
}

/// One postcondition reset table read from an admitted package; `None` when
/// `drop_spans` does not match `drops`.
#[allow(clippy::too_many_arguments)]
#[implements("FR-940-AC-39")]
pub fn package_resets(
    clause: String,
    operation: ClauseOperation,
    resets: Vec<ResetEntry>,
    drops: Vec<ClockId>,
    drop_spans: Vec<Span>,
    requires: Vec<(ClockId, bool)>,
    index: usize,
    context: EffectiveId,
    origin: NodeKey,
    point: Option<AcceptedPoint>,
) -> Option<ResetsEntry> {
    if drop_spans.len() != drops.len() {
        return None;
    }
    let (resets, reset_facts): (Vec<_>, Vec<_>) = resets
        .into_iter()
        .map(|entry| (entry.reset, entry.facts))
        .unzip();
    Some(ResetsEntry {
        resets: construct::checked_clock_resets(
            clause,
            operation,
            resets,
            Vec::new(),
            drops,
            requires,
        ),
        facts: ResetsFacts::new(
            index,
            context,
            TimedSite::PackageOrigin(origin),
            point,
            reset_facts,
            Vec::new(),
            drop_spans,
        ),
    })
}

/// One predicate alternative read from an admitted package.
#[implements("FR-940-AC-39")]
pub fn package_alternative(
    presences: Vec<(ClockId, bool)>,
    predicate: PredicateEntry,
) -> AlternativeEntry {
    AlternativeEntry {
        alternative: construct::checked_clock_alternative(presences, predicate.predicate),
        facts: predicate.facts,
    }
}

/// A time invariant read from an admitted package node, which has no
/// declared name; `None` for one with no alternative or no bound.
#[implements("FR-940-AC-39")]
pub fn package_invariant(
    context: EffectiveId,
    alternatives: Vec<AlternativeEntry>,
    bounds: Vec<ConstraintEntry>,
    binders: Vec<ClockElementBinding>,
    origin: NodeKey,
) -> Option<InvariantEntry> {
    if alternatives.is_empty() || bounds.is_empty() {
        return None;
    }
    let (alternatives, alternative_facts): (Vec<_>, Vec<_>) = alternatives
        .into_iter()
        .map(|entry| (entry.alternative, entry.facts))
        .unzip();
    let (bounds, sites): (Vec<_>, Vec<_>) = bounds
        .into_iter()
        .map(|entry| (entry.constraint, entry.site))
        .unzip();
    Some(InvariantEntry {
        invariant: construct::checked_time_invariant(
            "time invariant".to_owned(),
            context,
            alternatives,
            bounds,
            binders,
            false,
        ),
        facts: InvariantFacts::new(
            None,
            TimedSite::PackageOrigin(origin),
            alternative_facts,
            sites,
        ),
    })
}
