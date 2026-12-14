// SPDX-License-Identifier: AGPL-3.0-or-later
//! Package admission of the provider's checked terms that carry no FSL facts
//! beside them (FR-400 "Checking authority" rule 3): the package reader hands
//! over the values it read from admitted nodes and `check` builds the term.

use filament_checked::construct;
use filament_checked::model::hyper::{AtomSlot, CopyGenerator, CopyGroup};
use filament_checked::model::operation::{ClauseOperation, OperationDeclaration};
use filament_checked::model::probabilistic::{CheckedPredicate, FractionMeasure, Weighting};
use filament_checked::model::protocol::{CheckedProtocolFairness, CheckedProtocolTarget};
use filament_checked::model::state_graph::PackagePredicate;
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::{
    AggregateKind, AggregateWindow, CheckedAggregate, DurationWindow,
};
use filament_checked::model::timed::ClockCollectionShape;
use filament_exact::{EffectiveId, NodeKey, Rational};
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;

/// A package predicate: its admitted node and binding view.
#[must_use]
pub fn package_predicate_node(
    node: NodeKey,
    slots: usize,
    binders: Vec<NodeKey>,
    state_clause_owner: Option<(String, usize)>,
    type_declaration_owner: Option<String>,
) -> PackagePredicate {
    construct::package_predicate(
        node,
        slots,
        binders,
        state_clause_owner,
        type_declaration_owner,
    )
}

/// The operation of a state clause read from an admitted package.
#[must_use]
pub fn package_clause_operation(
    declaring: EffectiveId,
    declaration: OperationDeclaration,
) -> ClauseOperation {
    construct::clause_operation(declaring, declaration)
}

/// A probability-claim predicate read from an admitted package: the claim
/// occurrence and predicate node, with no source body.
#[must_use]
pub fn package_probabilistic_predicate(
    claim: OccurrenceKey,
    node: NodeKey,
    slots: usize,
) -> CheckedPredicate {
    construct::checked_probabilistic_predicate(None, Some((claim, node)), slots)
}

/// A package probability predicate whose admitted convex parts retain their
/// data predicates and checked clock constraints.
#[must_use]
#[implements("FR-940-AC-39")]
pub fn package_clocked_probabilistic_predicate(
    slots: usize,
    parts: Vec<(
        Option<CheckedPredicate>,
        Vec<super::timed_model::ConstraintEntry>,
    )>,
) -> CheckedPredicate {
    let parts = parts
        .into_iter()
        .map(|(data, constraints)| {
            construct::claim_clock_part(
                data,
                constraints
                    .into_iter()
                    .map(|entry| entry.constraint)
                    .collect(),
            )
        })
        .collect();
    construct::checked_clocked_predicate(slots, parts)
}

/// A bounded fraction measure read from an admitted package.
#[must_use]
pub fn package_fraction_measure(
    predicate: CheckedPredicate,
    window: u64,
    timed_window: Option<Rational>,
    weight: Option<Weighting>,
) -> FractionMeasure {
    construct::fraction_measure(predicate, window, timed_window, weight)
}

/// A protocol fairness target read from an admitted package.
#[must_use]
pub fn package_protocol_fairness(
    protocol: String,
    target: CheckedProtocolTarget,
    kind: FairnessKind,
    granularity: FairnessGranularity,
) -> CheckedProtocolFairness {
    construct::checked_protocol_fairness(protocol, target, kind, granularity)
}

/// A `duration` window read from an admitted package.
#[must_use]
pub fn package_duration_window(lower: Rational, upper: Rational, unit: NodeKey) -> DurationWindow {
    construct::duration_window(lower, upper, unit)
}

/// The term of one window aggregate read from an admitted package.
#[must_use]
pub fn package_aggregate(
    kind: AggregateKind,
    window: AggregateWindow,
    min_count: u64,
    comparison: ClockOp,
) -> CheckedAggregate {
    construct::checked_aggregate(kind, window, min_count, comparison)
}

/// One slot shared by the atoms of an admitted hyperproperty.
#[must_use]
pub const fn package_atom_slot(trace: usize, parameter: usize) -> AtomSlot {
    construct::atom_slot(trace, parameter)
}

/// One copy-swap generator of an admitted hyperproperty.
#[must_use]
pub fn package_copy_generator(first: usize, second: usize, atoms: Vec<usize>) -> CopyGenerator {
    construct::copy_generator(first, second, atoms)
}

/// The copy-swap groups of an admitted hyperproperty.
#[must_use]
pub fn package_copy_group(classes: Vec<Vec<String>>, generators: Vec<CopyGenerator>) -> CopyGroup {
    construct::copy_group(classes, generators)
}

/// The shape of a collection on an admitted clock place.
#[must_use]
pub const fn package_clock_collection_shape(
    ordered: bool,
    unique: bool,
    min: u64,
    max: Option<u64>,
    map: bool,
) -> ClockCollectionShape {
    construct::clock_collection_shape(ordered, unique, min, max, map)
}
