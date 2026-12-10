// SPDX-License-Identifier: AGPL-3.0-or-later
//! The clock constraints of a checked timed model, in declaration order,
//! read by both digital-clock engines (EN-1 and EN-5).

use filament_checked::model::timed::CheckedClockGuardPart;
use fsl_eval::simulation::model::TimedSystem;
use ix_trace_rs::implements;

/// Every atomic clock constraint of a convex part, families included, in
/// pre-order: a part's own constraints, then each family's parts in turn.
/// The nested parts wait on an explicit stack, so a part nested to any depth
/// walks in constant native stack.
#[implements("FR-356-AC-11")]
pub(super) fn constraints_of<'m>(
    part: &'m CheckedClockGuardPart,
    found: &mut Vec<&'m filament_checked::model::timed::CheckedClockConstraint>,
) {
    let mut pending = vec![part];
    while let Some(part) = pending.pop() {
        found.extend(part.clocks());
        let first = pending.len();
        pending.extend(part.families().iter().flat_map(|family| family.parts()));
        pending[first..].reverse();
    }
}

/// Collect a checked clock guard's constraints for cross-crate analyzer tests.
#[cfg(feature = "test-support")]
pub fn constraints_of_for_test<'m>(
    part: &'m CheckedClockGuardPart,
    found: &mut Vec<&'m filament_checked::model::timed::CheckedClockConstraint>,
) {
    constraints_of(part, found);
}

/// Every atomic clock constraint of a convex part with its site, families
/// included, in the pre-order of [`constraints_of`].
fn constraint_sites_of<'m>(
    part: (
        &'m CheckedClockGuardPart,
        &'m fsl_semantics::source::PartFacts,
    ),
    found: &mut Vec<(
        &'m filament_checked::model::timed::CheckedClockConstraint,
        &'m fsl_semantics::source::TimedSite,
    )>,
) {
    let mut pending = vec![part];
    while let Some((part, facts)) = pending.pop() {
        found.extend(fsl_semantics::source::part_constraints(part, facts));
        let first = pending.len();
        pending.extend(
            part.families()
                .iter()
                .zip(facts.families())
                .flat_map(|(family, family_facts)| family.parts().iter().zip(family_facts)),
        );
        pending[first..].reverse();
    }
}

/// The model's clock constraints with their sites, in the order of
/// [`model_constraints`].
pub fn model_constraint_sites<'m>(
    model: &'m filament_checked::model::timed::CheckedTimedModel,
    facts: &'m fsl_semantics::source::TimedModelFacts,
) -> Vec<(
    &'m filament_checked::model::timed::CheckedClockConstraint,
    &'m fsl_semantics::source::TimedSite,
)> {
    let mut found = Vec::new();
    for (guard, guard_facts) in model.guards().iter().zip(facts.guards()) {
        for part in guard.parts().iter().zip(guard_facts.parts()) {
            constraint_sites_of(part, &mut found);
        }
    }
    for index in 0..model.invariants().len() {
        found.extend(fsl_semantics::source::invariant_bounds(model, facts, index));
    }
    found
}

/// The model's clock constraints in guard-then-invariant declaration order.
pub fn model_constraints<'m>(
    timed: &'m TimedSystem<'_, '_>,
) -> Vec<&'m filament_checked::model::timed::CheckedClockConstraint> {
    let mut found = Vec::new();
    for guard in timed.model().guards() {
        for part in guard.parts() {
            constraints_of(part, &mut found);
        }
    }
    for invariant in timed.model().invariants() {
        found.extend(invariant.bounds());
    }
    found
}
