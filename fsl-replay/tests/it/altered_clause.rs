// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked clauses rebuilt through the provider's constructors with one
//! value altered, as a clause that breaks an invariant S3 guarantees.

use filament_checked::construct;
use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::temporal::{CheckedTemporalClause, TemporalProfile};
use filament_exact::NodeKey;

/// `clause` with its first object parameter's alias replaced by `alias`.
pub fn with_parameter_alias(clause: &CheckedHyperClause, alias: &str) -> CheckedHyperClause {
    let mut parameters = clause.parameters().to_vec();
    let first = parameters.first_mut().expect("the clause has a parameter");
    *first = construct::hyper_object_parameter(
        first.name().to_owned(),
        alias.to_owned(),
        first.object().clone(),
    );
    let atoms = (0..clause.formula().nodes().len())
        .filter_map(|index| {
            clause
                .condition(filament_checked::model::temporal::FormulaNodeId::from_arena_index(index))
                .map(|condition| (index, condition.clone()))
        })
        .collect();
    construct::checked_hyper_clause(
        clause.name().to_owned(),
        clause.profile(),
        clause.quantifiers().to_vec(),
        parameters,
        clause.align_skip().to_vec(),
        clause.formula().clone(),
        clause.form(),
        clause.copy_group().clone(),
        clause.mu_universal().to_vec(),
        clause.mu_existential().to_vec(),
        clause.atom_slots().to_vec(),
        atoms,
        clause.package_atoms().clone(),
        clause.identity().clone(),
        clause.node().cloned(),
        clause.occurrence().cloned(),
        clause.claim().clone(),
    )
}

/// `clause` with its profile replaced by `profile`.
pub fn with_profile(clause: &CheckedTemporalClause, profile: TemporalProfile) -> CheckedTemporalClause {
    let _: &NodeKey = clause.clock_binding();
    construct::checked_temporal_clause(
        clause.name().to_owned(),
        profile,
        clause.over().clone(),
        clause.clock().to_owned(),
        clause.clock_binding().clone(),
        clause.horizon(),
        clause.formula().clone(),
        clause.activation(),
        clause.trigger().cloned(),
        clause.captures().to_vec(),
        clause.fairness().to_vec(),
        clause.protocol_fairness().to_vec(),
        clause.claim().clone(),
        clause.capture_site(),
        clause.aggregates().clone(),
        clause.property_form(),
        clause.timed_form().is_some(),
    )
}
