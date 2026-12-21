// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked clauses rebuilt through the provider's constructors with one
//! value altered, as a clause that breaks an invariant S3 guarantees.

use filament_checked::construct;
use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::temporal::{CheckedTemporalClause, TemporalProfile};
use filament_exact::NodeKey;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};

/// `clause` with every object parameter's alias replaced by `alias`.
pub fn with_parameter_alias(clause: &CheckedHyperClause, alias: &str) -> CheckedHyperClause {
    assert!(
        !clause.parameters().is_empty(),
        "the clause has a parameter"
    );
    let parameters = clause
        .parameters()
        .iter()
        .map(|parameter| {
            construct::hyper_object_parameter(
                parameter.name().to_owned(),
                alias.to_owned(),
                parameter.object().clone(),
            )
        })
        .collect();
    let atoms = (0..clause.formula().nodes().len())
        .filter_map(|index| {
            clause
                .condition(
                    filament_checked::model::temporal::FormulaNodeId::from_arena_index(index),
                )
                .map(|condition| {
                    (
                        index,
                        construct::checked_atom_condition(
                            condition
                                .body()
                                .checked_copy(fixture_bounds(), fixture_storage())
                                .expect("the fixture atom copies"),
                            condition.slots(),
                            condition.components().clone(),
                        ),
                    )
                })
        })
        .collect();
    let predicates = |predicates: &[filament_checked::model::hyper::CheckedStepPredicate]| {
        predicates
            .iter()
            .map(|predicate| {
                let (condition, slots) = predicate.condition();
                construct::checked_step_predicate(
                    predicate.variables().to_vec(),
                    predicate.reads().to_vec(),
                    predicate.slots().to_vec(),
                    condition
                        .checked_copy(fixture_bounds(), fixture_storage())
                        .expect("the step predicate copies"),
                    slots,
                )
            })
            .collect()
    };
    construct::checked_hyper_clause(
        clause.name().to_owned(),
        clause.profile(),
        clause.quantifiers().to_vec(),
        parameters,
        clause.align_skip().to_vec(),
        clause.formula().clone(),
        clause.form(),
        clause.copy_group().clone(),
        predicates(clause.mu_universal()),
        predicates(clause.mu_existential()),
        clause.atom_slots().to_vec(),
        atoms,
        clause.package_atoms().clone(),
        clause.identity().clone(),
        clause.node().cloned(),
        clause.occurrence().cloned(),
        clause.claim().clone(),
        clause.package_subject_models().cloned(),
        clause.fairness_preserving_copy_group().clone(),
    )
}

/// `clause` with its profile replaced by `profile`.
pub fn with_profile(
    clause: &CheckedTemporalClause,
    profile: TemporalProfile,
) -> CheckedTemporalClause {
    let _: &NodeKey = clause.clock_binding();
    let named_type = |(name, ty): &(String, filament_exact::ValueType)| {
        (
            name.clone(),
            ty.checked_copy(fixture_bounds(), fixture_storage())
                .expect("the fixture type copies"),
        )
    };
    construct::checked_temporal_clause(
        clause.name().to_owned(),
        profile,
        named_type(clause.over()),
        clause.clock().to_owned(),
        clause.clock_binding().clone(),
        clause.horizon(),
        clause.formula().clone(),
        clause.activation(),
        clause.trigger().map(named_type),
        clause.captures().iter().map(named_type).collect(),
        clause.fairness().to_vec(),
        clause.protocol_fairness().to_vec(),
        clause.claim().clone(),
        clause.capture_site(),
        clause.aggregates().clone(),
        clause.property_form(),
        clause.timed_form().is_some(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the altered fixture clause constructs")
}
