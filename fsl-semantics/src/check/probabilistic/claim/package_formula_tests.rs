// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free formula facts use the shared arena and retain predicate owners.

use super::*;
use crate::check::{PackageClauseRefusal, PackageFormulaNode};
use filament_checked::model::temporal::UnaryTemporal;
use filament_exact::{Origin, PathSegment, Role};
use filament_semantic_value::bound::{TemporalInterval, TemporalUpper};
use ix_trace_rs::trace;

fn key(name: &str) -> NodeKey {
    NodeKey::new(
        "package-formula",
        vec![PathSegment::Text(name.to_owned())],
        0,
    )
    .unwrap()
}

fn claim(name: &str) -> OccurrenceKey {
    OccurrenceKey::new(key(name), Origin::new(Role::new("claim"), 0))
}

fn always(upper: u64, operand: usize) -> PackageFormulaNode {
    PackageFormulaNode::Unary {
        operator: UnaryTemporal::Always,
        interval: Some(CheckedInterval::Steps(
            TemporalInterval::new(0, TemporalUpper::Finite(upper)).unwrap(),
        )),
        operand,
    }
}

fn holds() -> PackageFormulaNode {
    PackageFormulaNode::Holds {
        span: Span { start: 10, end: 20 },
    }
}

#[trace("FR-940-AC-39", "FR-940-AC-58")]
#[test]
fn package_formula_retains_its_atom_owner_and_horizon_without_a_source_body() {
    let owner = claim("C");
    let predicate = key("predicate");
    let conditions = BTreeMap::from([(
        1,
        CheckedPredicate::of_package(owner.clone(), predicate.clone(), 1),
    )]);
    let (formula, horizon) =
        CheckedTemporalFormula::of_package_form(&owner, &[always(3, 1), holds()], conditions)
            .unwrap();
    assert_eq!(horizon, 3);
    let condition = formula.condition(1).unwrap();
    assert_eq!(condition.package_node(), Some(&predicate));
    assert_eq!(condition.package_claim(), Some(&owner));
    assert_eq!(condition.slots(), 1);
    assert!(condition.evaluator_body().is_none());
    assert!(
        formula.normal_form.is_none(),
        "a source normal form is never fabricated"
    );
}

#[trace("FR-940-AC-39", "FR-940-AC-58")]
#[test]
fn package_formula_refuses_missing_extra_and_foreign_predicates() {
    let owner = claim("C");
    let make = |owner| CheckedPredicate::of_package(owner, key("predicate"), 1);
    for conditions in [
        BTreeMap::new(),
        BTreeMap::from([(1, make(claim("Other")))]),
        BTreeMap::from([(1, make(owner.clone())), (2, make(owner.clone()))]),
    ] {
        assert!(matches!(
            CheckedTemporalFormula::of_package_form(&owner, &[always(3, 1), holds()], conditions),
            Err(PackageClauseRefusal::Shape)
        ));
    }
    assert!(matches!(
        CheckedTemporalFormula::of_package_form(&owner, &[always(3, 9), holds()], BTreeMap::new()),
        Err(PackageClauseRefusal::Arena)
    ));
}

#[trace("FR-186-AC-5", "FR-940-AC-58")]
#[test]
fn package_formula_horizon_overflow_retains_the_typed_resource_refusal() {
    let owner = claim("C");
    let conditions = BTreeMap::from([(
        2,
        CheckedPredicate::of_package(owner.clone(), key("predicate"), 1),
    )]);
    assert!(matches!(
        CheckedTemporalFormula::of_package_form(
            &owner,
            &[always(u64::MAX, 1), always(1, 2), holds()],
            conditions
        ),
        Err(PackageClauseRefusal::Horizon(_))
    ));
}
