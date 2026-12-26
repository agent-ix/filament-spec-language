// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same call site dispatches on the concrete receiver in either arena.

use super::*;
use crate::support::route;
use filament_eval::{Evaluation, FamilyResult};
use fsl_package::{BarePackage, BareSupply, EmitLimits, EmitRequest, V2ReadLimits};
use fsl_semantics::library::LibraryName;

/// The ordinary and the funded state-clause routes of `name`, each inspected.
fn both(
    bare: &BarePackage<'_>,
    name: &str,
    observations: &AdmittedObservations,
    inspect: impl Fn(&fsl_package::BareStateClause, Evaluation),
) {
    let ordinary_bounds = route::bounds();
    let mut ordinary = route::root(&ordinary_bounds);
    let result = bare
        .evaluate_clause(
            &QualifiedName::unqualified(
                name,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap(),
            observations,
            &mut ordinary,
        )
        .unwrap();
    let clause = bare
        .project_state_clause(
            &observations.clause,
            name,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
    inspect(&clause, result.evaluation);
    let paid_bounds = route::bounds();
    let mut paid = route::root(&paid_bounds);
    let preparation = (route::bounds(), route::builder(1 << 30));
    let (clause, result) = fsl_eval::value::evaluate_funded_state_clause(
        bare,
        name,
        observations,
        (&preparation.0, &preparation.1),
        &mut paid,
    )
    .unwrap();
    inspect(&clause, result);
}

fn assert_truth(
    unit: &Unit,
    bare: &BarePackage<'_>,
    observations: &AdmittedObservations,
    name: &str,
    expected: bool,
) {
    let outcome = unit.evaluate(name, observations);
    assert!(
        matches!(outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(actual))) if actual == expected),
        "the source result should be {expected}: {outcome:?}"
    );
    both(bare, name, observations, |_, result| {
        assert!(
            matches!(result.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(actual))) if actual == expected),
            "the package result should be {expected}: {:?}",
            result.outcome
        );
    });
}

pub(super) fn with_dispatch(unit: &Unit, inspect: impl FnOnce(&BarePackage<'_>)) {
    let limits = V2ReadLimits::fixture();
    let emission = fsl_package::emit(&unit.package, &EmitRequest::new(EmitLimits::fixture()))
        .expect("dispatch fixture emits");
    let read = fsl_package::read_evaluation_emission(
        &unit.package,
        &emission,
        LibraryName::new(unit.package.checked().package_name()).unwrap(),
        &unit.packages,
        limits,
        EmitLimits::fixture(),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("the original body and candidate rows are admitted");
    let admitted = read.admitted();
    let (witness_bounds, witness_storage) =
        limits.execution_resources(&filament_exact::Cancel::new());
    let identities =
        fsl_package::identity_rows(&emission, admitted, &witness_bounds, &witness_storage).unwrap();
    let equality =
        fsl_package::equality_witness(&emission, admitted, &witness_bounds, &witness_storage)
            .unwrap();
    let bare = BarePackage::new(admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &witness_bounds,
            &witness_storage,
        )
        .unwrap();
    inspect(&bare);
}

#[test]
#[trace("FR-940-AC-86", "FR-390-AC-41")]
fn a_foreign_model_guard_runs_with_its_body_locations() {
    let mut unit = Unit::new(Twin::Model, "");
    let current = unit.snapshot("current", "current", &POPULATION);
    with_dispatch(&unit, |bare| {
        let observations = unit.current("V5", &current, "o1").unwrap();
        assert_truth(&unit, bare, &observations, "V5", false);
        let run = |bounds: &filament_exact::Bounds, bytes: u64| {
            fsl_eval::value::evaluate_funded_state_clause(
                bare,
                "V5",
                &observations,
                (bounds, &route::builder(bytes)),
                &mut route::root(&route::bounds()),
            )
        };
        let live = route::bounds();
        let (_, result) = run(&live, 1 << 30).expect("funded preparation completes");
        assert!(!holds(&result.outcome));
        // The smallest storage the preparation holds admits it; one byte
        // less is a typed preparation stop, never a panic.
        let (mut short, mut held) = (0_u64, 1_u64 << 30);
        while short + 1 < held {
            let middle = short + (held - short) / 2;
            if run(&live, middle).is_ok() {
                held = middle;
            } else {
                short = middle;
            }
        }
        assert!(run(&live, held).is_ok());
        assert!(
            run(&live, held - 1).is_err(),
            "one byte short stops preparation"
        );
        let cancelled = route::cancelled(filament_exact::CancelCause::Requested);
        assert!(
            run(&cancelled, 1 << 30).is_err(),
            "a cancelled handle stops preparation"
        );
    });
}

const MIXED: &str = "
body First using P on M::Order::scaled(n) { 1 }
body Second using P on M::Sub::scaled(m) { m + 1 }
invariant Mixed using P on M::Order at current { self.scaled(3) = 1 }
";

#[test]
#[trace("FR-940-AC-86", "FR-390-AC-41")]
fn dispatch_uses_the_checked_location_of_the_selected_body() {
    let mut unit = Unit::new(Twin::Model, MIXED);
    let current = unit.snapshot("current", "current", &POPULATION);
    with_dispatch(&unit, |bare| {
        let base = unit.current("Mixed", &current, "o1").unwrap();
        both(bare, "Mixed", &base, |_, result| {
            assert!(holds(&result.outcome))
        });
        let child = unit.current("Mixed", &current, "o2").unwrap();
        assert_truth(&unit, bare, &child, "Mixed", false);
    });
}

#[test]
#[trace("FR-940-AC-86", "FR-390-AC-41")]
fn a_false_guard_prevents_entry_to_the_foreign_body() {
    // Select Order itself. Sub redefines scaled and would supply its own
    // implicit true guard in the absence of a Sub precondition.
    const BODY: &str = "
        body First using P on M::Order::scaled(n) { n + 1 }
        body Second using P on M::Sub::scaled(m) { 1 }
        invariant Mixed using P on M::Order at current { self.scaled(3) = 1 }
    ";
    let mut unguarded = Unit::new(Twin::Model, BODY);
    let current = unguarded.snapshot("current", "current", &POPULATION);
    with_dispatch(&unguarded, |bare| {
        let order = unguarded.current("Mixed", &current, "o1").unwrap();
        assert_truth(&unguarded, bare, &order, "Mixed", false);
    });
    let mut unit = Unit::new(
        Twin::Model,
        &format!("{BODY}pre Block using P on M::Order::scaled {{ false }}"),
    );
    let current = unit.snapshot("current", "current", &POPULATION);
    with_dispatch(&unit, |bare| {
        let order = unit.current("Mixed", &current, "o1").unwrap();
        let source = unit.evaluate("Mixed", &order);
        let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(source)) = source else {
            panic!("the source guard must stop the Order call");
        };
        assert_eq!(
            source.undefined_record().reason,
            filament_semantic_value::catalog::UndefinedReason::PreconditionFalse
        );
        both(bare, "Mixed", &order, |_, result| {
            let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) = result.outcome
            else {
                panic!("false guard should stop dispatch: {:?}", result.outcome);
            };
            assert_eq!(
                cause.undefined_record().reason,
                filament_semantic_value::catalog::UndefinedReason::PreconditionFalse
            );
        });
    });
}

#[test]
#[trace("FR-940-AC-86", "FR-390-AC-11", "FR-390-AC-41")]
fn admitted_dispatch_selects_override_or_base_by_runtime_receiver() {
    // FR-531-AC-39's local model function captures the guard's body rows.
    let mut unit = Unit::in_package(
        Twin::Model,
        "invariant Base using P on M::Order at current { self.size() = 1 }
         invariant Twice using P on M::Order at current { self.size() = 7 and self.size() = 7 }",
        MODEL,
    );
    let current = unit.snapshot("current", "current", &POPULATION);
    with_dispatch(&unit, |bare| {
        let key = unit
            .package
            .checked()
            .state_clause("V5")
            .unwrap()
            .identity();
        let clause = bare
            .project_state_clause(
                key,
                "V5",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap();
        let projection = clause.projection();
        let attribute = (0..projection.nodes.len())
            .find(|&i| {
                matches!(
                    projection.kind(i),
                    Some(filament_checked::NodeKind::Attribute { .. })
                )
            })
            .expect("the effective precondition reads self.total");
        let location = projection
            .location(attribute)
            .expect("attribute keeps its body location");
        assert!(projection
            .located_applications()
            .any(|(at, occurrence)| at == location
                && Some(occurrence) == projection.occurrence(attribute)));
        for (clause, key, expected) in [
            ("V5", "o2", true),
            ("V5", "o1", false),
            ("Base", "o1", true),
            ("Base", "o2", false),
            ("Twice", "o2", true),
            ("Twice", "o1", false),
        ] {
            let observations = unit.current(clause, &current, key).unwrap();
            let source = unit.evaluate(clause, &observations);
            assert_eq!(holds(&source), expected);
            both(bare, clause, &observations, |prepared, result| {
                let mut assigned = prepared
                    .projection()
                    .nodes
                    .iter()
                    .filter(|n| matches!(n.kind, filament_checked::NodeKind::Dispatch { .. }))
                    .map(|n| n.occurrence.as_ref().unwrap().origin().ordinal())
                    .collect::<Vec<_>>();
                assigned.sort_unstable();
                let data = bare.package().checked_term_data().unwrap();
                let mut expected_calls = data
                    .use_locations
                    .as_ref()
                    .unwrap()
                    .iter()
                    .filter(|row| {
                        bare.node_key(
                            &row.root.declaration,
                            &route::bounds(),
                            &route::builder(route::STORAGE_BYTES),
                        )
                        .expect("the route bounds admit the node key")
                        .as_ref()
                            == Some(&observations.clause)
                            && data
                                .dispatch_tables
                                .iter()
                                .any(|table| table.application == row.application)
                    })
                    .map(|row| row.occurrence.ordinal)
                    .collect::<Vec<_>>();
                expected_calls.sort_unstable();
                assert_eq!(expected_calls.len(), if clause == "Twice" { 2 } else { 1 });
                assert_eq!(assigned, expected_calls);
                assert_eq!(holds(&result.outcome), expected);
            });
        }
    });
}
