// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same call site dispatches on the concrete receiver in either arena.

use crate::support::route;
use super::*;
use filament_eval::{Evaluation, FamilyResult};
use filament_exact::Cancel;
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_package::{BarePackage, BareSupply, EmitLimits, EmitRequest, V2ReadLimits};
use fsl_semantics::library::LibraryName;

// Preparation funds the full admitted wire graph including structural-key
// comparisons. Keep its work separate from the expression's fixture limits.
fn preparation(retained: u64, work_units: u64) -> DiagnosticBudget {
    DiagnosticBudget::new(
        retained,
        ScalarLimits {
            work_units,
            ..UNLIMITED
        },
        &Cancel::new(),
    )
}

fn both(
    bare: &BarePackage<'_>,
    name: &str,
    observations: &AdmittedObservations,
    inspect: impl Fn(&fsl_package::BareStateClause, Evaluation, &mut Meter),
) {
    let ordinary_bounds = route::bounds();
    let mut ordinary = route::root(&ordinary_bounds);
    ordinary.enable_charge_capture(256, 256);
    let result = bare
        .evaluate_clause(
            &QualifiedName::unqualified(name, &route::bounds(), &route::builder(route::STORAGE_BYTES)).unwrap(),
            observations,
            &mut ordinary,
        )
        .unwrap();
    let clause = bare
        .project_state_clause(&observations.clause, name, &route::bounds(), &route::builder(route::STORAGE_BYTES))
        .unwrap();
    inspect(&clause, result.evaluation, &mut ordinary);
    let paid_bounds = route::bounds();
    let mut paid = route::root(&paid_bounds);
    paid.enable_charge_capture(256, 256);
    let owner = preparation(1 << 30, u64::MAX);
    let (clause, result) =
        fsl_eval::value::evaluate_funded_state_clause(bare, name, observations, &owner, &mut paid)
            .unwrap();
    inspect(&clause, result, &mut paid);
    assert_eq!(
        ordinary.consumed(filament_exact::LimitKind::WorkUnits),
        paid.consumed(filament_exact::LimitKind::WorkUnits)
    );
}

fn assert_truth_and_charges(
    unit: &Unit,
    bare: &BarePackage<'_>,
    observations: &AdmittedObservations,
    name: &str,
    expected: bool,
) {
    let (outcome, charges) = unit.evaluate(name, observations);
    assert!(
        matches!(outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(actual))) if actual == expected),
        "the source result should be {expected}: {outcome:?}"
    );
    both(bare, name, observations, |_, result, meter| {
        assert!(
            matches!(result.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(actual))) if actual == expected),
            "the package result should be {expected}: {:?}",
            result.outcome
        );
        let actual: Vec<_> = meter
            .admitted_charges()
            .iter()
            .map(|charge| format!("{charge:?}"))
            .collect();
        assert_eq!(actual, charges);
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
    let mut budget = limits.native_join_budget();
    let identities = fsl_package::identity_rows(&emission, admitted, &mut budget).unwrap();
    let equality = fsl_package::equality_witness(&emission, admitted, &mut budget).unwrap();
    let bare = BarePackage::new(admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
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
        assert_truth_and_charges(&unit, bare, &observations, "V5", false);
        let owner = preparation(1 << 30, u64::MAX);
        let run = |owner: &DiagnosticBudget| {
            fsl_eval::value::evaluate_funded_state_clause(
                bare,
                "V5",
                &observations,
                owner,
                &mut route::root(&route::bounds()),
            )
        };
        run(&owner).unwrap();
        let required = owner.usage();
        let exact = preparation(required.retained_bytes, required.work_units);
        run(&exact).unwrap();
        assert_eq!(exact.usage(), required);
        let work_short = preparation(required.retained_bytes, required.work_units - 1);
        let Err(BudgetStop::Accounting(original)) = run(&work_short) else {
            panic!("the first unpaid preparation work charge must survive");
        };
        assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
        assert_eq!(original.limit, required.work_units - 1);
        assert_eq!(original.consumed, work_short.usage().work_units);
        assert_eq!(
            original.next_charge,
            filament_exact::Integer::from(required.work_units - original.consumed)
        );
        let retained_bound = required.retained_bytes - 1;
        let short = preparation(retained_bound, required.work_units);
        let Err(BudgetStop::Limit(limit)) = run(&short) else {
            panic!("a retention denial must survive preparation");
        };
        assert_eq!(
            limit.setting(),
            fsl_foundation::setting::Setting::AnalysisRetainedBytes
        );
        assert_eq!(limit.configured_bound(), retained_bound);
        assert_eq!(limit.actual(), u128::from(required.retained_bytes));
        assert!(short.usage().retained_bytes <= retained_bound);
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
        both(bare, "Mixed", &base, |_, result, _| {
            assert!(holds(&result.outcome))
        });
        let child = unit.current("Mixed", &current, "o2").unwrap();
        assert_truth_and_charges(&unit, bare, &child, "Mixed", false);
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
        assert_truth_and_charges(&unguarded, bare, &order, "Mixed", false);
    });
    let mut unit = Unit::new(
        Twin::Model,
        &format!("{BODY}pre Block using P on M::Order::scaled {{ false }}"),
    );
    let current = unit.snapshot("current", "current", &POPULATION);
    with_dispatch(&unit, |bare| {
        let order = unit.current("Mixed", &current, "o1").unwrap();
        let (source, charges) = unit.evaluate("Mixed", &order);
        let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(source)) = source else {
            panic!("the source guard must stop the Order call");
        };
        assert_eq!(
            source.undefined_record().reason,
            filament_semantic_value::catalog::UndefinedReason::PreconditionFalse
        );
        both(bare, "Mixed", &order, |_, result, meter| {
            let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) = result.outcome
            else {
                panic!("false guard should stop dispatch: {:?}", result.outcome);
            };
            assert_eq!(
                cause.undefined_record().reason,
                filament_semantic_value::catalog::UndefinedReason::PreconditionFalse
            );
            let actual: Vec<_> = meter
                .admitted_charges()
                .iter()
                .map(|c| format!("{c:?}"))
                .collect();
            assert_eq!(actual, charges);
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
        let clause = bare.project_state_clause(key, "V5", &route::bounds(), &route::builder(route::STORAGE_BYTES)).unwrap();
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
            let (source, charges) = unit.evaluate(clause, &observations);
            assert_eq!(holds(&source), expected);
            both(bare, clause, &observations, |prepared, result, meter| {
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
                        bare.node_key(&row.root.declaration, &route::bounds(), &route::builder(route::STORAGE_BYTES)).as_ref() == Some(&observations.clause)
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
                let actual: Vec<_> = meter
                    .admitted_charges()
                    .iter()
                    .map(|c| format!("{c:?}"))
                    .collect();
                assert_eq!(actual, charges, "{clause} for {key}");
            });
        }
    });
}
