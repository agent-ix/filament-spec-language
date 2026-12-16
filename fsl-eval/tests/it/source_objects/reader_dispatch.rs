// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same call site dispatches on the concrete receiver in either arena.

use super::*;
use filament_eval::{Evaluation, FamilyResult};
use filament_exact::Cancel;
use fsl_foundation::budget::DiagnosticBudget;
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
    let mut ordinary = Meter::new(UNLIMITED);
    ordinary.enable_charge_capture(256, 256);
    let result = bare
        .evaluate_clause(
            &QualifiedName::unqualified(name).unwrap(),
            observations,
            &mut ordinary,
        )
        .unwrap();
    let clause = bare
        .project_state_clause(&observations.clause, name)
        .unwrap();
    inspect(&clause, result.evaluation, &mut ordinary);
    let mut paid = Meter::new(UNLIMITED);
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

const MIXED: &str = "
body First using P on M::Order::scaled(n) { 1 }
body Second using P on M::Sub::scaled(m) { m + 1 }
invariant Mixed using P on M::Order at current { self.scaled(3) = 1 }
";

#[test]
#[trace("FR-940-AC-86", "FR-390-AC-41", "FSpec-FR-322-AC-678")]
fn dispatch_executes_the_selected_foreign_body() {
    let mut unit = Unit::new(Twin::Model, MIXED);
    let current = unit.snapshot("current", "current", &POPULATION);
    with_dispatch(&unit, |bare| {
        let base = unit.current("Mixed", &current, "o1").unwrap();
        both(bare, "Mixed", &base, |_, result, _| {
            assert!(holds(&result.outcome))
        });
        let child = unit.current("Mixed", &current, "o2").unwrap();
        both(bare, "Mixed", &child, |_, result, _| {
            assert!(!holds(&result.outcome));
        });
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
        both(bare, "Mixed", &order, |_, result, _| {
            assert!(!holds(&result.outcome));
        });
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
    let mut unit = Unit::new(
        Twin::Model,
        "invariant Base using P on M::Order at current { self.size() = 1 }
         invariant Twice using P on M::Order at current { self.size() = 7 and self.size() = 7 }",
    );
    let current = unit.snapshot("current", "current", &POPULATION);
    with_dispatch(&unit, |bare| {
        let key = unit
            .package
            .checked()
            .state_clause("V5")
            .unwrap()
            .identity();
        let clause = bare.project_state_clause(key, "V5").unwrap();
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
                        bare.node_key(&row.root.declaration).as_ref() == Some(&observations.clause)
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

#[test]
#[trace("FSpec-FR-322-AC-678", "FR-940-AC-86")]
fn deleting_foreign_guard_locations_refuses_with_its_checker_name() {
    use filament_contract_model::{CheckedPackageRefusalCause, CheckedPackageRefusalCode, CheckedPackageV2, CheckedPackageV2ReadResult};
    let unit = Unit::new(Twin::Model, "");
    let emission = fsl_package::emit(&unit.package, &EmitRequest::new(EmitLimits::fixture()))
        .expect("the selected model bodies emit");
    let mut wire: serde_json::Value = serde_json::from_slice(emission.package().bytes()).unwrap();
    let data = &mut wire["checked_term_data"];
    let selected = data["selected_function_names"].as_array().unwrap();
    let target = data["dispatch_tables"].as_array().unwrap().iter()
        .flat_map(|table| table["candidates"].as_array().unwrap())
        .filter_map(|candidate| candidate.get("effective_precondition"))
        .find(|guard| data["body_locations"].as_array().unwrap().iter().any(|row| {
            row["location"]["origin"]["function"] == **guard
        })).expect("a selected guard has captured terms").clone();
    let name = selected.iter().find(|row| row["function"] == target).unwrap()["name"]
        .as_str().unwrap().to_owned();
    let locations = data["body_locations"].as_array_mut().unwrap();
    locations.retain(|row| row["location"]["origin"]["function"] != target);
    let mut previous = None;
    let mut ordinal = 0;
    for row in locations {
        let key = (row["application"].clone(), row["occurrence"].clone());
        if previous.as_ref() != Some(&key) {
            ordinal = 0;
            previous = Some(key);
        }
        row["term_ordinal"] = serde_json::json!(ordinal);
        ordinal += 1;
    }
    let limits = V2ReadLimits::fixture();
    let CheckedPackageV2ReadResult::Refused(refusal) = CheckedPackageV2::read(
        &serde_json::to_vec(&wire).unwrap(), limits.for_ir(), emission.evidence(),
    ) else {
        panic!("the selected guard's location coverage is required");
    };
    assert_eq!(refusal.code, CheckedPackageRefusalCode::InvalidPackage);
    assert_eq!(refusal.cause, Some(CheckedPackageRefusalCause::InvalidValue));
    assert_eq!(refusal.selected_function_name.as_deref(), Some(name.as_str()));
    assert_eq!(refusal.loci[0].path.as_ref().map(|path| path.as_str()), Some("/checked_term_data/body_locations"));
}

#[test]
#[trace("FSpec-FR-322-AC-678", "FR-940-AC-86")]
fn rounding_loss_in_the_selected_foreign_body_keeps_its_location() {
    let mut unit = Unit::new(
        Twin::Model,
        "body RoundBase using P on M::Order::scaled(n) { 1 }
         body RoundOverride using P on M::Sub::scaled(m) {
             if convert<Decimal[0, 100; 2, 2; nearest-even]>(rational(1, 3)) = decimal(33, 2)
             then m + 1 else 0
         }
         invariant Rounded using P on M::Order at current { self.scaled(3) = 4 }",
    );
    let current = unit.snapshot("current", "current", &POPULATION);
    let observations = unit.current("Rounded", &current, "o2").unwrap();
    let expected = unit.package.evaluate_clause(
        &QualifiedName::unqualified("Rounded").unwrap(),
        &observations,
        &mut Meter::new(UNLIMITED),
    ).unwrap().evaluation;
    let [loss] = expected.losses.as_slice() else {
        panic!("the source records its rounding loss");
    };
    with_dispatch(&unit, |bare| {
        both(bare, "Rounded", &observations, |_, result, _| {
            assert_eq!(holds(&result.outcome), holds(&expected.outcome));
            let [actual] = result.losses.as_slice() else {
                panic!("the package records its rounding loss");
            };
            assert_eq!(actual.location, loss.location);
            assert_eq!(actual.loss, loss.loss);
        });
    });
}
