// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use filament_exact::{
    Cancel, Charge, ChargePoint, Integer, IntegerDecimalBudget, ReservationDenied, ScalarLimits,
};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
use fsl_foundation::Setting;
use ix_trace_rs::trace;

/// A native semantic-IR model with deliberately unsorted population rows.
/// Its ordinary StateModel output is the independent ordering oracle.
fn model() -> StateModel {
    let mut document: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("real native semantic-IR fixture");
    let rows = document["populations"]
        .as_array_mut()
        .expect("native populations");
    let later = serde_json::from_str(
        &serde_json::to_string(&rows[0])
            .unwrap()
            .replace("config_history", "z_history"),
    )
    .unwrap();
    rows.insert(0, later);
    let bytes = serde_json::to_vec(&document).unwrap();
    let packages = crate::test_package_input([bytes.as_slice()]).unwrap();
    let (selection, document) = crate::model::intake::admit(
        "example/config-version",
        &packages,
        fsl_foundation::IntakeLimits::default(),
    )
    .unwrap();
    let package = crate::model::intake::read_domain_package(selection, &document).unwrap();
    let limits = crate::model::accounting::ModelNormalizationLimits::default();
    let crate::model::normalize::NormalizeOutcome::Completed(view) =
        crate::model::normalize::normalize(&package, limits)
    else {
        panic!("real model fixture normalizes");
    };
    let types = crate::check::model_type_environment("M", &view).unwrap();
    StateModel::from_views([view], &types, limits)
}

fn limits(work: u64) -> ScalarLimits {
    ScalarLimits {
        integer_bits: 64,
        decimal_digits: 64,
        scale_expansion: 64,
        text_input_bytes: 64,
        text_scalars: 64,
        normalized_scalars: 64,
        unit_edges: 64,
        value_occurrences: 64,
        work_units: work,
        result_units: 64,
        projection_bytes: 1_000_000,
    }
}

/// Borrows this test's actual request owner; no synthetic success meter.
struct Admission<'owner> {
    owner: &'owner DiagnosticBudget,
    first: Option<BudgetStop>,
}

impl Admission<'_> {
    fn admitted(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
        if self.first.is_some() {
            return Err(ReservationDenied);
        }
        match result {
            Ok(()) => Ok(()),
            Err(stop) => {
                self.first = Some(stop);
                Err(ReservationDenied)
            }
        }
    }
}

impl filament_exact::Reservation for Admission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        if self.first.is_some() {
            return Err(ReservationDenied);
        }
        let result = self
            .owner
            .retain(u64::try_from(bytes).expect("native fixture length fits u64"));
        self.admitted(result)
    }
}

impl IntegerDecimalBudget for Admission<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        if self.first.is_some() {
            return Err(ReservationDenied);
        }
        let result = self
            .owner
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)));
        self.admitted(result)
    }
}

impl FootprintBudget for Admission<'_> {
    fn admit_node_comparisons(
        &mut self,
        _left: &NodeKey,
        _right: &NodeKey,
        _count: usize,
    ) -> Result<(), ReservationDenied> {
        unreachable!("population metadata uses actual declaration text, not opaque nodes")
    }
}

fn collect<'model>(
    model: &'model StateModel,
    retained: u64,
    work: u64,
) -> (
    Result<Vec<PopulationTypes<'model>>, FootprintDerivationError>,
    DiagnosticUsage,
    Option<BudgetStop>,
) {
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(retained, limits(work), &request);
    let mut admission = Admission {
        owner: &owner,
        first: None,
    };
    let result = populations_with_budget(model, &FootprintAdmission::new(&mut admission));
    (result, owner.usage(), admission.first)
}

fn assert_owner_rows(model: &StateModel, actual: &[PopulationTypes<'_>]) {
    let expected = model.populations();
    assert_eq!(actual.len(), expected.len());
    for (actual, expected) in actual.iter().zip(&expected) {
        assert_eq!(actual.key, &expected.key);
        assert_eq!(actual.members.len(), expected.member_types.len());
        for (actual, expected) in actual.members.iter().zip(&expected.member_types) {
            let owner = model
                .type_identity_with_work(expected, &mut |_| Ok::<(), ()>(()))
                .unwrap()
                .unwrap();
            assert!(std::ptr::eq(*actual, owner));
        }
        let mut borrowed_original = false;
        model
            .try_for_each_population_with_work(&mut |_| Ok::<(), ()>(()), &mut |key, _, _| {
                borrowed_original |= std::ptr::eq(actual.key, key);
                Ok(())
            })
            .unwrap();
        assert!(
            borrowed_original,
            "reader keeps the original admitted declaration"
        );
    }
}

/// Metadata component control, not complete producer/H acceptance.
#[trace("FR-226-AC-13", "FR-155-AC-7")]
#[test]
fn population_metadata_retains_original_ids_and_ordinary_order_at_exact_storage_bound() {
    let model = model();
    let (result, usage, stopped) = collect(&model, 1_000_000, 1_000_000);
    let actual = result.expect("sufficient real diagnostic owner");
    assert!(stopped.is_none());
    assert_owner_rows(&model, &actual);
    assert!(actual[0].key.node.ends_with("/config_history"));
    assert!(actual[1].key.node.ends_with("/z_history"));
    assert!(usage.retained_bytes > 0);
    for bound in [
        0,
        usage.retained_bytes - 1,
        usage.retained_bytes,
        usage.retained_bytes + 1,
    ] {
        let (result, used, stopped) = collect(&model, bound, 1_000_000);
        if bound < usage.retained_bytes {
            assert!(matches!(result, Err(FootprintDerivationError::Denied)));
            let Some(BudgetStop::Limit(stop)) = stopped else {
                panic!("original retained-byte stop");
            };
            assert_eq!(stop.setting(), Setting::AnalysisRetainedBytes);
            assert_eq!(stop.configured_bound(), bound);
            assert!(used.retained_bytes <= bound);
        } else {
            assert_owner_rows(
                &model,
                &result.expect("exact storage admits native metadata"),
            );
            assert!(stopped.is_none());
            assert_eq!(used, usage);
        }
    }
}

/// Work is independently bounded on the same native metadata derivation.
#[trace("FR-226-AC-13", "FR-155-AC-7")]
#[test]
fn population_metadata_work_denial_preserves_the_original_owner_record() {
    let model = model();
    let (_, usage, _) = collect(&model, 1_000_000, 1_000_000);
    assert!(usage.work_units > 0);
    for bound in [
        0,
        usage.work_units - 1,
        usage.work_units,
        usage.work_units + 1,
    ] {
        let (result, used, stopped) = collect(&model, 1_000_000, bound);
        if bound < usage.work_units {
            assert!(matches!(result, Err(FootprintDerivationError::Denied)));
            let Some(BudgetStop::Accounting(original)) = stopped else {
                panic!("original native work denial");
            };
            assert_eq!(original.limit, bound);
            assert!(used.work_units <= bound);
        } else {
            assert_owner_rows(&model, &result.expect("exact work admits native metadata"));
            assert!(stopped.is_none());
            assert_eq!(used, usage);
        }
    }
}
/// Native expression-location equality is checked independently from its
/// old Ord implementation, including distinct but equal parent chains.
#[trace("FR-226-AC-13", "FR-155-AC-5")]
#[test]
fn native_observation_location_lookup_is_funded_without_path_materialization() {
    use filament_semantic_value::location::ExpressionOwner;
    let owner = || ExpressionOwner::StateClause {
        clause: "step/post".repeat(8),
        index: 7,
    };
    let left = Location::at(owner(), &[4, 2, 9, 1]);
    let equal = Location::at(owner(), &[4, 2, 9, 1]);
    let unequal = Location::at(owner(), &[4, 2, 8, 1]);
    assert!(!left.shares_chain_with(&equal));
    let run = |right: &Location, bound| {
        let request = Cancel::new();
        let budget = DiagnosticBudget::new(1_000_000, limits(bound), &request);
        let mut admission = Admission {
            owner: &budget,
            first: None,
        };
        let result =
            crate::check::observation::location_equal_with_work(&left, right, &mut |units| {
                admission.work(units)
            });
        (result, budget.usage(), admission.first)
    };
    let (actual, usage, stopped) = run(&equal, 1_000_000);
    assert_eq!(actual, Ok(left == equal));
    assert!(stopped.is_none());
    assert!(usage.work_units > 0);
    assert_eq!(run(&unequal, 1_000_000).0, Ok(left == unequal));
    for bound in [
        0,
        usage.work_units - 1,
        usage.work_units,
        usage.work_units + 1,
    ] {
        let (result, used, stopped) = run(&equal, bound);
        if bound < usage.work_units {
            assert!(result.is_err());
            let Some(BudgetStop::Accounting(original)) = stopped else {
                panic!("original native diagnostic work denial");
            };
            assert_eq!(original.limit, bound);
            assert!(used.work_units <= bound);
        } else {
            assert_eq!(result, Ok(true));
            assert!(stopped.is_none());
            assert_eq!(used, usage);
        }
    }
}
