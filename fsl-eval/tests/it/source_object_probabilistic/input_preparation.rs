// SPDX-License-Identifier: AGPL-3.0-or-later
//! Successful source-unit construction spends its original native context.

use super::*;
use filament_contract_model::{
    CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::{Cancel, CancelCause};
use fsl_package_base::wire_id::NativeWireGraphError;
use fsl_package_read::input_preparation::{InputPreparationFailure, InputPreparationStop};
use fsl_package_read::source_model_read::{SourceModelInput, SourceModelInputReadError};
use fsl_semantics::model::domain_package::DomainPackageRecord;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc, OnceLock,
};

const FIELDS: usize = 48;
const PRIOR_WORK: u128 = 3;

fn large_unit() -> CheckedPackage {
    let mut body = String::from("object O {\n");
    for field in 0..FIELDS {
        body.push_str(&format!("f{field}: Int[0, 9];\n"));
    }
    body.push_str(
        "operation step(k: Int[0, 9]) modifies self.f0;\n}\n\
         random O::step(k) ~ { 0: 1, 9: 1 };\n\
         workload W on O { weight O::step = 1; }\n",
    );
    checked(&body)
}

fn prior_work(original: &mut NativeJoinBudget) {
    original
        .accounted_charge(
            NativeJoinChargeKind::Work,
            PRIOR_WORK,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "source-model-input",
            },
        )
        .expect("the original caller already paid its sibling prefix");
}

fn assert_constructed(inputs: &[SourceModelInput]) {
    let [unit] = inputs else {
        panic!("one original source unit");
    };
    assert_eq!(unit.declarations.len(), 1);
    let model: &fsl_package::SourceModel = unit
        .input
        .as_ref()
        .expect("the complete source model is available");
    assert!(model.unread.is_empty());
    let [package] = model.packages.as_slice() else {
        panic!("one reconstructed model for the original unit");
    };
    let fields: Vec<_> = package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::FieldMember(field) => Some(field),
            _ => None,
        })
        .collect();
    assert_eq!(fields.len(), FIELDS);
    for (position, field) in fields.iter().enumerate() {
        assert!(field.key.node.ends_with(&format!("/O/f{position}")));
    }
}

fn original_stop(error: SourceModelInputReadError) -> InputPreparationStop {
    match error {
        SourceModelInputReadError::Preparation(InputPreparationFailure::Stop(stop))
        | SourceModelInputReadError::Preparation(InputPreparationFailure::Graph(
            NativeWireGraphError::Funding(stop),
        )) => stop,
        other => panic!("retain the original typed native stop: {other:?}"),
    }
}

#[trace("FR-940-AC-67", "FR-940-AC-77")]
#[test]
fn successful_large_source_unit_keeps_the_exact_original_cumulative_work_boundary() {
    let package = large_unit();
    through_the_route(
        "source-object-probabilistic",
        &package,
        |bare: &BarePackage<'_>| {
            let cancel = Cancel::new();
            let mut original = V2ReadLimits::fixture().native_join_budget();
            prior_work(&mut original);
            let model = bare
                .source_model_inputs_with_native_budget(Some(&mut original), &cancel, None)
                .expect("the actual admitted source unit constructs");
            assert_constructed(&model);
            let required = original.consumed().work;
            assert!(u128::from(required) > PRIOR_WORK);
            // A retained caller graph pays its construction once on this same
            // allowance, then the source reader borrows it without rebuilding.
            let mut retained = V2ReadLimits::fixture().native_join_budget();
            prior_work(&mut retained);
            let keys = {
                let mut preparation = fsl_package::input_preparation::InputPreparation::new(
                    Some(&mut retained),
                    &cancel,
                    filament_contract_model::NativeJoinLocus {
                        source: filament_contract_model::NativeJoinLocusSource::Package,
                        form: "source-model-input",
                    },
                );
                let graph = bare.package().resolved_graph();
                fsl_package_base::wire_id::WireGraph::try_with_operand_rows_native(
                    graph.nodes.iter().map(|node| &node.node_id),
                    &graph.operand_rows,
                    &mut preparation,
                )
                .expect("the original caller funds its retained canonical graph")
            };
            let model = bare
                .source_model_inputs_with_native_budget(Some(&mut retained), &cancel, Some(&keys))
                .expect("source construction borrows the retained graph");
            assert_constructed(&model);
            assert_eq!(
                retained.consumed().work,
                required,
                "one original graph charge"
            );
            let storage = original.storage_limit();
            let read_storage = original.read_storage_limit();
            for bound in [required, required - 1] {
                let mut original =
                    NativeJoinBudget::new(bound, storage).with_read_storage_limit(read_storage);
                prior_work(&mut original);
                let result =
                    bare.source_model_inputs_with_native_budget(Some(&mut original), &cancel, None);
                if bound == required {
                    assert_constructed(&result.expect("exact original cumulative allowance"));
                    assert_eq!(original.consumed().work, required);
                } else {
                    let InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
                        bound: actual,
                        paid,
                        denied,
                        ..
                    }) = original_stop(
                        result.expect_err("the first unpaid construction step stops"),
                    )
                    else {
                        panic!("work exhaustion retains its original native variant");
                    };
                    assert_eq!(actual, bound);
                    assert_eq!(paid, original.consumed());
                    assert_eq!(original.first_unpaid(), Some(denied));
                    assert_eq!(denied.kind, NativeJoinChargeKind::Work);
                    assert!(u128::from(paid.work) >= PRIOR_WORK);
                    assert!(u128::from(paid.work) + denied.amount > u128::from(bound));
                }
            }
        },
    );
}

#[trace("FR-940-AC-67", "FR-940-AC-77")]
#[test]
fn successful_large_source_unit_observes_cancellation_during_construction() {
    let package = large_unit();
    through_the_route(
        "source-object-probabilistic",
        &package,
        |bare: &BarePackage<'_>| {
            let polls = Arc::new(AtomicUsize::new(0));
            let observed = Arc::clone(&polls);
            let counting = Cancel::observing(move || {
                observed.fetch_add(1, Ordering::SeqCst);
            });
            let mut original = V2ReadLimits::fixture().native_join_budget();
            prior_work(&mut original);
            let model = bare
                .source_model_inputs_with_native_budget(Some(&mut original), &counting, None)
                .expect("the real complete construction supplies its observing checkpoints");
            assert_constructed(&model);
            let checkpoints = polls.load(Ordering::SeqCst);
            assert!(checkpoints > FIELDS);
            let cancelled_at = checkpoints - FIELDS / 2;
            let full_work = original.consumed().work;
            let retained = Arc::new(OnceLock::<Cancel>::new());
            let weak = Arc::downgrade(&retained);
            let polls = Arc::new(AtomicUsize::new(0));
            let observed = Arc::clone(&polls);
            let cancel = Cancel::observing(move || {
                if observed.fetch_add(1, Ordering::SeqCst) + 1 == cancelled_at {
                    weak.upgrade()
                        .expect("the original cancellation is retained")
                        .get()
                        .unwrap()
                        .cancel(CancelCause::Deadline);
                }
            });
            retained.set(cancel.clone()).unwrap();
            let mut original = V2ReadLimits::fixture().native_join_budget();
            prior_work(&mut original);
            let result =
                bare.source_model_inputs_with_native_budget(Some(&mut original), &cancel, None);
            let InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
                cause, ..
            }) = original_stop(result.expect_err("observing cancellation stops construction"))
            else {
                panic!("the original cancellation is a typed native stop");
            };
            assert_eq!(cause, CancelCause::Deadline);
            assert_eq!(polls.load(Ordering::SeqCst), cancelled_at);
            assert!(u128::from(original.consumed().work) > PRIOR_WORK);
            assert!(original.consumed().work < full_work);
        },
    );
}
