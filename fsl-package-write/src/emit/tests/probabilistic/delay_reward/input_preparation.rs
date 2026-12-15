// SPDX-License-Identifier: AGPL-3.0-or-later
//! Repeated discrete predicates retain their original native context.

use super::*;
use filament_contract_model::{
    CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{Cancel, CancelCause};
use fsl_package_base::wire_id::{NativeWireGraphError, WireGraph};
use fsl_package_read::input_preparation::{
    InputPreparation, InputPreparationFailure, InputPreparationStop,
};
use fsl_package_read::{ProbabilityReadFailure, TimedModelReadFailure};
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc, OnceLock,
};

fn read_repeated(
    admitted: &filament_contract_model::CheckedPackageV2,
    emission: &Emission,
    claim: &OccurrenceKey,
    original: &mut NativeJoinBudget,
    cancel: &Cancel,
) -> Result<usize, Box<ProbabilityReadFailure>> {
    let identities = crate::emit::identity_rows::identity_rows(emission, admitted, original)
        .expect("the original identity rows join before the later predicate boundary");
    let bare = crate::BarePackage::new(admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: None,
            },
            original,
        )
        .expect("the original native caller joins its own supply");
    let mut preparation = InputPreparation::new(
        Some(original),
        cancel,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "timed-model-input",
        },
    );
    let graph = admitted.resolved_graph();
    let keys = WireGraph::try_with_operand_rows_native(
        graph.nodes.iter().map(|node| &node.node_id),
        &graph.operand_rows,
        &mut preparation,
    )
    .map_err(InputPreparationFailure::Graph)
    .map_err(ProbabilityReadFailure::from)?;
    let timed =
        match fsl_package_read::TimedModelNodes::from_admitted_funded(admitted, &mut preparation) {
            Ok(timed) => timed,
            Err(TimedModelReadFailure::Stopped(stop)) => {
                return Err(Box::new(InputPreparationFailure::Stop(stop).into()))
            }
            Err(TimedModelReadFailure::Preparation(original)) => return Err(Box::new(original.into())),
            Err(TimedModelReadFailure::Shape(shape)) => {
                panic!("the strictly admitted timed projection keeps its shape: {shape:?}")
            }
        };
    assert!(timed.is_empty(), "the actual claim is discrete");
    let mut count = 0;
    for _ in 0..4 {
        let form = bare.probability_claim_form(claim, &timed, &keys, &mut preparation)?;
        assert_eq!(form.occurrence, *claim);
        assert_eq!(form.name, "Bounded");
        count += 1;
    }
    Ok(count)
}

fn original_stop(error: ProbabilityReadFailure) -> InputPreparationStop {
    match error {
        ProbabilityReadFailure::Preparation(InputPreparationFailure::Stop(stop))
        | ProbabilityReadFailure::Preparation(InputPreparationFailure::Graph(
            NativeWireGraphError::Funding(stop),
        )) => stop,
        other => panic!("the unchanged original native stop survives: {other:?}"),
    }
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn repeated_discrete_predicates_keep_one_graph_and_the_exact_original_allowance() {
    let (read, emission, claim) = read_bounded_claim(
        "{ probability >= 0.5 [ eventually[0,2] holds(true) ] }",
        None,
    );
    let (admitted, _) = admitted_of(read);
    let cancel = Cancel::new();
    let mut original = V2ReadLimits::fixture().native_join_budget();
    assert_eq!(
        read_repeated(&admitted, &emission, &claim, &mut original, &cancel).unwrap(),
        4
    );
    let required = original.consumed().work;
    assert!(required > 1);
    for bound in [required, required - 1] {
        let mut limited = NativeJoinBudget::new(bound, original.storage_limit())
            .with_read_storage_limit(original.read_storage_limit());
        let result = read_repeated(&admitted, &emission, &claim, &mut limited, &cancel);
        if bound == required {
            assert_eq!(result.unwrap(), 4);
            assert_eq!(limited.consumed().work, required);
        } else {
            let InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
                bound: actual,
                paid,
                denied,
                ..
            }) = original_stop(*result.expect_err("the first unpaid predicate operation stops"))
            else {
                panic!("the exact original work boundary survives");
            };
            assert_eq!(actual, bound);
            assert_eq!(paid, limited.consumed());
            assert_eq!(limited.first_unpaid(), Some(denied));
            assert!(u128::from(paid.work) + denied.amount > u128::from(bound));
        }
    }
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn repeated_discrete_predicate_lookups_observe_the_original_cancellation() {
    let (read, emission, claim) = read_bounded_claim(
        "{ probability >= 0.5 [ eventually[0,2] holds(true) ] }",
        None,
    );
    let (admitted, _) = admitted_of(read);
    let polls = Arc::new(AtomicUsize::new(0));
    let seen = Arc::clone(&polls);
    let counting = Cancel::observing(move || {
        seen.fetch_add(1, Ordering::SeqCst);
    });
    let mut original = V2ReadLimits::fixture().native_join_budget();
    assert_eq!(
        read_repeated(&admitted, &emission, &claim, &mut original, &counting).unwrap(),
        4
    );
    let checkpoints = polls.load(Ordering::SeqCst);
    assert!(checkpoints > 32);
    let cancelled_at = checkpoints - 16;
    let full_work = original.consumed().work;
    let retained = Arc::new(OnceLock::<Cancel>::new());
    let weak = Arc::downgrade(&retained);
    let polls = Arc::new(AtomicUsize::new(0));
    let seen = Arc::clone(&polls);
    let cancel = Cancel::observing(move || {
        if seen.fetch_add(1, Ordering::SeqCst) + 1 == cancelled_at {
            weak.upgrade()
                .unwrap()
                .get()
                .unwrap()
                .cancel(CancelCause::Deadline);
        }
    });
    retained.set(cancel.clone()).unwrap();
    let mut original = V2ReadLimits::fixture().native_join_budget();
    let failure = read_repeated(&admitted, &emission, &claim, &mut original, &cancel)
        .expect_err("mid-predicate observing cancellation prevents publication");
    assert!(matches!(
        original_stop(*failure),
        InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
            cause: CancelCause::Deadline,
            ..
        })
    ));
    assert_eq!(polls.load(Ordering::SeqCst), cancelled_at);
    assert!(original.consumed().work > 0);
    assert!(original.consumed().work < full_work);
}
