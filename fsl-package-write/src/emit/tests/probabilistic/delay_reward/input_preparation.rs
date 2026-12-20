// SPDX-License-Identifier: AGPL-3.0-or-later
//! Repeated discrete predicates retain their original native context.

use super::*;
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{
    Bounds, Cancel, CancelCause, PhysicalStop, Stop, StorageBudget, StorageClass,
};
use fsl_package_base::wire_id::{NativeWireGraphError, WireGraph};
use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
use fsl_package_read::{ProbabilityReadFailure, TimedModelReadFailure};
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc, OnceLock,
};

fn read_repeated(
    admitted: &filament_contract_model::CheckedPackageV2,
    emission: &Emission,
    claim: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<usize, Box<ProbabilityReadFailure>> {
    let mut original = V2ReadLimits::fixture().native_join_budget();
    let identities = crate::emit::identity_rows::identity_rows(emission, admitted, &mut original)
        .expect("the original identity rows join before the later predicate boundary");
    let bare = crate::BarePackage::new(admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: None,
            },
            &mut original,
        )
        .expect("the original native caller joins its own supply");
    let mut preparation = InputPreparation::new(
        bounds,
        storage,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "timed-model-input",
        },
    );
    let keys = WireGraph::try_of_admitted_package_native(admitted, &mut preparation)
        .map_err(InputPreparationFailure::Graph)
        .map_err(ProbabilityReadFailure::from)?;
    let timed =
        match fsl_package_read::TimedModelNodes::from_admitted_funded(admitted, &mut preparation) {
            Ok(timed) => timed,
            Err(TimedModelReadFailure::Stopped(stop)) => {
                return Err(Box::new(InputPreparationFailure::Stop(stop).into()))
            }
            Err(TimedModelReadFailure::Preparation(original)) => {
                return Err(Box::new(original.into()))
            }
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

fn original_stop(error: ProbabilityReadFailure) -> Stop {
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
fn repeated_discrete_predicates_keep_one_graph_and_refuse_without_storage() {
    let (read, emission, claim) = read_bounded_claim(
        "{ probability >= 0.5 [ eventually[0,2] holds(true) ] }",
        None,
    );
    let (admitted, _) = admitted_of(read);
    let (bounds, storage) = crate::emit::tests::execution();
    assert_eq!(
        read_repeated(&admitted, &emission, &claim, &bounds, &storage).unwrap(),
        4
    );
    let none = StorageBudget::new(StorageClass::Workspace, 0);
    let failure = read_repeated(&admitted, &emission, &claim, &bounds, &none)
        .expect_err("no storage admits no predicate input");
    assert!(matches!(
        original_stop(*failure),
        Stop::Physical(PhysicalStop::WorkspaceLimit { bound: 0, .. })
    ));
    assert_eq!(none.live(), 0);
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn repeated_discrete_predicate_lookups_observe_the_original_cancellation() {
    let (read, emission, claim) = read_bounded_claim(
        "{ probability >= 0.5 [ eventually[0,2] holds(true) ] }",
        None,
    );
    let (admitted, _) = admitted_of(read);
    let (generous, storage) = crate::emit::tests::execution();
    let polls = Arc::new(AtomicUsize::new(0));
    let seen = Arc::clone(&polls);
    let counting = Cancel::observing(move || {
        seen.fetch_add(1, Ordering::SeqCst);
    });
    let bounds = Bounds::new(*generous.limits(), counting);
    assert_eq!(
        read_repeated(&admitted, &emission, &claim, &bounds, &storage).unwrap(),
        4
    );
    let checkpoints = polls.load(Ordering::SeqCst);
    assert!(checkpoints > 32);
    let cancelled_at = checkpoints - 16;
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
    let bounds = Bounds::new(*generous.limits(), cancel);
    let failure = read_repeated(&admitted, &emission, &claim, &bounds, &storage)
        .expect_err("mid-predicate observing cancellation prevents publication");
    assert_eq!(
        original_stop(*failure),
        Stop::Cancelled {
            cause: CancelCause::Deadline
        }
    );
    assert_eq!(polls.load(Ordering::SeqCst), cancelled_at);
}
