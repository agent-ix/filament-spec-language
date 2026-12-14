// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use filament_exact::CancelCause;
use ix_trace_rs::trace;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc, OnceLock,
};

fn fixture(check: impl FnOnce(&BarePackage<'_>)) {
    let repeated = std::iter::repeat_n("n >= 0", 24)
        .collect::<Vec<_>>()
        .join(" and ");
    let (checked, packages) = super::super::super::tests::owner_fixture(
        "",
        &format!("function Repeated using v(n: Int[0,9]): Boolean pure {{ {repeated} }}\n"),
    );
    let emission = fsl_package::emit(
        &checked,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::new(16_777_216)),
    )
    .unwrap();
    let read = fsl_package::read_evaluation_emission(
        &checked,
        &emission,
        fsl_semantics::library::LibraryName::new(checked.checked().package_name().to_owned())
            .unwrap(),
        &packages,
        fsl_package::V2ReadLimits::bounded(16_777_216),
        fsl_package::EmitLimits::new(16_777_216),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .unwrap();
    check(&BarePackage::new(read.admitted()));
}

fn edges(
    bare: &BarePackage<'_>,
    original: &mut NativeJoinBudget,
    cancel: &Cancel,
) -> Result<usize, PendingPackageForm> {
    let mut preparation = InputPreparation::new(Some(original), cancel, locus(0));
    let (positions, mut reverse) = indices(bare, &mut preparation)?;
    graph_edges(&positions, &mut reverse, &mut preparation)?;
    Ok(reverse.iter().map(Vec::len).sum())
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-77")]
fn repeated_source_dependency_references_keep_the_original_cumulative_boundary() {
    fixture(|bare| {
        let graph = bare.package().resolved_graph();
        assert!(
            graph.nodes.iter().any(|node| {
                let references = node.body.reference_targets();
                references.len()
                    > references
                        .iter()
                        .copied()
                        .collect::<std::collections::BTreeSet<_>>()
                        .len()
            }),
            "the genuine source must emit repeated dependency references"
        );
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let count = edges(bare, &mut original, &Cancel::new()).unwrap();
        let paid = original.consumed();
        let expected = graph
            .nodes
            .iter()
            .map(|node| {
                node.body
                    .reference_targets()
                    .into_iter()
                    .chain(std::iter::once(&node.semantic_type))
                    .filter(|target| bare.package().structural_key(target).is_some())
                    .count()
            })
            .sum::<usize>();
        assert!(expected > 0);
        assert_eq!(
            count, expected,
            "every original repeated reference and semantic-type edge is retained"
        );
        let mut exact = NativeJoinBudget::new(paid.work, paid.storage);
        assert_eq!(edges(bare, &mut exact, &Cancel::new()).unwrap(), count);
        assert_eq!(exact.consumed(), paid);
        let mut one_below = NativeJoinBudget::new(paid.work - 1, paid.storage);
        let failure = edges(bare, &mut one_below, &Cancel::new()).unwrap_err();
        assert!(
            matches!(failure, PendingPackageForm::Preparation(_)),
            "{failure:?}"
        );
        assert!(one_below.consumed().work < paid.work);
        assert!(one_below.consumed().storage <= paid.storage);
        assert!(one_below.first_unpaid().is_some());
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-77")]
fn source_dependency_walk_observes_cancellation_after_projection() {
    fixture(|bare| {
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let cancel = Cancel::new();
        let mut preparation = InputPreparation::new(Some(&mut original), &cancel, locus(0));
        let (positions, mut reverse) = indices(bare, &mut preparation).unwrap();
        drop(preparation);
        let before = original.consumed();
        let polls = Arc::new(AtomicUsize::new(0));
        let retained = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&retained);
        let seen = polls.clone();
        let cancel = Cancel::observing(move || {
            if seen.fetch_add(1, Ordering::SeqCst) + 1 == 17 {
                weak.upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(CancelCause::Deadline);
            }
        });
        retained.set(cancel.clone()).unwrap();
        let mut preparation = InputPreparation::new(Some(&mut original), &cancel, locus(0));
        let failure = graph_edges(&positions, &mut reverse, &mut preparation).unwrap_err();
        assert!(
            matches!(
                failure,
                PendingPackageForm::Preparation(InputPreparationFailure::Stop(
                    fsl_package_read::input_preparation::InputPreparationStop::Native(
                        filament_contract_model::CheckedTraversalBudgetError::Cancelled {
                            cause: CancelCause::Deadline,
                            ..
                        }
                    )
                ))
            ),
            "{failure:?}"
        );
        assert_eq!(polls.load(Ordering::SeqCst), 17);
        assert!(original.consumed().work > before.work);
        assert!(original.first_unpaid().is_none());
    });
}
