// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use filament_exact::{Cancel, CancelCause, StorageClass};
use ix_trace_rs::trace;

fn fixture(check: impl FnOnce(&BarePackage<'_>)) {
    let path = "proposals/checked-package-v2/fixtures/positive-timed-clause-nodes.json";
    let (_, bytes) = filament_specification::published_files("proposals/")
        .into_iter()
        .find(|(name, _)| *name == path)
        .unwrap();
    let envelope = serde_json::from_slice(bytes).unwrap();
    let admitted = crate::source_read::tests::admitted_fixture(
        "fixtures/positive-timed-clause-nodes.json",
        &envelope,
    )
    .unwrap();
    check(&BarePackage::new(&admitted));
}

/// The edge count and the bytes the preparation holds when it ends.
fn edges(
    bare: &BarePackage<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(usize, u64), SourceModelInputReadError> {
    let mut preparation = InputPreparation::new(bounds, storage, locus(0));
    let (positions, mut reverse) = indices(bare, &mut preparation)?;
    graph_edges(&positions, &mut reverse, &mut preparation)?;
    let held = preparation.into_held().map_or(0, |lease| lease.bytes());
    Ok((reverse.iter().map(Vec::len).sum(), held))
}

/// The bytes the preparation holds once the indices alone are built.
fn indices_held(bare: &BarePackage<'_>) -> u64 {
    let (bounds, storage) = crate::V2ReadLimits::fixture().execution_resources(&Cancel::new());
    let mut preparation = InputPreparation::new(&bounds, &storage, locus(0));
    let _indices = indices(bare, &mut preparation).unwrap();
    preparation.into_held().map_or(0, |lease| lease.bytes())
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-77")]
fn repeated_source_dependency_references_are_retained_and_bounded_by_held_bytes() {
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
        let (bounds, storage) = crate::V2ReadLimits::fixture().execution_resources(&Cancel::new());
        let (count, held) = edges(bare, &bounds, &storage).unwrap();
        assert_eq!(storage.live(), 0, "the preparation released its bytes");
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
        assert!(
            held > indices_held(bare),
            "the retained edges hold storage beyond the indices"
        );
        let roomy = StorageBudget::new(StorageClass::Workspace, held.saturating_mul(2));
        assert_eq!(edges(bare, &bounds, &roomy).unwrap().0, count);
        assert_eq!(roomy.live(), 0);
        let short = StorageBudget::new(StorageClass::Workspace, held - 1);
        let failure = edges(bare, &bounds, &short).unwrap_err();
        assert!(
            matches!(
                failure,
                SourceModelInputReadError::Preparation(InputPreparationFailure::Stop(_))
            ),
            "{failure:?}"
        );
        assert_eq!(short.live(), 0, "a refused walk retains nothing");
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-77")]
fn source_dependency_walk_observes_cancellation_after_projection() {
    fixture(|bare| {
        let (bounds, storage) = crate::V2ReadLimits::fixture().execution_resources(&Cancel::new());
        let (positions, mut reverse) = {
            let mut preparation = InputPreparation::new(&bounds, &storage, locus(0));
            indices(bare, &mut preparation).unwrap()
        };
        bounds.cancel().cancel(CancelCause::Deadline);
        let mut preparation = InputPreparation::new(&bounds, &storage, locus(0));
        let failure = graph_edges(&positions, &mut reverse, &mut preparation).unwrap_err();
        assert!(
            matches!(
                failure,
                SourceModelInputReadError::Preparation(InputPreparationFailure::Stop(
                    filament_exact::Stop::Cancelled {
                        cause: CancelCause::Deadline
                    }
                ))
            ),
            "{failure:?}"
        );
    });
}
