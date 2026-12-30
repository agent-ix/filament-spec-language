// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126-AC-32: fold one selected retained predecessor chain into its
//! concrete witness, only after the search has selected an end state.

use fsl_engine_kernel::model_check::runtime_contract::{
    RootOrdinal, StateStore, StoreError, StoreProductStateId,
};
use fsl_eval::simulation::model::{native_ir::NativeRank, NativeCandidateOriginDelta};
use fsl_eval::simulation::runtime_contract::ActionOccurrence;
use fsl_eval::simulation::Permutation;
use ix_trace_rs::implements;
use std::error::Error;

/// A selected predecessor chain could not be folded into a concrete witness.
#[derive(Debug, thiserror::Error)]
pub(super) enum OrderedWitnessError<E: Error + Send + Sync + 'static> {
    /// The retained predecessor store could not read the selected chain.
    #[error(transparent)]
    Store(#[from] StoreError),
    /// Resolving a retained edge into its concrete model step failed.
    #[error("could not resolve a retained witness step: {0}")]
    Lift(E),
    /// The chain did not contain exactly the retained number of steps.
    #[error("predecessor chain depth mismatch: expected {expected}, found {found}")]
    DepthMismatch { expected: usize, found: usize },
    /// A validated predecessor did not match the selected forward chain.
    #[error("selected predecessor chain changed at product state {child:?}")]
    BrokenLink { child: StoreProductStateId },
    /// The selected concrete-step buffer could not grow.
    #[error("could not reserve selected witness steps: {0}")]
    Allocation(#[source] std::collections::TryReserveError),
}

/// Validate the selected end state's predecessor chain backward, then resolve
/// it into concrete steps in forward order. The supplied depth is the actual
/// retained depth, not a search limit; it bounds traversal and rejects early
/// roots, cycles, and chains that continue past the selected state's recorded
/// depth. Edge resolution runs only after the complete chain is validated. It
/// receives the root product ID and ordinal before each forward edge, allowing
/// a caller to initialize symmetry lifting from the original root. The result
/// carries the root product-state ID, its original root ordinal, and concrete
/// steps in forward order.
///
/// The resolver runs while the store lends the current predecessor. It must
/// use a separate row loan and must not re-enter a spill cursor pinned by this
/// predecessor borrow. The backward validation pass retains only child IDs;
/// it does not copy permutations, lift states, or construct model steps.
///
/// # Errors
///
/// Returns the original typed store or edge-resolution failure, an allocation
/// failure, or a depth mismatch when the retained chain is malformed.
#[implements("FR-126-AC-32")]
pub(super) fn fold<K, Step, E>(
    store: &impl StateStore<K>,
    end: StoreProductStateId,
    retained_depth: usize,
    mut resolve_step: impl FnMut(
        StoreProductStateId,
        RootOrdinal,
        StoreProductStateId,
        StoreProductStateId,
        ActionOccurrence,
        NativeRank,
        Option<&NativeCandidateOriginDelta>,
        Option<&Permutation>,
    ) -> Result<Step, E>,
) -> Result<(StoreProductStateId, RootOrdinal, Vec<Step>), OrderedWitnessError<E>>
where
    E: Error + Send + Sync + 'static,
{
    let mut current = end;
    let mut children = Vec::new();

    for observed in 0..retained_depth {
        children
            .try_reserve(1)
            .map_err(OrderedWitnessError::Allocation)?;

        let parent = store.with_predecessor(current, |predecessor| {
            predecessor
                .step()
                .map(|step| step.parent)
                .ok_or(OrderedWitnessError::DepthMismatch {
                    expected: retained_depth,
                    found: observed,
                })
        })??;
        children.push(current);
        current = parent;
    }

    let root_id = current;
    let root_ordinal = store.with_predecessor(root_id, |predecessor| {
        predecessor
            .root_ordinal()
            .ok_or(OrderedWitnessError::DepthMismatch {
                expected: retained_depth,
                found: retained_depth.saturating_add(1),
            })
    })??;

    children.reverse();
    let mut expected_parent = root_id;
    let mut steps = Vec::new();
    for child in children {
        steps
            .try_reserve(1)
            .map_err(OrderedWitnessError::Allocation)?;
        let step = store.with_predecessor(child, |predecessor| {
            let step = predecessor
                .step()
                .filter(|step| step.parent == expected_parent)
                .ok_or(OrderedWitnessError::BrokenLink { child })?;
            resolve_step(
                root_id,
                root_ordinal,
                step.parent,
                child,
                step.occurrence,
                step.choice,
                step.origin_delta,
                step.permutation,
            )
            .map_err(OrderedWitnessError::Lift)
        })??;
        steps.push(step);
        expected_parent = child;
    }

    Ok((root_id, root_ordinal, steps))
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_engine_kernel::model_check::runtime_contract::Insertion;
    use fsl_engine_kernel::model_check::store::ExactStateStore;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-126-AC-32")]
    fn witness_validates_root_depth_before_resolving_edges() {
        let mut store = ExactStateStore::<Box<[u8]>>::new(1);
        let Insertion::New(root) = store
            .discover_root(&b"root"[..], || Ok(Box::from(&b"root"[..])))
            .unwrap()
        else {
            panic!("root did not publish");
        };
        let mut resolve =
            |_, _, _, _, _, _, _: Option<&NativeCandidateOriginDelta>, _: Option<&Permutation>| {
                panic!("a root has no edge to resolve");
                #[allow(unreachable_code)]
                Ok::<(), std::io::Error>(())
            };
        assert_eq!(
            fold(&store, root, 0, &mut resolve).unwrap(),
            (root, RootOrdinal(0), vec![]),
        );
        assert!(matches!(
            fold(&store, root, 1, &mut resolve),
            Err(OrderedWitnessError::DepthMismatch {
                expected: 1,
                found: 0
            })
        ));
    }
}
