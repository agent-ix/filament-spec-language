// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check-side construction of read-observation records.

use filament_checked::model::observation::{Observation, Observations};
use filament_checked::CheckedNode;

/// The observations of `body`'s reads in a clause with its own observation
/// and bound root slots.
pub(crate) fn observations_of(
    body: CheckedNode<'_>,
    clause: Observation,
    roots: usize,
) -> Observations {
    filament_checked::construct::observations(
        fsl_semantics_model::model::footprint::observed_reads(body, clause, roots)
            .into_iter()
            .map(|(node, observation)| (node.location().clone(), observation))
            .collect(),
    )
}
