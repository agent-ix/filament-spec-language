// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual per-outcome shared-cell comparison under the request diagnostic owner.

use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::budget::DiagnosticBudget;

use super::admission::{Admission, ProjectionStop};
use crate::simulation::model::encode::{bounded, SingleOwnerRunBudget};
use crate::simulation::model::{Cell, ModelSimState, ModelSystem};

/// Compare exactly the selected native shared cell, before result/identity
/// deduplication. Local-field changes elsewhere have no bearing on this test.
/// Temporary native encoder buffers and traversal are charged before growth;
/// neither releasing them nor constructing another view refunds the owner.
pub(super) fn cell_unchanged(
    owner: &DiagnosticBudget,
    model: &ModelSystem<'_>,
    observed: &ModelSimState,
    actual_post: &fsl_semantics::model::state::ModelState,
    cell: &Cell,
    identity: IdentityLimits,
) -> Result<bool, ProjectionStop> {
    let mut admission = Admission::new(owner);
    let cancel = owner.cancellation_token();
    match (
        borrowed_cell(observed.state(), cell, &mut admission)?,
        borrowed_cell(actual_post, cell, &mut admission)?,
    ) {
        (None, None) => admission.compare(&[], &[]),
        (None, Some(_)) | (Some(_), None) => {
            // Even an absence comparison belongs to this diagnostic traversal.
            admission.compare(&[], &[0])
        }
        (Some(before), Some(after)) => {
            let left = bounded::value_bytes(
                before,
                model.typing(),
                identity,
                &mut SingleOwnerRunBudget::new(&mut admission),
                &cancel,
            );
            let left = admission.finish(left)?;
            let right = bounded::value_bytes(
                after,
                model.typing(),
                identity,
                &mut SingleOwnerRunBudget::new(&mut admission),
                &cancel,
            );
            let right = admission.finish(right)?;
            admission.compare(&left, &right)
        }
    }
}

/// Borrow the native Cell's declared population/object/field directly. This
/// changes no state, constructs no model row and performs no identity inverse.
/// Linear charged comparisons avoid an unobserved tree-comparison phase.
fn borrowed_cell<'a>(
    state: &'a fsl_semantics::model::state::ModelState,
    cell: &Cell,
    admission: &mut Admission<'_>,
) -> Result<Option<&'a filament_exact::Value>, ProjectionStop> {
    for (population, objects) in &state.populations {
        if !declaration_equal(population, &cell.population, admission)? {
            continue;
        }
        for (key, object) in objects.iter() {
            if !admission.compare(key.as_bytes(), cell.key.as_bytes())? {
                continue;
            }
            for (field, value) in &object.fields {
                if declaration_equal(field, &cell.field, admission)? {
                    return Ok(Some(value));
                }
            }
            return Ok(None);
        }
        return Ok(None);
    }
    Ok(None)
}

fn declaration_equal(
    left: &filament_checked::key::DeclarationKey,
    right: &filament_checked::key::DeclarationKey,
    admission: &mut Admission<'_>,
) -> Result<bool, ProjectionStop> {
    Ok(
        admission.compare(left.package.as_bytes(), right.package.as_bytes())?
            && admission.compare(left.node.as_bytes(), right.node.as_bytes())?,
    )
}
