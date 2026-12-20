// SPDX-License-Identifier: AGPL-3.0-or-later
//! Copies introduced by borrowing the original native projection request.

use super::{AssessedRootDraft, ProjectionRefusal};
use filament_exact::{Needed, PhysicalStop, Stop, StorageClass};
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use ix_trace_rs::implements;

/// The output owner's refusal as the stop of the retained copy it refused:
/// output bytes are retained storage, preparation work is workspace.
#[implements("FSpec-FR-331-AC-87")]
pub(super) fn retention(failure: OutputAdmissionFailure) -> ProjectionRefusal {
    let (class, limit, consumed, requested) = match failure {
        OutputAdmissionFailure::Work {
            limit,
            consumed,
            requested,
        } => (StorageClass::Workspace, limit, consumed, requested),
        OutputAdmissionFailure::OutputBytes {
            limit,
            consumed,
            requested,
        } => (StorageClass::Retained, limit, consumed, requested),
    };
    ProjectionRefusal::Retention(Stop::Physical(PhysicalStop::WorkspaceLimit {
        class,
        bound: limit,
        requested: consumed
            .checked_add(requested)
            .map_or(Needed::Unrepresentable, Needed::Exact),
    }))
}

#[implements("FSpec-FR-331-AC-87")]
pub(super) fn text(value: &str, owner: &mut OutputAdmission) -> Result<String, ProjectionRefusal> {
    let capacity = || {
        ProjectionRefusal::Retention(Stop::Physical(PhysicalStop::Capacity {
            requested: Needed::Unrepresentable,
        }))
    };
    owner
        .admit_work(u64::try_from(value.len()).map_err(|_| capacity())?)
        .map_err(retention)?;
    owner
        .admit_output_materialization(value.len())
        .map_err(retention)?;
    let mut copied = String::new();
    copied.try_reserve_exact(value.len()).map_err(|_| {
        ProjectionRefusal::Retention(Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: value.len(),
        }))
    })?;
    copied.push_str(value);
    Ok(copied)
}

#[implements("FSpec-FR-331-AC-87")]
pub(super) fn root(
    value: &AssessedRootDraft,
    owner: &mut OutputAdmission,
) -> Result<AssessedRootDraft, ProjectionRefusal> {
    let observation = value
        .observation
        .as_ref()
        .map(|observation| {
            Ok::<_, ProjectionRefusal>(ObservationIdentity {
                authority: text(&observation.authority, owner)?,
                identity: text(&observation.identity, owner)?,
            })
        })
        .transpose()?;
    let object = value
        .object
        .as_ref()
        .map(|object| {
            // The kernel reference copy shares its identity; it allocates nothing.
            owner.admit_work(1).map_err(retention)?;
            Ok::<_, ProjectionRefusal>(object.clone())
        })
        .transpose()?;
    Ok(AssessedRootDraft {
        observation,
        object,
    })
}
