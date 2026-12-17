// SPDX-License-Identifier: AGPL-3.0-or-later
//! Copies introduced by borrowing the original native projection request.

use super::{AssessedRootDraft, ProjectionRefusal};
use filament_exact::ValueFundingError;
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_foundation::budget::OutputAdmission;
use ix_trace_rs::implements;

#[implements("FSpec-FR-331-AC-87")]
pub(super) fn text(value: &str, owner: &mut OutputAdmission) -> Result<String, ProjectionRefusal> {
    owner
        .admit_work(u64::try_from(value.len()).map_err(|_| {
            ProjectionRefusal::Retention(ValueFundingError::Capacity {
                requested: value.len(),
            })
        })?)
        .map_err(|failure| ProjectionRefusal::Retention(ValueFundingError::Policy(failure)))?;
    owner
        .admit_output_materialization(value.len())
        .map_err(|failure| ProjectionRefusal::Retention(ValueFundingError::Policy(failure)))?;
    let mut copied = String::new();
    copied.try_reserve_exact(value.len()).map_err(|_| {
        ProjectionRefusal::Retention(ValueFundingError::Allocation {
            requested: value.len(),
        })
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
            object
                .try_clone_with_funding(&mut |request| owner.admit_value_funding(request))
                .map_err(ProjectionRefusal::Retention)
        })
        .transpose()?;
    Ok(AssessedRootDraft {
        observation,
        object,
    })
}
