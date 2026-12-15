// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check the linked domains even for walks skipped by Boolean evaluation.

use filament_exact::Refusal;
use filament_semantic_value::catalog::InternalFault;
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;
use fsl_semantics::model::observation::{AdmittedObservations, Observation};
use ix_trace_rs::implements;
use std::borrow::Borrow;

#[implements("FR-380-AC-7")]
pub(super) fn projected_refusal<O: Borrow<Observation>>(
    projection: &ReaderProtocolProjection,
    observations: &AdmittedObservations<O>,
) -> Result<Option<Refusal>, InternalFault> {
    for (population, maximum) in
        (0..projection.nodes.len()).filter_map(|i| projection.population_bound(i))
    {
        for instant in [&observations.current, &observations.pre, &observations.post]
            .into_iter()
            .flatten()
        {
            if let Some(refusal) = super::super::evaluate::population_bound_refusal(
                &instant.borrow().environment,
                population,
                maximum,
            )? {
                return Ok(Some(refusal));
            }
        }
    }
    Ok(None)
}
