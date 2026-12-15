// SPDX-License-Identifier: AGPL-3.0-or-later
//! Preflight the bounded populations even for walks skipped by Boolean evaluation.

use filament_checked::key::DeclarationKey;
use filament_checked::node::AuthoredBound;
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
    first_refusal(
        (0..projection.nodes.len()).filter_map(|i| projection.population_bound(i)),
        observations,
    )
}

#[implements("FR-380-AC-7")]
pub(super) fn authored_refusal<O: Borrow<Observation>>(
    bounds: &[AuthoredBound],
    observations: &AdmittedObservations<O>,
) -> Result<Option<Refusal>, InternalFault> {
    first_refusal(
        bounds
            .iter()
            .map(|bound| (&bound.population, bound.maximum)),
        observations,
    )
}

// Take the least refusing declaration in one pass. The counts are immutable
// observations. This needs no sort buffer or mutation of export's clause order,
// and later links to a refusing population cannot displace its first instant.
#[implements("FR-380-AC-7")]
fn first_refusal<'a, O: Borrow<Observation>>(
    bounds: impl Iterator<Item = (&'a DeclarationKey, u64)>,
    observations: &AdmittedObservations<O>,
) -> Result<Option<Refusal>, InternalFault> {
    let mut first: Option<(&DeclarationKey, Refusal)> = None;
    for (population, maximum) in bounds {
        if first.as_ref().is_some_and(|(key, _)| *key <= population) {
            continue;
        }
        for instant in [&observations.current, &observations.pre, &observations.post]
            .into_iter()
            .flatten()
        {
            if let Some(refusal) = super::evaluate::population_bound_refusal(
                &instant.borrow().environment,
                population,
                maximum,
            )? {
                first = Some((population, refusal));
                break;
            }
        }
    }
    Ok(first.map(|(_, refusal)| refusal))
}
