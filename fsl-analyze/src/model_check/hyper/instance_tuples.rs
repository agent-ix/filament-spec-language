// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own FR-125 instance tuples of a hyper clause's object
//! parameters (ADR-023 HS-3), for EN-1 hyper search and hyper routing.
//! FR-1051 keeps this derivation the producer's: the product-closure checker
//! re-derives the tuples with its own code (`fsl_replay::certificate::product`).

use fsl_eval::hyper::ParameterBinding;
use fsl_eval::simulation::model::{ModelSystem, NoClaimInstances};
use ix_trace_rs::implements;

/// One object parameter of a hyper clause with the system of its alias.
pub(crate) struct ParameterRequest<'a, 'm> {
    /// The parameter's name.
    pub(crate) name: &'a str,
    /// The parameter's object type.
    pub(crate) object: &'a filament_exact::EffectiveId,
    /// The model system of the parameter's alias.
    pub(crate) system: &'a ModelSystem<'m>,
}

/// FR-125 "Instancing" over a clause's object parameters (ADR-023 HS-3): the
/// product of the parameters' admitted instances, the first parameter
/// varying slowest, or the first outcome in FR-125's order across all
/// parameters. A required bound of any parameter comes first, then a subject
/// with no initial state, then a conflicting identity, then no instance when
/// any parameter has none.
///
/// # Errors
///
/// [`NoClaimInstances`] naming the first outcome in that order.
#[implements("FR-125-AC-13", "FR-125-AC-21", "FR-125-AC-22")]
pub(crate) fn claim_instance_tuples(
    subjects: &[&ModelSystem<'_>],
    parameters: &[ParameterRequest<'_, '_>],
) -> Result<Vec<Vec<ParameterBinding>>, NoClaimInstances> {
    for parameter in parameters {
        parameter
            .system
            .check_parameter_bound(parameter.object)
            .map_err(NoClaimInstances::NotSimulated)?;
    }
    if subjects.iter().any(|subject| !subject.has_initial_state()) {
        return Err(NoClaimInstances::NoInitialState);
    }
    if let Some(conflict) = parameters
        .iter()
        .find_map(|parameter| parameter.system.identity_conflict(parameter.object))
    {
        return Err(NoClaimInstances::NotSimulated(
            fsl_eval::simulation::NotSimulated::ConflictingIdentity(Box::new(conflict)),
        ));
    }
    let mut lists = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let list = parameter
            .system
            .instances(&filament_exact::ValueType::Reference(
                parameter.object.clone(),
            ))
            .map_err(NoClaimInstances::NotSimulated)?
            .into_iter()
            .map(|instance| ParameterBinding {
                parameter: parameter.name.to_owned(),
                instance,
            })
            .collect::<Vec<_>>();
        if list.is_empty() {
            return Err(NoClaimInstances::NoInstance);
        }
        lists.push(list);
    }
    Ok(fsl_eval::hyper::cartesian(&lists))
}
