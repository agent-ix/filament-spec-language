// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own FR-125 instancing over a claim's object parameters
//! (ADR-023 HS-3), for EN-1 hyper search, hyper routing and EN-5.
//! FR-1051 keeps this derivation the producer's: the product-closure checker
//! re-derives the tuples with its own code (`fsl-replay-certificate-check/src/certificate/product.rs`).

use fsl_eval::hyper::ParameterBinding;
use fsl_eval::simulation::model::{ModelSystem, NoClaimInstances};
use ix_trace_rs::implements;

/// One object parameter of a hyper clause with the system of its alias.
pub struct ParameterRequest<'a, 'm> {
    /// The parameter's name.
    pub name: &'a str,
    /// The parameter's object type.
    pub object: &'a filament_exact::EffectiveId,
    /// The model system of the parameter's alias.
    pub system: &'a ModelSystem<'m>,
}

/// FR-125 "Instancing" over a clause's object parameters (ADR-023 HS-3): the
/// product of the parameters' admitted instances, the first parameter
/// varying slowest, or the first outcome of [`parameter_instances`].
///
/// # Errors
///
/// [`NoClaimInstances`] naming that outcome.
#[implements("FR-125-AC-21", "FR-125-AC-22")]
pub fn claim_instance_tuples(
    subjects: &[&ModelSystem<'_>],
    parameters: &[ParameterRequest<'_, '_>],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<Vec<ParameterBinding>>, NoClaimInstances> {
    Ok(fsl_eval::hyper::cartesian(&parameter_instances(
        subjects, parameters, bounds, storage,
    )?))
}

/// FR-125 "Instancing" over a claim's object parameters: each parameter's
/// admitted instances, or the first outcome in FR-125's order across all
/// parameters. A required bound of any parameter comes first, then a subject
/// with no initial state, then a conflicting identity, then no instance when
/// any parameter has none. The producer's one ordering, for hyper clauses
/// and for a probabilistic claim's `over` and `on each` types.
///
/// # Errors
///
/// [`NoClaimInstances`] naming the first outcome in that order.
#[implements("FR-125-AC-13", "FR-125-AC-21", "FR-125-AC-22")]
///
/// A stop of the caller's bounds is carried as
/// [`NoClaimInstances::NotSimulated`] holding `NotSimulated::Stopped`.
pub fn parameter_instances(
    subjects: &[&ModelSystem<'_>],
    parameters: &[ParameterRequest<'_, '_>],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<Vec<ParameterBinding>>, NoClaimInstances> {
    let stopped = |stop: filament_exact::Stop| {
        NoClaimInstances::NotSimulated(fsl_eval::simulation::NotSimulated::from(stop))
    };
    for parameter in parameters {
        parameter
            .system
            .check_parameter_bound(parameter.object, bounds, storage)
            .map_err(NoClaimInstances::NotSimulated)?;
    }
    if subjects.iter().any(|subject| !subject.has_initial_state()) {
        return Err(NoClaimInstances::NoInitialState);
    }
    for parameter in parameters {
        if let Some(conflict) = parameter
            .system
            .identity_conflict(parameter.object, bounds, storage)
            .map_err(stopped)?
        {
            return Err(NoClaimInstances::NotSimulated(
                fsl_eval::simulation::NotSimulated::ConflictingIdentity(Box::new(conflict)),
            ));
        }
    }
    let mut lists = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let list = parameter
            .system
            .instances(
                &filament_exact::ValueType::Reference(parameter.object.clone()),
                bounds,
                storage,
            )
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
    Ok(lists)
}
