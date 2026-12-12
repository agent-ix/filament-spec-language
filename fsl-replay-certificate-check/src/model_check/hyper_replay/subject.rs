// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked claim bindings for independent hyper counterexample reading.

use std::borrow::Cow;

use filament_checked::model::hyper::CheckedHyperClause;
use filament_exact::ValueType;
use fsl_eval::hyper::ParameterBinding;
use fsl_eval::simulation::model::ModelSystem;
use ix_trace_rs::implements;

use crate::certificate::subject::{CheckedProductSubject, SubjectPackage};
use crate::execute::refusal::ReplayRefusal;

use super::{shape_error, HyperReplay};

use fsl_replay_base::model_check::hyper_replay::subject::vocabulary;
pub use vocabulary::HyperReplayRequest;

use crate::certificate::product::admission::{hyper_clause, relation_descriptor};

/// Own all derived readers for the duration of one checker operation.
#[implements("FR-1051-AC-4", "FR-183-AC-13")]
pub(super) fn with_replay<T>(
    request: &HyperReplayRequest<'_, '_>,
    read: impl FnOnce(&HyperReplay<'_, '_>) -> Result<T, ReplayRefusal>,
) -> Result<T, ReplayRefusal> {
    with_subjects(&request.subject, |clause, owned| {
        read_instance(request, clause, owned, read)
    })
}


/// Reconstruct the authored clause and its alias systems before instance admission.
#[implements("FR-1051-AC-4")]
pub(crate) fn with_subjects<T>(
    request: &CheckedProductSubject<'_>,
    read: impl FnOnce(&CheckedHyperClause, &[ModelSystem<'_>]) -> Result<T, ReplayRefusal>,
) -> Result<T, ReplayRefusal> {
    let clause = hyper_clause(request)?;
    let evaluator_clause = &*clause;
    let owned = request
        .subjects
        .iter()
        .zip(clause.identity().aliases())
        .map(|(subject, alias)| {
            let simulation = crate::certificate::subject::subject_simulation(subject);
            let system = match evaluator_clause.package_subject_models() {
                Some(models) => ModelSystem::for_hyper_alias_with_package_models(
                    simulation,
                    evaluator_clause,
                    alias.as_str(),
                    models,
                ),
                None => ModelSystem::for_hyper_alias(simulation, evaluator_clause, alias.as_str()),
            }?;
            Ok(system.with_proof_bounds(&subject.proof_bounds))
        })
        .collect::<Result<Vec<_>, _>>()
        .map_err(ReplayRefusal::Admission)?;
    read(&clause, &owned)
}

#[implements("FR-1051-AC-4", "FR-183-AC-13")]
fn read_instance<T>(
    request: &HyperReplayRequest<'_, '_>,
    clause: &CheckedHyperClause,
    owned: &[ModelSystem<'_>],
    read: impl FnOnce(&HyperReplay<'_, '_>) -> Result<T, ReplayRefusal>,
) -> Result<T, ReplayRefusal> {
    let named = &request.instance;
    let evaluator_clause = clause;
    let slot = |alias: &str| {
        clause
            .identity()
            .aliases()
            .iter()
            .position(|known| known.as_str() == alias)
            .ok_or_else(|| shape_error("checked hyper alias is absent"))
    };
    let systems = clause
        .quantifiers()
        .iter()
        .map(|quantifier| Ok(&owned[slot(quantifier.model_alias())?]))
        .collect::<Result<Vec<_>, ReplayRefusal>>()?;
    if named.len() != clause.parameters().len() {
        return Err(shape_error(
            "instance differs from checked hyper parameters",
        ));
    }
    let parameters = clause
        .parameters()
        .iter()
        .map(|parameter| {
            Ok((
                parameter.name(),
                parameter.object(),
                &owned[slot(parameter.alias())?],
            ))
        })
        .collect::<Result<Vec<_>, ReplayRefusal>>()?;
    // Admission precedence applies across all parameters before any key is selected.
    for (_, object, system) in &parameters {
        system.check_parameter_bound(object).map_err(|refusal| {
            super::refused(super::ModelTraceRefusal::NotSimulated(Box::new(refusal)))
        })?;
    }
    if owned.iter().any(|system| !system.has_initial_state()) {
        return Err(super::refused(super::ModelTraceRefusal::OverBinding));
    }
    for (_, object, system) in &parameters {
        if let Some(conflict) = system.identity_conflict(object) {
            return Err(super::refused(super::ModelTraceRefusal::NotSimulated(
                Box::new(fsl_eval::simulation::NotSimulated::ConflictingIdentity(
                    Box::new(conflict),
                )),
            )));
        }
    }
    let populations = parameters
        .iter()
        .map(|(_, object, system)| {
            system
                .instances(&ValueType::Reference((*object).clone()))
                .map_err(|refusal| {
                    super::refused(super::ModelTraceRefusal::NotSimulated(Box::new(refusal)))
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
    if populations.iter().any(Vec::is_empty) {
        return Err(super::refused(super::ModelTraceRefusal::OverBinding));
    }
    let instance = parameters
        .iter()
        .zip(populations)
        .zip(named)
        .map(|(((parameter, _, _), population), (name, key))| {
            if *parameter != name {
                return Err(shape_error(
                    "instance parameter differs from checked declaration order",
                ));
            }
            let instance = population
                .into_iter()
                .find(|instance| &instance.key == key)
                .ok_or_else(|| {
                    shape_error("binds a parameter to a key that is not one of its instances")
                })?;
            Ok(ParameterBinding {
                parameter: name.clone(),
                instance,
            })
        })
        .collect::<Result<Vec<_>, ReplayRefusal>>()?;
    let input = crate::certificate::subject::subject_simulation(&request.subject.subjects[0]).input;
    let package = request.subject.subjects[0].package;
    let letters = super::letters::ReplayLetters::new(
        &package,
        input.evaluator,
        evaluator_clause,
        systems.clone(),
        request.cancel,
    )
    .map_err(|_| shape_error("checked hyper atom bindings do not admit"))?;
    let matcher = super::matcher::MatchReader::new(&package, evaluator_clause, request.cancel);
    read(&HyperReplay {
        clause: clause,
        evaluator_clause: evaluator_clause.clone(),
        systems,
        instance: &instance,
        letters: &letters,
        matcher: &matcher,
        meter: request.meter,
        max_witness_set: request.max_witness_set,
        identity: request.identity,
        max_states: request.max_states,
        cancel: request.cancel,
    })
}


/// Build the execution descriptor and systems from the checked HP-1 occurrence.
#[implements("FR-1051-AC-4", "FR-179-AC-2")]
pub(super) fn with_relation<T>(
    request: &HyperReplayRequest<'_, '_>,
    read: impl FnOnce(&super::ModelRelationReplayInput<'_, '_>) -> Result<T, ReplayRefusal>,
) -> Result<T, ReplayRefusal> {
    if !request.instance.is_empty() {
        return Err(shape_error(
            "a checked relation has no hyper parameter instance",
        ));
    }
    let relation = relation_descriptor(&request.subject)?;
    let first = &request.subject.subjects[0];
    let owned = request
        .subject
        .subjects
        .iter()
        .zip(relation.aliases())
        .map(|(subject, alias)| {
            let identity = relation
                .model_package_identity(alias)
                .ok_or_else(|| shape_error("checked relation alias has no model identity"))?;
            ModelSystem::for_model_identity(
                crate::certificate::subject::subject_simulation(subject),
                identity,
            )
            .map(|system| system.with_proof_bounds(&subject.proof_bounds))
            .map_err(ReplayRefusal::Admission)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let systems = relation
        .execution_aliases()
        .iter()
        .map(|alias| {
            let index = relation
                .aliases()
                .iter()
                .position(|known| known == alias)
                .ok_or_else(|| shape_error("checked execution alias has no subject"))?;
            Ok(&owned[index])
        })
        .collect::<Result<Vec<_>, ReplayRefusal>>()?;
    let input = crate::certificate::subject::subject_simulation(first).input;
    read(&super::ModelRelationReplayInput {
        relation: &relation,
        evaluator: input.evaluator,
        systems,
        meter: request.meter,
        cancel: request.cancel,
    })
}
