// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked claim bindings for independent hyper counterexample reading.

use filament_checked::model::hyper::CheckedHyperClause;
use filament_exact::ValueType;
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::ParameterBinding;
use fsl_eval::simulation::model::ModelSystem;
use ix_trace_rs::implements;

use crate::certificate::subject::CheckedProductSubject;
use crate::execute::refusal::ReplayRefusal;
use crate::model_check::replay::stop_refusal;

use super::{shape_error, HyperReplay};

use fsl_replay_base::model_check::hyper_replay::subject::vocabulary;
pub use vocabulary::HyperReplayRequest;

use crate::certificate::product::admission::{hyper_clause, relation_descriptor};

/// Own all derived readers for the duration of one checker operation.
#[implements("FR-1051-AC-4", "FR-183-AC-13")]
pub(super) fn with_replay<T>(
    request: &HyperReplayRequest<'_, '_>,
    ctx: &mut EvalContext<'_>,
    read: impl FnOnce(&HyperReplay<'_, '_>, &mut EvalContext<'_>) -> Result<T, ReplayRefusal>,
) -> Result<T, ReplayRefusal> {
    with_subjects(&request.subject, ctx, |clause, owned, ctx| {
        read_instance(request, clause, owned, ctx, read)
    })
}

/// Reconstruct the authored clause and its alias systems before instance admission.
#[implements("FR-1051-AC-4")]
pub(crate) fn with_subjects<T>(
    request: &CheckedProductSubject<'_>,
    ctx: &mut EvalContext<'_>,
    read: impl FnOnce(
        &CheckedHyperClause,
        &[ModelSystem<'_>],
        &mut EvalContext<'_>,
    ) -> Result<T, ReplayRefusal>,
) -> Result<T, ReplayRefusal> {
    let clause = hyper_clause(request, ctx)?;
    let evaluator_clause: &CheckedHyperClause = &clause;
    let mut owned = Vec::new();
    owned
        .try_reserve_exact(request.subjects.len())
        .map_err(|_| super::fault("hyper-alias-systems-reserve"))?;
    for (subject, alias) in request
        .subjects
        .iter()
        .zip(evaluator_clause.identity().aliases())
    {
        let simulation = crate::certificate::subject::subject_simulation(subject);
        let system = match evaluator_clause.package_subject_models() {
            Some(models) => ModelSystem::for_hyper_alias_with_package_models(
                simulation,
                evaluator_clause,
                alias.as_str(),
                models,
                ctx,
            ),
            None => ModelSystem::for_hyper_alias(simulation, evaluator_clause, alias.as_str(), ctx),
        }
        .map_err(ReplayRefusal::Admission)?
        .with_proof_bounds(&subject.proof_bounds, ctx.bounds(), ctx.builder())
        .map_err(|stop| stop_refusal(ctx, stop))?;
        owned.push(system);
    }
    read(evaluator_clause, &owned, ctx)
}

#[implements("FR-1051-AC-4", "FR-183-AC-13")]
fn read_instance<T>(
    request: &HyperReplayRequest<'_, '_>,
    clause: &CheckedHyperClause,
    owned: &[ModelSystem<'_>],
    ctx: &mut EvalContext<'_>,
    read: impl FnOnce(&HyperReplay<'_, '_>, &mut EvalContext<'_>) -> Result<T, ReplayRefusal>,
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
    let not_simulated =
        |refusal| super::refused(super::ModelTraceRefusal::NotSimulated(Box::new(refusal)));
    // Admission precedence applies across all parameters before any key is selected.
    for (_, object, system) in &parameters {
        system
            .check_parameter_bound(object, ctx.bounds(), ctx.builder())
            .map_err(not_simulated)?;
    }
    if owned.iter().any(|system| !system.has_initial_state()) {
        return Err(super::refused(super::ModelTraceRefusal::OverBinding));
    }
    for (_, object, system) in &parameters {
        let conflict = system
            .identity_conflict(object, ctx.bounds(), ctx.builder())
            .map_err(|stop| stop_refusal(ctx, stop))?;
        if let Some(conflict) = conflict {
            return Err(not_simulated(
                fsl_eval::simulation::NotSimulated::ConflictingIdentity(Box::new(conflict)),
            ));
        }
    }
    let mut populations = Vec::new();
    populations
        .try_reserve_exact(parameters.len())
        .map_err(|_| super::fault("hyper-populations-reserve"))?;
    for (_, object, system) in &parameters {
        let over = ValueType::Reference((*object).clone());
        populations.push(
            system
                .instances(&over, ctx.bounds(), ctx.builder())
                .map_err(not_simulated)?,
        );
    }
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
        ctx,
    )
    .map_err(|refusal| match refusal {
        super::letters::LettersRefusal::Stopped(stop) => match ctx.portable_stop(stop, None) {
            Ok(record) => ReplayRefusal::Stopped(record),
            Err(_) => shape_error("checked hyper atom bindings do not admit"),
        },
        _ => shape_error("checked hyper atom bindings do not admit"),
    })?;
    let matcher = super::matcher::MatchReader::new(&package, evaluator_clause);
    read(
        &HyperReplay {
            clause,
            evaluator_clause,
            systems,
            instance: &instance,
            letters: &letters,
            matcher: &matcher,
            max_witness_set: request.max_witness_set,
            identity: request.identity,
            max_states: request.max_states,
        },
        ctx,
    )
}

/// Build the execution descriptor and systems from the checked HP-1 occurrence.
#[implements("FR-1051-AC-4", "FR-179-AC-2")]
pub(super) fn with_relation<T>(
    request: &HyperReplayRequest<'_, '_>,
    ctx: &mut EvalContext<'_>,
    read: impl FnOnce(
        &super::ModelRelationReplayInput<'_, '_>,
        &mut EvalContext<'_>,
    ) -> Result<T, ReplayRefusal>,
) -> Result<T, ReplayRefusal> {
    if !request.instance.is_empty() {
        return Err(shape_error(
            "a checked relation has no hyper parameter instance",
        ));
    }
    let relation = relation_descriptor(&request.subject, ctx)?;
    let first = &request.subject.subjects[0];
    let mut owned = Vec::new();
    owned
        .try_reserve_exact(request.subject.subjects.len())
        .map_err(|_| super::fault("relation-systems-reserve"))?;
    for (subject, alias) in request.subject.subjects.iter().zip(relation.aliases()) {
        let identity = relation
            .model_package_identity(alias)
            .ok_or_else(|| shape_error("checked relation alias has no model identity"))?;
        let system = ModelSystem::for_model_identity(
            crate::certificate::subject::subject_simulation(subject),
            identity,
            ctx,
        )
        .map_err(ReplayRefusal::Admission)?
        .with_proof_bounds(&subject.proof_bounds, ctx.bounds(), ctx.builder())
        .map_err(|stop| stop_refusal(ctx, stop))?;
        owned.push(system);
    }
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
    read(
        &super::ModelRelationReplayInput {
            relation: &relation,
            evaluator: input.evaluator,
            systems,
        },
        ctx,
    )
}
