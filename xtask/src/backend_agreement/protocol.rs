// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-448: the gate's independent replay of a protocol refutation.

use super::{model::from_refusal, CandidateRecord, Item, Recheck};
use filament_exact::{Bounds, Cancel};
use fsl_analyze::analyze::TemporalItem;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem,
};
use fsl_eval::simulation::protocol::ResolvedMemory;
use fsl_foundation::diagnostic::Code;
use fsl_replay::outcome::ProtocolWire;
use fsl_replay::{
    read_protocol_counterexample, replay_protocol_wire, CheckedItemSource, CounterexampleKind,
    ModelTraceObservation, ModelTraceSubject, ProtocolTraceSubject, ReplayRefusal,
    TemporalCounterexample,
};
use fsl_route::request::ItemKind;
use ix_trace_rs::implements;

fn refused(code: &str, cause: &str) -> Recheck {
    Recheck::Refused {
        code: code.to_owned(),
        cause: cause.to_owned(),
    }
}

fn over_instance(
    binding: &fsl_analyze::analyze::SubjectBinding<'_>,
    over: &(String, String),
) -> Option<ModelInstance> {
    let (population, key) = over;
    let declaration = binding
        .universes
        .iter()
        .find(|universe| universe.population.node == *population)
        .map(|universe| universe.population.clone())?;
    Some(ModelInstance {
        population: declaration,
        key: key.clone(),
    })
}

/// Independently replay a protocol counterexample against the checked source
/// and protocol subject selected by the gate (FR-448-AC-4, FR-448-AC-9).
#[implements("FR-448-AC-4", "FR-448-AC-9", "FR-217-AC-11")]
pub(super) fn recheck_protocol(
    item: &Item<'_>,
    form: &TemporalItem,
    record: &CandidateRecord,
) -> Recheck {
    let Some(counterexample) = record
        .record
        .as_ref()
        .and_then(|record| record.get("counterexample"))
    else {
        return Recheck::Inconclusive;
    };
    let Some(protocol_binding) = form.protocol.as_ref() else {
        return refused("evaluator_unsupported", "protocol-subject-not-selected");
    };
    // The public replay entry currently resolves authored protocol clauses.
    // Derived freedom and loop items need the analyze crate's NoLetters arm.
    if form.item_kind != ItemKind::Formula {
        return refused("evaluator_unsupported", "derived-protocol-item");
    }
    let package = item.checked.package();
    let key = &item.claim.item.claim;
    let Some(_clause) = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.identity() == key.node() && node.claim() == key.origin())
    else {
        return refused("evaluator_unsupported", "clause-not-selectable");
    };
    let binding = match item.claim.subject.binding_with_source_packages(
        item.packages,
        item.documents,
        package.checker_record().source_packages(),
    ) {
        Ok(binding) => binding,
        Err(_) => return refused("evaluator_unsupported", "ambiguous-source-population"),
    };
    let subject = ModelTraceSubject {
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        expansion: ExpansionLimits {
            max_candidates: form.max_candidates,
        },
        timed: None,
        stutter_closure: false,
    };
    let limits = item.limits;
    let bounds = Bounds::new(limits.value, Cancel::new());
    let mut context = super::driver::agreement_context(&bounds, limits);
    let simulation = ModelSimulationRequest {
        input: ModelCheckInput::source(package),
        packages: item.packages,
        snapshots: item.documents,
        initial: subject.initial.clone(),
        universes: subject.universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: limits.spine.model,
            observation: limits.observation,
            expansion: subject.expansion,
            emit: limits.spine.package.emit(),
        },
    };
    let _system = match ModelSystem::new(simulation.clone(), &mut context) {
        Ok(system) => system,
        Err(failure) => return from_refusal(&ReplayRefusal::Admission(failure)),
    };
    let wire = match read_protocol_counterexample(counterexample) {
        Ok(wire) => wire,
        Err(fsl_replay::outcome::TemporalCounterexampleReadRefusal::Stopped(stop)) => {
            return super::driver::recheck_kernel_stop(stop);
        }
        Err(_) => return Recheck::Inconclusive,
    };
    let Some(over_binding) = protocol_binding.over.as_ref() else {
        return refused("evaluator_unsupported", "protocol-over-not-bound");
    };
    let Some(protocol) = package.checked().protocol(&protocol_binding.protocol) else {
        return refused("evaluator_unsupported", "protocol-not-selectable");
    };
    let memory = match ResolvedMemory::resolve(protocol, &protocol_binding.memory) {
        Ok(memory) => memory,
        Err(_) => return refused("evaluator_unsupported", "protocol-memory-not-resolved"),
    };
    let Some(over) = over_instance(&binding, over_binding) else {
        return refused("evaluator_unsupported", "protocol-over-not-in-subject");
    };
    let over_reference = match fsl_eval::simulation::protocol::over_reference(
        simulation.clone(),
        &protocol_binding.protocol,
        &over,
        &mut context,
    ) {
        Ok(Some(reference)) => reference,
        Ok(None) => {
            return refused(
                "evaluator_unsupported",
                "protocol-over-reference-not-resolved",
            )
        }
        Err(stop) => return from_refusal(&ReplayRefusal::NativeExpansion(stop)),
    };
    let expected_wire = ProtocolWire {
        protocol: protocol_binding.protocol.clone(),
        over: over_reference,
        roles: protocol_binding
            .roles
            .iter()
            .map(|role| (role.role.clone(), role.model.clone()))
            .collect(),
        capacities: protocol_binding
            .capacities
            .iter()
            .map(|capacity| (capacity.name.clone(), capacity.value))
            .collect(),
        max_live_instances: form.max_live_instances,
    };
    let mut expected_roles = expected_wire.roles.clone();
    expected_roles.sort_unstable();
    let mut actual_roles = wire.subject().roles.clone();
    actual_roles.sort_unstable();
    let mut expected_capacities = expected_wire.capacities.clone();
    expected_capacities.sort_unstable();
    let mut actual_capacities = wire.subject().capacities.clone();
    actual_capacities.sort_unstable();
    if wire.subject().protocol != protocol_binding.protocol
        || actual_roles != expected_roles
        || actual_capacities != expected_capacities
        || wire.subject().max_live_instances != form.max_live_instances
    {
        return Recheck::Inconclusive;
    }
    // Use the authoritative protocol writer for the typed `over` reference;
    // do not recreate its FR-181 identity encoding in the gate.
    let expected_document = match fsl_replay::protocol_temporal_wire(
        &TemporalCounterexample {
            initial_state: 0,
            prefix: Vec::new(),
            over_binding: None,
            fairness: Vec::new(),
            kind: CounterexampleKind::Formula,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        },
        &expected_wire,
        Some(key),
    ) {
        Ok(document) => document,
        Err(fsl_replay::outcome::CounterexampleWireError::Stopped(stop)) => {
            return super::driver::recheck_kernel_stop(stop);
        }
        Err(_) => {
            return Recheck::Fault {
                detail: "protocol-subject-wire".to_owned(),
            }
        }
    };
    if wire.document().get("subject") != expected_document.get("subject") {
        return Recheck::Inconclusive;
    }
    let trace_subject = ProtocolTraceSubject {
        model: subject,
        protocol: protocol_binding.protocol.clone(),
        over,
        roles: protocol_binding.roles.clone(),
        capacities: protocol_binding.capacities.clone(),
        memory,
        max_store_buffer: form.max_store_buffer,
        max_messages: form.max_messages,
        max_live_instances: form.max_live_instances,
    };
    let source = CheckedItemSource {
        package,
        packages: item.packages,
        snapshots: item.documents,
        limits,
    };
    // A consuming-use failure of the replay arrives as
    // `ReplayRefusal::ConsumingUse` and is recorded by `from_refusal` under
    // the failure's own catalog code and cause, not as the former
    // `consuming-use-source-projection` refusal.
    let replayed = replay_protocol_wire(&source, &trace_subject, &wire, key, &mut context);
    match replayed {
        Ok(result) => match result.into_observations().0 {
            ModelTraceObservation::Reproduced { .. } => Recheck::ReproducedWithEvaluatedWitness,
            ModelTraceObservation::Inconclusive(_) => Recheck::Inconclusive,
            ModelTraceObservation::FamilyIncomplete(incomplete) => Recheck::Refused {
                code: incomplete.code,
                cause: incomplete.cause,
            },
            ModelTraceObservation::FamilyIncompleteShared(incomplete) => {
                refused(&incomplete.code, &incomplete.cause)
            }
            ModelTraceObservation::Stopped { reached, .. } => Recheck::Refused {
                code: "resource_exhausted".to_owned(),
                cause: reached.limit.setting().to_owned(),
            },
        },
        Err(refusal)
            if refusal.code() == Code::InvalidRuntimeInput
                || refusal.cause() == Some("content-mismatch") =>
        {
            Recheck::Inconclusive
        }
        Err(refusal) => from_refusal(&refusal),
    }
}
