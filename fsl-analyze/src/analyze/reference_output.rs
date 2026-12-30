// SPDX-License-Identifier: AGPL-3.0-or-later
//! Backend output borrows the actual runtime and original invocation ledger.

use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelSystem;
use fsl_foundation::Setting;
use fsl_replay::{ReferenceCodecError, ReferenceFailure};
use ix_trace_rs::implements;

pub(crate) use crate::engine_kernel::reference_system::{with_system, with_system_context};

pub(crate) fn identity_limits(limits: &super::AnalyzeLimits) -> IdentityLimits {
    IdentityLimits {
        input_bytes: limits
            .engines
            .get(Setting::IdentityInputBytes)
            .unwrap_or_else(|| {
                Setting::IdentityInputBytes
                    .default_bound()
                    .expect("published identity bound")
            }),
    }
}

#[implements("FR-940-AC-61")]
pub(crate) fn hyper(
    record: &fsl_replay::HyperRecord,
    claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
    systems: &[ModelSystem<'_>],
    owner_of: impl Fn(&str, &str) -> Option<usize>,
    exec: &EvalContext<'_>,
) -> Result<Option<fsl_replay::ReferenceOutput>, Box<super::Refusal>> {
    use super::items::BROKEN;
    use fsl_replay::{HyperCounterexampleKind, ReferenceOutputKind};
    let Some(found) = record.counterexample_or_finding() else {
        return Ok(None);
    };
    if systems
        .iter()
        .all(|system| system.input().reference_budget().is_none())
    {
        return Ok(None);
    }
    if systems.is_empty()
        || systems
            .iter()
            .any(|system| system.input().reference_budget().is_none())
    {
        return Err(Box::new(super::Refusal::Failed(BROKEN)));
    }
    let owners = found
        .traces
        .iter()
        .map(|trace| owner_of(&trace.variable, &trace.alias))
        .collect::<Option<Vec<_>>>()
        .ok_or(super::Refusal::Failed(BROKEN))?;
    if owners.iter().any(|owner| *owner >= systems.len()) {
        return Err(Box::new(super::Refusal::Failed(BROKEN)));
    }
    let guard_owner = match &found.kind {
        HyperCounterexampleKind::Undefined(undefined) if undefined.transition.is_some() => {
            let [(variable, alias)] = undefined.variables.as_slice() else {
                return Err(Box::new(super::Refusal::Failed(BROKEN)));
            };
            Some(
                owner_of(variable, alias)
                    .filter(|slot| *slot < systems.len())
                    .ok_or(super::Refusal::Failed(BROKEN))?,
            )
        }
        _ => None,
    };
    let mut wire = fsl_replay::hyper_counterexample_wire(found, claim)
        .map_err(|_| super::Refusal::Failed(BROKEN))?;
    let mut retained = None;
    for (slot, system) in systems.iter().enumerate() {
        let output = with_system(system, exec.bounds(), exec.builder(), |scope| {
            let traces = wire
                .get_mut("traces")
                .and_then(serde_json::Value::as_array_mut)
                .ok_or_else(|| ReferenceCodecError::Refused {
                    reason: ReferenceFailure::MalformedWire,
                    pointer: "/traces".to_owned(),
                })?;
            for (index, trace) in traces.iter_mut().enumerate() {
                if owners.get(index) == Some(&slot) {
                    *trace = scope.convert_output_at(
                        trace,
                        ReferenceOutputKind::HyperTrace,
                        &format!("/traces/{index}"),
                    )?;
                }
            }
            if guard_owner == Some(slot) {
                if let Some(undefined) = wire.get_mut("undefined") {
                    *undefined = scope.convert_output_at(
                        undefined,
                        ReferenceOutputKind::Undefined,
                        "/undefined",
                    )?;
                }
            }
            if slot + 1 == systems.len() {
                // Every typed slot has already used the runtime named by its
                // trace variable. This last phase performs no model lookup.
                scope.retain_completed_output(&wire).map(Some)
            } else {
                Ok(None)
            }
        })
        .map_err(|cause| super::Refusal::ReferenceOutput(Box::new(cause)))?;
        if let Some(Some(output)) = output {
            retained = Some(output);
        }
    }
    Ok(retained)
}

#[implements("FR-940-AC-61", "FR-628-AC-4")]
pub(super) fn graph(
    system: &ModelSystem<'_>,
    mut report: super::EngineReport,
    exec: &EvalContext<'_>,
) -> super::EngineReport {
    let super::EngineReport::StateGraph(graph) = &mut report else {
        return report;
    };
    let instance = graph
        .instance
        .as_ref()
        .map(serde_json::to_value)
        .transpose();
    let instance = match instance {
        Ok(instance) => instance,
        Err(_) => {
            return super::EngineReport::Refused(super::Refusal::Failed(super::items::BROKEN))
        }
    };
    let converted = with_system(system, exec.bounds(), exec.builder(), |scope| {
        use fsl_replay::ReferenceOutputKind;
        graph.backend_instance = instance
            .as_ref()
            .map(|wire| scope.retain_output(wire, ReferenceOutputKind::Instance))
            .transpose()?;
        graph.backend_counterexample = graph
            .counterexample
            .as_ref()
            .map(|wire| scope.retain_output(wire, ReferenceOutputKind::GraphEvidence))
            .transpose()?;
        graph.backend_evidence = graph
            .evidence
            .as_ref()
            .map(|wire| scope.retain_output(wire, ReferenceOutputKind::GraphEvidence))
            .transpose()?;
        Ok(())
    });
    match converted {
        Ok(_) => report,
        Err(cause) => {
            super::EngineReport::Refused(super::Refusal::ReferenceOutput(Box::new(cause)))
        }
    }
}

#[implements("FR-940-AC-61")]
pub(super) fn clause(
    system: &ModelSystem<'_>,
    record: Box<fsl_replay::ModelCheckRecord>,
    over: Option<filament_exact::ObjectReference>,
    non_zeno: Option<fsl_replay::NonZeno>,
    claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
    exec: &EvalContext<'_>,
) -> super::EngineReport {
    let output = match record.counterexample().or_else(|| record.finding()) {
        Some(found) => {
            let wire = match fsl_replay::temporal_wire(found, over.as_ref(), claim) {
                Ok(wire) => wire,
                Err(_) => {
                    return super::EngineReport::Refused(super::Refusal::Failed(
                        super::items::BROKEN,
                    ))
                }
            };
            match with_system(system, exec.bounds(), exec.builder(), |scope| {
                scope.retain_output(&wire, fsl_replay::ReferenceOutputKind::Temporal)
            }) {
                Ok(wire) => wire,
                Err(cause) => {
                    return super::EngineReport::Refused(super::Refusal::ReferenceOutput(Box::new(
                        cause,
                    )))
                }
            }
        }
        None => None,
    };
    super::EngineReport::Clause(record, over, non_zeno, output)
}

#[implements("FR-940-AC-61")]
pub(super) fn refinement(
    systems: &fsl_engine_kernel::model_check::refinement_kernel::subject::RefinementSystems<'_>,
    payload: &fsl_replay::TemporalCounterexample<fsl_replay::ConcreteTransition>,
    mapped: Option<&serde_json::Value>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    exec: &EvalContext<'_>,
) -> Result<Option<fsl_replay::ReferenceOutput>, Box<super::Refusal>> {
    refinement_for_systems(
        &systems.concrete,
        &systems.abstract_system,
        payload,
        mapped,
        Some(claim),
        exec,
    )
}

#[implements("FR-940-AC-61", "FR-277-AC-14")]
pub(super) fn refinement_for_systems<T: fsl_replay::outcome::Spelling>(
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    payload: &fsl_replay::TemporalCounterexample<T>,
    mapped: Option<&serde_json::Value>,
    claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
    exec: &EvalContext<'_>,
) -> Result<Option<fsl_replay::ReferenceOutput>, Box<super::Refusal>> {
    if concrete_system.input().reference_budget().is_none()
        && abstract_system.input().reference_budget().is_none()
    {
        return Ok(None);
    }
    use fsl_replay::ReferenceOutputKind;
    let mut wire = fsl_replay::temporal_wire(payload, None, claim)
        .map_err(|_| super::Refusal::Failed(super::items::BROKEN))?;
    if let (Some(serde_json::Value::Object(mapped)), Some(members)) = (mapped, wire.as_object_mut())
    {
        members.extend(mapped.clone());
    }
    let abstract_guard = wire
        .get("refinement_failure")
        .and_then(|failure| failure.get("transition"))
        .is_some_and(|transition| !transition.is_null());
    let concrete = with_system(concrete_system, exec.bounds(), exec.builder(), |scope| {
        wire = scope.convert_output_at(&wire, ReferenceOutputKind::RefinementTrace, "")?;
        if abstract_guard {
            Ok(None)
        } else {
            scope.retain_completed_output(&wire).map(Some)
        }
    })
    .map_err(|cause| super::Refusal::ReferenceOutput(Box::new(cause)))?;
    let Some(output) = concrete else {
        return Ok(None);
    };
    if !abstract_guard {
        return Ok(output);
    }
    let output = with_system(abstract_system, exec.bounds(), exec.builder(), |scope| {
        if let Some(failure) = wire.get_mut("refinement_failure") {
            *failure = scope.convert_output_at(
                failure,
                ReferenceOutputKind::RefinementFailure,
                "/refinement_failure",
            )?;
        }
        scope.retain_completed_output(&wire)
    })
    .map_err(|cause| super::Refusal::ReferenceOutput(Box::new(cause)))?;
    output.map(Some).ok_or_else(|| {
        Box::new(super::Refusal::ReferenceOutput(Box::new(
            ReferenceCodecError::Refused {
                reason: ReferenceFailure::ForeignCatalog,
                pointer: "/refinement_failure/transition".to_owned(),
            }
            .into(),
        )))
    })
}

/// Keep the native report for audit while its delivery retains the original
/// typed source-use stop. Repeated wrapping preserves the first failure and
/// cannot construct a recursive report chain.
#[implements("FR-531-AC-69")]
pub(crate) fn consuming_use(
    report: super::EngineReport,
    failure: fsl_package::occurrence_source::UseSourceRefusal,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> super::EngineReport {
    if matches!(&report, super::EngineReport::ConsumingUse { .. }) {
        return report;
    }
    super::EngineReport::ConsumingUse {
        original: Box::new(report),
        failure: Box::new(failure),
        claim: claim.clone(),
    }
}
