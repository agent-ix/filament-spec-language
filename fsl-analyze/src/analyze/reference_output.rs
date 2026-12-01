// SPDX-License-Identifier: AGPL-3.0-or-later
//! Backend output borrows the actual runtime and original invocation ledger.

use filament_exact::Cancel;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::ModelSystem;
use fsl_foundation::Setting;
use fsl_replay::{
    NormalizationReferenceBudget, ReferenceCodec, ReferenceCodecError, ReferenceFailure,
    ReferenceOutputError, ReferenceScope,
};
use ix_trace_rs::implements;

#[derive(Default)]
pub(crate) struct StatisticalOutput {
    pub(crate) verdict: Option<fsl_replay::ReferenceOutput>,
    pub(crate) transition: Option<fsl_replay::ReferenceOutput>,
}

pub(super) fn identity_limits(limits: &super::AnalyzeLimits) -> IdentityLimits {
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

/// Direct native engine APIs carry no backend output policy. An analysis
/// operation supplies its original ledger before it creates any runtime.
#[implements("FR-940-AC-61", "FR-277-AC-14")]
pub(crate) fn with_system<T>(
    system: &ModelSystem<'_>,
    cancel: &Cancel,
    action: impl FnOnce(&mut ReferenceScope<'_, '_, '_, '_>) -> Result<T, ReferenceCodecError>,
) -> Result<Option<T>, ReferenceOutputError> {
    let Some((budget, identity)) = system.input().reference_budget() else {
        return Ok(None);
    };
    // Admission is one native phase. Do not hold its lock while a codec or
    // a caller callback is running under the retained normalization owners.
    let catalog = {
        let mut budget = budget.lock().expect("invocation native-join ledger lock");
        let model = system.reference_model();
        match system.input().reference_source_owner() {
            Some(source) => {
                fsl_package::ReferenceCatalog::from_checked_model(source, model, &mut budget)?
            }
            None => {
                let package = system.input().admitted_package().ok_or_else(|| {
                    ReferenceCodecError::Refused {
                        reason: ReferenceFailure::ForeignCatalog,
                        pointer: String::new(),
                    }
                })?;
                fsl_package::ReferenceCatalog::from_admitted_model(package, model, &mut budget)?
            }
        }
    };
    let codec = ReferenceCodec::new(&catalog, system)?;
    let mut budget = NormalizationReferenceBudget::snapshot(&catalog);
    let mut scope = codec.scope(
        &mut budget,
        cancel,
        usize::MAX,
        quire_canonical::Limits::new(identity.input_bytes),
    );
    action(&mut scope)
        .map(Some)
        .map_err(ReferenceOutputError::Codec)
}

#[implements("FR-940-AC-61")]
pub(super) fn hyper(
    record: &fsl_replay::HyperRecord,
    claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
    systems: &[ModelSystem<'_>],
    owner_of: impl Fn(&str, &str) -> Option<usize>,
    cancel: &Cancel,
) -> Result<Option<fsl_replay::ReferenceOutput>, super::Refusal> {
    use super::items::BROKEN;
    use fsl_replay::{HyperCounterexampleKind, ReferenceOutputKind};
    let Some(found) = &record.counterexample else {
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
        return Err(super::Refusal::Failed(BROKEN));
    }
    let owners = found
        .traces
        .iter()
        .map(|trace| owner_of(&trace.variable, &trace.alias))
        .collect::<Option<Vec<_>>>()
        .ok_or(super::Refusal::Failed(BROKEN))?;
    if owners.iter().any(|owner| *owner >= systems.len()) {
        return Err(super::Refusal::Failed(BROKEN));
    }
    let guard_owner = match &found.kind {
        HyperCounterexampleKind::Undefined(undefined) if undefined.transition.is_some() => {
            let [(variable, alias)] = undefined.variables.as_slice() else {
                return Err(super::Refusal::Failed(BROKEN));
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
        let output = with_system(system, cancel, |scope| {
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
    cancel: &Cancel,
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
    let converted = with_system(system, cancel, |scope| {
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

#[implements("FR-940-AC-61", "FR-187-AC-3")]
pub(crate) fn not_markov(
    system: &ModelSystem<'_>,
    cause: Box<fsl_eval::simulation::model::NotMarkov>,
    cancel: &Cancel,
) -> crate::exact_probabilistic::ProductRefusal {
    use crate::exact_probabilistic::ProductRefusal;
    match with_system(system, cancel, |scope| {
        scope.retain_transition(&cause.drawn_transition)
    }) {
        Ok(Some(output)) => ProductRefusal::NotMarkovOutput(cause, output),
        Ok(None) => ProductRefusal::NotMarkov(cause),
        Err(cause) => ProductRefusal::ReferenceOutput(Box::new(cause)),
    }
}

#[implements("FR-940-AC-61")]
pub(super) fn clause(
    system: &ModelSystem<'_>,
    record: Box<fsl_replay::ModelCheckRecord>,
    over: Option<filament_exact::ObjectReference>,
    non_zeno: Option<fsl_replay::NonZeno>,
    claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
    cancel: &Cancel,
) -> super::EngineReport {
    let output = match &record.counterexample {
        Some(found) => {
            let wire = match fsl_replay::temporal_wire(found, over.as_ref(), claim) {
                Ok(wire) => wire,
                Err(_) => {
                    return super::EngineReport::Refused(super::Refusal::Failed(
                        super::items::BROKEN,
                    ))
                }
            };
            match with_system(system, cancel, |scope| {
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
    systems: &fsl_replay::RefinementSystems<'_>,
    payload: &fsl_replay::TemporalCounterexample,
    mapped: Option<&serde_json::Value>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    cancel: &Cancel,
) -> Result<Option<fsl_replay::ReferenceOutput>, super::Refusal> {
    use fsl_replay::ReferenceOutputKind;
    let mut wire = fsl_replay::temporal_wire(payload, None, Some(claim))
        .map_err(|_| super::Refusal::Failed(super::items::BROKEN))?;
    if let (Some(serde_json::Value::Object(mapped)), Some(members)) = (mapped, wire.as_object_mut())
    {
        members.extend(mapped.clone());
    }
    let abstract_guard = wire
        .get("refinement_failure")
        .and_then(|failure| failure.get("transition"))
        .is_some_and(|transition| !transition.is_null());
    let concrete = with_system(&systems.concrete, cancel, |scope| {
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
    let output = with_system(&systems.abstract_system, cancel, |scope| {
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
        super::Refusal::ReferenceOutput(Box::new(
            ReferenceCodecError::Refused {
                reason: ReferenceFailure::ForeignCatalog,
                pointer: "/refinement_failure/transition".to_owned(),
            }
            .into(),
        ))
    })
}
