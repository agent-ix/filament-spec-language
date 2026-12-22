// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-448: the gate's independent replay of a model refutation.
//!
//! The arm is chosen from the gate's own resolved item (`is_model_formula`),
//! never from the counterexample a backend wrote. The counterexample is read
//! with `fsl-replay`'s FR-364 reader and replayed over the gate's own checked
//! package, subject and limits through `replay_model_wire`; nothing a backend
//! supplied identifies the claim or the subject.

use filament_exact::{Bounds, Cancel};
use fsl_analyze::analyze::TemporalItem;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem,
};
use fsl_replay::{
    read_model_counterexample_wire, replay_model_wire, CheckedItemSource, DisagreementCause,
    ModelTraceObservation, ModelTraceSubject, OperationIdentities, ReplayRefusal,
};
use fsl_route::request::ItemKind;
use ix_trace_rs::implements;
use serde_json::Value;

use super::{CandidateRecord, Item, Recheck};

/// Whether `form` selects an authored model formula clause, the one item kind
/// this arm replays: protocol subjects, derived items and refinements have
/// their own arms.
pub(super) fn is_model_formula(form: &TemporalItem) -> bool {
    form.item_kind == ItemKind::Formula
        && form.protocol.is_none()
        && form.abstract_subject.is_none()
}

fn refused(code: &str, cause: &str) -> Recheck {
    Recheck::Refused {
        code: code.to_owned(),
        cause: cause.to_owned(),
    }
}

/// A replay refusal as the gate records it: a fault is a fault, every other
/// refusal keeps its catalog code and typed cause.
pub(super) fn from_refusal(refusal: &ReplayRefusal) -> Recheck {
    match refusal {
        ReplayRefusal::Stopped(stop) => super::driver::recheck_stop_record(stop),
        ReplayRefusal::ValueMaterialization(stop) => {
            super::driver::recheck_kernel_stop(stop.clone())
        }
        ReplayRefusal::NativeExpansion(fsl_eval::simulation::ExpansionFailure {
            kernel: Some(stop),
            ..
        }) => super::driver::recheck_kernel_stop(stop.as_ref().clone()),
        ReplayRefusal::Fault(fault) => Recheck::Fault {
            detail: format!("{fault:?}"),
        },
        other => Recheck::Refused {
            code: other.code().as_str().to_owned(),
            cause: other.cause().unwrap_or("replay-refused").to_owned(),
        },
    }
}

/// Whether the document spells a delay: a timed counterexample replays over a
/// timed subject, which this arm does not build.
fn spells_delay(document: &Value) -> bool {
    document.get("final_delay").is_some()
        || ["prefix", "loop"].iter().any(|member| {
            document
                .get(*member)
                .and_then(Value::as_array)
                .is_some_and(|steps| steps.iter().any(|step| step.get("delay").is_some()))
        })
}

/// Re-check a reported model refutation (FR-448-AC-4, FR-448-AC-9).
///
/// Replay reproducing the violation is `ReproducedWithEvaluatedWitness`. A
/// counterexample the reader refuses, or a replay that completes without
/// reproducing it, is `Inconclusive`. A non-fault replay refusal keeps its
/// code and cause; a fault stays a fault.
#[implements("FR-448-AC-4", "FR-448-AC-9")]
pub(super) fn recheck_model(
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
    let package = item.checked.package();
    let key = &item.claim.item.claim;
    let Some(_node) = package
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
        stutter_closure: form.stutter_closure == Some(true),
    };
    let limits = item.limits;
    let bounds = Bounds::new(limits.value, Cancel::new());
    let mut context = super::driver::agreement_context(&bounds, limits);
    let system = match ModelSystem::new(
        ModelSimulationRequest {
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
        },
        &mut context,
    ) {
        Ok(system) => system,
        Err(failure) => return from_refusal(&ReplayRefusal::Admission(failure)),
    };
    let operations = OperationIdentities::from_identity_texts(system.operation_identity_texts());
    let wire = match read_model_counterexample_wire(counterexample, &operations) {
        Ok(wire) => wire,
        Err(fsl_replay::outcome::TemporalCounterexampleReadRefusal::Stopped(stop)) => {
            return super::driver::recheck_kernel_stop(stop);
        }
        Err(_) => return Recheck::Inconclusive,
    };
    if spells_delay(counterexample) {
        return refused("evaluator_unsupported", "timed-model-replay");
    }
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
    let replayed = replay_model_wire(&source, &subject, &wire, key, &mut context);
    match replayed {
        Ok(result) => match result.into_observations().0 {
            ModelTraceObservation::Reproduced { .. } => Recheck::ReproducedWithEvaluatedWitness,
            // An expansion that stopped while replaying completed no value:
            // a limit, not a disagreement with the backend.
            ModelTraceObservation::Inconclusive(DisagreementCause::NoValue { .. }) => {
                Recheck::Refused {
                    code: "resource_exhausted".to_owned(),
                    cause: "replay-expansion-stopped".to_owned(),
                }
            }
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
        Err(refusal) => from_refusal(&refusal),
    }
}
