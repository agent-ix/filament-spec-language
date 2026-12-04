// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-448: the gate's independent replay of a model refutation.
//!
//! The arm is chosen from the gate's own resolved item (`is_model_formula`),
//! never from the counterexample a backend wrote. The counterexample is read
//! with `fsl-replay`'s FR-364 reader and replayed over the gate's own checked
//! package, subject and limits through `replay_model_wire`; nothing a backend
//! supplied identifies the claim or the subject.

use fsl_analyze::analyze::TemporalItem;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem,
};
use fsl_replay::{
    read_model_counterexample_wire, replay_model_wire, CheckedItemSource, DisagreementCause,
    ModelTraceSettlement, ModelTraceSubject, OperationIdentities, ReplayRefusal,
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
    let Some(node) = package
        .graph()
        .temporal_clauses()
        .iter()
        .find(|node| node.identity() == *key.node() && node.claim() == key.origin())
    else {
        return refused("evaluator_unsupported", "clause-not-selectable");
    };
    let binding = match item.claim.subject.binding_with_source_packages(
        item.packages,
        item.documents,
        package.graph().source_packages(),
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
    let system = match ModelSystem::new(ModelSimulationRequest {
        input: ModelCheckInput::source(package),
        packages: item.packages,
        normalization: limits.spine.model,
        snapshots: item.documents,
        initial: subject.initial.clone(),
        universes: subject.universes.clone(),
        observation: limits.observation,
        expansion: subject.expansion,
        meter: limits.accounting.0,
        emit: limits.spine.package.emit(),
    }) {
        Ok(system) => system,
        Err(failure) => return from_refusal(&ReplayRefusal::Admission(failure)),
    };
    let operations = OperationIdentities::from_identity_texts(system.operation_identity_texts());
    let Ok(wire) = read_model_counterexample_wire(counterexample, &operations) else {
        return Recheck::Inconclusive;
    };
    if spells_delay(counterexample) {
        return refused("evaluator_unsupported", "timed-model-replay");
    }
    let Ok(letters) = system.clause_letters_with_identity(node, system.identity_limits()) else {
        return Recheck::Fault {
            detail: "clause-letters".to_owned(),
        };
    };
    let source = CheckedItemSource {
        package,
        packages: item.packages,
        snapshots: item.documents,
        limits,
    };
    let replayed = replay_model_wire(&source, &subject, &wire, key, &letters);
    if letters.take_use_failure().is_some() {
        return refused("evaluator_unsupported", "consuming-use-source-projection");
    }
    match replayed {
        Ok(result) => match result.settlement {
            ModelTraceSettlement::Reproduced { .. } => Recheck::ReproducedWithEvaluatedWitness,
            // An expansion that stopped while replaying completed no value:
            // a limit, not a disagreement with the backend.
            ModelTraceSettlement::Inconclusive(DisagreementCause::NoValue { .. }) => {
                Recheck::Refused {
                    code: "resource_exhausted".to_owned(),
                    cause: "replay-expansion-stopped".to_owned(),
                }
            }
            ModelTraceSettlement::Inconclusive(_) => Recheck::Inconclusive,
            ModelTraceSettlement::FamilyIncomplete(incomplete) => Recheck::Refused {
                code: incomplete.code,
                cause: incomplete.cause,
            },
            ModelTraceSettlement::Stopped { reached, .. } => Recheck::Refused {
                code: "resource_exhausted".to_owned(),
                cause: reached.limit.setting().to_owned(),
            },
        },
        // A document that is no behaviour of the item (a step not enabled, a
        // post-state no successor has, a member the subject does not write
        // back as supplied) does not reproduce the refutation.
        Err(refusal)
            if refusal.code().as_str() == "invalid_runtime_input"
                || refusal.cause() == Some("content-mismatch") =>
        {
            Recheck::Inconclusive
        }
        Err(refusal) => from_refusal(&refusal),
    }
}
