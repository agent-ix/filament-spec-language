// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-448: the gate's independent replay of a model refutation.
//!
//! The arm is chosen from the gate's own resolved item (`is_model_formula`),
//! never from the counterexample a backend wrote. The counterexample is read
//! with `fsl-replay`'s FR-364 reader and replayed over the gate's own checked
//! source, subject and limits through the public FR-128 executors; nothing a
//! backend supplied identifies the claim or the subject.

use fsl_analyze::analyze::{
    AnalyzeLimits, ClauseLimits, ClauseSubject, DeadlineSupply, RunInput, SourceProvision,
    TemporalItem,
};
use fsl_eval::simulation::model::{ModelCheckInput, ModelSimulationRequest, ModelSystem};
use fsl_replay::{
    read_temporal_counterexample_in, ModelTraceSettlement, ModelTransition, OperationIdentities,
    ReplayRefusal,
};
use fsl_route::request::ItemKind;
use ix_trace_rs::implements;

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
fn from_refusal(refusal: &ReplayRefusal) -> Recheck {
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

/// The limits the gate's replay runs under: the published analysis limits with
/// the call's accounting, observation and replay-read limits, the same
/// `CallerLimits` every backend ran under.
fn replay_limits(item: &Item<'_>) -> AnalyzeLimits {
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    limits.accounting = item.limits.accounting.0;
    limits.observation = item.limits.observation;
    limits.replay = item.limits.replay;
    limits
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
    let source = item.checked.source();
    let limits = replay_limits(item);
    let binding = match item.claim.subject.binding_with_source_packages(
        item.packages,
        item.documents,
        package.graph().source_packages(),
    ) {
        Ok(binding) => binding,
        Err(_) => return refused("evaluator_unsupported", "ambiguous-source-population"),
    };
    let system = match ModelSystem::new(ModelSimulationRequest {
        input: ModelCheckInput::source(package),
        packages: binding.packages,
        normalization: limits.normalization,
        snapshots: binding.snapshots,
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        observation: limits.observation,
        expansion: limits.expansion,
        meter: limits.accounting,
        emit: limits.emit,
    }) {
        Ok(system) => system,
        Err(failure) => return from_refusal(&ReplayRefusal::Admission(failure)),
    };
    let operations = OperationIdentities::from_identity_texts(system.operation_identity_texts());
    let Ok(payload) = read_temporal_counterexample_in::<ModelTransition>(counterexample, &operations)
    else {
        return Recheck::Inconclusive;
    };
    // A timed counterexample replays over a timed subject, which this arm does
    // not build: say so rather than replay it as untimed.
    if payload.final_delay.is_some() || payload.prefix.iter().any(|step| step.delay.is_some()) {
        return refused("evaluator_unsupported", "timed-model-replay");
    }
    let provision = SourceProvision::single(source.reference(), source.text().as_bytes());
    let subject = match ClauseSubject::from_provision(
        &RunInput::source(package),
        binding.clone(),
        limits,
        &provision,
        &item.claim.item.claim,
        ClauseLimits {
            limits: form.limits.limits,
            max_depth: form.max_depth,
            max_candidates: form.max_candidates,
        },
        form.proof_bounds.clone(),
    ) {
        Ok(subject) => subject.configured(form.clone()),
        Err(_) => return refused("evaluator_unsupported", "clause-not-selectable"),
    };
    match subject.replay_counterexample(&payload) {
        Ok(result) => match result.settlement {
            ModelTraceSettlement::Reproduced { .. } => Recheck::ReproducedWithEvaluatedWitness,
            ModelTraceSettlement::Inconclusive(_) => Recheck::Inconclusive,
            ModelTraceSettlement::FamilyIncomplete(incomplete) => Recheck::Refused {
                code: incomplete.code,
                cause: incomplete.cause,
            },
            ModelTraceSettlement::Stopped { reached, .. } => Recheck::Refused {
                code: "resource_exhausted".to_owned(),
                cause: reached.limit.setting().to_owned(),
            },
            _ => refused("evaluator_unsupported", "replay-undecided"),
        },
        Err(refusal) => from_refusal(&refusal),
    }
}
