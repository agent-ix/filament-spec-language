// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native comparison of a frozen model-lasso case under two checked claims.

use filament_exact::{Cancel, Stop};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::temporal::{ActivationObservation, ActivationPresence, TemporalPosition};
use fsl_replay::spine::{
    run_model_clause_observing_activation, ClauseDisposition, ClauseRun, ClauseRunRefusal,
    ClauseRunRequest, ClauseRunSource, DependencyInput, OverObject, RunBinding, SpineLimits,
    TemporalVerdict,
};
use fsl_replay::{
    ClauseRunCounterexample, ModelClauseCounterexample, ModelTraceObservation, ModelTraceValue,
    ReplayRefusal, ReplayTargetMembers, RequestTargetWire,
};
use fsl_replay_spine::spine::{ClauseRunSelection, TraceInput};
use ix_trace_rs::implements;

use super::{clause_name, clause_refusal, replay_over, ClauseSubject, ReplayInputs, ReplayShape};

/// A checked claim and the source run used to read the frozen trace.
pub struct TemporalMutationSide<'a, 'p> {
    /// The independently checked occurrence and its replay authority.
    pub subject: &'a ClauseSubject<'p>,
    /// The program supplied under the source provision's exact labels and bytes.
    pub source: ClauseRunSource,
    /// The authored clause name requested of that program.
    pub name: String,
    /// The manifest name used to compile the program.
    pub package_name: String,
    /// The source operation's library inputs.
    pub dependencies: DependencyInput,
}

/// The role assigned to the case before either obligation runs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TemporalCasePurpose {
    /// A candidate from the comparison domain.
    Semantic,
    /// An independently frozen fixed-suite case and its expected original truth.
    Fixed {
        /// Expected truth supplied by the fixed-suite owner before evaluation.
        expected_original: bool,
    },
}

/// A single frozen model trace shared by the two checked clauses.
pub struct TemporalMutationCase {
    /// The exact native model trace, including its selected initial and loop.
    pub trace: TraceInput,
    /// The object bound to both clauses over the trace.
    pub over: OverObject,
    /// The exact logical activation compared on both sides.
    pub activation: TemporalPosition,
    /// The role and, for a fixed case, the independent oracle.
    pub purpose: TemporalCasePurpose,
    /// The source compiler's stage allowances.
    pub source_limits: SpineLimits,
}

/// Which checked obligation supplied a reproduced refutation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TemporalSide {
    /// The original checked obligation.
    Original,
    /// The mutated checked obligation.
    Mutant,
}

/// A native refutation whose checked source occurrence and activation replayed.
#[derive(Debug)]
pub struct ConfirmedTemporalWitness {
    /// The obligation that was false on the trace.
    pub violated: TemporalSide,
    /// The precise checked package and occurrence replay used.
    pub binding: RunBinding,
    /// The replay-confirmed model lasso and native activation position.
    pub witness: Box<ModelClauseCounterexample>,
}

/// The outcome of this one case. Equality here applies to this trace only.
#[derive(Debug)]
pub enum TemporalCaseResult {
    /// This semantic case has two equal active native outcomes.
    Same,
    /// This semantic case distinguishes the clauses.
    Different(ConfirmedTemporalWitness),
    /// This independently provided fixed case detects the mutant.
    Detected(ConfirmedTemporalWitness),
    /// This fixed case agreed with its oracle and missed the mutant.
    Missed,
    /// The original native truth disagreed with the independent fixed oracle.
    OracleMismatch,
    /// The native dispositions do not provide comparable active truth.
    Unresolved,
    /// A differing native observation did not reproduce at its active anchor.
    ReplayDisagreement,
    /// The owner refused to replay the differing native observation.
    ReplayRefused(Box<ReplayRefusal>),
}

/// Both typed native readings and this case's settlement.
#[derive(Debug)]
pub struct TemporalCaseReport {
    /// The original native trace disposition.
    pub original: ClauseDisposition,
    /// The mutant's native trace disposition.
    pub mutant: ClauseDisposition,
    /// Semantic or fixed-case result, according to the frozen purpose.
    pub result: TemporalCaseResult,
}

/// A comparison that could not admit its common scope or bind a native reading.
#[derive(Debug, thiserror::Error)]
pub enum TemporalMutationRefusal {
    /// The operands do not share one plain, bounded, source model trace scope.
    #[error("the temporal mutation needs one common source model lasso")]
    Scope,
    /// The native source did not bind to the independently selected claim.
    #[error("the {0:?} native source or occurrence differs from the admitted claim")]
    Binding(TemporalSide),
    /// The checked source authority could not emit under the caller's bounds.
    #[error("the {0:?} checked package could not emit: {1:?}")]
    Emit(TemporalSide, Box<fsl_package_base::EmitRefusal>),
    /// The native source request itself could not form a run.
    #[error("the {0:?} native clause request refused: {1:?}")]
    Native(TemporalSide, Box<ClauseRunRefusal>),
    /// The native request stopped or refused before binding a checked claim.
    #[error("the {0:?} native clause run did not bind: {1:?}")]
    Unbound(TemporalSide, Box<ClauseDisposition>),
    /// Copying the frozen trace exceeded the caller's bounds.
    #[error("copying the frozen model trace stopped: {0:?}")]
    Copy(Stop),
}

/// Evaluate one exact frozen model lasso against both independently checked
/// clauses, then confirm any distinguishing falsity through source-bound replay.
/// The pair supplies no proof about other traces or untested activations.
///
/// # Errors
/// Refuses a mismatched scope or checked source occurrence, and retains native
/// source intake or resource failures encountered before comparable readings.
#[implements("FR-1075-AC-3")]
pub fn assess_model_lasso(
    original: TemporalMutationSide<'_, '_>,
    mutant: TemporalMutationSide<'_, '_>,
    case: TemporalMutationCase,
    cancel: &Cancel,
) -> Result<TemporalCaseReport, TemporalMutationRefusal> {
    let TraceInput::Model {
        initial,
        universes,
        max_candidates,
        prefix,
        repeat,
        ..
    } = &case.trace
    else {
        return Err(TemporalMutationRefusal::Scope);
    };
    let held = original.subject.binding.clone();
    let other = &mutant.subject.binding;
    let limits = &original.subject.limits;
    if !std::ptr::eq(held.packages, other.packages)
        || !std::ptr::eq(held.snapshots, other.snapshots)
        || held.initial != other.initial
        || !held.initial.contains(initial)
        || &held.universe_selectors != universes
        || held.universe_selectors != other.universe_selectors
        || held.universes != other.universes
        || limits != &mutant.subject.limits
        || *max_candidates != original.subject.run.max_candidates
        || *max_candidates != mutant.subject.run.max_candidates
        || prefix
            .len()
            .checked_add(repeat.len())
            .and_then(|len| u64::try_from(len).ok())
            .is_none_or(|len| len > limits.simulation.max_steps)
        || prefix.iter().chain(repeat).any(|step| step.delay.is_some())
        || case.source_limits.model != limits.subject.normalization
        || case.source_limits.imports != limits.read
        || case.source_limits.package.emit().with_read(limits.read) != limits.subject.emit
        || [original.subject, mutant.subject].iter().any(|side| {
            side.temporal.is_some()
                || !side.proof_bounds.is_empty()
                || side.input.reference_budget().is_some()
        })
    {
        return Err(TemporalMutationRefusal::Scope);
    }
    // FR-330 numbers the one initial state of a supplied model lasso as zero.
    // Preserve that ordinal in the replay, regardless of the wider subject.
    let binding = super::SubjectBinding {
        initial: vec![initial.clone()],
        ..held
    };
    let original_subject = original.subject;
    let mutant_subject = mutant.subject;
    let root = limits.route_root(cancel);
    let exec = root.exec();
    let over = case.over.clone();
    let original_selection = ClauseRunSelection::Temporal {
        name: original.name.clone(),
        trace: case.trace,
        over: case.over,
        ledger: None,
    };
    let mut mutant_selection = original_selection
        .checked_copy(exec.bounds(), exec.builder())
        .map_err(TemporalMutationRefusal::Copy)?;
    if let ClauseRunSelection::Temporal { name, .. } = &mut mutant_selection {
        name.clone_from(&mutant.name);
    }
    let mut original = observe(
        original,
        TemporalSide::Original,
        original_selection,
        case.source_limits,
        case.activation,
        cancel,
    )?;
    let mut mutant = observe(
        mutant,
        TemporalSide::Mutant,
        mutant_selection,
        case.source_limits,
        case.activation,
        cancel,
    )?;
    let result = settle(
        [&mut original, &mut mutant],
        [original_subject, mutant_subject],
        &binding,
        &over,
        case.activation,
        case.purpose,
        cancel,
    );
    Ok(TemporalCaseReport {
        original: original.disposition,
        mutant: mutant.disposition,
        result,
    })
}

struct Observation {
    disposition: ClauseDisposition,
    activation: Option<ActivationObservation>,
    binding: RunBinding,
    counterexample: Option<ClauseRunCounterexample>,
}

impl Observation {
    fn truth(&self, at: TemporalPosition) -> Option<bool> {
        let activation = self.activation?;
        if activation.at != at || activation.presence != ActivationPresence::Active {
            return None;
        }
        match &self.disposition {
            ClauseDisposition::Temporal(TemporalVerdict::Holds) => Some(true),
            ClauseDisposition::Temporal(TemporalVerdict::Violated { at: failing })
                if *failing == at.index() =>
            {
                Some(false)
            }
            _ => None,
        }
    }
}

fn observe(
    side: TemporalMutationSide<'_, '_>,
    identity: TemporalSide,
    selection: ClauseRunSelection,
    limits: SpineLimits,
    at: TemporalPosition,
    cancel: &Cancel,
) -> Result<Observation, TemporalMutationRefusal> {
    let subject = side.subject;
    let ClauseRunSource::Program {
        identity: source_id,
        bytes,
        ..
    } = &side.source
    else {
        return Err(TemporalMutationRefusal::Binding(identity));
    };
    if !subject.provision.entries().any(|(authority, name, held)| {
        authority == source_id.authority && name == source_id.identity && held == bytes.as_slice()
    }) {
        return Err(TemporalMutationRefusal::Binding(identity));
    }
    let emitted = crate::provider::emit_selected(
        subject.package,
        &subject.selections,
        subject.limits.subject.emit,
    )
    .map_err(|cause| TemporalMutationRefusal::Emit(identity, Box::new(cause)))?;
    let binding = RunBinding {
        package_id: emitted.package().identity().clone(),
        claim: Some(OccurrenceKey::new(
            subject.node.identity().clone(),
            subject.node.claim().clone(),
        )),
    };
    let (report, activation) = run_model_clause_observing_activation(
        ClauseRun {
            request: ClauseRunRequest {
                source: side.source,
                package_name: side.package_name,
                packages: subject.binding.packages.clone(),
                dependencies: side.dependencies,
                snapshots: subject.binding.snapshots.clone(),
                invocations: Default::default(),
                selection,
                limits,
                observation_limits: subject.limits.subject.observation,
                accounting: subject.limits.value,
                cancel: cancel.clone(),
                clocks: Default::default(),
            },
            temporal_selections: &subject.selections,
            consequent_limits: None,
            source_map: None,
        },
        at,
        cancel,
    )
    .map_err(|cause| TemporalMutationRefusal::Native(identity, Box::new(cause)))?;
    let Some(actual) = report.binding.as_deref() else {
        return Err(TemporalMutationRefusal::Unbound(
            identity,
            Box::new(report.disposition),
        ));
    };
    if actual != &binding {
        return Err(TemporalMutationRefusal::Binding(identity));
    }
    Ok(Observation {
        disposition: report.disposition,
        activation,
        binding,
        counterexample: report.counterexample,
    })
}

fn settle(
    readings: [&mut Observation; 2],
    subjects: [&ClauseSubject<'_>; 2],
    binding: &super::SubjectBinding<'_>,
    over: &OverObject,
    at: TemporalPosition,
    purpose: TemporalCasePurpose,
    cancel: &Cancel,
) -> TemporalCaseResult {
    let [original, mutant] = readings;
    let (Some(before), Some(after)) = (original.truth(at), mutant.truth(at)) else {
        return TemporalCaseResult::Unresolved;
    };
    if let TemporalCasePurpose::Fixed { expected_original } = purpose {
        if expected_original != before {
            return TemporalCaseResult::OracleMismatch;
        }
    }
    if before == after {
        return match purpose {
            TemporalCasePurpose::Semantic => TemporalCaseResult::Same,
            TemporalCasePurpose::Fixed { .. } => TemporalCaseResult::Missed,
        };
    }
    let (violated, reading, subject) = if before {
        (TemporalSide::Mutant, mutant, subjects[1])
    } else {
        (TemporalSide::Original, original, subjects[0])
    };
    let Some(ClauseRunCounterexample::Model(witness)) = reading.counterexample.take() else {
        return TemporalCaseResult::ReplayDisagreement;
    };
    if let Err(result) = accept_returned_witness(
        witness.trace_position,
        witness.over.object().as_str(),
        at,
        &over.key,
    ) {
        return result;
    }
    match confirm(subject, binding, &witness, cancel) {
        Ok(result)
            if matches!(result.settlement(), ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false), trace_position: Some(position),
        } if *position == at.index()) =>
        {
            let confirmed = ConfirmedTemporalWitness {
                violated,
                binding: reading.binding.clone(),
                witness,
            };
            match purpose {
                TemporalCasePurpose::Semantic => TemporalCaseResult::Different(confirmed),
                TemporalCasePurpose::Fixed { .. } => TemporalCaseResult::Detected(confirmed),
            }
        }
        Ok(_) => TemporalCaseResult::ReplayDisagreement,
        Err(cause) => TemporalCaseResult::ReplayRefused(Box::new(cause)),
    }
}

fn accept_returned_witness(
    returned_at: TemporalPosition,
    returned_object: &str,
    expected_at: TemporalPosition,
    expected_object: &str,
) -> Result<(), TemporalCaseResult> {
    if returned_at == expected_at && returned_object == expected_object {
        Ok(())
    } else {
        Err(TemporalCaseResult::ReplayDisagreement)
    }
}

#[cfg(test)]
mod tests {
    use super::{accept_returned_witness, TemporalCaseResult};
    use fsl_eval::temporal::TemporalPosition;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1075-AC-3")]
    fn returned_model_witness_with_changed_identity_is_rejected() {
        let expected_at = TemporalPosition::new(1);
        assert!(matches!(
            accept_returned_witness(TemporalPosition::new(0), "counter", expected_at, "counter",),
            Err(TemporalCaseResult::ReplayDisagreement)
        ));
        assert!(matches!(
            accept_returned_witness(expected_at, "other-counter", expected_at, "counter",),
            Err(TemporalCaseResult::ReplayDisagreement)
        ));
        assert!(accept_returned_witness(expected_at, "counter", expected_at, "counter",).is_ok());
    }
}

fn confirm(
    subject: &ClauseSubject<'_>,
    binding: &super::SubjectBinding<'_>,
    witness: &ModelClauseCounterexample,
    cancel: &Cancel,
) -> Result<fsl_replay::ModelTraceReplayResult, ReplayRefusal> {
    let root = subject.limits.route_root(cancel);
    let exec = root.exec();
    let name = clause_name(subject.node, exec.bounds(), exec.builder()).map_err(clause_refusal)?;
    replay_over(
        &ReplayInputs {
            cancel,
            reference_budget: None,
            package: subject.package,
            binding,
            limits: &subject.limits,
            provision: subject.provision,
            max_candidates: subject.run.max_candidates,
            timed: None,
            stutter_closure: false,
            backend: super::en1::BACKEND_ID,
            invocation: None,
            source_observation: None,
        },
        ReplayShape {
            target: RequestTargetWire::state_clause(name.clone()),
            members: ReplayTargetMembers::state_clause(name),
            node: subject.node.identity().clone(),
            occurrence: OccurrenceKey::new(
                subject.node.identity().clone(),
                subject.node.claim().clone(),
            ),
            transcript: super::CLAUSE_TRANSCRIPT,
        },
        &witness.behaviour,
    )
}
