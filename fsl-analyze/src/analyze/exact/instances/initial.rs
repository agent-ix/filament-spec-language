// SPDX-License-Identifier: AGPL-3.0-or-later
//! Untimed on-each findings determined by the only instantiated initial read.

use filament_checked::model::probabilistic::{
    Bound, CheckedPredicate, ProbForm, ProbScheduler, ReachTarget,
};
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{ObjectReference, Value, ValueType};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{
    ModelSimState, ModelSystem, PredicateReading, TimedSubjectRefusal, TimedSystem,
};
use fsl_eval::simulation::{ExpansionFailure, TransitionSystem};
use fsl_package::ObligationIdentity;
use fsl_replay::{
    ClaimPredicate, ClaimRef, ExactEntry, ExactOrBounds, ExactProbBuildIssue,
    ExactProbabilityGraphError, Extremum, ModelCheckLimit, ProbabilisticCounterexample,
    ProbabilityDocumentError, ProbabilityUndefinedWitness, ProbabilityWitnessPath, ProofBasis,
    UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use ix_trace_rs::implements;

use crate::engine_kernel::on_each_instancing::{
    not_simulated, on_each_has_instance, OnEachInstances,
};
use crate::exact_probabilistic::{ExactProbLimits, Fail, ItemExec};
use std::collections::BTreeMap;

use super::super::{
    broken, candidate, claim_subject, keys, max_states_limit, native_witness_output, ordinary,
    rational_bits_limit, settled, state_key_failure, stop, stopped, unchecked_probability_output,
    EngineReport, ExactReport, Step,
};
use super::{failure, undefined_wire, SubjectLimits};

/// An initial true guard and true target give activation and success mass one
/// for every scheduler. An undefined initial read has a zero-step witness.
#[implements(
    "FR-203-AC-42",
    "FR-875-AC-1",
    "FR-875-AC-3",
    "FR-875-AC-4",
    "FR-875-AC-9",
    "FR-875-AC-10"
)]
pub(super) fn settle(
    system: &ModelSystem<'_>,
    claim: ClaimRef<'_>,
    item: &ObligationIdentity,
    limits: &ExactProbLimits,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> Step<Option<EngineReport>> {
    let document = |error| Box::new(failure(error, limits, subject, exec));
    match on_each_has_instance(system, claim, exec.bounds(), exec.storage()).map_err(document)? {
        OnEachInstances::NoInitialState => {
            return Ok(Some(EngineReport::Exact(Box::new(
                ExactReport::NoInitialState,
            ))));
        }
        OnEachInstances::NoInstance => {
            return Ok(Some(EngineReport::Exact(Box::new(ExactReport::NoInstance))));
        }
        OnEachInstances::Some => {}
    }
    let ProbForm::Reach {
        bound,
        target: ReachTarget::Eventually(target),
    } = claim.form()
    else {
        return Ok(None);
    };
    if !claim.fairness().is_empty()
        || fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            != Some(TemporalProfile::InfiniteTrace)
        || !matches!(
            TimedSystem::for_subject(system, claim.subject(), &exec.ctx()),
            Err(TimedSubjectRefusal::NoTimedModel { .. })
        )
    {
        return Ok(None);
    }
    let workload =
        claim_subject::claim_workload(system, claim).map_err(|error| document(error.into()))?;
    let activation = claim.activation();
    let Some(instance_type) = activation.value_type() else {
        return Ok(None);
    };
    let initials = system
        .try_initial(&mut exec.ctx_mut())
        .map_err(|error| document(expansion(error)))?;
    let initials = if initials.len() > 1 {
        canonical_initials(system, initials, exec).map_err(document)?
    } else {
        initials
    };
    if let Some(report) = settle_all_roots(
        system, claim, instance_type, &initials, limits, subject, exec,
    )? {
        return Ok(Some(report));
    }
    if initials.len() != 1 {
        return Ok(None);
    }
    let Some(initial) = initials.into_iter().next() else {
        return stop(broken());
    };
    let Some(instance) = one_reference(system, instance_type, exec).map_err(document)? else {
        return Ok(None);
    };
    let binding = match claim.over() {
        Some(over) => match one_reference(system, over.1, exec).map_err(document)? {
            Some(binding) => Some(binding),
            None => return Ok(None),
        },
        None => None,
    };
    if limits.model.limits.max_states == 0 {
        return stop(max_states_limit(limits, subject, exec));
    }
    let read = |predicate| {
        read(
            system,
            &initial,
            predicate,
            binding.as_ref(),
            &instance,
            exec,
        )
        .map_err(document)
    };
    let guard = match activation.guard() {
        Some(guard) => read(guard)?,
        None => PredicateReading::True,
    };
    let (active, undefined) = match guard {
        PredicateReading::True => match read(target)? {
            PredicateReading::True => (true, None),
            PredicateReading::False => return Ok(None),
            PredicateReading::Undefined { cause, .. } => (
                true,
                Some((
                    UndefinedLocus::ClaimPredicate(ClaimPredicate::Target),
                    cause,
                )),
            ),
            PredicateReading::Refused(_) => return stop(broken()),
        },
        PredicateReading::False => return Ok(None),
        PredicateReading::Undefined { cause, .. } => {
            (false, Some((UndefinedLocus::Activation, cause)))
        }
        PredicateReading::Refused(_) => return stop(broken()),
    };
    if undefined.is_none() {
        if limits.max_rational_bits == 0 {
            return stop(rational_bits_limit(limits, subject, exec));
        }
        let one = exec.one().map_err(|error| {
            Box::new(match error {
                Fail::Stopped(record) => stopped(&record),
                Fail::Kernel(_) => broken(),
            })
        })?;
        if ordinary::holds(bound, &one, exec)? {
            let extremum = if matches!(claim.scheduler(), ProbScheduler::Every) {
                Some(match bound {
                    Bound::AtLeast(_) => Extremum::Min,
                    Bound::AtMost(_) => Extremum::Max,
                })
            } else {
                None
            };
            let basis = ProofBasis::ExactValue {
                value: ordinary::rational(&one, exec)?,
                entries: vec![ExactEntry {
                    initial: 0,
                    binding,
                    instance: Some(instance),
                    value: ExactOrBounds::Exact {
                        value: ordinary::rational(&one, exec)?,
                    },
                    extremum,
                }],
                reductions: Vec::new(),
            };
            return Ok(Some(ordinary::proof(basis, system, exec)));
        }
        if workload.is_none() {
            // The finding for an every-scheduler reset objective requires
            // subsystem evidence, even when the root itself satisfies the target.
            return Ok(None);
        }
        if limits.max_witness_paths == 0 {
            return stop(settled(
                ExactProbBuildIssue::Limit {
                    limit: ModelCheckLimit::ExactProbMaxWitnessPaths,
                    value: limits.max_witness_paths,
                },
                subject,
                exec,
            ));
        }
    }
    let identity = IdentityLimits::default();
    let (model_key, state_key) = system
        .state_key(&initial, identity, &exec.ctx())
        .map_err(|error| document(state_key_failure(&exec.ctx(), error)))?;
    let product_state = keys::on_each_state_key_with_budget(
        binding.as_ref(),
        &instance,
        active,
        &model_key,
        identity,
        &exec.ctx(),
    )
    .map_err(|error| document(candidate::key_refusal(&exec.ctx(), error)))?;
    let path = ProbabilisticCounterexample {
        item: item.clone(),
        binding,
        instance: Some(instance),
        initial,
        initial_key: product_state.clone(),
        scheduler: Vec::new(),
        paths: vec![ProbabilityWitnessPath { steps: Vec::new() }],
        subsystem: None,
    };
    let Some((locus, cause)) = undefined else {
        return Ok(Some(unchecked_probability_output(
            path,
            claim,
            system,
            &[],
            exec,
        )));
    };
    let witness = ProbabilityUndefinedWitness {
        path,
        evaluation: UndefinedEvaluation {
            site: UndefinedSite {
                position: 0,
                state_key,
                locus,
                transition: None,
                time: None,
            },
            cause,
        },
        product_state,
    };
    let wire = undefined_wire(system, claim, &witness, limits, subject, exec)?;
    Ok(Some(native_witness_output(
        witness.path,
        wire,
        system,
        exec,
    )))
}

/// Match the checked on-each initial-state order: complete state keys sort
/// roots and repeated snapshots contribute one root only.
fn canonical_initials(
    system: &ModelSystem<'_>,
    initials: Vec<ModelSimState>,
    exec: &ItemExec<'_>,
) -> Result<Vec<ModelSimState>, ProbabilityDocumentError> {
    let mut ordered = BTreeMap::new();
    for initial in initials {
        let (key, _) = system
            .state_key(&initial, IdentityLimits::default(), &exec.ctx())
            .map_err(|error| state_key_failure(&exec.ctx(), error))?;
        ordered.entry(key).or_insert(initial);
    }
    Ok(ordered.into_values().collect())
}

/// Settle the fully decisive multi-root case without building a product graph.
/// Every expected initial × binding × activation instance must be represented,
/// within the state budget, and have both its guard and target true.
#[implements("FR-875-AC-4")]
fn settle_all_roots(
    system: &ModelSystem<'_>,
    claim: ClaimRef<'_>,
    instance_type: &ValueType,
    initials: &[ModelSimState],
    limits: &ExactProbLimits,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> Step<Option<EngineReport>> {
    let document = |error| Box::new(failure(error, limits, subject, exec));
    let ProbForm::Reach {
        bound,
        target: ReachTarget::Eventually(target),
    } = claim.form()
    else {
        return Ok(None);
    };
    let bindings = match claim_subject::claim_bindings(system, claim, exec) {
        Ok(bindings) => bindings
            .into_iter()
            .map(|binding| Some(binding.reference))
            .collect::<Vec<_>>(),
        Err(error) => return Err(document(super::super::reward_admission::claim_subject_error(error))),
    };
    let bindings = if claim.over().is_some() {
        bindings
    } else {
        vec![None]
    };
    let ValueType::Reference(object) = instance_type else {
        return Ok(None);
    };
    let instances = system
        .instances(instance_type, exec.bounds(), exec.storage())
        .map_err(not_simulated)
        .map_err(document)?;
    let mut references = Vec::with_capacity(instances.as_slice().len());
    for instance in instances.as_slice() {
        let reference = system
            .written_reference(object.clone(), instance, exec.bounds(), exec.storage())
            .map_err(|record| ProbabilityDocumentError::Stopped(Box::new(record)))
            .map_err(document)?
            .map_err(|_| {
                ProbabilityDocumentError::from(ExactProbabilityGraphError::ExpansionRefused)
            })
            .map_err(document)?;
        references.push(reference);
    }
    let root_count = initials
        .len()
        .checked_mul(bindings.len())
        .and_then(|count| count.checked_mul(references.len()));
    let Some(root_count) = root_count else {
        return Ok(None);
    };
    if root_count <= 1 || root_count > limits.model.limits.max_states {
        return Ok(None);
    }
    let mut covered = Vec::with_capacity(root_count);
    for (initial_index, initial) in initials.iter().enumerate() {
        for binding in &bindings {
            for instance in &references {
                let read = |predicate| {
                    read(system, initial, predicate, binding.as_ref(), instance, exec)
                        .map_err(document)
                };
                let guard = match claim.activation().guard() {
                    Some(guard) => read(guard)?,
                    None => PredicateReading::True,
                };
                if !matches!(guard, PredicateReading::True)
                    || !matches!(read(target)?, PredicateReading::True)
                {
                    return Ok(None);
                }
                covered.push((
                    u32::try_from(initial_index).map_err(|_| Box::new(broken()))?,
                    binding.clone(),
                    instance.clone(),
                ));
            }
        }
    }
    if covered.len() != root_count {
        return Ok(None);
    }
    if limits.max_rational_bits == 0 {
        return stop(rational_bits_limit(limits, subject, exec));
    }
    let one = exec.one().map_err(|error| {
        Box::new(match error {
            Fail::Stopped(record) => stopped(&record),
            Fail::Kernel(_) => broken(),
        })
    })?;
    if !ordinary::holds(bound, &one, exec)? {
        return Ok(None);
    }
    let extremum = if matches!(claim.scheduler(), ProbScheduler::Every) {
        Some(match bound {
            Bound::AtLeast(_) => Extremum::Min,
            Bound::AtMost(_) => Extremum::Max,
        })
    } else {
        None
    };
    let value = ordinary::rational(&one, exec)?;
    let entries = covered
        .into_iter()
        .map(|(initial, binding, instance)| {
            Ok(ExactEntry {
                initial,
                binding,
                instance: Some(instance),
                value: ExactOrBounds::Exact {
                    value: ordinary::rational(&one, exec)?,
                },
                extremum,
            })
        })
        .collect::<Step<Vec<_>>>()?;
    Ok(Some(ordinary::proof(
        ProofBasis::ExactValue {
            value,
            entries,
            reductions: Vec::new(),
        },
        system,
        exec,
    )))
}

#[implements("FR-125-AC-9", "FR-875-AC-1")]
fn one_reference(
    system: &ModelSystem<'_>,
    value_type: &ValueType,
    exec: &ItemExec<'_>,
) -> Result<Option<ObjectReference>, ProbabilityDocumentError> {
    let ValueType::Reference(object) = value_type else {
        return Err(ExactProbabilityGraphError::UnsupportedBinding.into());
    };
    let instances = system
        .instances(value_type, exec.bounds(), exec.storage())
        .map_err(not_simulated)?;
    let [instance] = instances.as_slice() else {
        return Ok(None);
    };
    let reference = system
        .written_reference(object.clone(), instance, exec.bounds(), exec.storage())
        .map_err(|error| ProbabilityDocumentError::Stopped(Box::new(error)))?
        .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
    Ok(Some(reference))
}

#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn read(
    system: &ModelSystem<'_>,
    initial: &ModelSimState,
    predicate: &CheckedPredicate,
    binding: Option<&ObjectReference>,
    instance: &ObjectReference,
    exec: &ItemExec<'_>,
) -> Result<PredicateReading, ProbabilityDocumentError> {
    let mut readings = system
        .state_predicates_bound(
            initial,
            &[(predicate, binding, vec![Value::Reference(instance.clone())])],
            &mut exec.ctx_mut(),
        )
        .map_err(expansion)?;
    exec.poll().map_err(ProbabilityDocumentError::Stopped)?;
    match readings.pop() {
        Some(PredicateReading::Refused(outcome)) => Err(ProbabilityDocumentError::Build(Box::new(
            ExactProbBuildIssue::PredicateShared(outcome),
        ))),
        Some(reading) => Ok(reading),
        None => Err(ProbabilityDocumentError::Malformed),
    }
}

#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn expansion(error: ExpansionFailure) -> ProbabilityDocumentError {
    match error {
        ExpansionFailure::Stopped(record) => ProbabilityDocumentError::Stopped(Box::new(record)),
        other => ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::Expansion(other))),
    }
}
