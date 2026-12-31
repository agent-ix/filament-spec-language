// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent checked-subject replay of finite probabilistic witnesses.

/// A bounded, canonical subsystem certificate carried as unchecked evidence.
#[derive(Clone, Debug)]
pub struct ProbabilitySubsystemCertificate {
    bytes: Box<[u8]>,
}

impl ProbabilitySubsystemCertificate {
    /// Canonical certificate bytes, independently checked again by native replay.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

impl ProbabilitySubsystemCertificate {
    fn from_canonical_bytes(bytes: Box<[u8]>) -> Self {
        Self { bytes }
    }
}

impl AsRef<[u8]> for ProbabilitySubsystemCertificate {
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

/// Typed path-set evidence with a canonical subsystem document.
pub type ProbabilisticCounterexample =
    crate::exact_probabilistic::ProbabilisticCounterexample<ProbabilitySubsystemCertificate>;
/// Undefined replay witness with the same certificate owner.
pub type ProbabilityUndefinedWitness =
    crate::exact_probabilistic::ProbabilityUndefinedWitness<ProbabilitySubsystemCertificate>;

use super::*;
use crate::certificate::exact_ops;
pub use crate::exact_probabilistic::{
    ProbabilityWitnessError, ProbabilityWitnessPath, ProbabilityWitnessStep,
};
pub(crate) use crate::proof_result::claim_forms::ProbabilisticSchedulerChoice;
use crate::ProductAction;
use crate::{ExactProbBuildIssue, ExactProbLimits, ModelCheckLimit};
use filament_exact::Value as SemanticValue;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::model::{
    same_values, PredicateReading, TimedSubjectRefusal, TimedSystem, TransitionId,
};
use ix_trace_rs::implements;

mod bounded;
mod measure;
mod step;
mod subsystem;
mod undefined;
mod undefined_timed;
pub(in crate::probability_certificate) use undefined::replay_undefined_owned;

#[implements("FR-203-AC-39")]
pub(super) fn claim_binding_with_meter(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<super::ClaimBinding>, ProbabilityWitnessError> {
    match super::claim_binding(system, claim, meter.bounds(), meter.storage()) {
        Ok(binding) => Ok(binding),
        Err(ExactProbabilityGraphError::NativeConstruction(stop)) => match stop {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                Err(bounded::document_error(meter.stop_record_error(record)))
            }
            stop => Err(ProbabilityWitnessError::Graph(
                ExactProbabilityGraphError::NativeConstruction(stop),
            )),
        },
        Err(error) => Err(ProbabilityWitnessError::Graph(error)),
    }
}

fn same_draw(left: &Option<Vec<SemanticValue>>, right: &Option<Vec<SemanticValue>>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => same_values(left, right),
        (None, None) => true,
        _ => false,
    }
}

/// Admit canonical mean, long-run or counterexample-role value-bound
/// evidence without accepting its claim.
///
/// # Errors
/// Closed document syntax, caller limits or cancellation.
pub fn subsystem_from_bytes(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ProbabilitySubsystemCertificate, ProbabilityDocumentError> {
    super::document::refutation::admit_subsystem(bytes, limits, cancel)?;
    Ok(ProbabilitySubsystemCertificate::from_canonical_bytes(
        bytes.into(),
    ))
}
/// Encode an unweighted long-run certificate without accepting it.
///
/// # Errors
/// Strict certificate admission, caller limits or cancellation.
pub fn subsystem_from_long_run(
    document: &LongRunProbabilityDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ProbabilitySubsystemCertificate, ProbabilityDocumentError> {
    Ok(ProbabilitySubsystemCertificate::from_canonical_bytes(
        write_long_run_probability_certificate(document, limits, cancel)?.into_boxed_slice(),
    ))
}
/// Encode reset-position long-run evidence without accepting its claim.
#[implements("FR-920-AC-7")]
pub fn subsystem_from_reset_long_run(
    document: &ResetLongRunDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ProbabilitySubsystemCertificate, ProbabilityDocumentError> {
    Ok(ProbabilitySubsystemCertificate::from_canonical_bytes(
        write_reset_long_run_probability_certificate(document, limits, cancel)?.into_boxed_slice(),
    ))
}
/// Encode a weighted long-run certificate without accepting it.
///
/// # Errors
/// Strict certificate admission, caller limits or cancellation.
pub fn subsystem_from_weighted_long_run(
    document: &WeightedLongRunProbabilityDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ProbabilitySubsystemCertificate, ProbabilityDocumentError> {
    Ok(ProbabilitySubsystemCertificate::from_canonical_bytes(
        write_weighted_long_run_probability_certificate(document, limits, cancel)?
            .into_boxed_slice(),
    ))
}
/// Assemble a `lower` or `upper` certificate for an unwindowed
/// `eventually`, `until`, `always` or expected-reward claim from the base
/// objective `base` its caller derived (its identity, targets, event,
/// failures, reward and optimization) and unchecked values and ranks,
/// charging the item's shared work allowance when one is given. The base
/// is not derived here; the checker compares it with its own.
///
/// # Errors
/// Strict certificate admission, caller limits, cancellation or the
/// shared allowance.
#[implements("FR-203-AC-29")]
#[allow(clippy::too_many_arguments)]
pub fn subsystem_from_value_bound(
    base: &ProbabilityCertificateDocument,
    kind: SubsystemBoundKind,
    values: &[ExactProbabilityValue],
    ranking: Option<&[(ProbabilityProductKey, u64)]>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilitySubsystemCertificate, ProbabilityDocumentError> {
    Ok(ProbabilitySubsystemCertificate::from_canonical_bytes(
        super::document::refutation::write(base, kind, values, ranking, limits, cancel, work)?
            .into_boxed_slice(),
    ))
}
/// Encode a typed finite-horizon measure certificate without accepting it.
///
/// # Errors
/// Strict certificate admission, caller limits or cancellation.
pub fn subsystem_from_measure_document(
    document: &MeasureProbabilityDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ProbabilitySubsystemCertificate, ProbabilityDocumentError> {
    Ok(ProbabilitySubsystemCertificate::from_canonical_bytes(
        write_measure_probability_certificate(document, limits, cancel)?.into_boxed_slice(),
    ))
}

pub(crate) fn deterministic_scheduler_rows(
    rows: &[(ProbabilityProductKey, ProbabilisticSchedulerChoice)],
) -> Result<Vec<(ProbabilityProductKey, ProductAction)>, ProbabilityWitnessError> {
    rows.iter()
        .map(|(key, choice)| match choice {
            ProbabilisticSchedulerChoice::Deterministic(action) => {
                Ok((key.clone(), action.clone()))
            }
            ProbabilisticSchedulerChoice::Randomized(_) => Err(ProbabilityWitnessError::Refused),
        })
        .collect()
}

/// A bounded copy of `evidence` under `meter`: every state, transition,
/// scheduled identity, value and rational member is copied against the
/// check's bounds and storage. A stop is the check's stop error.
///
/// # Errors
/// The check's stop, or `Malformed` for a member the system cannot copy.
pub(in crate::probability_certificate) fn copy_evidence(
    evidence: &ProbabilisticCounterexample,
    system: &ModelSystem<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilisticCounterexample, ProbabilityDocumentError> {
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let (bounds, storage) = (meter.bounds(), meter.storage());
    let key = |error: fsl_eval::simulation::model::ModelKeyError| match error {
        fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => meter.stop_record_error(stop),
        fsl_eval::simulation::model::ModelKeyError::KernelFailure(failure) => {
            meter.stop_error(failure.0)
        }
        _ => ProbabilityDocumentError::Malformed,
    };
    let mut scheduler = Vec::new();
    meter.kernel(exact_ops::growth(
        &mut scheduler,
        evidence.scheduler.len(),
        meter,
    ))?;
    for (state, choice) in &evidence.scheduler {
        let choice = match choice {
            ProbabilisticSchedulerChoice::Deterministic(action) => {
                ProbabilisticSchedulerChoice::Deterministic(action.clone())
            }
            ProbabilisticSchedulerChoice::Randomized(distribution) => {
                let mut copied = Vec::new();
                meter.kernel(exact_ops::growth(&mut copied, distribution.len(), meter))?;
                for (action, weight) in distribution {
                    copied.push((action.clone(), meter.copy(weight)?));
                }
                ProbabilisticSchedulerChoice::Randomized(copied)
            }
        };
        scheduler.push((state.clone(), choice));
    }
    let mut paths = Vec::new();
    meter.kernel(exact_ops::growth(&mut paths, evidence.paths.len(), meter))?;
    for path in &evidence.paths {
        let mut steps = Vec::new();
        meter.kernel(exact_ops::growth(&mut steps, path.steps.len(), meter))?;
        for step in &path.steps {
            steps.push(copy_step(step, system, meter)?);
        }
        paths.push(crate::exact_probabilistic::ProbabilityWitnessPath { steps });
    }
    Ok(ProbabilisticCounterexample {
        item: evidence.item.clone(),
        binding: evidence.binding.clone(),
        instance: evidence.instance.clone(),
        initial: system
            .clone_state_within(&evidence.initial, identity, bounds, storage)
            .map_err(key)?,
        initial_key: evidence.initial_key.clone(),
        scheduler,
        paths,
        subsystem: evidence.subsystem.clone(),
    })
}

/// A bounded copy of one witness step under `meter`.
///
/// # Errors
/// The check's stop, or `Malformed` for a member the system cannot copy.
pub(in crate::probability_certificate) fn copy_step(
    step: &crate::exact_probabilistic::ProbabilityWitnessStep,
    system: &ModelSystem<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<crate::exact_probabilistic::ProbabilityWitnessStep, ProbabilityDocumentError> {
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let (bounds, storage) = (meter.bounds(), meter.storage());
    let key = |error: fsl_eval::simulation::model::ModelKeyError| match error {
        fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => meter.stop_record_error(stop),
        fsl_eval::simulation::model::ModelKeyError::KernelFailure(failure) => {
            meter.stop_error(failure.0)
        }
        _ => ProbabilityDocumentError::Malformed,
    };
    let draw = match step.draw.as_deref() {
        None => None,
        Some(values) => {
            let mut copied = Vec::new();
            meter.kernel(exact_ops::growth(&mut copied, values.len(), meter))?;
            for value in values {
                copied.push(meter.kernel(value.checked_copy(bounds))?);
            }
            Some(copied)
        }
    };
    Ok(crate::exact_probabilistic::ProbabilityWitnessStep {
        choice: step.choice.clone(),
        action: step
            .action
            .as_ref()
            .map(|action| system.clone_scheduled_identity_within(action, identity, bounds, storage))
            .transpose()
            .map_err(key)?,
        transition: step
            .transition
            .as_ref()
            .map(|transition| system.clone_transition_within(transition, identity, bounds, storage))
            .transpose()
            .map_err(key)?,
        draw,
        post: system
            .clone_state_within(&step.post, identity, bounds, storage)
            .map_err(key)?,
        post_key: step.post_key.clone(),
        resolved: step.resolved.clone(),
        elapsed: meter.copy(&step.elapsed)?,
    })
}

/// A bounded copy of an undefined-read witness under `meter`, as
/// [`copy_evidence`] copies its path.
///
/// # Errors
/// The check's stop, or `Malformed` for a member the system cannot copy.
pub(in crate::probability_certificate) fn copy_undefined(
    witness: &ProbabilityUndefinedWitness,
    system: &ModelSystem<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityUndefinedWitness, ProbabilityDocumentError> {
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let site = &witness.evaluation.site;
    let time = match &site.time {
        None => None,
        Some(point) => {
            let mut clocks = Vec::new();
            meter.kernel(exact_ops::growth(&mut clocks, point.clocks.len(), meter))?;
            for clock in &point.clocks {
                clocks.push(meter.copy(clock)?);
            }
            Some(Box::new(
                fsl_replay_base::model_check::counterexample::TimedPoint {
                    stamp: meter.copy(&point.stamp)?,
                    clocks,
                },
            ))
        }
    };
    let transition = site
        .transition
        .as_ref()
        .map(|transition| {
            system.clone_transition_within(transition, identity, meter.bounds(), meter.storage())
        })
        .transpose()
        .map_err(|error| match error {
            fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                meter.stop_record_error(stop)
            }
            fsl_eval::simulation::model::ModelKeyError::KernelFailure(failure) => {
                meter.stop_error(failure.0)
            }
            _ => ProbabilityDocumentError::Malformed,
        })?;
    Ok(ProbabilityUndefinedWitness {
        path: copy_evidence(&witness.path, system, meter)?,
        evaluation: fsl_replay_base::model_check::counterexample::UndefinedEvaluation {
            site: fsl_replay_base::model_check::counterexample::UndefinedSite {
                position: site.position,
                state_key: site.state_key.clone(),
                locus: site.locus.clone(),
                transition,
                time,
            },
            cause: witness.evaluation.cause.clone(),
        },
        product_state: witness.product_state.clone(),
    })
}

impl ReproducedProbabilityWitness {
    /// The reproduction of a path-set refutation whose mass the checker
    /// recomputed itself.
    pub(in crate::probability_certificate) fn reproduced(
        evidence: ProbabilisticCounterexample,
        mass: Rational,
    ) -> Self {
        Self {
            evidence,
            mass: Some(mass),
            undefined: None,
        }
    }

    #[implements("FR-875-AC-9", "FR-875-AC-10")]
    pub(crate) fn reproduced_undefined(
        evidence: ProbabilisticCounterexample,
        witness: ProbabilityUndefinedWitness,
    ) -> Self {
        Self {
            evidence,
            mass: None,
            undefined: Some(Box::new(witness)),
        }
    }
}

/// A refutation reproduced by the qualified core. No caller can construct it.
#[derive(Debug)]
pub struct ReproducedProbabilityWitness {
    evidence: ProbabilisticCounterexample,
    mass: Option<Rational>,
    undefined: Option<Box<ProbabilityUndefinedWitness>>,
}

impl ReproducedProbabilityWitness {
    /// The independently reproduced undefined evaluation, when this is an undefined path.
    pub fn undefined(&self) -> Option<&ProbabilityUndefinedWitness> {
        self.undefined.as_deref()
    }
    /// The independently recomputed path-set mass, when this reproduction
    /// establishes one. Undefined-read witnesses have no path-set mass.
    #[implements("FR-875-AC-9", "FR-875-AC-10")]
    pub fn mass(&self) -> Option<&Rational> {
        self.mass.as_ref()
    }
    /// The evidence bound to this reproduction.
    pub fn evidence(&self) -> &ProbabilisticCounterexample {
        &self.evidence
    }

    /// Retain just the concrete finding when the check establishes the
    /// ordinary answer and independent evidence was not requested.
    pub fn into_evidence(self) -> ProbabilisticCounterexample {
        self.evidence
    }
}

/// A completed replay either reproduces a refutation or disagrees with it.
#[derive(Debug)]
pub enum ProbabilityWitnessReplay {
    /// All semantic and threshold checks passed.
    Reproduced(Box<ReproducedProbabilityWitness>),
    /// The path set does not establish a strict refutation.
    Parity,
}

fn validate_randomized_entry(
    distribution: &[(ProductAction, Rational)],
    enabled: &[ProductAction],
    max_rational_bits: u64,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<(), ProbabilityWitnessError> {
    // One encoding per choice: a single certain choice is a deterministic entry.
    if distribution.len() < 2 {
        return Err(ProbabilityWitnessError::Refused);
    }
    let zero = meter.integer(0)?;
    let mut total = meter.integer(0)?;
    let mut seen = Vec::new();
    for (action, weight) in distribution {
        check_bits(weight, max_rational_bits)?;
        if meter.le(weight, &zero)? || seen.contains(&action) || !enabled.contains(action) {
            return Err(ProbabilityWitnessError::Refused);
        }
        seen.push(action);
        total = bounded::arithmetic(
            filament_exact::RationalArithmetic::Add(&total, weight),
            meter,
            cancel,
        )?;
        check_bits(&total, max_rational_bits)?;
    }
    if total != meter.integer(1)? {
        return Err(ProbabilityWitnessError::Refused);
    }
    Ok(())
}

#[cfg(test)]
mod randomized_entry_tests {
    use super::*;

    fn q(n: i64, d: i64) -> Rational {
        fsl_replay_base::test_support::fixture_rational(n, d)
    }

    const BITS: u64 = 64;

    fn check(
        distribution: &[(ProductAction, Rational)],
        enabled: &[ProductAction],
        max_bits: u64,
    ) -> Result<(), ProbabilityWitnessError> {
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 1_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 1_000_000,
            state_edge_visits: 1_000_000,
        };
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let meter = ProbabilityCheck::start(&bounds);
        validate_randomized_entry(distribution, enabled, max_bits, &meter, &cancel)
    }

    fn both() -> Vec<ProductAction> {
        vec![ProductAction::TerminalStutter, ProductAction::UnitDelay]
    }

    fn refused(result: Result<(), ProbabilityWitnessError>) -> bool {
        matches!(result, Err(ProbabilityWitnessError::Refused))
    }

    #[test]
    fn randomized_entry_accepts_enabled_positive_unit_distribution() {
        let distribution = vec![
            (ProductAction::TerminalStutter, q(1, 3)),
            (ProductAction::UnitDelay, q(2, 3)),
        ];
        assert!(check(&distribution, &both(), BITS).is_ok());
    }

    #[test]
    fn randomized_entry_rejects_empty_distribution() {
        assert!(refused(check(&[], &both(), BITS)));
    }

    #[test]
    fn randomized_entry_rejects_a_single_certain_choice() {
        let distribution = vec![(ProductAction::TerminalStutter, q(1, 1))];
        assert!(refused(check(&distribution, &both(), BITS)));
    }

    #[test]
    fn randomized_entry_rejects_duplicate_action() {
        let distribution = vec![
            (ProductAction::TerminalStutter, q(1, 2)),
            (ProductAction::TerminalStutter, q(1, 2)),
        ];
        assert!(refused(check(&distribution, &both(), BITS)));
    }

    #[test]
    fn randomized_entry_rejects_sum_above_one() {
        let distribution = vec![
            (ProductAction::TerminalStutter, q(2, 3)),
            (ProductAction::UnitDelay, q(2, 3)),
        ];
        assert!(refused(check(&distribution, &both(), BITS)));
    }

    #[test]
    fn randomized_entry_rejects_sum_below_one() {
        let distribution = vec![
            (ProductAction::TerminalStutter, q(1, 3)),
            (ProductAction::UnitDelay, q(1, 3)),
        ];
        assert!(refused(check(&distribution, &both(), BITS)));
    }

    #[test]
    fn randomized_entry_rejects_non_enabled_action() {
        let distribution = vec![
            (ProductAction::TerminalStutter, q(1, 2)),
            (ProductAction::UnitDelay, q(1, 2)),
        ];
        assert!(refused(check(
            &distribution,
            &[ProductAction::TerminalStutter],
            BITS
        )));
    }

    #[test]
    fn randomized_entry_rejects_zero_weight() {
        let distribution = vec![
            (ProductAction::TerminalStutter, q(0, 1)),
            (ProductAction::UnitDelay, q(1, 1)),
        ];
        assert!(refused(check(&distribution, &both(), BITS)));
    }

    #[test]
    fn randomized_entry_rejects_negative_weight() {
        let distribution = vec![
            (ProductAction::TerminalStutter, q(-1, 2)),
            (ProductAction::UnitDelay, q(3, 2)),
        ];
        assert!(refused(check(&distribution, &both(), BITS)));
    }

    #[test]
    fn randomized_entry_refuses_an_over_limit_weight_by_the_bit_limit() {
        let huge = fsl_replay_base::test_support::fixture_rational(1_i128, 10_i128.pow(30));
        let distribution = vec![
            (ProductAction::TerminalStutter, huge),
            (ProductAction::UnitDelay, q(1, 2)),
        ];
        assert!(matches!(
            check(&distribution, &both(), BITS),
            Err(ProbabilityWitnessError::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                ..
            })
        ));
    }
}

impl From<super::bounded_monitor::MonitorError> for ProbabilityWitnessError {
    fn from(error: super::bounded_monitor::MonitorError) -> Self {
        bounded::monitor_error(error)
    }
}

/// Observation points of actual semantic work, for cancellation regression tests.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilityWitnessSemanticPhase {
    /// The original graph is about to call the semantic operation/workload owner.
    ExpansionEntered,
    /// That semantic call returned without observing cancellation.
    ExpansionReturned,
    /// A direct state predicate is about to enter its qualified evaluator.
    PredicateEntered,
    /// That predicate call returned without observing cancellation.
    PredicateReturned,
    /// Independent path replay is entering its actual operation/workload call.
    StepEntered,
    /// That path-step call returned without observing cancellation.
    StepReturned,
    /// A finite timed subsystem passed its checks, before the final token poll.
    SubsystemFinalPoll,
}

/// The witness replay of a system the checker itself built (a subject): the
/// package-identity guards of the free entries are redundant there because the
/// subject owns the one package its system was built from.
#[implements("FR-203-AC-32")]
#[allow(clippy::too_many_arguments)]
pub(in crate::probability_certificate) fn replay_witness_owned(
    system: &ModelSystem<'_>,
    item: &ObligationIdentity,
    witness: &ProbabilisticCounterexample,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
    #[cfg(feature = "test-support")] observe: &mut dyn FnMut(ProbabilityWitnessSemanticPhase),
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    poll_cancel(cancel)?;
    replay_probabilistic_witness_impl(
        system
            .input()
            .source_probabilistic
            .ok_or(ProbabilityWitnessError::Refused)?,
        system,
        item,
        witness,
        limits,
        cancel,
        work,
        #[cfg(feature = "test-support")]
        observe,
    )
}

/// Whether the claim's subject has no timed model. Placing the timed subject
/// under the caller's check may stop; that stop is the error, never `false`.
fn untimed(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<bool, ProbabilityWitnessError> {
    let own_bounds = ProbabilityBounds::new(&ProbabilityDocumentLimits::for_exact(limits), cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let placed = TimedSystem::for_subject(system, claim.subject(), &meter.ctx());
        match placed {
            Err(TimedSubjectRefusal::NoTimedModel { .. }) => Ok(true),
            Err(TimedSubjectRefusal::Construction(stop)) => match stop {
                fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                    Err(meter.stop_record_error(record).into())
                }
                fsl_eval::simulation::ExpansionFailure::Allocation { .. }
                | fsl_eval::simulation::ExpansionFailure::Fault(_)
                | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => Ok(false),
            },
            Err(TimedSubjectRefusal::Cancelled(cause)) => {
                Err(ProbabilityDocumentError::Cancelled(cause).into())
            }
            _ => Ok(false),
        }
    })
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-202-AC-47", "FR-203-AC-32", "FR-204-AC-1", "FR-204-AC-5")]
#[implements("FR-1042-AC-11", "FR-202-AC-3")]
#[implements("FR-196-AC-15", "FR-204-AC-46", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
#[implements("FR-877-AC-14", "FR-877-AC-18", "FR-875-AC-11")]
fn replay_probabilistic_witness_impl(
    probabilistic: &filament_checked::model::probabilistic::CheckedProbabilisticModel,
    system: &ModelSystem<'_>,
    item: &ObligationIdentity,
    witness: &ProbabilisticCounterexample,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
    #[cfg(feature = "test-support")] observe: &mut dyn FnMut(ProbabilityWitnessSemanticPhase),
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    poll_cancel(cancel)?;
    if item != &witness.item {
        return Err(ProbabilityWitnessError::Refused);
    }
    let claim = bind_claim(probabilistic.claims(), item, cancel).map_err(|error| match error {
        ExactProbabilityGraphError::ClaimNotBound => ProbabilityWitnessError::Refused,
        _ => ProbabilityWitnessError::Graph(error),
    })?;
    // General conditional subsystems reconstruct original Each history and
    // bind the failing instance before strict scalar refutation. Other Each
    // witnesses retain their dedicated profile-specific replay entry.
    if let Some(subsystem) = &witness.subsystem {
        let document_limits = ProbabilityDocumentLimits::for_exact(limits);
        if super::document::general_long_run::owns(subsystem.as_bytes(), document_limits, cancel)? {
            return super::document::general_long_run::replay(
                system,
                witness,
                document_limits,
                cancel,
                work,
            );
        }
    }
    let timed = super::document::is_timed_witness_claim(system, claim, limits, cancel, work)?;
    // An `on each` bounded timed Steps claim is replayed by the window
    // checker, which independently rebuilds its per-instance product.
    if witness.instance.is_some() && !(timed && super::document::is_window_claim(claim)) {
        return Err(ProbabilityWitnessError::Refused);
    }
    if witness.subsystem.is_some() {
        if matches!(claim.form(), ProbForm::MeanTime { .. }) {
            return super::document::replay_mean_subsystem(
                system,
                claim,
                witness,
                limits,
                cancel,
                work,
                #[cfg(feature = "test-support")]
                observe,
            );
        }
        if super::document::is_elapsed_quantile_claim(claim) && timed {
            return super::document::replay_elapsed_subsystem(
                system, claim, witness, limits, cancel, work,
            );
        }
        // A time-window measure's subsystem is its timed-product document.
        if super::document::is_window_claim(claim) && timed {
            return super::document::replay_window_subsystem(
                system, claim, witness, limits, cancel, work,
            );
        }
        return if matches!(claim.form(), ProbForm::MeanOfFraction { .. }) {
            measure::replay_subsystem(system, claim, witness, limits, cancel, work)
        } else {
            subsystem::replay(system, claim, witness, limits, cancel, work)
        };
    }
    if timed {
        return super::document::replay_timed_witness(system, claim, witness, limits, cancel, work);
    }
    if fsl_semantics::check::claim_bounded_measure(claim) {
        return measure::replay(system, claim, witness, limits, cancel, work);
    }
    if matches!(claim.form(), ProbForm::Probability { .. }) {
        return bounded::replay(system, claim, witness, limits, cancel, work);
    }
    let ProbForm::Reach { bound, target } = &claim.form() else {
        return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into());
    };
    let fair_unbounded_eventual = !claim.fairness().is_empty()
        && matches!(target, ReachTarget::Eventually(_))
        && fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            == Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace);
    if !matches!(target, ReachTarget::Eventually(_))
        && fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            != Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace)
        || !claim.fairness().is_empty() && !fair_unbounded_eventual
    {
        return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into());
    }
    match bound {
        Bound::AtLeast(threshold) | Bound::AtMost(threshold) => {
            check_bits(threshold, limits.max_rational_bits)?
        }
    }
    if !untimed(system, claim, limits, cancel, work)? {
        return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into());
    }
    let own_bounds = ProbabilityBounds::new(&ProbabilityDocumentLimits::for_exact(limits), cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let bindings =
            claim_bindings(system, claim, meter.bounds(), meter.storage()).map_err(|error| {
                match error {
                    ExactProbabilityGraphError::NativeConstruction(
                        fsl_eval::simulation::ExpansionFailure::Stopped(record),
                    ) => ProbabilityWitnessError::from(meter.stop_record_error(record)),
                    other => ProbabilityWitnessError::Graph(other),
                }
            })?;
        let reference = match witness.binding.as_ref() {
            Some(reference)
                if bindings
                    .iter()
                    .any(|binding| &binding.reference == reference) =>
            {
                Some(reference)
            }
            None if bindings.is_empty() => None,
            _ => return Err(ProbabilityWitnessError::Refused),
        };
        let mut model_states = BTreeMap::new();
        let graph_storage = std::cell::RefCell::new(0u64);
        let key_error = std::cell::RefCell::new(None);
        let mut issue = None;
        let graph = enumerate_model_graph_with_keys_and_reservation(
            system,
            None::<&filament_checked::model::probabilistic::CheckedPredicate>,
            reference,
            None,
            limits.model.limits.max_states,
            limits.model.limits.max_transitions,
            cancel,
            meter,
            false,
            &|state| {
                key_of(system, reference, state, limits, cancel, meter).map_err(|error| {
                    *key_error.borrow_mut() = Some(error);
                    ExactProbabilityGraphError::ExpansionRefused
                })
            },
            &mut |bytes| {
                bounded::retain(bytes, &mut graph_storage.borrow_mut(), limits).map_err(|error| {
                    *key_error.borrow_mut() = Some(error);
                    ExactProbabilityGraphError::ExpansionRefused
                })
            },
            #[cfg(feature = "test-support")]
            observe,
            &mut |key, state| {
                bounded::visit(meter, cancel).map_err(|error| {
                    *key_error.borrow_mut() = Some(error);
                    ExactProbabilityGraphError::ExpansionRefused
                })?;
                bounded::retain(
                    key.as_bytes().len().saturating_mul(2),
                    &mut graph_storage.borrow_mut(),
                    limits,
                )
                .map_err(|error| {
                    *key_error.borrow_mut() = Some(error);
                    ExactProbabilityGraphError::ExpansionRefused
                })?;
                let copy = system
                    .clone_state_within(
                        state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        meter.bounds(),
                        meter.storage(),
                    )
                    .map_err(|error| {
                        *key_error.borrow_mut() = Some(meter.key_refusal(error).into());
                        ExactProbabilityGraphError::ExpansionRefused
                    })?;
                model_states.insert(key.clone(), copy);
                Ok(())
            },
            &mut |failure| {
                issue = Some(failure);
            },
        )
        .map_err(|error| {
            if let Some(error) = key_error.borrow_mut().take() {
                return error;
            }
            let error = match error {
                ExactProbabilityGraphError::NativeConstruction(
                    fsl_eval::simulation::ExpansionFailure::Stopped(record),
                ) => return ProbabilityWitnessError::from(meter.stop_record_error(record)),
                other => other,
            };
            issue.map_or(ProbabilityWitnessError::Graph(error), |issue| {
                build_issue_error(issue, meter)
            })
        })?;
        let mut storage = graph_storage.into_inner();
        // Kahn's checker retains an indegree map, ready set, and output keys.
        for key in graph.states.keys() {
            poll_cancel(cancel)?;
            bounded::retain(
                key.as_bytes()
                    .len()
                    .saturating_mul(3)
                    .saturating_add(std::mem::size_of::<ProbabilityProductKey>().saturating_mul(3)),
                &mut storage,
                limits,
            )?;
        }
        // A fair unbounded eventual witness may traverse a cyclic model graph;
        // the independently rebuilt bottom components below establish fairness.
        if !fair_unbounded_eventual {
            topological_order(&graph, cancel)?;
        }
        let initials =
            system
                .try_initial(&mut meter.ctx_mut())
                .map_err(|failure| match failure {
                    fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                        ProbabilityWitnessError::from(meter.stop_record_error(record))
                    }
                    failure => expansion(failure, meter),
                })?;
        if initials.is_empty() {
            return Err(ExactProbabilityGraphError::NoInitialState.into());
        }
        let mut initial = None;
        for candidate in &initials {
            if key_of(system, reference, candidate, limits, cancel, meter)? == witness.initial_key {
                initial = Some(candidate);
                break;
            }
        }
        let initial = initial.ok_or(ProbabilityWitnessError::Refused)?;
        if key_of(system, reference, initial, limits, cancel, meter)? != witness.initial_key
            || key_of(system, reference, &witness.initial, limits, cancel, meter)?
                != witness.initial_key
            || initial.anchor() != witness.initial.anchor()
            || initial.reached_by() != witness.initial.reached_by()
        {
            return Err(ProbabilityWitnessError::Refused);
        }
        if u64::try_from(witness.paths.len()).unwrap_or(u64::MAX) > limits.max_witness_paths {
            return Err(ProbabilityWitnessError::Limit {
                limit: ModelCheckLimit::ExactProbMaxWitnessPaths,
                value: limits.max_witness_paths,
            });
        }
        if witness.scheduler.len() > limits.model.limits.max_states {
            return Err(ExactProbabilityGraphError::LimitReached.into());
        }
        let workload = match &claim.scheduler() {
            ProbScheduler::Every => None,
            ProbScheduler::Workload(name) => Some(
                system
                    .input()
                    .probabilistic
                    .workload(name)
                    .ok_or(ProbabilityWitnessError::Refused)?,
            ),
        };
        if workload.is_some() && !witness.scheduler.is_empty() {
            return Err(ProbabilityWitnessError::Refused);
        }
        let mut scheduler = BTreeMap::new();
        let mut previous = None;
        for (key, entry) in &witness.scheduler {
            poll_cancel(cancel)?;
            if previous.is_some_and(|previous| previous >= key) || !graph.states.contains_key(key) {
                return Err(ProbabilityWitnessError::Refused);
            }
            previous = Some(key);
            let state = model_states
                .get(key)
                .ok_or(ProbabilityWitnessError::Refused)?;
            let enabled = system
                .actions(state, &mut meter.ctx_mut())
                .map_err(|stop| cancelled_expansion(stop, cancel, meter))?
                .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
            // An identity with no schedule is not an enabled choice; it never refuses the entry itself.
            let enabled_actions: Vec<ProductAction> = enabled
                .iter()
                .filter_map(|candidate| crate::Schedule::of(system, &candidate.identity).ok())
                .map(ProductAction::Identity)
                .collect();
            match entry {
                ProbabilisticSchedulerChoice::Deterministic(action) => {
                    if !enabled_actions.contains(action) {
                        return Err(ProbabilityWitnessError::Refused);
                    }
                    let bytes = action
                        .to_bytes()
                        .map_err(|_| ProbabilityWitnessError::Refused)?;
                    bounded::retain(
                        key.as_bytes().len().saturating_add(bytes.len()),
                        &mut storage,
                        limits,
                    )?;
                }
                ProbabilisticSchedulerChoice::Randomized(distribution) => {
                    // Randomized policies belong to claims with a fairness set (FR-202).
                    if claim.fairness().is_empty() {
                        return Err(ProbabilityWitnessError::Refused);
                    }
                    validate_randomized_entry(
                        distribution,
                        &enabled_actions,
                        limits.max_rational_bits,
                        meter,
                        cancel,
                    )?;
                    for (action, _) in distribution {
                        let bytes = action
                            .to_bytes()
                            .map_err(|_| ProbabilityWitnessError::Refused)?;
                        bounded::retain(
                            key.as_bytes().len().saturating_add(bytes.len()),
                            &mut storage,
                            limits,
                        )?;
                    }
                }
            }
            scheduler.insert(key, entry);
        }
        if !claim.fairness().is_empty()
            && !witness_is_fair(
                system,
                claim,
                target,
                reference,
                &graph,
                &model_states,
                &scheduler,
                &witness.initial_key,
                limits,
                cancel,
                meter,
                &mut storage,
            )?
        {
            // FR-202: an unfair witness settles `inconclusive`, `replay-parity`.
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        let mut transitions = 0usize;
        let mut mass = meter.integer(0)?;
        let mut replayed: Vec<&ProbabilityWitnessPath> = Vec::new();
        for path in &witness.paths {
            poll_cancel(cancel)?;
            let mut state = system
                .clone_state_within(
                    initial,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    meter.bounds(),
                    meter.storage(),
                )
                .map_err(|error| ProbabilityWitnessError::from(meter.key_refusal(error)))?;
            let mut probability = meter.integer(1)?;

            for step in &path.steps {
                poll_cancel(cancel)?;
                transitions = transitions
                    .checked_add(1)
                    .ok_or(ExactProbabilityGraphError::TooManyEdges)?;
                if transitions > limits.model.limits.max_transitions {
                    return Err(ExactProbabilityGraphError::EdgeLimitReached.into());
                }
                let key = key_of(system, reference, &state, limits, cancel, meter)?;
                let terminal = graph
                    .states
                    .get(&key)
                    .ok_or(ProbabilityWitnessError::Refused)?
                    .choices
                    .is_empty();
                if outcome(
                    system,
                    target,
                    reference,
                    &state,
                    terminal,
                    cancel,
                    meter,
                    #[cfg(feature = "test-support")]
                    observe,
                )?
                .is_some()
                {
                    return Ok(ProbabilityWitnessReplay::Parity);
                }
                let ProductAction::Identity(schedule) = &step.choice else {
                    return Err(ProbabilityWitnessError::Refused);
                };
                let (Some(step_action), Some(step_transition), Some(step_draw)) =
                    (&step.action, &step.transition, &step.draw)
                else {
                    return Err(ProbabilityWitnessError::Refused);
                };
                let scheduler_weight = match scheduler.get(&key) {
                    Some(ProbabilisticSchedulerChoice::Deterministic(action))
                        if action == &step.choice =>
                    {
                        Some(meter.integer(1)?)
                    }
                    Some(ProbabilisticSchedulerChoice::Randomized(distribution)) => distribution
                        .iter()
                        .find(|(action, _)| action == &step.choice)
                        .map(|(_, weight)| meter.copy(weight))
                        .transpose()?,
                    Some(_) => None,
                    None if workload.is_some() => Some(meter.integer(1)?),
                    None => None,
                };
                if !step.elapsed.is_zero()
                    || crate::Schedule::of(system, step_action).as_ref() != Ok(schedule)
                    || scheduler_weight.is_none()
                {
                    return Err(ProbabilityWitnessError::Refused);
                }
                let mut found = None;
                if let Some(workload) = workload {
                    #[cfg(feature = "test-support")]
                    observe(ProbabilityWitnessSemanticPhase::StepEntered);
                    let candidates = system.weighted_steps(&state, workload, &mut meter.ctx_mut());
                    #[cfg(feature = "test-support")]
                    if cancel.tripped().is_none() {
                        observe(ProbabilityWitnessSemanticPhase::StepReturned);
                    }
                    for candidate in candidates
                        .map_err(|stop| cancelled_expansion(stop, cancel, meter))?
                        .map_err(|_| ExactProbabilityGraphError::UnsupportedDraw)?
                    {
                        poll_cancel(cancel)?;
                        if candidate.identity.as_ref() == Some(step_action)
                            && candidate.transition
                                == TransitionId::Operation(step_transition.clone())
                            && same_values(&candidate.random, step_draw)
                            && key_of(system, reference, &candidate.post, limits, cancel, meter)?
                                == step.post_key
                        {
                            found = Some((candidate.probability, candidate.post));
                            break;
                        }
                    }
                } else {
                    #[cfg(feature = "test-support")]
                    observe(ProbabilityWitnessSemanticPhase::StepEntered);
                    let actions = system.actions(&state, &mut meter.ctx_mut());
                    #[cfg(feature = "test-support")]
                    if cancel.tripped().is_none() {
                        observe(ProbabilityWitnessSemanticPhase::StepReturned);
                    }
                    for action in actions
                        .map_err(|stop| cancelled_expansion(stop, cancel, meter))?
                        .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?
                    {
                        poll_cancel(cancel)?;
                        if action.identity != *step_action {
                            continue;
                        }
                        for draw in action.draws {
                            poll_cancel(cancel)?;
                            if !same_values(&draw.random, step_draw) {
                                continue;
                            }
                            if draw.successors.len() != 1 {
                                return Err(ExactProbabilityGraphError::UnsupportedDraw.into());
                            }
                            for (transition, post) in draw.successors {
                                if transition == *step_transition
                                    && key_of(system, reference, &post, limits, cancel, meter)?
                                        == step.post_key
                                {
                                    found = Some((meter.copy(&draw.probability)?, post));
                                }
                            }
                        }
                    }
                }
                let Some((step_mass, post)) = found else {
                    return Err(ProbabilityWitnessError::Refused);
                };
                if meter.le(&step_mass, &meter.integer(0)?)?
                    || key_of(system, reference, &step.post, limits, cancel, meter)?
                        != step.post_key
                    || post.anchor() != step.post.anchor()
                    || post.reached_by() != step.post.reached_by()
                {
                    return Err(ProbabilityWitnessError::Refused);
                }
                check_bits(&step_mass, limits.max_rational_bits)?;
                {
                    let weight = scheduler_weight
                        .as_ref()
                        .ok_or(ProbabilityWitnessError::Refused)?;
                    probability = bounded::arithmetic(
                        filament_exact::RationalArithmetic::Multiply(&probability, weight),
                        meter,
                        cancel,
                    )?;
                    check_bits(&probability, limits.max_rational_bits)?;
                }
                probability = bounded::arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&probability, &step_mass),
                    meter,
                    cancel,
                )?;
                check_bits(&probability, limits.max_rational_bits)?;

                state = post;
            }
            let key = key_of(system, reference, &state, limits, cancel, meter)?;
            let terminal = graph
                .states
                .get(&key)
                .ok_or(ProbabilityWitnessError::Refused)?
                .choices
                .is_empty();
            let accepting = matches!(
                (
                    bound,
                    outcome(
                        system,
                        target,
                        reference,
                        &state,
                        terminal,
                        cancel,
                        meter,
                        #[cfg(feature = "test-support")]
                        observe
                    )?
                ),
                (Bound::AtMost(_), Some(true)) | (Bound::AtLeast(_), Some(false))
            );

            if !accepting {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            for previous in &replayed {
                poll_cancel(cancel)?;
                let mut prefix = true;
                for (a, b) in previous.steps.iter().zip(&path.steps) {
                    bounded::visit(meter, cancel)?;
                    if a.action != b.action
                        || a.transition != b.transition
                        || a.post_key != b.post_key
                        || !same_draw(&a.draw, &b.draw)
                    {
                        prefix = false;
                        break;
                    }
                }
                if prefix {
                    return Ok(ProbabilityWitnessReplay::Parity);
                }
            }
            bounded::retain(
                std::mem::size_of::<&ProbabilityWitnessPath>(),
                &mut storage,
                limits,
            )?;
            replayed
                .try_reserve(1)
                .map_err(|_| ProbabilityWitnessError::Limit {
                    limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                    value: limits.document.storage_bytes,
                })?;
            replayed.push(path);
            mass = bounded::arithmetic(
                filament_exact::RationalArithmetic::Add(&mass, &probability),
                meter,
                cancel,
            )?;
            check_bits(&mass, limits.max_rational_bits)?;
        }
        let threshold = match bound {
            Bound::AtMost(threshold) => meter.copy(threshold)?,
            Bound::AtLeast(threshold) => bounded::arithmetic(
                filament_exact::RationalArithmetic::Subtract(&meter.integer(1)?, threshold),
                meter,
                cancel,
            )?,
        };
        if meter.le(&mass, &threshold)? {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        let evidence = copy_evidence(witness, system, meter)?;
        poll_cancel(cancel)?;
        Ok(ProbabilityWitnessReplay::Reproduced(Box::new(
            ReproducedProbabilityWitness {
                evidence,
                mass: Some(mass),
                undefined: None,
            },
        )))
    })
}

#[cfg(test)]
mod fair_component_tests {
    use super::*;
    use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
    use ix_trace_rs::trace;

    type Node = FairNode<u8>;

    fn node(enabled: &[(u8, &str)], support: &[u8], successors: &[usize], escapes: bool) -> Node {
        FairNode {
            enabled: enabled
                .iter()
                .map(|(id, op)| (*id, (*op).to_owned()))
                .collect(),
            support: support.to_vec(),
            successors: successors.to_vec(),
            escapes,
        }
    }

    fn fair(
        nodes: &[Node],
        kind: FairnessKind,
        granularity: FairnessGranularity,
        operation: &str,
    ) -> bool {
        bottom_components_are_fair(
            nodes,
            &[(kind, granularity, operation.to_owned())],
            &mut || Ok(()),
        )
        .expect("the fairness walk completes")
    }

    /// A two-state bottom component that cycles on `a` while `b` stays enabled
    /// at both states and is never taken: weak fairness to `b` fails.
    fn a_loop_ignoring_b() -> Vec<Node> {
        vec![
            node(&[(1, "a"), (2, "b")], &[1], &[1], false),
            node(&[(1, "a"), (2, "b")], &[1], &[0], false),
        ]
    }

    #[trace("FSpec-TC-364", "FSpec-FR-413-AC-5", "FR-202-AC-3")]
    #[test]
    fn an_unfair_nontrivial_bottom_component_is_not_fair() {
        let nodes = a_loop_ignoring_b();
        assert!(!fair(
            &nodes,
            FairnessKind::Weak,
            FairnessGranularity::Whole,
            "b"
        ));
        assert!(!fair(
            &nodes,
            FairnessKind::Strong,
            FairnessGranularity::Whole,
            "b"
        ));
        assert!(!fair(
            &nodes,
            FairnessKind::Weak,
            FairnessGranularity::Each,
            "b"
        ));
    }

    #[trace("FSpec-TC-364", "FSpec-FR-413-AC-5", "FR-200-AC-4")]
    #[test]
    fn a_component_that_takes_the_operation_or_cannot_enable_it_is_fair() {
        let nodes = a_loop_ignoring_b();
        // `a` is taken inside the component.
        assert!(fair(
            &nodes,
            FairnessKind::Weak,
            FairnessGranularity::Whole,
            "a"
        ));
        // An operation enabled nowhere is vacuously fair.
        assert!(fair(
            &nodes,
            FairnessKind::Strong,
            FairnessGranularity::Whole,
            "c"
        ));
        // Weak fairness needs enabledness at every member: `b` disabled at one
        // member of the component leaves a weak constraint satisfied.
        let partly = vec![
            node(&[(1, "a"), (2, "b")], &[1], &[1], false),
            node(&[(1, "a")], &[1], &[0], false),
        ];
        assert!(fair(
            &partly,
            FairnessKind::Weak,
            FairnessGranularity::Whole,
            "b"
        ));
        assert!(!fair(
            &partly,
            FairnessKind::Strong,
            FairnessGranularity::Whole,
            "b"
        ));
    }

    #[trace("FSpec-TC-364", "FSpec-FR-413-AC-5")]
    #[test]
    fn a_component_with_an_exit_is_not_bottom_and_is_not_checked() {
        let mut nodes = a_loop_ignoring_b();
        nodes[1].escapes = true;
        assert!(fair(
            &nodes,
            FairnessKind::Weak,
            FairnessGranularity::Whole,
            "b"
        ));
    }

    #[trace("FSpec-TC-364", "FSpec-FR-413-AC-5")]
    #[test]
    fn each_granularity_checks_every_enabled_identity() {
        // Identity 2 of `b` is taken, identity 3 of `b` is enabled and never taken.
        let nodes = vec![
            node(&[(1, "a"), (2, "b"), (3, "b")], &[2], &[1], false),
            node(&[(1, "a"), (2, "b"), (3, "b")], &[2], &[0], false),
        ];
        assert!(fair(
            &nodes,
            FairnessKind::Weak,
            FairnessGranularity::Whole,
            "b"
        ));
        assert!(!fair(
            &nodes,
            FairnessKind::Weak,
            FairnessGranularity::Each,
            "b"
        ));
    }
}

/// One state of the chain a randomized witness induces on its evidence.
struct FairNode<S = crate::Schedule> {
    /// Enabled scheduled identities with their operation text.
    enabled: Vec<(S, String)>,
    /// The identities the entry gives positive probability.
    support: Vec<S>,
    /// Successor nodes.
    successors: Vec<usize>,
    /// Whether a positive-probability step leaves the evidence's states.
    escapes: bool,
}

/// FS-9 / FR-202: every bottom strongly connected component of the chain the
/// witness scheduler induces on the evidence's states meets FR-406's
/// fair-end-component condition. A reached state with no entry, or a
/// scheduler outside the enabled identities, is not a fair witness.
#[allow(clippy::too_many_arguments)]
fn witness_is_fair(
    system: &ModelSystem<'_>,
    claim: &filament_checked::model::probabilistic::CheckedProbabilisticClaim,
    target: &ReachTarget,
    reference: Option<&ObjectReference>,
    graph: &CheckerGraph,
    model_states: &BTreeMap<ProbabilityProductKey, ModelSimState>,
    scheduler: &BTreeMap<&ProbabilityProductKey, &ProbabilisticSchedulerChoice>,
    initial_key: &ProbabilityProductKey,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<bool, ProbabilityWitnessError> {
    let is_leaf = |key: &ProbabilityProductKey| -> Result<bool, ProbabilityWitnessError> {
        let terminal = graph
            .states
            .get(key)
            .ok_or(ProbabilityWitnessError::Refused)?
            .choices
            .is_empty();
        let state = model_states
            .get(key)
            .ok_or(ProbabilityWitnessError::Refused)?;
        Ok(outcome(
            system,
            target,
            reference,
            state,
            terminal,
            cancel,
            meter,
            #[cfg(feature = "test-support")]
            &mut |_| {},
        )?
        .is_some())
    };
    if is_leaf(initial_key)? {
        return Ok(true);
    }
    let mut index: BTreeMap<ProbabilityProductKey, usize> = BTreeMap::new();
    let mut nodes: Vec<FairNode> = Vec::new();
    let mut queue = std::collections::VecDeque::new();
    index.insert(initial_key.clone(), 0);
    queue.push_back(initial_key.clone());
    while let Some(key) = queue.pop_front() {
        poll_cancel(cancel)?;
        bounded::visit(meter, cancel)?;
        bounded::retain(
            key.as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<FairNode>()),
            storage,
            limits,
        )?;
        let Some(entry) = scheduler.get(&key) else {
            return Ok(false);
        };
        let state = model_states
            .get(&key)
            .ok_or(ProbabilityWitnessError::Refused)?;
        let actions = system
            .actions(state, &mut meter.ctx_mut())
            .map_err(|stop| cancelled_expansion(stop, cancel, meter))?
            .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
        let support: Vec<crate::Schedule> = match entry {
            ProbabilisticSchedulerChoice::Deterministic(ProductAction::Identity(schedule)) => {
                vec![schedule.clone()]
            }
            ProbabilisticSchedulerChoice::Randomized(distribution) => distribution
                .iter()
                .filter_map(|(action, _)| match action {
                    ProductAction::Identity(schedule) => Some(schedule.clone()),
                    _ => None,
                })
                .collect(),
            ProbabilisticSchedulerChoice::Deterministic(_) => return Ok(false),
        };
        let mut node = FairNode {
            enabled: Vec::new(),
            support: support.clone(),
            successors: Vec::new(),
            escapes: false,
        };
        for action in actions {
            poll_cancel(cancel)?;
            let Ok(schedule) = crate::Schedule::of(system, &action.identity) else {
                continue;
            };
            node.enabled
                .push((schedule.clone(), action.identity.operation.clone()));
            if !support.contains(&schedule) {
                continue;
            }
            for draw in action.draws {
                if draw.probability.is_zero() {
                    continue;
                }
                // A draw with several post-states needs the witness's PostState
                // choice (ADR-028 WS-1), which this replay does not read: refuse
                // rather than over-approximate the chain.
                if draw.successors.len() != 1 {
                    return Err(ExactProbabilityGraphError::UnsupportedDraw.into());
                }
                for (_, post) in draw.successors {
                    let post_key = key_of(system, reference, &post, limits, cancel, meter)?;
                    if is_leaf(&post_key)? {
                        node.escapes = true;
                        continue;
                    }
                    let next = match index.get(&post_key) {
                        Some(next) => *next,
                        None => {
                            let next = index.len();
                            index.insert(post_key.clone(), next);
                            queue.push_back(post_key);
                            next
                        }
                    };
                    if !node.successors.contains(&next) {
                        node.successors.push(next);
                    }
                }
            }
        }
        // Nodes are numbered in discovery order, which is queue order.
        nodes.push(node);
    }
    let mut constraints = Vec::with_capacity(claim.fairness().len());
    for constraint in claim.fairness() {
        let text = system
            .operation_text(
                constraint.operation().declaring_type(),
                constraint.operation().name(),
            )
            .ok_or(ProbabilityWitnessError::Refused)?;
        constraints.push((constraint.kind(), constraint.granularity(), text.to_owned()));
    }
    bottom_components_are_fair(&nodes, &constraints, &mut || {
        poll_cancel(cancel)?;
        bounded::visit(meter, cancel)
    })
}

/// FR-406's condition on every bottom component of the induced chain: a
/// weak constraint enabled at every member, or a strong one enabled at some
/// member, is taken inside it (per identity for an each constraint).
fn bottom_components_are_fair<S: PartialEq>(
    nodes: &[FairNode<S>],
    constraints: &[(
        filament_semantic_value::fairness::FairnessKind,
        filament_semantic_value::fairness::FairnessGranularity,
        String,
    )],
    tick: &mut impl FnMut() -> Result<(), ProbabilityWitnessError>,
) -> Result<bool, ProbabilityWitnessError> {
    use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
    let count = nodes.len();
    let edges: Vec<Vec<usize>> = nodes.iter().map(|node| node.successors.clone()).collect();
    let mut reverse = vec![Vec::new(); count];
    for (from, successors) in edges.iter().enumerate() {
        for to in successors {
            reverse[*to].push(from);
        }
    }
    let mut stopped = None;
    let bottom = bottom_components(&edges, &reverse, &mut |_| {
        tick().map_err(|error| {
            stopped = Some(error);
            ProbabilityDocumentError::Malformed
        })
    });
    if let Some(error) = stopped {
        return Err(error);
    }
    let (_, components, closed) = bottom.map_err(|_| ProbabilityWitnessError::Refused)?;
    for (component, members) in components.iter().enumerate() {
        tick()?;
        if !closed[component] || members.iter().any(|member| nodes[*member].escapes) {
            continue;
        }
        for (kind, granularity, text) in constraints {
            let operation = |schedule: &(S, String)| schedule.1 == *text;
            let identities: Vec<Option<&S>> = if *granularity == FairnessGranularity::Whole {
                vec![None]
            } else {
                let mut seen: Vec<&S> = Vec::new();
                for member in members {
                    for enabled in nodes[*member].enabled.iter().filter(|e| operation(e)) {
                        if !seen.contains(&&enabled.0) {
                            seen.push(&enabled.0);
                        }
                    }
                }
                seen.into_iter().map(Some).collect()
            };
            for identity in identities {
                let enabled_at = |node: &FairNode<S>| {
                    node.enabled.iter().any(|enabled| {
                        operation(enabled) && identity.is_none_or(|identity| identity == &enabled.0)
                    })
                };
                let taken = members.iter().any(|member| {
                    let node = &nodes[*member];
                    node.support.iter().any(|schedule| {
                        node.enabled.iter().any(|enabled| {
                            &enabled.0 == schedule
                                && operation(enabled)
                                && identity.is_none_or(|identity| identity == schedule)
                        })
                    })
                });
                if taken {
                    continue;
                }
                let unfair = match kind {
                    FairnessKind::Weak => members.iter().all(|member| enabled_at(&nodes[*member])),
                    FairnessKind::Strong => {
                        members.iter().any(|member| enabled_at(&nodes[*member]))
                    }
                };
                if unfair {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/// First decisive state under infinite stutter at a genuine terminal state.
fn outcome(
    system: &ModelSystem<'_>,
    target: &ReachTarget,
    binding: Option<&ObjectReference>,
    state: &ModelSimState,
    terminal: bool,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    #[cfg(feature = "test-support")] observe: &mut dyn FnMut(ProbabilityWitnessSemanticPhase),
) -> Result<Option<bool>, ProbabilityWitnessError> {
    if let ReachTarget::Eventually(predicate) = target {
        if observes(system, predicate, binding, state, cancel, meter)? {
            return Ok(Some(true));
        }
    }
    match target {
        ReachTarget::Eventually(_) => Ok(terminal.then_some(false)),
        ReachTarget::Until(..) | ReachTarget::Always(_) => state_predicate::outcome(
            system,
            target,
            binding,
            state,
            terminal,
            cancel,
            meter,
            #[cfg(feature = "test-support")]
            observe,
        )
        .map(|(verdict, _)| verdict)
        // A counterexample replay keeps its refusal for an undefined reading.
        .map_err(|error| match error {
            ProbabilityDocumentError::UndefinedPredicate(_) => {
                ProbabilityDocumentError::Graph(ExactProbabilityGraphError::ExpansionRefused)
            }
            other => other,
        })
        .map_err(bounded::document_error),
    }
}

fn key_of(
    system: &ModelSystem<'_>,
    binding: Option<&ObjectReference>,
    state: &ModelSimState,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityProductKey, ProbabilityWitnessError> {
    let (bytes, _) = system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &meter.ctx(),
        )
        .map_err(|error| match error {
            fsl_eval::simulation::StateKeyError::Stopped(stop) => {
                ProbabilityWitnessError::from(meter.stop_record_error(stop))
            }
            fsl_eval::simulation::StateKeyError::Encoding(_) => {
                ExactProbabilityGraphError::ExpansionRefused.into()
            }
            fsl_eval::simulation::StateKeyError::NotAStop(failure) => {
                expansion(crate::state_key_failure(failure), meter)
            }
        })?;
    model_product_key(binding, &bytes, None, limits.document, cancel)
        .map_err(bounded::document_error)
}
#[implements("FR-202-AC-22")]
fn observes(
    system: &ModelSystem<'_>,
    predicate: &impl StatePredicate,
    binding: Option<&ObjectReference>,
    state: &ModelSimState,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    let readings = system.state_predicates(state, &[(predicate, binding)], &mut meter.ctx_mut());
    poll_cancel(cancel)?;
    match readings.map_err(|stop| expansion(stop, meter))?.first() {
        Some(PredicateReading::True) => Ok(true),
        Some(PredicateReading::False) => Ok(false),
        Some(PredicateReading::Refused(outcome)) => Err(ProbabilityWitnessError::Build(Box::new(
            crate::ExactProbBuildIssue::PredicateShared(std::sync::Arc::clone(outcome)),
        ))),
        _ => Err(ExactProbabilityGraphError::ExpansionRefused.into()),
    }
}
fn cancelled_expansion(
    stop: fsl_eval::simulation::ExpansionFailure,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> ProbabilityWitnessError {
    match poll_cancel(cancel) {
        Err(error) => error.into(),
        Ok(()) => expansion(stop, meter),
    }
}
fn expansion(
    stop: fsl_eval::simulation::ExpansionFailure,
    meter: &ProbabilityCheck<'_>,
) -> ProbabilityWitnessError {
    match stop {
        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
            meter.stop_record_error(record).into()
        }
        stop @ (fsl_eval::simulation::ExpansionFailure::Allocation { .. }
        | fsl_eval::simulation::ExpansionFailure::Fault(_)
        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
            ProbabilityWitnessError::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop)))
        }
    }
}

fn build_issue_error(
    issue: ExactProbBuildIssue,
    meter: &ProbabilityCheck<'_>,
) -> ProbabilityWitnessError {
    match issue {
        ExactProbBuildIssue::Expansion(stop) => {
            let rational_bits = stop.limit()
                == Some(fsl_eval::simulation::ExpansionLimit::ValueLimit(
                    filament_exact::LimitKind::IntegerBits,
                ));
            match stop.stop_record().and_then(|record| record.bound) {
                Some(value) if rational_bits => ProbabilityWitnessError::Limit {
                    limit: ModelCheckLimit::ExactProbMaxRationalBits,
                    value,
                },
                _ => expansion(stop, meter),
            }
        }
        issue => ProbabilityWitnessError::Build(Box::new(issue)),
    }
}

#[cfg(test)]
mod expansion_error_tests {
    use super::*;

    #[test]
    fn initial_construction_failures_remain_build_failures() {
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits {
            bytes: 1024,
            storage_bytes: 1024,
            states: 8,
            edges: 16,
            scalar_bits: 64,
            state_edge_visits: 32,
        };
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let check = ProbabilityCheck::start(&bounds);
        for failure in [
            fsl_eval::simulation::ExpansionFailure::allocation(17),
            fsl_eval::simulation::ExpansionFailure::fault(
                filament_semantic_value::catalog::CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                ),
            ),
        ] {
            assert!(matches!(
                expansion(failure, &check),
                ProbabilityWitnessError::Build(issue)
                    if matches!(&*issue, ExactProbBuildIssue::Expansion(_))
            ));
        }
    }

    #[test]
    fn exact_probability_expansion_stop_keeps_the_funded_storage_setting() {
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits {
            bytes: 1024,
            storage_bytes: 1024,
            states: 8,
            edges: 16,
            scalar_bits: 64,
            state_edge_visits: 32,
        };
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let check = ProbabilityCheck::start(&bounds);
        let record = fsl_foundation::stop_record::StopRecord::from_kernel(
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit {
                class: filament_exact::StorageClass::Builder,
                bound: 0,
                requested: filament_exact::Needed::Exact(1),
            }),
            "exact_prob.storage_bytes",
        )
        .expect("the builder storage stop is representable");
        let error = build_issue_error(
            ExactProbBuildIssue::Expansion(fsl_eval::simulation::ExpansionFailure::Stopped(record)),
            &check,
        );
        assert!(matches!(
            error,
            ProbabilityWitnessError::Stopped(record)
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                    && record.setting == Some("exact_prob.storage_bytes")
                    && record.bound == Some(0)
                    && record.needed.is_some_and(|needed|
                        needed.amount == filament_exact::Needed::Exact(1)
                            && needed.unit == fsl_foundation::stop_record::StopUnit::Bytes)
        ));
    }
}
fn check_bits(value: &Rational, max: u64) -> Result<(), ProbabilityWitnessError> {
    if value.max_part_bits() > max {
        Err(ProbabilityWitnessError::Limit {
            limit: ModelCheckLimit::ExactProbMaxRationalBits,
            value: max,
        })
    } else {
        Ok(())
    }
}
