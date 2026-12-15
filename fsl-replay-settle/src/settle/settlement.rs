// SPDX-License-Identifier: AGPL-3.0-or-later
//! The terminal-record and proof-basis constructors that take a value of a
//! higher rank: a checker's accepted certificate, a reproduced refutation or
//! a settlement's own record (ADR-039). They are settle, not envelopes.

use fsl_package::ObligationIdentity;
use fsl_replay_base::hybrid_replay::counterexample::HybridCounterexample;
use fsl_replay_certificate_check::model_check::finite_hyper_replay::ReproducedFiniteHyperRefutation;
use fsl_replay_certificate_check::probability_certificate::{
    ExactProbabilityAcceptance, ExactProbabilityCertificateCheck, ReproducedProbabilityWitness,
    ReproducedTimedChain,
};
use crate::model_check::hyper_settle::HyperRecord;
use filament_exact::ObjectReference;
use fsl_replay_certificate_check::probability_certificate::InitialCoverage as _;
use fsl_foundation::{BackendId, RequestIndex};
use ix_trace_rs::implements;

use fsl_replay_base::proof_result::settling::invalid_not_markov;
use crate::settling::{refuted_record, settled_record, SettledEvidence};
use crate::TerminalRecord;
use fsl_replay_base::proof_result::{
    BoundsExploration, BoundsMethod, Certification, ExactBound, ExactEntry, ExactOrBounds,
    Extremum, ProofBasis, TerminalRecordRefusal, TerminalValue,
};
use fsl_replay_base::result::terminal_data::ExactRational;

/// The proof bases a checker's accepted certificate yields.
pub trait ProofBasisSettlement: Sized {
    /// Construct the exact basis from the checker's accepted native values and
    /// original covered binding/instance rows. Rejected checks yield no basis.
    fn from_exact_probability(
        check: &ExactProbabilityCertificateCheck,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self>;

    /// Construct a complete interval from accepted opposite-side documents.
    fn from_probability_bounds(
        claim: &ExactProbabilityCertificateCheck,
        counterpart: &ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self>;

    /// Construct a partial interval from an accepted lower document and the
    /// objective's original least upper bound.
    fn from_partial_probability_bounds(
        claim: &ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self>;
}

/// The terminal records a checker's accepted certificate, a reproduced
/// refutation or a settlement's own record yields.
pub trait TerminalRecordSettlement: Sized {
    /// Retain only a closed state-graph settlement, returning its original
    /// record and the request owner's native failure on denial.
    fn of_state_graph(
        request_index: RequestIndex,
        backend: BackendId,
        record: crate::model_check::graph_settle::StateGraphRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<(Self, crate::model_check::graph_settle::StateGraphRecord),
        (crate::model_check::graph_settle::StateGraphRecord, fsl_foundation::budget::OutputAdmissionFailure)>;
    /// FR-203: a `proved` record with basis `ExactValue` for an exact
    /// probability the EN-5 certificate checker accepted. The accepted check
    /// is the only evidence taken: its value is the record's value, and a
    /// rejected check yields no record. `binding` is the claim's one `over`
    /// instance, absent without `over`. `extremum` is the scheduler extremum
    /// of the entry, absent for a workload.
    fn proved_by_exact_certificate(
        request_index: RequestIndex,
        backend: BackendId,
        check: &ExactProbabilityCertificateCheck,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self>;

    /// FR-203 and FR-1042: a `proved` record with basis `ValueBounds` for an
    /// interval whose two ends the EN-5 certificate checker accepted. `claim`
    /// is the accepted document on the claim's side and `counterpart` the
    /// accepted document of the other kind; the interval is their two initial
    /// values, so a record is built only from two accepted checks of opposite
    /// kinds whose ends are ordered. `binding` is the claim's one `over`
    /// instance, absent without `over`.
    fn proved_by_value_bounds(
        request_index: RequestIndex,
        backend: BackendId,
        claim: &ExactProbabilityCertificateCheck,
        counterpart: &ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self>;

    /// FR-1042: settle an accepted lower document on a partial product using
    /// the objective's least upper bound and no counterpart document.
    fn proved_by_partial_value_bounds(
        request_index: RequestIndex,
        backend: BackendId,
        claim: &ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self>;

    /// FR-202: settle only a probabilistic refutation reproduced by the core.
    /// The token owns its matching checked claim, binding and evidence.
    fn refuted_by_probability_witness(
        request_index: RequestIndex,
        backend: BackendId,
        item: &ObligationIdentity,
        reproduced: &ReproducedProbabilityWitness,
    ) -> Option<Self>;

    /// FR-922-AC-6: settle an expected-elapsed refutation only from the
    /// checker's own acceptance of the refuting chain.
    fn refuted_by_timed_chain(
        request_index: RequestIndex,
        backend: BackendId,
        item: &ObligationIdentity,
        reproduced: &ReproducedTimedChain,
    ) -> Option<Self>;

    /// FR-898: a finite-hyperproperty refutation whose population and exact
    /// trace-pair witness were reproduced by the checked body.
    fn refuted_by_finite_hyper(
        request_index: RequestIndex,
        backend: BackendId,
        reproduced: &ReproducedFiniteHyperRefutation,
    ) -> Self;

    /// The terminal value of a settled hyperproperty item. A refutation
    /// requires the counterexample retained by the replay-gated settlement.
    ///
    /// # Errors
    ///
    /// Return the same native report box on validation or retention denial.
    fn of_hyper(
        request_index: RequestIndex,
        backend: BackendId,
        record: Box<HyperRecord>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<(Self, Box<HyperRecord>), HyperTerminalRetentionError>;

    /// The record of a hybrid item settled by FR-250 and FR-450: `value`
    /// produced by `backend`, a `refuted` value only with the replayed
    /// `counterexample` it carries.
    ///
    /// # Errors
    ///
    /// [`TerminalRecordRefusal::RefutedWithoutCounterexample`] for a
    /// `refuted` value without a counterexample.
    fn of_hybrid(
        request_index: RequestIndex,
        backend: BackendId,
        value: TerminalValue,
        counterexample: Option<&HybridCounterexample>,
    ) -> Result<Self, TerminalRecordRefusal>;
}

impl ProofBasisSettlement for ProofBasis {
    #[implements("FR-203-AC-8", "FR-125-AC-9", "FR-1042-AC-37", "FR-203-AC-24", "FR-203-AC-25")]
    fn from_exact_probability(
        check: &ExactProbabilityCertificateCheck,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        if matches!(
            check,
            ExactProbabilityCertificateCheck::AcceptedVacuous(_)
                | ExactProbabilityCertificateCheck::AcceptedInfinite(_)
        ) {
            return Some(Self::Exhaustive);
        }
        let ExactProbabilityCertificateCheck::Accepted(accepted) = check else {
            return None;
        };
        if accepted.bound().is_some() {
            return None;
        }
        let value = ExactRational::new(accepted.value().clone());
        let entries = match accepted.initial_values() {
            Some(coverage) => {
                if coverage.is_empty()
                    || (accepted.initial_instances().is_some()
                        && coverage.first().map(|(initial, _)| *initial) != Some(0))
                    || coverage.windows(2).any(|pair| {
                        pair[1].0 < pair[0].0
                            || (accepted.initial_instances().is_some()
                                && pair[1].0 != pair[0].0
                                && pair[1].0 != pair[0].0 + 1)
                    })
                {
                    return None;
                }
                let entries = coverage
                    .iter()
                    .enumerate()
                    .filter_map(|(position, (initial, value))| {
                        value.as_ref().map(|value| ExactEntry {
                            initial: *initial,
                            binding: accepted
                                .initial_bindings()
                                .and_then(|bindings| bindings.get(position))
                                .cloned()
                                .flatten(),
                            instance: accepted
                                .initial_instances()
                                .and_then(|instances| instances.get(position))
                                .cloned()
                                .flatten(),
                            value: ExactOrBounds::Exact {
                                value: ExactRational::new(value.clone()),
                            },
                            extremum,
                        })
                    })
                    .collect::<Vec<_>>();
                if entries.is_empty() {
                    return None;
                }
                entries
            }
            None => vec![ExactEntry {
                initial: 0,
                binding,
                instance: None,
                value: ExactOrBounds::Exact {
                    value: value.clone(),
                },
                extremum,
            }],
        };
        if !accepted.initial_entries_match(&entries) {
            return None;
        }
        Some(Self::ExactValue {
            value,
            entries,
            reductions: Vec::new(),
        })
    }
    #[implements("FR-1042-AC-11", "FR-125-AC-9", "FR-1042-AC-36", "FR-1042-AC-37")]
    fn from_probability_bounds(
        claim: &ExactProbabilityCertificateCheck,
        counterpart: &ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        use fsl_replay_base::proof_result::claim_forms::SubsystemBoundKind;
        use ExactProbabilityCertificateCheck::Accepted;
        let (Accepted(claim), Accepted(counterpart)) = (claim, counterpart) else {
            return None;
        };
        if !fsl_replay_certificate_check::probability_certificate::ExactProbabilityAcceptance::is_claim_bound(claim)
            || !fsl_replay_certificate_check::probability_certificate::ExactProbabilityAcceptance::is_counterpart_of(counterpart, claim)
        {
            return None;
        }
        let (lower, upper) = match (claim.bound()?, counterpart.bound()?) {
            (SubsystemBoundKind::Lower, SubsystemBoundKind::Upper) => (claim, counterpart),
            (SubsystemBoundKind::Upper, SubsystemBoundKind::Lower) => (counterpart, claim),
            _ => return None,
        };
        let side_kind = match claim.side() {
            fsl_replay_base::proof_result::claim_forms::ProbabilityBoundSide::AtLeast => {
                SubsystemBoundKind::Lower
            }
            fsl_replay_base::proof_result::claim_forms::ProbabilityBoundSide::AtMost => {
                SubsystemBoundKind::Upper
            }
        };
        if claim.bound()? != side_kind || lower.value() > upper.value() {
            return None;
        }
        let upper_value = ExactBound::Finite(ExactRational::new(upper.value().clone()));
        Some(Self::ValueBounds {
            lower: ExactRational::new(lower.value().clone()),
            upper: upper_value.clone(),
            method,
            exploration: BoundsExploration::Complete,
            entries: interval_entries(lower, Some(upper), &upper_value, extremum, binding)?,
            reductions: Vec::new(),
        })
    }
    #[implements("FR-1042-AC-11", "FR-125-AC-9", "FR-1042-AC-36", "FR-1042-AC-37")]
    fn from_partial_probability_bounds(
        claim: &ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        use fsl_replay_base::proof_result::claim_forms::SubsystemBoundKind;
        use ExactProbabilityCertificateCheck::Accepted;
        let Accepted(claim) = claim else {
            return None;
        };
        if !fsl_replay_certificate_check::probability_certificate::ExactProbabilityAcceptance::is_claim_bound(claim)
            || claim.bound()? != SubsystemBoundKind::Lower
        {
            return None;
        }
        if let ExactBound::Finite(upper) = &upper {
            if claim.value() > upper.value() {
                return None;
            }
        }
        let entries = interval_entries(claim, None, &upper, extremum, binding)?;
        Some(Self::ValueBounds {
            lower: ExactRational::new(claim.value().clone()),
            upper,
            method,
            exploration: BoundsExploration::Partial,
            entries,
            reductions: Vec::new(),
        })
    }
}

/// Pair the values retained independently by the checker in initial-state order.
#[implements("FR-1042-AC-36", "FR-203-AC-24", "FR-125-AC-9")]
fn interval_entries(
    lower: &ExactProbabilityAcceptance,
    upper: Option<&ExactProbabilityAcceptance>,
    upper_end: &ExactBound,
    extremum: Option<Extremum>,
    binding: Option<ObjectReference>,
) -> Option<Vec<ExactEntry>> {
    let Some(lower_values) = lower.initial_values() else {
        if upper.is_some_and(|upper| upper.initial_values().is_some()) {
            return None;
        }
        return Some(vec![ExactEntry {
            initial: 0,
            binding,
            instance: None,
            value: ExactOrBounds::Bounds {
                lower: ExactRational::new(lower.value().clone()),
                upper: upper_end.clone(),
            },
            extremum,
        }]);
    };
    let bindings = lower.initial_bindings()?;
    if lower.initial_instances().is_some() || bindings.len() != lower_values.len() {
        return None;
    }
    let upper_values = match upper {
        Some(upper) => {
            let values = upper.initial_values()?;
            if upper.initial_instances().is_some()
                || upper.initial_bindings() != Some(bindings)
                || values.len() != lower_values.len()
            {
                return None;
            }
            Some(values)
        }
        None => None,
    };
    lower_values
        .iter()
        .zip(bindings)
        .enumerate()
        .map(|(position, ((initial, low), binding))| {
            let low = low.as_ref()?;
            let upper = match upper_values {
                Some(values) => {
                    let (other, high) = values.get(position)?;
                    let high = high.as_ref()?;
                    if other != initial || low > high {
                        return None;
                    }
                    ExactBound::Finite(ExactRational::new(high.clone()))
                }
                None => upper_end.clone(),
            };
            Some(ExactEntry {
                initial: *initial,
                binding: binding.clone(),
                instance: None,
                value: ExactOrBounds::Bounds {
                    lower: ExactRational::new(low.clone()),
                    upper,
                },
                extremum,
            })
        })
        .collect()
}

impl TerminalRecordSettlement for TerminalRecord {
    #[implements("FR-289-AC-3", "FSpec-FR-331-AC-87")]
    fn of_state_graph(
        request_index: RequestIndex,
        backend: BackendId,
        record: crate::model_check::graph_settle::StateGraphRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<(Self, crate::model_check::graph_settle::StateGraphRecord),
        (crate::model_check::graph_settle::StateGraphRecord, fsl_foundation::budget::OutputAdmissionFailure)>
    {
        record.retain_terminal(request_index, backend, owner)
    }
    fn proved_by_exact_certificate(
        request_index: RequestIndex,
        backend: BackendId,
        check: &ExactProbabilityCertificateCheck,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        if let ExactProbabilityCertificateCheck::AcceptedVacuous(accepted)
        | ExactProbabilityCertificateCheck::AcceptedInfinite(accepted) = check
        {
            return Some(settled_record(
                request_index,
                backend,
                TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Certified,
                },
                SettledEvidence {
                    exact_certificate_document: Some(accepted.document().into()),
                    ..SettledEvidence::default()
                },
            ));
        }
        let ExactProbabilityCertificateCheck::Accepted(accepted) =
            check
        else {
            return None;
        };
        let basis = ProofBasis::from_exact_probability(check, extremum, binding)?;
        Some(settled_record(
            request_index,
            backend,
            TerminalValue::Proved {
                basis,
                certification: Certification::Certified,
            },
            SettledEvidence {
                exact_certificate: Some(Box::new(accepted.certificate().clone())),
                exact_certificate_document: accepted.document().map(Into::into),
                ..SettledEvidence::default()
            },
        ))
    }
    fn proved_by_value_bounds(
        request_index: RequestIndex,
        backend: BackendId,
        claim: &ExactProbabilityCertificateCheck,
        counterpart: &ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        let basis =
            ProofBasis::from_probability_bounds(claim, counterpart, method, extremum, binding)?;
        let (
            ExactProbabilityCertificateCheck::Accepted(claim),
            ExactProbabilityCertificateCheck::Accepted(counterpart),
        ) = (claim, counterpart)
        else {
            return None;
        };
        Some(settled_record(
            request_index,
            backend,
            TerminalValue::Proved {
                basis,
                certification: Certification::Certified,
            },
            SettledEvidence {
                exact_certificate_document: claim.document().map(Into::into),
                exact_counterpart_document: counterpart.document().map(Into::into),
                ..SettledEvidence::default()
            },
        ))
    }
    fn proved_by_partial_value_bounds(
        request_index: RequestIndex,
        backend: BackendId,
        claim: &ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        let basis =
            ProofBasis::from_partial_probability_bounds(claim, upper, method, extremum, binding)?;
        let ExactProbabilityCertificateCheck::Accepted(claim) = claim else {
            return None;
        };
        Some(settled_record(
            request_index,
            backend,
            TerminalValue::Proved {
                basis,
                certification: Certification::Certified,
            },
            SettledEvidence {
                exact_certificate_document: claim.document().map(Into::into),
                ..SettledEvidence::default()
            },
        ))
    }
    fn refuted_by_probability_witness(
        request_index: RequestIndex,
        backend: BackendId,
        item: &ObligationIdentity,
        reproduced: &ReproducedProbabilityWitness,
    ) -> Option<Self> {
        (item == &reproduced.evidence().item).then(|| refuted_record(request_index, backend, None))
    }
    fn refuted_by_timed_chain(
        request_index: RequestIndex,
        backend: BackendId,
        item: &ObligationIdentity,
        reproduced: &ReproducedTimedChain,
    ) -> Option<Self> {
        (item == reproduced.item()).then(|| refuted_record(request_index, backend, None))
    }
    fn refuted_by_finite_hyper(
        request_index: RequestIndex,
        backend: BackendId,
        _reproduced: &ReproducedFiniteHyperRefutation,
    ) -> Self {
        refuted_record(request_index, backend, None)
    }
    #[implements("FSpec-FR-331-AC-87")]
    fn of_hyper(
        request_index: RequestIndex,
        backend: BackendId,
        mut record: Box<HyperRecord>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<(Self, Box<HyperRecord>), HyperTerminalRetentionError> {
        if matches!(record.value.native_value(), TerminalValue::Refuted)
            && record.counterexample.is_none()
        {
            return Err(HyperTerminalRetentionError::Terminal {
                original: record,
                refusal: TerminalRecordRefusal::RefutedWithoutCounterexample,
            });
        }
        if invalid_not_markov(&record.value) {
            return Err(HyperTerminalRetentionError::Terminal {
                original: record,
                refusal: TerminalRecordRefusal::InvalidNotMarkov,
            });
        }
        let value = record.value;
        match value.try_split_for_retention(owner) {
            Ok((native, terminal)) => {
                record.value = native;
                Ok((of_value(request_index, backend, terminal), record))
            }
            Err((original, failure)) => {
                record.value = original;
                Err(HyperTerminalRetentionError::OutputAdmission {
                    original: record,
                    failure,
                })
            }
        }
    }
    fn of_hybrid(
        request_index: RequestIndex,
        backend: BackendId,
        value: TerminalValue,
        counterexample: Option<&HybridCounterexample>,
    ) -> Result<Self, TerminalRecordRefusal> {
        if matches!(value.native_value(), TerminalValue::Refuted) && counterexample.is_none() {
            return Err(TerminalRecordRefusal::RefutedWithoutCounterexample);
        }
        Ok(of_value(request_index, backend, value))
    }
}

/// The record of a value whose `refuted` form the caller has already tied to
/// the counterexample its settlement retains.
fn of_value(
    request_index: RequestIndex,
    backend: BackendId,
    value: TerminalValue,
) -> TerminalRecord {
    if matches!(value.native_value(), TerminalValue::Refuted) {
        refuted_record(request_index, backend, None)
    } else {
        settled_record(request_index, backend, value, SettledEvidence::default())
    }
}

/// Validation or retention denial that preserves the original hyper report.
#[derive(Debug, thiserror::Error)]
pub enum HyperTerminalRetentionError {
    /// The original report fails a terminal-record evidence invariant.
    #[error("{refusal}")]
    Terminal {
        /// The same original report box and native source.
        original: Box<HyperRecord>,
        /// The exact evidence-validation refusal.
        refusal: TerminalRecordRefusal,
    },
    /// The real request owner cannot admit shared native value storage.
    #[error("hyper terminal retention refused: {failure:?}")]
    OutputAdmission {
        /// The same report box restored with its original value.
        original: Box<HyperRecord>,
        /// The original cumulative output-admission failure.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
}

#[cfg(test)]
mod graph_retention_tests;
#[cfg(test)]
mod hyper_retention_tests;

