// SPDX-License-Identifier: AGPL-3.0-or-later
//! The terminal-record and proof-basis constructors that take a value of a
//! higher rank: a checker's accepted certificate, a reproduced refutation or
//! a settlement's own record (ADR-039). They are settle, not envelopes.

use filament_exact::ObjectReference;
use fsl_foundation::{BackendId, RequestIndex};
use ix_trace_rs::implements;

use super::{
    BoundsExploration, BoundsMethod, Certification, ExactBound, ExactEntry, ExactOrBounds,
    ExactRational, Extremum, ProofBasis, TerminalRecord, TerminalRecordRefusal, TerminalValue,
};

impl ProofBasis {
    /// Construct the exact basis from the checker's accepted native values and
    /// original covered binding/instance rows. Rejected checks yield no basis.
    #[implements("FR-203-AC-8", "FR-125-AC-9")]
    pub fn from_exact_probability(
        check: &crate::ExactProbabilityCertificateCheck,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        if matches!(
            check,
            crate::ExactProbabilityCertificateCheck::AcceptedVacuous(_)
                | crate::ExactProbabilityCertificateCheck::AcceptedInfinite(_)
        ) {
            return Some(Self::Exhaustive);
        }
        let crate::ExactProbabilityCertificateCheck::Accepted(accepted) = check else {
            return None;
        };
        let value = ExactRational::new(accepted.value().clone());
        let entries = match accepted.initial_values() {
            Some(coverage) => {
                if coverage.is_empty()
                    || coverage.first().map(|(initial, _)| *initial) != Some(0)
                    || coverage
                        .windows(2)
                        .any(|pair| pair[1].0 != pair[0].0 && pair[1].0 != pair[0].0 + 1)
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

    /// Construct a complete interval from accepted opposite-side documents.
    #[implements("FR-1042-AC-11", "FR-125-AC-9")]
    pub fn from_probability_bounds(
        claim: &crate::ExactProbabilityCertificateCheck,
        counterpart: &crate::ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        use crate::proof_result::claim_forms::SubsystemBoundKind;
        use crate::ExactProbabilityCertificateCheck::Accepted;
        let (Accepted(claim), Accepted(counterpart)) = (claim, counterpart) else {
            return None;
        };
        if claim.initial_values().is_some() || counterpart.initial_values().is_some() {
            return None;
        }
        let (lower, upper) = match (claim.bound()?, counterpart.bound()?) {
            (SubsystemBoundKind::Lower, SubsystemBoundKind::Upper) => (claim, counterpart),
            (SubsystemBoundKind::Upper, SubsystemBoundKind::Lower) => (counterpart, claim),
            _ => return None,
        };
        let side_kind = match claim.side() {
            crate::proof_result::claim_forms::ProbabilityBoundSide::AtLeast => {
                SubsystemBoundKind::Lower
            }
            crate::proof_result::claim_forms::ProbabilityBoundSide::AtMost => {
                SubsystemBoundKind::Upper
            }
        };
        if claim.bound()? != side_kind || lower.value() > upper.value() {
            return None;
        }
        let (lower_value, upper_value) = (
            ExactRational::new(lower.value().clone()),
            ExactBound::Finite(ExactRational::new(upper.value().clone())),
        );
        Some(Self::ValueBounds {
            lower: lower_value.clone(),
            upper: upper_value.clone(),
            method,
            exploration: BoundsExploration::Complete,
            entries: vec![ExactEntry {
                initial: 0,
                binding,
                instance: None,
                value: ExactOrBounds::Bounds {
                    lower: lower_value,
                    upper: upper_value,
                },
                extremum,
            }],
            reductions: Vec::new(),
        })
    }

    /// Construct a partial interval from an accepted lower document and the
    /// objective's original least upper bound.
    #[implements("FR-1042-AC-11", "FR-125-AC-9")]
    pub fn from_partial_probability_bounds(
        claim: &crate::ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        use crate::proof_result::claim_forms::SubsystemBoundKind;
        use crate::ExactProbabilityCertificateCheck::Accepted;
        let Accepted(claim) = claim else {
            return None;
        };
        if claim.bound()? != SubsystemBoundKind::Lower {
            return None;
        }
        if let ExactBound::Finite(upper) = &upper {
            if claim.value() > upper.value() {
                return None;
            }
        }
        let lower = ExactRational::new(claim.value().clone());
        let entry_upper = upper.clone();
        Some(Self::ValueBounds {
            lower: lower.clone(),
            upper,
            method,
            exploration: BoundsExploration::Partial,
            entries: vec![ExactEntry {
                initial: 0,
                binding,
                instance: None,
                value: ExactOrBounds::Bounds {
                    lower,
                    upper: entry_upper,
                },
                extremum,
            }],
            reductions: Vec::new(),
        })
    }
}

impl TerminalRecord {
    /// FR-203: a `proved` record with basis `ExactValue` for an exact
    /// probability the EN-5 certificate checker accepted. The accepted check
    /// is the only evidence taken: its value is the record's value, and a
    /// rejected check yields no record. `binding` is the claim's one `over`
    /// instance, absent without `over`. `extremum` is the scheduler extremum
    /// of the entry, absent for a workload.
    pub fn proved_by_exact_certificate(
        request_index: RequestIndex,
        backend: BackendId,
        check: &crate::probability_certificate::ExactProbabilityCertificateCheck,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        if let crate::ExactProbabilityCertificateCheck::AcceptedVacuous(accepted)
        | crate::ExactProbabilityCertificateCheck::AcceptedInfinite(accepted) = check
        {
            let mut record = Self::with_backend(
                request_index,
                backend,
                TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Certified,
                },
            );
            record.exact_certificate_document = Some(accepted.document().into());
            return Some(record);
        }
        let crate::probability_certificate::ExactProbabilityCertificateCheck::Accepted(accepted) =
            check
        else {
            return None;
        };
        let basis = ProofBasis::from_exact_probability(check, extremum, binding)?;
        let mut record = Self::with_backend(
            request_index,
            backend,
            TerminalValue::Proved {
                basis,
                certification: Certification::Certified,
            },
        );
        record.exact_certificate = Some(Box::new(accepted.certificate().clone()));
        record.exact_certificate_document = accepted.document().map(Into::into);
        Some(record)
    }

    /// FR-203 and FR-1042: a `proved` record with basis `ValueBounds` for an
    /// interval whose two ends the EN-5 certificate checker accepted. `claim`
    /// is the accepted document on the claim's side and `counterpart` the
    /// accepted document of the other kind; the interval is their two initial
    /// values, so a record is built only from two accepted checks of opposite
    /// kinds whose ends are ordered. `binding` is the claim's one `over`
    /// instance, absent without `over`.
    pub fn proved_by_value_bounds(
        request_index: RequestIndex,
        backend: BackendId,
        claim: &crate::ExactProbabilityCertificateCheck,
        counterpart: &crate::ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        let basis =
            ProofBasis::from_probability_bounds(claim, counterpart, method, extremum, binding)?;
        let (
            crate::ExactProbabilityCertificateCheck::Accepted(claim),
            crate::ExactProbabilityCertificateCheck::Accepted(counterpart),
        ) = (claim, counterpart)
        else {
            return None;
        };
        let mut record = Self::with_backend(
            request_index,
            backend,
            TerminalValue::Proved {
                basis,
                certification: Certification::Certified,
            },
        );
        record.exact_certificate_document = claim.document().map(Into::into);
        record.exact_counterpart_document = counterpart.document().map(Into::into);
        Some(record)
    }

    /// FR-1042: settle an accepted lower document on a partial product using
    /// the objective's least upper bound and no counterpart document.
    pub fn proved_by_partial_value_bounds(
        request_index: RequestIndex,
        backend: BackendId,
        claim: &crate::ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        let basis =
            ProofBasis::from_partial_probability_bounds(claim, upper, method, extremum, binding)?;
        let crate::ExactProbabilityCertificateCheck::Accepted(claim) = claim else {
            return None;
        };
        let mut record = Self::with_backend(
            request_index,
            backend,
            TerminalValue::Proved {
                basis,
                certification: Certification::Certified,
            },
        );
        record.exact_certificate_document = claim.document().map(Into::into);
        Some(record)
    }

    /// FSpec FR-483: a `refuted` record whose violating assignment the
    /// native replay reproduced. The token is the only evidence accepted.
    pub(crate) fn refuted_by_assignment(
        request_index: RequestIndex,
        backend: BackendId,
        _reproduced: &crate::value_check::ReproducedViolation,
    ) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Refuted)
    }

    /// FR-202: settle only a probabilistic refutation reproduced by the core.
    /// The token owns its matching checked claim, binding and evidence.
    pub fn refuted_by_probability_witness(
        request_index: RequestIndex,
        backend: BackendId,
        item: &crate::ObligationIdentity,
        reproduced: &crate::ReproducedProbabilityWitness,
    ) -> Option<Self> {
        (item == &reproduced.evidence().item)
            .then(|| Self::with_backend(request_index, backend, TerminalValue::Refuted))
    }

    /// FR-922-AC-6: settle an expected-elapsed refutation only from the
    /// checker's own acceptance of the refuting chain.
    pub fn refuted_by_timed_chain(
        request_index: RequestIndex,
        backend: BackendId,
        item: &crate::ObligationIdentity,
        reproduced: &crate::ReproducedTimedChain,
    ) -> Option<Self> {
        (item == reproduced.item())
            .then(|| Self::with_backend(request_index, backend, TerminalValue::Refuted))
    }

    /// FSpec FR-483: a `refuted` record whose `contract-counterexample` the
    /// native replay reproduced. The token is the only evidence accepted.
    pub(crate) fn refuted_by_contract(
        request_index: RequestIndex,
        backend: BackendId,
        _reproduced: &crate::contract_check::ReproducedContractViolation,
    ) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Refuted)
    }

    /// FR-898: a finite-hyperproperty refutation whose population and exact
    /// trace-pair witness were reproduced by the checked body.
    pub fn refuted_by_finite_hyper(
        request_index: RequestIndex,
        backend: BackendId,
        _reproduced: &crate::ReproducedFiniteHyperRefutation,
    ) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Refuted)
    }

    /// The record of a settled state-graph instance (FR-169) produced by
    /// `backend`, retaining its original native report under the same owner.
    ///
    /// # Errors
    /// Returns the original report and the actual shared-storage denial.
    #[implements("FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Return the original native report on denial"
    )]
    pub fn of_state_graph(
        request_index: RequestIndex,
        backend: BackendId,
        mut record: crate::StateGraphRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        (Self, crate::StateGraphRecord),
        (
            crate::StateGraphRecord,
            fsl_foundation::budget::OutputAdmissionFailure,
        ),
    > {
        match record.value.try_split_for_retention(owner) {
            Ok((native, terminal)) => {
                record.value = native;
                Ok((Self::with_backend(request_index, backend, terminal), record))
            }
            Err((original, failure)) => {
                record.value = original;
                Err((record, failure))
            }
        }
    }

    /// The terminal value of a settled hyperproperty item. A refutation
    /// requires the counterexample retained by the replay-gated settlement.
    ///
    /// # Errors
    ///
    /// Return the same native report box on validation or retention denial.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn of_hyper(
        request_index: RequestIndex,
        backend: BackendId,
        mut record: Box<crate::HyperRecord>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<(Self, Box<crate::HyperRecord>), HyperTerminalRetentionError> {
        if matches!(record.value.native_value(), TerminalValue::Refuted)
            && record.counterexample.is_none()
        {
            return Err(HyperTerminalRetentionError::Terminal {
                original: record,
                refusal: TerminalRecordRefusal::RefutedWithoutCounterexample,
            });
        }
        if record.value.invalid_not_markov() {
            return Err(HyperTerminalRetentionError::Terminal {
                original: record,
                refusal: TerminalRecordRefusal::InvalidNotMarkov,
            });
        }
        let value = record.value;
        match value.try_split_for_retention(owner) {
            Ok((native, terminal)) => {
                record.value = native;
                Ok((Self::with_backend(request_index, backend, terminal), record))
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

    /// The record of a hybrid item settled by FR-250 and FR-450: `value`
    /// produced by `backend`, a `refuted` value only with the replayed
    /// `counterexample` it carries.
    ///
    /// # Errors
    ///
    /// [`TerminalRecordRefusal::RefutedWithoutCounterexample`] for a
    /// `refuted` value without a counterexample.
    pub fn of_hybrid(
        request_index: RequestIndex,
        backend: BackendId,
        value: TerminalValue,
        counterexample: Option<&crate::HybridCounterexample>,
    ) -> Result<Self, TerminalRecordRefusal> {
        if matches!(value.native_value(), TerminalValue::Refuted) && counterexample.is_none() {
            return Err(TerminalRecordRefusal::RefutedWithoutCounterexample);
        }
        Ok(Self::with_backend(request_index, backend, value))
    }
}

/// Validation or retention denial that preserves the original hyper report.
#[derive(Debug, thiserror::Error)]
pub enum HyperTerminalRetentionError {
    /// The original report fails a terminal-record evidence invariant.
    #[error("{refusal}")]
    Terminal {
        /// The same original report box and native source.
        original: Box<crate::HyperRecord>,
        /// The exact evidence-validation refusal.
        refusal: TerminalRecordRefusal,
    },
    /// The real request owner cannot admit shared native value storage.
    #[error("hyper terminal retention refused: {failure:?}")]
    OutputAdmission {
        /// The same report box restored with its original value.
        original: Box<crate::HyperRecord>,
        /// The original cumulative output-admission failure.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
}
