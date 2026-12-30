// SPDX-License-Identifier: AGPL-3.0-or-later
//! The terminal-record and proof-basis constructors that take a value of a
//! higher rank: a checker's accepted certificate, a reproduced refutation or
//! a settlement's own record (ADR-039). They are settle, not envelopes.

use crate::model_check::hyper_settle::HyperRecord;
use filament_exact::{ObjectReference, Rational, Stop};
use fsl_foundation::exec::Exec;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::ObligationIdentity;
use fsl_replay_certificate_check::model_check::finite_hyper_replay::ReproducedFiniteHyperRefutation;
use fsl_replay_certificate_check::probability_certificate::InitialCoverage as _;
use fsl_replay_certificate_check::probability_certificate::{
    ExactProbabilityAcceptance, ExactProbabilityCertificateCheck, ReproducedProbabilityWitness,
    ReproducedTimedChain,
};
use ix_trace_rs::implements;

use crate::settling::{refuted_record, settled_record, SettledEvidence};
use crate::TerminalRecord;
use fsl_replay_base::proof_result::settling::invalid_not_markov;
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
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop>;

    /// Construct a complete interval from accepted opposite-side documents.
    fn from_probability_bounds(
        claim: &ExactProbabilityCertificateCheck,
        counterpart: &ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop>;

    /// Construct a partial interval from an accepted lower document and the
    /// objective's original least upper bound.
    fn from_partial_probability_bounds(
        claim: &ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop>;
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        (Self, crate::model_check::graph_settle::StateGraphRecord),
        Box<(
            crate::model_check::graph_settle::StateGraphRecord,
            filament_exact::Stop,
        )>,
    >;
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
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop>;

    /// FR-203 and FR-1042: a `proved` record with basis `ValueBounds` for an
    /// interval whose two ends the EN-5 certificate checker accepted. `claim`
    /// is the accepted document on the claim's side and `counterpart` the
    /// accepted document of the other kind; the interval is their two initial
    /// values, so a record is built only from two accepted checks of opposite
    /// kinds whose ends are ordered. `binding` is the claim's one `over`
    /// instance, absent without `over`.
    /// `at` is the record's request index and backend.
    fn proved_by_value_bounds(
        at: (RequestIndex, BackendId),
        claim: &ExactProbabilityCertificateCheck,
        counterpart: &ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop>;

    /// FR-1042: settle an accepted lower document on a partial product using
    /// the objective's least upper bound and no counterpart document.
    /// `at` is the record's request index and backend.
    fn proved_by_partial_value_bounds(
        at: (RequestIndex, BackendId),
        claim: &ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop>;

    /// FR-202: settle only a probabilistic refutation reproduced by the core.
    /// The token owns its matching checked claim, binding and evidence.
    fn refuted_by_probability_witness(
        request_index: RequestIndex,
        backend: BackendId,
        item: &ObligationIdentity,
        reproduced: &ReproducedProbabilityWitness,
    ) -> Option<Self>;

    /// FR-203 native exact product settlement without an independent
    /// certificate check. Only exact value, value-bounds and exhaustive
    /// bases are admitted, and they remain explicitly uncertified.
    fn proved_by_native_probability(
        request_index: RequestIndex,
        backend: BackendId,
        basis: ProofBasis,
    ) -> Option<Self>;

    /// FR-203 native exact product refutation, retaining its original typed
    /// producer witness without claiming a replay.
    fn refuted_by_native_probability<C>(
        request_index: RequestIndex,
        backend: BackendId,
        witness: &fsl_replay_base::exact_probabilistic::ProbabilisticCounterexample<C>,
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(Self, Box<HyperRecord>), HyperTerminalRetentionError>;
}

impl ProofBasisSettlement for ProofBasis {
    #[implements(
        "FR-203-AC-8",
        "FR-125-AC-9",
        "FR-1042-AC-37",
        "FR-203-AC-24",
        "FR-203-AC-25"
    )]
    fn from_exact_probability(
        check: &ExactProbabilityCertificateCheck,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop> {
        if matches!(
            check,
            ExactProbabilityCertificateCheck::AcceptedVacuous(_)
                | ExactProbabilityCertificateCheck::AcceptedInfinite(_)
        ) {
            return Ok(Some(Self::Exhaustive));
        }
        let ExactProbabilityCertificateCheck::Accepted(accepted) = check else {
            return Ok(None);
        };
        if accepted.bound().is_some() {
            return Ok(None);
        }
        let entries = match accepted.initial_values() {
            Some(coverage) => {
                if coverage.is_empty()
                    || (accepted.initial_instances().is_some()
                        && coverage.first().map(|(initial, _)| *initial) != Some(0))
                {
                    return Ok(None);
                }
                for pair in coverage.windows(2) {
                    exec.bounds().poll()?;
                    if pair[1].0 < pair[0].0
                        || (accepted.initial_instances().is_some()
                            && pair[1].0 != pair[0].0
                            && pair[1].0 != pair[0].0 + 1)
                    {
                        return Ok(None);
                    }
                }
                let mut entries = Vec::new();
                reserve(&mut entries, coverage.len())?;
                for (position, (initial, value)) in coverage.iter().enumerate() {
                    exec.bounds().poll()?;
                    let Some(value) = value else {
                        continue;
                    };
                    entries.push(ExactEntry {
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
                            value: exact(value, exec)?,
                        },
                        extremum,
                    });
                }
                if entries.is_empty() {
                    return Ok(None);
                }
                entries
            }
            None => vec![ExactEntry {
                initial: 0,
                binding,
                instance: None,
                value: ExactOrBounds::Exact {
                    value: exact(accepted.value(), exec)?,
                },
                extremum,
            }],
        };
        if !accepted.initial_entries_match(&entries) {
            return Ok(None);
        }
        Ok(Some(Self::ExactValue {
            value: exact(accepted.value(), exec)?,
            entries,
            reductions: Vec::new(),
        }))
    }
    #[implements("FR-1042-AC-11", "FR-125-AC-9", "FR-1042-AC-36", "FR-1042-AC-37")]
    fn from_probability_bounds(
        claim: &ExactProbabilityCertificateCheck,
        counterpart: &ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop> {
        use fsl_replay_base::proof_result::claim_forms::SubsystemBoundKind;
        use ExactProbabilityCertificateCheck::Accepted;
        let (Accepted(claim), Accepted(counterpart)) = (claim, counterpart) else {
            return Ok(None);
        };
        if !fsl_replay_certificate_check::probability_certificate::ExactProbabilityAcceptance::is_claim_bound(claim)
            || !fsl_replay_certificate_check::probability_certificate::ExactProbabilityAcceptance::is_counterpart_of(counterpart, claim)
        {
            return Ok(None);
        }
        let (Some(claim_bound), Some(counterpart_bound)) = (claim.bound(), counterpart.bound())
        else {
            return Ok(None);
        };
        let (lower, upper) = match (claim_bound, counterpart_bound) {
            (SubsystemBoundKind::Lower, SubsystemBoundKind::Upper) => (claim, counterpart),
            (SubsystemBoundKind::Upper, SubsystemBoundKind::Lower) => (counterpart, claim),
            _ => return Ok(None),
        };
        let side_kind = match claim.side() {
            fsl_replay_base::proof_result::claim_forms::ProbabilityBoundSide::AtLeast => {
                SubsystemBoundKind::Lower
            }
            fsl_replay_base::proof_result::claim_forms::ProbabilityBoundSide::AtMost => {
                SubsystemBoundKind::Upper
            }
        };
        if claim_bound != side_kind || greater(lower.value(), upper.value(), exec)? {
            return Ok(None);
        }
        let Some(entries) = interval_entries(lower, Some(upper), None, extremum, binding, exec)?
        else {
            return Ok(None);
        };
        Ok(Some(Self::ValueBounds {
            lower: exact(lower.value(), exec)?,
            upper: ExactBound::Finite(exact(upper.value(), exec)?),
            method,
            exploration: BoundsExploration::Complete,
            entries,
            reductions: Vec::new(),
        }))
    }
    #[implements("FR-1042-AC-11", "FR-125-AC-9", "FR-1042-AC-36", "FR-1042-AC-37")]
    fn from_partial_probability_bounds(
        claim: &ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop> {
        use fsl_replay_base::proof_result::claim_forms::SubsystemBoundKind;
        use ExactProbabilityCertificateCheck::Accepted;
        let Accepted(claim) = claim else {
            return Ok(None);
        };
        if !fsl_replay_certificate_check::probability_certificate::ExactProbabilityAcceptance::is_claim_bound(claim)
            || claim.bound() != Some(SubsystemBoundKind::Lower)
        {
            return Ok(None);
        }
        if let ExactBound::Finite(upper) = &upper {
            if greater(claim.value(), upper.value(), exec)? {
                return Ok(None);
            }
        }
        let Some(entries) = interval_entries(claim, None, Some(&upper), extremum, binding, exec)?
        else {
            return Ok(None);
        };
        Ok(Some(Self::ValueBounds {
            lower: exact(claim.value(), exec)?,
            upper,
            method,
            exploration: BoundsExploration::Partial,
            entries,
            reductions: Vec::new(),
        }))
    }
}

/// `value` as a record's exact rational, copied and spelled under the
/// route's bounds.
fn exact(value: &Rational, exec: &Exec<'_>) -> Result<ExactRational, Stop> {
    let storage = exec.storage().budget();
    ExactRational::new(
        value.checked_copy(exec.bounds(), storage)?,
        exec.bounds(),
        storage,
    )
}

/// A copy of `bound` under the route's bounds.
fn copy_bound(bound: &ExactBound, exec: &Exec<'_>) -> Result<ExactBound, Stop> {
    Ok(match bound {
        ExactBound::Finite(value) => ExactBound::Finite(exact(value.value(), exec)?),
        ExactBound::Infinity => ExactBound::Infinity,
    })
}

/// Whether `left` exceeds `right`, ordered under the route's bounds.
fn greater(left: &Rational, right: &Rational, exec: &Exec<'_>) -> Result<bool, Stop> {
    match filament_exact::order_numbers(
        filament_exact::OrderingOperator::Less,
        filament_exact::OrderedOperands::Rationals(right, left),
        exec.bounds(),
        exec.storage().budget(),
    ) {
        filament_exact::Outcome::Completed(less) => Ok(less),
        filament_exact::Outcome::Stopped(stop) => Err(stop),
    }
}

/// Reserve `extra` more entries of `values` before it grows.
fn reserve<T>(values: &mut Vec<T>, extra: usize) -> Result<(), Stop> {
    values.try_reserve_exact(extra).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: extra.saturating_mul(std::mem::size_of::<T>()),
        })
    })
}

/// Pair the values retained independently by the checker in initial-state
/// order. `upper_end` is the objective's least upper bound when no upper
/// document is given; with one, each entry's upper end is that document's.
#[implements("FR-1042-AC-36", "FR-203-AC-24", "FR-125-AC-9")]
fn interval_entries(
    lower: &ExactProbabilityAcceptance,
    upper: Option<&ExactProbabilityAcceptance>,
    upper_end: Option<&ExactBound>,
    extremum: Option<Extremum>,
    binding: Option<ObjectReference>,
    exec: &Exec<'_>,
) -> Result<Option<Vec<ExactEntry>>, Stop> {
    let end = |exec: &Exec<'_>| -> Result<Option<ExactBound>, Stop> {
        Ok(match (upper, upper_end) {
            (Some(upper), _) => Some(ExactBound::Finite(exact(upper.value(), exec)?)),
            (None, Some(bound)) => Some(copy_bound(bound, exec)?),
            (None, None) => None,
        })
    };
    let Some(lower_values) = lower.initial_values() else {
        if upper.is_some_and(|upper| upper.initial_values().is_some()) {
            return Ok(None);
        }
        let Some(upper) = end(exec)? else {
            return Ok(None);
        };
        return Ok(Some(vec![ExactEntry {
            initial: 0,
            binding,
            instance: None,
            value: ExactOrBounds::Bounds {
                lower: exact(lower.value(), exec)?,
                upper,
            },
            extremum,
        }]));
    };
    let Some(bindings) = lower.initial_bindings() else {
        return Ok(None);
    };
    if lower.initial_instances().is_some() || bindings.len() != lower_values.len() {
        return Ok(None);
    }
    let upper_values = match upper {
        Some(upper) => {
            let Some(values) = upper.initial_values() else {
                return Ok(None);
            };
            if upper.initial_instances().is_some()
                || upper.initial_bindings() != Some(bindings)
                || values.len() != lower_values.len()
            {
                return Ok(None);
            }
            Some(values)
        }
        None => None,
    };
    let mut entries = Vec::new();
    reserve(&mut entries, lower_values.len())?;
    for (position, ((initial, low), binding)) in lower_values.iter().zip(bindings).enumerate() {
        exec.bounds().poll()?;
        let Some(low) = low.as_ref() else {
            return Ok(None);
        };
        let upper = match upper_values {
            Some(values) => {
                let Some((other, Some(high))) = values.get(position) else {
                    return Ok(None);
                };
                if other != initial || greater(low, high, exec)? {
                    return Ok(None);
                }
                ExactBound::Finite(exact(high, exec)?)
            }
            None => match end(exec)? {
                Some(bound) => bound,
                None => return Ok(None),
            },
        };
        entries.push(ExactEntry {
            initial: *initial,
            binding: binding.clone(),
            instance: None,
            value: ExactOrBounds::Bounds {
                lower: exact(low, exec)?,
                upper,
            },
            extremum,
        });
    }
    Ok(Some(entries))
}

impl TerminalRecordSettlement for TerminalRecord {
    #[implements("FR-289-AC-3", "FSpec-FR-331-AC-87")]
    fn of_state_graph(
        request_index: RequestIndex,
        backend: BackendId,
        record: crate::model_check::graph_settle::StateGraphRecord,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        (Self, crate::model_check::graph_settle::StateGraphRecord),
        Box<(
            crate::model_check::graph_settle::StateGraphRecord,
            filament_exact::Stop,
        )>,
    > {
        record.retain_terminal(request_index, backend, bounds, storage)
    }
    fn proved_by_exact_certificate(
        request_index: RequestIndex,
        backend: BackendId,
        check: &ExactProbabilityCertificateCheck,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop> {
        if let ExactProbabilityCertificateCheck::AcceptedVacuous(accepted)
        | ExactProbabilityCertificateCheck::AcceptedInfinite(accepted) = check
        {
            let Some(document) = accepted.retained_document() else {
                return Ok(None);
            };
            return Ok(Some(settled_record(
                request_index,
                backend,
                TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Certified,
                },
                SettledEvidence {
                    exact_certificate_document: Some(document.into()),
                    ..SettledEvidence::default()
                },
            )));
        }
        let ExactProbabilityCertificateCheck::Accepted(accepted) = check else {
            return Ok(None);
        };
        let Some(basis) = ProofBasis::from_exact_probability(check, extremum, binding, exec)?
        else {
            return Ok(None);
        };
        let certificate = accepted
            .certificate()
            .checked_copy(exec.bounds(), exec.storage().budget())?;
        Ok(Some(settled_record(
            request_index,
            backend,
            TerminalValue::Proved {
                basis,
                certification: Certification::Certified,
            },
            SettledEvidence {
                exact_certificate: Some(Box::new(certificate)),
                exact_certificate_document: accepted.document().map(Into::into),
                ..SettledEvidence::default()
            },
        )))
    }
    fn proved_by_value_bounds(
        (request_index, backend): (RequestIndex, BackendId),
        claim: &ExactProbabilityCertificateCheck,
        counterpart: &ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop> {
        let Some(basis) = ProofBasis::from_probability_bounds(
            claim,
            counterpart,
            method,
            extremum,
            binding,
            exec,
        )?
        else {
            return Ok(None);
        };
        let (
            ExactProbabilityCertificateCheck::Accepted(claim),
            ExactProbabilityCertificateCheck::Accepted(counterpart),
        ) = (claim, counterpart)
        else {
            return Ok(None);
        };
        Ok(Some(settled_record(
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
        )))
    }
    fn proved_by_partial_value_bounds(
        (request_index, backend): (RequestIndex, BackendId),
        claim: &ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
        exec: &Exec<'_>,
    ) -> Result<Option<Self>, Stop> {
        let Some(basis) = ProofBasis::from_partial_probability_bounds(
            claim, upper, method, extremum, binding, exec,
        )?
        else {
            return Ok(None);
        };
        let ExactProbabilityCertificateCheck::Accepted(claim) = claim else {
            return Ok(None);
        };
        Ok(Some(settled_record(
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
        )))
    }
    fn refuted_by_probability_witness(
        request_index: RequestIndex,
        backend: BackendId,
        item: &ObligationIdentity,
        reproduced: &ReproducedProbabilityWitness,
    ) -> Option<Self> {
        (item == &reproduced.evidence().item).then(|| refuted_record(request_index, backend, None))
    }

    fn proved_by_native_probability(
        request_index: RequestIndex,
        backend: BackendId,
        basis: ProofBasis,
    ) -> Option<Self> {
        if !matches!(
            basis,
            ProofBasis::ExactValue { .. }
                | ProofBasis::ValueBounds { .. }
                | ProofBasis::Exhaustive
        ) {
            return None;
        }
        Some(settled_record(
            request_index,
            backend,
            TerminalValue::Proved {
                basis,
                certification: Certification::Uncertified,
            },
            SettledEvidence::default(),
        ))
    }

    fn refuted_by_native_probability<C>(
        request_index: RequestIndex,
        backend: BackendId,
        witness: &fsl_replay_base::exact_probabilistic::ProbabilisticCounterexample<C>,
    ) -> Option<Self> {
        Some(crate::settling::probability_finding_record_value(
            request_index,
            backend,
            witness,
            TerminalValue::Refuted,
        ))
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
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
        match value.try_split_for_retention(bounds, storage) {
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
        failure: filament_exact::Stop,
    },
}

#[cfg(test)]
mod graph_retention_tests;
#[cfg(test)]
mod hyper_retention_tests;
