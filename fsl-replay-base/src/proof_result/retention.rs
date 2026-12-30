// SPDX-License-Identifier: AGPL-3.0-or-later
//! Storage-only terminal sharing under the original request output owner.

use std::sync::Arc;

use filament_exact::{Bounds, Stop, StorageBudget, StorageLease};
use ix_trace_rs::implements;

use crate::result::terminal_data::IncompleteCause;

use super::{
    Certification, CertificationPolicy, InconclusiveCause, ProofBasis, TerminalValue,
    UnavailabilityCause,
};

/// A checked original proof withheld by the certified-proof requirement.
/// Cloning shares the existing admitted source, never its native basis.
#[derive(Clone, Debug)]
pub struct RetainedUncertifiedProof {
    original: SharedOutput<TerminalValue>,
    certification: Certification,
}

impl RetainedUncertifiedProof {
    test_support_public!(pub(crate),
    /// Validate an already shared proof without admission or allocation.
    #[implements("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
    #[implements("FSpec-FR-331-AC-8")]
    fn new(original: SharedOutput<TerminalValue>) -> Result<Self, SharedOutput<TerminalValue>> {
        let withheld = original.certification().filter(|certification| {
            original.category() == filament_semantic_value::catalog::Category::Success
                && CertificationPolicy::RequireCertified.withholds(*certification)
        });
        if let Some(certification) = withheld {
            Ok(Self {
                original,
                certification,
            })
        } else {
            Err(original)
        }
    }
    );

    /// Borrow the original proof basis whose certification was withheld.
    #[implements("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
    pub fn basis(&self) -> &ProofBasis {
        self.original
            .proof_basis()
            .expect("the retained source was checked as an uncertified proof")
    }

    /// The effective certification of the proof withheld by the policy.
    #[implements("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
    pub fn certification(&self) -> Certification {
        self.certification
    }

    /// Retain only a proof already checked by its consuming record policy.
    #[implements("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub(super) fn retain_checked(
        original: TerminalValue,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Box<(TerminalValue, Stop)>> {
        let source = match original {
            TerminalValue::ProofView(view) => {
                let (original, certification) = view.into_parts();
                return Ok(Self {
                    original,
                    certification,
                });
            }
            TerminalValue::Shared(source) => source,
            original => RetainedOutput::admit(original, bounds, storage).map_err(Box::new)?,
        };
        Ok(Self::new(source).unwrap_or_else(|_| {
            unreachable!("the consuming policy checked the original proof before retention")
        }))
    }
}

/// Internal operations on [`RetainedUncertifiedProof`] used by higher replay layers.
#[doc(hidden)]
pub trait RetainedUncertifiedProofExt: Sized {
    /// Share the source with its existing canonical output view.
    fn source(&self) -> &SharedOutput<TerminalValue>;
}

impl RetainedUncertifiedProofExt for RetainedUncertifiedProof {
    #[implements("FSpec-FR-331-AC-87")]
    fn source(&self) -> &SharedOutput<TerminalValue> {
        &self.original
    }
}

#[implements("FSpec-FR-331-AC-87")]
#[doc(hidden)]
pub fn shared_storage_bytes<T>() -> usize {
    std::alloc::Layout::new::<(
        std::sync::atomic::AtomicUsize,
        std::sync::atomic::AtomicUsize,
    )>()
    .extend(std::alloc::Layout::new::<T>())
    .expect("shared header and native payload fit address space")
    .0
    .pad_to_align()
    .size()
}

/// An immutable replay payload that holds its allocation reservation.
#[doc(hidden)]
pub type SharedOutput<T> = Arc<RetainedOutput<T>>;

/// The inline payload and lease shared by every reader.
#[doc(hidden)]
#[derive(Debug)]
pub struct RetainedOutput<T> {
    value: T,
    _storage: StorageLease,
}

impl<T> std::ops::Deref for RetainedOutput<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.value
    }
}

impl<T> AsRef<T> for RetainedOutput<T> {
    fn as_ref(&self) -> &T {
        &self.value
    }
}

impl<T> RetainedOutput<T> {
    /// Reserve the shared allocation before building its payload.
    #[doc(hidden)]
    pub fn reserve(bounds: &Bounds, storage: &StorageBudget) -> Result<StorageLease, Stop> {
        bounds.poll()?;
        storage.reserve(filament_exact::length_amount(shared_storage_bytes::<Self>()))
    }

    /// Move the payload and the allocation's reservation into one shared owner.
    #[doc(hidden)]
    pub fn from_reserved(value: T, storage: StorageLease) -> SharedOutput<T> {
        debug_assert!(
            storage.bytes() >= filament_exact::length_amount(shared_storage_bytes::<Self>())
        );
        Arc::new(Self {
            value,
            _storage: storage,
        })
    }

    /// Retain the payload, returning the original and its kernel stop on denial.
    #[doc(hidden)]
    pub fn admit(
        value: T,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SharedOutput<T>, (T, Stop)> {
        match Self::reserve(bounds, storage) {
            Ok(lease) => Ok(Self::from_reserved(value, lease)),
            Err(stop) => Err((value, stop)),
        }
    }

    /// Retain a stop cause after the caller has already observed that same
    /// stop. Reserve the shared storage without polling the bounds again, so
    /// a cancellation is not raised a second time in place of the cause being
    /// retained.
    pub(crate) fn admit_observed_stop(
        value: T,
        storage: &StorageBudget,
    ) -> Result<SharedOutput<T>, (T, Stop)> {
        match storage.reserve(filament_exact::length_amount(shared_storage_bytes::<Self>())) {
            Ok(lease) => Ok(Self::from_reserved(value, lease)),
            Err(stop) => Err((value, stop)),
        }
    }
}

type SharedValueResult<T> = Result<(T, SharedOutput<TerminalValue>), Box<(T, Stop)>>;

impl<A, D> super::TerminalStorage<A, D> {
    /// Share only this record's own value, preserving its evidence and backend.
    /// A second share reuses the admitted source.
    ///
    /// # Errors
    /// Return the untouched record when the output owner refuses the allocation.
    #[implements("FR-289-AC-3", "FSpec-FR-331-AC-87")]
    pub fn try_share_value(
        self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> SharedValueResult<Self> {
        if let TerminalValue::Shared(value) = &self.value {
            let source = Arc::clone(value);
            return Ok((self, source));
        }
        let lease = match RetainedOutput::<TerminalValue>::reserve(bounds, storage) {
            Ok(lease) => lease,
            Err(stop) => return Err(Box::new((self, stop))),
        };
        let (parts, original) = self.into_parts();
        let source = RetainedOutput::from_reserved(original, lease);
        Ok((
            parts.with_value(TerminalValue::Shared(Arc::clone(&source))),
            source,
        ))
    }
}

impl TerminalValue {
    /// Split native result custody without duplicating any owned payload.
    /// Inline scalars and existing shared handles need no new storage. A new
    /// shared payload is admitted before allocation; denial returns the exact
    /// original value. This does not retain any enclosing record metadata.
    #[allow(
        clippy::result_large_err,
        reason = "Return original native value on denial"
    )]
    #[implements("FSpec-FR-331-AC-87")]
    pub fn try_split_for_retention(
        self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(Self, Self), (Self, Stop)> {
        if let Some(sibling) = self.retention_handle_or_scalar() {
            return Ok((self, sibling));
        }
        if let Self::Incomplete(cause) = self {
            let original = RetainedOutput::admit(cause, bounds, storage)
                .map_err(|(cause, stop)| (Self::Incomplete(cause), stop))?;
            return Ok((
                Self::IncompleteShared(Arc::clone(&original)),
                Self::IncompleteShared(original),
            ));
        }
        let original = RetainedOutput::admit(self, bounds, storage)?;
        Ok((Self::Shared(Arc::clone(&original)), Self::Shared(original)))
    }

    test_support_public!(pub(crate),
    /// Initialized retained storage under the existing header/payload policy;
    /// this is not a promise about an allocator's private reservation size.
    #[implements("FSpec-FR-331-AC-87")]
    fn retention_bytes() -> usize {
        shared_storage_bytes::<RetainedOutput<Self>>()
    }
    );

    /// Duplicate only fixed scalars or previously admitted source handles.
    #[implements("FSpec-FR-331-AC-87")]
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn retention_handle_or_scalar(&self) -> Option<Self> {
        Some(match self {
            Self::Shared(original) => Self::Shared(Arc::clone(original)),
            Self::ProofView(view) => Self::ProofView(view.clone()),
            Self::IncompleteShared(cause) => Self::IncompleteShared(Arc::clone(cause)),
            Self::Tested => Self::Tested,
            Self::Refuted => Self::Refuted,
            Self::Failed => Self::Failed,
            Self::ToolFailed(failure) => Self::ToolFailed(*failure),
            Self::SpillStorageFailed(failure) => {
                Self::SpillStorageFailed(super::SpillStorageFailure {
                    store: failure.store,
                    operation: failure.operation,
                    category: failure.category,
                    segment: failure.segment,
                })
            }
            Self::Declined { cause, code } => Self::Declined {
                cause: *cause,
                code: *code,
            },
            Self::Proved {
                basis,
                certification,
            } => Self::Proved {
                basis: match basis {
                    ProofBasis::Checks { success_checks } => ProofBasis::Checks {
                        success_checks: *success_checks,
                    },
                    ProofBasis::Exhaustive => ProofBasis::Exhaustive,
                    ProofBasis::FiniteInduction { rounds, obligations } => {
                        ProofBasis::FiniteInduction { rounds: *rounds, obligations: *obligations }
                    }
                    ProofBasis::ZoneCertified => ProofBasis::ZoneCertified,
                    ProofBasis::ClosedForm { analysis } => ProofBasis::ClosedForm {
                        analysis: *analysis,
                    },
                    ProofBasis::BoundedComplete { depth } => {
                        ProofBasis::BoundedComplete { depth: *depth }
                    }
                    ProofBasis::Inductive { depth } => ProofBasis::Inductive { depth: *depth },
                    ProofBasis::InductiveSolver { method } => {
                        ProofBasis::InductiveSolver { method: *method }
                    }
                    _ => return None,
                },
                certification: *certification,
            },
            Self::Incomplete(cause) => Self::Incomplete(match cause {
                IncompleteCause::SharedFamilySemanticIncomplete(original) => {
                    IncompleteCause::SharedFamilySemanticIncomplete(Arc::clone(original))
                }
                IncompleteCause::RetainedFamilySemanticIncomplete(original) => {
                    IncompleteCause::RetainedFamilySemanticIncomplete(
                        super::RetainedClauseSemanticIncomplete {
                            source: Arc::clone(&original.source),
                        },
                    )
                }
                IncompleteCause::Stopped { stop } => IncompleteCause::Stopped { stop: stop.clone() },
                IncompleteCause::StoppedAtProducer { stop, producer_locus } => {
                    IncompleteCause::StoppedAtProducer {
                        stop: stop.clone(),
                        producer_locus: *producer_locus,
                    }
                }
                IncompleteCause::KernelStopped(stop) => {
                    IncompleteCause::KernelStopped(stop.clone())
                }
                IncompleteCause::TimedOut => IncompleteCause::TimedOut,
                IncompleteCause::ResourceExhausted => IncompleteCause::ResourceExhausted,
                IncompleteCause::UnresolvedDynamics => IncompleteCause::UnresolvedDynamics,
                IncompleteCause::CertificateUnchecked => IncompleteCause::CertificateUnchecked,
                IncompleteCause::RouteUnavailableRegionMdp => {
                    IncompleteCause::RouteUnavailableRegionMdp
                }
                _ => return None,
            }),
            Self::Inconclusive(cause) => Self::Inconclusive(match cause {
                InconclusiveCause::RetainedRefinementReplayParity(original) => {
                    InconclusiveCause::RetainedRefinementReplayParity(original.clone())
                }
                InconclusiveCause::RetainedProofNotCertified(original) => {
                    InconclusiveCause::RetainedProofNotCertified(original.clone())
                }
                InconclusiveCause::CertificateRejected { rule, at } => {
                    InconclusiveCause::CertificateRejected {
                        rule: *rule,
                        at: at.clone(),
                    }
                }
                InconclusiveCause::OpenHistory => InconclusiveCause::OpenHistory,
                InconclusiveCause::KaniVacuousProof => InconclusiveCause::KaniVacuousProof,
                InconclusiveCause::BoundReached { depth } => {
                    InconclusiveCause::BoundReached { depth: *depth }
                }
                InconclusiveCause::InductionNotClosed { depth } => {
                    InconclusiveCause::InductionNotClosed { depth: *depth }
                }
                InconclusiveCause::UndecidedSuccessor => InconclusiveCause::UndecidedSuccessor,
                InconclusiveCause::NoInitialState => InconclusiveCause::NoInitialState,
                InconclusiveCause::RefutedIgnoringConstraints => {
                    InconclusiveCause::RefutedIgnoringConstraints
                }
                InconclusiveCause::NoInstance => InconclusiveCause::NoInstance,
                InconclusiveCause::TemporalPending => InconclusiveCause::TemporalPending,
                InconclusiveCause::TemporalIndeterminate => {
                    InconclusiveCause::TemporalIndeterminate
                }
                InconclusiveCause::InsufficientData { count, min_count } => {
                    InconclusiveCause::InsufficientData {
                        count: *count,
                        min_count: *min_count,
                    }
                }
                InconclusiveCause::MatchUndetermined => InconclusiveCause::MatchUndetermined,
                InconclusiveCause::VacuousMatch => InconclusiveCause::VacuousMatch,
                InconclusiveCause::MappingUndetermined => InconclusiveCause::MappingUndetermined,
                InconclusiveCause::ReplayRefused(code) => InconclusiveCause::ReplayRefused(*code),
                InconclusiveCause::NoAdmittedBehaviour => InconclusiveCause::NoAdmittedBehaviour,
                InconclusiveCause::TransferNotPreserving {
                    reason: super::TransferReason::StutterClosure,
                } => InconclusiveCause::TransferNotPreserving {
                    reason: super::TransferReason::StutterClosure,
                },
                InconclusiveCause::LassoNotConcretized => InconclusiveCause::LassoNotConcretized,
                InconclusiveCause::SufficientTestFailed => InconclusiveCause::SufficientTestFailed,
                InconclusiveCause::ConstraintReached { boundary_states } => {
                    InconclusiveCause::ConstraintReached {
                        boundary_states: *boundary_states,
                    }
                }
                InconclusiveCause::FingerprintCollisionBound {
                    fingerprint_bits,
                    fingerprint_seed,
                    fingerprint_key_inputs,
                } => InconclusiveCause::FingerprintCollisionBound {
                    fingerprint_bits: *fingerprint_bits,
                    fingerprint_seed: *fingerprint_seed,
                    fingerprint_key_inputs: *fingerprint_key_inputs,
                },
                InconclusiveCause::MemoryBoundReached { bound, states } => {
                    InconclusiveCause::MemoryBoundReached {
                        bound: *bound,
                        states: *states,
                    }
                }
                InconclusiveCause::InstanceBoundReached { bound, states } => {
                    InconclusiveCause::InstanceBoundReached {
                        bound: *bound,
                        states: *states,
                    }
                }
                InconclusiveCause::ReductionNotPreserving { reduction, form } => {
                    InconclusiveCause::ReductionNotPreserving {
                        reduction: *reduction,
                        form: *form,
                    }
                }
                InconclusiveCause::StateGraphReductionNotPreserving { reduction, form } => {
                    InconclusiveCause::StateGraphReductionNotPreserving {
                        reduction: *reduction,
                        form: *form,
                    }
                }
                InconclusiveCause::ReplayRefusedAtBound {
                    code,
                    cause,
                    setting,
                    exceeded,
                } => InconclusiveCause::ReplayRefusedAtBound {
                    code: *code,
                    cause,
                    setting,
                    exceeded: super::BoundExceeded {
                        bound: exceeded.bound,
                        actual: exceeded.actual,
                    },
                },
                InconclusiveCause::ProtocolAnalysis(cause) => {
                    InconclusiveCause::ProtocolAnalysis(match cause {
                        crate::proof_result::protocol_causes::InconclusiveCause::Horizon => {
                            crate::proof_result::protocol_causes::InconclusiveCause::Horizon
                        }
                        crate::proof_result::protocol_causes::InconclusiveCause::PremiseNotStated {
                            member,
                        } => {
                            crate::proof_result::protocol_causes::InconclusiveCause::PremiseNotStated { member }
                        }
                        crate::proof_result::protocol_causes::InconclusiveCause::ReplayDisagreed => {
                            crate::proof_result::protocol_causes::InconclusiveCause::ReplayDisagreed
                        }
                        crate::proof_result::protocol_causes::InconclusiveCause::Unforced => {
                            crate::proof_result::protocol_causes::InconclusiveCause::Unforced
                        }
                        crate::proof_result::protocol_causes::InconclusiveCause::StrategyReplayFailed => {
                            crate::proof_result::protocol_causes::InconclusiveCause::StrategyReplayFailed
                        }
                        crate::proof_result::protocol_causes::InconclusiveCause::CutCount => {
                            crate::proof_result::protocol_causes::InconclusiveCause::CutCount
                        }
                        crate::proof_result::protocol_causes::InconclusiveCause::Undecided => {
                            crate::proof_result::protocol_causes::InconclusiveCause::Undecided
                        }
                        crate::proof_result::protocol_causes::InconclusiveCause::InstanceBoundReached {
                            max_live_instances,
                        } => crate::proof_result::protocol_causes::InconclusiveCause::InstanceBoundReached {
                            max_live_instances: *max_live_instances,
                        },
                    })
                }
                InconclusiveCause::ReductionHorizon { max_depth } => {
                    InconclusiveCause::ReductionHorizon {
                        max_depth: *max_depth,
                    }
                }
                InconclusiveCause::PremiseUnproved { premise, result } => {
                    InconclusiveCause::PremiseUnproved {
                        premise: *premise,
                        result: *result,
                    }
                }
                InconclusiveCause::ProviderAnswerUnconfirmed { premise } => {
                    InconclusiveCause::ProviderAnswerUnconfirmed { premise: *premise }
                }
                InconclusiveCause::ProofNotCertified {
                    basis: None,
                    certification,
                } => InconclusiveCause::ProofNotCertified {
                    basis: None,
                    certification: *certification,
                },
                _ => return None,
            }),
            Self::Unsupported(cause) => Self::Unsupported(match cause {
                UnavailabilityCause::SolverAbsent => UnavailabilityCause::SolverAbsent,
                UnavailabilityCause::HybridProviderAbsent => {
                    UnavailabilityCause::HybridProviderAbsent
                }
                UnavailabilityCause::BackendAbsent => UnavailabilityCause::BackendAbsent,
                UnavailabilityCause::Disposition => UnavailabilityCause::Disposition,
                UnavailabilityCause::UnsupportedSmtFragment => {
                    UnavailabilityCause::UnsupportedSmtFragment
                }
                UnavailabilityCause::ConfidenceBeyondPrecision => {
                    UnavailabilityCause::ConfidenceBeyondPrecision
                }
                UnavailabilityCause::UnsupportedReduction { reduction } => {
                    UnavailabilityCause::UnsupportedReduction {
                        reduction: *reduction,
                    }
                }
                UnavailabilityCause::UnsupportedHyperForm { reason } => {
                    UnavailabilityCause::UnsupportedHyperForm { reason: *reason }
                }
                UnavailabilityCause::StatisticalRequest(reason) => {
                    UnavailabilityCause::StatisticalRequest(*reason)
                }
                UnavailabilityCause::StrictClockConstraint { span } => {
                    UnavailabilityCause::StrictClockConstraint { span: *span }
                }
                UnavailabilityCause::PunctualInterval { span } => {
                    UnavailabilityCause::PunctualInterval { span: *span }
                }
                UnavailabilityCause::TimedFormShape {
                    span,
                    claim: None,
                    member: None,
                } => UnavailabilityCause::TimedFormShape {
                    span: *span,
                    claim: None,
                    member: None,
                },
                UnavailabilityCause::ValueCheck { form, reason } => {
                    UnavailabilityCause::ValueCheck {
                        form: *form,
                        reason: *reason,
                    }
                }
                UnavailabilityCause::ContractCheck { form, reason } => {
                    UnavailabilityCause::ContractCheck {
                        form: *form,
                        reason: *reason,
                    }
                }
                _ => return None,
            }),
            Self::Measured(_) => return None,
        })
    }
}

#[cfg(test)]
mod retention_fixtures;

#[cfg(test)]
mod tests {
    use super::retention_fixtures::*;
    use super::*;
    use crate::test_support::fixture_bounds;
    use filament_exact::{Needed, PhysicalStop, StorageClass};
    use ix_trace_rs::trace;

    fn owner(bytes: u64) -> StorageBudget {
        StorageBudget::new(StorageClass::Retained, bytes)
    }

    #[test]
    #[trace("FR-289-AC-3", "FSpec-FR-331-AC-87")]
    fn sharing_preserves_the_original_verdict_and_charges_once() {
        use crate::proof_result::TerminalRecord;
        use fsl_foundation::{BackendId, RequestIndex};

        let record = TerminalRecord::proved(RequestIndex::new(7), BackendId::new("sharing"), 3);
        let charge = u64::try_from(TerminalValue::retention_bytes()).unwrap();
        let (record, _) = *record
            .try_share_value(fixture_bounds(), &owner(0))
            .unwrap_err();
        assert_eq!(record.request_index(), RequestIndex::new(7));
        assert_eq!(record.backend(), Some(&BackendId::new("sharing")));
        let output = owner(charge);
        let (record, source) = record.try_share_value(fixture_bounds(), &output).unwrap();
        let (record, again) = record.try_share_value(fixture_bounds(), &output).unwrap();
        assert_eq!(output.live(), charge);
        assert!(Arc::ptr_eq(&source, &again));
        assert!(std::ptr::eq(record.value(), source.native_value()));
        assert!(matches!(
            source.proof_basis(),
            Some(ProofBasis::Checks { success_checks: 3 })
        ));
    }

    fn predicate(value: &TerminalValue) -> &str {
        let TerminalValue::Unsupported(UnavailabilityCause::RecoveryView { predicate }) =
            value.native_value()
        else {
            panic!("the native source must retain the original recovery-view cause")
        };
        predicate
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn terminal_retention_keeps_original_payload_and_live_storage() {
        let value = original();
        let buffer = predicate(&value).as_ptr();
        let charge = u64::try_from(TerminalValue::retention_bytes()).unwrap();
        let output = owner(charge);
        let (left, right) = value
            .try_split_for_retention(fixture_bounds(), &output)
            .expect("one admitted source");
        assert_eq!(output.live(), charge);
        assert_eq!(predicate(&left).as_ptr(), buffer);
        assert_eq!(predicate(&right).as_ptr(), buffer);
        assert!(std::ptr::eq(left.native_value(), right.native_value()));
        assert_eq!(left.measured_bytes(), right.measured_bytes());

        let (left, third) = left
            .try_split_for_retention(fixture_bounds(), &output)
            .expect("reuse admitted storage");
        assert_eq!(output.live(), charge);
        let TerminalValue::Shared(source) = &left else {
            panic!("the unshared payload needs retained storage")
        };
        assert!(!matches!(
            source.as_ref().as_ref(),
            TerminalValue::Shared(_)
        ));
        assert!(std::ptr::eq(third.native_value(), right.native_value()));
        drop(left);
        drop(right);
        assert_eq!(predicate(&third).as_ptr(), buffer);

        let denied = original();
        let denied_buffer = predicate(&denied).as_ptr();
        let (returned, failure) = denied
            .try_split_for_retention(fixture_bounds(), &output)
            .expect_err("same owner has no second retention allowance");
        assert!(matches!(returned, TerminalValue::Unsupported(_)));
        assert_eq!(predicate(&returned).as_ptr(), denied_buffer);
        assert_eq!(
            failure,
            Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Retained,
                bound: charge,
                requested: Needed::Exact(2 * charge),
            })
        );
        assert_eq!(output.live(), charge);
        drop(third);
        assert_eq!(output.live(), 0);
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn terminal_retention_scalars_and_existing_handles_need_no_new_storage() {
        let output = owner(0);
        for value in [
            TerminalValue::Tested,
            TerminalValue::Refuted,
            TerminalValue::Failed,
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 2 },
                certification: super::super::Certification::Certified,
            },
            TerminalValue::Incomplete(IncompleteCause::Stopped {
                stop: Box::new(fsl_foundation::stop_record::StopRecord::search_limit(
                    "test.stop",
                    1,
                    2,
                )),
            }),
            TerminalValue::Inconclusive(InconclusiveCause::TemporalPending),
        ] {
            let category = value.category();
            let (left, right) = value
                .try_split_for_retention(fixture_bounds(), &output)
                .expect("fixed scalars stay inline");
            assert!(!matches!(left, TerminalValue::Shared(_)));
            assert!(!matches!(right, TerminalValue::Shared(_)));
            assert_eq!(left.category(), category);
            assert_eq!(right.category(), category);
        }
        // The fixture begins with an already shared source; this tests handle
        // reuse, not the producer's admission of that existing source.
        let source_storage = owner(4096);
        let cause = RetainedOutput::admit(
            IncompleteCause::Stopped {
                stop: Box::new(fsl_foundation::stop_record::StopRecord::search_limit(
                    "test.stop",
                    1,
                    2,
                )),
            },
            fixture_bounds(),
            &source_storage,
        )
        .unwrap();
        let source = std::ptr::from_ref(&**cause);
        let (left, right) = TerminalValue::IncompleteShared(cause)
            .try_split_for_retention(fixture_bounds(), &output)
            .expect("reuse existing cause handles");
        assert!(std::ptr::eq(left.incomplete_cause().unwrap(), source));
        assert!(std::ptr::eq(right.incomplete_cause().unwrap(), source));
        assert_eq!(output.live(), 0);
    }

    #[test]
    #[trace("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
    fn certification_policy_restores_same_box_and_native_basis_on_denial() {
        use crate::{BackendId, RequestIndex, TerminalRecord};
        let record = Box::new(TerminalRecord::with_backend(
            RequestIndex::new(7),
            BackendId::new("original-backend"),
            uncertified_proof(),
        ));
        let address = record.as_ref() as *const TerminalRecord;
        let basis = reduction_buffer(record.value());
        let backend = record.backend().unwrap().as_str().as_ptr();
        let output = owner(0);
        let (returned, failure) = record
            .require_certified(fixture_bounds(), &output)
            .expect_err("retention must be admitted before mutation");
        assert!(std::ptr::eq(returned.as_ref(), address));
        assert_eq!(reduction_buffer(returned.value()), basis);
        assert_eq!(
            returned.value().certification(),
            Some(Certification::Uncertified)
        );
        assert_eq!(returned.request_index(), RequestIndex::new(7));
        assert_eq!(returned.backend().unwrap().as_str().as_ptr(), backend);
        assert_eq!(output.live(), 0);
        assert_eq!(
            failure,
            Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Retained,
                bound: 0,
                requested: Needed::Exact(u64::try_from(TerminalValue::retention_bytes()).unwrap()),
            })
        );
    }

    #[test]
    #[trace("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
    fn certification_policy_reuses_admitted_shared_proof_and_passes_inline_nonproof() {
        use crate::{BackendId, RequestIndex, TerminalRecord};
        let charge = u64::try_from(TerminalValue::retention_bytes()).unwrap();
        let output = owner(charge);
        let (source, sibling) = uncertified_proof()
            .try_split_for_retention(fixture_bounds(), &output)
            .expect("one admitted original source");
        let native = source.native_value() as *const TerminalValue;
        let record = Box::new(TerminalRecord::with_backend(
            RequestIndex::new(0),
            BackendId::new("backend"),
            source,
        ));
        let address = record.as_ref() as *const TerminalRecord;
        let record = record
            .require_certified(fixture_bounds(), &output)
            .expect("reuse the exhausted owner's existing source");
        assert!(std::ptr::eq(record.as_ref(), address));
        let TerminalValue::Inconclusive(InconclusiveCause::RetainedProofNotCertified(proof)) =
            record.value()
        else {
            panic!("retained proof")
        };
        assert!(std::ptr::eq(proof.source().native_value(), native));
        assert!(std::ptr::eq(
            proof.source().native_value(),
            sibling.native_value()
        ));
        assert!(!matches!(
            proof.source().as_ref().as_ref(),
            TerminalValue::Shared(_)
        ));
        assert_eq!(output.live(), charge);

        let empty = owner(0);
        for value in [
            TerminalValue::Failed,
            TerminalValue::Tested,
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Certified,
            },
        ] {
            let category = value.category();
            let certification = value.certification();
            let original = Box::new(TerminalRecord::with_backend(
                RequestIndex::new(1),
                BackendId::new("backend"),
                value,
            ));
            let address = original.as_ref() as *const TerminalRecord;
            let returned = original
                .require_certified(fixture_bounds(), &empty)
                .expect("non-withheld records do not allocate");
            assert!(std::ptr::eq(returned.as_ref(), address));
            assert_eq!(returned.value().category(), category);
            assert_eq!(returned.value().certification(), certification);
        }
        assert_eq!(empty.live(), 0);
    }

    #[test]
    #[trace("FSpec-FR-331-AC-8")]
    fn certification_policy_preserves_zero_success_vacuity_inline_and_shared() {
        use crate::proof_result::ReportedInconclusiveCause;
        use crate::{BackendId, RequestIndex, TerminalRecord};
        for certification in [Certification::Uncertified, Certification::Trusted] {
            let value = || TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 0 },
                certification,
            };
            let inline_owner = owner(0);
            let inline = Box::new(TerminalRecord::with_backend(
                RequestIndex::new(0),
                BackendId::new("kani"),
                value(),
            ));
            let inline_address = inline.as_ref() as *const TerminalRecord;
            let inline = inline
                .require_certified(fixture_bounds(), &inline_owner)
                .expect("a vacuous result is not a withheld proof");
            assert!(std::ptr::eq(inline.as_ref(), inline_address));
            assert_eq!(
                inline.value().category(),
                filament_semantic_value::catalog::Category::Inconclusive
            );
            assert!(matches!(
                inline.value().inconclusive_cause(),
                Some(ReportedInconclusiveCause::KaniVacuousProof)
            ));
            assert_eq!(inline_owner.live(), 0);

            let charge = u64::try_from(TerminalValue::retention_bytes()).unwrap();
            let shared_owner = owner(charge);
            let source = RetainedOutput::admit(value(), fixture_bounds(), &shared_owner).unwrap();
            let rejected = RetainedUncertifiedProof::new(Arc::clone(&source))
                .expect_err("a canonically inconclusive source cannot become a retained proof");
            assert!(Arc::ptr_eq(&source, &rejected));
            let shared = Box::new(TerminalRecord::with_backend(
                RequestIndex::new(1),
                BackendId::new("kani"),
                TerminalValue::Shared(Arc::clone(&source)),
            ));
            let shared_address = shared.as_ref() as *const TerminalRecord;
            let shared = shared
                .require_certified(fixture_bounds(), &shared_owner)
                .expect("reuse the original vacuous source");
            assert!(std::ptr::eq(shared.as_ref(), shared_address));
            assert!(std::ptr::eq(shared.value(), source.native_value()));
            assert_eq!(
                shared.value().category(),
                filament_semantic_value::catalog::Category::Inconclusive
            );
            assert!(matches!(
                shared.value().inconclusive_cause(),
                Some(ReportedInconclusiveCause::KaniVacuousProof)
            ));
            assert_eq!(shared_owner.live(), charge);
        }
    }

    #[test]
    #[trace("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
    fn retained_certification_source_rejects_certified_and_nonproof_unchanged() {
        let TerminalValue::Proved { basis, .. } = uncertified_proof() else {
            unreachable!()
        };
        let certified = TerminalValue::Proved {
            basis,
            certification: Certification::Certified,
        };
        let output = owner(65536);
        for value in [certified, original()] {
            let (value, sibling) = value
                .try_split_for_retention(fixture_bounds(), &output)
                .expect("admit actual source once");
            let TerminalValue::Shared(source) = value else {
                panic!("the dynamic fixture retains its original source")
            };
            let identity = Arc::as_ptr(&source);
            let used = output.live();
            let returned = RetainedUncertifiedProof::new(source)
                .expect_err("only a withheld proof yields this cause");
            assert!(std::ptr::eq(Arc::as_ptr(&returned), identity));
            assert!(std::ptr::eq(
                returned.native_value(),
                sibling.native_value()
            ));
            assert_eq!(
                output.live(),
                used,
                "validation neither allocates nor resets admission"
            );
        }
    }
}
