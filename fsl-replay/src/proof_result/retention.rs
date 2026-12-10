// SPDX-License-Identifier: AGPL-3.0-or-later
//! Storage-only terminal sharing under the original request output owner.

use std::sync::Arc;

use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use ix_trace_rs::implements;

use super::{
    Certification, CertificationPolicy, IncompleteCause, InconclusiveCause, ProofBasis,
    TerminalValue, UnavailabilityCause,
};

/// A checked original proof withheld by the certified-proof requirement.
/// Cloning shares the existing admitted source, never its native basis.
#[derive(Clone, Debug)]
pub struct RetainedUncertifiedProof {
    original: Arc<TerminalValue>,
    certification: Certification,
}

impl RetainedUncertifiedProof {
    /// Validate an already shared proof without admission or allocation.
    #[implements("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
    #[implements("FSpec-FR-331-AC-8")]
    pub(crate) fn new(original: Arc<TerminalValue>) -> Result<Self, Arc<TerminalValue>> {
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

    /// Share the source with its existing canonical output view.
    #[implements("FSpec-FR-331-AC-87")]
    pub(crate) fn source(&self) -> &Arc<TerminalValue> {
        &self.original
    }

    /// Retain only a proof already checked by its consuming record policy.
    #[implements("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub(super) fn retain_checked(
        original: TerminalValue,
        owner: &mut OutputAdmission,
    ) -> Result<Self, Box<(TerminalValue, OutputAdmissionFailure)>> {
        let source = match original {
            TerminalValue::ProofView(view) => {
                let (original, certification) = view.into_parts();
                return Ok(Self {
                    original,
                    certification,
                });
            }
            TerminalValue::Shared(source) => source,
            original => {
                if let Err(failure) =
                    owner.admit_output_materialization(TerminalValue::retention_bytes())
                {
                    return Err(Box::new((original, failure)));
                }
                Arc::new(original)
            }
        };
        Ok(Self::new(source).unwrap_or_else(|_| {
            unreachable!("the consuming policy checked the original proof before retention")
        }))
    }
}

#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn shared_storage_bytes<T>() -> usize {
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
        owner: &mut OutputAdmission,
    ) -> Result<(Self, Self), (Self, OutputAdmissionFailure)> {
        self.split_with_fixed_storage(0, owner)
            .map_err(|failure| *failure)
    }

    /// Admit the fixed warning-source layout together with the value, before
    /// either source moves or allocates. Only the sibling warning transaction
    /// supplies this checked, fixed type layout.
    #[implements("FSpec-FR-331-AC-87")]
    pub(super) fn split_with_fixed_storage(
        self,
        additional: usize,
        owner: &mut OutputAdmission,
    ) -> Result<(Self, Self), Box<(Self, OutputAdmissionFailure)>> {
        let sibling = self.retention_handle_or_scalar();
        let native_bytes = if sibling.is_some() {
            0
        } else if matches!(&self, Self::Incomplete(_)) {
            shared_storage_bytes::<IncompleteCause>()
        } else {
            Self::retention_bytes()
        };
        let bytes = native_bytes
            .checked_add(additional)
            .expect("the fixed terminal and warning-source layouts fit address space");
        if bytes != 0 {
            if let Err(failure) = owner.admit_output_materialization(bytes) {
                return Err(Box::new((self, failure)));
            }
        }
        if let Some(sibling) = sibling {
            return Ok((self, sibling));
        }
        if let Self::Incomplete(cause) = self {
            let original = Arc::new(cause);
            return Ok((
                Self::IncompleteShared(Arc::clone(&original)),
                Self::IncompleteShared(original),
            ));
        }
        let original = Arc::new(self);
        Ok((Self::Shared(Arc::clone(&original)), Self::Shared(original)))
    }

    /// Initialized retained storage under the existing header/payload policy;
    /// this is not a promise about an allocator's private reservation size.
    #[implements("FSpec-FR-331-AC-87")]
    pub(super) fn retention_bytes() -> usize {
        shared_storage_bytes::<Self>()
    }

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
                IncompleteCause::TimedOut => IncompleteCause::TimedOut,
                IncompleteCause::Cancelled { source } => {
                    IncompleteCause::Cancelled { source: *source }
                }
                IncompleteCause::ResourceExhausted => IncompleteCause::ResourceExhausted,
                IncompleteCause::LimitReached {
                    limit,
                    value,
                    required: None,
                } => IncompleteCause::LimitReached {
                    limit: *limit,
                    value: *value,
                    required: None,
                },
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
mod tests {
    use super::*;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use ix_trace_rs::trace;

    fn owner(bytes: u64) -> OutputAdmission {
        OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1024,
            output_bytes: bytes,
        })
    }

    fn original() -> TerminalValue {
        TerminalValue::Unsupported(UnavailabilityCause::RecoveryView {
            predicate: "original-owned-recovery-predicate".repeat(16),
        })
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
    fn terminal_retention_keeps_original_payload_and_cumulative_owner() {
        let value = original();
        let buffer = predicate(&value).as_ptr();
        let charge = u64::try_from(TerminalValue::retention_bytes()).unwrap();
        let mut output = owner(charge);
        let (left, right) = value
            .try_split_for_retention(&mut output)
            .expect("one admitted source");
        assert_eq!(output.output_bytes(), charge);
        assert_eq!(predicate(&left).as_ptr(), buffer);
        assert_eq!(predicate(&right).as_ptr(), buffer);
        assert!(std::ptr::eq(left.native_value(), right.native_value()));
        assert_eq!(left.measured_bytes(), right.measured_bytes());

        let (left, third) = left
            .try_split_for_retention(&mut output)
            .expect("reuse admitted storage");
        assert_eq!(output.output_bytes(), charge);
        let TerminalValue::Shared(source) = &left else {
            panic!("the unshared payload needs retained storage")
        };
        assert!(!matches!(source.as_ref(), TerminalValue::Shared(_)));
        assert!(std::ptr::eq(third.native_value(), right.native_value()));
        drop(left);
        drop(right);
        assert_eq!(predicate(&third).as_ptr(), buffer);

        let denied = original();
        let denied_buffer = predicate(&denied).as_ptr();
        let (returned, failure) = denied
            .try_split_for_retention(&mut output)
            .expect_err("same owner has no second retention allowance");
        assert!(matches!(returned, TerminalValue::Unsupported(_)));
        assert_eq!(predicate(&returned).as_ptr(), denied_buffer);
        assert_eq!(
            failure,
            OutputAdmissionFailure::OutputBytes {
                limit: charge,
                consumed: charge,
                requested: charge
            }
        );
        assert_eq!(output.output_bytes(), charge);
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn terminal_retention_scalars_and_existing_handles_need_no_new_storage() {
        let mut output = owner(0);
        for value in [
            TerminalValue::Tested,
            TerminalValue::Refuted,
            TerminalValue::Failed,
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 2 },
                certification: super::super::Certification::Certified,
            },
            TerminalValue::Incomplete(IncompleteCause::TimedOut),
            TerminalValue::Inconclusive(InconclusiveCause::TemporalPending),
        ] {
            let category = value.category();
            let (left, right) = value
                .try_split_for_retention(&mut output)
                .expect("fixed scalars stay inline");
            assert!(!matches!(left, TerminalValue::Shared(_)));
            assert!(!matches!(right, TerminalValue::Shared(_)));
            assert_eq!(left.category(), category);
            assert_eq!(right.category(), category);
        }
        // The fixture begins with an already shared source; this tests handle
        // reuse, not the producer's admission of that existing source.
        let cause = Arc::new(IncompleteCause::TimedOut);
        let source = Arc::as_ptr(&cause);
        let (left, right) = TerminalValue::IncompleteShared(cause)
            .try_split_for_retention(&mut output)
            .expect("reuse existing cause handles");
        assert!(std::ptr::eq(left.incomplete_cause().unwrap(), source));
        assert!(std::ptr::eq(right.incomplete_cause().unwrap(), source));
        assert_eq!(output.output_bytes(), 0);
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87", "FR-069-AC-1", "FR-069-AC-4")]
    fn terminal_retention_has_native_wire_label_and_preserves_record_storage() {
        use super::super::{
            measured_encoded_bytes, read_backend_provider_envelope, BackendProviderSource,
            BoundExceeded, ProofResultRefusal, ReplayLimits,
        };
        use crate::{OutcomeItem, RequestIndex, TerminalRecord};
        let mut output = owner(65536);
        let (left, right) = original()
            .try_split_for_retention(&mut output)
            .expect("admitted source");
        let native = left.native_value() as *const TerminalValue;
        let owned = TerminalRecord::from_value(RequestIndex::new(0), original());
        let record = TerminalRecord::from_value(RequestIndex::new(0), left);
        assert!(std::ptr::eq(record.value(), native));
        assert_eq!(record.value().category(), owned.value().category());
        assert_eq!(
            record.value().measured_bytes(),
            owned.value().measured_bytes()
        );
        let shared_wire = OutcomeItem::wire_from_terminal_using(&record, &mut output)
            .expect("shared native wire");
        let owned_wire =
            OutcomeItem::wire_from_terminal_using(&owned, &mut output).expect("owned native wire");
        assert_eq!(shared_wire, owned_wire);
        assert_eq!(shared_wire["result"], "unsupported");
        assert_eq!(shared_wire["cause"]["kind"], "recovery-view");
        assert!(std::ptr::eq(right.native_value(), native));
        let source = BackendProviderSource {
            backend_identity: "backend".to_owned(),
            items: vec![record],
        };
        let owned_source = BackendProviderSource {
            backend_identity: "backend".to_owned(),
            items: vec![owned],
        };
        let limits = ReplayLimits { input_bytes: 65536 };
        let measured =
            measured_encoded_bytes(&source, limits).expect("measure shared native value");
        assert_eq!(
            measured,
            measured_encoded_bytes(&owned_source, limits).expect("measure owned native value")
        );
        let exact = ReplayLimits {
            input_bytes: u64::try_from(measured).unwrap(),
        };
        let envelopes = read_backend_provider_envelope(&source, exact).expect("exact bound admits");
        assert_eq!(envelopes.len(), 1);
        assert!(std::ptr::eq(envelopes[0].record().value(), native));
        let short = ReplayLimits {
            input_bytes: exact.input_bytes - 1,
        };
        assert_eq!(
            read_backend_provider_envelope(&source, short).unwrap_err(),
            ProofResultRefusal::BoundExceeded(BoundExceeded {
                bound: short.input_bytes,
                actual: measured
            })
        );
        assert!(matches!(
            source.items.into_iter().next().unwrap().into_value(),
            TerminalValue::Shared(_)
        ));
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87", "FR-069-AC-1")]
    fn shared_terminal_observations_preserve_scalar_verdict_and_evidence_guards() {
        use crate::{
            BackendId, Certification, OutcomeAxes, OutcomeItem, RequestIndex, TerminalRecord,
            TerminalRecordRefusal,
        };
        // Public storage may wrap a scalar even though the splitting policy
        // keeps it inline. Admit those fixture sources on the same real owner
        // so normalization is tested independently of that optimization.
        fn retained(value: TerminalValue, output: &mut OutputAdmission) -> TerminalValue {
            output
                .admit_output_materialization(TerminalValue::retention_bytes())
                .expect("fixture source storage is admitted");
            TerminalValue::Shared(Arc::new(value))
        }
        let mut output = owner(65536);
        let proof = retained(
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Certified,
            },
            &mut output,
        );
        assert!(matches!(proof.proof_basis(), Some(ProofBasis::Exhaustive)));
        assert_eq!(proof.certification(), Some(Certification::Certified));
        assert_eq!(
            proof.category(),
            filament_semantic_value::catalog::Category::Success
        );
        assert_eq!(crate::ItemLabel::of(&proof), crate::ItemLabel::Proved);
        assert_eq!(
            OutcomeAxes::of_record(&proof, false),
            OutcomeAxes::of_record(proof.native_value(), false)
        );
        let source = TerminalRecord::from_value(RequestIndex::new(0), proof);
        let wire = OutcomeItem::wire_from_terminal_using(&source, &mut output)
            .expect("original proof wire");
        assert_eq!(wire["result"], "proved");
        assert_eq!(wire["certification"], "certified");

        let record = TerminalRecord::with_backend(
            RequestIndex::new(1),
            BackendId::new("backend"),
            retained(
                TerminalValue::Unsupported(UnavailabilityCause::Disposition),
                &mut output,
            ),
        );
        assert!(record.disposed);
        assert!(
            record.diagnostic().is_some(),
            "shared disposition keeps its required diagnostic"
        );
        assert!(record.disposition_detail.is_some());

        let refuted = retained(TerminalValue::Refuted, &mut output);
        assert!(matches!(
            TerminalRecord::of_hybrid(
                RequestIndex::new(2),
                BackendId::new("backend"),
                refuted,
                None
            ),
            Err(TerminalRecordRefusal::RefutedWithoutCounterexample)
        ));

        let cancelled = retained(
            TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: filament_exact::CancelCause::Requested,
            }),
            &mut output,
        );
        assert!(matches!(
            cancelled.incomplete_cause(),
            Some(IncompleteCause::Cancelled {
                source: filament_exact::CancelCause::Requested
            })
        ));
        let observed = output.output_bytes();
        assert_eq!(
            cancelled.category(),
            filament_semantic_value::catalog::Category::Incomplete
        );
        assert!(cancelled.proof_basis().is_none());
        assert!(cancelled.certification().is_none());
        assert_eq!(
            output.output_bytes(),
            observed,
            "borrowing a source materializes nothing"
        );
    }

    fn uncertified_proof() -> TerminalValue {
        TerminalValue::Proved {
            basis: ProofBasis::Reduced {
                reductions: vec![super::super::AppliedReduction::PartialOrder {
                    proviso: super::super::Proviso::BreadthFirstRevisit,
                }],
            },
            certification: Certification::Uncertified,
        }
    }

    fn reduction_buffer(value: &TerminalValue) -> *const super::super::AppliedReduction {
        let Some(ProofBasis::Reduced { reductions }) = value.proof_basis() else {
            panic!("the original proof keeps its reduced basis")
        };
        reductions.as_ptr()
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
        let mut output = owner(0);
        let (returned, failure) = record
            .require_certified(&mut output)
            .expect_err("retention must be admitted before mutation");
        assert!(std::ptr::eq(returned.as_ref(), address));
        assert_eq!(reduction_buffer(returned.value()), basis);
        assert_eq!(
            returned.value().certification(),
            Some(Certification::Uncertified)
        );
        assert_eq!(returned.request_index(), RequestIndex::new(7));
        assert_eq!(returned.backend().unwrap().as_str().as_ptr(), backend);
        assert_eq!(output.output_bytes(), 0);
        assert_eq!(
            failure,
            OutputAdmissionFailure::OutputBytes {
                limit: 0,
                consumed: 0,
                requested: u64::try_from(TerminalValue::retention_bytes()).unwrap()
            }
        );
    }

    #[test]
    #[trace("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
    fn certification_policy_retains_basis_once_and_wire_view_keeps_same_source() {
        use crate::{BackendId, OutcomeItem, RequestIndex, TerminalRecord};
        let record = Box::new(TerminalRecord::with_backend(
            RequestIndex::new(3),
            BackendId::new("backend"),
            uncertified_proof(),
        ));
        let address = record.as_ref() as *const TerminalRecord;
        let basis = reduction_buffer(record.value());
        let mut output = owner(65536);
        let mut record = record
            .require_certified(&mut output)
            .expect("the existing owner admits one retained source");
        assert!(std::ptr::eq(record.as_ref(), address));
        assert_eq!(
            output.output_bytes(),
            u64::try_from(TerminalValue::retention_bytes()).unwrap()
        );
        let TerminalValue::Inconclusive(InconclusiveCause::RetainedProofNotCertified(proof)) =
            record.value()
        else {
            panic!("the policy retains the original proof cause")
        };
        assert_eq!(proof.certification(), Certification::Uncertified);
        let ProofBasis::Reduced { reductions } = proof.basis() else {
            panic!("original reduced basis")
        };
        assert_eq!(reductions.as_ptr(), basis);
        let lifetime = Arc::downgrade(proof.source());
        assert_eq!(lifetime.strong_count(), 1);
        let item = OutcomeItem::from_terminal_using(&mut record, &mut output)
            .expect("the same owner funds the canonical output");
        assert_eq!(
            lifetime.strong_count(),
            2,
            "the output retains the same source handle"
        );
        drop(record);
        assert_eq!(lifetime.strong_count(), 1);
        let wire = serde_json::to_value(&item).expect("native basis serializer");
        assert_eq!(wire["result"], "inconclusive");
        assert_eq!(wire["cause"]["kind"], "proof-not-certified");
        assert_eq!(wire["cause"]["certification"], "uncertified");
        assert_eq!(
            wire["cause"]["basis"],
            serde_json::json!({"type":"reduced","reductions":[{"type":"partial-order","proviso":"breadth-first-revisit"}]})
        );
        assert_eq!(reduction_buffer(&lifetime.upgrade().unwrap()), basis);
        drop(item);
        assert_eq!(lifetime.strong_count(), 0);
    }

    #[test]
    #[trace("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
    fn certification_policy_reuses_admitted_shared_proof_and_passes_inline_nonproof() {
        use crate::{BackendId, RequestIndex, TerminalRecord};
        let charge = u64::try_from(TerminalValue::retention_bytes()).unwrap();
        let mut output = owner(charge);
        let (source, sibling) = uncertified_proof()
            .try_split_for_retention(&mut output)
            .expect("one admitted original source");
        let native = source.native_value() as *const TerminalValue;
        let record = Box::new(TerminalRecord::with_backend(
            RequestIndex::new(0),
            BackendId::new("backend"),
            source,
        ));
        let address = record.as_ref() as *const TerminalRecord;
        let record = record
            .require_certified(&mut output)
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
        assert!(!matches!(proof.source().as_ref(), TerminalValue::Shared(_)));
        assert_eq!(output.output_bytes(), charge);

        let mut empty = owner(0);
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
                .require_certified(&mut empty)
                .expect("non-withheld records do not allocate");
            assert!(std::ptr::eq(returned.as_ref(), address));
            assert_eq!(returned.value().category(), category);
            assert_eq!(returned.value().certification(), certification);
        }
        assert_eq!(empty.output_bytes(), 0);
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
            let mut inline_owner = owner(0);
            let inline = Box::new(TerminalRecord::with_backend(
                RequestIndex::new(0),
                BackendId::new("kani"),
                value(),
            ));
            let inline_address = inline.as_ref() as *const TerminalRecord;
            let inline = inline
                .require_certified(&mut inline_owner)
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
            assert_eq!(inline_owner.output_bytes(), 0);

            let charge = u64::try_from(TerminalValue::retention_bytes()).unwrap();
            let mut shared_owner = owner(charge);
            shared_owner
                .admit_output_materialization(TerminalValue::retention_bytes())
                .unwrap();
            let source = Arc::new(value());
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
                .require_certified(&mut shared_owner)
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
            assert_eq!(shared_owner.output_bytes(), charge);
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
        let mut output = owner(65536);
        for value in [certified, original()] {
            let (value, sibling) = value
                .try_split_for_retention(&mut output)
                .expect("admit actual source once");
            let TerminalValue::Shared(source) = value else {
                panic!("the dynamic fixture retains its original source")
            };
            let identity = Arc::as_ptr(&source);
            let used = output.output_bytes();
            let returned = RetainedUncertifiedProof::new(source)
                .expect_err("only a withheld proof yields this cause");
            assert!(std::ptr::eq(returned.as_ref(), identity));
            assert!(std::ptr::eq(
                returned.native_value(),
                sibling.native_value()
            ));
            assert_eq!(
                output.output_bytes(),
                used,
                "validation neither allocates nor resets admission"
            );
        }
    }
}
