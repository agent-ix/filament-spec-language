// SPDX-License-Identifier: AGPL-3.0-or-later
//! Storage-only terminal sharing under the original request output owner.

use std::sync::Arc;

use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};

use super::{IncompleteCause, InconclusiveCause, ProofBasis, TerminalValue, UnavailabilityCause};

impl TerminalValue {
    /// Split native result custody without duplicating any owned payload.
    /// Inline scalars and existing shared handles need no new storage. A new
    /// shared payload is admitted before allocation; denial returns the exact
    /// original value. This does not retain any enclosing record metadata.
    #[allow(
        clippy::result_large_err,
        reason = "Return original native value on denial"
    )]
    pub fn try_split_for_retention(
        self,
        owner: &mut OutputAdmission,
    ) -> Result<(Self, Self), (Self, OutputAdmissionFailure)> {
        if let Some(other) = self.retention_handle_or_scalar() {
            return Ok((self, other));
        }
        if let Err(failure) = owner.admit_output_materialization(Self::retention_bytes()) {
            return Err((self, failure));
        }
        let original = Arc::new(self);
        Ok((Self::Shared(Arc::clone(&original)), Self::Shared(original)))
    }

    /// Initialized retained storage under the existing header/payload policy;
    /// this is not a promise about an allocator's private reservation size.
    fn retention_bytes() -> usize {
        std::alloc::Layout::new::<(
            std::sync::atomic::AtomicUsize,
            std::sync::atomic::AtomicUsize,
        )>()
        .extend(std::alloc::Layout::new::<Self>())
        .expect("shared header and terminal value fit address space")
        .0
        .pad_to_align()
        .size()
    }

    /// Duplicate only fixed scalars or previously admitted source handles.
    fn retention_handle_or_scalar(&self) -> Option<Self> {
        Some(match self {
            Self::Shared(original) => Self::Shared(Arc::clone(original)),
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
                InconclusiveCause::LassoNotConcretized => InconclusiveCause::LassoNotConcretized,
                InconclusiveCause::SufficientTestFailed => InconclusiveCause::SufficientTestFailed,
                InconclusiveCause::ConstraintReached { boundary_states } => {
                    InconclusiveCause::ConstraintReached {
                        boundary_states: *boundary_states,
                    }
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
                _ => return None,
            }),
            Self::Measured(_) => return None,
        })
    }
}
