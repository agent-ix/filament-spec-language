// SPDX-License-Identifier: AGPL-3.0-or-later
//! Preserve original native data before the Boolean/value adapters.

mod points;
pub(crate) use points::Owner as PreparedDiagnosticPointOwner;
pub use points::PreparedDiagnosticPoints;
pub(crate) use points::PreparedDiagnosticSelection;

use super::evaluate::{DiagnosticRun, ReferenceOrigins, UnavailableRead};
use crate::context::EvalContext;
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::Outcome;
use fsl_foundation::budget::DiagnosticStop;
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use ix_trace_rs::implements;

/// Observe the diagnostic owner's cancellation. The owner counts no work
/// units, so a unit count never debits anything: the poll is the whole
/// observation, and it keeps the cause the owner's token carries.
pub(super) fn work(
    owner: &fsl_foundation::budget::DiagnosticBudget,
    _units: u64,
) -> Result<(), DiagnosticStop> {
    owner.bounds().poll().map_err(DiagnosticStop::from)
}

/// Retain `initialized_bytes` under the diagnostic owner's retained grant.
pub(super) fn storage(
    owner: &fsl_foundation::budget::DiagnosticBudget,
    initialized_bytes: usize,
) -> Result<(), DiagnosticStop> {
    let bytes = u64::try_from(initialized_bytes).map_err(|_| DiagnosticStop::SizeOverflow)?;
    owner.retain(bytes).map_err(DiagnosticStop::Budget)
}

/// The diagnostic evaluation of a finished native run: a completed value, the
/// stop the kernel reported with its original class, a family result, or the
/// unavailable read that ended the run. `ctx` is the context the run
/// evaluated under; a kernel stop keeps its own bound or cancellation cause.
#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-226-AC-16", "FSpec-FR-331-AC-80", "FR-063-AC-7")]
pub(super) fn evaluation(
    result: Result<DiagnosticRun, UnavailableRead>,
    _ctx: &EvalContext<'_>,
) -> DiagnosticEvaluation<ReferenceOrigins> {
    let (evaluation, origins, locus) = match result {
        Ok(evaluation) => evaluation,
        Err((binder, cause, location, slot)) => {
            return DiagnosticEvaluation::Unavailable {
                slot,
                binder,
                cause,
                location,
            };
        }
    };
    let cause = match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => match outcome {
            Outcome::Completed(value) => {
                return DiagnosticEvaluation::Completed { value, origins };
            }
            Outcome::Stopped(stop) => DiagnosticStop::from(stop),
        },
        FamilyOutcome::Stopped(record) => DiagnosticStop::Stopped(record),
        FamilyOutcome::FamilyEvaluated(family) => match family {
            FamilyResult::Refused(cause) => {
                return DiagnosticEvaluation::FamilyRefused {
                    cause,
                    location: evaluation.location,
                    locus,
                }
            }
            FamilyResult::Undefined(cause) => {
                return DiagnosticEvaluation::FamilyUndefined {
                    cause,
                    location: evaluation.location,
                    locus,
                }
            }
            FamilyResult::Incomplete(cause) => {
                return DiagnosticEvaluation::FamilyIncomplete {
                    cause,
                    location: evaluation.location,
                    locus,
                }
            }
        },
        #[cfg(seam_probe_eval_downstream)]
        FamilyOutcome::__SeamProbe => unreachable!("never constructed outside the probe build"),
    };
    DiagnosticEvaluation::Stopped {
        cause,
        location: evaluation.location,
        locus,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::context::StorageSettings;
    use filament_eval::Evaluation;
    use filament_eval::StorageLimits;
    use filament_exact::{
        Cancel, CancelCause, LimitKind, PhysicalStop, SemanticStop, Stop, Undefined, ValueLimits,
    };
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use ix_trace_rs::trace;

    fn limits() -> ValueLimits {
        ValueLimits {
            integer_bits: 11,
            decimal_digits: 13,
            scale_expansion: 17,
            text_input_bytes: 19,
            text_scalars: 23,
            normalized_scalars: 29,
            unit_edges: 31,
            value_occurrences: 37,
        }
    }

    /// The context a diagnostic route root builds over its owner's bounds.
    fn context(owner: &DiagnosticBudget) -> EvalContext<'_> {
        EvalContext::route_root(
            owner.bounds(),
            StorageLimits {
                pending_bytes: 1024,
                builder_bytes: 1024,
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.pending_bytes",
            },
        )
    }

    fn stopped(stop: Stop) -> DiagnosticRun {
        (
            Evaluation {
                outcome: FamilyOutcome::Evaluated(Outcome::Stopped(stop)),
                location: None,
                losses: Vec::new(),
                stop: None,
                peak_live_occurrences: 0,
            },
            ReferenceOrigins::default(),
            None,
        )
    }

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    #[test]
    fn a_value_limit_stop_keeps_its_original_bound() {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(0, limits(), &request);
        let ctx = context(&owner);
        let stop = Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: 11,
            needed: filament_exact::Needed::Exact(12),
        };
        let result = evaluation(Ok(stopped(stop)), &ctx);
        assert!(matches!(
            result,
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::Budget(BudgetStop::Kernel(Stop::ValueLimit {
                    limit: LimitKind::IntegerBits,
                    bound: 11,
                    ..
                })),
                ..
            }
        ));
        assert_eq!(owner.usage().retained_bytes, 0);
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    #[test]
    fn a_kernel_undefined_stop_keeps_its_original_reason() {
        let owner = DiagnosticBudget::new(0, limits(), &Cancel::new());
        let ctx = context(&owner);
        let undefined = evaluation(
            Ok(stopped(Stop::Semantic(SemanticStop::Undefined(
                Undefined::SumOutOfDomain,
            )))),
            &ctx,
        );
        assert!(matches!(
            undefined,
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::KernelUndefined(Undefined::SumOutOfDomain),
                ..
            }
        ));
    }

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    #[test]
    fn a_physical_allocation_stop_keeps_its_requested_bytes() {
        let owner = DiagnosticBudget::new(0, limits(), &Cancel::new());
        let ctx = context(&owner);
        let result = evaluation(
            Ok(stopped(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: 4096,
            }))),
            &ctx,
        );
        assert!(matches!(
            result,
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::Allocation { requested: 4096 },
                ..
            }
        ));
    }

    #[trace("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-80")]
    #[test]
    fn native_diagnostic_cancellation_keeps_its_source_without_polling_the_caller() {
        for source in [CancelCause::Requested, CancelCause::Deadline] {
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(0, limits(), &request);
            owner.cancel(source);
            let ctx = context(&owner);
            let original = ctx
                .bounds()
                .poll()
                .expect_err("the diagnostic's actual token denies the poll");
            let result = evaluation(Ok(stopped(original)), &ctx);
            assert!(matches!(
                result,
                DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::Budget(BudgetStop::Cancelled(actual)), ..
                } if actual == source
            ));
            assert_eq!(owner.usage().retained_bytes, 0);
            assert_eq!(request.tripped(), None);
        }
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn work_observes_the_owners_cancellation_and_retains_nothing() {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(19, limits(), &request);
        work(&owner, 7).expect("an uncancelled owner admits any unit count");
        assert_eq!(owner.usage().retained_bytes, 0);
        owner.cancel(CancelCause::Deadline);
        assert!(matches!(
            work(&owner, 7),
            Err(DiagnosticStop::Budget(BudgetStop::Cancelled(
                CancelCause::Deadline
            )))
        ));
        assert_eq!(owner.usage().retained_bytes, 0);
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn storage_retains_against_the_grant_and_keeps_the_first_denial() {
        let owner = DiagnosticBudget::new(18, limits(), &Cancel::new());
        storage(&owner, 10).expect("within the grant");
        storage(&owner, 8).expect("up to the grant");
        let prefix = owner.usage();
        assert_eq!(prefix.retained_bytes, 18);
        assert!(matches!(
            storage(&owner, 1),
            Err(DiagnosticStop::Budget(BudgetStop::Limit(original)))
                if original.setting() == fsl_foundation::Setting::AnalysisRetainedBytes
                    && original.configured_bound() == 18 && original.actual() == 19
        ));
        assert_eq!(owner.usage(), prefix, "a denied retention adds nothing");
    }
}
