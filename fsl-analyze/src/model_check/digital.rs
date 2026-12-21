// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-243's digital-clock integration with FR-126's instance combination.

use std::num::NonZeroUsize;

use fsl_engine_kernel::instance_records::InstanceFold;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ModelLetters;
use fsl_replay::{Combined, InstanceRecordStep, InstanceVerdict, ModelCheckOutcome};
use ix_trace_rs::implements;

pub use fsl_engine_explicit::model_check::digital::{
    DigitalCheckOutcome, DigitalLimits, DigitalRefusal, DigitalRequest, Strict,
};

/// Check a digital-clock item, combining its native instance verdicts in order.
///
/// # Errors
///
/// Returns the native route's [`DigitalRefusal`] without settling an outcome.
pub fn check_digital<L: ModelLetters>(
    request: &DigitalRequest<'_, '_, '_, L>,
    exec: &mut EvalContext<'_>,
) -> Result<DigitalCheckOutcome, DigitalRefusal> {
    check_digital_with_search(request, Default::default(), None, exec)
}

#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
pub(crate) fn check_digital_with_search<L: ModelLetters>(
    request: &DigitalRequest<'_, '_, '_, L>,
    search: crate::analyze::ModelCheckSearchOptions,
    accounting: Option<
        &mut Result<
            fsl_replay::outcome::accounting::ItemAccounting,
            fsl_replay::outcome::accounting::AccountingError,
        >,
    >,
    exec: &mut EvalContext<'_>,
) -> Result<DigitalCheckOutcome, DigitalRefusal> {
    fsl_engine_explicit::model_check::digital::run_digital(
        request,
        search.fingerprint,
        search.spill_memory_ceiling_bytes,
        accounting,
        combine_instances,
        exec,
    )
}

#[implements("FR-126-AC-30", "FR-126-AC-31", "FSpec-FR-361-AC-10")]
fn combine_instances(
    count: NonZeroUsize,
    next: &mut dyn FnMut() -> Result<Option<InstanceVerdict<ModelCheckOutcome>>, DigitalRefusal>,
) -> Result<Option<Combined<ModelCheckOutcome>>, DigitalRefusal> {
    let mut fold = InstanceFold::new(count);
    while let Some(verdict) = next()? {
        if fold.push(verdict) == InstanceRecordStep::Stop {
            break;
        }
    }
    Ok(fold.finish().ok())
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay::{IncompleteCause, RunStats};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-126-AC-31")]
    fn cancellation_overrides_an_earlier_not_proved_instance_without_another_pull() {
        let mut pulls = 0;
        let combined =
            combine_instances(NonZeroUsize::new(3).expect("three instances"), &mut || {
                pulls += 1;
                Ok(Some(match pulls {
                    1 => InstanceVerdict::NotProved(ModelCheckOutcome::BoundReached {
                        depth: 1,
                        stats: RunStats::default(),
                    }),
                    2 => InstanceVerdict::RunStop {
                        outcome: ModelCheckOutcome::Stopped {
                            cause: IncompleteCause::Cancelled {
                                source: filament_exact::CancelCause::Requested,
                            },
                            limit: None,
                            stats: RunStats::default(),
                        },
                        cancel: true,
                    },
                    _ => panic!("the settled cancellation must prevent another pull"),
                }))
            })
            .expect("the instance verdicts are available")
            .expect("cancellation settles the fold");

        assert_eq!(pulls, 2, "no instance is pulled after cancellation");
        assert!(matches!(
            combined,
            Combined::Stopped {
                index: 1,
                outcome: ModelCheckOutcome::Stopped {
                    cause: IncompleteCause::Cancelled {
                        source: filament_exact::CancelCause::Requested,
                    },
                    limit: None,
                    ..
                },
            }
        ));
    }
}
