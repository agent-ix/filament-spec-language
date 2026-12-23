// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-body control flow using the native outcome payload owners.

use filament_eval::Exec;
use filament_eval::FamilyResult;
use filament_exact::Stop;
use filament_exact::{LimitKind, Needed, Stop as KernelStop};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::location::ExpressionLocation;
use fsl_foundation::diagnostic::FaultEnvelope;
use fsl_foundation::stop_record::StopRecord;
/// The checker halt of a model query's halt. An absent key names its
/// binding by the node's wire text, rendered under the route's bounds.
pub(super) fn model_query_halt(
    halt: fsl_semantics::model::model_query::ModelQueryHalt,
    exec: &Exec<'_>,
) -> Halt {
    {
        use filament_eval::StateModelUndefined;
        use filament_semantic_value::catalog::render_identity;
        use fsl_semantics::model::model_query::ModelQueryHalt;
        match halt {
            ModelQueryHalt::Fault(fault) => Halt::Fault(fault.into()),
            ModelQueryHalt::Stop(stop) => Halt::Stop(stop),
            ModelQueryHalt::Refused(refusal) => Halt::Family(FamilyResult::Refused(Box::new(
                fsl_eval::value::ModelQueryRefusal {
                    cause: refusal.cause,
                    detail: refusal.detail,
                },
            ))),
            ModelQueryHalt::AbsentKey { population, key } => {
                let binding = match fsl_foundation::node_wire::node_key_to_text(
                    population.node(),
                    exec.bounds(),
                    exec.builder(),
                ) {
                    Ok(binding) => binding,
                    Err(stop) => return Halt::Stop(stop),
                };
                Halt::Family(FamilyResult::Undefined(Box::new(
                    StateModelUndefined::AbsentKey {
                        binding: binding.as_str().to_owned(),
                        key: render_identity(&key),
                    },
                )))
            }
            ModelQueryHalt::IncompleteClosure {
                queried_type,
                uncovered_subtypes,
            } => Halt::Family(FamilyResult::Undefined(Box::new(
                StateModelUndefined::IncompleteClosure {
                    queried_type,
                    uncovered_subtypes,
                },
            ))),
        }
    }
}

pub(super) enum Halt {
    Stop(Stop),
    Recorded(StopRecord),
    Located {
        stop: Box<Stop>,
        location: Option<ExpressionLocation>,
    },
    Family(FamilyResult),
    Fault(FaultEnvelope),
}

pub(super) fn fault(identifier: &'static str) -> Halt {
    Halt::Fault(InternalFault::new("S6a", identifier).into())
}

impl From<InternalFault> for Halt {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault.into())
    }
}

impl From<Stop> for Halt {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}

impl From<StopRecord> for Halt {
    fn from(stop: StopRecord) -> Self {
        Self::Recorded(stop)
    }
}

impl From<fsl_eval::value::collections::ValueCollectionHalt> for Halt {
    fn from(halt: fsl_eval::value::collections::ValueCollectionHalt) -> Self {
        use fsl_eval::value::collections::ValueCollectionHalt as CollectionHalt;
        match halt {
            CollectionHalt::Stop(stop) => Self::Stop(stop),
            CollectionHalt::Fault(identifier) => fault(identifier),
            CollectionHalt::SumSeedOutOfDomain | CollectionHalt::OnlyNotOne { .. } => {
                fault("collection-halt-unhandled")
            }
        }
    }
}

/// One cancel or deadline poll of the route's context as a kernel stop.
///
/// # Errors
/// The cancel that stopped the context.
pub(super) fn poll_kernel(exec: &Exec<'_>) -> Result<(), KernelStop> {
    exec.bounds().poll()
}

/// The cancel point of every discrete step of the evaluation.
///
/// # Errors
/// The cancel that stopped the context.
pub(super) fn poll(exec: &Exec<'_>) -> Result<(), Stop> {
    poll_kernel(exec)
}

/// Refuse a value dimension that exceeds the route's limit for it.
///
/// # Errors
/// The value limit that `needed` exceeds.
pub(super) fn admit_size(exec: &Exec<'_>, kind: LimitKind, needed: u64) -> Result<(), Stop> {
    let limits = exec.bounds().limits();
    let bound = match kind {
        LimitKind::IntegerBits => limits.integer_bits,
        LimitKind::DecimalDigits => limits.decimal_digits,
        LimitKind::ScaleExpansion => limits.scale_expansion,
        LimitKind::TextInputBytes => limits.text_input_bytes,
        LimitKind::TextScalars => limits.text_scalars,
        LimitKind::NormalizedScalars => limits.normalized_scalars,
        LimitKind::UnitEdges => limits.unit_edges,
        LimitKind::ValueOccurrences => limits.value_occurrences,
        LimitKind::LiveOccurrences => return Ok(()),
    };
    if needed > bound {
        return Err(KernelStop::ValueLimit {
            limit: kind,
            bound,
            needed: Needed::Exact(needed),
        });
    }
    Ok(())
}

/// The kernel stop of an undecided numeric-domain membership: a size the
/// route's integer bound does not admit, or the cancellation observed.
pub(in crate::model_check::finite_hyper_replay) fn membership_stop(
    failure: filament_exact::NumericMembershipFailure,
) -> Stop {
    match failure {
        filament_exact::NumericMembershipFailure::UnsupportedSize {
            measured_bits,
            limit_bits,
            ..
        } => Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: limit_bits,
            needed: Needed::Exact(measured_bits),
        },
        filament_exact::NumericMembershipFailure::Cancelled(cause) => Stop::Cancelled { cause },
    }
}
