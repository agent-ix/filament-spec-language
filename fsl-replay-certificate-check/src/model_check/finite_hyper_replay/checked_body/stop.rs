// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-body control flow using the native outcome payload owners.

use filament_eval::FamilyResult;
use filament_exact::{CancelCause, LimitKind, Needed, Stop as KernelStop};
use fsl_foundation::exec::Exec;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::stop::Stop;
use fsl_foundation::diagnostic::FaultEnvelope;
impl From<fsl_semantics::model::model_query::ModelQueryHalt> for Halt {
    fn from(halt: fsl_semantics::model::model_query::ModelQueryHalt) -> Self {
        use filament_eval::StateModelUndefined;
        use filament_semantic_value::catalog::render_identity;
        use fsl_semantics::model::model_query::ModelQueryHalt;
        match halt {
            ModelQueryHalt::Fault(fault) => Self::Fault(fault.into()),
            ModelQueryHalt::Stop(stop) => Self::Stop(stop),
            ModelQueryHalt::Refused(refusal) => Self::Family(FamilyResult::Refused(Box::new(
                fsl_eval::value::ModelQueryRefusal {
                    cause: refusal.cause,
                    detail: refusal.detail,
                },
            ))),
            ModelQueryHalt::AbsentKey { population, key } => Self::Family(FamilyResult::Undefined(
                Box::new(StateModelUndefined::AbsentKey {
                    binding: population.node().to_string(),
                    key: render_identity(&key),
                }),
            )),
            ModelQueryHalt::IncompleteClosure {
                queried_type,
                uncovered_subtypes,
            } => Self::Family(FamilyResult::Undefined(Box::new(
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
    exec.poll().map_err(|_| KernelStop::Cancelled {
        cause: exec
            .bounds()
            .cancel()
            .tripped()
            .unwrap_or(CancelCause::Deadline),
    })
}

/// The cancel point of every discrete step of the evaluation.
///
/// # Errors
/// The cancel that stopped the context.
pub(super) fn poll(exec: &Exec<'_>) -> Result<(), Stop> {
    poll_kernel(exec).map_err(Stop::from)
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
        return Err(Stop::from(KernelStop::ValueLimit {
            limit: kind,
            bound,
            needed: Needed::Exact(needed),
        }));
    }
    Ok(())
}

impl From<KernelStop> for Halt {
    fn from(stop: KernelStop) -> Self {
        Self::Stop(Stop::from(stop))
    }
}
