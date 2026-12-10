// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-body control flow using the native outcome payload owners.

use filament_eval::FamilyResult;
use filament_exact::Incomplete;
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

impl From<Incomplete> for Halt {
    fn from(incomplete: Incomplete) -> Self {
        Self::Stop(Stop::Incomplete(incomplete))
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
