// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stored method parameters and request context for state-graph settlement.

use crate::certificate::subject::vocabulary::CheckedSubject;
use filament_checked::model::state_graph::CheckedStateGraphClaim;
use fsl_package_base::TemporalClockSelection;

use crate::limits::model_check_limits::ModelCheckLimits;

/// The method parameters of the run that decided the outcome: what every
/// FR-169 record states beside its value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StateGraphMethod {
    /// The run's limits, applied or defaulted.
    pub limits: ModelCheckLimits,
    /// The search horizon; `None` when the run set none.
    pub max_depth: Option<u64>,
    /// Phase 0's seed, applied or defaulted.
    pub seed: u64,
    /// Whether the run applied the state constraint selected in its request
    /// (FR-621-AC-25(k); the request member is specified by FR-160).
    pub state_constraint: bool,
}

/// Request context used to settle one state-graph item instance.
pub struct StateGraphSettlementContext<'context, 'subject> {
    pub(super) method: &'context StateGraphMethod,
    pub(super) subject: &'context CheckedSubject<'subject>,
    pub(super) claim: &'context CheckedStateGraphClaim,
    pub(super) temporal_clock_selections: &'context [TemporalClockSelection],
}

impl<'context, 'subject> StateGraphSettlementContext<'context, 'subject> {
    /// Build the settlement context from the run's checked claim and subject.
    pub fn new(
        method: &'context StateGraphMethod,
        subject: &'context CheckedSubject<'subject>,
        claim: &'context CheckedStateGraphClaim,
        temporal_clock_selections: &'context [TemporalClockSelection],
    ) -> Self {
        Self {
            method,
            subject,
            claim,
            temporal_clock_selections,
        }
    }
}

#[doc(hidden)]
pub fn settlement_inputs<'a, 's>(
    context: StateGraphSettlementContext<'a, 's>,
) -> (
    &'a StateGraphMethod,
    &'a CheckedSubject<'s>,
    &'a CheckedStateGraphClaim,
    &'a [TemporalClockSelection],
) {
    (
        context.method,
        context.subject,
        context.claim,
        context.temporal_clock_selections,
    )
}
