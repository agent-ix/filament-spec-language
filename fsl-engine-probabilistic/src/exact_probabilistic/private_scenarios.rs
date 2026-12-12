// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private algorithm assertions driven by the upper owner's genuine fixtures.

use super::route::ProbabilityOperations;
use super::ExactProbLimits;
use filament_exact::{ObjectReference, ScalarLimits};
use fsl_eval::simulation::model::ModelSimulationRequest;
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;
use fsl_replay_base::product_action::ProbabilityProductKey;
use fsl_semantics::source::ClaimRef;

type EncodeMonitor =
    fn(serde_json::Value) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

pub(super) trait Scenario<'model> {
    type Operations: ProbabilityOperations;

    fn operations(&self) -> Self::Operations;
    fn scalar_limits(&self) -> ScalarLimits;
    fn exact_limits(&self) -> ExactProbLimits;
    fn fixture(
        &mut self,
        index: usize,
    ) -> (
        ModelSimulationRequest<'model>,
        ClaimRef<'model>,
        Option<ObjectReference>,
    );
    fn encoders(&self) -> (EncodeMonitor, EncodeMonitor);
}

struct Context<N, F> {
    operations: N,
    fixture: F,
    scalar_limits: ScalarLimits,
    exact_limits: ExactProbLimits,
    digital_encode: EncodeMonitor,
    region_encode: EncodeMonitor,
}

impl<'model, N, F> Scenario<'model> for Context<N, F>
where
    N: ProbabilityOperations,
    F: FnMut(
        usize,
    ) -> (
        ModelSimulationRequest<'model>,
        ClaimRef<'model>,
        Option<ObjectReference>,
    ),
{
    type Operations = N;

    fn operations(&self) -> N {
        self.operations
    }

    fn scalar_limits(&self) -> ScalarLimits {
        self.scalar_limits
    }

    fn exact_limits(&self) -> ExactProbLimits {
        self.exact_limits
    }

    fn fixture(
        &mut self,
        index: usize,
    ) -> (
        ModelSimulationRequest<'model>,
        ClaimRef<'model>,
        Option<ObjectReference>,
    ) {
        (self.fixture)(index)
    }

    fn encoders(&self) -> (EncodeMonitor, EncodeMonitor) {
        (self.digital_encode, self.region_encode)
    }
}

/// Run one complete private producer scenario using its original upper fixtures.
///
/// The named analyzer case supplies real native operations, original model
/// requests and claim identities, and genuine native monitor-key encoders.
/// Accounting owners and private assertions remain inside the producer.
/// An unknown scenario returns an error and executes no assertions.
pub fn assert_private_probability_scenario<'model, N, F>(
    name: &str,
    fixture: F,
    scalar_limits: ScalarLimits,
    exact_limits: ExactProbLimits,
    operations: N,
    digital_encode: fn(
        serde_json::Value,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
    region_encode: fn(serde_json::Value) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
) -> Result<(), &'static str>
where
    N: ProbabilityOperations,
    F: FnMut(
        usize,
    ) -> (
        ModelSimulationRequest<'model>,
        ClaimRef<'model>,
        Option<ObjectReference>,
    ),
{
    let mut context = Context {
        operations,
        fixture,
        scalar_limits,
        exact_limits,
        digital_encode,
        region_encode,
    };
    if super::route::run_private_scenario(name, &mut context)
        || super::digital::run_private_scenario(name, &mut context)
        || super::residual::run_private_scenario(name, &mut context)
    {
        Ok(())
    } else {
        Err("unknown private probability scenario")
    }
}
