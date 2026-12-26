// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native value-validity integration: the higher owner supplies the engine
//! with the selected target for every domain, evaluation and replay operation.

use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_engine_arms::value_check::{Replay, ValueTargetService};
use fsl_eval::context::EvalContext;
use fsl_replay::value_check::{
    ClaimForm, ParameterDomain, ReproducedViolation, TargetParameter, ValueCheckVerdict,
    ValueTarget, Violation,
};
use fsl_replay::Value;
use ix_trace_rs::implements;

pub use fsl_engine_arms::value_check::{check_value, manifest, ValueRefusal, ValueRequest};

/// The native value-validity outcome retaining authentic replay evidence.
pub type ValueOutcome = fsl_engine_arms::value_check::ValueOutcome<ReproducedViolation>;

/// A value-validity counterexample reproduced by the native replay owner.
pub type ValueCounterexample =
    fsl_engine_arms::value_check::ValueCounterexample<ReproducedViolation>;

/// The native value-validity report consumed by concrete settlement.
pub type ValueReport = fsl_engine_arms::value_check::ValueReport<ReproducedViolation>;

/// The native selection retained by an actual source or package value item.
/// Its private target supplies both item metadata and the whole engine service.
pub struct NativeValueTarget<'p> {
    native: ValueTarget<'p>,
}

impl<'p> NativeValueTarget<'p> {
    /// Retain an already selected native target without evaluating it.
    pub fn new(native: ValueTarget<'p>) -> Self {
        Self { native }
    }

    /// The selected function's parameters in declared order.
    pub fn parameters(&self) -> &[TargetParameter] {
        self.native.parameters()
    }

    /// The selected claim occurrence used by the item adapter.
    pub fn claim(&self) -> &OccurrenceKey {
        self.native.claim()
    }
}

impl ValueTargetService for NativeValueTarget<'_> {
    type Evidence = ReproducedViolation;

    fn form(&self) -> ClaimForm {
        self.native.form()
    }

    fn parameter_domains(&self) -> impl Iterator<Item = &ParameterDomain> + '_ {
        self.native.parameters().iter().map(|p| p.domain())
    }

    #[implements("FSpec-FR-483-AC-3")]
    fn admits(&self, assignment: &[Value]) -> bool {
        self.native.admits(assignment)
    }

    #[implements("FR-255-AC-47")]
    #[implements("FSpec-FR-483-AC-4")]
    fn evaluate_with_case_budget(
        &self,
        assignment: &[Value],
        exec: &mut EvalContext<'_>,
        function_case_limit: u64,
    ) -> Result<(ValueCheckVerdict, u64), InternalFault> {
        self.native
            .evaluate_with_case_budget(assignment, exec, function_case_limit)
    }

    #[implements("FSpec-FR-483-AC-3")]
    fn replay_with_case_budget(
        &self,
        assignment: &[Value],
        expected: &Violation,
        exec: &mut EvalContext<'_>,
        function_case_limit: u64,
    ) -> Result<Replay<ReproducedViolation>, InternalFault> {
        self.native
            .replay_with_case_budget(assignment, expected, exec, function_case_limit)
    }
}

/// The actual borrowed native selection held by a provider invocation.
struct NativeValueTargetRef<'s, 'p>(&'s ValueTarget<'p>);

impl ValueTargetService for NativeValueTargetRef<'_, '_> {
    type Evidence = ReproducedViolation;

    fn form(&self) -> ClaimForm {
        self.0.form()
    }

    fn parameter_domains(&self) -> impl Iterator<Item = &ParameterDomain> + '_ {
        self.0.parameters().iter().map(|p| p.domain())
    }

    #[implements("FSpec-FR-483-AC-3")]
    fn admits(&self, assignment: &[Value]) -> bool {
        self.0.admits(assignment)
    }

    #[implements("FR-255-AC-47")]
    #[implements("FSpec-FR-483-AC-4")]
    fn evaluate_with_case_budget(
        &self,
        assignment: &[Value],
        exec: &mut EvalContext<'_>,
        function_case_limit: u64,
    ) -> Result<(ValueCheckVerdict, u64), InternalFault> {
        self.0
            .evaluate_with_case_budget(assignment, exec, function_case_limit)
    }

    #[implements("FSpec-FR-483-AC-3")]
    fn replay_with_case_budget(
        &self,
        assignment: &[Value],
        expected: &Violation,
        exec: &mut EvalContext<'_>,
        function_case_limit: u64,
    ) -> Result<Replay<ReproducedViolation>, InternalFault> {
        self.0
            .replay_with_case_budget(assignment, expected, exec, function_case_limit)
    }
}

#[implements("FR-1065-AC-10")]
pub(crate) fn check_proved_value_target(
    target: &ValueTarget<'_>,
    budget: std::num::NonZeroU64,
    demand_boundaries: &[Option<&filament_exact::Integer>],
    exec: &mut EvalContext<'_>,
) -> Result<ValueOutcome, ValueRefusal> {
    fsl_engine_arms::value_check::check_proved_value_target(
        &NativeValueTargetRef(target),
        budget,
        demand_boundaries,
        exec,
    )
}

/// Confirm a provider's candidate using its retained native selection.
///
/// # Errors
/// Preserves the native producer's unsupported and invariant-fault refusals.
#[doc(hidden)]
#[implements("FSpec-FR-483-AC-3")]
pub fn confirm_reported(
    target: &ValueTarget<'_>,
    reported: &[Value],
    exec: &mut EvalContext<'_>,
    budget: u64,
) -> Result<(ValueOutcome, u64), ValueRefusal> {
    fsl_engine_arms::value_check::confirm_reported(
        &NativeValueTargetRef(target),
        reported,
        exec,
        budget,
    )
}

/// Run the genuine native producer for an existing borrowed test-provider target.
///
/// # Errors
/// Preserves the native domain, evaluation and budget refusal.
#[cfg(feature = "test-support")]
#[implements("FSpec-FR-483-AC-3")]
pub fn check_value_target(
    target: &ValueTarget<'_>,
    budget: std::num::NonZeroU64,
    exec: &mut EvalContext<'_>,
) -> Result<ValueOutcome, ValueRefusal> {
    fsl_engine_arms::value_check::check_value_target(&NativeValueTargetRef(target), budget, exec)
}
