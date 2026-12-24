// SPDX-License-Identifier: AGPL-3.0-or-later
//! Required caller operations over the producer's borrowed search inputs.

use crate::plan_search::{
    Direction, MonitorStep, ObjectiveEvaluation, ObjectiveKind, PlanScenario, PlanStopCause,
    StepTotal,
};
use filament_exact::{ObjectReference, Rational, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::{Letter, TimedClaim};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    Action, Draw, ModelSimState, ModelSystem, PlanRegionFailure, ScheduledIdentity,
    SharedClauseOutcome, TimedSystem,
};
use fsl_replay_base::plan_certificate_transport::CertificateStep;
use ix_trace_rs::implements;

/// Borrow a prefix without choosing its caller's step representation.
#[derive(Debug)]
pub struct PlanPrefix<'p, S> {
    /// Initial state followed by post-states.
    pub states: &'p [ModelSimState],
    /// Original steps in plan order.
    pub steps: &'p [S],
    /// Exact weighted outcomes for each adversarial scenario.
    pub scenarios: &'p [PlanScenario],
    /// Goal probability, when computed by the caller.
    pub probability: Option<&'p Rational>,
}

impl<S> Copy for PlanPrefix<'_, S> {}
impl<S> Clone for PlanPrefix<'_, S> {
    fn clone(&self) -> Self {
        *self
    }
}

/// Required operations at the producer's existing evaluation points.
pub trait PlanOperations<R> {
    /// Original step retained in prefixes and certificates.
    type Step: std::fmt::Debug;
    /// Original stopped rule evaluation.
    type Stop: std::fmt::Debug + From<fsl_eval::automaton::PolicyStateError>;
    /// Validated original semantic-incomplete conjunction handle.
    type Retained: std::fmt::Debug;
    /// Canonical operation and argument order.
    type StepKey;
    /// Make a route-bounded owned copy of one already admitted step.
    ///
    /// # Errors
    /// The caller's stop when the copy cannot fit its route bounds or storage.
    fn copy_step(&self, ctx: &EvalContext<'_>, step: &Self::Step)
        -> Result<Self::Step, Self::Stop>;
    /// Read the objective direction.
    fn direction(&self, rules: &R) -> Direction;
    /// Read the admitted objective classification.
    fn objective_kind(&self, rules: &R) -> ObjectiveKind;
    /// Whether equal nodes may merge prefixes.
    fn merges_prefixes(&self, rules: &R) -> bool;
    /// Order an original step.
    fn step_key(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        step: &Self::Step,
    ) -> Result<Self::StepKey, Self::Stop>;
    /// Compare two canonical step keys under the route's exact-value bounds.
    fn compare_step_keys(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        left: &Self::StepKey,
        right: &Self::StepKey,
    ) -> Result<std::cmp::Ordering, Self::Stop>;
    /// Make a bounded copy of a canonical step key retained by the search.
    fn copy_step_key(
        &self,
        rules: &R,
        ctx: &EvalContext<'_>,
        key: &Self::StepKey,
    ) -> Result<Self::StepKey, Self::Stop>;
    /// Attach caller-specific data after expansion.
    fn prepare_step(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
        step: &Self::Step,
        post: &ModelSimState,
    ) -> Result<Option<Self::Step>, Self::Stop>;
    /// Validate the recorded delay against the original invocation and post-state.
    /// Integrations with one possible delay retain their default preparation.
    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
    fn prepare_replayed_step(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
        step: &Self::Step,
        post: &ModelSimState,
        recorded: &Self::Step,
    ) -> Result<Option<Self::Step>, Self::Stop> {
        let prepared = self.prepare_step(rules, ctx, prefix, step, post)?;
        Ok(prepared.filter(|step| self.delay(step) == self.delay(recorded)))
    }
    /// Read the already admitted dense native time source.
    fn dense_timed_system<'s>(&self, _rules: &'s R) -> Option<&'s TimedSystem<'s, 's>> {
        None
    }
    /// Exact comparisons that separate the goal's continuous truth cells.
    fn timed_goal_bounds(
        &self,
        _rules: &mut R,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(bool, Rational)>, Self::Stop> {
        Ok(Vec::new())
    }
    /// The original policy endpoints included in the producer's dense scale.
    fn dense_policy_bounds<'s>(&self, _rules: &'s R) -> impl Iterator<Item = &'s Rational> {
        std::iter::empty()
    }
    /// Whether this policy is decided over the dense idle product.
    fn is_dense_policy(&self, _rules: &R, _policy: usize) -> bool {
        false
    }
    /// Number of original ordered instances for the dense policy.
    fn dense_policy_instances(
        &self,
        _rules: &mut R,
        _ctx: &mut EvalContext<'_>,
        _policy: usize,
    ) -> Result<usize, Self::Stop> {
        Err(fsl_eval::automaton::PolicyStateError::Invalid.into())
    }
    /// Read the dense producer negation and original letters for one instance.
    fn dense_policy_words<'r>(
        &self,
        _rules: &'r mut R,
        _ctx: &mut EvalContext<'_>,
        _instance: (usize, usize),
        _history: &[&ModelSimState],
        _state_limit: u64,
        _prefix: bool,
    ) -> Result<(&'r mut TimedClaim, Vec<Vec<Letter>>), Self::Stop> {
        Err(fsl_eval::automaton::PolicyStateError::Invalid.into())
    }
    /// Read the original native receiver and argument values of a step.
    fn native_values<'s>(
        &self,
        _step: &'s Self::Step,
    ) -> Option<(&'s ObjectReference, &'s [Value])> {
        None
    }
    /// Attach a solver's exact dense delay under the original plan request.
    fn with_delay(
        &self,
        ctx: &EvalContext<'_>,
        step: &Self::Step,
        delay: Rational,
    ) -> Result<Self::Step, Self::Stop> {
        Ok(self.set_delay(self.copy_step(ctx, step)?, delay))
    }
    /// Attach a delay to an owned copy. Integrations without a delay retain
    /// the original step by default.
    fn set_delay(&self, step: Self::Step, _delay: Rational) -> Self::Step {
        step
    }
    /// Whether the original objective minimizes the dense elapsed time.
    fn minimizes_elapsed(&self, _rules: &R) -> bool {
        false
    }
    /// Read the original monotone objective at an independently derived
    /// elapsed endpoint. The reported plan still uses its attained delays.
    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-3")]
    fn objective_at_elapsed(
        &self,
        _rules: &mut R,
        ctx: &mut EvalContext<'_>,
        _plan: PlanPrefix<'_, Self::Step>,
        elapsed: &Rational,
    ) -> Result<Rational, Self::Stop> {
        Ok(fsl_eval::automaton::copy_policy_delay(elapsed, ctx)?)
    }
    /// Preserve a dense-region refusal in the caller's original stop union.
    fn timed_region_stop(
        &self,
        original: PlanRegionFailure,
        ctx: &EvalContext<'_>,
    ) -> PlanStopCause<Self::Stop, Self::Retained> {
        self.stop_cause(self.timed_read_stop(original), ctx)
    }
    /// Move the original native region stop into this owner's evaluator stop.
    fn timed_read_stop(&self, original: PlanRegionFailure) -> Self::Stop;
    /// Read an exact objective bound and its attainment.
    fn objective_bound(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<Option<(Rational, bool)>, Self::Stop>;
    /// Original operation order for the gated cursor.
    fn native_operations(
        &self,
        rules: &R,
    ) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>>;
    /// Timed guards deferred to the native relation.
    fn native_timed_guards(
        &self,
        rules: &R,
    ) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String, String)]>>;
    /// Whether random arguments are drawn from the model.
    fn probabilistic(&self, rules: &R) -> bool;
    /// Selected policy count in request order.
    fn policy_count(&self, rules: &R) -> usize;
    /// Check empty instances before exploration.
    fn has_empty_policy_instance(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, Self::Stop>;
    /// Fund the policy vector before retaining monitors.
    fn policy_states(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Vec<u8>>, Self::Stop>;
    /// Fund an independent monitor copy on the original ledger.
    fn copy_policy_states(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        monitors: &[Vec<u8>],
    ) -> Result<Vec<Vec<u8>>, Self::Stop>;
    /// Compare monitor bytes through their ledger.
    fn compare_policy_states(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        left: &[Vec<u8>],
        right: &[Vec<u8>],
    ) -> Result<std::cmp::Ordering, Self::Stop>;
    /// Fund an index in a model-key bucket.
    fn push_policy_index(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        bucket: &mut Vec<usize>,
        node: usize,
    ) -> Result<(), Self::Stop>;
    /// Read initial policy monitors.
    fn policy_start(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        policy: usize,
        state: &ModelSimState,
    ) -> Result<MonitorStep, Self::Stop>;
    /// Advance policy monitors.
    fn policy_advance(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        policy: usize,
        monitor: &[u8],
        step: &Self::Step,
        state: &ModelSimState,
    ) -> Result<MonitorStep, Self::Stop>;
    /// Read terminal-stutter acceptance.
    fn policy_accepts(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        policy: usize,
        monitor: &[u8],
        prefix: PlanPrefix<'_, Self::Step>,
        last: &ModelSimState,
    ) -> Result<bool, Self::Stop>;
    /// Evaluate the goal over the original prefix.
    fn goal(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<bool, Self::Stop>;
    /// Read a typed step cost on the original session.
    fn step_cost_typed(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
        index: usize,
    ) -> Result<Option<StepTotal>, Self::Stop>;
    /// Extend the typed sum after its sign check.
    fn extend_step_sum(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
        total: &StepTotal,
        cost: &StepTotal,
    ) -> Result<Option<StepTotal>, Self::Stop>;
    /// Add exact objective projections under the request bounds.
    fn add_objective_values(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        left: &Rational,
        right: &Rational,
    ) -> Result<Option<Rational>, Self::Stop>;
    /// Evaluate the once-only constant offset.
    fn objective_offset(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<Option<Rational>, Self::Stop>;
    /// Complete the objective from accumulated costs.
    fn step_sum_objective(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
        total: &Rational,
    ) -> Result<Option<Rational>, Self::Stop>;
    /// Evaluate a general objective.
    fn objective(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<Option<Rational>, Self::Stop>;
    /// Preserve undefined and NaN distinctions.
    fn objective_evaluation(
        &self,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<ObjectiveEvaluation, Self::Stop>;
    /// Called before a reported plan is replayed: the replay runs under its
    /// own allowance.
    fn begin_replay(&self, rules: &mut R);
    /// Wrap an ordinary native invocation under the route's live context.
    fn wrap_transition(
        &self,
        invocation: ModelTransition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self::Step, Self::Stop>;
    /// Retain a completed invocation on the original session.
    fn retain_native_step(
        &self,
        invocation: ModelTransition,
        ordinal: Option<u64>,
        receiver: &ObjectReference,
        arguments: &[Value],
        system: &ModelSystem<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self::Step, Self::Stop>;
    /// Retain a representative draw and scheduled identity.
    fn retain_action_step(
        &self,
        action: &Action,
        draw: &Draw,
        system: &ModelSystem<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self::Step, Self::Stop>;
    /// Borrow the original invocation.
    fn invocation<'s>(&self, step: &'s Self::Step) -> &'s ModelTransition;
    /// Read the canonical outcome ordinal.
    fn outcome_ordinal(&self, step: &Self::Step) -> Option<u64>;
    /// Compare original steps without exposing their representation.
    fn same_step(&self, left: &Self::Step, right: &Self::Step) -> bool;
    /// Borrow the exact delay.
    fn delay<'s>(&self, step: &'s Self::Step) -> &'s Rational;
    /// Borrow the original scheduled identity.
    fn scheduled_identity<'s>(&self, step: &'s Self::Step) -> Option<&'s ScheduledIdentity>;
    /// Move an original step into neutral certificate data.
    fn certificate_step(&self, step: Self::Step) -> CertificateStep;
    /// Construct the original named accounting stop.
    fn accounting_stop(&self, record: fsl_foundation::stop_record::StopRecord) -> Self::Stop;
    /// Construct the original retained rule stop.
    fn retained_rule_stop(&self, source: Self::Retained) -> Self::Stop;
    /// Validate the original semantic variant, returning others intact.
    fn retain_semantic_incomplete(
        &self,
        source: SharedClauseOutcome,
    ) -> Result<Self::Retained, SharedClauseOutcome>;
    /// Translate the original rule stop into a producer outcome.
    fn stop_cause(
        &self,
        stop: Self::Stop,
        ctx: &EvalContext<'_>,
    ) -> PlanStopCause<Self::Stop, Self::Retained>;
}
