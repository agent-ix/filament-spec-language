// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5's probabilistic product (FR-196; ADR-028 §2, SP-2, SCH-2): the finite
//! Markov model on which a probabilistic claim is decided exactly.
//!
//! [`build_product`] explores a model subject from its initial states and
//! returns, for a claim under a workload, a DTMC over FR-187's weighted
//! steps, and for a claim `under every scheduler`, an MDP over FR-187's
//! actions and draws. Each state pairs a model state with the control the
//! claim needs: FR-126's deterministic monitor for a bounded event, and an
//! accumulator for a bounded measure ([`MonitorState`], [`Accumulator`]); an
//! unbounded reachability, expected-reward or long-run form has neither, and
//! its predicates label the model states instead. Every edge keeps its
//! action, its draw and its exact probability.
//!
//! A draw with several post-states leads, over every scheduler, to an
//! intermediate state keyed by the source state, the action and the drawn
//! vector, whose edges are the post-states, each with probability 1 (SCH-2).
//! Neither the monitor nor the accumulator advances on it.
//!
//! The first state whose predicates evaluate undefined ends the build with the
//! path that reaches it ([`ProbBuild::Undefined`], ADR-028 XV-8).
//!
//! This is the untimed product. A timed subject's digital product (FR-204)
//! and its independent timed ProductKey encoding (FR-196 "Canonical
//! probability product key") are built here. The checker re-derives keys
//! independently from the checked claim.

#[doc(hidden)]
pub mod item;
pub use item::{Fail, ItemBounds, ItemExec, Rewards, Sid, Values, Q};
mod build;
mod class_rows;
pub use class_rows::target as race_class_target;
mod digital;
pub use fsl_engine_kernel::exact_probabilistic::{digital_grid, model_constraints};
mod not_markov;

/// Derive the timed context and scaled horizon for a finite timed measure.
#[doc(hidden)]
pub fn timed_measure_objective(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    item: &ItemExec<'_>,
) -> Result<
    (
        fsl_replay_base::probability_certificate::document::vocabulary::TimedProbabilityObjective,
        u64,
    ),
    ProductRefusal,
> {
    digital::timed_measure_objective(system, claim, item)
}
mod fair;
pub mod fair_elapsed;
mod fair_interval;
mod finite_horizon;
pub mod manifest;
pub mod plan;
#[cfg(feature = "test-support")]
mod private_scenarios;
mod product_key;
#[cfg(feature = "test-support")]
pub use private_scenarios::assert_private_probability_scenario;
mod region;
pub mod reset_long_run;
mod residual;
mod reward_interval;
pub mod route;
mod rows;
mod store;
mod tail;
mod unbounded;
mod window;
mod witness;

pub use product_key::{digital_clock_valuation, digital_clock_valuation_with_context};

use ix_trace_rs::implements;

/// Activation roots already discovered by the exact on-each adapter: the timed
/// states to start from and the instance binding of the inner window.
#[doc(hidden)]
pub struct TimedRoots {
    #[doc(hidden)]
    pub states: Vec<fsl_eval::simulation::model::TimedState>,
    #[doc(hidden)]
    pub binding: (
        fsl_eval::model_subject::ModelInstance,
        filament_exact::ObjectReference,
    ),
}

/// Original resource limits and the item's execution for exact probability
/// work; the item carries the cancellation token, bounds and storage.
pub struct ExactProbabilityControls<'limits, 'item> {
    /// The caller's original resource limits.
    pub limits: &'limits ExactProbLimits,
    /// The item-wide bounded execution.
    pub item: &'item ItemExec<'item>,
}

/// Build a digital timed product from activation roots already discovered by
/// the exact on-each adapter. This deliberately takes the admitted system and
/// timed view so the activation-prefix traversal and each inner window product
/// share the same package admission and model expansion.
#[doc(hidden)]
pub fn build_digital_from_timed_roots<N: route::ProbabilityOperations>(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    timed: fsl_eval::simulation::model::TimedSystem<'_, '_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    controls: ExactProbabilityControls<'_, '_>,
    decided: Option<bool>,
    roots: TimedRoots,
    operations: N,
) -> Result<ProbBuild, ProductRefusal> {
    digital::build_with_starts(
        system,
        timed,
        claim,
        controls,
        decided,
        digital::StartSeed {
            states: Some(roots.states),
            binding: Some(roots.binding),
            activation_frontier: false,
        },
        operations,
    )
}

/// Explore a workload product only until each on-each activation, retaining
/// the exact timed state and product key of every first activation root.
#[doc(hidden)]
pub fn build_activation_frontier<N: route::ProbabilityOperations>(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    timed: fsl_eval::simulation::model::TimedSystem<'_, '_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    controls: ExactProbabilityControls<'_, '_>,
    starts: Vec<fsl_eval::simulation::model::TimedState>,
    binding: (ModelInstance, filament_exact::ObjectReference),
    operations: N,
) -> Result<ProbBuild, ProductRefusal> {
    digital::build_with_starts(
        system,
        timed,
        claim,
        controls,
        Some(false),
        digital::StartSeed {
            states: Some(starts),
            binding: Some(binding),
            activation_frontier: true,
        },
        operations,
    )
}

/// Actual product-construction events on the current test thread.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ProductConstructionCounts {
    /// Top-level product construction attempts.
    pub graph_builds: usize,
    /// SCC partition passes used to prepare exact probability evidence.
    pub partitions: usize,
    /// Top-level exact product solves.
    pub solves: usize,
    /// Successor relation construction calls.
    pub relations: usize,
    /// Full targets materialized after state admission (including roots).
    pub targets: usize,
    /// Planned edges retained after transition admission.
    pub edges: usize,
    /// FR-202 best-first path-set searches started.
    pub path_searches: usize,
}

#[cfg(feature = "test-support")]
thread_local! {
    static PRODUCT_CONSTRUCTION: std::cell::Cell<ProductConstructionCounts> =
        std::cell::Cell::new(ProductConstructionCounts::default());
}

/// Reset this thread's construction observer before exercising a real builder.
#[cfg(feature = "test-support")]
pub fn reset_product_construction_counts() {
    PRODUCT_CONSTRUCTION.set(ProductConstructionCounts::default());
}

/// Read this thread's actual construction events.
#[cfg(feature = "test-support")]
pub fn product_construction_counts() -> ProductConstructionCounts {
    PRODUCT_CONSTRUCTION.get()
}

#[cfg(feature = "test-support")]
pub fn observe_graph_build() {
    PRODUCT_CONSTRUCTION.with(|counts| {
        let mut next = counts.get();
        next.graph_builds += 1;
        counts.set(next);
    });
}

#[cfg(feature = "test-support")]
pub fn observe_partition() {
    PRODUCT_CONSTRUCTION.with(|counts| {
        let mut next = counts.get();
        next.partitions += 1;
        counts.set(next);
    });
}

#[cfg(feature = "test-support")]
pub fn observe_solve() {
    PRODUCT_CONSTRUCTION.with(|counts| {
        let mut next = counts.get();
        next.solves += 1;
        counts.set(next);
    });
}

pub(crate) fn observe_relation_construction() {
    #[cfg(feature = "test-support")]
    PRODUCT_CONSTRUCTION.with(|counts| {
        let mut next = counts.get();
        next.relations += 1;
        counts.set(next);
    });
}

pub(crate) fn observe_target_construction() {
    #[cfg(feature = "test-support")]
    PRODUCT_CONSTRUCTION.with(|counts| {
        let mut next = counts.get();
        next.targets += 1;
        counts.set(next);
    });
}

pub(crate) fn observe_edge_construction() {
    #[cfg(feature = "test-support")]
    PRODUCT_CONSTRUCTION.with(|counts| {
        let mut next = counts.get();
        next.edges += 1;
        counts.set(next);
    });
}

pub(crate) fn observe_path_search() {
    #[cfg(feature = "test-support")]
    PRODUCT_CONSTRUCTION.with(|counts| {
        let mut next = counts.get();
        next.path_searches += 1;
        counts.set(next);
    });
}

/// The route conditions EN-5 reads from `claim` over `timed` for ADR-038's
/// admission table: the one reading the route choice uses, exposed so a test
/// can tie a decline reason to its own claim. A visibility change only; no
/// behaviour differs from the route choice's own call.
///
/// # Errors
///
/// The original model expansion stop while reading the route conditions.
#[cfg(feature = "test-support")]
#[implements("FR-877-AC-7", "FR-877-AC-10", "FR-877-AC-15")]
pub fn route_conditions(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    timed: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    item: &ItemExec<'_>,
) -> Result<
    Option<fsl_eval::simulation::model::RouteConditions>,
    fsl_eval::simulation::ExpansionFailure,
> {
    route::conditions(system, timed, claim, item)
}

pub use build::build_product;
#[cfg(feature = "test-support")]
pub use build::probe_deep_window_keys;
#[cfg(not(feature = "test-support"))]
#[doc(hidden)]
pub use build::BudgetedProductError;
#[doc(hidden)]
pub use build::{
    admit_in_scope, automaton_refusal, build_retaining_monitor_in_scope,
    build_retaining_monitor_routed, build_retaining_monitor_with_budget_in_scope,
};
#[cfg(feature = "test-support")]
pub use build::{
    build_product_with_key_budget, build_product_with_region_route, BudgetedProductError,
};
#[doc(hidden)]
pub use digital::elapsed_region;
#[doc(hidden)]
pub use digital::symbolic_elapsed_claim;
#[cfg(feature = "test-support")]
pub use digital::WindowKeyProbe;
#[doc(hidden)]
pub use digital::ELAPSED_REWARD;
#[doc(hidden)]
pub use digital::{is_window_claim, is_window_mean, is_window_quantile};
#[doc(hidden)]
pub use fair::bottom_components;
pub use fair::{
    decide_fair_bounded_event, decide_fair_expected_reward, decide_fair_long_run_mdp,
    decide_fair_reachability, deterministic_policy_is_fair, induced_fair_randomized_chain,
    maximal_fair_end_components, ActionChoice, FairBoundedResult, FairEndComponent,
    FairExpectedRewardResult, FairLongRunResult, FairProductError, FairRandomizedWitness,
    FairUnboundedResult, SchedulerChoice,
};
pub use fair_interval::decide_fair_reachability_threshold;
#[doc(hidden)]
pub use finite_horizon::round as round_probability;
pub use finite_horizon::ResetProcess;
pub use finite_horizon::{
    backward_induction, decide_bounded_event, Dyadic, FhError, FhObjective, FhResult,
};
#[doc(hidden)]
pub use finite_horizon::{
    build_reset_process, decide_measure_exact, decide_reset_process, decide_terminal_values,
    select_tight_measure_activation,
};
pub use finite_horizon::{decide_bounded_event_observing_sparse_work, stationary_bounded_roots};

/// Build FR-196's activated reset process for focused integration tests.
#[cfg(feature = "test-support")]
pub fn build_reset_process_for_test(
    prefix: &ProbProduct,
    active: &[(ProbStateId, Q)],
    item: &ItemExec<'_>,
) -> Result<Option<ResetProcess>, FhError> {
    build_reset_process(prefix, active, item)
}

/// Optimize an FR-196 reset process for focused integration tests.
#[cfg(feature = "test-support")]
pub fn decide_reset_process_for_test(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<(Vec<Q>, Vec<Option<usize>>), UnboundedError> {
    decide_reset_process(product, terminal, objective, limits, item)
}
pub use fsl_replay_base::product_action::{ClassDelta, FreeDelay, FreeDelayRow};
pub use reward_interval::{decide_expected_reward_threshold, ExpectedRewardOutcome};
#[doc(hidden)]
pub use route::{every_delay_free, every_delay_given};
pub use rows::free_delays_choice;
#[cfg(feature = "test-support")]
pub use unbounded::solving_exact_equations;
#[doc(hidden)]
pub use unbounded::same_action;
pub use unbounded::{
    avoiding_policy, decide_always, decide_expected_reward, decide_long_run_mdp,
    decide_long_run_workload, decide_reachability, decide_reachability_threshold, decide_until,
    decide_until_threshold, ComponentValue, ExtRational, GainBias, LongRunResult, UnboundedError,
    UnboundedObjective, UnboundedOutcome, UnboundedResult, ZeroWeightResult,
};
#[doc(hidden)]
pub use unbounded::{
    decide_delay_long_run_mdp, decide_general_delay_long_run_mdp, decide_proper_terminal, Graph,
};
pub use witness::{
    action_steps, entry_choice, induced_chain, policy_action, produce_witness, witness_scheduler,
    EntryChoice, ProducedPath, ProducedStep, ProducedWitness, WitnessError, WitnessScope,
};
#[doc(hidden)]
pub use witness::{choices_at, ProducedRandomizedWitness};
#[doc(hidden)]
pub use witness::{produce_partial_rejecting_witness, PartialRejectingWitnessInput};
#[doc(hidden)]
pub use witness::{produce_quantile_witness, produce_randomized_witness, produce_witness_stopping};

#[doc(hidden)]
pub fn timed_region_route(
    timed: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
) -> bool {
    digital::region_route(timed, claim)
}

/// Whether any finite value passes `max_rational_bits`: its reduced
/// numerator or denominator is longer than the budget (ADR-028 LM-1). The
/// unbounded and fair routes keep `ExactValue` exactly when this is false.
#[implements("FR-198-AC-7", "FR-1041-AC-1")]
#[doc(hidden)]
pub fn exceeds_rational_budget(values: &[ExtRational], max_rational_bits: u64) -> bool {
    values.iter().any(|value| match value {
        ExtRational::Finite(value) => value.max_part_bits() > max_rational_bits,
        ExtRational::PlusInfinity => false,
    })
}

#[implements("FR-877-AC-6")]
#[doc(hidden)]
pub fn timed_certificate_scale(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    timed: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    region: bool,
    item: &ItemExec<'_>,
) -> Result<u64, ProductRefusal> {
    digital::certificate_scale(system, timed, claim, region, item)
}

/// Whether the claim is read by FR-196's window monitor, so that its timed
/// document states the `bounded-window` form (FR-920).
#[doc(hidden)]
pub fn timed_window_form(claim: fsl_semantics::source::ClaimRef<'_>) -> bool {
    digital::bounded_window_form(claim)
}

#[doc(hidden)]
pub use residual::ConcreteRun as WindowRun;

/// The window monitor's run at the initial key `member` of a window-form
/// claim (its model clocks of fraction classes `model_classes`); `None` for
/// any other claim or a member out of normal form.
#[doc(hidden)]
pub fn window_run(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    timed: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    member: &serde_json::Value,
    model_classes: &[u32],
    item: &ItemExec<'_>,
) -> Result<Option<WindowRun>, ProductRefusal> {
    let Some(formula) = digital::residual_formula(system, timed, claim, item)? else {
        return Ok(None);
    };
    Ok(WindowRun::start(formula, member, model_classes, item)?)
}

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{CancelCause, Rational, StorageBox};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::automaton::AutomatonError;
use fsl_eval::model_subject::{ModelInstance, ModelSubject};
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_eval::simulation::model::{NotMarkov, UndecidedSuccessor};
use fsl_eval::simulation::StateKey;
use fsl_eval::simulation::{ExpansionFailure, NotSimulated};
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::Span;
pub use fsl_replay_base::limits::model_check_limits::ExactProbLimits;
use fsl_replay_base::product_action::ProbabilityProductKey;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_semantics::model::observation::AdmissionFailure;
use std::cmp::Ordering;

/// A state handle in one product, assigned in discovery order.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ProbStateId(usize);

impl ProbStateId {
    /// Zero-based discovery index; meaningful only within its product.
    pub const fn index(self) -> usize {
        self.0
    }
}

/// Whether the product is a Markov chain or a Markov decision process.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProductKind {
    /// A claim under a workload: FR-187's weighted steps.
    Dtmc,
    /// A claim `under every scheduler`: FR-187's actions and draws.
    Mdp,
}

pub use fsl_eval::probabilistic::{
    Accumulator, Amount, DeadlineKind, DeadlinePhase, FormulaState, MeasurePhase, MonitorState,
    MonitorVerdict,
};

/// A draw with several post-states, awaiting its resolution (SCH-2): the
/// scheduled identity and the drawn vector.
#[derive(Clone, Debug)]
pub struct Pending {
    /// The scheduled identity.
    pub identity: Sid,
    /// The drawn random values, in declared order; empty for an operation
    /// with no random parameter.
    pub random: Values,
    /// The transition's canonical bytes, which identify the pair.
    identity_bytes: Vec<u8>,
}

impl PartialEq for Pending {
    fn eq(&self, other: &Self) -> bool {
        self.identity_bytes == other.identity_bytes
    }
}

impl Eq for Pending {}

impl PartialOrd for Pending {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Pending {
    fn cmp(&self, other: &Self) -> Ordering {
        self.identity_bytes.cmp(&other.identity_bytes)
    }
}

/// A product state's identity: the complete model state, the control the
/// claim adds to it and the draw it awaits, with the `over` binding the
/// claim's predicates were read for.
///
/// The binding is part of the key because the monitor's letters depend on
/// it: the same model state and control under two bindings have different
/// futures. The canonical byte encoding of FR-196's `probabilityProductKey`
/// is the checker's, not built here.
#[derive(Clone, Debug)]
pub struct ProbKey {
    /// The `over` binding, when the claim has one.
    pub binding: Option<ModelInstance>,
    /// The `on each` object binding, when this state belongs to one.
    pub activation_binding: Option<ModelInstance>,
    /// FR-101's complete `filament.simulation.state-key/v1` bytes of the model
    /// state.
    pub model: Vec<u8>,
    /// The monitor or measure control; `None` for an unbounded form.
    pub monitor: Option<MonitorState>,
    /// The accumulated amounts; `None` for an event and for an unbounded
    /// form.
    pub accumulator: Option<Accumulator>,
    /// The draw awaiting resolution; `None` at a model-position state.
    pub pending: Option<Pending>,
    /// The independently checkable canonical timed key, when this is a timed
    /// digital or region product state.
    pub certificate_state: Option<ProbabilityProductKey>,
}

impl ProbKey {
    /// A stable complete identifier for a digital zero-delay cycle state.
    ///
    /// Every product-key member is encoded, including absent controls for
    /// unbounded digital forms. The model member is the full encoded model
    /// and clock state; no Rust `Debug` representation participates.
    #[implements("FR-125-AC-9", "FR-875-AC-11")]
    ///
    /// # Errors
    ///
    /// The value, storage or cancellation stop while spelling an amount.
    pub fn digital_cycle_identity(&self, item: &ItemExec<'_>) -> Result<String, Fail> {
        let mut identity = String::from("filament.probability-digital-cycle-state/v1;");
        match &self.binding {
            Some(binding) => {
                identity.push_str("binding=some;");
                cycle_identity_field(&mut identity, binding.key.as_bytes());
            }
            None => identity.push_str("binding=none;"),
        }
        if let Some(binding) = &self.activation_binding {
            identity.push_str("activation-binding=some;");
            cycle_identity_field(&mut identity, binding.key.as_bytes());
        }
        cycle_identity_field(&mut identity, &self.model);
        encode_cycle_monitor(&mut identity, self.monitor);
        encode_cycle_accumulator(&mut identity, self.accumulator.as_ref(), item)?;
        match &self.pending {
            Some(pending) => {
                identity.push_str("pending=some;");
                // Pending's ordering and equality are defined by these
                // canonical transition-key bytes.
                cycle_identity_field(&mut identity, &pending.identity_bytes);
            }
            None => identity.push_str("pending=none;"),
        }
        Ok(identity)
    }
}

fn encode_cycle_monitor(identity: &mut String, monitor: Option<MonitorState>) {
    match monitor {
        None => identity.push_str("monitor=none;"),
        Some(MonitorState::Formula(FormulaState::Running(state))) => {
            identity.push_str("monitor=formula-running;");
            cycle_identity_number(identity, state.index());
        }
        Some(MonitorState::Formula(FormulaState::Decided(verdict))) => {
            identity.push_str("monitor=formula-decided;");
            identity.push_str(match verdict {
                MonitorVerdict::Accept => "accept;",
                MonitorVerdict::Reject => "reject;",
            });
        }
        Some(MonitorState::Measure { remaining, phase }) => {
            identity.push_str("monitor=measure;");
            cycle_identity_number(identity, remaining);
            identity.push_str(match phase {
                MeasurePhase::Inactive => "inactive;",
                MeasurePhase::Active => "active;",
                MeasurePhase::Complete => "complete;",
                MeasurePhase::Censored => "censored;",
                MeasurePhase::Unactivated => "unactivated;",
            });
        }
        Some(MonitorState::Fraction { remaining }) => {
            identity.push_str("monitor=fraction;");
            cycle_identity_number(identity, remaining);
        }
        Some(MonitorState::Deadline { kind, phase }) => {
            identity.push_str("monitor=deadline;");
            identity.push_str(match kind {
                DeadlineKind::Eventually => "eventually;",
                DeadlineKind::Always => "always;",
                DeadlineKind::Until => "until;",
            });
            identity.push_str(match phase {
                DeadlinePhase::Pending => "pending;",
                DeadlinePhase::Accept => "accept;",
                DeadlinePhase::Reject => "reject;",
            });
        }
    }
}

fn encode_cycle_accumulator(
    identity: &mut String,
    accumulator: Option<&Accumulator>,
    item: &ItemExec<'_>,
) -> Result<(), Fail> {
    match accumulator {
        None => identity.push_str("accumulator=none;"),
        Some(Accumulator::Steps { activated, amount }) => {
            identity.push_str("accumulator=steps;");
            cycle_identity_bool(identity, *activated);
            encode_cycle_amount(identity, amount, item)?;
        }
        Some(Accumulator::Reward { activated, amount }) => {
            identity.push_str("accumulator=reward;");
            cycle_identity_bool(identity, *activated);
            encode_cycle_amount(identity, amount, item)?;
        }
        Some(Accumulator::CountFraction {
            true_count,
            position_count,
        }) => {
            identity.push_str("accumulator=count-fraction;");
            cycle_identity_number(identity, *true_count);
            cycle_identity_number(identity, *position_count);
        }
        Some(Accumulator::WeightedFraction {
            true_sum,
            total_sum,
        }) => {
            identity.push_str("accumulator=weighted-fraction;");
            cycle_identity_rational(identity, true_sum, item)?;
            cycle_identity_rational(identity, total_sum, item)?;
        }
    }
    Ok(())
}

fn encode_cycle_amount(
    identity: &mut String,
    amount: &Amount,
    item: &ItemExec<'_>,
) -> Result<(), Fail> {
    match amount {
        Amount::Exact(value) => {
            identity.push_str("exact;");
            cycle_identity_rational(identity, value, item)?;
        }
        Amount::AboveBound => identity.push_str("above-bound;"),
        Amount::Censored => identity.push_str("censored;"),
    }
    Ok(())
}

fn cycle_identity_rational(
    identity: &mut String,
    value: &Rational,
    item: &ItemExec<'_>,
) -> Result<(), Fail> {
    let numerator = item.integer_text(value.numerator())?;
    cycle_identity_field(identity, numerator.as_str().as_bytes());
    let denominator = item.integer_text(value.denominator())?;
    cycle_identity_field(identity, denominator.as_str().as_bytes());
    Ok(())
}

fn cycle_identity_bool(identity: &mut String, value: bool) {
    identity.push_str(if value { "true;" } else { "false;" });
}

fn cycle_identity_number(identity: &mut String, value: impl std::fmt::Display) {
    cycle_identity_field(identity, value.to_string().as_bytes());
}

/// Append a byte member as an unambiguous decimal-length-prefixed lowercase
/// hexadecimal string.
fn cycle_identity_field(identity: &mut String, bytes: &[u8]) {
    use std::fmt::Write as _;

    let _ = write!(identity, "{}:", bytes.len());
    for byte in bytes {
        let _ = write!(identity, "{byte:02x}");
    }
    identity.push(';');
}

/// A total order over accumulators for use as a map key. It is structural: two
/// rationals order by numerator, then denominator, which is consistent with
/// equality because rationals are held reduced. It is not the numeric order.
fn accumulator_order(left: Option<&Accumulator>, right: Option<&Accumulator>) -> Ordering {
    fn rank(accumulator: &Accumulator) -> u8 {
        match accumulator {
            Accumulator::Steps { .. } => 0,
            Accumulator::Reward { .. } => 1,
            Accumulator::CountFraction { .. } => 2,
            Accumulator::WeightedFraction { .. } => 3,
        }
    }
    fn rational_order(left: &Rational, right: &Rational) -> Ordering {
        left.numerator()
            .cmp(right.numerator())
            .then_with(|| left.denominator().cmp(right.denominator()))
    }
    fn amount_order(left: &Amount, right: &Amount) -> Ordering {
        match (left, right) {
            (Amount::Exact(left), Amount::Exact(right)) => rational_order(left, right),
            (Amount::Exact(_), _) => Ordering::Less,
            (_, Amount::Exact(_)) => Ordering::Greater,
            (Amount::AboveBound, Amount::AboveBound) | (Amount::Censored, Amount::Censored) => {
                Ordering::Equal
            }
            (Amount::AboveBound, Amount::Censored) => Ordering::Less,
            (Amount::Censored, Amount::AboveBound) => Ordering::Greater,
        }
    }
    match (left, right) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(left), Some(right)) => {
            rank(left)
                .cmp(&rank(right))
                .then_with(|| match (left, right) {
                    (
                        Accumulator::Steps {
                            activated: left_activated,
                            amount: left_amount,
                        },
                        Accumulator::Steps {
                            activated: right_activated,
                            amount: right_amount,
                        },
                    )
                    | (
                        Accumulator::Reward {
                            activated: left_activated,
                            amount: left_amount,
                        },
                        Accumulator::Reward {
                            activated: right_activated,
                            amount: right_amount,
                        },
                    ) => left_activated
                        .cmp(right_activated)
                        .then_with(|| amount_order(left_amount, right_amount)),
                    (
                        Accumulator::CountFraction {
                            true_count: left_true,
                            position_count: left_position,
                        },
                        Accumulator::CountFraction {
                            true_count: right_true,
                            position_count: right_position,
                        },
                    ) => left_true
                        .cmp(right_true)
                        .then_with(|| left_position.cmp(right_position)),
                    (
                        Accumulator::WeightedFraction {
                            true_sum: left_true,
                            total_sum: left_total,
                        },
                        Accumulator::WeightedFraction {
                            true_sum: right_true,
                            total_sum: right_total,
                        },
                    ) => rational_order(left_true, right_true)
                        .then_with(|| rational_order(left_total, right_total)),
                    _ => Ordering::Equal,
                })
        }
    }
}

impl PartialEq for ProbKey {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for ProbKey {}

impl std::hash::Hash for ProbKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        // Keep this in lockstep with `Ord::cmp` above. In particular, the
        // certificate key is independently derived and excluded from identity.
        hash_instance(&self.binding, state);
        hash_instance(&self.activation_binding, state);
        self.model.hash(state);
        hash_monitor(self.monitor, state);
        hash_accumulator(self.accumulator.as_ref(), state);
        self.pending
            .as_ref()
            .map(|pending| &pending.identity_bytes)
            .hash(state);
    }
}

fn hash_instance<H: std::hash::Hasher>(instance: &Option<ModelInstance>, state: &mut H) {
    use std::hash::Hash;
    match instance {
        None => 0_u8.hash(state),
        Some(instance) => {
            1_u8.hash(state);
            instance.population.hash(state);
            instance.key.hash(state);
        }
    }
}

fn hash_monitor<H: std::hash::Hasher>(monitor: Option<MonitorState>, state: &mut H) {
    use std::hash::Hash;
    match monitor {
        None => 0_u8.hash(state),
        Some(MonitorState::Formula(FormulaState::Running(id))) => {
            1_u8.hash(state);
            id.index().hash(state);
        }
        Some(MonitorState::Formula(FormulaState::Decided(verdict))) => {
            2_u8.hash(state);
            match verdict {
                MonitorVerdict::Accept => 0_u8.hash(state),
                MonitorVerdict::Reject => 1_u8.hash(state),
            }
        }
        Some(MonitorState::Measure { remaining, phase }) => {
            3_u8.hash(state);
            remaining.hash(state);
            match phase {
                MeasurePhase::Inactive => 0_u8.hash(state),
                MeasurePhase::Active => 1_u8.hash(state),
                MeasurePhase::Complete => 2_u8.hash(state),
                MeasurePhase::Censored => 3_u8.hash(state),
                MeasurePhase::Unactivated => 4_u8.hash(state),
            }
        }
        Some(MonitorState::Fraction { remaining }) => {
            4_u8.hash(state);
            remaining.hash(state);
        }
        Some(MonitorState::Deadline { kind, phase }) => {
            5_u8.hash(state);
            match kind {
                DeadlineKind::Eventually => 0_u8.hash(state),
                DeadlineKind::Always => 1_u8.hash(state),
                DeadlineKind::Until => 2_u8.hash(state),
            }
            match phase {
                DeadlinePhase::Pending => 0_u8.hash(state),
                DeadlinePhase::Accept => 1_u8.hash(state),
                DeadlinePhase::Reject => 2_u8.hash(state),
            }
        }
    }
}

fn hash_accumulator<H: std::hash::Hasher>(accumulator: Option<&Accumulator>, state: &mut H) {
    use std::hash::Hash;
    fn hash_rational<H: std::hash::Hasher>(value: &filament_exact::Rational, state: &mut H) {
        value.numerator().hash(state);
        value.denominator().hash(state);
    }
    fn hash_amount<H: std::hash::Hasher>(amount: &Amount, state: &mut H) {
        match amount {
            Amount::Exact(value) => {
                0_u8.hash(state);
                hash_rational(value, state);
            }
            Amount::AboveBound => 1_u8.hash(state),
            Amount::Censored => 2_u8.hash(state),
        }
    }
    match accumulator {
        None => 0_u8.hash(state),
        Some(Accumulator::Steps { activated, amount }) => {
            1_u8.hash(state);
            activated.hash(state);
            hash_amount(amount, state);
        }
        Some(Accumulator::Reward { activated, amount }) => {
            2_u8.hash(state);
            activated.hash(state);
            hash_amount(amount, state);
        }
        Some(Accumulator::CountFraction {
            true_count,
            position_count,
        }) => {
            3_u8.hash(state);
            true_count.hash(state);
            position_count.hash(state);
        }
        Some(Accumulator::WeightedFraction {
            true_sum,
            total_sum,
        }) => {
            4_u8.hash(state);
            hash_rational(true_sum, state);
            hash_rational(total_sum, state);
        }
    }
}

impl PartialOrd for ProbKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ProbKey {
    #[implements("FR-196-AC-6", "FR-196-AC-10", "FR-875-AC-11")]
    fn cmp(&self, other: &Self) -> Ordering {
        self.binding
            .cmp(&other.binding)
            .then_with(|| self.activation_binding.cmp(&other.activation_binding))
            .then_with(|| self.model.cmp(&other.model))
            .then_with(|| self.monitor.cmp(&other.monitor))
            .then_with(|| accumulator_order(self.accumulator.as_ref(), other.accumulator.as_ref()))
            .then_with(|| self.pending.cmp(&other.pending))
    }
}

#[cfg(test)]
mod prob_key_hash_tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::hash::{Hash, Hasher};

    fn hash(key: &ProbKey) -> u64 {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        key.hash(&mut hasher);
        hasher.finish()
    }

    fn key(
        model: Vec<u8>,
        monitor: Option<MonitorState>,
        accumulator: Option<Accumulator>,
        pending: Option<Pending>,
        certificate_state: Option<ProbabilityProductKey>,
    ) -> ProbKey {
        ProbKey {
            binding: None,
            activation_binding: None,
            model,
            monitor,
            accumulator,
            pending,
            certificate_state,
        }
    }

    #[test]
    #[trace("FR-196-AC-6")]
    fn custom_identity_hash_ignores_certificate_state_and_distinguishes_model() {
        let item = item::fixture::item();
        let rational = item.small(1, 2).expect("small rational");
        let retained = item
            .box_retained_rational(&rational)
            .expect("small rational retention");
        let accumulator = || {
            Some(Accumulator::WeightedFraction {
                true_sum: retained.clone(),
                total_sum: retained.clone(),
            })
        };
        let pending = || {
            Some(Pending {
                identity: item
                    .boxed(fsl_eval::simulation::model::ScheduledIdentity {
                        operation: "test-operation".to_owned(),
                        receiver: item::fixture::object_reference(&item, "1", "n"),
                        arguments: Vec::new(),
                    })
                    .expect("pending identity"),
                random: item.boxed(Vec::new()).expect("pending values"),
                identity_bytes: vec![4, 5, 6],
            })
        };
        let monitor = Some(MonitorState::Measure {
            remaining: 3,
            phase: MeasurePhase::Active,
        });
        let left = key(vec![1, 2], monitor, accumulator(), pending(), None);
        let same_identity = key(
            vec![1, 2],
            monitor,
            accumulator(),
            pending(),
            Some(ProbabilityProductKey::from_canonical_bytes(vec![9])),
        );
        assert_eq!(left, same_identity);
        assert_eq!(hash(&left), hash(&same_identity));

        let distinct = key(vec![1, 3], monitor, accumulator(), pending(), None);
        assert_ne!(left, distinct);
    }
}

/// What an MDP chooses at a state, or the one move of a DTMC state.
#[derive(Clone, Debug, PartialEq)]
pub enum ProductAction {
    /// The conditional reset process returns to its original initial root.
    /// It is never an operation or choice of the original timed source.
    Reset,
    /// A scheduled identity (FR-187): the operation, its receiver and its
    /// non-random arguments.
    Identity(Sid),
    /// The resolution of a draw with several post-states: the complete
    /// target key (SCH-2).
    PostState(Box<ProbKey>),
    /// The untimed terminal stutter step (ADR-018 SM-4).
    TerminalStutter,
    /// A timed product's ordinary running delay by one digital unit
    /// (FR-196 `UnitDelay`): no predicate letter.
    UnitDelay,
    /// A positive delay committing a quiescent running state to TS-5's idle
    /// tail (FR-196 `EnterIdleDelay`).
    EnterIdleDelay,
    /// A region product's quiescent state entering its decided tail-entry
    /// state (FR-196 `EnterIdleTail`).
    EnterIdleTail,
    /// A positive delay already in the idle tail (FR-196 `IdleDelay`).
    IdleDelay,
    /// The idle tail's clock-valued observation, which advances no clock
    /// (FR-196 `IdleObserve`).
    IdleObserve,
    /// Under a workload, at a state whose racing identities all have free
    /// delays, the scheduler's choice to let the workload resolve the identity
    /// after `delay` more digital units (ADR-028 TA-1, RU-6; FR-204).
    /// `identity` names the choice's first enabled identity; each edge's
    /// `action` names the identity taken.
    WorkloadResolve {
        /// The first identity the workload may resolve to.
        identity: Sid,
        /// The digital units of delay before the resolution.
        delay: u64,
    },
    /// Under a workload, at a state where given-delay and free-delay
    /// identities race together, the scheduler's free delays chosen after the
    /// given delays are drawn (FR-204, ADR-026 SD-3): one row per vector of
    /// the conditioned given-delay support, in ascending numeric order.
    ///
    /// The product builds row choices only: each edge of such a state carries
    /// a one-row body naming the row and the assignment it belongs to, and an
    /// action is one row choice per row (FR-196). The evaluators decide such a
    /// state by FR-204's row-factored operator, and
    /// [`free_delays_choice`] reads back the whole action a policy takes.
    FreeDelays(StorageBox<Vec<FreeDelayRow>>),
}

/// One product edge, with its exact probability.
#[derive(Clone, Debug)]
pub struct ProbEdge {
    /// The source state.
    pub from: ProbStateId,
    /// The choice the edge belongs to.
    pub choice: ProductAction,
    /// The edge's operation projection: the scheduled identity, none for a
    /// resolution or a stutter.
    pub action: Option<Sid>,
    /// The drawn random values, in declared order. Over every scheduler,
    /// draws of one action that reach the same post-state with the same
    /// rewards are one edge and carry none.
    pub draw: Option<Values>,
    /// The target state.
    pub to: ProbStateId,
    /// The probability: the step probability under a workload, the draw's
    /// (summed over draws merged into the edge) over every scheduler, and 1
    /// at a resolution.
    pub probability: Q,
    /// Exact elapsed time on this edge in the subject's declared time unit.
    /// Untimed edges carry zero.
    pub elapsed: Q,
    /// Every reward of the model for the step, in ascending name order. A
    /// resolution edge carries each reward at 0: the draw's rewards are on the
    /// edge that took the draw, once.
    pub rewards: Rewards,
}

/// A built product.
#[derive(Clone, Debug)]
pub struct ProbProduct {
    /// The states, in canonical discovery order.
    pub states: Vec<ProbKey>,
    /// Whether the product is a DTMC or an MDP.
    pub kind: ProductKind,
    /// The edges, grouped by source state in discovery order and within a
    /// source in FR-187's canonical order. A decided state has none.
    pub edges: Vec<ProbEdge>,
    /// Each initial state of the subject, per `over` binding, with the
    /// product state it starts at.
    pub initial: Vec<(u32, Option<ModelInstance>, ProbStateId)>,
    /// The states a bounded event's monitor decided, with the verdict. The
    /// control of a decided measure is in its key.
    pub decided: Vec<(ProbStateId, MonitorVerdict)>,
    /// For an unbounded form, per state, the truth of the claim's
    /// predicates at the state's model state, in claim order: `P`, `A` then
    /// `B` of a reachability claim, `B` of an expected reward, `P` of a
    /// long-run fraction. Empty for a bounded form.
    pub labels: Vec<Vec<bool>>,
    /// Resolved operation names used to match checked fairness constraints
    /// to the declaration-identity text carried by scheduled edges.
    pub fairness_operations: Vec<FairnessOperationIdentity>,
    /// Checked fairness set retained with this scheduler product.
    pub fairness: Vec<filament_semantic_value::fairness::FairnessConstraint>,
}

/// A first activating product state found by the exact timed prefix walk.
#[derive(Clone, Debug)]
pub struct TimedActivationRoot {
    /// The original initial-state index this activation is reachable from.
    pub initial: u32,
    /// The full digital timed state at activation.
    pub state: fsl_eval::simulation::model::TimedState,
    /// The complete certificate key at activation.
    pub key: ProbabilityProductKey,
    /// The activation state in the prefix product.
    pub id: ProbStateId,
}

/// A checked operation name and the exact transition identity text it denotes.
#[derive(Clone, Debug)]
pub struct FairnessOperationIdentity {
    /// The checked declaring type and operation name.
    pub operation: filament_semantic_value::fairness::FairnessOperation,
    /// The operation identity text carried by product edges.
    pub text: String,
}

impl ProbProduct {
    /// Every state's handle, in discovery order.
    pub fn ids(&self) -> impl Iterator<Item = ProbStateId> {
        (0..self.states.len()).map(ProbStateId)
    }

    /// The edges leaving `state`, in order.
    pub fn outgoing(&self, state: ProbStateId) -> &[ProbEdge] {
        let start = self.edges.partition_point(|edge| edge.from < state);
        let end = self.edges.partition_point(|edge| edge.from <= state);
        &self.edges[start..end]
    }
}

/// The predicate of a claim an undefined reading names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UndefinedRead {
    /// The tentative value of a completed weighted fraction.
    FractionValue,
    /// A `holds` atom of the claim's event.
    Atom(FormulaNodeId),
    /// A state predicate of the claim's measure or unbounded form.
    Predicate(PredicateRole),
    /// A contract conjunction of the model, a precondition guard included,
    /// that the state's expansion evaluated with no value (ADR-018 UE-6): the
    /// claim need not read the state for it to refute.
    Contract(Box<fsl_eval::simulation::model::UndefinedContract>),
}

/// Which predicate of a claim a state predicate is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PredicateRole {
    /// The `on each` activation guard.
    Activation,
    /// `A`: a measure's activation, or the left of an `until`.
    From,
    /// `B`: a measure's end, an `until`'s right, or an expected reward's
    /// target.
    Until,
    /// `P`: a fraction's, an `eventually`'s, an `always`'s or a long-run
    /// fraction's predicate.
    Target,
}

/// One model step of a path.
#[derive(Clone, Debug)]
#[implements("FR-196-AC-13", "FR-202-AC-25")]
pub struct PathStep {
    /// The original native scheduler decision that owns `choice`. Expanded
    /// automatic race hops have no decision source of their own.
    pub choice_source: Option<Box<ProbKey>>,
    /// The original timed product choice, including automatic and forced
    /// tied continuations. Untimed paths retain their existing projection.
    pub choice: Option<ProductAction>,
    /// The scheduled identity; none for a silent timed or terminal stutter step.
    pub action: Option<Sid>,
    /// The drawn random values; none for the terminal stutter step.
    pub draw: Option<Values>,
    /// The step's probability.
    pub probability: Q,
    /// Exact elapsed time in the subject's declared time unit, zero for an
    /// untimed step.
    pub elapsed: Q,
    /// The complete product key reached after this step and any scheduler
    /// resolution it requires.
    pub target: Box<ProbKey>,
    /// Over every scheduler, when the draw has several post-states: the
    /// complete product key the scheduler took at the intermediate state
    /// (SCH-2).
    pub resolved: Option<Box<ProbKey>>,
}

/// A path to a product state at which the claim reads an undefined value
/// (ADR-028 XV-8, ADR-018 UE-1): the refutation's evidence.
#[derive(Debug)]
pub struct UndefinedPath {
    /// The index of the initial state in the subject.
    pub initial: u32,
    /// The complete product key at the selected initial state.
    pub initial_key: Box<ProbKey>,
    /// The `over` binding for which the undefined read was evaluated.
    pub binding: Option<ModelInstance>,
    /// The model steps from the initial state, in order.
    pub steps: Vec<PathStep>,
    /// The product of the steps' probabilities.
    pub probability: Q,
    /// The trace position of the state: the number of steps.
    pub position: u64,
    /// The complete canonical key of the model state.
    pub state_key: StateKey,
    /// The complete product key at the undefined read, before its letter is
    /// read and the monitor or accumulator advances.
    pub key: Box<ProbKey>,
    /// The predicate that has no value.
    pub read: UndefinedRead,
    /// Why it has none.
    pub cause: UndefinedCause,
    /// The untimed builder's reservation for this path's owned payloads.
    _storage: Option<filament_exact::StorageLease>,
}

/// What a completed build found.
#[derive(Clone, Debug)]
pub enum ProbBuild {
    /// The product.
    Built(ProbProduct),
    /// A workload product stopped at every first activation state.
    ActivationFrontier {
        /// The prefix graph, with each activation terminal distinguished.
        product: ProbProduct,
        /// The reachable activation roots and their corresponding states.
        roots: Vec<TimedActivationRoot>,
    },
    /// The explored product prefix and its lower-completion for computation
    /// when `max_states` stopped admission.
    Partial {
        /// The product used to construct the partial certificate document.
        product: ProbProduct,
        /// A solver-only product that sends omitted successor mass to the
        /// objective's least continuation value.
        lower_product: ProbProduct,
        /// The untimed builder established that every positive draw in the
        /// prefix had one source successor.
        /// The completion hides the destinations of omitted draws, so this
        /// fact must be retained before those draws are redirected.
        unique_draw_successors: bool,
    },
    /// The first product state, in breadth-first order, at which the claim
    /// reads an undefined value.
    Undefined(std::sync::Arc<UndefinedPath>),
}

/// The budget or cancellation that ended a build.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProductStop {
    /// The original native construction failed physically.
    NativeConstruction(Box<fsl_eval::simulation::ExpansionFailure>),
    /// An EN-5 product budget (FR-203): `max_states`, `max_transitions` or
    /// `max_automaton_states`, named by its `ExactProb*` limit, with the
    /// value that was reached.
    Limit {
        /// The budget.
        limit: ModelCheckLimit,
        /// Its value.
        value: u64,
    },
    /// The item stopped at a count, a value or storage bound, its deadline or
    /// a cancellation. A stop is never a verdict.
    Record(Box<fsl_foundation::stop_record::StopRecord>),
    /// The request was cancelled.
    Cancelled(CancelCause),
}

/// Why a build produced no product and no refutation.
#[derive(Debug, thiserror::Error)]
pub enum ProductRefusal {
    /// The subject does not admit (FR-120).
    #[error("the subject does not admit: {0:?}")]
    Admission(Box<AdmissionFailure>),
    /// The `over` parameter's instances are not bounded (FR-125).
    #[error("the claim's instances are not bounded: {0:?}")]
    NotSimulated(Box<NotSimulated>),
    /// A state's expansion stopped (FR-120).
    #[error("expansion stopped: {0:?}")]
    Expansion(Box<ExpansionFailure>),
    /// A drawn vector has no post-state, or several under a workload
    /// (ADR-024 PM-3).
    #[error("not a Markov chain: {0:?}")]
    NotMarkov(Box<NotMarkov>),
    /// The original NotMarkov cause with its actual runtime's backend spelling.
    #[error("not a Markov chain: {0:?}")]
    NotMarkovOutput(Box<NotMarkov>, Box<fsl_replay_base::reference_codec::ReferenceOutput>),
    /// The original typed refusal while preparing backend reference evidence.
    #[error(transparent)]
    ReferenceOutput(Box<fsl_replay_base::reference_codec::ReferenceOutputError>),
    /// A native key operation stopped under the original document allowance.
    #[error(transparent)]
    Document(Box<fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError>),
    /// A contract conjunction was undecided at a state (FR-187). Boxed to
    /// keep `ProductRefusal`, and every `Result` carrying it, small.
    #[error("a successor is undecided: {0:?}")]
    UndecidedSuccessor(Box<UndecidedSuccessor>),
    /// A claim predicate's evaluation was refused with no value undefined.
    #[error("a predicate was refused: {0:?}")]
    PredicateRefused(Box<ClauseOutcome>),
    /// The predicate's original shared refusal or incomplete source.
    #[error("a predicate was refused: {0:?}")]
    PredicateShared(std::sync::Arc<ClauseOutcome>),
    /// The original build issue whose physical failure prevented settlement.
    #[error("the native product build failed: {0:?}")]
    BuildIssue(Box<fsl_replay_base::exact_probabilistic::ExactProbBuildIssue>),
    /// The claim's event does not translate to a monitor.
    #[error("the event has no monitor: {0}")]
    Translation(AutomatonError),
    /// FR-204 does not admit this timed probabilistic form shape.
    #[error("unsupported timed probabilistic form at {span:?}")]
    TimedFormShape {
        /// The source span of the unsupported form.
        span: Span,
        /// The selected claim's checked-package identity (FR-498), when the
        /// claim was checked in an assembled package.
        claim: Option<OccurrenceKey>,
        /// The member path of the unsupported part (FSL FR-498), when the
        /// claim has an identity.
        member: Option<fsl_semantics::check::ClaimMemberPath>,
    },
    /// A strict clock constraint has no digital reading (FR-204 "Admission",
    /// ADR-028 TA-2): the first one in source order.
    #[error("strict clock constraint at {span:?}")]
    StrictClockConstraint {
        /// The source span of the constraint.
        span: Span,
    },
    /// A delay distribution has no exact digital reading (FR-204
    /// "Admission", ADR-028 TA-1): the first such operation.
    #[error("delay distribution of `{operation}` has no exact digital reading")]
    DelayDistribution {
        /// The operation's identity text.
        operation: String,
    },
    /// A reachable cycle of discrete moves has no delay (FR-204, ADR-028
    /// TA-5): the product keys of its states.
    #[error("a reachable zero-delay cycle through {} states", states.len())]
    ZeroDelayCycle {
        /// The states of the cycle's strongly connected component.
        states: Vec<ProbKey>,
    },
    /// A digital timed state where a finite workload value depends on a
    /// scheduler-chosen free delay (FR-203-AC-17).
    #[error("not stochastic at a digital timed state")]
    NotStochastic {
        /// The canonical digital product key of the state (FR-203-AC-17).
        state: fsl_replay_base::product_action::ProbabilityProductKey,
        /// The typed transition whose scheduler-chosen delay affects the value.
        identity: Box<filament_semantic_value::model_transition::ModelTransition>,
    },
    /// A time-window fraction whose complete window weighs 0 in total, at a
    /// reachable state: it has no value (FSpec FR-407-AC-28) and the claim
    /// reads it undefined (FSpec FR-411 "Undefined evaluation"). The build
    /// turns this into [`ProbBuild::Undefined`] with the path to that state;
    /// it is never a settled refusal.
    #[error("a time-window fraction weighs 0 in total")]
    ZeroWeightWindow {
        /// The path to the state whose window has no value.
        path: std::sync::Arc<UndefinedPath>,
    },
    /// A workload state where FR-204's `WorkloadResolve` reading and ADR-026
    /// SD-1 and SD-3 give different verdicts (FR-204 "remaining scope").
    #[error("workload free delay race: {0:?}")]
    WorkloadFreeDelays(fsl_replay_base::probability_certificate::document::vocabulary::WorkloadFreeDelayRefusal),
    /// A budget or a cancellation ended the build.
    #[error("the build stopped: {0:?}")]
    Stopped(ProductStop),
    /// A broken internal invariant.
    #[error("internal fault: {0:?}")]
    Internal(InternalFault),
}

impl ProductRefusal {
    /// [`Self::NotSimulated`] of `refusal`.
    #[must_use]
    pub fn not_simulated(refusal: NotSimulated) -> Self {
        Self::NotSimulated(Box::new(refusal))
    }

    #[doc(hidden)]
    pub fn predicate_refused(outcome: ClauseOutcome) -> Self {
        Self::PredicateRefused(Box::new(outcome))
    }
}

/// A product request (FR-196 `ExactProbRequest`).
pub struct ProductRequest<'a> {
    /// The model subject (FR-125).
    pub subject: ModelSubject<'a>,
    /// The checked claim (FR-186, FR-195).
    pub claim: fsl_semantics::source::ClaimRef<'a>,
    /// EN-5's product and arithmetic limits (FR-203).
    pub limits: ExactProbLimits,
}

/// Builds a product fault for the exact-probabilistic analyzer.
pub(crate) fn product_fault(invariant: &'static str) -> ProductRefusal {
    ProductRefusal::Internal(filament_semantic_value::catalog::InternalFault::new(
        "exact-probabilistic",
        invariant,
    ))
}

impl ProductStop {
    /// [`Self::NativeConstruction`] of `failure`.
    #[must_use]
    pub fn native_construction(failure: fsl_eval::simulation::ExpansionFailure) -> Self {
        Self::NativeConstruction(Box::new(failure))
    }
}

impl ProductRefusal {
    /// [`Self::Admission`] of `failure`.
    #[must_use]
    pub fn admission(failure: AdmissionFailure) -> Self {
        Self::Admission(Box::new(failure))
    }

    /// [`Self::Expansion`] of `failure`.
    #[must_use]
    pub fn expansion(failure: ExpansionFailure) -> Self {
        Self::Expansion(Box::new(failure))
    }
}

impl From<item::Fail> for ProductRefusal {
    fn from(fail: item::Fail) -> Self {
        match fail {
            item::Fail::Stopped(record) => Self::Stopped(ProductStop::Record(record)),
            item::Fail::Kernel(_) => product_fault("exact-operation-is-defined"),
        }
    }
}
