// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126 Outputs (ADR-018 LA-3, LA-5): what an EN-1 run returns, which
//! FR-127's settlement map settles.

use crate::model_check::counterexample::TemporalCounterexample;
use crate::proof_result::proof_certificate::Component;
use crate::proof_result::proof_certificate::ProofCertificate;
use crate::proof_result::{InconclusiveCause, InstanceBound, MemoryBound, SymmetryBrokenCause};
use crate::result::terminal_data::IncompleteCause;
use crate::shared_wire::{state_key_text, StateLocus, TransitionIdentity};
use filament_checked::key::DeclarationKey;
use filament_checked::model::hyper::{CopyGroup, HyperForm};
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::TimedVacuity;
use fsl_eval::simulation::protocol::WeakAccessShape;
use fsl_eval::simulation::{StateKey, SubjectTransition, SymmetryClass};
use fsl_foundation::ReductionKind;
use fsl_foundation::{evidence::EvidenceMode, stop_record::StopRecord};
use ix_trace_rs::implements;
use serde::{ser::SerializeStruct, Serialize, Serializer};

/// One reduction a `ProofBasis::Reduced` proof applied (FR-160).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "kebab-case")]
pub enum AppliedReduction {
    /// Symmetry: the run's group, the keys the checked instance stands for,
    /// and the stabiliser it ran under.
    Symmetry {
        /// The run's group, class by class.
        groups: Vec<SymmetryClass>,
        /// Every key of the checked instance's orbit; empty for an item with
        /// no `over` binding.
        orbit: Vec<String>,
        /// The group the instance ran under.
        stabiliser: Vec<SymmetryClass>,
    },
    /// Partial-order reduction with the proviso it was run under.
    PartialOrder {
        /// The cycle proviso.
        proviso: Proviso,
    },
    /// FR-174 (ADR-023 CS-5): a hyper item run over the quotient by the
    /// swaps of its copies of one model, which the compiler found the clause
    /// to be symmetric under and no request selected.
    CopySwap {
        /// The classes of swappable trace variables, in quantifier order.
        classes: Vec<Vec<String>>,
    },
}

/// The cycle proviso of a partial-order reduction (ADR-021 POR-8).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Proviso {
    /// A state with an ample-set successor already discovered is fully
    /// expanded.
    BreadthFirstRevisit,
}

/// The counts of one run, whatever ended it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
#[implements("FR-126-AC-26")]
pub struct RunStats {
    /// Model initial states generated in this run (test-support attribution).
    #[cfg(feature = "test-support")]
    pub generated_model_initial_states: u64,
    /// Protocol initial states constructed in this run (test-support attribution).
    #[cfg(feature = "test-support")]
    pub constructed_protocol_initial_states: u64,
    /// Distinct product states created.
    pub product_states: u64,
    /// Product edges explored.
    pub product_edges: u64,
    /// The product edges among them that are a terminal state's stutter
    /// step, which takes no model transition.
    pub stutter_edges: u64,
    /// Distinct automaton states materialized.
    pub automaton_states: u64,
    /// The greatest depth of a created product state.
    pub depth: u64,
    /// The distinct model states whose expansion cut a store at the memory
    /// bound (ADR-025 MB-3); 0 for a subject with no memory bound.
    pub bound_limited: u64,
    /// The distinct model states where a send was cut by the per-channel
    /// `max_messages` bound (FR-225-AC-6).
    pub message_bound_limited: u64,
    /// The distinct model states left with an `activate` step unexpanded at
    /// `max_live_instances` (ADR-027 AE-4); 0 for a subject with no instance
    /// bound.
    pub instance_limited: u64,
}

/// Why a run decided nothing (ADR-018 V-6).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UndecidedCause {
    /// A contract conjunction was refused during an expansion, with no
    /// clause false and none undefined, so the successor relation is not
    /// exactly known.
    UndecidedSuccessor,
    /// The subject has no initial state (ADR-016 EX-10).
    NoInitialState,
    /// The item has zero instances (FR-125).
    NoInstance,
    /// ADR-023 HV-4: a hyper item's `match` block was refused or incomplete
    /// at a reachable joint step (FR-176).
    MatchUndetermined,
    /// ADR-023 HM-7: a hyper item's non-empty `μ_U` is matched by no fair
    /// tuple of universal behaviours (FR-176).
    VacuousMatch,
    /// FR-240 "Vacuity" on EN-1's digital-clock route (FR-243): under the
    /// clause's fairness the subject admits no fair time-divergent behaviour
    /// and reaches no quiescent state, so no proof settles.
    NoAdmittedBehaviour,
    /// ADR-027 AE-4: the run completed with no counterexample and at least
    /// one instance-limited state.
    InstanceBoundReached {
        /// The bound, by the request member that raises it, and its value.
        bound: InstanceBound,
        /// The instance-limited states.
        states: u64,
    },
}

/// Internal operations on [`UndecidedCause`] used by higher replay layers.
#[doc(hidden)]
pub trait UndecidedCauseExt: Sized {
    /// The V-6 cause the run's settlement states (FR-127, FR-182).
    fn inconclusive(self) -> InconclusiveCause;
}

impl UndecidedCauseExt for UndecidedCause {
    fn inconclusive(self) -> InconclusiveCause {
        match self {
            Self::UndecidedSuccessor => InconclusiveCause::UndecidedSuccessor,
            Self::NoInitialState => InconclusiveCause::NoInitialState,
            Self::NoInstance => InconclusiveCause::NoInstance,
            Self::MatchUndetermined => InconclusiveCause::MatchUndetermined,
            Self::VacuousMatch => InconclusiveCause::VacuousMatch,
            Self::NoAdmittedBehaviour => InconclusiveCause::NoAdmittedBehaviour,
            Self::InstanceBoundReached { bound, states } => {
                InconclusiveCause::InstanceBoundReached { bound, states }
            }
        }
    }
}

/// The timed outcome layer's classification as an EN-1 run states it.
impl From<TimedVacuity> for UndecidedCause {
    fn from(vacuity: TimedVacuity) -> Self {
        match vacuity {
            TimedVacuity::NoInitialState => Self::NoInitialState,
            TimedVacuity::NoInstance => Self::NoInstance,
            TimedVacuity::NoAdmittedBehaviour => Self::NoAdmittedBehaviour,
        }
    }
}

/// Why a run under reductions settles `inconclusive` (ADR-021 RV-2 to
/// RV-4, FR-160) or `unsupported` (RV-6).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReductionCause {
    /// A selected reduction's preservation-table row reads "no"; settled in
    /// the pre-check, with no state explored.
    NotPreserving {
        /// The first refused reduction.
        reduction: ReductionKind,
        /// The claim's property form.
        form: PropertyForm,
    },
    /// The initial states are not closed under a symmetry declaration's
    /// group; settled in the pre-check, with no state explored.
    SymmetryBroken {
        /// The declaration's population.
        population: DeclarationKey,
        /// Why.
        cause: SymmetryBrokenCause,
    },
    /// ADR-018 V-8: a selected reduction the system does not offer; settled
    /// `unsupported` in the pre-check, with no state explored.
    Unsupported {
        /// The first selected reduction not offered.
        reduction: ReductionKind,
    },
    /// The run completed with no counterexample and stored boundary states
    /// of its state constraint.
    ConstraintReached {
        /// The boundary states stored.
        boundary_states: u64,
    },
    /// A partial-order run completed to its search horizon with no
    /// counterexample (ADR-021 RV-5).
    Horizon {
        /// The search horizon.
        max_depth: u64,
    },
}

/// Why a run over a subject with a weak `parallel` settles by its memory
/// model (ADR-025 MV-1, MB-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MemoryCause {
    /// V-8: the pre-check found an access shape that is not one access, or
    /// a weak `parallel` whose join is not `all`; no state was explored.
    WeakAccessShape(Box<WeakAccessShape>),
    /// V-6: the run completed with no counterexample and at least one
    /// bound-limited state.
    BoundReached {
        /// The bound.
        bound: MemoryBound,
        /// The bound-limited states.
        states: u64,
    },
    /// FR-225: the per-channel protocol message bound cut a send before the
    /// channel's overflow policy could be explored (FR-636).
    ChannelBoundReached {
        /// The per-channel bound.
        bound: MemoryBound,
        /// The states where a send was cut.
        states: u64,
    },
}

/// One EN-1 run's outcome (FR-126 Outputs).
#[derive(Debug)]
pub enum ModelCheckOutcome<T: SubjectTransition = ModelTransition> {
    /// Every reachable product state was examined and none is bad (V-1),
    /// with a closure, component or SMT proof certificate that the core
    /// checks before the proof settles (ADR-018 PC-3, PC-6).
    Holds {
        /// The explored product states.
        certificate: ProofCertificate,
        /// The run's counts.
        stats: RunStats,
    },
    /// Every reachable product state was examined and none is bad, with
    /// evidence construction and independent checking disabled.
    HoldsUnchecked {
        /// The run's counts.
        stats: RunStats,
    },
    /// Every reachable product state of the reduced product was examined
    /// and none is bad (ADR-021 RV-1). With no reduction listed, only a
    /// state constraint was applied and the run reached no boundary state,
    /// or it is a refinement's liveness half (FR-143), which has no
    /// reduction. No core checker covers the reduced graph or the liveness
    /// half, so it carries no certificate.
    HoldsReduced {
        /// The applied reductions, in the order symmetry, partial-order.
        reductions: Vec<AppliedReduction>,
        /// The run's counts.
        stats: RunStats,
    },
    /// FR-126-AC-33: an inexact fingerprint search completed without finding
    /// decisive evidence. It carries neither a proof basis nor a certificate.
    FingerprintComplete {
        /// The selected fingerprint width, in bits.
        fingerprint_bits: u8,
        /// The exact 32-byte HMAC seed.
        fingerprint_seed: [u8; 32],
        /// Every canonical-key input occurrence, including repeats.
        fingerprint_key_inputs: u64,
        /// The completed search's counts.
        stats: RunStats,
    },
    /// A run under reductions settled `inconclusive` (ADR-021 RV-2 to RV-4)
    /// or `unsupported` (RV-6).
    Reduction {
        /// Why.
        cause: ReductionCause,
        /// The run's counts.
        stats: RunStats,
    },
    /// A run over a subject with a weak `parallel` settled by its memory
    /// model (ADR-025 MV-1, MB-4).
    Memory {
        /// Why.
        cause: MemoryCause,
        /// The run's counts.
        stats: RunStats,
    },
    /// V-8: a compensation template's recovery predicate reads its recovery
    /// binder, whose recovery view no rule derives from a model state
    /// (ADR-027 ST-12); settled `unsupported` in the pre-check, with no
    /// state explored.
    RecoveryView {
        /// The template, by its qualified name.
        predicate: String,
        /// The run's counts.
        stats: RunStats,
    },
    /// The canonical concrete counterexample. Independent replay is opt-in.
    Violated {
        /// The counterexample.
        counterexample: Box<TemporalCounterexample<T>>,
        /// The run's counts.
        stats: RunStats,
    },
    /// A native refutation with its concrete canonical witness. Settlement
    /// skips independent replay.
    ViolatedUnchecked {
        /// The engine's concrete counterexample.
        counterexample: Box<TemporalCounterexample<T>>,
        /// The run's counts.
        stats: RunStats,
    },
    /// A protocol liveness lasso exists only after omitting memory-origin
    /// fairness constraints. This diagnostic carries no replayable witness.
    RefutedIgnoringConstraints {
        /// The run's counts.
        stats: RunStats,
    },
    /// The run completed its search horizon with no counterexample (V-5).
    BoundReached {
        /// The horizon `max_depth`.
        depth: u64,
        /// The run's counts.
        stats: RunStats,
    },
    /// The run decided nothing (V-6).
    Undecided {
        /// Why.
        cause: UndecidedCause,
        /// The run's counts.
        stats: RunStats,
    },
    /// The run stopped before it could decide because the semantic family
    /// itself was incomplete, without a size, search, deadline or
    /// cancellation stop record.
    Incomplete {
        /// Why the semantic result could not be established.
        cause: IncompleteCause,
        /// The run's counts.
        stats: RunStats,
    },
    /// A run budget or cancellation stopped the run before it completed its
    /// method (V-7).
    Stopped {
        /// The named bound, deadline or cancellation that stopped the run.
        stop: StopRecord,
        /// The run's counts.
        stats: RunStats,
    },
    /// A stopped run whose original cause is already retained by the
    /// request owner for sharing with sibling graph instances.
    StoppedShared {
        /// The original stop record in request-admitted shared storage.
        stop: crate::proof_result::SharedOutput<StopRecord>,
        /// The run's counts.
        stats: RunStats,
    },
}

impl<T: SubjectTransition> ModelCheckOutcome<T> {
    /// Select replay policy after the engine has constructed its finding.
    #[must_use]
    pub fn with_evidence_mode(self, mode: EvidenceMode) -> Self {
        match self {
            Self::Violated { counterexample, stats } if !mode.is_checked() => {
                Self::ViolatedUnchecked { counterexample, stats }
            }
            outcome => outcome,
        }
    }

    /// The run's counts.
    #[implements("FR-126-AC-26")]
    pub fn stats(&self) -> RunStats {
        match self {
            Self::Holds { stats, .. }
            | Self::HoldsUnchecked { stats }
            | Self::HoldsReduced { stats, .. }
            | Self::FingerprintComplete { stats, .. }
            | Self::Reduction { stats, .. }
            | Self::Memory { stats, .. }
            | Self::RecoveryView { stats, .. }
            | Self::Violated { stats, .. }
            | Self::ViolatedUnchecked { stats, .. }
            | Self::RefutedIgnoringConstraints { stats }
            | Self::BoundReached { stats, .. }
            | Self::Undecided { stats, .. }
            | Self::Incomplete { stats, .. }
            | Self::Stopped { stats, .. }
            | Self::StoppedShared { stats, .. } => *stats,
        }
    }

    /// The same outcome carrying `stats`: a binding's outcome is settled
    /// before the run's totals are known.
    #[implements("FR-126-AC-26")]
    #[must_use]
    pub fn with_stats(mut self, stats: RunStats) -> Self {
        match &mut self {
            Self::Holds { stats: slot, .. }
            | Self::HoldsUnchecked { stats: slot }
            | Self::HoldsReduced { stats: slot, .. }
            | Self::FingerprintComplete { stats: slot, .. }
            | Self::Reduction { stats: slot, .. }
            | Self::Memory { stats: slot, .. }
            | Self::RecoveryView { stats: slot, .. }
            | Self::Violated { stats: slot, .. }
            | Self::ViolatedUnchecked { stats: slot, .. }
            | Self::RefutedIgnoringConstraints { stats: slot }
            | Self::BoundReached { stats: slot, .. }
            | Self::Undecided { stats: slot, .. }
            | Self::Incomplete { stats: slot, .. }
            | Self::Stopped { stats: slot, .. }
            | Self::StoppedShared { stats: slot, .. } => *slot = stats,
        }
        self
    }
}

/// A product key that does not spell the canonical pair; written as the
/// certificate input refusal the checker gives.
#[derive(Debug, thiserror::Error)]
#[error("hyper certificate input does not admit: {0}")]
pub(crate) struct ProductKeyDefect(&'static str);

/// The full canonical tuple and property key, including HP-3 witness members.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ProductStateKey(pub StateKey);

impl serde::Serialize for ProductStateKey {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        product_key_wire(&self.0)
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}

pub(crate) fn product_key_wire(key: &StateKey) -> Result<serde_json::Value, ProductKeyDefect> {
    use serde_json::json;
    let encode = |bytes: &[u8]| state_key_text(&StateKey::from_canonical_bytes(bytes.to_vec()));
    let value: serde_json::Value =
        serde_json::from_slice(key.as_bytes()).map_err(|_| ProductKeyDefect("product-key"))?;
    let pair = value
        .as_array()
        .filter(|pair| pair.len() == 2)
        .ok_or(ProductKeyDefect("product-key"))?;
    let states = |values: &serde_json::Value| -> Result<Vec<String>, ProductKeyDefect> {
        values
            .as_array()
            .ok_or(ProductKeyDefect("component-keys"))?
            .iter()
            .map(|value| {
                serde_json::to_vec(value)
                    .map(|bytes| encode(&bytes))
                    .map_err(|_| ProductKeyDefect("component-key"))
            })
            .collect()
    };
    let property = pair[1].as_array().ok_or(ProductKeyDefect("property-key"))?;
    let mut written = json!({"states": states(&pair[0])?});
    if property.first().and_then(serde_json::Value::as_str) == Some("witnesses") {
        let mut witnesses = Vec::new();
        for member in property.iter().skip(1) {
            let tuple = member
                .as_array()
                .filter(|tuple| !tuple.is_empty())
                .ok_or(ProductKeyDefect("witness-key"))?;
            let automaton = tuple
                .last()
                .and_then(serde_json::Value::as_str)
                .ok_or(ProductKeyDefect("witness-automaton"))?;
            let components = serde_json::Value::Array(tuple[..tuple.len() - 1].to_vec());
            witnesses.push(json!({"states": states(&components)?, "automaton_state": encode(automaton.as_bytes())}));
        }
        written["witness_set"] = json!(witnesses);
    } else {
        let bytes = if property.first().and_then(serde_json::Value::as_str) == Some("after") {
            property
                .get(1)
                .and_then(serde_json::Value::as_str)
                .ok_or(ProductKeyDefect("automaton-key"))?
                .as_bytes()
                .to_vec()
        } else {
            serde_json::to_vec(&pair[1]).map_err(|_| ProductKeyDefect("property-key"))?
        };
        written["automaton_state"] = json!(encode(&bytes));
    }
    Ok(written)
}

/// One binding's closed product and its component witnesses.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProductClosureCertificate {
    /// The classified hyperproperty form.
    pub form: HyperForm,
    /// Parameters and admitted universe keys, in declaration order.
    pub instance: Vec<(String, String)>,
    /// The copy group used to canonicalize members, if one was applied.
    pub reduction: Option<CopyGroup>,
    /// Sorted, duplicate-free canonical product members.
    pub closure: ProductClosure,
    /// HP-2/HP-3 component partition and its independently checked witnesses.
    pub components: Option<Vec<Component<ProductStateKey>>>,
}

/// The closed members of a temporal product or of an HP-1 relation's subjects.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(untagged)]
pub enum ProductClosure {
    /// Temporal product keys retain their existing wire shape.
    Product(Vec<ProductStateKey>),
    /// HP-1 subjects in model alias declaration order.
    Relation(Vec<HyperSubjectClosure>),
}

/// One complete applicable labelled edge, including its observed result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HyperTransitionEdge {
    /// The actual pre-state's canonical key.
    pub pre_state: StateKey,
    /// Operation, receiver and arguments.
    pub transition: ModelTransition,
    /// The actual post-state's canonical key.
    pub post_state: StateKey,
    /// A typed canonical result; absence means the operation has no result.
    pub result: Option<String>,
}

/// One edge as written, its two states spelled as `K`.
#[derive(Serialize)]
struct EdgeWire<K> {
    pre_state: K,
    transition: TransitionIdentity<'static>,
    post_state: K,
    result: Option<serde_json::Value>,
}

impl HyperTransitionEdge {
    #[implements("FR-163-AC-12")]
    fn wire<K>(&self, state: impl Fn(&StateKey) -> K) -> serde_json::Result<EdgeWire<K>> {
        Ok(EdgeWire {
            pre_state: state(&self.pre_state),
            transition: TransitionIdentity::owned(self.transition.clone()),
            post_state: state(&self.post_state),
            result: self
                .result
                .as_deref()
                .map(serde_json::from_str)
                .transpose()?,
        })
    }
}

/// An HP-1 certificate edge: each state is its bare `StateKey` spelling, as
/// in the closure's `states` (FR-163).
impl Serialize for HyperTransitionEdge {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.wire(state_key_text)
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}

/// Complete applicable edges of one execution, in canonical edge order.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct HyperExecutionEdges {
    /// The declared execution variable.
    pub execution: String,
    /// Every applicable labelled edge, including distinct results.
    pub transitions: Vec<HyperTransitionEdge>,
}

/// The reachable closure of one alias, shared by its execution variables.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct HyperSubjectClosure {
    /// The model alias in its declaring source unit.
    pub alias: String,
    /// Actual state keys, in ascending octet order without duplicates.
    #[serde(serialize_with = "serialize_states")]
    pub states: Vec<StateKey>,
    /// Execution entries in binding order restricted to this alias.
    pub executions: Vec<HyperExecutionEdges>,
}

fn serialize_states<S: Serializer>(states: &[StateKey], serializer: S) -> Result<S::Ok, S::Error> {
    let keys: Vec<_> = states.iter().map(state_key_text).collect();
    keys.serialize(serializer)
}

/// One complete tuple of labelled edges in execution-binding order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HyperTransitionTuple {
    /// Exactly one edge for every execution variable.
    pub transitions: Vec<HyperTransitionEdge>,
}

/// FSpec FR-331's rejection tuple: unlike a certificate edge, each edge's
/// `pre_state` and `post_state` is a State object `{key}`.
impl Serialize for HyperTransitionTuple {
    #[implements("FR-163-AC-12")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let transitions = self
            .transitions
            .iter()
            .map(|edge| edge.wire(|key| StateLocus::from(key)))
            .collect::<serde_json::Result<Vec<_>>>()
            .map_err(serde::ser::Error::custom)?;
        let mut object = serializer.serialize_struct("HyperTransitionTuple", 1)?;
        object.serialize_field("transitions", &transitions)?;
        object.end()
    }
}

/// Engine-issued result for a particular checked subject and claim. Each
/// settlement adapter accepts only its own engine's opaque implementation.
/// Implementations validate the original admission owner before publishing.
pub trait BoundRuntimeOutcome<T: SubjectTransition = ModelTransition> {
    /// Full checked subject, including protocol bindings or ordered relational components.
    type Subject: ?Sized;
    /// Original checked claim, never a reconstructed index.
    type Claim: ?Sized;
    /// Borrow the subject as admitted for this execution.
    fn subject(&self) -> &Self::Subject;
    /// Borrow the claim checked on this subject.
    fn claim(&self) -> &Self::Claim;
    /// The exact method disposition and its applicable statistics.
    fn outcome(&self) -> &RuntimeOutcome<T>;
}

/// Method result at the shared settlement boundary. Exploration keeps its
/// exact existing outcome, including reductions and typed stop records.
#[derive(Debug)]
pub enum RuntimeOutcome<T: SubjectTransition = ModelTransition> {
    /// Exact closure without a certificate. This does not imply a reduction.
    Exhaustive {
        /// Counts from the completed exact search.
        stats: RunStats,
    },
    /// Search with the statistics and witness or certificate it produced.
    Exploration(ModelCheckOutcome<T>),
    /// Completed finite induction has no frontier or search counts.
    FiniteInduction {
        /// Positive depth of the established inductive argument.
        depth: std::num::NonZeroU64,
    },
    /// Completed source-derived induction over checked cells.
    NativeFiniteInduction {
        /// The proof method's actual fixed-point rounds.
        rounds: std::num::NonZeroU64,
        /// Total initial, preservation and implication obligations checked.
        final_obligations: std::num::NonZeroU64,
        /// Cell/action preservation obligations within the total.
        preservation_obligations: u64,
    },
}

/// Independent work selected for an already established method result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IndependentWork {
    /// The request did not select an independent check.
    Disabled,
    /// There is no decisive proof or concrete refutation to check.
    Inapplicable,
    /// The route supplied a proof without a supported certificate.
    Unavailable,
    /// Check the original certificate against its originating request.
    Certificate,
    /// Replay the chosen concrete witness against the checked subject.
    Replay,
    /// Check initialization, preservation and the claim independently.
    Induction,
}

impl<T: SubjectTransition> RuntimeOutcome<T> {
    /// Report actual exploration counts only for a search.
    #[must_use]
    #[implements("FR-127-AC-22")]
    pub fn exploration_stats(&self) -> Option<RunStats> {
        match self {
            Self::Exhaustive { stats } => Some(*stats),
            Self::Exploration(outcome) => Some(outcome.stats()),
            Self::FiniteInduction { .. } | Self::NativeFiniteInduction { .. } => None,
        }
    }

    /// Select work using the request's paired evidence setting. The original
    /// outcome remains authoritative for ordinary settlement and diagnostics.
    #[must_use]
    #[implements("FR-127-AC-22")]
    pub fn independent_work(&self, mode: EvidenceMode) -> IndependentWork {
        if !mode.is_checked() {
            return IndependentWork::Disabled;
        }
        match self {
            Self::Exhaustive { .. } | Self::NativeFiniteInduction { .. } => {
                IndependentWork::Unavailable
            }
            Self::FiniteInduction { .. } => IndependentWork::Induction,
            Self::Exploration(outcome) => match outcome {
                ModelCheckOutcome::Holds { .. } => IndependentWork::Certificate,
                ModelCheckOutcome::HoldsUnchecked { .. }
                | ModelCheckOutcome::HoldsReduced { .. } => IndependentWork::Unavailable,
                ModelCheckOutcome::Violated { .. }
                | ModelCheckOutcome::ViolatedUnchecked { .. } => IndependentWork::Replay,
                ModelCheckOutcome::FingerprintComplete { .. }
                | ModelCheckOutcome::Reduction { .. }
                | ModelCheckOutcome::Memory { .. }
                | ModelCheckOutcome::RecoveryView { .. }
                | ModelCheckOutcome::RefutedIgnoringConstraints { .. }
                | ModelCheckOutcome::BoundReached { .. }
                | ModelCheckOutcome::Undecided { .. }
                | ModelCheckOutcome::Incomplete { .. }
                | ModelCheckOutcome::Stopped { .. }
                | ModelCheckOutcome::StoppedShared { .. } => IndependentWork::Inapplicable,
            },
        }
    }
}

#[cfg(test)]
mod verification_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-127-AC-22", "FSpec-FR-520-AC-28")]
    fn native_induction_keeps_method_counts_separate_from_exploration() {
        use std::num::NonZeroU64;

        let result: RuntimeOutcome = RuntimeOutcome::NativeFiniteInduction {
            rounds: NonZeroU64::new(2).unwrap(),
            final_obligations: NonZeroU64::new(7).unwrap(),
            preservation_obligations: 4,
        };
        assert!(result.exploration_stats().is_none());
        assert_eq!(
            result.independent_work(EvidenceMode::Off),
            IndependentWork::Disabled
        );
        assert_eq!(
            result.independent_work(EvidenceMode::Checked),
            IndependentWork::Unavailable
        );
        let RuntimeOutcome::NativeFiniteInduction {
            rounds,
            final_obligations,
            preservation_obligations,
        } = result
        else {
            panic!("expected completed native induction");
        };
        assert_eq!(
            (
                rounds.get(),
                final_obligations.get(),
                preservation_obligations
            ),
            (2, 7, 4)
        );
    }

    #[test]
    #[trace("FR-127-AC-22")]
    fn ordinary_skips_verification_and_checked_uses_the_original_method() {
        assert_eq!(EvidenceMode::default(), EvidenceMode::Off);
        let proof: RuntimeOutcome = RuntimeOutcome::FiniteInduction {
            depth: std::num::NonZeroU64::MIN,
        };
        assert!(proof.exploration_stats().is_none());
        use crate::proof_result::ProofBasis;
        assert_eq!(
            ProofBasis::finite_induction(std::num::NonZeroU64::MIN),
            ProofBasis::Inductive { depth: 1 }
        );
        let search: RuntimeOutcome = RuntimeOutcome::Exploration(ModelCheckOutcome::BoundReached {
            depth: 1,
            stats: RunStats::default(),
        });
        assert!(search.exploration_stats().is_some());
        let closure: RuntimeOutcome = RuntimeOutcome::Exhaustive {
            stats: RunStats::default(),
        };
        for result in [&closure, &proof, &search] {
            assert_eq!(
                result.independent_work(EvidenceMode::Off),
                IndependentWork::Disabled
            );
        }
        assert_eq!(
            closure.independent_work(EvidenceMode::Checked),
            IndependentWork::Unavailable
        );
        assert_eq!(
            proof.independent_work(EvidenceMode::Checked),
            IndependentWork::Induction
        );
        assert_eq!(
            search.independent_work(EvidenceMode::Checked),
            IndependentWork::Inapplicable
        );
    }
}
