// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain terminal-result data shared by engine owners.

use crate::limits::statistical_limits::StatisticalLimit;
use filament_exact::{Rational, Stop};
use ix_trace_rs::implements;

/// The limit a stopped EN-1, EN-2, EN-3 or EN-5 run reached, by the request
/// member that raises it: a member of `ModelCheckLimits`, or a run-specific
/// solver or encoding setting.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[implements("FR-127-AC-19")]
pub enum ModelCheckLimit {
    /// `ModelCheckLimits::limits.max_states`.
    MaxStates,
    /// `ModelCheckLimits::limits.max_transitions`.
    MaxTransitions,
    /// `ModelCheckLimits::max_automaton_states`.
    MaxAutomatonStates,
    /// FR-126: resident frontier/seen-set memory ceiling.
    SpillMemoryBytes,
    /// EN-5's product bound `max_states` (FR-203), read from the exact
    /// run's `ModelCheckLimits::limits.max_states`: limit name `max_states`,
    /// setting `exact_prob.max_states`.
    ExactProbMaxStates,
    /// EN-5's product bound `max_transitions`, read from
    /// `ModelCheckLimits::limits.max_transitions`; setting
    /// `exact_prob.max_transitions`.
    ExactProbMaxTransitions,
    /// EN-5's product bound `max_automaton_states`, read from
    /// `ModelCheckLimits::max_automaton_states`; setting
    /// `exact_prob.max_automaton_states`.
    ExactProbMaxAutomatonStates,
    /// EN-5 interval iteration sweeps.
    ExactProbMaxIterations,
    /// EN-5 dyadic refinement precision.
    ExactProbMaxPrecisionBits,
    /// EN-5 exact rational numerator or denominator size.
    ExactProbMaxRationalBits,
    /// EN-5 policy-iteration steps.
    ExactProbMaxPolicyIterations,
    /// EN-5 finite witness path count.
    ExactProbMaxWitnessPaths,
    /// EN-5 region product clock count; setting `exact_prob.max_clocks`.
    ExactProbMaxClocks,
    /// EN-5 region product LCD scale; setting `exact_prob.max_clock_scale`.
    ExactProbMaxClockScale,
    /// EN-5 region product constraint constant; setting
    /// `exact_prob.max_clock_cap`.
    ExactProbMaxClockCap,
    /// The subject's `ExpansionLimits::max_candidates`.
    MaxCandidates,
    /// FR-250: a hybrid solver's step budget.
    SolverSteps,
    /// FR-315: the maximum solver steps in one SMT query.
    SmtMaxSolverSteps,
    /// FR-315: the maximum solver time in one SMT query.
    SmtMaxSolverTime,
    /// FR-315: maximum constants in one SMT encoding.
    SmtEncodingMaxConstants,
    /// FR-315: maximum applications in one SMT encoding.
    SmtEncodingMaxApplications,
    /// FR-315: maximum monitor atoms in one SMT encoding.
    SmtEncodingMaxMonitorAtoms,
    /// FR-315: maximum monitor states in one SMT encoding.
    SmtEncodingMaxMonitorStates,
    /// FR-315: maximum candidates in one SMT encoding.
    SmtEncodingMaxCandidates,
    /// FR-315: maximum script bytes in one SMT encoding.
    SmtEncodingMaxScriptBytes,
    /// `ModelCheckLimits::witness_samples` (FR-166).
    WitnessSamples,
    /// `ModelCheckLimits::max_walk_steps` (FR-166).
    MaxWalkSteps,
    /// `ModelCheckLimits::max_witness_set` (FR-184).
    MaxWitnessSet,
    /// `ModelCheckLimits::max_relation_tuples` (FR-184).
    MaxRelationTuples,
    /// FR-636's per-channel `temporal.limits.max_messages` bound.
    ProtocolMaxMessages,
    /// FSpec FR-059's recording compensation definition bound.
    CompensationMaxDefinitions,
    /// FSpec FR-059's recording compensation registry bound.
    CompensationMaxRegistrations,
    /// FSpec FR-059's authored compensation causal-order node bound.
    CompensationMaxOrderNodes,
    /// FSpec FR-059's authored compensation causal-order edge bound.
    CompensationMaxOrderEdges,
    /// FSpec FR-059's per-registration compensation-attempt bound.
    CompensationMaxAttempts,
    /// FSpec FR-059's offered protocol-identity byte bound.
    CompensationMaxIdentityBytes,
    /// FR-194: the values a window aggregate of a required clause may hold
    /// (FR-941); setting `monitor.max_window_values`.
    MaxWindowValues,
    /// An EN-4 budget (FR-191, FR-192).
    Statistical(StatisticalLimit),
    /// EN-6's `max_symbolic_states` (FR-239); setting
    /// `zone_check.max_symbolic_states`.
    ZoneMaxSymbolicStates,
    /// EN-6's `max_symbolic_transitions`; setting
    /// `zone_check.max_symbolic_transitions`.
    ZoneMaxSymbolicTransitions,
    /// EN-6's `max_automaton_states`; setting
    /// `zone_check.max_automaton_states`.
    ZoneMaxAutomatonStates,
    /// EN-6's `max_zone_bytes`; setting `zone_check.max_zone_bytes`.
    ZoneMaxZoneBytes,
    /// FSpec FR-418's checker work limit `max_check_work`; setting
    /// `zone_check.max_check_work`.
    ZoneMaxCheckWork,
    /// FR-249: EN-6's expansion bound on the concrete task-product search;
    /// setting `task_product.max_steps`.
    TaskProductMaxSteps,
    /// The retained-byte allowance of one analysis item; setting
    /// `analysis.retained_bytes`.
    AnalysisRetainedBytes,
    /// FR-255-AC-74: the certificate checker's retained and working bytes;
    /// setting `storage.checker_bytes`.
    StorageCheckerBytes,
    /// FSpec FR-415's bound on the live clocks of a timed state; setting
    /// `model_check.max_clocks`.
    MaxClocks,
    /// FR-259: canonical model/product identity bytes; setting `identity.input_bytes`.
    IdentityInputBytes,
    /// FR-245: the edges a zone certificate check reads.
    CertificateMaxEdges,
    /// FR-245: the bytes a zone certificate check reads.
    CertificateMaxBytes,
    /// FR-201: working storage reserved while reading certificate JSON.
    CertificateMaxWorkingBytes,
    /// FR-201: the closed profile's maximum representable progress rank.
    CertificateMaxRank,
    /// FSpec FR-483: the value-validity check arm's case budget; limit
    /// `max_cases`, setting `value_check.max_cases`.
    ValueCheckMaxCases,
    /// FSpec FR-483: the operation-contract check arm's case budget; limit
    /// `max_cases`, setting `contract_check.max_cases`.
    ContractCheckMaxCases,
    /// FR-247: EN-7's EDF demand-point budget; setting
    /// `schedule.max_demand_points`.
    ScheduleMaxDemandPoints,
    /// FR-255: the I2 reader's artifact byte ceiling reached by a read-back of the checked package; setting
    /// `i2.input_bytes`.
    I2InputBytes,
    /// FR-255: the I2 reader's node ceiling reached by a read-back of the checked package; setting
    /// `i2.nodes`.
    I2Nodes,
    /// FR-255: the I2 reader's edge ceiling reached by a read-back of the checked package; setting
    /// `i2.edges`.
    I2Edges,
    /// FR-255: the I2 reader's occurrence ceiling reached by a read-back of the checked package; setting
    /// `i2.occurrences`.
    I2Occurrences,
    /// FR-255: the I2 reader's diagnostic ceiling reached by a read-back of the checked package; setting
    /// `i2.diagnostics`.
    I2Diagnostics,
}

/// Why a dense idle tail's completions are not decided (FSpec FR-420
/// "Undecided completions").
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum IdleTailReason {
    /// A predicate or `when` guard of the form reads a clock.
    ClockPredicate,
    /// A timed formula.
    TimedFormula,
}

/// The `idle-tail-undecided` stop (FR-254 "Undecided completions"): the one
/// record the sampler writes and the run, settlement and wire carry.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct IdleTailUndecided {
    /// The canonical timed-state key at the idle tail's first position.
    pub state: fsl_eval::simulation::StateKey,
    /// Which kind of reading is not decided.
    pub reason: IdleTailReason,
}

/// A reduced exact rational with FR-331's decimal-string JSON form.
#[derive(Debug, Eq, Hash, PartialEq)]
pub struct ExactRational(pub(crate) Box<ExactRationalParts>);

/// A rational value and its canonical decimal spellings, made under the
/// constructing route's bounds so the record writes without a second
/// bounded pass.
#[derive(Debug, Eq, Hash, PartialEq)]
pub(crate) struct ExactRationalParts {
    pub(crate) value: Rational,
    pub(crate) numerator: String,
    pub(crate) denominator: String,
}

/// A semantic-incomplete cause retained in its original predicate outcome.
#[derive(Clone, Debug)]
pub struct RetainedClauseSemanticIncomplete {
    pub(crate) source: std::sync::Arc<fsl_eval::simulation::model::ClauseOutcome>,
}

/// FR-331's reason a run has no completed result.
#[derive(Debug)]
pub enum IncompleteCause {
    /// A family-specific semantic cause reported an incomplete result.
    FamilySemanticIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The same original cause retained by its shared predicate outcome.
    RetainedFamilySemanticIncomplete(RetainedClauseSemanticIncomplete),
    /// An already shared native cause moved from the producing request.
    SharedFamilySemanticIncomplete(fsl_foundation::semantic_incomplete::SharedSemanticIncomplete),
    /// A bound, deadline or cancellation stopped the run (FR-286): it has no
    /// verdict, and the record names the setting that raises the bound.
    Stopped {
        /// The common stop record.
        stop: Box<fsl_foundation::stop_record::StopRecord>,
    },
    /// A common stop record together with the source-use producer position
    /// where the caller's emission allowance first denied a charge.
    ///
    /// This is kept separate from [`Self::Stopped`] so ordinary FR-286 stop
    /// records retain their existing representation. The producer position
    /// is an additive member of the settled-item stop wire, not the common
    /// stop record owned by `filament-exact`.
    StoppedAtProducer {
        /// The common stop record for the reached source-use limit.
        stop: Box<fsl_foundation::stop_record::StopRecord>,
        /// The exact first unpaid source-use producer position.
        producer_locus: fsl_semantics::check::SourceUseLocus,
    },
    /// A solver or provider ran out of its own time budget (FSpec FR-331
    /// `timed-out`). The caller's expired deadline is a `Stopped` record.
    TimedOut,
    /// The original kernel stop when it cannot be represented by the common
    /// route stop record. It remains incomplete and is never a verdict.
    KernelStopped(Stop),
    /// The run exhausted a configured resource bound before completing.
    ResourceExhausted,
    /// FSpec FR-331: a bounded task-automaton search stopped at a choice it
    /// cannot resolve (continuous demand or jitter, or a full job queue).
    /// Wire cause `bounded-search-incomplete` with reason
    /// `unresolved-dynamics`; a task search carries `task_search` evidence.
    /// A digital state graph that stops at a protocol expression with no
    /// value also settles it without frontier evidence.
    UnresolvedDynamics,
    /// FSpec FR-331: an exhaustive result closed without an accepted core
    /// certificate, including an HP-1 relation or an FR-418 task product.
    /// Wire cause `bounded-search-incomplete` with reason
    /// `certificate-unchecked`; it carries no frontier evidence.
    CertificateUnchecked,
    /// FSpec FR-331: the required exact region MDP route cannot be built.
    /// Wire cause `route-unavailable` with reason `region-mdp`.
    RouteUnavailableRegionMdp,
    /// FR-203: dyadic refinement exhausted its precision while the initial
    /// value still straddled the claim threshold.
    PrecisionBudget {
        /// The lower endpoint.
        lower: Box<ExactRational>,
        /// The upper endpoint.
        upper: Box<ExactRational>,
    },
    /// A statistical sample's reading over a dense idle tail is not decided
    /// over every completion (FR-254; FSpec FR-420 "Undecided completions").
    IdleTailUndecided(IdleTailUndecided),
}

/// Stable owned wire form of a source-use producer position.
///
/// `SourceUseLocus` is an arena position used by the package producer. This
/// tagged form preserves the position across the settled-item result codec
/// without conflating it with a checked source `Location`.
#[derive(
    Clone,
    Debug,
    Eq,
    PartialEq,
    serde::Deserialize,
    serde::Serialize,
    filament_canonical::FixedShape,
)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum ProducerLocusWire {
    /// Original consuming declaration order.
    Root {
        /// Canonical decimal arena index.
        index: String,
    },
    /// Original consuming edge order.
    Edge {
        /// Canonical decimal arena index.
        index: String,
    },
    /// Original occurrence record order.
    Record {
        /// Canonical decimal arena index.
        index: String,
    },
    /// Complete emitted source-map order.
    SourceMap {
        /// Canonical decimal arena index.
        index: String,
    },
    /// Canonical output-row order.
    OutputRow {
        /// Canonical decimal arena index.
        index: String,
    },
    /// Root model-alias declaration order.
    ModelAlias {
        /// Canonical decimal arena index.
        index: String,
    },
    /// Composite model-alias declaration order.
    CompositeAlias {
        /// Canonical decimal declaration index.
        index: String,
    },
    /// Source declaration fact order before complete graph canonicalization.
    SourceDeclaration {
        /// Canonical decimal fact index.
        index: String,
    },
    /// Canonical graph-node order.
    CanonicalNode {
        /// Canonical decimal arena index.
        index: String,
    },
}

impl ProducerLocusWire {
    /// Convert the producer's typed locus to its portable tagged form.
    #[must_use]
    pub fn from_source_use(locus: fsl_semantics::check::SourceUseLocus) -> Self {
        use fsl_semantics::check::SourceUseLocus;

        match locus {
            SourceUseLocus::Root(index) => Self::Root {
                index: index.to_string(),
            },
            SourceUseLocus::Edge(index) => Self::Edge {
                index: index.to_string(),
            },
            SourceUseLocus::Record(index) => Self::Record {
                index: index.to_string(),
            },
            SourceUseLocus::SourceMap(index) => Self::SourceMap {
                index: index.to_string(),
            },
            SourceUseLocus::OutputRow(index) => Self::OutputRow {
                index: index.to_string(),
            },
            SourceUseLocus::ModelAlias(index) => Self::ModelAlias {
                index: index.to_string(),
            },
            SourceUseLocus::CompositeAlias(index) => Self::CompositeAlias {
                index: index.to_string(),
            },
            SourceUseLocus::SourceDeclaration(index) => Self::SourceDeclaration {
                index: index.to_string(),
            },
            SourceUseLocus::CanonicalNode(index) => Self::CanonicalNode {
                index: index.to_string(),
            },
        }
    }

    /// Recover the producer's typed locus from its portable tagged form.
    #[must_use]
    pub fn into_source_use(self) -> Option<fsl_semantics::check::SourceUseLocus> {
        use fsl_semantics::check::SourceUseLocus;

        let index = |text: String| {
            (text == "0"
                || (matches!(text.as_bytes().first(), Some(b'1'..=b'9'))
                    && text.bytes().all(|byte| byte.is_ascii_digit())))
            .then(|| text.parse::<usize>().ok())
            .flatten()
        };
        Some(match self {
            Self::Root { index: at } => SourceUseLocus::Root(index(at)?),
            Self::Edge { index: at } => SourceUseLocus::Edge(index(at)?),
            Self::Record { index: at } => SourceUseLocus::Record(index(at)?),
            Self::SourceMap { index: at } => SourceUseLocus::SourceMap(index(at)?),
            Self::OutputRow { index: at } => SourceUseLocus::OutputRow(index(at)?),
            Self::ModelAlias { index: at } => SourceUseLocus::ModelAlias(index(at)?),
            Self::CompositeAlias { index: at } => SourceUseLocus::CompositeAlias(index(at)?),
            Self::SourceDeclaration { index: at } => SourceUseLocus::SourceDeclaration(index(at)?),
            Self::CanonicalNode { index: at } => SourceUseLocus::CanonicalNode(index(at)?),
        })
    }
}
