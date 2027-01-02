// SPDX-License-Identifier: AGPL-3.0-or-later
//! Machine-readable facts for one benchmark or analysis-route observation.

use serde::{Deserialize, Serialize};

pub mod corpus;
pub mod paired;

/// A measurement that was observed, does not apply, or was not collected.
/// Uncollected evidence is never represented as numeric zero.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "availability", rename_all = "snake_case", deny_unknown_fields)]
pub enum Metric<T> {
    /// The value was directly measured or counted by the named route.
    Observed {
        /// The recorded measurement or declared inventory fact.
        value: T,
    },
    /// The metric does not apply to this row.
    NotApplicable {
        /// Why the metric falls outside the observation's scope.
        reason: String,
    },
    /// The metric was relevant but this run did not collect it.
    NotMeasured {
        /// Why this observation lacks the measurement.
        reason: String,
    },
    /// The owner could not obtain the metric from this route.
    Unavailable {
        /// Why the route could not supply the measurement.
        reason: String,
    },
}

/// Whether counters or allocation instrumentation were enabled for the run.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Instrumentation {
    /// Ordinary execution with no measurement counters enabled.
    CounterFree,
    /// Caller-owned semantic-route counters were enabled.
    RouteCounters,
    /// Caller-owned engine-work counters were enabled.
    EngineCounters,
    /// Allocation request and live-byte accounting was enabled.
    AllocationProfile,
}

/// Whether a row asks the exact engine or the diagnostic fingerprint route.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum IdentityMode {
    /// Exact identity and exact verdict obligations.
    Exact,
    /// Fingerprint identity; never a proof or exact-result row.
    Fingerprint,
}

/// Process and request reuse state for a measurement.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ExecutionMode {
    /// A new process and a cold request.
    FreshProcessColdRequest,
    /// A reused process serving a first request.
    ReusedProcessColdRequest,
    /// A reused process serving a repeated request.
    ReusedProcessWarmRequest,
}

/// The work enclosed by the recorded wall interval.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum WallScope {
    /// The complete request, including preparation and settlement.
    CompleteRequest,
    /// An isolated probe with fixture preparation outside the measured interval.
    PreparedProbe,
}

/// A corpus family that can be used to group an explicit census denominator.
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CorpusFamily {
    /// A hand-written graph with an independent closed-form oracle.
    HandWrittenGraphOracle,
    /// A checked, user-shaped source request.
    CustomerSource,
    /// A conformance request with a named expected result.
    Conformance,
    /// A published example request.
    Example,
    /// A request selected because it has a long execution duration.
    LongRunning,
    /// A generated benchmark-only input.
    Synthetic,
}

/// One immutable row identity in the corpus census.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CorpusRow {
    /// Stable identifier from the source corpus or benchmark definition.
    pub id: String,
    /// Explicit semantic-family denominator for this row.
    pub family: CorpusFamily,
    /// Whether a verdict obligation is stated for this row.
    pub verdict_obligation: Metric<String>,
    /// Baseline wall share, measured over the named census population.
    pub baseline_wall_share_ppm: Metric<u32>,
    /// Backend selected during negotiation.
    pub selected_backend: Metric<String>,
    /// Backend that actually executed the operation, if any.
    pub executed_backend: Metric<String>,
}

fn not_measured<T>(reason: &str) -> Metric<T> {
    Metric::NotMeasured {
        reason: reason.to_owned(),
    }
}

/// The first isolated prepared-probe denominator used by the run-record
/// coverage plan. These rows name deterministic benchmark inputs and their
/// exact obligations; they contain no execution or timing observations.
pub fn initial_prepared_probe_census() -> [CorpusRow; 7] {
    let row = |id: &str, obligation: &str| CorpusRow {
        id: id.to_owned(),
        family: CorpusFamily::Synthetic,
        verdict_obligation: Metric::Observed {
            value: obligation.to_owned(),
        },
        baseline_wall_share_ppm: not_measured("inventory row; no wall observation collected"),
        selected_backend: not_measured("inventory row; no route selection was observed"),
        executed_backend: not_measured("inventory row; no backend execution was observed"),
    };
    [
        row(
            "synthetic-probe/mc/state_graph/objects-2/values-2",
            "exact counter-free result: 4 states and 8 edges for the two-object, two-value ring",
        ),
        row(
            "synthetic-probe/mc/state_graph_symmetric/objects-3/values-3",
            "exact symmetry-reduced result: 18 states and 54 edges for the three-object, three-value ring",
        ),
        row(
            "synthetic-probe/mc/safety/objects-2/values-2",
            "the two-object, two-value safety product reports 4 product states and 8 edges and returns Holds",
        ),
        row(
            "synthetic-probe/mc/liveness/objects-2/values-2",
            "the two-object, two-value weak-fair liveness product reports 12 product states and 28 edges and returns Holds",
        ),
        row(
            "synthetic-probe/mc/frame_candidates/fields-2/range-1",
            "exact counter-free enumeration: 4 states and 16 edges over every two-field assignment in the inclusive zero-to-one range",
        ),
        row(
            "synthetic-probe/mc/observation/records-1",
            "exact counter-free observation result: 2 states and 2 edges with one unrelated record",
        ),
        row(
            "synthetic-probe/package/read/models-1",
            "successful read of one prepared checked-package fixture",
        ),
    ]
}

/// One named phase in a complete request or engine run.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Phase {
    /// Parse and admit the outer request.
    Intake,
    /// Prepare models, packages, plans, or backend code.
    Preparation,
    /// Generate candidate transitions, edges, or work items.
    Enumeration,
    /// Evaluate properties, calls, or clause bodies.
    Evaluation,
    /// Enumerate or draw simulation traces and collect coverage.
    SimulationDraw,
    /// Retain full simulation traces and findings.
    SimulationTraceProjection,
    /// Complete reference conversion and byte admission for a simulation item.
    SimulationReferenceOutput,
    /// Construct and prepare the EN-5 exact probabilistic product.
    ExactProductConstruction,
    /// Evaluate repeated sparse transition rows against the current vector.
    SparseRepeatedMatrix,
    /// Solve the EN-5 exact probabilistic product.
    ExactRationalSolve,
    /// Produce the EN-5 probability certificate or witness evidence.
    ExactEvidence,
    /// Establish an ordinary EN-5 answer through candidate construction or validation.
    ExactValidation,
    /// Build exact identities and deterministic ordering.
    IdentityOrder,
    /// Deduplicate and merge candidate or edge results.
    Merge,
    /// Evaluate invariant or other property obligations.
    Property,
    /// Retain parent, witness, or counterexample paths.
    ParentRetention,
    /// Move work or payloads across process or device boundaries.
    Transfer,
    /// Settle route results into their owner outcome.
    Settlement,
    /// Encode or write output artifacts.
    Serialization,
    /// Independently check a certificate or replay a witness.
    IndependentChecking,
}

/// Time observed for one named phase. Intervals can overlap.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PhaseObservation {
    /// Phase of the request or engine route.
    pub phase: Phase,
    /// Elapsed nanoseconds measured for this phase.
    pub elapsed_ns: u128,
    /// Whether this interval can overlap another recorded phase.
    pub may_overlap: bool,
}

/// Counts at the request and backend seams, in original request order.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RouteCounters {
    /// Items for which a route attempt began, when the seam observes attempts.
    pub attempted: Metric<u64>,
    /// Items admitted far enough to select a route, when admission is observed.
    pub admitted: Metric<u64>,
    /// Items with a concrete route selected during negotiation.
    pub selected: u64,
    /// Items for which the selected route returned an execution result.
    pub executed: Metric<u64>,
    /// Items that fell back to a distinct route after selection.
    pub fallbacks: Metric<u64>,
}

/// Engine work and resource counts. Each unavailable metric carries a reason.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct WorkCounters {
    /// Raw candidates generated before duplicate suppression.
    pub candidates: Metric<u64>,
    /// Edges or results accepted by the engine.
    pub edges: Metric<u64>,
    /// Distinct states or products retained by the engine.
    pub distinct_states: Metric<u64>,
    /// States retained in a temporal or compositional product.
    pub product_states: Metric<u64>,
    /// Duplicate candidate or edge count.
    pub duplicates: Metric<u64>,
    /// Completed raw expansions by emitted-successor width. The final bin is an overflow bin.
    pub width_histogram: Metric<Vec<u64>>,
    /// Materialized semantic values or states.
    pub materializations: Metric<u64>,
    /// Logical storage or work charged by the owning limit system.
    pub logical_charges: Metric<u64>,
    /// Number of worker threads the route actually used.
    pub workers_used: Metric<u64>,
    /// Allocation requests from a separately instrumented allocation run.
    pub allocation_requests: Metric<u64>,
    /// Peak live allocation bytes, distinct from process RSS and logical charge.
    pub peak_live_allocation_bytes: Metric<u64>,
    /// Peak process resident set size for the complete request.
    pub process_peak_rss_bytes: Metric<u64>,
    /// Retained state bytes reported by the engine, when available.
    pub stored_state_bytes: Metric<u64>,
    /// Encoded witness or certificate evidence bytes.
    pub evidence_bytes: Metric<u64>,
}

impl WorkCounters {
    /// Adapt the explicit engine's existing probe without adding another
    /// counter path. Fields that probe does not expose stay explicitly absent.
    #[cfg(feature = "engine-probe")]
    pub fn from_explicit_engine_probe(
        snapshot: fsl_engine_explicit::model_check::ModelCheckProbeSnapshot,
    ) -> Self {
        let unavailable = |reason: &str| Metric::NotMeasured {
            reason: reason.to_owned(),
        };
        Self {
            candidates: unavailable(
                "the explicit probe counts candidate-budget units and emitted successors separately from raw candidate attempts",
            ),
            edges: unavailable("the explicit probe does not count accepted unique edges"),
            distinct_states: Metric::Observed {
                value: snapshot.distinct_model_keys,
            },
            product_states: Metric::Observed {
                value: snapshot.product_states,
            },
            duplicates: unavailable("the explicit probe does not expose a duplicate count"),
            width_histogram: if snapshot.model_expansions == 0 {
                not_measured("the probe observed no completed raw expansion")
            } else {
                Metric::Observed {
                    value: snapshot.successor_widths.to_vec(),
                }
            },
            materializations: unavailable("the explicit probe does not expose materializations"),
            logical_charges: Metric::NotMeasured {
                reason: "the pre-denial stored-state counter is not a complete logical-charge receipt"
                    .to_owned(),
            },
            workers_used: unavailable("the probe snapshot has no worker receipt"),
            allocation_requests: unavailable("allocation instrumentation is separate"),
            peak_live_allocation_bytes: unavailable("allocation instrumentation is separate"),
            process_peak_rss_bytes: unavailable("process RSS is sampled separately"),
            stored_state_bytes: Metric::NotMeasured {
                reason: "the probe counts bytes before candidate denial and misses liveness retained sites"
                    .to_owned(),
            },
            evidence_bytes: unavailable("the model-check probe has no evidence writer count"),
        }
    }
}

/// Outcome and first refusal from one request observation.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum RunOutcome {
    /// The complete exact request finished with its declared positive verdict.
    Success,
    /// The complete exact request found its declared counterexample.
    Violation,
    /// The request was refused before an answer.
    Refused {
        /// Stable typed refusal or stop code.
        code: String,
        /// Exact source or request locus, when available.
        locus: Metric<String>,
    },
    /// The selected route does not support this construct or backend.
    Unsupported {
        /// Stable unsupported code.
        code: String,
        /// Original source or request locus, when available.
        locus: Metric<String>,
    },
    /// The run ended without a complete verdict.
    Incomplete {
        /// Stable stop or incomplete code.
        code: String,
        /// Original source or request locus, when available.
        locus: Metric<String>,
    },
    /// The run failed before a typed product outcome was available.
    Error {
        /// Stable failure kind or process exit category.
        code: String,
    },
}

/// Reproducible build identity for FSL and the benchmark harness.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BuildIdentity {
    /// FSL source revision.
    pub fsl_revision: String,
    /// Benchmark harness source revision.
    pub harness_revision: String,
    /// Locked dependency graph identity.
    pub lockfile_sha256: String,
    /// Compiler identity, including its version.
    pub toolchain: String,
    /// Release, debug, or custom profile details.
    pub build_profile: String,
}

/// Host conditions recorded alongside wall and work measurements.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct HostConditions {
    /// Operating-system and kernel identity.
    pub operating_system: String,
    /// Processor model.
    pub cpu: String,
    /// One-minute load before the run, as a decimal string for portability.
    pub load_before: Metric<String>,
    /// One-minute load after the run, as a decimal string for portability.
    pub load_after: Metric<String>,
    /// Other active benchmark or build clients.
    pub competing_clients: Metric<Vec<String>>,
}

/// One raw per-process benchmark observation.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RunRecord {
    /// Stable schema marker.
    pub schema: String,
    /// Versioned wire schema revision.
    pub version: u16,
    /// Unique observation id within its paired collection.
    pub observation_id: String,
    /// Corpus row id; never a subjective feature-overlap label.
    pub corpus_row: String,
    /// Explicit corpus family.
    pub family: CorpusFamily,
    /// Exact or fingerprint identity mode.
    pub identity_mode: IdentityMode,
    /// Instrumentation was separated from ordinary wall runs.
    pub instrumentation: Instrumentation,
    /// Fresh or reused process and cold or warm request.
    pub execution_mode: ExecutionMode,
    /// Random seed, when the workload uses one.
    pub seed: Metric<u64>,
    /// Source and build identity.
    pub build: BuildIdentity,
    /// Machine and concurrent-load metadata.
    pub host: HostConditions,
    /// Selected and actually executed routes, counted independently.
    pub routes: RouteCounters,
    /// Name of the backend negotiated before execution.
    pub selected_backend: Metric<String>,
    /// Name of the backend with an execution receipt.
    pub executed_backend: Metric<String>,
    /// Engine counters from the route that actually executed.
    pub work: WorkCounters,
    /// Work enclosed by the wall interval.
    pub wall_scope: WallScope,
    /// Elapsed wall time for `wall_scope`.
    pub request_wall_ns: u128,
    /// Critical-path duration, excluding only explicitly overlapping waits.
    pub critical_path_ns: Metric<u128>,
    /// Named phase observations; do not sum overlapping intervals.
    pub phases: Vec<PhaseObservation>,
    /// Structured result and original first refusal, if any.
    pub outcome: RunOutcome,
    /// Exact encoded output artifact size.
    pub artifact_bytes: Metric<u64>,
}

impl RunRecord {
    /// The public schema marker every producer writes.
    pub const SCHEMA: &'static str = "fsl-bench/run-record";
    /// The schema revision that requires an explicit wall scope.
    pub const VERSION: u16 = 3;

    /// Whether this record uses this implementation's schema version.
    pub fn is_current_schema(&self) -> bool {
        self.schema == Self::SCHEMA && self.version == Self::VERSION
    }
}

/// One baseline/candidate pair from the same alternating session.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PairedObservation {
    /// One baseline record id.
    pub baseline_observation: String,
    /// One candidate record id from the same host and round.
    pub candidate_observation: String,
    /// Candidate minus baseline wall time, in nanoseconds.
    pub paired_difference_ns: i128,
    /// Whether this pair completed the exact verdict obligation.
    pub exact_obligation_completed: bool,
}

/// Aggregate facts computed only from raw observations in one session.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PairedSummary {
    /// Observation ids in the same-session baseline set.
    pub baseline_observations: Vec<String>,
    /// Observation ids in the same-session candidate set.
    pub candidate_observations: Vec<String>,
    /// Median wall time for the baseline side, in nanoseconds.
    pub baseline_median_ns: u128,
    /// Baseline interquartile range, in nanoseconds.
    pub baseline_iqr_ns: u128,
    /// Median wall time for the candidate side, in nanoseconds.
    pub candidate_median_ns: u128,
    /// Candidate interquartile range, in nanoseconds.
    pub candidate_iqr_ns: u128,
    /// Paired observations from the same alternating session.
    pub pairs: Vec<PairedObservation>,
    /// Session noise measured from this same session.
    pub session_noise_ppm: u32,
    /// Number of timeouts, refusals, unsupported cases, and other censored
    /// negative runs retained in this summary.
    pub censored_negatives: u64,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn initial_probe_census_is_stable_and_does_not_invent_observations() {
        let rows = initial_prepared_probe_census();
        assert_eq!(rows.len(), 7);
        assert_eq!(
            rows.iter().map(|row| row.id.as_str()).collect::<Vec<_>>(),
            [
                "synthetic-probe/mc/state_graph/objects-2/values-2",
                "synthetic-probe/mc/state_graph_symmetric/objects-3/values-3",
                "synthetic-probe/mc/safety/objects-2/values-2",
                "synthetic-probe/mc/liveness/objects-2/values-2",
                "synthetic-probe/mc/frame_candidates/fields-2/range-1",
                "synthetic-probe/mc/observation/records-1",
                "synthetic-probe/package/read/models-1",
            ]
        );
        assert!(rows.iter().all(|row| row.family == CorpusFamily::Synthetic));
        let obligations = rows
            .iter()
            .map(|row| match &row.verdict_obligation {
                Metric::Observed { value } => value.as_str(),
                _ => panic!("inventory row declares an exact verdict obligation"),
            })
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(
            obligations.len(),
            7,
            "each census row has a distinct exact obligation"
        );
        assert!(rows
            .iter()
            .all(|row| matches!(&row.baseline_wall_share_ppm, Metric::NotMeasured { .. })));
        assert!(rows
            .iter()
            .all(|row| matches!(&row.selected_backend, Metric::NotMeasured { .. })));
        assert!(rows
            .iter()
            .all(|row| matches!(&row.executed_backend, Metric::NotMeasured { .. })));

        let encoded = serde_json::to_value(rows).expect("census serializes");
        assert_eq!(encoded.as_array().expect("array").len(), 7);
        assert_eq!(
            encoded[1]["id"],
            "synthetic-probe/mc/state_graph_symmetric/objects-3/values-3"
        );
        assert_eq!(encoded[3]["verdict_obligation"]["availability"], "observed");
        assert_eq!(
            encoded[2]["verdict_obligation"]["value"],
            "the two-object, two-value safety product reports 4 product states and 8 edges and returns Holds"
        );
        assert_eq!(
            encoded[3]["verdict_obligation"]["value"],
            "the two-object, two-value weak-fair liveness product reports 12 product states and 28 edges and returns Holds"
        );
        assert_eq!(
            encoded[6]["selected_backend"]["availability"],
            "not_measured"
        );
    }

    #[test]
    fn missing_engine_metrics_are_not_serialized_as_zero() {
        let work = WorkCounters {
            candidates: Metric::Observed { value: 10 },
            edges: Metric::Observed { value: 8 },
            distinct_states: Metric::Observed { value: 5 },
            product_states: Metric::Observed { value: 0 },
            duplicates: Metric::Observed { value: 2 },
            width_histogram: Metric::NotMeasured {
                reason: "this route exposes no frontier histogram".to_owned(),
            },
            materializations: Metric::NotMeasured {
                reason: "the engine does not expose materialization counts".to_owned(),
            },
            logical_charges: Metric::NotMeasured {
                reason: "not exposed by this entry point".to_owned(),
            },
            workers_used: Metric::Observed { value: 1 },
            allocation_requests: Metric::NotMeasured {
                reason: "allocation instrumentation was disabled".to_owned(),
            },
            peak_live_allocation_bytes: Metric::NotMeasured {
                reason: "allocation instrumentation was disabled".to_owned(),
            },
            process_peak_rss_bytes: Metric::NotMeasured {
                reason: "process RSS was not sampled for this unit fixture".to_owned(),
            },
            stored_state_bytes: Metric::NotMeasured {
                reason: "the engine does not expose stored state bytes".to_owned(),
            },
            evidence_bytes: Metric::NotMeasured {
                reason: "this engine unit fixture emits no evidence artifact".to_owned(),
            },
        };

        let encoded = serde_json::to_value(work).expect("work counters serialize");
        assert_eq!(encoded["candidates"]["value"], 10);
        assert_eq!(encoded["width_histogram"]["availability"], "not_measured");
        assert_eq!(encoded["width_histogram"]["value"], serde_json::Value::Null);
    }

    #[cfg(feature = "engine-probe")]
    #[test]
    fn explicit_probe_does_not_promote_pre_denial_bytes_to_storage_or_charges() {
        let snapshot = fsl_engine_explicit::model_check::ModelCheckProbeSnapshot {
            stored_state_bytes: 64,
            ..Default::default()
        };
        let work = WorkCounters::from_explicit_engine_probe(snapshot);
        let Metric::NotMeasured {
            reason: logical_charge_reason,
        } = work.logical_charges
        else {
            panic!("pre-denial bytes do not establish logical charges");
        };
        let Metric::NotMeasured {
            reason: stored_bytes_reason,
        } = work.stored_state_bytes
        else {
            panic!("pre-denial bytes are not a retained-storage receipt");
        };
        assert_ne!(logical_charge_reason, stored_bytes_reason);
    }

    #[test]
    fn route_selection_and_execution_are_distinct_fields() {
        let snapshot = AnalyzeRouteSnapshot {
            echoed_items: 2,
            selected_items: 1,
            executed_items: Metric::NotMeasured {
                reason: "route execution receipts are not available at this seam".to_owned(),
            },
        };
        let counts = snapshot.route_counters();

        let encoded = serde_json::to_value(counts).expect("route counts serialize");
        assert_eq!(encoded["attempted"]["availability"], "not_measured");
        assert_eq!(encoded["admitted"]["availability"], "not_measured");
        assert_eq!(encoded["selected"], 1);
        assert_eq!(encoded["executed"]["availability"], "not_measured");
        assert_eq!(encoded["fallbacks"]["availability"], "not_measured");
    }

    #[test]
    fn record_schema_is_versioned_and_refuses_unknown_fields() {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct VersionedSchema {
            schema: String,
            version: u16,
        }

        let current: VersionedSchema = serde_json::from_value(serde_json::json!({
            "schema": RunRecord::SCHEMA,
            "version": RunRecord::VERSION,
        }))
        .expect("current discriminator decodes");
        assert_eq!(current.schema, RunRecord::SCHEMA);
        assert_eq!(current.version, RunRecord::VERSION);

        let extra = serde_json::from_value::<VersionedSchema>(serde_json::json!({
            "schema": RunRecord::SCHEMA,
            "version": RunRecord::VERSION,
            "work": {},
        }));
        assert!(
            extra.is_err(),
            "unknown fields cannot silently change the schema"
        );
    }
}

/// Counters visible at `with_analyze_execution`'s passive post-intake seam.
///
/// This snapshot does not run a provider or infer execution from a selected
/// backend. The command API exposes echoed request entries, including
/// pre-negotiation refusals, and the negotiated provider list, but it does not
/// expose attempted or admitted counts or a per-item execution receipt.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct AnalyzeRouteSnapshot {
    /// Request entries echoed by selection, including pre-negotiation refusals.
    pub echoed_items: u64,
    /// Items with a negotiated backend at the observation seam.
    pub selected_items: u64,
    /// Execution receipts are unavailable before the one-shot continuation runs.
    pub executed_items: Metric<u64>,
}

/// One observed entry into native Analyze item work.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NativeInvocationReceipt {
    /// Original request item position.
    pub request_index: u64,
    /// Backend identity at native invocation entry.
    pub backend: String,
}

/// Native invocation receipts observed during one opt-in command execution.
/// These receipts do not imply that native work completed or that a provider ran.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NativeInvocationObservation {
    /// Passive selection snapshot taken before execution.
    pub selection: AnalyzeRouteSnapshot,
    /// Native work entry events in original callback order.
    pub invocations: Vec<NativeInvocationReceipt>,
}

impl AnalyzeRouteSnapshot {
    /// Take a passive snapshot from the same selection used by command execution.
    ///
    /// This must run inside `fsl_command::command::with_analyze_execution`'s
    /// callback. It only reads the echoed request entries and selected providers.
    pub fn from_selection(
        selection: &fsl_analyze::analyze::document::AnalyzeSelection<'_>,
    ) -> Self {
        let echoed_items =
            u64::try_from(selection.requests().len()).expect("request item count fits in u64");
        let selected_items = u64::try_from(selection.indexed_providers().count())
            .expect("selected item count fits in u64");
        Self {
            echoed_items,
            selected_items,
            executed_items: Metric::NotMeasured {
                reason: "the passive pre-execution API exposes no per-item execution receipt"
                    .to_owned(),
            },
        }
    }

    /// Represent the observed route prefix in a full run record.
    pub fn route_counters(&self) -> RouteCounters {
        RouteCounters {
            attempted: Metric::NotMeasured {
                reason: "the selection callback starts after intake and exposes no attempt count"
                    .to_owned(),
            },
            admitted: Metric::NotMeasured {
                reason:
                    "selection echoes include pre-negotiation refusals and expose no admitted count"
                        .to_owned(),
            },
            selected: self.selected_items,
            executed: self.executed_items.clone(),
            fallbacks: Metric::NotMeasured {
                reason: "the passive Analyze API exposes no fallback receipt".to_owned(),
            },
        }
    }
}

/// Execute an existing command once while collecting its native-entry events.
/// The original command result is returned unchanged alongside the separate
/// observation; invocation does not imply provider execution or completion.
pub fn execute_observing_native(
    execution: fsl_command::command::AnalyzeExecution<'_>,
) -> (
    std::result::Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>>,
    NativeInvocationObservation,
) {
    let selection = AnalyzeRouteSnapshot::from_selection(execution.selection());
    let mut invocations = Vec::new();
    let result = execution.execute_observing_native(&mut |invocation| {
        invocations.push(NativeInvocationReceipt {
            request_index: u64::try_from(invocation.request_index.get())
                .expect("request index fits in u64"),
            backend: invocation.backend.to_string(),
        });
    });
    (
        result,
        NativeInvocationObservation {
            selection,
            invocations,
        },
    )
}
