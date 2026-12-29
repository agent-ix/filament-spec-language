// SPDX-License-Identifier: AGPL-3.0-or-later

use std::cell::Cell;
use std::collections::BTreeMap;
use std::time::{Duration, Instant};

use filament_eval::{CallFailure, FamilyOutcome, StopAtStep, StopRecord};
use filament_exact::{
    Bounds, Cancel, CancelCause, Integer, LimitKind, Outcome, Refusal, SemanticStop, Stop,
    StorageBudget, StorageClass, ValueLimits, ValueType,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::execution::{PrepareLimits, PrepareSteps};
use fsl_eval::value::{
    evaluate_clause_observing_named_sum, CheckedPackageEvaluation, ClauseEvaluation, IntegerColumn,
    NamedSumObserver, NamedSumSite,
};
use fsl_foundation::QualifiedName;
use fsl_jit::evaluate_clause_with_population_columns;
use fsl_package::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::{ObservedRead, ReadLog};
use fsl_semantics::model::observation::{
    admit_observations, AdmissionFailure, AdmittedObservations, AnchorKind, ClauseFacts,
    ClauseSelection, ClauseSelectionInput, DocumentProvision, DocumentRef, ObservationLimits,
    Provisions, SelectedAnchor, SelectedObject,
};
use ix_trace_rs::trace;
use serde_json::json;

use crate::common::{
    fixture_bounds, fixture_storage, name, rendered, with_ctx, with_native_deadline, Rendered,
    ROOMY,
};

#[path = "../../../fsl-semantics/tests/support/named_population.rs"]
mod fixture;
#[path = "named_object_sum/prepared_campaign.rs"]
mod prepared_campaign;
#[path = "named_object_sum/population_coverage.rs"]
mod population_coverage;

struct Assessment {
    package: CheckedPackage,
    model: ModelPackageInput,
}

const CLAUSE: &str = "TotalIs4096";
const MEASUREMENT_PAIRS: usize = 11;

struct Snapshot {
    document: DocumentRef,
    documents: DocumentProvision,
}

impl Assessment {
    fn new() -> Self {
        Self::with_expression("sum<Total>(o in M::counters : o.v) = 4096")
    }

    fn with_expression(expression: &str) -> Self {
        Self::with_population_bound(expression, 4096, "Counter")
    }

    fn with_population_bound(expression: &str, maximum: usize, receiver_type: &str) -> Self {
        let maximum_total = maximum.checked_mul(2).unwrap();
        let declaration = format!(
            "bound B on M::counters [{maximum}]\n\
             type Total = Int[0, {maximum_total}];\n\
             invariant TotalIs4096 using v on M::{receiver_type} at current {{ {expression} }}"
        );
        let checked =
            fixture::check_with_checker(false, "", &declaration, |declarations, evaluator| {
                declarations.check(CheckMode::Kernel, CheckingLimits::default(), evaluator)
            })
            .expect("a real named population and its checked clauses");
        Self {
            package: CheckedPackage::link(checked.graph),
            model: checked.packages,
        }
    }

    fn admit(
        &self,
        clause_name: &str,
        rows: usize,
        missing: Option<usize>,
        complete: bool,
    ) -> Result<AdmittedObservations, AdmissionFailure> {
        self.admit_snapshot(clause_name, &Snapshot::new(rows, missing, complete))
    }

    fn admit_snapshot(
        &self,
        clause_name: &str,
        snapshot: &Snapshot,
    ) -> Result<AdmittedObservations, AdmissionFailure> {
        self.admit_snapshot_under(
            clause_name,
            snapshot,
            ("counters", "r000000"),
            ObservationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
    }

    fn admit_snapshot_under(
        &self,
        clause_name: &str,
        snapshot: &Snapshot,
        receiver: (&str, &str),
        limits: ObservationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<AdmittedObservations, AdmissionFailure> {
        let graph = self.package.checker_record();
        let clause = graph.checked().state_clause(clause_name).unwrap();
        admit_observations(
            graph.checked().model_selections(),
            graph.scope().types(),
            &ClauseFacts {
                identity: clause.identity().clone(),
                kind: clause.kind(),
                context: clause.context().clone(),
                operation: None,
                operations: graph
                    .scope()
                    .operations()
                    .checked_copy(bounds, storage)
                    .unwrap(),
                named_populations: fsl_semantics::source::state_clause_named_reads(clause),
                read_members: None,
            },
            &self.model,
            ModelNormalizationLimits::default(),
            &Provisions {
                snapshots: &snapshot.documents,
                invocations: &BTreeMap::new(),
            },
            &ClauseSelection {
                name: clause_name.to_owned(),
                input: ClauseSelectionInput::Current {
                    snapshot: snapshot.document.clone(),
                    anchor: SelectedAnchor {
                        kind: AnchorKind::Handler,
                        name: "validate".to_owned(),
                    },
                    self_object: Some(SelectedObject {
                        population: PopulationKey::decode(fixture::ident(receiver.0)),
                        key: receiver.1.to_owned(),
                    }),
                },
            },
            limits,
            bounds,
            storage,
        )
    }
}

fn named_sum_site<'a>(assessment: &'a Assessment, path: &[usize]) -> NamedSumSite<'a> {
    fsl_plan::lower_named_integer_sum(
        assessment.package.checker_record(),
        CLAUSE,
        path,
        &mut PrepareSteps::new(&PrepareLimits::default(), &Cancel::new()),
    )
    .expect("the checked projection prepares")
    .expect("the selected node is a named integer sum")
}

#[derive(Default)]
struct FakeSumObserver {
    hits: Cell<usize>,
    projected: Cell<Option<i64>>,
    matched: Cell<bool>,
}

impl NamedSumObserver for FakeSumObserver {
    fn ineligible(&self) {
        self.hits.set(self.hits.get() + 1);
    }

    fn projected(&self, column: IntegerColumn<'_>, domain: &ValueType, limits: &ValueLimits) {
        self.hits.set(self.hits.get() + 1);
        let bounds = Bounds::new(*limits, Cancel::new());
        let total = column
            .subtotal(0..column.len())
            .and_then(|proof| column.exact_total(proof, domain, &bounds));
        self.projected.set(total);
    }

    fn settled(&self, value: &Integer) {
        self.matched.set(
            self.projected
                .get()
                .is_some_and(|total| Integer::from(total) == *value),
        );
    }
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2")]
#[test]
fn named_object_gpu_observes_only_the_bound_checked_occurrence() {
    let expression =
        "sum<Total>(o in M::counters : o.v) = 0 and sum<Total>(o in M::counters : o.v) = 4";
    let assessment = Assessment::with_expression(expression);
    let other = Assessment::with_expression(expression);
    let clause = name(CLAUSE);
    let first = named_sum_site(&assessment, &[0, 0]);
    let second = named_sum_site(&assessment, &[1, 0]);
    let crossed = named_sum_site(&other, &[0, 0]);
    assert_eq!(first.sum().location(), crossed.sum().location());
    let mut observations = assessment.admit(CLAUSE, 4, None, true).unwrap();
    let bounds = crate::common::bounds(ROOMY);
    let baseline_log = reset_read_log(&mut observations);
    let baseline = with_ctx(&bounds, None, |ctx| {
        assessment
            .package
            .evaluate_clause(&clause, &observations, ctx)
    })
    .unwrap();
    assert_eq!(baseline.completed_boolean(), Some(false));
    assert_counter_field_reads(&baseline_log, 4);
    for (site, reached) in [(first, true), (second, false), (crossed, false)] {
        let log = reset_read_log(&mut observations);
        let fake = FakeSumObserver::default();
        let actual = with_ctx(&bounds, None, |ctx| {
            evaluate_clause_observing_named_sum(
                &assessment.package,
                &clause,
                &observations,
                ctx,
                site,
                &fake,
            )
        })
        .unwrap();
        assert_eq!(fake.hits.get(), usize::from(reached));
        assert_eq!(fake.projected.get(), reached.then_some(4));
        assert_eq!(fake.matched.get(), reached);
        assert_eq!(actual.completed_boolean(), baseline.completed_boolean());
        assert_eq!(ordered_reads(&actual), ordered_reads(&baseline));
        assert_eq!(log.reads(), baseline_log.reads());
    }
}

fn two_sums() -> Assessment {
    Assessment::with_expression(
        "sum<Total>(o in M::counters : o.v) = 4 and sum<Total>(o in M::counters : o.v) = 4",
    )
}

fn later_stop_after_first_sum(
    assessment: &Assessment,
    observations: &mut AdmittedObservations,
) -> (StopAtStep, ClauseEvaluation, ReadLog) {
    let site = named_sum_site(assessment, &[0, 0]);
    let clause = name(CLAUSE);
    for step in 1..128 {
        let at = StopAtStep {
            step: std::num::NonZeroU64::new(step).unwrap(),
            cause: CancelCause::Requested,
        };
        let fake = FakeSumObserver::default();
        let log = reset_read_log(observations);
        let actual = with_ctx(&crate::common::bounds(ROOMY), Some(at), |ctx| {
            evaluate_clause_observing_named_sum(
                &assessment.package,
                &clause,
                observations,
                ctx,
                site,
                &fake,
            )
        })
        .unwrap();
        if !fake.matched.get() || actual.evaluation.stop.is_none() {
            continue;
        }
        let baseline_log = reset_read_log(observations);
        let baseline = with_ctx(&crate::common::bounds(ROOMY), Some(at), |ctx| {
            assessment
                .package
                .evaluate_clause(&clause, observations, ctx)
        })
        .unwrap();
        assert_eq!(actual.completed_boolean(), None);
        assert_eq!(actual.evaluation.stop, baseline.evaluation.stop);
        assert_eq!(actual.evaluation.location, baseline.evaluation.location);
        assert_eq!(ordered_reads(&actual), ordered_reads(&baseline));
        assert_eq!(log.reads(), baseline_log.reads());
        return (at, baseline, baseline_log);
    }
    panic!("the fixture must expose a native stop after the observed sum");
}

#[trace("FR-1077-AC-2", "FR-1077-AC-3")]
#[test]
fn named_object_gpu_observer_preserves_a_native_stop_after_the_sum() {
    let assessment = two_sums();
    let mut observations = assessment.admit(CLAUSE, 4, None, true).unwrap();
    later_stop_after_first_sum(&assessment, &mut observations);
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2", "FR-1077-AC-3")]
#[test]
#[ignore = "requires a qualified CUDA device"]
fn named_object_gpu_matches_native_on_cuda() {
    use fsl_gpu::{GpuDevice, GpuError};
    use fsl_gpu_plan::{IntegerSumError, NamedSumKernel, NamedSumLimits, NamedSumStatus};

    let assessment = Assessment::new();
    let name = name(CLAUSE);
    let cancel = Cancel::new();
    let lowered = NamedSumKernel::lower(
        assessment.package.checker_record(),
        CLAUSE,
        &[0],
        &mut PrepareSteps::new(&PrepareLimits::default(), &cancel),
    )
    .unwrap();
    let device = GpuDevice::probe().expect("the qualification host exposes CUDA");
    let limits = NamedSumLimits {
        invocations: 3,
        rows: 4096,
        host_bytes: 1 << 20,
        device_bytes: 1 << 20,
    };
    let mut probe = lowered.prepare(&device, limits, cancel.clone()).unwrap();
    let mut tiny = lowered
        .prepare(
            &device,
            NamedSumLimits {
                device_bytes: 1,
                ..limits
            },
            Cancel::new(),
        )
        .unwrap();
    let mut observations = assessment.admit(CLAUSE, 4096, None, true).unwrap();
    let bounds = crate::common::bounds(ROOMY);
    let baseline_log = reset_read_log(&mut observations);
    let baseline = with_ctx(&bounds, None, |ctx| {
        assessment
            .package
            .evaluate_clause(&name, &observations, ctx)
    })
    .unwrap();
    assert_eq!(baseline.completed_boolean(), Some(true));
    let compare = |native: ClauseEvaluation, log: &ReadLog| {
        assert_eq!(native.completed_boolean(), baseline.completed_boolean());
        assert_eq!(ordered_reads(&native), ordered_reads(&baseline));
        assert_eq!(
            native.evaluation.peak_live_occurrences,
            baseline.evaluation.peak_live_occurrences
        );
        assert_eq!(log.reads(), baseline_log.reads());
    };
    let log = reset_read_log(&mut observations);
    let actual = with_ctx(&bounds, None, |ctx| {
        probe.observe(&assessment.package, &name, &observations, ctx)
    });
    assert!(
        matches!(actual.probe, NamedSumStatus::NativeSumMatched(4096)),
        "{:?}",
        actual.probe
    );
    compare(actual.native.unwrap(), &log);

    let log = reset_read_log(&mut observations);
    let failed = with_ctx(&bounds, None, |ctx| {
        tiny.observe(&assessment.package, &name, &observations, ctx)
    });
    assert!(matches!(
        failed.probe,
        NamedSumStatus::Failed(IntegerSumError::Device(GpuError::DeviceMemoryLimit { .. }))
    ));
    compare(failed.native.unwrap(), &log);

    let at = Some(StopAtStep {
        step: std::num::NonZeroU64::new(150).unwrap(),
        cause: CancelCause::Requested,
    });
    let baseline_log = reset_read_log(&mut observations);
    let baseline = with_ctx(&crate::common::bounds(ROOMY), at, |ctx| {
        assessment
            .package
            .evaluate_clause(&name, &observations, ctx)
    })
    .unwrap();
    let log = reset_read_log(&mut observations);
    let stopped = with_ctx(&crate::common::bounds(ROOMY), at, |ctx| {
        probe.observe(&assessment.package, &name, &observations, ctx)
    });
    assert!(matches!(
        stopped.probe,
        NamedSumStatus::ProjectedMatch(4096)
    ));
    let stopped = stopped.native.unwrap();
    assert!(stopped.evaluation.stop.is_some());
    assert_eq!(stopped.evaluation.stop, baseline.evaluation.stop);
    assert_eq!(stopped.evaluation.location, baseline.evaluation.location);
    assert_eq!(ordered_reads(&stopped), ordered_reads(&baseline));
    assert_eq!(log.reads(), baseline_log.reads());

    cancel.cancel(CancelCause::Requested);
    let log = reset_read_log(&mut observations);
    let cancelled = with_ctx(&bounds, None, |ctx| {
        probe.observe(&assessment.package, &name, &observations, ctx)
    });
    assert!(matches!(
        cancelled.probe,
        NamedSumStatus::Cancelled(CancelCause::Requested)
    ));
    compare(cancelled.native.unwrap(), &log);
    let log = reset_read_log(&mut observations);
    let exhausted = with_ctx(&bounds, None, |ctx| {
        probe.observe(&assessment.package, &name, &observations, ctx)
    });
    assert!(matches!(exhausted.probe, NamedSumStatus::InvocationLimit));
    compare(exhausted.native.unwrap(), &log);

    let assessment = two_sums();
    let mut observations = assessment.admit(CLAUSE, 4, None, true).unwrap();
    let (at, baseline, baseline_log) = later_stop_after_first_sum(&assessment, &mut observations);
    let independent = Cancel::new();
    let mut later_probe = NamedSumKernel::lower(
        assessment.package.checker_record(),
        CLAUSE,
        &[0, 0],
        &mut PrepareSteps::new(&PrepareLimits::default(), &independent),
    )
    .unwrap()
    .prepare(&device, limits, independent)
    .unwrap();
    let log = reset_read_log(&mut observations);
    let report = with_ctx(&crate::common::bounds(ROOMY), Some(at), |ctx| {
        later_probe.observe(&assessment.package, &name, &observations, ctx)
    });
    assert!(
        matches!(report.probe, NamedSumStatus::ProjectedMatch(4)),
        "{:?}",
        report.probe
    );
    let native = report.native.unwrap();
    assert_eq!(native.completed_boolean(), None);
    assert!(native.evaluation.stop.is_some());
    assert_eq!(native.evaluation.stop, baseline.evaluation.stop);
    assert_eq!(native.evaluation.location, baseline.evaluation.location);
    assert_eq!(ordered_reads(&native), ordered_reads(&baseline));
    assert_eq!(log.reads(), baseline_log.reads());
}

impl Snapshot {
    fn new(rows: usize, missing: Option<usize>, complete: bool) -> Self {
        let ident = fixture::ident;
        let identity = format!(
            "current-{rows}-{}-{}",
            if complete { "complete" } else { "partial" },
            missing.map_or_else(|| "all-fields".to_owned(), |row| format!("missing-v-{row}"))
        );
        let objects: Vec<_> = (0..rows).map(|row| Self::counter(row, missing)).collect();
        let bytes = serde_json::to_vec(&json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": identity},
            "observation": "current",
            "anchor": {"kind": "handler", "name": "validate"},
            "model": {"identity": fixture::PACKAGE},
            "populations": [
                {"population": ident("counters"), "complete": complete, "objects": objects},
                {"population": ident("widgets"), "complete": true, "objects": []},
                {"population": ident("watchers"), "complete": true, "objects": []},
                {"population": ident("others"), "complete": true, "objects": []}
            ]
        }))
        .unwrap();
        Self::from_original_bytes(identity, bytes)
    }

    fn counter(row: usize, missing: Option<usize>) -> serde_json::Value {
        let mut fields = json!({"link": {"absent": {}}});
        if missing != Some(row) {
            fields["v"] = json!({"integer": if row % 2 == 0 { "2" } else { "0" }});
        }
        json!({"key": format!("r{row:06}"), "type": fixture::ident("Counter"), "fields": fields})
    }

    // Emit one bounded original snapshot without retaining a JSON tree for
    // its rows. The independently selected Widget also exists for zero rows.
    fn with_widget_receiver(
        rows: impl ExactSizeIterator<Item = usize>,
        complete: bool,
        byte_ceiling: usize,
    ) -> Self {
        let identity = format!("current-widget-receiver-{}-{complete}", rows.len());
        let ident = fixture::ident;
        let mut bytes = serde_json::to_vec(&json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": identity},
            "observation": "current",
            "anchor": {"kind": "handler", "name": "validate"},
            "model": {"identity": fixture::PACKAGE},
        }))
        .unwrap();
        assert_eq!(bytes.pop(), Some(b'}'));
        bytes.extend_from_slice(br#","populations":[{"complete":"#);
        serde_json::to_writer(&mut bytes, &complete).unwrap();
        bytes.extend_from_slice(br#","population":"#);
        serde_json::to_writer(&mut bytes, &ident("counters")).unwrap();
        bytes.extend_from_slice(br#","objects":["#);
        for (index, row) in rows.enumerate() {
            if index != 0 {
                bytes.push(b',');
            }
            serde_json::to_writer(&mut bytes, &Self::counter(row, None)).unwrap();
            assert!(bytes.len() <= byte_ceiling);
        }
        bytes.extend_from_slice(b"]},");
        for (index, population) in ["widgets", "watchers", "others"].into_iter().enumerate() {
            if index != 0 {
                bytes.push(b',');
            }
            let objects = if population == "widgets" {
                vec![json!({"key":"w1","type":ident("Widget"),"fields":{}})]
            } else {
                Vec::new()
            };
            serde_json::to_writer(
                &mut bytes,
                &json!({"population": ident(population), "complete": true, "objects": objects}),
            )
            .unwrap();
        }
        bytes.extend_from_slice(b"]}");
        assert!(bytes.len() <= byte_ceiling);
        Self::from_original_bytes(identity, bytes)
    }

    fn from_original_bytes(identity: String, bytes: Vec<u8>) -> Self {
        let document = DocumentRef {
            authority: "test".to_owned(),
            identity,
        };
        Self {
            documents: BTreeMap::from([(document.clone(), bytes)]),
            document,
        }
    }
}

fn attach_read_log(mut observations: AdmittedObservations) -> (AdmittedObservations, ReadLog) {
    let log = reset_read_log(&mut observations);
    (observations, log)
}

fn reset_read_log(observations: &mut AdmittedObservations) -> ReadLog {
    let log = ReadLog::new();
    let current = observations.current.as_mut().unwrap();
    current.environment = current.environment.clone().with_read_log(log.clone());
    log
}

fn ordered_reads(evaluation: &ClauseEvaluation) -> Vec<String> {
    evaluation
        .reads()
        .iter()
        .map(|read| format!("{read:?}"))
        .collect()
}

#[derive(Clone, Copy)]
struct SampleTimes {
    admission: Option<Duration>,
    evaluation: Duration,
    output: Duration,
    total: Duration,
    observer_verified: Option<bool>,
    observer_projected: Option<i64>,
}

#[derive(Debug, PartialEq)]
struct SampleEvidence {
    completed: Option<bool>,
    result: Rendered,
    stop: Option<Box<StopRecord>>,
    receiver: Option<String>,
    ordered_reads: Vec<String>,
    object_reads: Vec<ObservedRead>,
    output_bytes: Vec<u8>,
}

impl SampleTimes {
    fn report(self, output_bytes: usize) -> serde_json::Value {
        json!({
            "admission_ns": self.admission.map(|elapsed| elapsed.as_nanos()),
            "evaluation_ns": self.evaluation.as_nanos(),
            "output_ns": self.output.as_nanos(),
            "wall_through_output_ns": self.total.as_nanos(),
            "output_bytes": output_bytes,
            "observer_projection": self.observer_projected,
            "observer_verified": self.observer_verified,
        })
    }
}

fn measure(
    assessment: &Assessment,
    clause: &QualifiedName,
    snapshot: &Snapshot,
    reused: Option<&mut AdmittedObservations>,
    proof_site: Option<NamedSumSite<'_>>,
) -> (SampleTimes, SampleEvidence) {
    let start = Instant::now();
    let mut fresh;
    let (observations, admission) = match reused {
        Some(observations) => (observations, None),
        None => {
            fresh = assessment
                .admit_snapshot(CLAUSE, snapshot)
                .expect("the complete snapshot admits");
            (&mut fresh, Some(start.elapsed()))
        }
    };

    let evaluation_start = Instant::now();
    let log = reset_read_log(observations);
    let bounds = crate::common::bounds(ROOMY);
    let (evaluated, observer_verified, observer_projected) = with_ctx(&bounds, None, |ctx| {
        if let Some(site) = proof_site {
            let report = evaluate_clause_with_population_columns(
                &assessment.package,
                clause,
                observations,
                ctx,
                site,
                &Cancel::new(),
            );
            (report.native, report.verified, report.projected)
        } else {
            (
                assessment
                    .package
                    .evaluate_clause(clause, observations, ctx),
                None,
                None,
            )
        }
    });
    let evaluation = evaluation_start.elapsed();

    let output_start = Instant::now();
    let evidence = capture_evidence(snapshot, observations, &log, evaluated);
    (
        SampleTimes {
            admission,
            evaluation,
            output: output_start.elapsed(),
            total: start.elapsed(),
            observer_verified,
            observer_projected,
        },
        evidence,
    )
}

fn capture_evidence(
    snapshot: &Snapshot,
    observations: &AdmittedObservations,
    log: &ReadLog,
    evaluated: Result<ClauseEvaluation, CallFailure>,
) -> SampleEvidence {
    let completed = evaluated
        .as_ref()
        .ok()
        .and_then(ClauseEvaluation::completed_boolean);
    let receiver = evaluated
        .as_ref()
        .ok()
        .map(|result| format!("{:?}", result.receiver_path()));
    let ordered_reads = evaluated
        .as_ref()
        .ok()
        .map(ordered_reads)
        .unwrap_or_default();
    let object_reads = log.reads();
    let rendered = rendered(evaluated.map(|result| result.evaluation));
    let view = observations.current.as_ref().expect("a current snapshot");
    assert_eq!(view.identity, snapshot.document);
    let population = PopulationKey::decode(fixture::ident("counters"));
    let declaration = view
        .environment
        .population_node(&population)
        .expect("the population identity was admitted");
    let identity = |key| {
        fsl_foundation::node_wire::node_key_to_json(key, fixture_bounds(), fixture_storage())
            .expect("the fixture's admitted structural identity encodes")
    };
    let output = json!({
        "clause": identity(&observations.clause),
        "view": {
            "authority": view.identity.authority,
            "identity": view.identity.identity,
            "population": fixture::ident("counters"),
            "declaration": identity(declaration),
            "complete": view.environment.population_complete(&population),
            "objects": observations.usage.objects,
            "document_bytes": observations.usage.document_bytes,
            "admitted_values": observations.usage.values,
        },
        "completed": completed,
        "value_or_refusal": rendered.result.to_string(),
        "stop": rendered.stop.as_ref().map(|stop| format!("{stop:?}")),
        "receiver": receiver,
        "ordered_claim_reads": ordered_reads,
        "canonical_object_reads": object_reads.iter().map(|read| format!("{read:?}")).collect::<Vec<_>>(),
    });
    let output_bytes = fsl_foundation::canonical_json::encode_value(&output)
        .expect("the benchmark's matched native evidence projection encodes");
    SampleEvidence {
        completed,
        result: rendered.result,
        stop: rendered.stop,
        receiver,
        ordered_reads,
        object_reads,
        output_bytes,
    }
}

fn write_measurement(report: &serde_json::Value) {
    let bytes = fsl_foundation::canonical_json::encode_value(report)
        .expect("the population measurement encodes");
    if let Some(path) = std::env::var_os("FSL_POPULATION_MEASUREMENT_OUT") {
        std::fs::write(path, bytes).expect("write the population measurement artifact");
    } else if report["format"] == "fsl-population-native-observer-failure/1"
        || report["format"] == "fsl-population-prepared-view-failure/1"
    {
        eprintln!("{}", String::from_utf8(bytes).unwrap());
    } else {
        eprintln!(
            "set FSL_POPULATION_MEASUREMENT_OUT to retain the paired timing and evidence rows"
        );
    }
}

fn require_sample(
    context: serde_json::Value,
    native: &(SampleTimes, SampleEvidence),
    arm: &(SampleTimes, SampleEvidence),
) {
    let (reference_times, reference) = native;
    let (times, actual) = arm;
    let equal = actual == reference;
    if equal && times.observer_verified != Some(false) {
        return;
    }
    write_measurement(&json!({
        "format": "fsl-population-native-observer-failure/1",
        "context": context,
        "same_typed_result_and_output_bytes": equal,
        "reference": {
            "measurement": reference_times.report(reference.output_bytes.len()),
            "evidence_json": std::str::from_utf8(&reference.output_bytes).unwrap(),
        },
        "arm": {
            "measurement": times.report(actual.output_bytes.len()),
            "evidence_json": std::str::from_utf8(&actual.output_bytes).unwrap(),
        },
    }));
    panic!("population observer control failed, see retained arm and reference evidence");
}

fn wall_distribution(mut walls: Vec<u128>) -> serde_json::Value {
    walls.sort_unstable();
    let lower_quartile = walls[walls.len() / 4];
    let median = walls[walls.len() / 2];
    let upper_quartile = walls[walls.len() * 3 / 4];
    json!({
        "lower_quartile_ns": lower_quartile,
        "median_ns": median,
        "upper_quartile_ns": upper_quartile,
        "iqr_ns": upper_quartile - lower_quartile,
    })
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2", "FR-1077-AC-3")]
#[test]
#[ignore = "paired benchmark of checked named-object snapshot assessment"]
fn named_object_sum_paired_measurement() {
    let cold = Instant::now();
    let assessment = Assessment::new();
    let clause = name(CLAUSE);
    let native_setup = cold.elapsed();
    let cold_proof = Instant::now();
    let site = named_sum_site(&assessment, &[0]);
    let observer_setup = cold_proof.elapsed();
    let mut cases = Vec::new();

    for rows in [16, 4096] {
        let snapshot = Snapshot::new(rows, None, true);
        let first_native = measure(&assessment, &clause, &snapshot, None, None);
        let first_observer = measure(&assessment, &clause, &snapshot, None, Some(site));
        require_sample(
            json!({"rows":rows,"arm":"first_observer"}),
            &first_native,
            &first_observer,
        );
        let expected = &first_native.1;
        assert_eq!(expected.completed, Some(rows == 4096));
        assert_eq!(
            expected
                .object_reads
                .iter()
                .filter(|read| matches!(read, ObservedRead::Field { .. }))
                .count(),
            rows,
        );
        let mut reuse_modes = Vec::new();
        for reuse in [false, true] {
            let mut preadmission_ns = None;
            let mut live = reuse.then(|| {
                let start = Instant::now();
                let observations = assessment.admit_snapshot(CLAUSE, &snapshot).unwrap();
                preadmission_ns = Some(start.elapsed().as_nanos());
                observations
            });
            let mut pair_rows = Vec::with_capacity(MEASUREMENT_PAIRS);
            let mut native_walls = Vec::with_capacity(MEASUREMENT_PAIRS);
            let mut observer_walls = Vec::with_capacity(MEASUREMENT_PAIRS);
            for pair in 0..MEASUREMENT_PAIRS {
                let mut native = None;
                let mut observer = None;
                for enabled in [pair % 2 == 1, pair % 2 == 0] {
                    let sample = measure(
                        &assessment,
                        &clause,
                        &snapshot,
                        live.as_mut(),
                        enabled.then_some(site),
                    );
                    let arm = if enabled { "observer" } else { "native" };
                    require_sample(
                        json!({"rows":rows,"reuse_admitted_view":reuse,"pair":pair,"arm":arm}),
                        &first_native,
                        &sample,
                    );
                    let (times, actual) = sample;
                    if enabled {
                        observer_walls.push(times.total.as_nanos());
                        observer = Some(times.report(actual.output_bytes.len()));
                    } else {
                        native_walls.push(times.total.as_nanos());
                        native = Some(times.report(actual.output_bytes.len()));
                    }
                }
                pair_rows.push(json!({
                    "pair": pair,
                    "first": if pair % 2 == 0 { "native" } else { "observer" },
                    "native": native.expect("the native reference ran"),
                    "native_with_observer": observer.expect("the observer control ran"),
                    "same_typed_result_and_output_bytes": true,
                }));
            }
            let native_wall = wall_distribution(native_walls);
            let observed_wall = wall_distribution(observer_walls);
            eprintln!(
                "{rows} rows, reused view {reuse}: native {native_wall}; native with observer {observed_wall}"
            );
            reuse_modes.push(json!({
                "reuse_admitted_view": reuse,
                "preadmission_ns": preadmission_ns,
                "pairs": pair_rows,
                "native_wall": native_wall,
                "native_with_observer_wall": observed_wall,
            }));
        }
        cases.push(json!({
            "rows": rows,
            "snapshot_bytes": snapshot.documents[&snapshot.document].len(),
            "required_integer_fields": 1,
            "first_native": first_native.0.report(expected.output_bytes.len()),
            "first_native_with_observer": first_observer.0.report(expected.output_bytes.len()),
            "reuse_modes": reuse_modes,
            "native_evidence_json": std::str::from_utf8(&expected.output_bytes).unwrap(),
        }));
    }

    let over_bound = Snapshot::new(4097, None, true);
    let boundary_native = measure(&assessment, &clause, &over_bound, None, None);
    let boundary_observer = measure(&assessment, &clause, &over_bound, None, Some(site));
    require_sample(
        json!({"rows":4097,"arm":"boundary_observer"}),
        &boundary_native,
        &boundary_observer,
    );
    let expected = boundary_native.1;
    let observer = boundary_observer.0;
    assert_eq!(expected.completed, None);
    assert!(expected.result.contains("CardinalityOutOfBound"));
    assert_eq!(observer.observer_verified, None);
    let report = json!({
        "format": "fsl-population-native-observer/1",
        "selected_route": "native",
        "observer_is_optimization_candidate": false,
        "warm_wall_scope": "through_matched_benchmark_evidence_encoding",
        "checked_sum_site": [0],
        "available_parallelism": std::thread::available_parallelism().ok().map(|width| width.get()),
        "native_model_intake_check_and_link_ns": native_setup.as_nanos(),
        "observer_site_prepare_ns": observer_setup.as_nanos(),
        "retained_memory": {
            "availability": "not_measured",
            "reason": "the observer does not produce a reusable admitted column"
        },
        "boundary_control": {
            "rows": 4097,
            "same_typed_result_and_output_bytes": true,
            "native_evidence_json": String::from_utf8(expected.output_bytes).unwrap(),
        },
        "cases": cases,
    });
    write_measurement(&report);
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2")]
#[test]
fn prepared_named_population_reproduces_unqualified_poll_schedule() {
    use fsl_eval::value::{
        evaluate_clause_with_prepared_named_population, prepare_named_population,
    };

    #[derive(Clone, Copy)]
    enum Arm {
        Native,
        NativeAfterPreparation,
        Prepared,
    }

    let clause = name(CLAUSE);
    let evaluate = |arm, at| {
        // Each arm gets its own exact checked identities and admitted view.
        // A warm checked package could share identity caches across arms.
        let assessment = Assessment::new();
        let site = named_sum_site(&assessment, &[0]);
        let snapshot = Snapshot::new(16, None, true);
        let (observations, log) =
            attach_read_log(assessment.admit_snapshot(CLAUSE, &snapshot).unwrap());
        let prepared = match arm {
            Arm::Native => None,
            Arm::NativeAfterPreparation | Arm::Prepared => Some(
                prepare_named_population(
                    &assessment.package,
                    &clause,
                    &observations,
                    site,
                    4096,
                    &Cancel::new(),
                )
                .expect("the bounded canonical slot table prepares"),
            ),
        };
        let (result, polls) = with_native_deadline(ROOMY, at, |bounds| {
            with_ctx(bounds, None, |ctx| match arm {
                Arm::Prepared => {
                    evaluate_clause_with_prepared_named_population(
                        &assessment.package,
                        &clause,
                        &observations,
                        ctx,
                        prepared.as_ref().unwrap(),
                    )
                }
                Arm::Native | Arm::NativeAfterPreparation => (
                    assessment
                        .package
                        .evaluate_clause(&clause, &observations, ctx),
                    0,
                ),
            })
        });
        let (evaluation, hits) = result;
        let evidence = capture_evidence(&snapshot, &observations, &log, evaluation);
        (evidence, polls, hits)
    };

    let reference = evaluate(Arm::Native, None);
    let observed = evaluate(Arm::Prepared, None);
    let repeat_native = evaluate(Arm::Native, None);
    let native_after_preparation = evaluate(Arm::NativeAfterPreparation, None);
    assert_eq!(
        observed.2, 16,
        "the reached reads actually use their prepared slots"
    );
    let report = |(sample, polls, hits): &(SampleEvidence, usize, usize)| {
        json!({
            "polls": polls,
            "prepared_slot_reads": hits,
            "canonical_evidence": std::str::from_utf8(&sample.output_bytes).unwrap(),
        })
    };
    let stops: Vec<_> = [1, reference.1 / 2, reference.1]
        .into_iter()
        .map(|at| {
            let native = evaluate(Arm::Native, Some(at));
            let candidate = evaluate(Arm::Prepared, Some(at));
            json!({
                "poll": at, "native": report(&native), "candidate": report(&candidate),
                "same_typed_stop": native.0.stop == candidate.0.stop,
                "same_canonical_bytes": native.0.output_bytes == candidate.0.output_bytes,
            })
        })
        .collect();
    let poll_report = json!({
        "format": "fsl-population-prepared-view-poll-control/1",
        "qualification": "censored",
        "reason": "test_only_prepared_slot_cache_has_no_deadline_parity",
        "native": report(&reference),
        "native_repeat": report(&repeat_native),
        "native_after_unused_preparation": report(&native_after_preparation),
        "candidate": report(&observed),
        "counted_deadlines": stops,
    });
    eprintln!("{poll_report}");
    assert_eq!(reference, repeat_native, "the native poll baseline is stable");
    assert_eq!(observed.0, reference.0);
    assert_eq!(native_after_preparation.0, reference.0);
    assert!(
        observed.1 != reference.1
            || stops.iter().any(|stop| {
                stop["same_typed_stop"] == false || stop["same_canonical_bytes"] == false
            }),
        "revisit the experimental route if the negative control no longer reproduces"
    );

    let assessment = Assessment::new();
    let site = named_sum_site(&assessment, &[0]);
    let owner = assessment.admit(CLAUSE, 16, None, true).unwrap();
    let cancelled = Cancel::observing(|| panic!("optional preparation must not poll cancellation"));
    cancelled.cancel(CancelCause::Requested);
    assert!(
        prepare_named_population(&assessment.package, &clause, &owner, site, 4096, &cancelled)
            .is_none(),
        "pre-cancellation declines an otherwise eligible projection"
    );
    assert_eq!(cancelled.cause(), Some(CancelCause::Requested));
    assert!(prepare_named_population(
        &assessment.package,
        &clause,
        &owner,
        site,
        0,
        &Cancel::new(),
    )
    .is_none());
    let prepared = prepare_named_population(
        &assessment.package,
        &clause,
        &owner,
        site,
        4096,
        &Cancel::new(),
    )
    .unwrap();
    let separate_view = assessment.admit(CLAUSE, 16, None, true).unwrap();
    let (actual, hits) = with_ctx(&crate::common::bounds(ROOMY), None, |ctx| {
        evaluate_clause_with_prepared_named_population(
            &assessment.package,
            &clause,
            &separate_view,
            ctx,
            &prepared,
        )
    });
    assert_eq!(
        hits, 0,
        "the same document identity does not authenticate a different view"
    );
    assert_eq!(actual.unwrap().completed_boolean(), Some(false));
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2", "FR-1077-AC-3")]
#[test]
fn named_object_sum_keeps_field_reads_and_native_result() {
    let assessment = Assessment::new();
    let clause = name("TotalIs4096");
    let observations = assessment.admit("TotalIs4096", 4096, None, true).unwrap();
    let (observations, reference_reads) = attach_read_log(observations);
    let bounds = crate::common::bounds(ROOMY);
    let reference = with_ctx(&bounds, None, |ctx| {
        assessment
            .package
            .evaluate_clause(&clause, &observations, ctx)
    })
    .unwrap();
    let (observations, column_reads) = attach_read_log(observations);
    let actual = with_ctx(&bounds, None, |ctx| {
        evaluate_clause_with_population_columns(
            &assessment.package,
            &clause,
            &observations,
            ctx,
            named_sum_site(&assessment, &[0]),
            &Cancel::new(),
        )
        .native
    })
    .unwrap();
    assert_eq!(reference.completed_boolean(), Some(true));
    assert_eq!(actual.completed_boolean(), reference.completed_boolean());
    assert_eq!(ordered_reads(&actual), ordered_reads(&reference));
    assert_eq!(column_reads.reads(), reference_reads.reads());
    assert_counter_field_reads(&column_reads, 4096);

    let at = Some(StopAtStep {
        step: std::num::NonZeroU64::new(150).unwrap(),
        cause: CancelCause::Requested,
    });
    let (mut observations, reference_reads) = attach_read_log(observations);
    let reference = with_ctx(&crate::common::bounds(ROOMY), at, |ctx| {
        assessment
            .package
            .evaluate_clause(&clause, &observations, ctx)
    })
    .unwrap();
    let column_reads = reset_read_log(&mut observations);
    let actual = with_ctx(&crate::common::bounds(ROOMY), at, |ctx| {
        let report = evaluate_clause_with_population_columns(
            &assessment.package,
            &clause,
            &observations,
            ctx,
            named_sum_site(&assessment, &[0]),
            &Cancel::new(),
        );
        assert_eq!(
            report.verified, None,
            "a stopped clause cannot verify the sum"
        );
        report.native
    })
    .unwrap();
    assert!(reference.evaluation.stop.is_some());
    assert_eq!(actual.evaluation.stop, reference.evaluation.stop);
    assert_eq!(ordered_reads(&actual), ordered_reads(&reference));
    assert_eq!(column_reads.reads(), reference_reads.reads());
    let fields = column_reads
        .reads()
        .iter()
        .filter(|read| matches!(read, ObservedRead::Field { .. }))
        .count();
    assert!((1..4096).contains(&fields));
    assert_counter_field_reads(&column_reads, fields);

    #[derive(Clone, Copy)]
    enum Mode {
        Native,
        Declined,
        Parallel,
    }

    let site = named_sum_site(&assessment, &[0]);
    let mut run = |mode: Mode, deadline| {
        let log = reset_read_log(&mut observations);
        let (evaluated, polls) = with_native_deadline(ROOMY, deadline, |bounds| {
            with_ctx(bounds, None, |ctx| match mode {
                Mode::Native => assessment
                    .package
                    .evaluate_clause(&clause, &observations, ctx),
                Mode::Declined | Mode::Parallel => {
                    let probe = Cancel::new();
                    if matches!(mode, Mode::Declined) {
                        probe.cancel(CancelCause::Requested);
                    }
                    let report = evaluate_clause_with_population_columns(
                        &assessment.package,
                        &clause,
                        &observations,
                        ctx,
                        site,
                        &probe,
                    );
                    assert_eq!(
                        report.verified,
                        if deadline.is_none() {
                            report.projected.map(|_| true)
                        } else {
                            None
                        }
                    );
                    report.native
                }
            })
        });
        (evaluated.unwrap(), polls, log)
    };
    // Use an ordinary warm-up so every measured arm reuses the admitted view
    // under the same conditions.
    let (warm, _, warm_log) = run(Mode::Native, None);
    let (reference, native_polls, reference_log) = run(Mode::Native, None);
    assert_eq!(warm.completed_boolean(), reference.completed_boolean());
    assert_eq!(ordered_reads(&warm), ordered_reads(&reference));
    assert_eq!(warm_log.reads(), reference_log.reads());
    let (_, declined_polls, _) = run(Mode::Declined, None);
    let (proof, proof_polls, proof_log) = run(Mode::Parallel, None);
    let (_, repeated_polls, _) = run(Mode::Native, None);
    assert_eq!(
        [declined_polls, proof_polls, repeated_polls],
        [native_polls; 3],
        "declined, projected and repeated native polls",
    );
    assert_eq!(proof.completed_boolean(), reference.completed_boolean());
    assert_eq!(ordered_reads(&proof), ordered_reads(&reference));
    assert_eq!(proof_log.reads(), reference_log.reads());
    let at = Some(native_polls / 2);
    let (reference, native_polls, reference_log) = run(Mode::Native, at);
    let (proof, proof_polls, proof_log) = run(Mode::Parallel, at);
    assert!(reference.evaluation.stop.is_some());
    assert_eq!(proof.evaluation.stop, reference.evaluation.stop);
    assert_eq!(proof.evaluation.location, reference.evaluation.location);
    assert_eq!(proof_polls, native_polls);
    assert_eq!(ordered_reads(&proof), ordered_reads(&reference));
    assert_eq!(proof_log.reads(), reference_log.reads());
}

fn assert_counter_field_reads(log: &ReadLog, expected: usize) {
    let reads = log.reads();
    let fields = reads.iter().filter_map(|read| match read {
        ObservedRead::Field { object, name, .. } => Some((object.object().as_str(), name.as_str())),
        ObservedRead::Membership { .. } => None,
    });
    let mut count = 0;
    for (row, (key, field)) in fields.enumerate() {
        assert_eq!(key, format!("r{row:06}"));
        assert_eq!(field, "v");
        count += 1;
    }
    assert_eq!(count, expected);
}

#[trace("FR-1077-AC-2", "FR-1077-AC-3")]
#[test]
fn named_object_sum_withholds_cpu_verification_after_private_cancellation() {
    let assessment = Assessment::new();
    let clause = name(CLAUSE);
    let site = named_sum_site(&assessment, &[0]);
    let mut observations = assessment.admit(CLAUSE, 4096, None, true).unwrap();
    let baseline_log = reset_read_log(&mut observations);
    let baseline = with_ctx(&crate::common::bounds(ROOMY), None, |ctx| {
        assessment
            .package
            .evaluate_clause(&clause, &observations, ctx)
    })
    .unwrap();
    assert_eq!(baseline.completed_boolean(), Some(true));

    let log = reset_read_log(&mut observations);
    let probe = Cancel::new();
    let reads = log.clone();
    let private = probe.clone();
    let native = Cancel::observing(move || {
        // The projection is pure. The first field observation is produced
        // by the native fold after the projected candidate was recorded.
        if private.cause().is_none()
            && reads
                .reads()
                .iter()
                .any(|read| matches!(read, ObservedRead::Field { .. }))
        {
            private.cancel(CancelCause::Deadline);
        }
    });
    let bounds = Bounds::new(ROOMY, native);
    let actual = with_ctx(&bounds, None, |ctx| {
        evaluate_clause_with_population_columns(
            &assessment.package,
            &clause,
            &observations,
            ctx,
            site,
            &probe,
        )
    });
    let parallel = std::thread::available_parallelism().is_ok_and(|lanes| lanes.get() > 1);
    assert_eq!(actual.projected, parallel.then_some(4096));
    assert_eq!(actual.verified, None);
    assert_eq!(probe.cause(), Some(CancelCause::Deadline));
    assert_eq!(bounds.cancel().cause(), None);

    let actual = actual.native.unwrap();
    assert_eq!(actual.completed_boolean(), baseline.completed_boolean());
    assert_eq!(actual.evaluation.stop, baseline.evaluation.stop);
    assert_eq!(actual.evaluation.location, baseline.evaluation.location);
    assert_eq!(ordered_reads(&actual), ordered_reads(&baseline));
    assert_eq!(log.reads(), baseline_log.reads());
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2")]
#[test]
fn named_object_sum_preserves_admission_and_row_bounds() {
    let assessment = Assessment::new();
    let missing = assessment
        .admit("TotalIs4096", 4, Some(2), true)
        .unwrap_err();
    assert!(matches!(missing, AdmissionFailure::Refused(record)
        if record.catalog.cause() == "missing-member"));
    let incomplete = assessment.admit("TotalIs4096", 4, None, false).unwrap_err();
    assert!(matches!(incomplete, AdmissionFailure::Incomplete(record)
        if record.catalog.cause() == "incomplete-scope"));

    let bounds = crate::common::bounds(ROOMY);
    let observations = assessment.admit("TotalIs4096", 4097, None, true).unwrap();
    let clause = name("TotalIs4096");
    let reference = with_ctx(&bounds, None, |ctx| {
        assessment
            .package
            .evaluate_clause(&clause, &observations, ctx)
    })
    .unwrap();
    let actual = with_ctx(&bounds, None, |ctx| {
        evaluate_clause_with_population_columns(
            &assessment.package,
            &clause,
            &observations,
            ctx,
            named_sum_site(&assessment, &[0]),
            &Cancel::new(),
        )
        .native
    })
    .unwrap();
    assert!(matches!(
        &reference.evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::CardinalityOutOfBound { count: 4097, .. }
        ))))
    ));
    assert_eq!(actual.evaluation.location, reference.evaluation.location);
    assert_eq!(actual.evaluation.stop, reference.evaluation.stop);
    assert_eq!(ordered_reads(&actual), ordered_reads(&reference));
    assert_eq!(
        crate::common::rendered(Ok(actual.evaluation)).result,
        crate::common::rendered(Ok(reference.evaluation)).result,
    );
}

#[trace("FR-1077-AC-3")]
#[test]
fn named_object_sum_observer_inherits_the_native_session_limit() {
    let assessment = Assessment::new();
    let clause = name(CLAUSE);
    let site = named_sum_site(&assessment, &[0]);
    let observations = assessment.admit(CLAUSE, 4, None, true).unwrap();
    let bounds = crate::common::bounds(ROOMY);
    let expected = with_ctx(&bounds, None, |ctx| {
        ctx.under_live_occurrences(0, |ctx| {
            assessment
                .package
                .evaluate_clause(&clause, &observations, ctx)
        })
    })
    .unwrap();
    let actual = with_ctx(&bounds, None, |ctx| {
        ctx.under_live_occurrences(0, |ctx| {
            evaluate_clause_with_population_columns(
                &assessment.package,
                &clause,
                &observations,
                ctx,
                site,
                &Cancel::new(),
            )
        })
    });
    assert_eq!(actual.projected, None);
    assert_eq!(actual.verified, None);
    let actual = actual.native.unwrap();
    assert!(matches!(
        expected.evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::LiveOccurrences,
            bound: 0,
            ..
        }))
    ));
    assert_eq!(actual.evaluation.stop, expected.evaluation.stop);
    assert_eq!(actual.evaluation.location, expected.evaluation.location);
    assert_eq!(ordered_reads(&actual), ordered_reads(&expected));
}
