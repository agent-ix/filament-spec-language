// SPDX-License-Identifier: AGPL-3.0-or-later

use std::cell::Cell;
use std::collections::BTreeMap;
use std::time::{Duration, Instant};

use filament_eval::{FamilyOutcome, StopAtStep, StopRecord};
use filament_exact::{
    Bounds, Cancel, CancelCause, Integer, LimitKind, Outcome, Refusal, SemanticStop, Stop,
    ValueLimits, ValueType,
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

struct Assessment {
    package: CheckedPackage,
    model: ModelPackageInput,
}

const CLAUSE: &str = "TotalIs4096";

struct Snapshot {
    document: DocumentRef,
    documents: DocumentProvision,
}

impl Assessment {
    fn new() -> Self {
        Self::with_expression("sum<Total>(o in M::counters : o.v) = 4096")
    }

    fn with_expression(expression: &str) -> Self {
        let declaration = format!(
            "bound B on M::counters [4096]\n\
             type Total = Int[0, 8192];\n\
             invariant TotalIs4096 using v on M::Counter at current {{ {expression} }}"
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
        let graph = self.package.checker_record();
        let clause = graph.checked().state_clause(clause_name).unwrap();
        let bounds = fixture_bounds();
        let storage = fixture_storage();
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
                        population: PopulationKey::decode(fixture::ident("counters")),
                        key: "r000000".to_owned(),
                    }),
                },
            },
            ObservationLimits::default(),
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
        let objects = (0..rows)
            .map(|row| {
                let mut fields = json!({"link": {"absent": {}}});
                if missing != Some(row) {
                    fields["v"] = json!({"integer": if row % 2 == 0 { "2" } else { "0" }});
                }
                json!({"key": format!("r{row:06}"), "type": ident("Counter"), "fields": fields})
            })
            .collect::<Vec<_>>();
        let bytes = serde_json::to_vec(&json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "current"},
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
        let document = DocumentRef {
            authority: "test".to_owned(),
            identity: "current".to_owned(),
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
    admission: Duration,
    evaluation: Duration,
    evidence: Duration,
    total: Duration,
}

#[derive(Debug, PartialEq)]
struct SampleEvidence {
    completed: Option<bool>,
    result: Rendered,
    stop: Option<Box<StopRecord>>,
    receiver: String,
    ordered_reads: Vec<String>,
    object_reads: Vec<ObservedRead>,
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
        Some(observations) => (observations, Duration::ZERO),
        None => {
            fresh = assessment
                .admit_snapshot(CLAUSE, snapshot)
                .expect("the complete snapshot admits");
            (&mut fresh, start.elapsed())
        }
    };

    let evaluation_start = Instant::now();
    let log = reset_read_log(observations);
    let bounds = crate::common::bounds(ROOMY);
    let evaluated = with_ctx(&bounds, None, |ctx| {
        if let Some(site) = proof_site {
            let report = evaluate_clause_with_population_columns(
                &assessment.package,
                clause,
                observations,
                ctx,
                site,
                &Cancel::new(),
            );
            assert_ne!(report.verified, Some(false));
            report.native
        } else {
            assessment
                .package
                .evaluate_clause(clause, observations, ctx)
        }
    })
    .expect("the admitted clause evaluates");
    let evaluation = evaluation_start.elapsed();

    let evidence_start = Instant::now();
    let completed = evaluated.completed_boolean();
    let receiver = format!("{:?}", evaluated.receiver_path());
    let ordered_reads = ordered_reads(&evaluated);
    let object_reads = log.reads();
    let rendered = rendered(Ok(evaluated.evaluation));
    let evidence = SampleEvidence {
        completed,
        result: rendered.result,
        stop: rendered.stop,
        receiver,
        ordered_reads,
        object_reads,
    };
    (
        SampleTimes {
            admission,
            evaluation,
            evidence: evidence_start.elapsed(),
            total: start.elapsed(),
        },
        evidence,
    )
}

fn report_medians(label: &str, samples: &[SampleTimes]) {
    let median = |phase: fn(&SampleTimes) -> Duration| {
        let mut times: Vec<_> = samples.iter().map(phase).collect();
        times.sort_unstable();
        times[times.len() / 2]
    };
    eprintln!(
        "{label}: admission {:?}, evaluation {:?}, evidence {:?}, total {:?}",
        median(|times| times.admission),
        median(|times| times.evaluation),
        median(|times| times.evidence),
        median(|times| times.total),
    );
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2", "FR-1077-AC-3")]
#[test]
#[ignore = "paired benchmark of checked named-object snapshot assessment"]
fn named_object_sum_paired_measurement() {
    let cold = Instant::now();
    let assessment = Assessment::new();
    let clause = name(CLAUSE);
    eprintln!(
        "model and clause check/link {:?}, host parallelism {:?}",
        cold.elapsed(),
        std::thread::available_parallelism(),
    );
    let cold_proof = Instant::now();
    let site = named_sum_site(&assessment, &[0]);
    eprintln!(
        "shared sum descriptor preparation {:?}",
        cold_proof.elapsed()
    );

    for rows in [16, 4096] {
        let snapshot = Snapshot::new(rows, None, true);
        let bytes = snapshot.documents[&snapshot.document].len();
        eprintln!("{rows} rows, {bytes} snapshot bytes, one required integer field");
        let (serial, expected) = measure(&assessment, &clause, &snapshot, None, None);
        let (parallel, actual) = measure(&assessment, &clause, &snapshot, None, Some(site));
        assert_eq!(actual, expected);
        assert_eq!(expected.completed, Some(rows == 4096));
        assert_eq!(
            expected
                .object_reads
                .iter()
                .filter(|read| matches!(read, ObservedRead::Field { .. }))
                .count(),
            rows,
        );
        report_medians("first native serial sample", &[serial]);
        report_medians("first opt-in CPU columns sample", &[parallel]);

        for reuse in [false, true] {
            let mut live = reuse.then(|| assessment.admit_snapshot(CLAUSE, &snapshot).unwrap());
            let mut serial = Vec::new();
            let mut parallel = Vec::new();
            for pair in 0..11 {
                for enabled in [pair % 2 == 1, pair % 2 == 0] {
                    let (times, actual) = measure(
                        &assessment,
                        &clause,
                        &snapshot,
                        live.as_mut(),
                        enabled.then_some(site),
                    );
                    assert_eq!(actual, expected);
                    if enabled {
                        parallel.push(times);
                    } else {
                        serial.push(times);
                    }
                }
            }
            eprintln!("{rows} rows, reuse {reuse}, 11 pairs");
            report_medians("native serial", &serial);
            report_medians("opt-in CPU columns", &parallel);
        }
    }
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
