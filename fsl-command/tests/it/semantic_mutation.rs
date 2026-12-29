// SPDX-License-Identifier: AGPL-3.0-or-later

use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc, Condvar, Mutex,
};
use std::time::Duration;

use filament_eval::{
    CallFailure, Evaluation, ExecutionBackendChoice, FamilyOutcome, StorageLimits,
};
use filament_exact::{
    Bounds, Cancel, Integer, Location, Needed, Outcome, PhysicalStop, Stop, StorageBudget,
    StorageClass, Undefined, Value,
};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::semantic_mutation::{
    run_bounded, BoundedCampaign, CallBudget, CampaignLimits, CampaignRefusal, CampaignReport,
    CampaignResources, CampaignStop, Disposition, Domain, FixedCase, Mutant, MutationOperator,
    Predicate, SuiteDisposition,
};
use fsl_engine_mutation::ValueObservation;
use fsl_eval::execution::{
    CallLimits, EntrySelection, ExecutionBackend, Interpreter, PrepareFailure, PrepareLimits,
    PreparedCall, PreparedEntries,
};
use fsl_foundation::{setting::default_value_limits, QualifiedName, SourceIdentity};
use fsl_jit::{Jit, PreparedJit};
use fsl_replay::spine::{self, CheckedUnit, DependencyInput, ParseRequest, SpineLimits};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use ix_trace_rs::trace;

mod measurement;
mod windows;

const TEMPERATURE: Domain = Domain { first: 0, last: 10 };
const FIXED: [FixedCase; 3] = [
    FixedCase {
        ordinal: 0,
        expected: true,
    },
    FixedCase {
        ordinal: 5,
        expected: true,
    },
    FixedCase {
        ordinal: 9,
        expected: false,
    },
];

fn checked(label: &str, domain: Domain, expression: &str) -> CheckedUnit {
    checked_with_mode(label, domain, expression, None)
}

fn checked_with_mode(
    label: &str,
    domain: Domain,
    expression: &str,
    check_mode: Option<CheckMode>,
) -> CheckedUnit {
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function comfortable using v(x: Int[{}, {}]): Boolean pure {{ {expression} }}",
        domain.first, domain.last
    );
    let source = SourceIdentity::new("example", label);
    let limits = SpineLimits::default();
    let bounds = fixture_bounds();
    let storage = fixture_storage();
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "set-point.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        bounds.cancel(),
    )
    .expect("the thermostat unit parses")
    .into_value();
    let models = spine::select(&parsed, &Default::default(), limits.model, bounds, storage)
        .expect("the unit selects its domains")
        .into_value();
    let dependencies = DependencyInput::default();
    let mut options = spine::UnitCheckOptions::new(
        label.to_owned(),
        &models,
        &dependencies,
        limits,
        bounds,
        storage,
    );
    options.check_mode = check_mode;
    spine::check(
        &parsed,
        options,
    )
    .expect("the thermostat predicate checks")
    .into_value()
}

struct Scenario {
    original: CheckedUnit,
    variants: Vec<CheckedUnit>,
    name: QualifiedName,
    occurrence: Location,
    domain: Domain,
}

impl Scenario {
    fn new(variants: &[&str]) -> Self {
        Self::with_domain(TEMPERATURE, "x <= 5", variants)
    }

    fn with_domain(domain: Domain, original: &str, variants: &[&str]) -> Self {
        let original = checked("set-point-original", domain, original);
        let variants = variants
            .iter()
            .enumerate()
            .map(|(index, body)| checked(&format!("set-point-mutant-{index}"), domain, body))
            .collect();
        let name = QualifiedName::unqualified("comfortable", fixture_bounds(), fixture_storage())
            .expect("the checked entry name admits");
        let graph = original.package().checker_record();
        let function = graph
            .function_identity("comfortable")
            .expect("a checked function key");
        let (node, origin, _) = graph
            .occurrences(fixture_bounds(), fixture_storage())
            .expect("the original source occurrences admit")
            .find(|(node, _, location)| *node == function && graph.region(location).is_some())
            .expect("a recorded original function occurrence");
        let occurrence = Location::construct(node, origin, fixture_bounds(), fixture_storage())
            .expect("the original function occurrence admits");
        Self {
            original,
            variants,
            name,
            occurrence,
            domain,
        }
    }

    fn variants(&self) -> Vec<Mutant<'_>> {
        self.variants
            .iter()
            .enumerate()
            .map(|(index, unit)| Mutant {
                id: u64::try_from(index + 1).expect("fixture ordinal fits"),
                operator: MutationOperator::Comparison,
                occurrence: &self.occurrence,
                predicate: Predicate {
                    package: unit.package(),
                    entry: &self.name,
                },
            })
            .collect()
    }

    fn request<'a>(
        &'a self,
        mutants: &'a [Mutant<'a>],
        fixed: &'a [FixedCase],
    ) -> BoundedCampaign<'a> {
        BoundedCampaign {
            original: Predicate {
                package: self.original.package(),
                entry: &self.name,
            },
            domain: self.domain,
            mutants,
            fixed,
        }
    }
}

fn limits() -> CampaignLimits {
    CampaignLimits {
        mutants: 32,
        rows: 100,
        fixed_rows: 8,
        proposals: 1_000,
        native_calls: 1_000,
        compile_steps: 10_000,
        code_bytes: 128 * 1024,
        prepare: PrepareLimits {
            compile_steps: 1_000,
            code_bytes: 64 * 1024,
        },
        window_rows: 4,
        worker_limit: 4,
        call: CallBudget {
            call: CallLimits {
                session: Default::default(),
            },
            supplied: Default::default(),
            storage: StorageLimits {
                pending_bytes: 64 * 1024,
                builder_bytes: 64 * 1024,
            },
            admission_bytes: 64 * 1024,
        },
    }
}

fn run<'p, B>(
    request: BoundedCampaign<'p>,
    backend: &B,
    workers: usize,
    limits: CampaignLimits,
) -> Result<CampaignReport<'p>, CampaignRefusal>
where
    B: ExecutionBackend,
    B::Prepared<'p>: Sync,
{
    let bounds = Bounds::new(default_value_limits(), Cancel::new());
    let storage = StorageBudget::new(StorageClass::Retained, 64 * 1024 * 1024);
    run_bounded(
        request,
        backend,
        CampaignResources {
            bounds: &bounds,
            storage: &storage,
            limits,
            workers,
        },
    )
}

fn assert_report_matches(left: &CampaignReport<'_>, right: &CampaignReport<'_>) {
    assert_eq!(left.original, right.original, "original checked identity");
    assert_eq!(left.domain, right.domain, "comparison domain");
    assert_eq!(left.original_rows, right.original_rows, "original prefix");
    assert_eq!(left.original_stop, right.original_stop, "original stop");
    assert_eq!(left.mutants, right.mutants, "typed mutant evidence");
    assert_eq!(left.distinguishable, right.distinguishable);
    assert_eq!(left.detected, right.detected);
    assert_eq!(left.sensitivity, right.sensitivity);
    assert_eq!(left.work, right.work, "actual campaign work");
}

fn run_domain_column<'p, B>(
    request: BoundedCampaign<'p>,
    backend: &B,
    workers: usize,
    limits: CampaignLimits,
) -> fsl_analyze::semantic_mutation::DomainColumnCampaign<'p>
where
    B: ExecutionBackend,
    B::Prepared<'p>: Sync,
{
    let bounds = Bounds::new(default_value_limits(), Cancel::new());
    let storage = StorageBudget::new(StorageClass::Retained, 64 * 1024 * 1024);
    fsl_analyze::semantic_mutation::run_bounded_with_domain_column(
        request,
        backend,
        Some(64 * 1024 * 1024),
        CampaignResources {
            bounds: &bounds,
            storage: &storage,
            limits,
            workers,
        },
    )
    .unwrap()
}

#[test]
#[trace("FR-1075-AC-1")]
fn native_witnesses_and_fixed_oracle_match_across_jit_worker_widths() {
    let scenario = Scenario::new(&["x <= 7", "x < 5"]);
    let mutants = scenario.variants();
    let serial = run(scenario.request(&mutants, &FIXED), &Jit, 1, limits()).unwrap();
    let native = run(
        scenario.request(&mutants, &FIXED),
        &Interpreter,
        1,
        limits(),
    )
    .unwrap();
    assert_report_matches(&serial, &native);
    let column = run_domain_column(
        scenario.request(&mutants, &FIXED),
        &Interpreter,
        1,
        limits(),
    );
    assert_report_matches(&native, &column.report);
    assert!(matches!(
        column.route,
        fsl_analyze::semantic_mutation::DomainColumnRoute::Used { .. }
    ));
    assert_eq!(serial.work.committed, 33, "{serial:?}");
    let late = &serial.mutants[0];
    assert_eq!(late.semantic.mutant_only.as_ref().unwrap().input, 6);
    assert_eq!(late.disposition, Disposition::Weaker);
    assert_eq!(late.suite, SuiteDisposition::Missed);
    let early = &serial.mutants[1];
    assert_eq!(early.semantic.original_only.as_ref().unwrap().input, 5);
    assert_eq!(early.disposition, Disposition::Stronger);
    assert_eq!(
        serial.mutants[1]
            .fixed
            .original_only
            .as_ref()
            .unwrap()
            .input,
        5
    );
    assert_eq!(serial.sensitivity, Some((1, 2)));
    for workers in [2, 4] {
        let parallel = run(scenario.request(&mutants, &FIXED), &Jit, workers, limits()).unwrap();
        assert_eq!(parallel.mutants, serial.mutants);
        assert_eq!(parallel.work, serial.work);
        assert_eq!(parallel.sensitivity, serial.sensitivity);
    }
}

#[test]
#[trace("FR-1075-AC-1")]
fn canonical_witness_four_preserves_independent_detection_at_five() {
    let scenario = Scenario::new(&["x <= 3"]);
    let mutants = scenario.variants();
    let report = run(scenario.request(&mutants, &FIXED), &Jit, 4, limits()).unwrap();
    let native = run(
        scenario.request(&mutants, &FIXED),
        &Interpreter,
        4,
        limits(),
    )
    .unwrap();
    assert_report_matches(&report, &native);
    let column = run_domain_column(
        scenario.request(&mutants, &FIXED),
        &Interpreter,
        4,
        limits(),
    );
    assert_report_matches(&native, &column.report);
    assert!(matches!(
        column.route,
        fsl_analyze::semantic_mutation::DomainColumnRoute::Used { .. }
    ));
    let mutant = &report.mutants[0];
    assert_eq!(mutant.semantic.original_only.as_ref().unwrap().input, 4);
    assert_eq!(mutant.fixed.original_only.as_ref().unwrap().input, 5);
    assert_eq!(mutant.suite, SuiteDisposition::Detected);
    assert_eq!(report.sensitivity, Some((1, 1)));
}

#[test]
#[trace("FR-1075-AC-2")]
fn only_complete_native_coverage_establishes_equivalence() {
    let scenario = Scenario::new(&["x < 6"]);
    let mutants = scenario.variants();
    let complete = run(scenario.request(&mutants, &FIXED), &Jit, 4, limits()).unwrap();
    let complete_column = run_domain_column(
        scenario.request(&mutants, &FIXED),
        &Jit,
        4,
        limits(),
    );
    assert_report_matches(&complete, &complete_column.report);
    assert!(matches!(
        complete_column.route,
        fsl_analyze::semantic_mutation::DomainColumnRoute::Used { .. }
    ));
    assert_eq!(
        complete.mutants[0].disposition,
        Disposition::Equivalent,
        "{complete:?}"
    );
    assert_eq!(complete.mutants[0].verified_rows, 11);
    assert_eq!(complete.work.native_calls, 22);
    assert_eq!(complete.sensitivity, None);

    for workers in [1, 2, 4] {
        let local = CampaignLimits {
            native_calls: 16,
            ..limits()
        };
        let prefix = run(scenario.request(&mutants, &FIXED), &Jit, workers, local).unwrap();
        let native_prefix = run(
            scenario.request(&mutants, &FIXED),
            &Interpreter,
            workers,
            local,
        )
        .unwrap();
        assert_report_matches(&prefix, &native_prefix);
        let column = run_domain_column(
            scenario.request(&mutants, &FIXED),
            &Jit,
            workers,
            local,
        );
        assert_report_matches(&prefix, &column.report);
        assert!(matches!(
            column.route,
            fsl_analyze::semantic_mutation::DomainColumnRoute::Used { .. }
        ));
        let mutant = &prefix.mutants[0];
        assert_eq!(mutant.verified_rows, 5);
        assert_eq!(mutant.disposition, Disposition::Unresolved);
        assert_eq!(mutant.suite, SuiteDisposition::Incomplete);
        assert_eq!(mutant.stop.as_ref().unwrap().ordinal, Some(5));
        assert_eq!(
            mutant.stop.as_ref().unwrap().cause,
            CampaignStop::NativeCalls
        );
        assert_eq!(prefix.sensitivity, None);
    }
}

#[test]
#[trace("FR-1075-AC-2")]
fn checked_undefined_cell_replays_its_cause_and_locus_without_inclusion() {
    let scenario = Scenario::new(&[]);
    let undefined = checked_with_mode(
        "undefined-mutant",
        TEMPERATURE,
        "if x = 7 then (1 mod 0 = 0) else (x <= 5)",
        Some(CheckMode::Kernel),
    );
    let mutants = vec![Mutant {
        id: 1,
        operator: MutationOperator::Comparison,
        occurrence: &scenario.occurrence,
        predicate: Predicate {
            package: undefined.package(),
            entry: &scenario.name,
        },
    }];
    let report = run(scenario.request(&mutants, &FIXED), &Jit, 4, limits()).unwrap();
    let native = run(
        scenario.request(&mutants, &FIXED),
        &Interpreter,
        4,
        limits(),
    )
    .unwrap();
    assert_report_matches(&report, &native);
    let column = run_domain_column(
        scenario.request(&mutants, &FIXED),
        &Jit,
        4,
        limits(),
    );
    assert_report_matches(&report, &column.report);
    assert!(matches!(
        column.route,
        fsl_analyze::semantic_mutation::DomainColumnRoute::Used { .. }
    ));
    let mutant = &report.mutants[0];
    assert_eq!(mutant.verified_rows, 11);
    assert_eq!(mutant.disposition, Disposition::DefinednessDifference);
    assert_eq!(mutant.semantic.original_only, None);
    assert_eq!(mutant.semantic.mutant_only, None);
    let witness = mutant.semantic.definedness.as_ref().unwrap();
    assert_eq!(witness.ordinal, 7);
    assert_eq!(witness.input, 7);
    assert_eq!(witness.original, ValueObservation::Boolean(false));
    let ValueObservation::Undefined { cause, location } = &witness.mutant else {
        panic!("the independently replayed mutant cell is undefined: {witness:?}");
    };
    assert_eq!(*cause, Undefined::DivisionByZero);
    assert!(!location.path().is_empty());
    assert_eq!(mutant.suite, SuiteDisposition::Missed);
    assert_eq!(report.distinguishable, 1);
    assert_eq!(report.detected, 0);
    assert_eq!(report.sensitivity, Some((0, 1)));
    assert_eq!(report.work.committed, 22);
    assert_eq!(report.work.native_calls, 24);
}

#[test]
#[trace("FR-1075-AC-2")]
fn cumulative_prepare_and_live_code_have_distinct_limits() {
    let scenario = Scenario::new(&["x <= 3", "x <= 7"]);
    let mutants = scenario.variants();
    let ceiling = limits();
    for workers in [1, 2, 4] {
        let local = CampaignLimits {
            compile_steps: 2 * ceiling.prepare.compile_steps,
            ..ceiling
        };
        let report = run(scenario.request(&mutants, &FIXED), &Jit, workers, local).unwrap();
        assert_eq!(report.work.preparations, 2);
        assert_eq!(report.mutants[0].disposition, Disposition::Stronger);
        assert_eq!(
            report.mutants[1].stop.as_ref().unwrap().cause,
            CampaignStop::CompileSteps
        );
        let local = CampaignLimits {
            code_bytes: ceiling.prepare.code_bytes,
            ..ceiling
        };
        let report = run(scenario.request(&mutants, &FIXED), &Jit, workers, local).unwrap();
        assert_eq!(report.work.preparations, 1);
        assert_eq!(
            report.mutants[0].stop.as_ref().unwrap().cause,
            CampaignStop::CodeBytes
        );
    }
    let probe = Probe::new(Mode::RefuseFirstMutant);
    let local = CampaignLimits {
        compile_steps: 2 * ceiling.prepare.compile_steps,
        ..ceiling
    };
    let report = run(scenario.request(&mutants, &FIXED), &probe, 2, local).unwrap();
    assert!(matches!(
        report.mutants[0].stop.as_ref().unwrap().cause,
        CampaignStop::Prepare(_)
    ));
    assert_eq!(
        report.mutants[1].stop.as_ref().unwrap().cause,
        CampaignStop::CompileSteps
    );
    assert_eq!(probe.preparations.load(Ordering::Relaxed), 2);
}

#[test]
#[trace("FR-1075-AC-2")]
fn competing_rows_stop_at_the_same_canonical_failure() {
    let scenario = Scenario::new(&["x <= 7"]);
    let mutants = scenario.variants();
    for workers in [1, 2, 4] {
        let probe = Probe::new(Mode::StopAdjacent);
        let report = run(
            scenario.request(&mutants, &FIXED),
            &probe,
            workers,
            limits(),
        )
        .unwrap();
        let mutant = &report.mutants[0];
        assert_eq!(mutant.verified_rows, 4);
        assert_eq!(mutant.stop.as_ref().unwrap().ordinal, Some(4));
        assert!(matches!(
            mutant.stop.as_ref().unwrap().cause,
            CampaignStop::Window(fsl_analyze::semantic_mutation::WindowFault::Disagreement {
                ordinal: 4
            })
        ));
        assert_eq!(report.work.executed, 19);
        assert_eq!(report.work.committed, 15);
        assert_eq!(mutant.suite, SuiteDisposition::Incomplete);
    }
}

#[test]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn forged_screening_cannot_establish_equivalence_or_hide_an_earlier_witness() {
    let scenario = Scenario::new(&["x <= 7"]);
    let mutants = scenario.variants();
    for mode in [Mode::HideBoth, Mode::HideFirst] {
        let probe = Probe::new(mode);
        let report = run(scenario.request(&mutants, &FIXED), &probe, 4, limits()).unwrap();
        let mutant = &report.mutants[0];
        assert_eq!(mutant.disposition, Disposition::Unresolved);
        assert_eq!(
            mutant.stop.as_ref().unwrap().cause,
            CampaignStop::Window(fsl_analyze::semantic_mutation::WindowFault::Disagreement {
                ordinal: 6
            })
        );
        assert_eq!(mutant.stop.as_ref().unwrap().ordinal, Some(6));
        assert!(mutant.semantic.mutant_only.is_none());
        assert_eq!(report.sensitivity, None);
    }
}

#[test]
#[trace("FR-1075-AC-1")]
fn earlier_witness_wins_when_the_later_proposal_completes_first() {
    let scenario = Scenario::new(&["x <= 7"]);
    let mutants = scenario.variants();
    let probe = Probe::new(Mode::Reverse);
    let local = CampaignLimits {
        window_rows: 2,
        ..limits()
    };
    let report = run(scenario.request(&mutants, &FIXED), &probe, 2, local).unwrap();
    assert_eq!(*probe.order.completed.lock().unwrap(), [7, 6]);
    assert_eq!(
        report.mutants[0]
            .semantic
            .mutant_only
            .as_ref()
            .unwrap()
            .input,
        6
    );
}

#[test]
#[trace("FR-1075-AC-2")]
fn invalid_scope_refuses_before_preparation_and_unsupported_stays_distinct() {
    let scenario = Scenario::new(&["x <= 7"]);
    let unsupported = checked("smaller-domain", Domain { first: 0, last: 9 }, "x <= 7");
    let mut mutants = scenario.variants();
    mutants[0].predicate.package = unsupported.package();
    let probe = Probe::new(Mode::HideFirst);
    let invalid = [FixedCase {
        ordinal: 11,
        expected: true,
    }];
    assert!(matches!(
        run(scenario.request(&mutants, &invalid), &probe, 4, limits()),
        Err(CampaignRefusal::FixedScope)
    ));
    let mut request = scenario.request(&mutants, &FIXED);
    request.domain = Domain {
        first: i64::MIN,
        last: i64::MAX,
    };
    assert!(matches!(
        run(request, &probe, 4, limits()),
        Err(CampaignRefusal::Domain)
    ));
    assert_eq!(probe.preparations.load(Ordering::Relaxed), 0);

    let report = run(scenario.request(&mutants, &FIXED), &Jit, 4, limits()).unwrap();
    assert_eq!(report.mutants[0].disposition, Disposition::Unsupported);
    assert_eq!(report.work.preparations, 1);
    assert_eq!(report.sensitivity, None);
}

#[derive(Clone, Copy)]
enum Mode {
    HideBoth,
    HideFirst,
    Reverse,
    StopAdjacent,
    RefuseFirstMutant,
}

#[derive(Default)]
struct CompletionOrder {
    completed: Mutex<Vec<i64>>,
    changed: Condvar,
}

impl CompletionOrder {
    fn record(&self, input: i64) {
        let mut completed = self.completed.lock().unwrap();
        if input == 6 {
            let (observed, wait) = self
                .changed
                .wait_timeout_while(completed, Duration::from_secs(10), |observed| {
                    observed.is_empty()
                })
                .unwrap();
            assert!(
                !wait.timed_out(),
                "row 7 must finish while row 6 is in flight"
            );
            completed = observed;
        }
        completed.push(input);
        self.changed.notify_all();
    }
}

struct Probe {
    mode: Mode,
    preparations: AtomicUsize,
    order: Arc<CompletionOrder>,
}

impl Probe {
    fn new(mode: Mode) -> Self {
        Self {
            mode,
            preparations: AtomicUsize::new(0),
            order: Arc::default(),
        }
    }
}

struct Probed<'p> {
    prepared: PreparedJit<'p>,
    mode: Option<Mode>,
    order: Arc<CompletionOrder>,
}

impl ExecutionBackend for Probe {
    type Prepared<'p> = Probed<'p>;

    fn backend_kind(&self) -> ExecutionBackendChoice {
        ExecutionBackendChoice::Jit
    }

    fn prepare<'p>(
        &self,
        package: &'p fsl_package::CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared<'p>, PrepareFailure> {
        let ordinal = self.preparations.fetch_add(1, Ordering::Relaxed);
        if ordinal == 1 && matches!(self.mode, Mode::RefuseFirstMutant) {
            return Err(PrepareFailure::Stopped(storage_stop()));
        }
        Ok(Probed {
            prepared: Jit.prepare(package, entries, limits, cancel)?,
            mode: (ordinal > 0).then_some(self.mode),
            order: Arc::clone(&self.order),
        })
    }
}

fn storage_stop() -> Stop {
    Stop::Physical(PhysicalStop::WorkspaceLimit {
        class: StorageClass::Workspace,
        bound: 1,
        requested: Needed::from_size(2),
    })
}

impl PreparedEntries for Probed<'_> {
    fn unsupported(&self) -> &[(EntrySelection, filament_eval::UnsupportedEntry)] {
        self.prepared.unsupported()
    }

    fn call(&self, request: PreparedCall<'_, '_>) -> Result<Evaluation, CallFailure> {
        let input_is = |input| match request.arguments {
            [Value::Integer(value)] => *value == Integer::from(input),
            _ => false,
        };
        let at_six = input_is(6_i64);
        let at_seven = input_is(7_i64);
        if matches!(self.mode, Some(Mode::StopAdjacent)) && (input_is(4) || input_is(5)) {
            return Err(CallFailure::Storage {
                parameter: 0,
                stop: storage_stop(),
            });
        }
        let mut result = self.prepared.call(request)?;
        if matches!(self.mode, Some(Mode::HideFirst | Mode::HideBoth)) && at_six
            || matches!(self.mode, Some(Mode::HideBoth)) && at_seven
        {
            result.outcome = FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false)));
        }
        if matches!(self.mode, Some(Mode::Reverse)) && (at_six || at_seven) {
            self.order.record(if at_six { 6 } else { 7 });
        }
        Ok(result)
    }

    fn evaluate(
        &self,
        clause: &QualifiedName,
        input: &fsl_semantics::model::observation::AdmittedObservations,
        limits: &CallLimits,
        ctx: &mut fsl_eval::context::EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        self.prepared.evaluate(clause, input, limits, ctx, cancel)
    }

    fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        input: &fsl_semantics::model::observation::AdmittedObservations,
        limits: &CallLimits,
        ctx: &mut fsl_eval::context::EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<fsl_eval::value::ClauseEvaluation, CallFailure> {
        self.prepared
            .evaluate_clause(clause, input, limits, ctx, cancel)
    }

    fn evaluate_expression(
        &self,
        expression: &filament_checked::model::expression::ExpressionRecord,
        arguments: &[Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &CallLimits,
        ctx: &mut fsl_eval::context::EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        self.prepared
            .evaluate_expression(expression, arguments, environment, limits, ctx, cancel)
    }
}
