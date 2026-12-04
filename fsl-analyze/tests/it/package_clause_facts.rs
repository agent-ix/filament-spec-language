// SPDX-License-Identifier: AGPL-3.0-or-later
//! Paired source/package controls for the clause-fact inventory.

use fsl_package::AnalysisView;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, counter_request, package_selection, request_over, Run, Workspace, HANDOFF,
};

fn report_source(name: &str, source: &Run) {
    eprintln!(
        "inventory-source {name}: exit={} records={} diagnostics={}",
        source.exit,
        source.document()["items"],
        source.document()["diagnostics"]
    );
}

fn package_run(ws: &Workspace, path: &std::path::Path) -> Run {
    let request: Value =
        serde_json::from_slice(&std::fs::read(path).expect("request")).expect("request JSON");
    let (members, _) = package_selection(ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("remove source");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove retained sources");
    analyze(
        &ws.write(
            "package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    )
}

fn assert_pair(name: &str, source: &Run, package: &Run) {
    eprintln!(
        "{name}: source={} {}; package={} {}",
        source.exit,
        source.document(),
        package.exit,
        package.document()
    );
    assert_eq!(package.exit, source.exit, "{name}");
    for member in ["items", "aggregate", "category", "registry", "diagnostics"] {
        assert_eq!(
            package.document()[member],
            source.document()[member],
            "{name}: {member}"
        );
    }
}

#[trace("FR-531-AC-72", "FR-940-AC-6", "FR-850-AC-2")]
#[test]
fn clause_fact_inventory_step_interval() {
    let ws = Workspace::new("clause-fact-step-interval");
    let body =
        crate::analyze_cli_support::clause("Claim", "", "eventually[1,3] holds(c.value = 3)");
    let path = counter_request(&ws, &body, json!([{"claim": "Claim"}]));
    let source = analyze(&path);
    let package = package_run(&ws, &path);
    assert_pair("interval", &source, &package);
    let model = std::fs::read(ws.path("model.json")).expect("model document");
    let models =
        fsl_semantics::model::intake::package_input([model.as_slice()]).expect("model intake");
    let bytes = std::fs::read(ws.path(&format!("{HANDOFF}/checked-package.json")))
        .expect("actual checked bytes");
    let admitted =
        fsl_package::admit_checked_package(&bytes, &models, fsl_package::V2ReadLimits::fixture())
            .expect("strict package admission");
    let mut budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let identities = fsl_package::ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).expect("identity bytes"),
        &admitted,
        &mut budget,
    )
    .expect("identity rows");
    let equality = fsl_package::ReadEqualityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/equality.json"))).expect("equality bytes"),
        &admitted,
    )
    .expect("equality rows");
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .expect("authentic supply");
    let row = bare.claim_name("Claim").expect("actual clause");
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        bare.node_key(&row.declaration)
            .expect("structural clause key"),
        filament_exact::Origin::new(filament_exact::Role::new("claim"), row.occurrence.ordinal),
    );
    let unmetered = bare.temporal_clause_form(&claim);
    let metered = bare.temporal_clause_form_for_use(&claim, &mut budget);
    assert!(
        unmetered.is_ok() && metered.is_ok(),
        "source-supported interval: unmetered={unmetered:?}; original-ledger={metered:?}"
    );
    let public = unmetered.expect("the public form retains intervals");
    let metered = metered.expect("the consuming-use form retains intervals");
    let run = bare.temporal_clause_run_form(&claim).expect("run form");
    let metered_run = bare
        .temporal_clause_run_form_for_use(&claim, &mut budget)
        .expect("consuming-use run form");
    assert_eq!(public.formula, run.formula);
    assert_eq!(metered.formula, metered_run.formula);
    let Some(fsl_semantics::check::PackageFormulaNode::Unary {
        interval: Some(fsl_semantics::check::CheckedInterval::Steps(interval)),
        ..
    }) = public.formula.first()
    else {
        panic!("the clause retains its checked step interval");
    };
    assert_eq!(interval.lower(), 1);
    assert_eq!(
        interval.upper(),
        filament_semantic_value::bound::TemporalUpper::Finite(3)
    );

    let mut denied = fsl_package::NativeJoinBudget::new(0, 0);
    let locus = filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::AdapterRow(7),
        form: "original-caller",
    };
    let first = denied
        .accounted_charge(
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            locus,
        )
        .expect_err("the caller's explicit zero allowance denies before reader entry");
    let error = bare
        .temporal_clause_form_for_use(&claim, &mut denied)
        .expect_err("the original denial is retained");
    let fsl_package::BareClauseFormRefusal::Use(
        fsl_package::occurrence_source::UseSourceRefusal::Native(error),
    ) = error
    else {
        panic!("the reader retains the original typed native refusal: {error:?}");
    };
    assert_eq!(error.denied(), Some(first));
    assert_eq!(error.locus(), Some(locus));
    assert_eq!(denied.first_unpaid(), Some(first));
    assert_eq!(denied.first_unpaid_locus(), Some(locus));
}

#[trace("FR-940-AC-39", "FR-940-AC-58")]
#[test]
fn clause_fact_inventory_candidate_bounded_probability_formula() {
    const UNIT: &str =
        include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native");
    const MODEL: &[u8] =
        include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json");
    const START: &[u8] =
        include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");
    for (name, formula) in [
        ("Single", "eventually[0,2] holds(m.delivered)"),
        (
            "Boolean",
            "eventually[0,2] (holds(m.delivered) or holds(m.attempts = 2))",
        ),
        ("Constant", "eventually[0,2] true"),
        ("Nested", "eventually[0,1] always[0,1] holds(m.delivered)"),
    ] {
        let ws = Workspace::new(&format!("clause-fact-probability-{name}"));
        let base = UNIT.replace(
            "model M =",
            "profile ev = \"filament.temporal.event-position.false-extension/v1\";\nmodel M =",
        );
        let unit = format!("{base}\nprobabilistic Claim using ev on M over (m: M::Msg) under every scheduler on origin {{ probability >= rational(9,10) [ {formula} ] }}");
        let path = request_over(
            &ws,
            &unit,
            MODEL,
            &[START.to_vec()],
            json!({"items": [{"claim": "Claim", "kind": "probabilistic-satisfaction", "probabilistic": {"evidence": "exact"}}]}),
        );
        let source = analyze(&path);
        report_source(name, &source);
        let package = package_run(&ws, &path);
        eprintln!(
            "{name}: source={} {}; package={} {}",
            source.exit,
            source.document(),
            package.exit,
            package.document()
        );
        if name == "Single" {
            assert_eq!(source.exit, 0, "{name}: {}", source.document());
            assert_pair(name, &source, &package);
        } else {
            assert_eq!(source.exit, 21, "{name}: {}", source.document());
            assert_eq!(package.exit, 21, "{name}: {}", package.document());
        }
    }
}

#[trace("FR-531-AC-74", "FR-531-AC-75", "FR-940-AC-39", "FR-940-AC-58")]
#[test]
fn clause_fact_inventory_candidate_probability_profiles() {
    const UNIT: &str =
        include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native");
    const MODEL: &[u8] =
        include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json");
    const START: &[u8] =
        include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");
    for (name, declaration) in [
        ("MixedMeasureProfiles", "temporal Other using inf over (m: M::Msg) clock \"model-steps\" on origin { always holds(m.attempts <= 2) } probabilistic Claim using ev on M over (m: M::Msg) under Even on origin { mean of (fraction holds(m.delivered) over [0,2]) >= 0.1 }"),
        ("MixedBoundedProfiles", "temporal Other using inf over (m: M::Msg) clock \"model-steps\" on origin { always holds(m.attempts <= 2) } probabilistic Claim using ev on M over (m: M::Msg) under Even on origin { probability >= rational(9,10) [ eventually[0,2] holds(m.delivered) ] }"),
    ] {
        let ws = Workspace::new(&format!("clause-fact-probability-{name}"));
        let base = UNIT.replace("model M =", "profile ev = \"filament.temporal.event-position.false-extension/v1\";\nmodel M =");
        let path = request_over(&ws, &format!("{base}\n{declaration}"), MODEL, &[START.to_vec()], json!({"items": [{"claim": "Claim", "kind": "probabilistic-satisfaction", "probabilistic": {"evidence": "exact"}}]}));
        let source = analyze(&path);
        assert_eq!(source.exit, 0, "{name}: {}", source.document());
        assert_eq!(source.item(0)["record"]["result"], "proved", "{name}");
        report_source(name, &source);
        let package = package_run(&ws, &path);
        assert_pair(name, &source, &package);
    }
}

#[trace("FR-531-AC-73", "FR-940-AC-39", "FR-850-AC-2")]
#[test]
fn clause_fact_inventory_on_each_probability() {
    const UNIT: &str =
        include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native");
    const MODEL: &[u8] =
        include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json");
    const START: &[u8] =
        include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");
    for (name, guard, threshold, exit) in [
        ("guarded-proof", "when (not m.delivered)", "9,10", 0),
        ("guarded-refutation", "when (not m.delivered)", "99,100", 10),
        ("unguarded-proof", "", "9,10", 0),
    ] {
        let ws = Workspace::new(&format!("clause-fact-probability-{name}"));
        let unit = format!("{UNIT}\nprobabilistic Claim using inf on M under Even on each (m: M::Msg) {guard} {{ probability >= rational({threshold}) [ eventually holds(m.delivered) ] }}");
        let path = request_over(
            &ws,
            &unit,
            MODEL,
            &[START.to_vec()],
            json!({"items": [{"claim": "Claim", "kind": "probabilistic-satisfaction", "probabilistic": {"evidence": "exact"}}]}),
        );
        let source = analyze(&path);
        assert_eq!(source.exit, exit, "{name}: {}", source.document());
        let package = package_run(&ws, &path);
        assert_pair(name, &source, &package);
    }
}

/// The source settles a LongRun claim beside a claim of another profile; the
/// package must read the claim's own recorded profile selection (STD-768,
/// IR-1649) and settle it equally. Red on main with the package refusal
/// `probabilistic-measure-profile`; the two-compatible-profiles refusal stays
/// in the emit tests (FR-531-AC-75).
#[trace("FR-531-AC-75")]
#[test]
fn mixed_long_run_profiles_require_the_shared_contract() {
    const UNIT: &str =
        include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native");
    const MODEL: &[u8] =
        include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json");
    const START: &[u8] =
        include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");
    let ws = Workspace::new("clause-fact-probability-MixedLongRunProfiles");
    let base = UNIT.replace(
        "model M =",
        "profile ev = \"filament.temporal.event-position.false-extension/v1\";\nmodel M =",
    );
    let unit = format!("{base}\nprobabilistic Other using ev on M over (m: M::Msg) under Even on origin {{ mean of (fraction holds(m.delivered) over [0,2]) >= 0.1 }} probabilistic Claim using inf on M over (m: M::Msg) under Even on origin {{ long_run_fraction holds(m.delivered) >= rational(9,10) }}");
    let path = request_over(
        &ws,
        &unit,
        MODEL,
        &[START.to_vec()],
        json!({"items": [{"claim": "Claim", "kind": "probabilistic-satisfaction", "probabilistic": {"evidence": "exact"}}]}),
    );
    let source = analyze(&path);
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(source.item(0)["record"]["result"], "proved");
    let package = package_run(&ws, &path);
    assert_pair("mixed-long-run", &source, &package);
}

#[trace("FR-940-AC-39", "FR-201-AC-81", "FR-204-AC-22")]
#[test]
fn clause_fact_inventory_probability_clock_predicate_source_boundary() {
    let ws = Workspace::new("clause-fact-clock-predicate");
    let profiles = "profile inf = \"filament.temporal.infinite-trace/v1\";\n";
    let declarations = format!("{}probabilistic Claim using inf on M over (c: M::Call) under every scheduler on origin {{ expected elapsed until holds(c.x >= 1 ms) <= 3 ms }}", crate::timed_world::DENSE);
    let document = crate::timed_world::document(&["x"], &[]);
    let world = crate::timed_world::world(&document, profiles, &declarations);
    let path = request_over(
        &ws,
        &crate::timed_world::unit_text(crate::timed_world::PACKAGE, profiles, &declarations),
        &document,
        &world.snapshots.into_values().collect::<Vec<_>>(),
        json!({"items": [{"claim": "Claim", "kind": "probabilistic-satisfaction", "probabilistic": {"evidence": "exact"}}]}),
    );
    let source = analyze(&path);
    let package = package_run(&ws, &path);
    report_source("probabilistic-clock-predicate", &source);
    assert_eq!(source.exit, 21, "{}", source.document());
    assert!(
        source.document()["diagnostics"]
            .to_string()
            .contains("clock-reading claim named outside its package"),
        "{}",
        source.document()
    );
    assert_eq!(package.exit, 21, "{}", package.document());
}

#[trace("FR-194-AC-7")]
#[test]
fn clause_fact_inventory_candidate_aggregate_model_subject() {
    let ws = Workspace::new("clause-fact-aggregate-model");
    let path = counter_request(&ws,
        "temporal Claim using ev over (c: M::Counter) clock \"model-steps\" on origin { always[0,2] (count over past[0,2] >= 1) }",
        json!([{"claim": "Claim"}]));
    let unit = std::fs::read_to_string(ws.path("program.fsl"))
        .expect("source unit")
        .replace(
            "model M =",
            "profile ev = \"filament.temporal.event-position.false-extension/v1\";\nmodel M =",
        );
    ws.write("program.fsl", unit.as_bytes());
    let source = analyze(&path);
    eprintln!(
        "aggregate/model: source={} {}",
        source.exit,
        source.document()
    );
    assert_eq!(source.exit, 21, "{}", source.document());
    assert!(
        source.document().to_string().contains("expression-form"),
        "{}",
        source.document()
    );
}

fn aggregate_record_pair(name: &str, formula: &str, trace: Value, work: Option<u64>) -> (Run, Run) {
    aggregate_record_reporting_pair(name, formula, trace, work, ReportingSource::Missing)
}

enum ReportingSource {
    Missing,
    WholeCallerDocument,
}

fn aggregate_record_reporting_pair(
    name: &str,
    formula: &str,
    trace: Value,
    work: Option<u64>,
    reporting: ReportingSource,
) -> (Run, Run) {
    let unit = format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nprofile e = \"filament.temporal.event-position.false-extension/v1\";\nrecord Reading {{ level: Int[0,9]; }}\ntemporal Count using e over (r: Reading) clock \"events\" on origin {{ {formula} }}\n");
    let clocks = json!({"events": {"kind": "event_position", "sequence_authority": "events"}});
    run_pair_over(name, &unit, clocks, "Count", trace, work, reporting)
}

fn run_pair_over(
    name: &str,
    unit: &str,
    clocks: Value,
    clause: &str,
    trace: Value,
    work: Option<u64>,
    reporting: ReportingSource,
) -> (Run, Run) {
    let ws = Workspace::new(&format!("clause-fact-aggregate-record-{name}"));
    ws.write("program.fsl", unit.as_bytes());
    let mut request = json!({"models": [], "program": {"source": {"file": "program.fsl", "authority": "test", "identity": "analyze-unit", "document": "AnalyzeUnit", "formal_revision": 1}}, "clocks": clocks, "clause": {"selection": {"temporal": {"name": clause, "trace": trace}}, "observations": {}}});
    if let Some(work) = work {
        request["clause"]["accounting"] = json!({"work_units": work});
    }
    let run = |members: Value, file: &str| {
        let path = ws.write(
            file,
            json!({"format": "native-run/1", "request": members})
                .to_string()
                .as_bytes(),
        );
        match fsl_command::command::run(&path, &crate::analyze_cli_support::Fr290) {
            Ok(result) => Run {
                exit: i32::from(result.exit_code),
                stdout: result.value.to_string().into_bytes(),
            },
            Err(error) => Run {
                exit: i32::from(error.category().exit_code()),
                stdout: error
                    .value()
                    .expect("refusal document")
                    .to_string()
                    .into_bytes(),
            },
        }
    };
    let source = run(request.clone(), "source-run.json");
    let (mut members, _) = package_selection(&ws, &request);
    std::fs::remove_file(ws.path("program.fsl")).expect("remove source");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove retained sources");
    match reporting {
        ReportingSource::WholeCallerDocument => {
            ws.write("caller-source.fsl", unit.as_bytes());
            members["sources"] = json!([{"file": "caller-source.fsl", "authority": "test", "identity": "analyze-unit", "document": "AnalyzeUnit", "formal_revision": 1}]);
        }
        ReportingSource::Missing if trace.get("progressed").is_some() && work.is_none() => {
            assert_package_only_progressed(&ws, &source, &trace);
        }
        ReportingSource::Missing => {}
    }
    let package = run(members, "package-run.json");
    eprintln!(
        "aggregate-record-{name}: source={} {}; package={} {}",
        source.exit,
        source.document(),
        package.exit,
        package.document()
    );
    (source, package)
}

fn assert_package_only_progressed(ws: &Workspace, source: &Run, trace: &Value) {
    use fsl_eval::temporal::{ProgressClosure, ProgressCompleteness, WindowVerdict};

    assert!(!ws.path("program.fsl").exists());
    assert!(!ws.path(&format!("{HANDOFF}/sources")).exists());
    let models = fsl_semantics::model::intake::package_input(std::iter::empty::<&[u8]>())
        .expect("no imported model packages");
    let bytes = std::fs::read(ws.path(&format!("{HANDOFF}/checked-package.json")))
        .expect("actual checked bytes");
    let admitted =
        fsl_package::admit_checked_package(&bytes, &models, fsl_package::V2ReadLimits::fixture())
            .expect("strict package admission");
    let mut budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let identities = fsl_package::ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).expect("identities"),
        &admitted,
        &mut budget,
    )
    .expect("authentic identity rows");
    let equality = fsl_package::ReadEqualityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/equality.json"))).expect("equality"),
        &admitted,
    )
    .expect("authentic equality rows");
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .expect("original supplied witnesses");
    let row = bare.claim_name("Count").expect("actual clause");
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        bare.node_key(&row.declaration)
            .expect("structural clause key"),
        filament_exact::Origin::new(filament_exact::Role::new("claim"), row.occurrence.ordinal),
    );
    let world = bare.world().expect("package type environment");
    let clause = fsl_semantics::check::CheckedTemporalClause::of_package_run_form(
        bare.temporal_clause_run_form_for_use(&claim, &mut budget)
            .expect("admitted aggregate form"),
        world.types(),
        filament_semantic_value::checking::CheckingLimits::default().nodes(),
    )
    .expect("existing run-form conversion");
    let filament_exact::ValueType::Composite(record) = &clause.over().1 else {
        panic!("the actual record subject is retained");
    };
    let samples: Vec<_> = trace["progressed"]["positions"]
        .as_array()
        .expect("positions")
        .iter()
        .map(|position| {
            fsl_semantics::model::observation::admit_record_sample(
                world.types(),
                record,
                &serde_json::to_vec(&position["sample"]).expect("sample bytes"),
            )
            .expect("the original record sample")
        })
        .collect();
    let observations = source.document()["ledger"]["entries"][0]["covered"]
        .as_array()
        .expect("the source's admitted original observations")
        .iter()
        .map(|row| {
            row["identity"]
                .as_str()
                .expect("original identity")
                .to_owned()
        })
        .collect();
    let evaluator_clause = clause.evaluator_view();
    let mut meter = filament_exact::Meter::new(fsl_replay::AccountingLimits::default().0);
    let window = fsl_eval::temporal::TimestampedTrace::admit_progressed(
        &fsl_eval::temporal::evidence::ClauseFacts::of_checked(&evaluator_clause),
        observations,
        fsl_eval::temporal::SampleProgress {
            watermark: 3,
            completeness: ProgressCompleteness::Complete { through: 3 },
            scope: ProgressClosure::Open,
            execution: ProgressClosure::Open,
            lower_boundary: fsl_eval::temporal::LowerBoundary::AuthoritativeOrigin,
        },
        &mut meter,
    )
    .expect("original temporal profile")
    .expect("original progress");
    let budget = std::sync::Mutex::new(budget);
    let evaluated = fsl_eval::temporal::evaluate_package_window_with_aggregates(
        &bare,
        &evaluator_clause,
        claim.node(),
        fsl_eval::temporal::PackagePositions::Samples(&samples),
        &window,
        fsl_eval::temporal::WindowValuations {
            max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
            absent: &[],
            classes: &[],
            silent_from: Some(u64::try_from(window.observed()).expect("observed length")),
        },
        &mut meter,
        clause.aggregates(),
        Some((&claim, &budget)),
    );
    assert!(evaluated.stopped.is_none(), "{:?}", evaluated.stopped);
    let evaluation = evaluated
        .result
        .expect("the existing package-only evaluator settles");
    match source.exit {
        0 => assert_eq!(evaluation.verdict, WindowVerdict::Holds),
        10 => {
            assert!(matches!(evaluation.verdict, WindowVerdict::Violated { at } if at.index() == 0))
        }
        other => panic!("the genuine source oracle did not settle: {other}"),
    }
}

fn finite_samples(levels: &[i64]) -> Value {
    json!({"finite": levels.iter().map(|level| json!({"sample": {"level": {"integer": level.to_string()}}})).collect::<Vec<_>>()})
}

fn progressed_samples(levels: &[i64]) -> Value {
    let through = u64::try_from(levels.len()).expect("fixture length");
    json!({"progressed": {"positions": finite_samples(levels)["finite"], "progress": {"watermark": through, "completeness": {"complete": {"through": through}}, "scope": "open", "execution": "open"}, "lower_boundary": "authoritative-origin", "binding": {"profile": "filament.temporal.event-position.false-extension/v1", "clock": "events", "parameters": {"kind": "event_position", "sequence_authority": "events"}}}})
}

#[trace("FR-531-AC-76", "FR-531-AC-78", "FR-850-AC-2")]
#[test]
fn clause_fact_inventory_aggregate_record_trace() {
    let mut failures = Vec::new();
    for (name, trace, threshold, exit) in [
        (
            "finite",
            json!({"finite": [{"sample": {"level": {"integer": "0"}}}, {"sample": {"level": {"integer": "2"}}}, {"sample": {"level": {"integer": "3"}}}]}),
            5,
            0,
        ),
        (
            "finite-refutation",
            json!({"finite": [{"sample": {"level": {"integer": "0"}}}, {"sample": {"level": {"integer": "2"}}}, {"sample": {"level": {"integer": "3"}}}]}),
            1,
            10,
        ),
        ("progressed", progressed_samples(&[0, 2, 3]), 5, 0),
        (
            "progressed-refutation",
            progressed_samples(&[0, 2, 3]),
            1,
            10,
        ),
    ] {
        let formula = format!("always[0,2] (count where holds(r.level > 1) over past[0,2] min_count 0 <= {threshold})");
        let (source, package) = if trace.get("progressed").is_some() {
            aggregate_record_reporting_pair(
                name,
                &formula,
                trace,
                None,
                ReportingSource::WholeCallerDocument,
            )
        } else {
            aggregate_record_pair(name, &formula, trace, None)
        };
        assert_eq!(source.exit, exit, "{name}: {}", source.document());
        if package.exit != source.exit || package.document() != source.document() {
            failures.push(name);
        }
    }
    assert!(
        failures.is_empty(),
        "source-supported aggregate parity: {failures:?}"
    );
}

#[trace("FR-531-AC-78", "FR-283-AC-18", "FR-283-AC-19")]
#[test]
fn progressed_aggregate_evaluates_without_text_and_reports_the_original_missing_source() {
    for (name, threshold, exit) in [
        ("missing-source-proof", 5, 0),
        ("missing-source-refutation", 1, 10),
    ] {
        let formula = format!("always[0,2] (count where holds(r.level > 1) over past[0,2] min_count 0 <= {threshold})");
        let (source, package) =
            aggregate_record_pair(name, &formula, progressed_samples(&[0, 2, 3]), None);
        assert_eq!(source.exit, exit, "{}", source.document());
        assert_eq!(package.exit, 20, "{}", package.document());
        assert_eq!(
            package.document(),
            json!({
                "format": "native-run-result/2", "basis": "unavailable", "stage": "call",
                "code": "invalid_runtime_input", "cause": "missing-member", "details": {"field": "sources"},
                "message": "the source SourceIdentity { authority: \"test\", identity: \"analyze-unit\" } is not supplied for the region it is cited at in clause `Count`",
            })
        );
    }
}

#[trace("FR-531-AC-78", "FR-850-AC-2")]
#[test]
fn progressed_aggregate_keeps_the_callers_zero_work_allowance() {
    let (source, package) = aggregate_record_pair(
        "progressed-zero-work",
        "always[0,2] (count where holds(r.level > 1) over past[0,2] min_count 0 <= 5)",
        progressed_samples(&[0, 2, 3]),
        Some(0),
    );
    assert_eq!(source.exit, 22, "{}", source.document());
    assert!(source.document().to_string().contains("work_units"));
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(
        package.document(),
        source.document(),
        "original progressed zero-work report"
    );
}

#[trace("FR-531-AC-77", "FR-850-AC-2", "FR-194-AC-2")]
#[test]
fn finite_aggregate_value_and_predicate_slots_keep_hand_values() {
    for (name, atom, exit) in [
        ("sum", "sum of r.level over past[0,2] = 7", 0),
        ("sum-refuted", "sum of r.level over past[0,2] = 6", 10),
        ("minimum", "min of r.level over past[0,2] = 1", 0),
        ("minimum-refuted", "min of r.level over past[0,2] = 2", 10),
        ("maximum", "max of r.level over past[0,2] = 4", 0),
        ("maximum-refuted", "max of r.level over past[0,2] = 3", 10),
        ("median", "quantile 0.5 of r.level over past[0,2] = 2", 0),
        (
            "median-refuted",
            "quantile 0.5 of r.level over past[0,2] = 3",
            10,
        ),
        ("count-without-filter", "count over past[0,2] = 3", 0),
        (
            "count-without-filter-refuted",
            "count over past[0,2] = 2",
            10,
        ),
        (
            "nonliteral-threshold",
            "sum of r.level over past[0,2] = r.level + 5",
            0,
        ),
        (
            "nonliteral-threshold-refuted",
            "sum of r.level over past[0,2] = r.level + 4",
            10,
        ),
    ] {
        let (source, package) = aggregate_record_pair(
            name,
            &format!("always[2,2] ({atom})"),
            finite_samples(&[1, 4, 2]),
            None,
        );
        assert_eq!(source.exit, exit, "{name}: {}", source.document());
        assert_eq!(package.exit, source.exit, "{name}: {}", package.document());
        assert_eq!(package.document(), source.document(), "{name}");
    }
    for (name, comparison, exit) in [("fraction", ">=", 0), ("fraction-refuted", ">", 10)] {
        let formula = format!(
            "always[3,3] (fraction holds(r.level > 0) over past[0,3] {comparison} rational(3,4))"
        );
        let (source, package) =
            aggregate_record_pair(name, &formula, finite_samples(&[1, 0, 1, 1]), None);
        assert_eq!(source.exit, exit, "{name}: {}", source.document());
        assert_eq!(package.exit, source.exit, "{name}: {}", package.document());
        assert_eq!(package.document(), source.document(), "{name}");
    }
    let (source, package) = aggregate_record_pair(
        "capture",
        "capture initial: Int[0,9] = r.level; always[2,2] (sum of initial over past[0,2] = 3)",
        finite_samples(&[1, 4, 2]),
        None,
    );
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(
        package.document(),
        source.document(),
        "captured aggregate value"
    );
}

#[trace("FR-531-AC-77", "FR-850-AC-2")]
#[test]
fn finite_aggregate_keeps_the_callers_zero_work_allowance() {
    let (source, package) = aggregate_record_pair(
        "zero-work",
        "always[0,2] (count where holds(r.level > 1) over past[0,2] min_count 0 <= 5)",
        finite_samples(&[0, 2, 3]),
        Some(0),
    );
    assert_eq!(source.exit, 22, "{}", source.document());
    assert!(
        source.document().to_string().contains("work_units"),
        "{}",
        source.document()
    );
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(
        package.document(),
        source.document(),
        "original zero-work report"
    );
}

/// ADR-023 section 3 and ADR-014 A-3 record a universal hyper clause over
/// `behaviours` under the infinite-trace profile as `temporal-satisfaction`
/// with an `Unbounded` extent whose domain is its infinite trace; FR-097-AC-3
/// classifies that domain as having no available finite bound. Both routes
/// read the one checked requirement.
#[trace("FR-097-AC-3", "FR-850-AC-2")]
#[test]
fn hyper_item_extent_is_the_checked_infinite_trace_extent_on_both_routes() {
    for (name, traces, negations) in [
        ("two-traces", "forall trace a of M forall trace b of M", 2),
        (
            "four-traces-96-negations",
            "forall trace a of M forall trace b of M forall trace d of M forall trace e of M",
            96,
        ),
    ] {
        let ws = Workspace::new(&format!("clause-fact-hyper-extent-{name}"));
        let body = format!(
            "terminal Done using v on M any;\nhyper Claim using t0 over behaviours {traces} {{ {}true }}",
            "not ".repeat(negations)
        );
        let path = counter_request(&ws, &body, json!([{"claim": "Claim"}]));
        let source = analyze(&path);
        report_source(name, &source);
        assert_eq!(source.exit, 0, "{name}: {}", source.document());
        let package = package_run(&ws, &path);
        assert_pair(name, &source, &package);
        for run in [&source, &package] {
            assert_eq!(
                run.item(0)["request"]["extent"],
                json!({"classification": "unbounded", "finite_bound_available": false}),
                "{name}: {}",
                run.document()
            );
        }
    }
}

/// FR-173: a hyper clause under the event-position profile has no
/// infinite-trace domain, so its checked requirement extent is `Bounded`.
/// `Resolver::hyper` admits this profile, so a regression to a hard-coded
/// `Unbounded` on the package route fails here.
#[trace("FR-097-AC-3", "FR-850-AC-2")]
#[test]
fn event_position_hyper_item_extent_is_bounded_on_both_routes() {
    use crate::hyper_world::{request_files_over_starts, Vault, STARTS};
    let declaration =
        "hyper EventPosition using ep over behaviours (v: V::Vault) forall trace a of V { true }";
    let (unit, model, snapshots) =
        request_files_over_starts(Vault::Secure, false, &STARTS, declaration);
    let ws = Workspace::new("clause-fact-hyper-extent-event-position");
    let path = request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [{"claim": "EventPosition", "temporal": {"max_depth": 1}}]}),
    );
    let source = analyze(&path);
    report_source("event-position", &source);
    let package = package_run(&ws, &path);
    assert_pair("event-position", &source, &package);
    for run in [&source, &package] {
        assert_eq!(
            run.item(0)["request"]["extent"],
            json!({"classification": "bounded", "bounds": []}),
            "{}",
            run.document()
        );
    }
}

const DURATION_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\nprofile w = \"filament.temporal.timestamped-event.finite-window/v1\";\nrecord Resp { latency: Quantity<ms>; }\ndimension Time;\nunit s : Time = rational(1, 1);\nunit ms : Time = rational(1, 1000) * s;\n";

/// FR-194-AC-1's twenty latencies stamped 0 to 19 ms, as a timestamped trace.
fn duration_trace(through: u64, watermark: u64, missing: &[u64]) -> Value {
    let clock = json!({"kind": "timestamped_event", "timestamp_unit": "ms"});
    let observations: Vec<Value> = (0_u64..20)
        .map(|stamp| {
            let value = match stamp {
                18 => 6,
                19 => 7,
                _ => 1,
            };
            json!({"position": {"sample": {"latency": {"kind": "quantity", "unit": "ms",
                "magnitude": {"kind": "rational", "numerator": value.to_string(), "denominator": "1"}}}},
                "stamp": stamp})
        })
        .collect();
    let missing: Vec<Value> = missing
        .iter()
        .map(|position| json!({"position": position, "atom": 1}))
        .collect();
    json!({"timestamped": {"observations": observations,
        "progress": {"watermark": watermark, "completeness": {"complete": {"through": through}},
            "scope": "closed", "execution": "closed"},
        "lower_boundary": "authoritative-origin",
        "binding": {"profile": "filament.temporal.timestamped-event.finite-window/v1",
            "clock": "plant-ms", "parameters": clock},
        "missing": missing}})
}

/// FR-194-AC-1, AC-13, AC-16, AC-17 over a duration-window aggregate: the
/// package route settles each exactly as the source route does.
#[trace(
    "FR-194-AC-1",
    "FR-194-AC-13",
    "FR-194-AC-16",
    "FR-194-AC-17",
    "FR-850-AC-2"
)]
#[test]
fn clause_fact_inventory_duration_window_aggregate() {
    let clocks = json!({"plant-ms": {"kind": "timestamped_event", "timestamp_unit": "ms"}});
    let mut failures = Vec::new();
    for (name, quantile, trace, exit) in [
        (
            "violated",
            "0.95",
            duration_trace(300_000, 300_000, &[]),
            Some(10),
        ),
        (
            "holds",
            "0.9",
            duration_trace(300_000, 300_000, &[]),
            Some(0),
        ),
        (
            "incomplete-window",
            "0.95",
            duration_trace(9, 19, &[]),
            None,
        ),
        (
            "missing-valuation",
            "0.95",
            duration_trace(300_000, 300_000, &[18]),
            Some(11),
        ),
    ] {
        let unit = format!("{DURATION_UNIT}temporal P using w over (r: Resp) clock \"plant-ms\" on origin {{ always[0, 300000] (quantile {quantile} of r.latency over past[0 ms, 300 s] <= 5 ms) }}\n");
        let (source, package) = run_pair_over(
            &format!("duration-{name}"),
            &unit,
            clocks.clone(),
            "P",
            trace,
            None,
            ReportingSource::Missing,
        );
        if let Some(exit) = exit {
            assert_eq!(source.exit, exit, "{name}: {}", source.document());
        }
        if package.exit != source.exit || package.document() != source.document() {
            failures.push(name);
        }
    }
    assert!(
        failures.is_empty(),
        "source-supported duration aggregate parity: {failures:?}"
    );
}

/// FR-212-AC-3: a clause's protocol fairness targets (branch, attempt and
/// root spellings) are settled by the source route. The package form holds
/// operation fairness only, so the package refuses `fairness-target`; this
/// control stays red until the package carries protocol fairness (PR #4853
/// shares the files that fix it).
#[trace("FR-212-AC-3", "FR-940-AC-6", "FR-850-AC-8")]
#[test]
fn clause_fact_inventory_protocol_fairness_target() {
    use crate::analyze_cli_support::litmus_request;
    use crate::litmus::{sb_run, sb_unit, NO_BOTH_ZERO};
    let mut failures = Vec::new();
    for (name, fairness) in [
        ("branch", "fair weak whole SB::Both::left;"),
        ("root", "fair weak whole SB;"),
        ("attempt", "fair weak each SB::Both::left::L::Sx;"),
    ] {
        let body = sb_unit(&sb_run("", "", "")).replace(
            NO_BOTH_ZERO,
            &format!("temporal NoBothZero using t0 over (k: M::Core) clock \"model-steps\" on origin {{ {fairness} always holds(not (k.r1 = 0 and k.r2 = 0)) }}\n"),
        );
        let ws = Workspace::new(&format!("clause-fact-protocol-fairness-{name}"));
        let binding = json!({"type": "model-binding", "selection": "test/litmus"});
        let path = litmus_request(
            &ws,
            &body,
            json!({"subject": {"protocol": {"protocol": "SB",
                "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
                "roles": {"w": binding, "c": binding}}},
                "items": [{"claim": "NoBothZero"}]}),
        );
        let source = analyze(&path);
        report_source(name, &source);
        assert_eq!(source.exit, 0, "{name}: {}", source.document());
        let package = package_run(&ws, &path);
        if package.exit != source.exit || package.document()["items"] != source.document()["items"]
        {
            failures.push((name, package.document()["diagnostics"].to_string()));
        }
    }
    assert!(
        failures.is_empty(),
        "source-supported protocol fairness parity: {failures:?}"
    );
}

/// FR-875-AC-7 and FR-940-AC-39: each exact form activated `on each`, over
/// the `link` fixture, guarded and unguarded. Records the source exit per
/// form; any form the source settles must settle identically from its
/// package. Eventuality is covered by
/// `clause_fact_inventory_on_each_probability`.
#[trace("FR-875-AC-7", "FR-940-AC-39", "FR-850-AC-2")]
#[test]
fn clause_fact_inventory_on_each_other_exact_forms() {
    const UNIT: &str =
        include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native");
    const MODEL: &[u8] =
        include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json");
    const START: &[u8] =
        include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");
    let mut failures = Vec::new();
    for (name, profile, body) in [
        (
            "always",
            "inf",
            "probability >= rational(9,10) [ always holds(m.attempts <= 2) ]",
        ),
        (
            "until",
            "inf",
            "probability >= rational(9,10) [ holds(m.attempts < 2) until holds(m.delivered) ]",
        ),
        (
            "bounded-eventually",
            "ev",
            "probability >= rational(9,10) [ eventually[0,2] holds(m.delivered) ]",
        ),
        (
            "bounded-always",
            "ev",
            "probability >= rational(9,10) [ always[0,2] holds(m.attempts <= 2) ]",
        ),
        (
            "expected-reward",
            "inf",
            "expected accumulate cost until holds(m.delivered or m.attempts = 2) <= rational(6,5)",
        ),
        (
            "long-run-fraction",
            "inf",
            "long_run_fraction holds(m.delivered) >= rational(9,10)",
        ),
        (
            "mean-of-fraction",
            "ev",
            "mean of (fraction holds(m.delivered) over [0,2]) >= 0.1",
        ),
    ] {
        for guard in ["", "when (not m.delivered)"] {
            let label = format!("{name}{}", if guard.is_empty() { "" } else { "-guarded" });
            let ws = Workspace::new(&format!("clause-fact-on-each-{label}"));
            let base = UNIT.replace(
                "model M =",
                "profile ev = \"filament.temporal.event-position.false-extension/v1\";\nmodel M =",
            );
            let unit = format!("{base}\nprobabilistic Claim using {profile} on M under Even on each (m: M::Msg) {guard} {{ {body} }}");
            let path = request_over(
                &ws,
                &unit,
                MODEL,
                &[START.to_vec()],
                json!({"items": [{"claim": "Claim", "kind": "probabilistic-satisfaction", "probabilistic": {"evidence": "exact"}}]}),
            );
            let source = analyze(&path);
            report_source(&label, &source);
            let package = package_run(&ws, &path);
            eprintln!(
                "on-each {label}: source={} package={} {}",
                source.exit,
                package.exit,
                package.document()["diagnostics"]
            );
            if package.exit != source.exit
                || package.document()["items"] != source.document()["items"]
            {
                failures.push((label, source.exit, package.exit));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "source/package disagreement (label, source exit, package exit): {failures:?}"
    );
}

/// FR-940-AC-16: the package normal form equals the source's. The package
/// route meters its normal form against a fixed internal allowance and
/// refuses `hyper-normal-form-work` when it is spent, while the source
/// route's normal form is unmetered. A deep negation chain finds the depth
/// at which a clause the source settles exhausts that allowance.
#[trace("FR-940-AC-16", "FR-850-AC-2")]
#[test]
fn clause_fact_inventory_hyper_normal_form_bound() {
    let mut failures = Vec::new();
    for negations in [96_usize, 512, 2048] {
        let ws = Workspace::new(&format!("clause-fact-hyper-normal-{negations}"));
        let body = format!(
            "terminal Done using v on M any;\nhyper Claim using t0 over behaviours forall trace a of M forall trace b of M {{ {}true }}",
            "not ".repeat(negations)
        );
        let path = counter_request(&ws, &body, json!([{"claim": "Claim"}]));
        let source = analyze(&path);
        report_source(&format!("hyper-{negations}"), &source);
        let package = package_run(&ws, &path);
        eprintln!(
            "hyper-{negations}: source={} package={} {}",
            source.exit,
            package.exit,
            package.document()["diagnostics"]
        );
        if package.exit != source.exit || package.document()["items"] != source.document()["items"]
        {
            failures.push((negations, source.exit, package.exit));
        }
    }
    assert!(
        failures.is_empty(),
        "source/package disagreement (negations, source exit, package exit): {failures:?}"
    );
}
