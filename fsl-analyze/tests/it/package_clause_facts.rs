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

fn protocol_fairness_request(ws: &Workspace, target: &str) -> std::path::PathBuf {
    let mut documents = crate::fill::Documents::new();
    documents.start("s0", &[("c", 0)]);
    let body = format!("{}\nprotocol R using p over (k: M::Cell) on origin {{
        role w on M::Cell;
        run sequence Main {{ attempt Work by w on M::Cell::inc contracts [IncPre, IncPost] as (worked: Boolean) {{ true }}; }}
        finish Done as (d: Boolean) {{ true }};
    }}
    temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin {{
        fair weak {target}; eventually holds(k.v = 1)
    }}", crate::fill::contracts("self.v = 0"));
    request_over(
        ws,
        &crate::fill::unit_text(&body),
        &crate::fill::document(),
        &documents.snapshots.into_values().collect::<Vec<_>>(),
        json!({"subject": {"protocol": {"protocol": "R", "over": {"reference": {"population": "ix://test/fill/cells", "key": "c"}}, "roles": {"w": {"type": "model-binding", "selection": "test/fill"}}}}, "items": [{"claim": "Claim"}]}),
    )
}

#[trace("FR-940-AC-6", "FR-850-AC-2")]
#[test]
fn clause_fact_inventory_candidate_protocol_root_fairness() {
    let ws = Workspace::new("clause-fact-protocol-root-fairness");
    let path = protocol_fairness_request(&ws, "R");
    let source = analyze(&path);
    report_source("fairness/root", &source);
    assert_eq!(source.exit, 20, "{}", source.document());
    assert_eq!(source.document()["diagnostics"][0]["cause"], "missing-name");
}

#[trace("FR-940-AC-6", "FR-850-AC-2")]
#[test]
fn clause_fact_inventory_candidate_protocol_attempt_fairness() {
    let ws = Workspace::new("clause-fact-protocol-attempt-fairness");
    let path = protocol_fairness_request(&ws, "each R::Work");
    let source = analyze(&path);
    report_source("fairness/attempt", &source);
    assert_eq!(source.exit, 20, "{}", source.document());
    assert_eq!(source.document()["diagnostics"][0]["cause"], "missing-name");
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

/// STD-768 and IR-1649 own the missing per-claim provenance. This preserves
/// the observed source-success/package-refusal pair without guessing a row.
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
    assert_eq!(package.exit, 21, "{}", package.document());
    assert!(
        package.document()["diagnostics"]
            .to_string()
            .contains("probabilistic-measure-profile"),
        "{}",
        package.document()
    );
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

#[trace("FR-940-AC-6", "FR-194-AC-7")]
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
    let ws = Workspace::new(&format!("clause-fact-aggregate-record-{name}"));
    let unit = format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nprofile e = \"filament.temporal.event-position.false-extension/v1\";\nrecord Reading {{ level: Int[0,9]; }}\ntemporal Count using e over (r: Reading) clock \"events\" on origin {{ {formula} }}\n");
    ws.write("program.fsl", unit.as_bytes());
    let mut request = json!({"models": [], "program": {"source": {"file": "program.fsl", "authority": "test", "identity": "analyze-unit", "document": "AnalyzeUnit", "formal_revision": 1}}, "clocks": {"events": {"kind": "event_position", "sequence_authority": "events"}}, "clause": {"selection": {"temporal": {"name": "Count", "trace": trace}}, "observations": {}}});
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
    let (members, _) = package_selection(&ws, &request);
    std::fs::remove_file(ws.path("program.fsl")).expect("remove source");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove retained sources");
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
        let (source, package) = aggregate_record_pair(name, &formula, trace, None);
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
