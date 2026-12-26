// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-283: aggregate names come from actual caller regions or checked components.

use crate::shared_world::ModelDocuments;
use crate::{monitor, run_package_temporal};
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, FieldValue, Value, ValueType};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::monitor::{
    MonitorClause, MonitorLimits, MonitorOutcome, MonitorRefusal, MonitorRequest, MonitorTrace,
    MonitorVerdict,
};
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::progress::{ProgressAssertion, ProgressClosure, ProgressCompleteness};
use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::{Source, SourceIdentity};
use fsl_package::ClockConfiguration;
use fsl_replay::spine::{
    ClauseDisposition, DependencyInput, ParseRequest, SpineLimits, StateClauseExecutionPoints,
    TemporalVerdict,
};
use fsl_replay_base::test_support::prelude::FixtureContext;
use fsl_replay_clause::spine::clause::{
    render_clause_atom, PackageTemporalRequest, RenderedClauseAtom,
};
use fsl_replay_spine::spine::{self, TimestampedWindow, TraceInput};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::ObservationLimits;
use ix_trace_rs::trace;
use serde_json::json;

use crate::counter::document;

const PATH: &str = "aggregate-rendering.native";
const EVENT: &str = "filament.temporal.event-position.false-extension/v1";
const TIMESTAMPED: &str = "filament.temporal.timestamped-event.finite-window/v1";

struct Compiled {
    unit: spine::CheckedUnit,
    sources: Vec<Source>,
}

fn identity() -> SourceIdentity {
    SourceIdentity::new("agent-ix", "aggregate-rendering")
}

fn unit_text(profile: &str, model: &str, body: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"{profile}\";\n\
         model Config = \"{model}\";\n\
         record Sample {{ v: Int[0, 9]; w: Int[0, 9]; }}\n\
         temporal Window using t over (e: Sample) clock \"events\" on origin \
         {{ always[0,0] ({body}) }}\n"
    )
}

fn compile(documents: &ModelDocuments, text: &str, clock: ClockConfiguration) -> Compiled {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let source = identity();
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: PATH,
            bytes: text.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("the actual source parses")
    .into_value();
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let models = spine::select(
        &parsed,
        &documents.packages,
        limits.model,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the model selects")
    .into_value();
    let cst = fsl_cst::parse(
        &qsl3309_parser_context,
        source,
        PATH,
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the source parses for its declaration span");
    let forms = fsl_forms::build_unit(&cst).expect("the source forms");
    let declaration = forms
        .forms()
        .iter()
        .find(|form| matches!(form.form(), fsl_forms::DeclarationForm::Temporal(_)))
        .expect("the actual temporal declaration");
    let selections = [fsl_package::temporal_clock_selection(
        cst.source().reference().clone(),
        declaration.span(),
        clock,
    )];
    let unit = spine::check::<fsl_package::UseEmissionBudget>(
        fsl_replay::spine::CheckSubject {
            parsed: &parsed,
            execution_points: Some(&StateClauseExecutionPoints::new()),
        },
        fsl_replay::spine::UnitCheckOptions {
            temporal_selections: &selections,
            check_mode: Some(CheckMode::Kernel),
            ..fsl_replay::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                fixture.bounds(),
                fixture.storage(),
            )
        },
    )
    .expect("the actual source checks")
    .into_value();
    let mut sources = vec![unit.source().clone()];
    sources.extend(unit.libraries().iter().cloned());
    Compiled { unit, sources }
}

fn event(documents: &ModelDocuments, body: &str) -> Compiled {
    compile(
        documents,
        &unit_text(EVENT, "test/counter", body),
        ClockConfiguration::EventPosition {
            sequence_authority: "aggregate-samples".into(),
        },
    )
}

/// Literal inputs define the expected byte spans independently of rendering.
/// Each original formula capture must name one of those exact expression sites.
fn authored_uses(
    compiled: &Compiled,
    expected_uses: usize,
    spellings: &[&str],
) -> Vec<(usize, RenderedClauseAtom)> {
    let graph = compiled.unit.package().checker_record();
    let (node, facts) = graph
        .checked()
        .temporal_clauses()
        .iter()
        .zip(graph.temporal_clause_facts())
        .find(|(node, _)| node.clause().name() == "Window")
        .expect("Window is checked");
    let atoms = node
        .clause()
        .aggregates()
        .keys()
        .copied()
        .collect::<Vec<_>>();
    assert_eq!(atoms.len(), expected_uses, "actual formula uses");
    let key = node
        .formula_nodes()
        .get(atoms[0])
        .expect("the atom has an actual checked key");
    let source = &compiled.sources[0];
    let mut expected = std::collections::BTreeMap::new();
    for spelling in spellings {
        for (start, _) in source.text().match_indices(*spelling) {
            let end = start + spelling.len();
            let region = SourceRegion::new(
                source.reference().clone(),
                u64::try_from(start).unwrap(),
                u64::try_from(end).unwrap(),
            )
            .unwrap();
            assert!(
                expected
                    .insert(
                        (start, end),
                        RenderedClauseAtom {
                            name: (*spelling).to_owned(),
                            region,
                        }
                    )
                    .is_none(),
                "literal oracle sites must be distinct"
            );
        }
    }
    assert_eq!(expected.len(), expected_uses, "independent authored sites");
    let fixture = FixtureContext::new();
    let candidates = graph
        .occurrences(fixture.bounds(), fixture.storage())
        .expect("bounded occurrence traversal")
        .filter(|(identity, origin, _)| identity == key && origin.role().as_str() == "expression")
        .filter_map(|(_, _, location)| graph.region(location))
        .collect::<Vec<_>>();
    assert_eq!(
        candidates.len(),
        expected_uses,
        "real shared expression associations"
    );
    let uses = atoms
        .into_iter()
        .map(|atom| {
            let id = FormulaNodeId::from_arena_index(atom);
            assert_eq!(
                node.formula_nodes().get(atom),
                Some(key),
                "checked aggregate identity is shared"
            );
            let span = facts
                .formula_span(id)
                .expect("the original formula capture");
            let oracle = expected
                .remove(&(span.start, span.end))
                .expect("each captured use identifies one independent literal expression site");
            assert!(
                candidates.contains(&oracle.region),
                "the exact site has an original expression association"
            );
            (atom, oracle)
        })
        .collect();
    assert!(expected.is_empty(), "no authored use is merged or omitted");
    uses
}

fn assert_rendered_uses(compiled: &Compiled, uses: &[(usize, RenderedClauseAtom)]) {
    for (atom, expected) in uses {
        let rendered =
            render_clause_atom(compiled.unit.package(), &compiled.sources, "Window", *atom)
                .expect("the actual checked aggregate is rendered");
        assert_eq!(
            rendered, *expected,
            "the explicit formula use keeps its own text and region"
        );
    }
}

fn monitor_samples(
    documents: &ModelDocuments,
    compiled: &Compiled,
    sources: &[Source],
) -> Result<MonitorOutcome, StageFailure<MonitorRefusal>> {
    let package = compiled.unit.package();
    let sample_type = package
        .checked()
        .scope()
        .types()
        .composites()
        .find(|declaration| declaration.name() == "Sample")
        .expect("the checked record type")
        .key();
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let samples = [crate::expect_completed(
        filament_exact::from_admitted_slots(
            sample_type.clone(),
            vec![
                FieldValue::Present(Value::Integer(
                    fsl_replay_base::test_support::fixture_integer_value(0),
                )),
                FieldValue::Present(Value::Integer(
                    fsl_replay_base::test_support::fixture_integer_value(1),
                )),
            ]
            .into_boxed_slice(),
            fixture.bounds(),
            fixture.storage(),
        ),
    )];
    monitor(
        package,
        &MonitorRequest {
            clauses: vec![MonitorClause {
                name: "Window".to_owned(),
                over: None,
            }],
            trace: MonitorTrace::Samples {
                subject: ValueType::Composite(sample_type),
                samples: &samples,
            },
            snapshots: &documents.snapshots,
            packages: &documents.packages,
            sources,
            temporal_selections: &[],
        },
        &MonitorLimits {
            clause: fsl_replay::spine::CarriedClauseLimits {
                observation: ObservationLimits::default(),
                model: ModelNormalizationLimits::default(),
                max_window_values: 1 << 20,
                covered_positions: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
            },
            retained_positions: fsl_analyze::monitor::DEFAULT_RETAINED_POSITIONS,
            retained_identities: fsl_analyze::monitor::DEFAULT_RETAINED_IDENTITIES,
            spine: fsl_replay::spine::SpineLimits::default(),
        },
        &Cancel::new(),
    )
    .map(|completed| completed.into_value())
}

fn assert_shortage(
    outcome: &MonitorOutcome,
    expected_atom: usize,
    expected: &RenderedClauseAtom,
    count: u64,
    min_count: u64,
) {
    let [record] = outcome.records.as_slice() else {
        panic!("one actual monitor record");
    };
    assert_eq!(record.atom(), Some(expected.name.as_str()));
    assert_eq!(record.atom_locus(), Some(&expected.region));
    assert_eq!(record.verdict, MonitorVerdict::InsufficientData);
    assert_eq!(record.category, Category::Undefined);
    let ClauseDisposition::Temporal(TemporalVerdict::Undefined {
        at,
        cause:
            spine::TemporalUndefinedCause::InsufficientData {
                atom: actual_atom,
                count: actual_count,
                min_count: actual_min_count,
            },
    }) = &record.report().disposition
    else {
        panic!("actual shortage, got {:?}", record.report().disposition);
    };
    assert_eq!(
        (*actual_atom, *at, *actual_count, *actual_min_count),
        (expected_atom, 0, count, min_count)
    );
}

#[trace("TC-1295", "FR-283-AC-19")]
#[test]
fn unique_and_identical_shared_aggregates_keep_exact_caller_text_and_shortage() {
    let documents = ModelDocuments::new(document(false));
    let atom = "count over past[0,9] min_count 2 >= 1";
    for (body, uses) in [(atom.to_owned(), 1), (format!("({atom}) and ({atom})"), 2)] {
        let compiled = event(&documents, &body);
        let uses = authored_uses(&compiled, uses, &[atom]);
        assert_rendered_uses(&compiled, &uses);
        let outcome = monitor_samples(&documents, &compiled, &compiled.sources)
            .expect("the actual sample monitor completes");
        assert_shortage(&outcome, uses[0].0, &uses[0].1, 1, 2);
    }
}

#[trace("TC-1295", "FR-283-AC-19")]
#[test]
fn shared_aggregate_names_keep_each_authored_use_without_changing_the_result() {
    let documents = ModelDocuments::new(document(false));
    for atom in [
        "count over past[0, 9] min_count 2 >= 1",
        "sum of e.v over past[0, 9] min_count 2 <= 15",
        "min of e.v over past[0, 9] min_count 2 >= 0",
        "max of e.v over past[0, 9] min_count 2 <= 9",
        "fraction holds(e.v > 1) over past[0, 9] min_count 2 >= rational(1, 2)",
        "quantile rational(1, 2) of e.v where holds(e.w = 1) over past[0, 9] min_count 2 <= 9",
    ] {
        let other = if atom.starts_with("quantile ") {
            atom.replace("rational(1, 2)", "0.5")
        } else {
            atom.to_owned()
        }
        .replace(' ', "  ");
        for body in [
            format!("({atom}) and ({other})"),
            format!("({other}) and ({atom})"),
        ] {
            let compiled = event(&documents, &body);
            let uses = authored_uses(&compiled, 2, &[atom, other.as_str()]);
            assert_rendered_uses(&compiled, &uses);
            let outcome = monitor_samples(&documents, &compiled, &compiled.sources)
                .expect("the actual sample monitor completes");
            assert_shortage(&outcome, uses[0].0, &uses[0].1, 1, 2);
        }
    }
}

#[trace("TC-1295", "FR-283-AC-19")]
#[test]
fn omitted_min_count_and_reformatted_filter_share_identity_but_keep_authored_names() {
    let documents = ModelDocuments::new(document(false));
    let first = "count where holds(e.v > 1) over past[0,9] >= 1";
    let second = "count where holds( e.v>1 ) over past[ 0 , 9 ] min_count 1 >= 1";
    for body in [
        format!("({first}) and ({second})"),
        format!("({second}) and ({first})"),
    ] {
        let compiled = event(&documents, &body);
        let uses = authored_uses(&compiled, 2, &[first, second]);
        assert_rendered_uses(&compiled, &uses);
        let outcome = monitor_samples(&documents, &compiled, &compiled.sources)
            .expect("the actual sample monitor completes");
        assert_shortage(&outcome, uses[0].0, &uses[0].1, 0, 1);
    }
}

fn config_units_document() -> Vec<u8> {
    let mut domain: serde_json::Value =
        serde_json::from_slice(&crate::units::Domain::config_version().document)
            .expect("the real ConfigVersion fixture is JSON");
    let origin = domain["types"][0]["origin"].clone();
    let time = "ix://example/config-version/dimension/Time";
    let second = "ix://example/config-version/unit/s";
    domain["dimensions"] = json!([{
        "identity": time, "name": "Time", "base": true, "terms": [], "origin": origin,
    }]);
    domain["units"] = json!([
        {"identity": second, "name": "s", "dimension": time, "scale": "1", "offset": "0", "origin": origin},
        {"identity": "ix://example/config-version/unit/ms", "name": "ms", "dimension": time,
         "target": second, "scale": "1/1000", "offset": "0", "origin": origin},
    ]);
    serde_json::to_vec(&domain).expect("the real package plus its declared units remains JSON")
}

const DURATION_FIRST: &str = "count where holds(e.v > 1) over past[0 Config::s, 3 Config::s] >= 1";
const DURATION_SECOND: &str =
    "count where holds( e.v>1 ) over past[ 0 Config::ms , 3000 Config::ms ] min_count 1 >= 1";

fn duration_case() -> (ModelDocuments, Compiled) {
    let documents = ModelDocuments::new(config_units_document());
    let compiled = compile(
        &documents,
        &unit_text(
            TIMESTAMPED,
            "example/config-version",
            &format!("holds(e.w = 1) and (({DURATION_FIRST}) and ({DURATION_SECOND}))"),
        ),
        ClockConfiguration::TimestampedEvent {
            timestamp_unit: "ix://example/config-version/unit/ms".into(),
        },
    );
    let graph = compiled.unit.package().checker_record();
    let (node, facts) = graph
        .checked()
        .temporal_clauses()
        .iter()
        .zip(graph.temporal_clause_facts())
        .find(|(node, _)| node.clause().name() == "Window")
        .expect("the duration declaration is checked");
    let (earlier, span) = node
        .clause()
        .formula()
        .nodes()
        .iter()
        .enumerate()
        .find_map(|(index, node)| match node {
            filament_checked::model::temporal::FormulaNode::Holds => {
                facts.atom_span(index).map(|span| (index, span))
            }
            _ => None,
        })
        .expect("the unrelated, true holds leaf survives checking");
    assert_eq!(compiled.sources[0].slice(span), Some("holds(e.w = 1)"));
    assert!(
        node.clause()
            .aggregates()
            .keys()
            .all(|atom| *atom > earlier),
        "the actual aggregate ids follow the unrelated true leaf"
    );
    (documents, compiled)
}

#[trace("TC-1295", "FR-283-AC-19")]
#[test]
fn equivalent_config_duration_bounds_share_identity_but_keep_authored_names() {
    let (_, compiled) = duration_case();
    let uses = authored_uses(&compiled, 2, &[DURATION_FIRST, DURATION_SECOND]);
    assert_rendered_uses(&compiled, &uses);
}

#[trace("TC-1295", "FR-283-AC-19")]
#[test]
fn aggregate_names_never_replace_missing_or_invalid_selected_caller_sources() {
    let documents = ModelDocuments::new(document(false));
    let first = "count where holds(e.v > 1) over past[0,9] >= 1";
    let second = "count where holds( e.v>1 ) over past[ 0 , 9 ] min_count 1 >= 1";
    let compiled = event(&documents, &format!("({first}) and ({second})"));
    let uses = authored_uses(&compiled, 2, &[first, second]);
    let valid = compiled.sources[0].text().as_bytes();
    let source = |bytes: &[u8]| {
        Source::read_typed(identity(), PATH, bytes, 1 << 20)
            .unwrap_or_else(|refusal| panic!("caller bytes are UTF-8: {}", refusal.error.message))
    };
    let render_missing = |atom, sources: &[Source]| {
        let refusal = render_clause_atom(compiled.unit.package(), sources, "Window", atom)
            .expect_err("the explicitly selected caller region is unavailable");
        let spine::RunRefusal::SourceNotSupplied { reference, clause } = *refusal else {
            panic!("the original source refusal is retained");
        };
        assert_eq!(reference, identity());
        assert_eq!(clause.as_deref(), Some("Window"));
    };
    let monitor_missing = |sources: &[Source]| {
        let Err(StageFailure::Refused(MonitorRefusal::SourceNotSupplied { clause, source })) =
            monitor_samples(&documents, &compiled, sources)
        else {
            panic!("the selected monitor use has no valid caller region");
        };
        assert_eq!(clause, "Window");
        assert_eq!(source, identity());
    };
    let wrong = Source::read_typed(
        SourceIdentity::new("agent-ix", "different-reference"),
        PATH,
        valid,
        1 << 20,
    )
    .unwrap_or_else(|refusal| panic!("valid caller source reads: {}", refusal.error.message));
    for sources in [Vec::new(), vec![wrong]] {
        for (atom, _) in &uses {
            render_missing(*atom, &sources);
        }
        monitor_missing(&sources);
    }
    for (atom, expected) in &uses {
        let start = usize::try_from(expected.region.start()).unwrap();
        let end = usize::try_from(expected.region.end()).unwrap();
        let mut split_start = valid.to_vec();
        split_start[start - 1..=start].copy_from_slice("é".as_bytes());
        let mut split_end = valid.to_vec();
        split_end[end - 1..=end].copy_from_slice("é".as_bytes());
        for bytes in [
            &valid[..end - 1],
            split_start.as_slice(),
            split_end.as_slice(),
        ] {
            let sources = [source(bytes)];
            render_missing(*atom, &sources);
            if *atom == uses[0].0 {
                monitor_missing(&sources);
            } else {
                let outcome = monitor_samples(&documents, &compiled, &sources)
                    .expect("damage outside the selected use invents no refusal");
                assert_shortage(&outcome, uses[0].0, &uses[0].1, 0, 1);
            }
        }
    }
}

/// The compiled-source entry accepts timestamped record samples even though
/// the higher-level monitor's `Samples` adapter only takes event positions.
#[trace("TC-1295", "FR-283-AC-19", "FR-501-AC-32")]
#[test]
fn timestamped_duration_aggregate_retains_its_actual_shortage_and_locus() {
    let (documents, compiled) = duration_case();
    let uses = authored_uses(&compiled, 2, &[DURATION_FIRST, DURATION_SECOND]);
    assert!(
        uses.iter().all(|(atom, _)| *atom != 0),
        "a hardcoded atom-zero result must not satisfy this control"
    );
    let trace = TraceInput::Timestamped {
        observations: vec![spine::TimestampedObservation {
            document: spine::sample_position(
                &json!({"v": {"integer": "0"}, "w": {"integer": "1"}}).to_string(),
            ),
            stamp: 0,
            order_key: None,
        }],
        progress: ProgressAssertion {
            watermark: 0,
            completeness: ProgressCompleteness::Complete { through: 0 },
            scope: ProgressClosure::Closed,
            execution: ProgressClosure::Closed,
        },
        window: Box::new(spine::TimestampedWindow {
            binding: Some(fsl_eval::temporal::evidence::TraceBinding {
                profile: TIMESTAMPED.into(),
                clock_name: "events".into(),
                parameters: ClockConfiguration::TimestampedEvent {
                    timestamp_unit: "ix://example/config-version/unit/ms".into(),
                },
            }),
            authoritative_origin: true,
            cover: None,
            missing_valuations: Vec::new(),
            late: Default::default(),
        }),
    };
    let report = run_package_temporal(&PackageTemporalRequest {
        bounds: Default::default(),
        package: compiled.unit.package(),
        packages: &documents.packages,
        model_limits: ModelNormalizationLimits::default(),
        snapshots: &documents.snapshots,
        observation_limits: ObservationLimits::default(),
        name: "Window",
        trace: &trace,
        over: None,
        ledger: None,
        sources: &compiled.sources,
        authentication: None,
    });
    let ClauseDisposition::Temporal(TemporalVerdict::Undefined {
        at,
        cause:
            spine::TemporalUndefinedCause::InsufficientData {
                atom,
                count,
                min_count,
            },
    }) = &report.disposition
    else {
        panic!(
            "the real timestamped aggregate's shortage, got {:?}",
            report.disposition
        );
    };
    assert_eq!((*at, *count, *min_count), (0, 0, 1));
    assert!(
        uses.iter().any(|(id, _)| id == atom),
        "the result names an actual checked aggregate"
    );
    let (_, expected) = uses.iter().find(|(id, _)| id == atom).unwrap();
    assert_eq!(report.category(), Category::Undefined);
    assert_eq!(report.basis.as_str(), "unavailable");
    let window = report
        .finite_window
        .as_ref()
        .expect("the actual finite-window report");
    assert_eq!(window.basis().as_str(), "unavailable");
    assert_eq!(
        window
            .atom_regions()
            .get(&FormulaNodeId::from_arena_index(*atom)),
        Some(&expected.region),
        "the result retains the exact selected aggregate use's expression locus",
    );
    let rendered = render_clause_atom(compiled.unit.package(), &compiled.sources, "Window", *atom)
        .expect("the result's actual aggregate is rendered");
    assert_eq!(rendered, *expected);
}
