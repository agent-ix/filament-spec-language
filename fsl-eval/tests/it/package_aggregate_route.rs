// SPDX-License-Identifier: AGPL-3.0-or-later
use filament_exact::{Integer, LimitKind, Meter, Rational, ScalarLimits, Undefined};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::temporal::evidence::{
    EvidenceCounter, EvidenceIncomplete, EvidencePackage, EvidenceRequest, NonValueKind,
    TemporalEvidenceSettlement, Truth,
};
use fsl_eval::temporal::{AggregateSample, UndefinedCause};
use fsl_foundation::SourceIdentity;
use fsl_package::{read_evaluation_emission, ClockConfiguration, V2ReadLimits};
use fsl_semantics::check::{PackageDeclarations, SCALAR_LIMITS_UNLIMITED};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::SelectedModels;
use ix_trace_rs::trace;
use serde_json::json;

use crate::temporal_activation::{id, origin, position, request, rows_for, unlimited, Env};
use crate::temporal_trace::{fixture, EVENT};

struct EvidenceRoutes<'p> {
    from_emission: EvidencePackage<'p>,
    from_read: EvidencePackage<'p>,
    from_package: EvidencePackage<'p>,
}

fn with_routes<R>(
    body: &str,
    run: impl FnOnce(EvidenceRoutes<'_>, &fsl_package::CheckedNodeId, &Env) -> R,
) -> R {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let fixture = fixture(EVENT, "e: Int[0, 9]", "on origin", body);
    let env = rows_for(
        fixture,
        EVENT,
        json!({"kind": "event_position", "sequence_authority": "order-events"}),
    )
    .with_clock_name("events");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "aggregate-route"),
        "aggregate-route.native",
        env.fixture.text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the aggregate clause");
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the clause");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        SelectedModels::default(),
        Vec::new(),
    )
    .expect("the unit assembles");
    let mut owner = fsl_package::UseEmissionBudget::new(
        fsl_package::EmitLimits::fixture(),
        &filament_exact::Cancel::new(),
    );
    let graph = owner
        .check_source(
            declarations,
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
            false,
        )
        .expect("the aggregate clause checks");
    let selection = graph
        .checked()
        .temporal_clauses()
        .iter()
        .zip(graph.temporal_clause_facts())
        .map(|(_, facts)| {
            fsl_package::temporal_clock_selection(
                graph.source().clone(),
                facts.span(),
                ClockConfiguration::EventPosition {
                    sequence_authority: "order-events".into(),
                },
            )
        })
        .collect::<Vec<_>>();
    let package = fsl_package::link_prepared(graph, owner).expect("original source owner links");
    let emission = fsl_package::original_source_operation(&package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest {
                temporal_selections: Some(&selection),
                ..fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            })
        })
        .expect("the checked package emits");
    let no_domains =
        fsl_model_intake::package_input(std::iter::empty::<&[u8]>()).expect("empty model closure");
    let read = read_evaluation_emission(
        &package,
        &emission,
        LibraryName::new("fixture").expect("a library name"),
        &no_domains,
        V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("the checked package reader admits the aggregate");
    let clause = read
        .admitted()
        .temporal_clause_names()
        .and_then(|rows| rows.first())
        .expect("one named aggregate clause")
        .declaration
        .clone();
    let from_emission = EvidencePackage::from_emission(
        &emission,
        &read,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("emission facts read");
    let from_read = EvidencePackage::from_read(
        &read,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("package facts read");
    let bare =
        fsl_package::BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
    let from_package = EvidencePackage::from_package(
        &bare,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("bare package facts read");
    run(
        EvidenceRoutes {
            from_emission,
            from_read,
            from_package,
        },
        &clause,
        &env,
    )
}

fn with_package<R>(
    body: &str,
    run: impl FnOnce(EvidencePackage<'_>, &fsl_package::CheckedNodeId, &Env) -> R,
) -> R {
    with_routes(body, |routes, clause, env| {
        run(routes.from_read, clause, env)
    })
}

fn asked(env: &Env, samples: &[Option<AggregateSample>]) -> EvidenceRequest {
    let positions = samples
        .iter()
        .enumerate()
        .map(|(index, sample)| {
            let mut position = position(index as u64, &[]);
            if let Some(sample) = sample {
                position.aggregate_samples.insert(0, sample.clone());
            }
            position
        })
        .collect::<Vec<_>>();
    let mut request = request(env, positions);
    request.origins = vec![origin("origin-1", "payload")];
    request.trigger = Some(id("origin-1"));
    request.decision_progress = Some(samples.len().saturating_sub(1) as u64);
    request.surrounding_progress = request.decision_progress;
    request.completeness.as_mut().unwrap().state =
        fsl_foundation::progress::ProgressCompleteness::Complete {
            through: samples.len().saturating_sub(1) as u64,
        };
    request
}

fn values(values: &[i64]) -> Vec<Option<AggregateSample>> {
    values
        .iter()
        .map(|value| {
            Some(AggregateSample::Value(Rational::from_integer(
                Integer::from(*value),
            )))
        })
        .collect()
}

fn assert_truth(body: &str, samples: &[Option<AggregateSample>], expected: Truth) {
    with_package(body, |package, clause, env| {
        let result = package
            .evaluate_temporal_evidence(
                &crate::temporal_activation::producer(),
                clause,
                &asked(env, samples),
                &mut unlimited(),
            )
            .expect("the exact aggregate comparison evaluates");
        let result = result.result();
        assert_eq!(result.truth, Some(expected), "{body}");
    });
}

#[trace("FR-516-AC-47", "FR-516-AC-49", "FR-516-AC-50", "FR-532-AC-11")]
#[test]
fn checked_package_aggregate_uses_samples_and_charges_window_reads() {
    with_routes(
        "always[0,3] (sum of e over past[0,2] <= 15)",
        |routes, clause, env| {
            let samples = values(&[3, 4, 5, 6]);
            let request = asked(env, &samples);
            let mut meter = unlimited();
            let result = routes
                .from_emission
                .evaluate_temporal_evidence(
                    &crate::temporal_activation::producer(),
                    clause,
                    &request,
                    &mut meter,
                )
                .expect("the aggregate evidence evaluates");
            let result = result.result();
            let charges = meter.admitted_charges().to_vec();
            for package in [&routes.from_read, &routes.from_package] {
                let mut route_meter = unlimited();
                let route_result = package
                    .evaluate_temporal_evidence(
                        &crate::temporal_activation::producer(),
                        clause,
                        &request,
                        &mut route_meter,
                    )
                    .expect("the package read route evaluates");
                let route_result = route_result.result();
                assert_eq!(route_result.truth, result.truth);
                assert_eq!(route_result.non_value, result.non_value);
                assert!(result.incomplete.is_none());
                assert!(route_result.incomplete.is_none());
                assert_eq!(route_result.usage, result.usage);
                assert_eq!(route_meter.admitted_charges(), charges);
            }
            assert_eq!(result.truth, Some(Truth::True));
            for (counter, expected) in [
                (EvidenceCounter::FormulaNodes, 2),
                (EvidenceCounter::Instances, 1),
                (EvidenceCounter::Positions, 4),
                (EvidenceCounter::Valuations, 13),
                (EvidenceCounter::EvaluationSteps, 19),
                (EvidenceCounter::Visited, 19),
            ] {
                assert_eq!(result.usage.get(counter), expected);
            }

            let mut missing = samples.clone();
            missing[1] = None;
            let missing = routes
                .from_read
                .evaluate_temporal_evidence(
                    &crate::temporal_activation::producer(),
                    clause,
                    &asked(env, &missing),
                    &mut unlimited(),
                )
                .expect("an omitted sample is missing evidence");
            let missing = missing.result();
            assert_eq!(missing.truth, None);
            assert_eq!(
                missing.non_value.as_ref().map(|value| value.kind),
                Some(NonValueKind::Missing)
            );

            let mut undefined = samples.clone();
            undefined[1] = Some(AggregateSample::Undefined(UndefinedCause::Kernel(
                Undefined::DivisionByZero,
            )));
            let undefined = routes
                .from_read
                .evaluate_temporal_evidence(
                    &crate::temporal_activation::producer(),
                    clause,
                    &asked(env, &undefined),
                    &mut unlimited(),
                )
                .expect("an undefined sample is reported as a non-value");
            let undefined = undefined.result();
            assert_eq!(undefined.truth, None);
            assert_eq!(
                undefined.non_value.as_ref().map(|value| value.kind),
                Some(NonValueKind::Refused)
            );
            assert_eq!(
                undefined.non_value.as_ref().map(|value| value.code),
                Some("undefined-atom")
            );

            let mut wrong_kind = asked(env, &samples);
            wrong_kind.positions[0]
                .aggregate_samples
                .insert(0, AggregateSample::Holds(true));
            wrong_kind.limits.valuations = 0;
            let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
            let refused = routes.from_read.evaluate_temporal_evidence(
                &crate::temporal_activation::producer(),
                clause,
                &wrong_kind,
                &mut meter,
            );
            assert!(matches!(
                refused,
                Err(filament_eval::CallFailure::Admission(_))
            ));
            assert!(meter.admitted_charges().is_empty());

            let stopped = routes
                .from_read
                .with_max_window_values(2)
                .evaluate_temporal_evidence(
                    &crate::temporal_activation::producer(),
                    clause,
                    &asked(env, &samples),
                    &mut unlimited(),
                )
                .expect("the window ceiling is an incomplete result");
            let stopped = stopped.result();
            assert_eq!(stopped.truth, None);
            let Some(EvidenceIncomplete::WindowLimit(limit)) = stopped.incomplete.as_ref() else {
                panic!("the aggregate ceiling has a typed limit result");
            };
            assert_eq!(
                [limit.limit, limit.value, limit.position.index()],
                [2, 3, 2]
            );
            assert_eq!(limit.setting, "monitor.max_window_values");
        },
    );
}

#[trace("FR-516-AC-47", "FR-516-AC-50", "FR-532-AC-11")]
#[test]
fn false_aggregate_result_matches_all_package_routes() {
    with_routes(
        "always[3,3] (sum of e over past[0,2] <= 14)",
        |routes, clause, env| {
            let mut request = asked(env, &values(&[3, 4, 5, 6]));
            request.decision_closure = Some(fsl_foundation::progress::ProgressClosure::Open);
            let mut meter = unlimited();
            let result = routes
                .from_emission
                .evaluate_temporal_evidence(
                    &crate::temporal_activation::producer(),
                    clause,
                    &request,
                    &mut meter,
                )
                .expect("the false aggregate evaluates");
            let result = result.result();
            let charges = meter.admitted_charges().to_vec();
            assert_eq!(result.truth, Some(Truth::False));
            assert_eq!(
                result.settlement,
                Some(TemporalEvidenceSettlement::DecisiveCounterexample)
            );
            for package in [&routes.from_read, &routes.from_package] {
                let mut route_meter = unlimited();
                let route_result = package
                    .evaluate_temporal_evidence(
                        &crate::temporal_activation::producer(),
                        clause,
                        &request,
                        &mut route_meter,
                    )
                    .expect("the package read route evaluates the false result");
                let route_result = route_result.result();
                assert_eq!(route_result.truth, result.truth);
                assert_eq!(route_result.settlement, result.settlement);
                assert_eq!(route_result.usage, result.usage);
                assert_eq!(route_result.non_value, result.non_value);
                assert!(result.incomplete.is_none());
                assert!(route_result.incomplete.is_none());
                assert_eq!(route_meter.admitted_charges(), charges);
            }
        },
    );
}

/// FR-523-AC-9: a denied aggregate-window visit leaves its counters at the
/// successful prefix, including the evaluator's valuation and visit totals.
#[trace("FR-523-AC-9", "FR-516-AC-50", "NFR-008-AC-5")]
#[test]
fn denied_aggregate_window_visit_keeps_counters_at_the_successful_prefix() {
    with_routes(
        "always[0,4] (sum of e over past[0,4] <= 100)",
        |routes, clause, env| {
            let mut meter = Meter::new(ScalarLimits {
                work_units: 12,
                ..SCALAR_LIMITS_UNLIMITED
            });
            let result = routes
                .from_read
                .evaluate_temporal_evidence(
                    &crate::temporal_activation::producer(),
                    clause,
                    &asked(env, &values(&[3, 4, 5, 6, 7])),
                    &mut meter,
                )
                .expect("a denied window visit is an incomplete result");
            let result = result.result();

            assert_eq!(result.truth, None);
            assert!(matches!(
                result.incomplete,
                Some(EvidenceIncomplete::Meter { .. })
            ));
            assert_eq!(result.usage.get(EvidenceCounter::Valuations), 17);
            assert_eq!(result.usage.get(EvidenceCounter::EvaluationSteps), 24);
            assert_eq!(result.usage.get(EvidenceCounter::Visited), 24);
        },
    );
}

#[trace("FR-523-AC-15", "FR-516-AC-50")]
#[test]
fn successor_accounting_keeps_window_visits_in_the_call_scope() {
    with_routes(
        "always[0,4] (sum of e over past[0,4] <= 100)",
        |routes, clause, env| {
            let mut meter = Meter::new(ScalarLimits {
                work_units: 12,
                ..SCALAR_LIMITS_UNLIMITED
            });
            let result = routes
                .from_read
                .evaluate_temporal_evidence(
                    &crate::temporal_activation::producer(),
                    clause,
                    &asked(env, &values(&[3, 4, 5, 6, 7])),
                    &mut meter,
                )
                .expect("the aggregate request is valid");
            let result = result.result();
            assert_eq!(result.truth, None);
            assert!(result.support.is_empty());
            assert!(matches!(
                result.incomplete,
                Some(EvidenceIncomplete::Meter { ref incomplete, .. })
                    if incomplete.consumed == 12
            ));
            assert_eq!(result.usage.get(EvidenceCounter::EvaluationSteps), 12);
            assert_eq!(meter.consumed(LimitKind::WorkUnits), 12);
        },
    );
}

#[trace("FR-516-AC-49")]
#[test]
fn insufficient_aggregate_data_is_a_missing_non_value() {
    with_package(
        "always[0,3] (sum of e over past[0,2] min_count 2 <= 15)",
        |package, clause, env| {
            let result = package
                .evaluate_temporal_evidence(
                    &crate::temporal_activation::producer(),
                    clause,
                    &asked(env, &values(&[3, 4, 5, 6])),
                    &mut unlimited(),
                )
                .expect("insufficient aggregate data is a non-value");
            let result = result.result();
            assert_eq!(result.truth, None);
            let non_value = result.non_value.as_ref().expect("missing aggregate value");
            assert_eq!(non_value.kind, NonValueKind::Missing);
            assert_eq!(non_value.code, "insufficient-data");
            assert_eq!(non_value.dimension.as_deref(), Some("valuation:0@0"));
            assert_eq!(
                non_value.detail,
                [
                    ("count".to_owned(), "1".to_owned()),
                    ("min_count".to_owned(), "2".to_owned())
                ]
            );
        },
    );
}

#[trace("FR-516-AC-47", "FR-516-AC-48")]
#[test]
fn checked_package_aggregate_kinds_compare_exactly() {
    let number_samples = values(&[3, 4, 5, 6]);
    for body in [
        "always[3,3] (min of e over past[0,2] = 4)",
        "always[3,3] (max of e over past[0,2] = 6)",
        "always[3,3] (quantile 0.5 of e over past[0,2] = 5)",
        "always[3,3] (quantile 0.75 of e over past[0,2] = 6)",
    ] {
        assert_truth(body, &number_samples, Truth::True);
    }

    let counted = [
        AggregateSample::Counted,
        AggregateSample::Counted,
        AggregateSample::Excluded,
        AggregateSample::Counted,
    ]
    .map(Some);
    assert_truth(
        "always[3,3] (count over past[0,2] = 2)",
        &counted,
        Truth::True,
    );

    let fraction = [
        AggregateSample::Holds(true),
        AggregateSample::Holds(false),
        AggregateSample::Holds(true),
        AggregateSample::Excluded,
    ]
    .map(Some);
    assert_truth(
        "always[3,3] (fraction holds(e >= 0) over past[0,3] = 2/3)",
        &fraction,
        Truth::True,
    );
    assert_truth(
        "always[3,3] (sum of e over past[0,2] <= 14)",
        &number_samples,
        Truth::False,
    );
}

/// FR-516 "Window aggregate atoms": the provider `Aggregate` and `Holds`
/// nodes are unit variants, so the source span of each atom is read from the
/// clause's `TemporalClauseFacts` by the atom's arena index. These are the
/// source-span assertions the unit test `an_aggregate_node_has_a_package_operation`
/// held while the nodes carried spans.
#[trace("FR-516-AC-47")]
#[test]
fn an_aggregate_and_a_holds_atom_read_their_source_spans_from_the_clause_facts() {
    use filament_checked::model::temporal::FormulaNode;

    let fixture = fixture(
        EVENT,
        "e: Int[0, 9]",
        "on origin",
        "always[3,3] (holds(e >= 1) and fraction holds(e >= 0) over past[0,3] = 2/3)",
    );
    let nodes = fixture.source_clause.formula().nodes();
    let mut seen = (false, false);
    for (index, node) in nodes.iter().enumerate() {
        let source = |index: usize| {
            let span = fixture
                .facts
                .atom_span(index)
                .expect("an atom has its source span");
            assert!(span.start < span.end, "a nonempty span");
            &fixture.text[span.start..span.end]
        };
        match node {
            FormulaNode::Aggregate => {
                assert!(source(index).starts_with("fraction"), "{}", source(index));
                assert!(
                    source(index).contains("over past[0,3]"),
                    "{}",
                    source(index)
                );
                seen.0 = true;
            }
            FormulaNode::Holds => {
                assert_eq!(source(index), "holds(e >= 1)");
                seen.1 = true;
            }
            _ => assert_eq!(fixture.facts.atom_span(index), None, "node {index}"),
        }
    }
    assert_eq!(seen, (true, true), "one aggregate and one holds atom");
}
