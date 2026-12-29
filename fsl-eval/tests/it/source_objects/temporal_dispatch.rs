// SPDX-License-Identifier: AGPL-3.0-or-later
//! A temporal holds atom can read a selected foreign guard and body.

use super::*;
use crate::support::route;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::temporal::{
    evaluate_observed, evaluate_package_positions_decisive,
    evaluate_package_positions_decisive_for_use, PackagePositions, PackagePositionsInput,
    PackageUseContext, TemporalOutcome, TemporalRefusal, TemporalTrace,
};

#[test]
#[trace("FR-940-AC-86", "TC-3311")]
fn temporal_holds_runs_the_selected_foreign_guard() {
    let mut unit = Unit::with_profiles(
        Twin::Model,
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        "temporal SizedNow using inf over (o: M::Order) clock \"model-steps\" on origin {
            always holds(o.size() > 0)
        }",
        crate::TEST_PACKAGE_NAME,
    );
    let current = unit.snapshot("current", "current", &POPULATION);
    let observations = unit.current("V5", &current, "o1").unwrap();
    let [source] = unit.package.checked().temporal_clauses() else {
        panic!("one temporal clause")
    };
    let key = source.identity();
    let claim = OccurrenceKey::new(key.clone(), source.claim().clone());
    reader_dispatch::with_dispatch(&unit, |bare| {
        let form = bare
            .temporal_clause_form(
                &claim,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap();
        let (clause, _) = fsl_semantics::source::package_clause(
            form,
            bare.world(&route::bounds(), &route::builder(route::STORAGE_BYTES))
                .unwrap()
                .types(),
            CheckingLimits::default().nodes(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
        let environments = [observations.current.unwrap().environment];
        let positions = PackagePositions::Objects {
            environments: &environments,
            over: &observations.self_object,
        };
        let trace = TemporalTrace::Lasso {
            prefix: 0,
            loop_len: 1,
        };
        let source = evaluate_observed(
            &unit.package,
            source,
            &environments,
            trace,
            &observations.self_object,
            &mut route::root(&route::bounds()),
        );
        let run = evaluate_package_positions_decisive(
            bare,
            &clause,
            key,
            positions,
            trace,
            &mut route::root(&route::bounds()),
        );
        assert!(
            matches!(source.result, Ok(TemporalOutcome::Holds)),
            "{:?}",
            source.result
        );
        assert!(
            matches!(run.result, Ok(TemporalOutcome::Holds)),
            "{:?}",
            run.result
        );
        assert!(source.stopped.is_none());
        assert!(run.stopped.is_none());
    });
}

/// Trace: FR-328-AC-1.
/// Provenance: QSL-5065.
///
/// The admitted source route correlates repeated checked condition identities
/// even when both reads are at the unobserved next position. The package route
/// below authenticates the same claim through its own package instance and
/// runs the native checker directly, with no optional temporal producer.
#[trace(
    "FR-328-AC-1",
    "FR-531-AC-65",
    "FR-531-AC-66",
    "FR-531-AC-69",
    "TC-838"
)]
#[test]
fn temporal_observed_route_correlates_repeated_checked_condition_nodes() {
    let mut unit = Unit::with_profiles(
        Twin::Model,
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        "temporal Correlated using inf over (o: M::Order) clock \"model-steps\" on origin {
            not eventually[1,1] holds(o.size() > 0) or not not eventually[1,1] holds(o.size() > 0)
        }",
        crate::TEST_PACKAGE_NAME,
    );
    let current = unit.snapshot("current", "current", &POPULATION);
    let observations = unit.current("V5", &current, "o1").unwrap();
    let [source] = unit.package.checked().temporal_clauses() else {
        panic!("one temporal clause")
    };
    let environments = [observations.current.unwrap().environment];
    let result = evaluate_observed(
        &unit.package,
        source,
        &environments,
        TemporalTrace::Finite { len: 1 },
        &observations.self_object,
        &mut route::root(&route::bounds()),
    );
    assert!(
        matches!(result.result, Ok(TemporalOutcome::Holds)),
        "{:?}",
        result.result
    );
    let key = source.identity();
    let claim = OccurrenceKey::new(key.clone(), source.claim().clone());
    reader_dispatch::with_dispatch(&unit, |bare| {
        let form = bare
            .temporal_clause_form(
                &claim,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("the source clause is admitted by its own package instance");
        let (clause, _) = fsl_semantics::source::package_clause(
            form,
            bare.world(&route::bounds(), &route::builder(route::STORAGE_BYTES))
                .expect("the package world is admitted")
                .types(),
            CheckingLimits::default().nodes(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the package clause is admitted");
        let run = evaluate_package_positions_decisive_for_use(
            PackagePositionsInput {
                evaluator: bare,
                clause: &clause,
                key,
                positions: PackagePositions::Objects {
                    environments: &environments,
                    over: &observations.self_object,
                },
                trace: TemporalTrace::Finite { len: 1 },
                ctx: &mut route::root(&route::bounds()),
            },
            PackageUseContext {
                claim: &claim,
                package: bare.package(),
            },
        );
        assert!(
            matches!(run.result, Ok(TemporalOutcome::Holds)),
            "package-backed repeated reads must preserve their shared identity: {:?}; stop={:?}",
            run.result,
            run.stopped
        );
    });
}

/// Trace: FR-328-AC-1.
/// Provenance: QSL-5065.
///
/// A checked temporal claim cannot be read through another admitted package
/// instance when its checked keys and occurrence labels otherwise match.
#[trace("FR-328-AC-1", "TC-838")]
#[test]
fn temporal_package_route_rejects_a_foreign_package_instance() {
    let source_text = "profile inf = \"filament.temporal.infinite-trace/v1\";\n";
    let body = "temporal SizedNow using inf over (o: M::Order) clock \"model-steps\" on origin {
        always holds(o.size() > 0)
    }";
    let mut owner = Unit::with_profiles(Twin::Model, source_text, body, crate::TEST_PACKAGE_NAME);
    let foreign_body = format!(
        "{body}\n\
         temporal Extra using inf over (o: M::Order) clock \"model-steps\" on origin {{
             always holds(o.size() > 1)
         }}"
    );
    let foreign = Unit::with_profiles(
        Twin::Model,
        source_text,
        &foreign_body,
        crate::TEST_PACKAGE_NAME,
    );
    let current = owner.snapshot("current", "current", &POPULATION);
    let observations = owner.current("V5", &current, "o1").unwrap();
    let environments = [observations.current.unwrap().environment];
    let [source] = owner.package.checked().temporal_clauses() else {
        panic!("one owner temporal clause")
    };
    let claim = OccurrenceKey::new(source.identity().clone(), source.claim().clone());
    let [foreign_source, _] = foreign.package.checked().temporal_clauses() else {
        panic!("owner claim remains the first foreign clause")
    };
    assert_eq!(foreign_source.identity(), source.identity());
    assert_eq!(foreign_source.claim(), source.claim());
    let key = source.identity();
    let mut foreign_run = None;
    reader_dispatch::with_dispatch(&owner, |bare| {
        let form = bare
            .temporal_clause_form(
                &claim,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("owner admits its checked temporal claim");
        let world = bare
            .world(&route::bounds(), &route::builder(route::STORAGE_BYTES))
            .expect("owner package world is admitted");
        let clause = fsl_semantics::source::package_clause(
            form,
            world.types(),
            CheckingLimits::default().nodes(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("owner clause is admitted")
        .0;
        let use_context = PackageUseContext {
            claim: &claim,
            package: bare.package(),
        };
        let owner_run = evaluate_package_positions_decisive_for_use(
            PackagePositionsInput {
                evaluator: bare,
                clause: &clause,
                key,
                positions: PackagePositions::Objects {
                    environments: &environments,
                    over: &observations.self_object,
                },
                trace: TemporalTrace::Finite { len: 1 },
                ctx: &mut route::root(&route::bounds()),
            },
            use_context,
        );
        assert!(
            matches!(owner_run.result, Ok(TemporalOutcome::Pending)),
            "the owner instance must retain the prefix result"
        );
        reader_dispatch::with_dispatch(&foreign, |foreign_bare| {
            foreign_run = Some(evaluate_package_positions_decisive_for_use(
                PackagePositionsInput {
                    evaluator: foreign_bare,
                    clause: &clause,
                    key,
                    positions: PackagePositions::Objects {
                        environments: &environments,
                        over: &observations.self_object,
                    },
                    trace: TemporalTrace::Finite { len: 1 },
                    ctx: &mut route::root(&route::bounds()),
                },
                use_context,
            ));
        });
    });
    let run = foreign_run.expect("the foreign evaluator runs the native comparison");
    assert!(
        matches!(run.result, Err(TemporalRefusal::PackageInstanceMismatch)),
        "the foreign same-key package instance must be rejected at native comparison: {:?}",
        run.result
    );
}

#[test]
#[trace("FSpec-FR-370-AC-23", "FR-380-AC-7", "FR-940-AC-86", "FR-060-AC-14")]
fn temporal_context_bound_checks_each_live_position_before_the_letter() {
    use fsl_eval::temporal::{
        evaluate_positions, push_object, read_object_letter, ClauseStream, HoldsStop, LetterTape,
        ObservedPositions, StreamStop, TapeEntry, TemporalPosition, TemporalRefusal,
    };

    let mut unit = Unit::with_profiles(
        Twin::Model,
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        "bound Orders on M::orders [1]\n\
         temporal Bounded using inf over (o: M::Order) clock \"model-steps\" on origin {\n\
             always holds(true)\n\
         }\n\
         temporal EarlierViolation using inf over (o: M::Order) clock \"model-steps\" on origin {\n\
             always holds(false)\n\
         }\n\
         temporal LiteralFalse using inf over (o: M::Order) clock \"model-steps\" on origin {\n\
             false\n\
         }",
        crate::TEST_PACKAGE_NAME,
    );
    let passing = unit.snapshot("passing", "current", &POPULATION[..1]);
    let excess = unit.snapshot("excess", "current", &POPULATION);
    let passing = unit.current("V5", &passing, "o1").unwrap();
    let excess = unit.current("V5", &excess, "o1").unwrap();
    let environments = [
        passing.current.unwrap().environment,
        excess.current.unwrap().environment,
    ];
    let over = &passing.self_object;
    let temporal = |name| {
        unit.package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.clause().name() == name)
            .unwrap()
    };
    let source = temporal("Bounded");
    let key = source.identity();
    let claim = OccurrenceKey::new(key.clone(), source.claim().clone());
    let expected_bound = filament_exact::CardinalityBound::new(0, 1).unwrap();
    let lasso = TemporalTrace::Lasso {
        prefix: 0,
        loop_len: 1,
    };
    let valuation_bounds = route::bounds();
    let mut valuation_meter = route::root(&valuation_bounds);
    let valuation = fsl_eval::temporal::observed_valuation(
        &unit.package,
        source,
        ObservedPositions::Objects {
            environments: &environments[1..],
            over,
        },
        lasso,
        &mut valuation_meter,
    );
    let requested = fsl_eval::temporal::evaluate_observed_at(
        &unit.package,
        temporal("LiteralFalse"),
        &environments[1..],
        lasso,
        over,
        TemporalPosition::new(0),
        &mut route::root(&route::bounds()),
    );
    for result in [
        valuation.map(|_| ()).map_err(|stop| match stop {
            fsl_eval::temporal::ValuationStop::Refused(refusal) => refusal,
            other => panic!("unexpected valuation stop: {other:?}"),
        }),
        requested.result.map(|_| ()),
    ] {
        assert!(
            matches!(&result, Err(TemporalRefusal::PopulationRefused {
            at,
            refusal: filament_exact::Refusal::CardinalityOutOfBound { bound, count: 2, .. },
        }) if at.index() == 0 && *bound == expected_bound),
            "{result:?}"
        );
    }
    reader_dispatch::with_dispatch(&unit, |bare| {
        let form = bare
            .temporal_clause_form(
                &claim,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap();
        let (clause, _) = fsl_semantics::source::package_clause(
            form,
            bare.world(&route::bounds(), &route::builder(route::STORAGE_BYTES))
                .unwrap()
                .types(),
            CheckingLimits::default().nodes(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
        for len in [1, 2] {
            let environments = &environments[..len];
            let trace = TemporalTrace::Lasso {
                prefix: 0,
                loop_len: len as u64,
            };
            let sourced = evaluate_observed(
                &unit.package,
                source,
                environments,
                trace,
                over,
                &mut route::root(&route::bounds()),
            );
            let packed = evaluate_package_positions_decisive(
                bare,
                &clause,
                key,
                PackagePositions::Objects { environments, over },
                trace,
                &mut route::root(&route::bounds()),
            );
            for run in [sourced, packed] {
                if len == 1 {
                    assert!(
                        matches!(run.result, Ok(TemporalOutcome::Holds)),
                        "{:?}",
                        run.result
                    );
                    assert!(run.stopped.is_none());
                } else {
                    assert!(
                        matches!(&run.result, Err(TemporalRefusal::PopulationRefused { at, .. }) if at.index() == 1),
                        "{:?}",
                        run.result
                    );
                    let Some(HoldsStop::Refused { at, evaluation }) = run.stopped else {
                        panic!("the first refused live position retains its S6a result");
                    };
                    assert_eq!(at.index(), 1);
                    assert!(
                        matches!(evaluation.outcome, FamilyOutcome::Evaluated(Outcome::Stopped(
                            filament_exact::Stop::Semantic(filament_exact::SemanticStop::Refused(
                                filament_exact::Refusal::CardinalityOutOfBound { bound, count: 2, .. },
                            )),
                        )) if bound == expected_bound)
                    );
                }
            }
        }
        let earlier = temporal("EarlierViolation");
        let key = earlier.identity();
        let claim = OccurrenceKey::new(key.clone(), earlier.claim().clone());
        let (package_clause, _) = fsl_semantics::source::package_clause(
            bare.temporal_clause_form(
                &claim,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap(),
            bare.world(&route::bounds(), &route::builder(route::STORAGE_BYTES))
                .unwrap()
                .types(),
            CheckingLimits::default().nodes(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
        let trace = TemporalTrace::Lasso {
            prefix: 0,
            loop_len: 2,
        };
        let sourced = evaluate_observed(
            &unit.package,
            earlier,
            &environments,
            trace,
            over,
            &mut route::root(&route::bounds()),
        );
        let packed = evaluate_package_positions_decisive(
            bare,
            &package_clause,
            key,
            PackagePositions::Objects {
                environments: &environments,
                over,
            },
            trace,
            &mut route::root(&route::bounds()),
        );
        for run in [sourced, packed] {
            assert!(
                matches!(run.result, Ok(TemporalOutcome::Violated { at }) if at.index() == 0),
                "{:?}",
                run.result
            );
            assert!(
                run.stopped.is_none(),
                "an earlier violation beats the later excess"
            );
        }
    });

    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let mut stream = ClauseStream::open(source.clause(), &mut meter)
        .unwrap()
        .unwrap();
    push_object(
        &unit.package,
        source,
        &mut stream,
        (&environments[0], over),
        &mut meter,
    )
    .unwrap();
    assert!(matches!(
        push_object(&unit.package, source, &mut stream, (&environments[1], over), &mut meter),
        Err(StreamStop::PopulationRefused { at, .. }) if at == TemporalPosition::new(1)
    ));
    assert_eq!(stream.len(), 1);

    let mut tape = LetterTape::new();
    for environment in &environments {
        tape.push(read_object_letter(
            &unit.package,
            source,
            environment.clone(),
            over,
            &mut meter,
        ));
    }
    assert!(matches!(
        tape.entries(),
        [TapeEntry::Read(_), TapeEntry::Object(_)]
    ));
    let cached = evaluate_positions(
        &unit.package,
        source,
        ObservedPositions::ObjectTape {
            tape: &tape,
            over,
            from: 0,
        },
        TemporalTrace::Finite { len: 2 },
        None,
        &mut meter,
    );
    assert!(
        matches!(cached.result, Err(TemporalRefusal::PopulationRefused { at, .. }) if at.index() == 1),
        "{:?}",
        cached.result
    );

    let cancel = filament_exact::Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let meter_bounds = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
    let mut meter = route::root(&meter_bounds);
    let cancelled = evaluate_observed(
        &unit.package,
        source,
        &environments[1..],
        TemporalTrace::Lasso {
            prefix: 0,
            loop_len: 1,
        },
        over,
        &mut meter,
    );
    assert!(
        matches!(cancelled.result, Ok(TemporalOutcome::Incomplete(_))),
        "{:?}",
        cancelled.result
    );
    assert!(cancelled.stopped.is_none());
}

#[test]
#[trace("FSpec-FR-370-AC-23")]
fn temporal_population_excess_uses_carried_order_on_both_routes() {
    let mut model: Json = serde_json::from_slice(&document()).unwrap();
    let types = model["types"].as_array_mut().unwrap();
    let order = types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Order"))
        .unwrap();
    let bump = order["operations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|operation| operation["name"] == "bump")
        .unwrap();
    bump["frame"]["creates"] = json!([ident("Order"), ident("Sub")]);
    model["populations"]
        .as_array_mut()
        .unwrap()
        .push(population("suborders", "Sub"));
    let mut unit = Unit::with_model_document(
        Twin::Model,
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        "bound ASubOrders on M::suborders [2]\n\
         bound ZOrders on M::orders [1]\n\
         temporal Bounded using inf over (o: M::Order) clock \"model-steps\" on origin {\n\
             always holds(true)\n\
         }",
        crate::TEST_PACKAGE_NAME,
        &serde_json::to_vec(&model).unwrap(),
    );
    let snapshots = [
        ("pre", 2, &[("o1", "Order", 3)][..]),
        ("post", 3, &[("o1", "Order", 4), ("o2", "Order", 1)][..]),
    ]
    .map(|(phase, suborders, orders)| {
        let snapshot = unit.snapshot(phase, phase, orders);
        let mut value: Json = serde_json::from_slice(&unit.snapshots[&snapshot]).unwrap();
        let objects = (0..suborders)
            .map(|index| {
                json!({"key": format!("s{index}"), "type": ident("Sub"),
                "fields": {"total": {"integer": "3"}, "note": {"absent": {}}}})
            })
            .collect::<Vec<_>>();
        value["populations"].as_array_mut().unwrap().push(json!({
            "population": ident("suborders"), "complete": true, "objects": objects,
        }));
        unit.provide(phase, value)
    });
    let invocation = unit.invocation("creates-two", &snapshots[0], &snapshots[1]);
    let mut value: Json = serde_json::from_slice(&unit.invocations[&invocation]).unwrap();
    value["created"] = json!([
        {"population": ident("orders"), "key": "o2"},
        {"population": ident("suborders"), "key": "s2"},
    ]);
    unit.invocations
        .insert(invocation.clone(), serde_json::to_vec(&value).unwrap());
    let admitted = unit
        .invoked("R", &invocation)
        .expect("admitted Before and After observations");
    let over = admitted.self_object;
    let environments = [
        admitted.pre.unwrap().environment,
        admitted.post.unwrap().environment,
    ];
    for (environment, (orders, suborders)) in environments.iter().zip([(1, 2), (2, 3)]) {
        assert_eq!(
            environment.population_size_by_declaration(&ident("orders")),
            Some(orders)
        );
        assert_eq!(
            environment.population_size_by_declaration(&ident("suborders")),
            Some(suborders)
        );
    }
    let [source] = unit.package.checked().temporal_clauses() else {
        panic!("one clause")
    };
    let key = source.identity();
    let claim = OccurrenceKey::new(key.clone(), source.claim().clone());
    reader_dispatch::with_dispatch(&unit, |bare| {
        let (clause, _) = fsl_semantics::source::package_clause(
            bare.temporal_clause_form(
                &claim,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap(),
            bare.world(&route::bounds(), &route::builder(route::STORAGE_BYTES))
                .unwrap()
                .types(),
            CheckingLimits::default().nodes(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
        let trace = TemporalTrace::Lasso {
            prefix: 0,
            loop_len: 2,
        };
        let source_result = evaluate_observed(
            &unit.package,
            source,
            &environments,
            trace,
            &over,
            &mut route::root(&route::bounds()),
        );
        let package_result = evaluate_package_positions_decisive(
            bare,
            &clause,
            key,
            PackagePositions::Objects {
                environments: &environments,
                over: &over,
            },
            trace,
            &mut route::root(&route::bounds()),
        );
        for run in [source_result, package_result] {
            assert!(
                matches!(&run.result, Err(TemporalRefusal::PopulationRefused {
                at, refusal: filament_exact::Refusal::CardinalityOutOfBound { bound, count: 3, .. },
            }) if at.index() == 1 && *bound == filament_exact::CardinalityBound::new(0, 2).unwrap()),
                "the carried SubOrders bound is first, although Orders sorts first by key: {:?}",
                run.result
            );
        }
    });
}
