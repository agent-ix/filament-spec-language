// SPDX-License-Identifier: AGPL-3.0-or-later
//! A temporal holds atom can read a selected foreign guard and body.

use super::*;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::temporal::{
    evaluate_observed, evaluate_package_positions_decisive, PackagePositions, TemporalOutcome,
    TemporalTrace,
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
        let form = bare.temporal_clause_form(&claim).unwrap();
        let (clause, _) = fsl_semantics::source::package_clause(
            form,
            bare.world().unwrap().types(),
            CheckingLimits::default().nodes(),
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
            &mut Meter::new(UNLIMITED),
        );
        let run = evaluate_package_positions_decisive(
            bare,
            &clause,
            key,
            positions,
            trace,
            &mut Meter::new(UNLIMITED),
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

#[test]
#[trace("FSpec-FR-370-AC-23", "FR-380-AC-7")]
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
    reader_dispatch::with_dispatch(&unit, |bare| {
        let form = bare.temporal_clause_form(&claim).unwrap();
        let (clause, _) = fsl_semantics::source::package_clause(
            form,
            bare.world().unwrap().types(),
            CheckingLimits::default().nodes(),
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
                &mut Meter::new(UNLIMITED),
            );
            let packed = evaluate_package_positions_decisive(
                bare,
                &clause,
                key,
                PackagePositions::Objects { environments, over },
                trace,
                &mut Meter::new(UNLIMITED),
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
                        matches!(evaluation.outcome, FamilyOutcome::Evaluated(Outcome::Refused(
                        filament_exact::Refusal::CardinalityOutOfBound { bound, count: 2, .. },
                    )) if bound == expected_bound)
                    );
                }
            }
        }
        let earlier = temporal("EarlierViolation");
        let key = earlier.identity();
        let claim = OccurrenceKey::new(key.clone(), earlier.claim().clone());
        let (package_clause, _) = fsl_semantics::source::package_clause(
            bare.temporal_clause_form(&claim).unwrap(),
            bare.world().unwrap().types(),
            CheckingLimits::default().nodes(),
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
            &mut Meter::new(UNLIMITED),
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
            &mut Meter::new(UNLIMITED),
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

    let mut meter = Meter::new(UNLIMITED);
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
    let mut meter = Meter::new(UNLIMITED).with_cancel(cancel);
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
