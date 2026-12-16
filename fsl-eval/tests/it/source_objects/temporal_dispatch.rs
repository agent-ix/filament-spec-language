// SPDX-License-Identifier: AGPL-3.0-or-later
//! A refused dispatch in a holds atom stops its temporal clause.

use super::*;
use filament_eval::FamilyResult;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::temporal::{
    evaluate_package_positions_decisive, HoldsStop, PackagePositions, TemporalPosition,
    TemporalRefusal, TemporalTrace,
};

#[test]
#[trace("FR-940-AC-86", "TC-3311")]
fn temporal_holds_keeps_the_selected_guard_refusal() {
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
        let run = evaluate_package_positions_decisive(
            bare,
            &clause,
            key,
            positions,
            TemporalTrace::Finite { len: 1 },
            &mut Meter::new(UNLIMITED),
        );
        let zero = TemporalPosition::new(0);
        assert!(
            matches!(&run.result, Err(TemporalRefusal::ConditionRefused { at }) if *at == zero),
            "{:?}",
            run.result
        );
        let Some(HoldsStop::Refused { at, evaluation }) = run.stopped else {
            panic!("the refused atom retains its evaluation")
        };
        assert_eq!(at, zero);
        let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = evaluation.outcome
        else {
            panic!("the selected guard could not run")
        };
        assert_eq!(cause.catalog_code().code(), "unknown_required_feature");
        assert_eq!(cause.catalog_code().cause(), "unsupported-feature");
        assert_eq!(
            cause.catalog_fields().unwrap()["feature"],
            "filament.op.model.dispatch_call"
        );
    });
}
