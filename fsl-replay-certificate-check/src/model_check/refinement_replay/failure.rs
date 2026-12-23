// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare the entire recomputed failure, including undefined evaluation evidence.

use super::{
    disagreement, no_value_cause, Category, CounterexampleKind, DisagreementCause, Found,
    ModelState, RefinementFailure, RefinementTraceSettlement, UndefinedEvaluation, UndefinedLocus,
};
use crate::execute::refusal::ReplayRefusal;
use fsl_eval::context::EvalContext;
use fsl_replay_base::result::FailureEvidence;
use ix_trace_rs::implements;

#[implements("FR-145-AC-10")]
fn undefined_failure(evaluation: &UndefinedEvaluation) -> Option<RefinementFailure> {
    let position = evaluation.site.position;
    match &evaluation.site.locus {
        UndefinedLocus::Mapping(site) => Some(RefinementFailure::Undefined {
            position,
            row: site.row.clone(),
        }),
        UndefinedLocus::Contract(clause) => Some(RefinementFailure::UndefinedContract {
            position,
            clause: clause.clone(),
        }),
        _ => None,
    }
}

#[implements("FR-145-AC-10")]
pub(super) fn settle_failure(
    recorded: &RefinementFailure,
    kind: &CounterexampleKind,
    found: Found,
    mapped: Vec<ModelState>,
    ctx: &EvalContext<'_>,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    use RefinementTraceSettlement::{Inconclusive, Reproduced, Stopped};
    let mismatch = || Inconclusive(disagreement(Category::Violation));
    let recomputed = match found {
        Found::Nothing => return Ok(Inconclusive(disagreement(Category::Success))),
        Found::Undetermined => return Ok(Inconclusive(no_value_cause())),
        Found::Stopped(reached) => return Ok(Stopped(reached)),
        Found::Failed(failure) => FailureEvidence {
            failure,
            evaluation: None,
        },
        Found::Undefined(evaluation) => {
            let Some(failure) = undefined_failure(&evaluation) else {
                return Ok(mismatch());
            };
            FailureEvidence {
                failure,
                evaluation: Some(*evaluation),
            }
        }
    };
    let evaluation = match recorded {
        RefinementFailure::Undefined { .. } | RefinementFailure::UndefinedContract { .. } => {
            let CounterexampleKind::UndefinedEvaluation(claimed) = kind else {
                return Ok(mismatch());
            };
            if undefined_failure(claimed).as_ref() != Some(recorded) {
                return Ok(mismatch());
            }
            Some(
                claimed
                    .copy_within(ctx.bounds(), ctx.builder())
                    .map_err(|stop| super::super::replay::stop_refusal(ctx, stop))?,
            )
        }
        _ => None,
    };
    let expected = FailureEvidence {
        failure: recorded.clone(),
        evaluation,
    };
    if expected != recomputed {
        return Ok(Inconclusive(DisagreementCause::Failure {
            expected: Box::new(expected),
            recomputed: Box::new(recomputed),
        }));
    }
    if expected.evaluation.is_none() && *kind != CounterexampleKind::Formula {
        return Ok(mismatch());
    }
    Ok(Reproduced {
        failure: recomputed.failure,
        mapped,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exec_fixture::Root;
    use fsl_eval::simulation::StateKey;
    use fsl_eval::temporal::UndefinedCause;
    use fsl_replay_base::model_check::counterexample::UndefinedSite;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-145-AC-10")]
    fn failure_pair_for_changed_position_and_kind() {
        let root = Root::new();
        let ctx = root.ctx();
        let recorded = RefinementFailure::StutterChanged { position: 1 };
        for actual in [
            RefinementFailure::StutterChanged { position: 2 },
            RefinementFailure::NoAbstractMatch { position: 1 },
        ] {
            let RefinementTraceSettlement::Inconclusive(DisagreementCause::Failure {
                expected,
                recomputed,
            }) = settle_failure(
                &recorded,
                &CounterexampleKind::Formula,
                Found::Failed(actual.clone()),
                Vec::new(),
                &ctx,
            )
            .expect("failure settlement completes")
            else {
                panic!("two different failures must retain their evidence")
            };
            assert_eq!(expected.failure, recorded);
            assert_eq!(recomputed.failure, actual);
            assert_eq!(expected.evaluation, None);
            assert_eq!(recomputed.evaluation, None);
        }
    }

    #[test]
    #[trace("FR-145-AC-10")]
    fn failure_pair_same_contract_different_state() {
        let root = Root::new();
        let ctx = root.ctx();
        let recorded = RefinementFailure::UndefinedContract {
            position: 1,
            clause: "guard".into(),
        };
        let evaluation = |key| UndefinedEvaluation {
            site: UndefinedSite {
                position: 1,
                state_key: StateKey::from_canonical_bytes(vec![key]),
                locus: UndefinedLocus::Contract("guard".into()),
                transition: None,
                time: None,
            },
            cause: UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero),
        };
        let kind = CounterexampleKind::UndefinedEvaluation(evaluation(1));
        let replay = |key| {
            settle_failure(
                &recorded,
                &kind,
                Found::Undefined(Box::new(evaluation(key))),
                Vec::new(),
                &ctx,
            )
            .expect("failure settlement completes")
        };
        assert!(matches!(
            replay(1),
            RefinementTraceSettlement::Reproduced { .. }
        ));
        let RefinementTraceSettlement::Inconclusive(DisagreementCause::Failure {
            expected,
            recomputed,
        }) = replay(2)
        else {
            panic!("the state key is part of the evaluation")
        };
        assert_eq!(expected.evaluation, Some(evaluation(1)));
        assert_eq!(recomputed.evaluation, Some(evaluation(2)));
    }

    #[test]
    #[trace("FR-145-AC-10")]
    fn failure_pair_same_kind_changed_rejection_cause() {
        let root = Root::new();
        let ctx = root.ctx();
        use fsl_replay_base::model_check::counterexample::StepRejection;
        let transition = filament_semantic_value::model_transition::ModelTransition::new(
            r#"{"name":"advance"}"#.to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(4096),
        )
        .expect("transition identity");
        let failure = |cause| RefinementFailure::AbstractStepRejected {
            position: 2,
            transition: transition.clone(),
            cause,
        };
        let recorded = failure(StepRejection::Precondition {
            clause: "ready".into(),
        });
        let actual = failure(StepRejection::Postcondition);
        let RefinementTraceSettlement::Inconclusive(DisagreementCause::Failure {
            expected,
            recomputed,
        }) = settle_failure(
            &recorded,
            &CounterexampleKind::Formula,
            Found::Failed(actual.clone()),
            Vec::new(),
            &ctx,
        )
        .expect("failure settlement completes")
        else {
            panic!("the rejection cause is part of the failure")
        };
        assert_eq!(expected.failure, recorded);
        assert_eq!(recomputed.failure, actual);
    }

    #[test]
    #[trace("FR-145-AC-10")]
    fn failure_pair_for_changed_undefined_locus_or_reason() {
        let root = Root::new();
        let ctx = root.ctx();
        use filament_checked::key::DeclarationKey;
        use fsl_replay_base::model_check::counterexample::{MappingRowRef, MappingSite, ObjectKey};
        let key = |node: &str| DeclarationKey {
            package: "example".into(),
            node: node.into(),
        };
        let row = MappingRowRef::Object {
            concrete_type: key("Item"),
        };
        let recorded = RefinementFailure::Undefined {
            position: 3,
            row: row.clone(),
        };
        let evaluation = |name: &str, reason| UndefinedEvaluation {
            site: UndefinedSite {
                position: 3,
                state_key: StateKey::from_canonical_bytes(vec![3]),
                locus: UndefinedLocus::Mapping(Box::new(MappingSite {
                    row: row.clone(),
                    object: Some(ObjectKey {
                        population: key("items"),
                        key: name.into(),
                    }),
                })),
                transition: None,
                time: None,
            },
            cause: UndefinedCause::Kernel(reason),
        };
        let original = evaluation("a", filament_exact::Undefined::DivisionByZero);
        for (name, reason) in [
            ("b", filament_exact::Undefined::DivisionByZero),
            ("a", filament_exact::Undefined::NoElement),
        ] {
            let actual = evaluation(name, reason);
            let actual_copy = actual
                .copy_within(ctx.bounds(), ctx.builder())
                .expect("the fixture evaluation fits its bounded route");
            let RefinementTraceSettlement::Inconclusive(DisagreementCause::Failure {
                expected,
                recomputed,
            }) = settle_failure(
                &recorded,
                &CounterexampleKind::UndefinedEvaluation(evaluation(
                    "a",
                    filament_exact::Undefined::DivisionByZero,
                )),
                Found::Undefined(Box::new(actual)),
                Vec::new(),
                &ctx,
            )
            .expect("failure settlement completes")
            else {
                panic!("different evaluations require a failure pair")
            };
            assert_eq!(expected.failure, recomputed.failure);
            assert_eq!(expected.evaluation.as_ref(), Some(&original));
            assert_eq!(recomputed.evaluation.as_ref(), Some(&actual_copy));
        }
    }

    #[test]
    #[trace("FR-145-AC-10")]
    fn no_pair_for_no_failure_no_value_stop_or_same_record_witness_mismatch() {
        let root = Root::new();
        let ctx = root.ctx();
        use super::super::{ModelCheckLimit, StopRecord};
        use RefinementTraceSettlement::{Inconclusive, Stopped};
        let recorded = RefinementFailure::NoAbstractMatch { position: 2 };
        let replay = |found| {
            settle_failure(
                &recorded,
                &CounterexampleKind::Formula,
                found,
                Vec::new(),
                &ctx,
            )
            .expect("failure settlement completes")
        };
        assert!(
            matches!(replay(Found::Nothing), Inconclusive(DisagreementCause::Verdicts { proved, replayed }) if proved.category() == Category::Violation && replayed.category() == Category::Success)
        );
        assert!(matches!(
            replay(Found::Undetermined),
            Inconclusive(DisagreementCause::NoValue { .. })
        ));
        let stop =
            fsl_replay_base::result::terminal_data::ModelCheckLimit::MaxStates.stop_record(1, None);
        assert!(matches!(replay(Found::Stopped(stop.clone())), Stopped(actual) if actual == stop));
        let result = settle_failure(
            &recorded,
            &CounterexampleKind::Deadlock,
            Found::Failed(recorded.clone()),
            Vec::new(),
            &ctx,
        )
        .expect("failure settlement completes");
        assert!(
            matches!(result, Inconclusive(DisagreementCause::Verdicts { proved, replayed }) if proved.category() == Category::Violation && replayed.category() == Category::Violation)
        );
    }
}
