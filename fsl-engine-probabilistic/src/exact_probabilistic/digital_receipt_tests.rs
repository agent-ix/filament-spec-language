// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(feature = "test-support")]
mod receipt_tests {
    use super::*;
    use crate::exact_probabilistic::item::fixture::shared;
    use crate::exact_probabilistic::private_scenarios::Scenario;
    use crate::exact_probabilistic::route::ProbabilityOperations;
    use fsl_replay_base::product_action::FreeDelay;
    use ix_trace_rs::trace;

    pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
        match name {
            "undefined_digital_mixed_receipt_names_every_positive_original_row_before_reading_the_post" => undefined_digital_mixed_receipt_names_every_positive_original_row_before_reading_the_post(scenario),
            "first_undefined_tied_post_keeps_due_key_and_automatic_choice_receipt" => first_undefined_tied_post_keeps_due_key_and_automatic_choice_receipt(scenario),
            "original_trace_copy_keeps_context_full_policy_decision_source_and_nonempty_chain" => original_trace_copy_keeps_context_full_policy_decision_source_and_nonempty_chain(scenario),
            _ => return false,
        }
        true
    }

    #[trace("FR-196-AC-14", "FR-196-AC-31", "FR-203-AC-33")]
    fn undefined_digital_mixed_receipt_names_every_positive_original_row_before_reading_the_post<
        'model,
        S: Scenario<'model>,
    >(
        scenario: &mut S,
    ) {
        let (request, claim, _) = scenario.fixture(0);
        let item = shared(Cancel::new());
        let system =
            ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
        let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
        let limits = scenario.exact_limits();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &limits,
            item,
            Some(false),
            scenario.operations(),
        )
        .unwrap();
        let Err(Halt::Undefined(path)) = builder.explore() else {
            panic!("A at the first original tie makes the target undefined");
        };
        let ProductAction::FreeDelays(rows) = path.steps[0]
            .choice
            .as_ref()
            .expect("actual full mixed choice")
        else {
            panic!("mixed action, not Identity(selected)");
        };
        assert_eq!(rows.len(), 2);
        assert_eq!(
            rows.iter().map(|row| row.given[0].1).collect::<Vec<_>>(),
            [1, 3]
        );
        assert!(rows
            .iter()
            .all(|row| row.given.len() == 1 && row.free.len() == 1));
        assert!(rows.iter().all(|row| row.free[0].1 == FreeDelay::Tick(1)));
        assert_eq!(
            path.steps[0].choice_source.as_deref(),
            Some(path.initial_key.as_ref())
        );
        assert_eq!(
            path.position, 1,
            "off-row policy completion must not read a later hypothetical post"
        );
        assert_eq!(path.probability, item.small(1, 4).unwrap(), "G=1 has mass one half, then A wins the two-operation tie with one half; no other G gives this first-A prefix");
        let product = path.steps.iter().fold(item.one().unwrap(), |mass, step| {
            item.mul(&mass, &step.probability).unwrap()
        });
        assert_eq!(product, path.probability);
    }

    #[trace("FR-196-AC-8", "FR-196-AC-13", "FR-203-AC-33")]
    fn first_undefined_tied_post_keeps_due_key_and_automatic_choice_receipt<
        'model,
        S: Scenario<'model>,
    >(
        scenario: &mut S,
    ) {
        let (request, claim, _) = scenario.fixture(0);
        let item = shared(Cancel::new());
        let system =
            ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
        let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
        let limits = scenario.exact_limits();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &limits,
            item,
            None,
            scenario.operations(),
        )
        .unwrap();
        let Err(Halt::Undefined(path)) = builder.explore() else {
            panic!("the actual first A post must make P undefined");
        };
        assert_eq!(path.position, 1);
        assert_eq!(path.steps.len(), 1);
        assert_eq!(path.steps[0].draw.as_ref().unwrap().len(), 0);
        assert!(
            path.steps[0].choice_source.is_none(),
            "the workload draw is automatic"
        );
        assert!(
            matches!(&path.steps[0].choice, Some(ProductAction::Identity(identity)) if identity.operation.ends_with("/a\",\"package\":\"test/timed\"}"))
        );
        let key: JsonValue =
            serde_json::from_slice(path.key.certificate_state.as_ref().unwrap().as_bytes())
                .unwrap();
        assert_eq!(key[7][0], "tied");
        assert_eq!(
            key[7][1].as_array().unwrap().len(),
            1,
            "disabled B is retained at the failing read before neutral discharge"
        );
        assert_eq!(
            path.steps[0].target.certificate_state,
            path.key.certificate_state
        );
        assert_eq!(path.probability, item.small(1, 2).unwrap());
        assert!(matches!(
            path.read,
            UndefinedRead::Predicate(super::super::PredicateRole::Target)
        ));
    }

    #[trace("FR-196-AC-13", "FR-196-AC-14", "FR-196-AC-28", "FR-204-AC-45")]
    fn original_trace_copy_keeps_context_full_policy_decision_source_and_nonempty_chain<
        'model,
        S: Scenario<'model>,
    >(
        scenario: &mut S,
    ) {
        let (request, claim, _) = scenario.fixture(0);
        let item = shared(Cancel::new());
        let system =
            ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
        let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
        let limits = scenario.exact_limits();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &limits,
            item,
            None,
            scenario.operations(),
        )
        .unwrap();
        let Err(Halt::Undefined(path)) = builder.explore() else {
            panic!("actual undefined source prefix");
        };
        let state = &builder.nodes[0].state;
        let identities = system
            .actions(&state.model, &mut item.ctx_mut())
            .unwrap()
            .unwrap();
        let copy = |identity: &ScheduledIdentity| {
            super::super::build::copy_identity(item, identity).expect("identity copy fits the bounds")
        };
        let identity_of = |needle: &str| {
            let found = identities
                .iter()
                .find(|action| action.identity.operation.contains(needle))
                .unwrap();
            item.boxed(copy(&found.identity)).unwrap()
        };
        let a = identity_of("/a\"");
        let b = identity_of("/b\"");
        let policy = ProductAction::FreeDelays(
            item.boxed(vec![
                FreeDelayRow {
                    given: vec![(copy(&a), 1)],
                    free: vec![(copy(&b), FreeDelay::Tick(2))],
                },
                FreeDelayRow {
                    given: vec![(copy(&a), 3)],
                    free: vec![(copy(&b), FreeDelay::Tick(1))],
                },
            ])
            .unwrap(),
        );
        let mut reached = builder
            .copy_state(state)
            .unwrap_or_else(|_| panic!("legacy state copy"));
        reached.tied = vec![b];
        let trace = TraceStep {
            choice_source: Some(Box::new((*path.initial_key).clone())),
            choice: Some(policy.clone()),
            action: Some(a.clone()),
            draw: Some(item.boxed(Vec::new()).unwrap()),
            probability: path.probability.clone(),
            elapsed_ticks: 1,
            chain: vec![TraceHop {
                choice_source: Some(Box::new((*path.initial_key).clone())),
                choice: Some(policy.clone()),
                action: a,
                draw: item.boxed(Vec::new()).unwrap(),
                probability: path.probability.clone(),
                elapsed_ticks: 1,
                reached,
                target: Some((*path.key).clone()),
            }],
        };
        builder.owner = ItemOwner::Funded(Rc::new(RefCell::new(
            scenario.operations().admission(item),
        )));
        let retained_before = item.storage().live();
        let copied = builder
            .copy_source_trace(&trace)
            .unwrap_or_else(|_| panic!("contextual original trace copy"));
        assert_eq!(copied.choice, Some(policy.clone()));
        assert_eq!(
            copied.choice_source.as_deref(),
            trace.choice_source.as_deref()
        );
        assert_eq!(copied.chain.len(), 1);
        assert_eq!(copied.chain[0].choice, Some(policy));
        assert_eq!(copied.chain[0].reached.tied, trace.chain[0].reached.tied);
        assert_eq!(copied.chain[0].target, trace.chain[0].target);
        assert!(copied.choice_source.as_ref().unwrap().binding.is_some());
        let steps = builder
            .path_steps(&copied, &path.key)
            .unwrap_or_else(|_| panic!("the same admitted path projection"));
        assert_eq!(steps[0].choice, copied.chain[0].choice);
        assert_eq!(
            steps[0].choice_source.as_deref(),
            trace.choice_source.as_deref()
        );
        assert!(steps[0].draw.as_ref().is_some_and(|draw| draw.is_empty()));
        // PORT-JUDGEMENT: the cumulative storage prefix `storage > 31` is gone;
        // the copies lease from the item, held by the retained admission, so
        // the live bytes grow past what the item held when the view was opened.
        assert!(
            item.storage().live() > retained_before,
            "new receipt copies retain storage leased from the original item"
        );
        drop(builder);
    }
}
