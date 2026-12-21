// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private potential-enabled assertions under the original native scenario setup.

use super::*;
use crate::exact_probabilistic::item::fixture::shared;
use crate::exact_probabilistic::private_scenarios::Scenario;
use filament_exact::CancelCause;
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

fn choice<'a, 'local>(choices: &'a [Enabled<'local>], operation: &str) -> &'a Enabled<'local> {
    choices
        .iter()
        .find(|choice| choice.identity.operation.contains(operation))
        .expect("the native operation is offered")
}

fn not_markov<T>(result: Step<T>) -> Box<NotMarkov> {
    match result {
        Err(Halt::Refusal(ProductRefusal::NotMarkov(cause)))
        | Err(Halt::Refusal(ProductRefusal::NotMarkovOutput(cause, _))) => cause,
        _ => panic!("the original native NotMarkov diagnostic is required"),
    }
}

#[trace("FR-187-AC-3", "FR-204-AC-20", "FR-204-AC-45")]
fn potential_enabled_retains_later_mixed_draws_until_positive_selection<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for reset in [false, true] {
        let (request, claim, _) = scenario.fixture(usize::from(reset));
        let item = shared(Cancel::new());
        let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
        let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
        let initial = timed
            .initial(&item.ctx())
            .expect("the fixture initial domain constructs")
            .remove(0);
        let fire = timed
            .delay(&initial, &item.one().unwrap(), &mut item.ctx_mut())
            .unwrap()
            .unwrap();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &scenario.exact_limits(),
            item,
            Some(false),
            scenario.operations(),
        )
        .unwrap();
        let local = builder
            .local(fire.discrete())
            .unwrap_or_else(|_| panic!("native Fire local"));
        let clocks = builder
            .digital(fire.clocks())
            .unwrap_or_else(|_| panic!("native Fire clocks"));
        let initial_choices = builder
            .enabled(&local, fire.discrete(), &clocks)
            .unwrap_or_else(|_| panic!("the original Ready draw law is complete"));
        let original: Vec<_> = initial_choices
            .iter()
            .map(|choice| choice.identity.clone())
            .collect();
        let a = choice(&initial_choices, "Call/a");
        builder
            .validate_current_posts(fire.discrete(), a)
            .unwrap_or_else(|_| panic!("A has one native post"));
        let after_a = &a.draws[0].posts[0];
        let local_a = builder
            .local(&after_a.model)
            .unwrap_or_else(|_| panic!("native A post local"));
        let potential = builder
            .potential_enabled(&local_a, &after_a.model, &after_a.clocks)
            .unwrap_or_else(|_| panic!("inventory must not select B"));
        let b = choice(&potential, "Call/b");
        let c = choice(&potential, "Call/c");
        assert_eq!(
            b.draws.len(),
            2,
            "both positive native random draws survive inventory"
        );
        assert!(b
            .draws
            .iter()
            .all(|draw| draw.probability == item.small(1, 2).unwrap()));
        assert!(
            b.draws.iter().any(|draw| draw.posts.len() == 1),
            "the favorable actual draw is legal"
        );
        let due = vec![b.identity.clone(), c.identity.clone()];
        let workload = system.input().probabilistic.workload("W").unwrap();
        assert_eq!(
            builder
                .current_ready_probabilities(workload, &original, &due, &potential)
                .unwrap_or_else(|_| panic!("potential positive PM2 shares")),
            vec![item.small(1, 2).unwrap(); 2]
        );
        let selected = builder.validate_current_posts(&after_a.model, b);
        if reset {
            assert!(b.draws.iter().all(|draw| draw.posts.len() == 1));
            selected.unwrap_or_else(|_| panic!("native reset makes every positive B draw legal"));
            let ordinary = builder
                .enabled(&local_a, &after_a.model, &after_a.clocks)
                .unwrap_or_else(|_| panic!("ordinary complete sibling"));
            assert_eq!(choice(&ordinary, "Call/b").draws.len(), 2);
        } else {
            let blocked = b.draws.iter().find(|draw| draw.posts.is_empty()).unwrap();
            let cause = not_markov(selected);
            assert_eq!(cause.transition, *b.identity);
            assert_eq!(&cause.drawn_transition, blocked.transition);
            assert!(fsl_eval::simulation::model::same_values(
                &cause.random,
                &blocked.random
            ));
            assert_eq!(cause.post_states, 0);
            assert!(cause.post_state_examples.is_empty());
            assert_eq!(
                cause.state,
                system
                    .state_key(&after_a.model, IdentityLimits::default(), &item.ctx())
                    .unwrap()
                    .1
            );
            let ordinary = not_markov(builder.enabled(&local_a, &after_a.model, &after_a.clocks));
            assert_eq!(
                ordinary, cause,
                "ordinary still reports its original first empty draw"
            );
        }
    }
}

#[trace("FR-204-AC-20")]
fn potential_enabled_zero_suppressed_or_unselected_mixed_identity_can_be_disabled<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let item = shared(Cancel::new());
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let initial = timed
        .initial(&item.ctx())
        .expect("the fixture initial domain constructs")
        .remove(0);
    let fire = timed
        .delay(&initial, &item.one().unwrap(), &mut item.ctx_mut())
        .unwrap()
        .unwrap();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &scenario.exact_limits(),
        item,
        Some(false),
        scenario.operations(),
    )
    .unwrap();
    let local = builder
        .local(fire.discrete())
        .unwrap_or_else(|_| panic!("native Fire local"));
    let clocks = builder
        .digital(fire.clocks())
        .unwrap_or_else(|_| panic!("native Fire clocks"));
    let initial_choices = builder
        .enabled(&local, fire.discrete(), &clocks)
        .unwrap_or_else(|_| panic!("native original law"));
    let original: Vec<_> = initial_choices
        .iter()
        .map(|choice| choice.identity.clone())
        .collect();
    let after_a = &choice(&initial_choices, "Call/a").draws[0].posts[0];
    let local_a = builder
        .local(&after_a.model)
        .unwrap_or_else(|_| panic!("native A post local"));
    let potential = builder
        .potential_enabled(&local_a, &after_a.model, &after_a.clocks)
        .unwrap_or_else(|_| panic!("mixed inventory remains available"));
    let b = choice(&potential, "Call/b");
    let c = choice(&potential, "Call/c");
    assert!(b.draws.iter().any(|draw| draw.posts.is_empty()));
    let due = vec![b.identity.clone(), c.identity.clone()];
    let quiet = system.input().probabilistic.workload("Quiet").unwrap();
    assert_eq!(
        builder
            .current_ready_probabilities(quiet, &original, &due, &potential)
            .unwrap_or_else(|_| panic!("zero B is suppressed before strict validation")),
        vec![item.zero().unwrap(), item.one().unwrap()]
    );
    builder
        .validate_current_posts(&after_a.model, c)
        .unwrap_or_else(|_| panic!("selecting C does not validate unselected B"));
    let after_c = &c.draws[0].posts[0];
    let local_c = builder
        .local(&after_c.model)
        .unwrap_or_else(|_| panic!("native C post local"));
    let unavailable = builder
        .potential_enabled(&local_c, &after_c.model, &after_c.clocks)
        .unwrap_or_else(|_| panic!("all-empty B is omitted after C's real disabling post"));
    assert!(!unavailable
        .iter()
        .any(|choice| choice.identity == b.identity));
    let ordinary = builder
        .enabled(&local_c, &after_c.model, &after_c.clocks)
        .unwrap_or_else(|_| panic!("ordinary also omits entirely unavailable B"));
    assert!(!ordinary.iter().any(|choice| choice.identity == b.identity));
    assert_eq!(
        builder
            .current_ready_probabilities(
                quiet,
                &original,
                std::slice::from_ref(&b.identity),
                &unavailable
            )
            .unwrap_or_else(|_| panic!("disabled due is neutral")),
        vec![item.zero().unwrap()]
    );
}

#[trace("FR-187-AC-3", "FR-204-AC-20", "FR-204-AC-43")]
fn potential_enabled_preserves_two_native_posts_and_selected_workload_refuses_them<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let item = shared(Cancel::new());
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let initial = timed
        .initial(&item.ctx())
        .expect("the fixture initial domain constructs")
        .remove(0);
    let mut builder = configured(
        &system,
        timed,
        claim,
        &scenario.exact_limits(),
        item,
        Some(false),
        scenario.operations(),
    )
    .unwrap();
    let local = builder
        .local(initial.discrete())
        .unwrap_or_else(|_| panic!("native nondeterministic local"));
    let clocks = builder
        .digital(initial.clocks())
        .unwrap_or_else(|_| panic!("native initial clocks"));
    let ordinary = builder
        .enabled(&local, initial.discrete(), &clocks)
        .unwrap_or_else(|_| panic!("ordinary permits scheduler post alternatives"));
    let potential = builder
        .potential_enabled(&local, initial.discrete(), &clocks)
        .unwrap_or_else(|_| panic!("potential retains every post alternative"));
    let fork = choice(&potential, "Call/fork");
    assert_eq!(fork.draws.len(), 1);
    assert_eq!(
        fork.draws[0].posts.len(),
        2,
        "an unconstrained modified native Boolean gives two posts"
    );
    assert_eq!(choice(&ordinary, "Call/fork").draws[0].posts.len(), 2);
    let cause = not_markov(builder.validate_current_posts(initial.discrete(), fork));
    assert_eq!(cause.transition, *fork.identity);
    assert_eq!(cause.post_states, 2);
    assert_eq!(
        cause.post_state_examples,
        fork.draws[0]
            .posts
            .iter()
            .map(|post| system
                .state_key(&post.model, IdentityLimits::default(), &item.ctx())
                .unwrap()
                .1)
            .collect::<Vec<_>>()
    );
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
fn potential_enabled_and_selected_validation_preserve_original_stop_prefixes<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for potential in [false, true] {
        for case in [0, 2] {
            let (request, claim, _) = scenario.fixture(usize::from(potential) * 3 + case);
            let cancel = Cancel::new();
            let item = shared(cancel.clone());
            let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
            let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
            let initial = timed
                .initial(&item.ctx())
                .expect("the fixture initial domain constructs")
                .remove(0);
            let mut builder = configured(
                &system,
                timed,
                claim,
                &scenario.exact_limits(),
                item,
                Some(false),
                scenario.operations(),
            )
            .unwrap();
            let local = builder
                .local(initial.discrete())
                .unwrap_or_else(|_| panic!("native local before stop"));
            let clocks = builder
                .digital(initial.clocks())
                .unwrap_or_else(|_| panic!("native clocks before stop"));
            let offered = builder
                .potential_enabled(&local, initial.discrete(), &clocks)
                .unwrap_or_else(|_| panic!("native offered choices before stop"));
            let c = choice(&offered, "Call/c");
            // PORT-JUDGEMENT: case 0 spent a 17-byte prefix against a 17-byte bound.
            // The storage is now the item's builder budget, so case 0 leases every
            // free byte and the collector's first reservation stops.
            let exhausted = (case == 0).then(|| {
                let storage = item.storage();
                storage
                    .reserve(storage.bound() - storage.live())
                    .expect("the free bytes reserve")
            });
            if case == 2 {
                cancel.cancel(CancelCause::Deadline);
                cancel.cancel(CancelCause::Requested);
            }
            let admission = scenario.operations().admission(item);
            builder.owner = ItemOwner::Funded(Rc::new(RefCell::new(admission)));
            builder.working_bytes = None;
            let result = if potential {
                builder.potential_enabled(&local, initial.discrete(), &clocks)
            } else {
                builder.enabled(&local, initial.discrete(), &clocks)
            };
            match (case, result) {
                (0, Err(Halt::Refusal(ProductRefusal::Stopped(stopped))))
                    if stop_cause(&stopped) == Some(StopCause::StorageLimit) => {}
                (2, Err(Halt::Refusal(ProductRefusal::Stopped(stopped))))
                    if stop_cause(&stopped) == Some(StopCause::Deadline) => {}
                _ => panic!("the collector retains its original first stop"),
            }
            if case == 2 {
                assert!(matches!(
                    builder.validate_current_posts(initial.discrete(), c),
                    Err(Halt::Refusal(ProductRefusal::Stopped(stopped)))
                        if stop_cause(&stopped) == Some(StopCause::Deadline)
                ));
            }
            drop(builder);
            // PORT-JUDGEMENT: `assert_eq!(storage, 17)` asserted a cumulative counter
            // that leases no longer have; the typed first stop is asserted above.
            drop(exhausted);
        }
    }
}
pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "potential_enabled_retains_later_mixed_draws_until_positive_selection" => {
            potential_enabled_retains_later_mixed_draws_until_positive_selection(scenario)
        }
        "potential_enabled_zero_suppressed_or_unselected_mixed_identity_can_be_disabled" => {
            potential_enabled_zero_suppressed_or_unselected_mixed_identity_can_be_disabled(scenario)
        }
        "potential_enabled_preserves_two_native_posts_and_selected_workload_refuses_them" => {
            potential_enabled_preserves_two_native_posts_and_selected_workload_refuses_them(
                scenario,
            )
        }
        "potential_enabled_and_selected_validation_preserve_original_stop_prefixes" => {
            potential_enabled_and_selected_validation_preserve_original_stop_prefixes(scenario)
        }
        _ => return false,
    }
    true
}
