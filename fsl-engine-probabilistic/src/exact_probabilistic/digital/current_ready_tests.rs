// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private current-ready assertions under the original native scenario setup.

use super::*;
use crate::exact_probabilistic::item::fixture::shared;
use crate::exact_probabilistic::private_scenarios::Scenario;
use filament_exact::CancelCause;
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

fn fraction(numerator: u64, denominator: u64) -> Q {
    shared(Cancel::new())
        .small(
            i64::try_from(numerator).expect("a small numerator"),
            i64::try_from(denominator).expect("a small denominator"),
        )
        .expect("a small rational fits the test bounds")
}

fn identity<'a>(enabled: &'a [Enabled<'_>], operation: &str) -> &'a Sid {
    &enabled
        .iter()
        .find(|choice| choice.identity.operation.contains(operation))
        .expect("the native operation is enabled")
        .identity
}

fn post<'a>(enabled: &'a [Enabled<'_>], selected: &Sid) -> &'a EnabledPost {
    let choice = enabled
        .iter()
        .find(|choice| choice.identity == *selected)
        .expect("the selected native identity is enabled");
    assert_eq!(choice.draws.len(), 1);
    assert_eq!(choice.draws[0].posts.len(), 1);
    &choice.draws[0].posts[0]
}

#[trace("FR-204-AC-20", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
fn current_ready_zero_and_unit_keep_two_original_a_denominators_after_a_native_post<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for admitted in [false, true] {
        let (request, claim, _) = scenario.fixture(usize::from(admitted));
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
            .unwrap_or_else(|_| panic!("native local"));
        let enabled = builder
            .enabled(&local, initial.discrete(), &vec![0; builder.caps.len()])
            .unwrap_or_else(|_| panic!("native Ready choices"));
        let original: Vec<_> = enabled
            .iter()
            .map(|choice| choice.identity.clone())
            .collect();
        let a: Vec<_> = original
            .iter()
            .filter(|id| id.operation.contains("Call/a"))
            .cloned()
            .collect();
        assert_eq!(a.len(), 2, "two native scheduled parameter identities");
        let b = identity(&enabled, "Call/b").clone();
        assert!(original
            .iter()
            .any(|id| id.operation.contains("Call/later")));
        let due = vec![a[0].clone(), a[1].clone(), b.clone()];
        let after_a = post(&enabled, &a[0]);
        let local_after_a = builder
            .local(&after_a.model)
            .unwrap_or_else(|_| panic!("native A post local"));
        let after = builder
            .enabled(&local_after_a, &after_a.model, &after_a.clocks)
            .unwrap_or_else(|_| panic!("native A post choices"));
        assert!(after.iter().any(|choice| choice.identity == a[1]));
        let remaining = vec![a[1].clone(), b];
        let retained_before = item.storage().live();
        if admitted {
            let admission = scenario.operations().admission(item);
            builder.owner = ItemOwner::Funded(Rc::new(RefCell::new(admission)));
            builder.working_bytes = None;
        }
        for name in ["Zero", "Unit"] {
            let workload = system.input().probabilistic.workload(name).unwrap();
            assert_eq!(
                builder
                    .current_ready_probabilities(workload, &original, &due, &enabled)
                    .unwrap_or_else(|_| panic!("initial native shares")),
                vec![fraction(1, 4), fraction(1, 4), fraction(1, 2)]
            );
            assert_eq!(builder.current_ready_probabilities(workload, &original, &remaining, &after)
                .unwrap_or_else(|_| panic!("remaining native shares")),
                vec![fraction(1,3), fraction(2,3)],
                "remaining counts would incorrectly give halves; outside-due weight7 contributes nothing");
        }
        // PORT-JUDGEMENT: `storage > 23` read the cumulative prefix; the admitted
        // view now holds its leases on the item, so the item's live bytes grow.
        if admitted {
            assert!(item.storage().live() > retained_before);
        }
        drop(builder);
    }
}

#[trace("FR-204-AC-20", "FSpec-FR-725-AC-20")]
fn current_ready_positive_exhaustion_and_native_disable_reenable_preserve_due_order<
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
        .unwrap_or_else(|_| panic!("native local"));
    let enabled = builder
        .enabled(&local, initial.discrete(), &vec![0; builder.caps.len()])
        .unwrap_or_else(|_| panic!("native Ready choices"));
    let original: Vec<_> = enabled
        .iter()
        .map(|choice| choice.identity.clone())
        .collect();
    let a: Vec<_> = original
        .iter()
        .filter(|id| id.operation.contains("Call/a"))
        .cloned()
        .collect();
    assert_eq!(a.len(), 2);
    let b = identity(&enabled, "Call/b").clone();
    let resume = identity(&enabled, "Call/resume").clone();
    let due = vec![a[0].clone(), a[1].clone(), b.clone(), resume.clone()];
    let workload = system.input().probabilistic.workload("Mixed").unwrap();
    assert_eq!(
        builder
            .current_ready_probabilities(workload, &original, &due, &enabled)
            .unwrap_or_else(|_| panic!("positive B suppresses the zeros")),
        vec![
            fraction(0, 1),
            fraction(0, 1),
            fraction(1, 1),
            fraction(0, 1)
        ]
    );
    let after_b = post(&enabled, &b);
    let local_b = builder
        .local(&after_b.model)
        .unwrap_or_else(|_| panic!("native B post local"));
    let disabled = builder
        .enabled(&local_b, &after_b.model, &after_b.clocks)
        .unwrap_or_else(|_| panic!("native B post choices"));
    assert!(!disabled.iter().any(|choice| a.contains(&choice.identity)));
    let rest = vec![a[0].clone(), a[1].clone(), resume.clone()];
    assert_eq!(
        builder
            .current_ready_probabilities(workload, &original, &rest, &disabled)
            .unwrap_or_else(|_| panic!("disabled due gets no fallback mass")),
        vec![fraction(0, 1), fraction(0, 1), fraction(1, 1)]
    );
    assert_eq!(
        builder
            .current_ready_probabilities(workload, &original, &a, &disabled)
            .unwrap_or_else(|_| panic!("all disabled due")),
        vec![fraction(0, 1), fraction(0, 1)]
    );
    let after_resume = post(&disabled, &resume);
    let local_resume = builder
        .local(&after_resume.model)
        .unwrap_or_else(|_| panic!("native resume post local"));
    let reenabled = builder
        .enabled(&local_resume, &after_resume.model, &after_resume.clocks)
        .unwrap_or_else(|_| panic!("native resume post choices"));
    assert!(a
        .iter()
        .all(|id| reenabled.iter().any(|choice| choice.identity == *id)));
    assert_eq!(
        builder
            .current_ready_probabilities(workload, &original, &a, &reenabled)
            .unwrap_or_else(|_| panic!("positive due exhausted; zero due resumes")),
        vec![fraction(1, 2), fraction(1, 2)]
    );
    assert_eq!(
        builder
            .current_ready_probabilities(workload, &original, &a[1..], &reenabled)
            .unwrap_or_else(|_| panic!("one remaining zero identity")),
        vec![fraction(1, 1)]
    );
}

#[trace("FR-204-AC-20")]
fn current_ready_rejects_enabled_foreign_parameter_identity_of_the_same_operation<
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
        .unwrap_or_else(|_| panic!("native local"));
    let enabled = builder
        .enabled(&local, initial.discrete(), &vec![0; builder.caps.len()])
        .unwrap_or_else(|_| panic!("native Ready choices"));
    let a: Vec<_> = enabled
        .iter()
        .filter(|choice| choice.identity.operation.contains("Call/a"))
        .map(|choice| choice.identity.clone())
        .collect();
    assert_eq!(a.len(), 2);
    assert_ne!(
        a[0], a[1],
        "native full identities differ while the operation is the same"
    );
    let workload = system.input().probabilistic.workload("Unit").unwrap();
    assert!(matches!(
        builder.current_ready_probabilities(workload, &a[..1], &a[1..], &enabled),
        Err(Halt::Refusal(ProductRefusal::Internal(_)))
    ));
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
fn current_ready_preserves_original_storage_work_and_first_cancel_prefixes<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for case in 0..2 {
        let (request, claim, _) = scenario.fixture(case);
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
            .unwrap_or_else(|_| panic!("native local"));
        let enabled = builder
            .enabled(&local, initial.discrete(), &vec![0; builder.caps.len()])
            .unwrap_or_else(|_| panic!("native Ready choices"));
        let original: Vec<_> = enabled
            .iter()
            .map(|choice| choice.identity.clone())
            .collect();
        let due = vec![identity(&enabled, "Call/b").clone()];
        let workload = system.input().probabilistic.workload("Unit").unwrap();
        // PORT-JUDGEMENT: case 0 spent a 19-byte prefix against a 19-byte bound.
        // The storage is now the item's builder budget, so case 0 leases every
        // free byte and the first reservation of the probability vector stops.
        let exhausted = (case == 0).then(|| {
            let storage = item.storage();
            storage
                .reserve(storage.bound() - storage.live())
                .expect("the free bytes reserve")
        });
        if case == 1 {
            cancel.cancel(CancelCause::Deadline);
            cancel.cancel(CancelCause::Requested);
        }
        let admission = scenario.operations().admission(item);
        builder.owner = ItemOwner::Funded(Rc::new(RefCell::new(admission)));
        builder.working_bytes = None;
        let refusal = builder
            .current_ready_probabilities(workload, &original, &due, &enabled)
            .expect_err("the original prefix stops before a probability vector is returned");
        match (case, refusal) {
            (0, Halt::Refusal(ProductRefusal::Stopped(stopped)))
                if stop_cause(&stopped) == Some(StopCause::StorageLimit) => {}
            (1, Halt::Refusal(ProductRefusal::Stopped(stopped)))
                if stop_cause(&stopped) == Some(StopCause::Deadline) => {}
            _ => panic!("the native first cause survives"),
        }
        drop(builder);
        // PORT-JUDGEMENT: `assert_eq!(storage, 19)` asserted a cumulative counter
        // that leases no longer have; the typed first stop is asserted above.
        drop(exhausted);
    }
}
pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "current_ready_zero_and_unit_keep_two_original_a_denominators_after_a_native_post" => {
            current_ready_zero_and_unit_keep_two_original_a_denominators_after_a_native_post(
                scenario,
            )
        }
        "current_ready_positive_exhaustion_and_native_disable_reenable_preserve_due_order" => {
            current_ready_positive_exhaustion_and_native_disable_reenable_preserve_due_order(
                scenario,
            )
        }
        "current_ready_rejects_enabled_foreign_parameter_identity_of_the_same_operation" => {
            current_ready_rejects_enabled_foreign_parameter_identity_of_the_same_operation(scenario)
        }
        "current_ready_preserves_original_storage_work_and_first_cancel_prefixes" => {
            current_ready_preserves_original_storage_work_and_first_cancel_prefixes(scenario)
        }
        _ => return false,
    }
    true
}
