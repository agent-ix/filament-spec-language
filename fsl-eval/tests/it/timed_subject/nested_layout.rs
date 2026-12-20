// SPDX-License-Identifier: AGPL-3.0-or-later
//! Nested record snapshots retain the full path of each clock across rank changes.

use super::*;
use filament_exact::Cancel;
use std::num::NonZeroU64;

/// One clock per Timer and no other clocks. Open paths have two unbounded
/// axes. The bounded control grants the rows so work may reset its argument.
pub(super) fn rows(counts: &[usize], bounded: bool) -> World {
    snapshot(counts, bounded, bounded)
}

pub(super) fn document(bounded: bool) -> Vec<u8> {
    let mut model: Json = serde_json::from_slice(&holders_document()).expect("holder document");
    let types = model["types"].as_array_mut().expect("model types");
    let call = &mut types[1];
    let fields = call["fields"].as_array_mut().expect("fields");
    fields.retain(|f| f["name"] != "x" && f["name"] != "t");
    let hs = fields.iter_mut().find(|f| f["name"] == "hs").expect("hs");
    hs["multiplicity"] = shape(bounded.then_some(2), true, false);
    for op in call["operations"].as_array_mut().expect("operations") {
        op["frame"]["modifies"] = json!([]);
        op["frame"]["creates"] = json!([]);
    }
    let timer = types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Timer"))
        .expect("Timer");
    timer["fields"]
        .as_array_mut()
        .expect("fields")
        .retain(|f| f["name"] != "y");
    let holder = types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Holder"))
        .expect("Holder");
    holder["fields"][0]["multiplicity"] = shape(bounded.then_some(1), true, false);
    serde_json::to_vec(&model).expect("model")
}

pub(super) fn fields(counts: &[usize]) -> Json {
    let rows: Vec<_> = counts.iter().map(|count| {
        let timer = json!({"record":{"type":ident("Timer"),"fields":{"n":{"integer":"1"}}}});
        json!({"record":{"type":ident("Holder"),"fields":{"ts":{"sequence":vec![timer; *count]}}}})
    }).collect();
    json!({"hs":{"sequence":rows}})
}

fn snapshot(counts: &[usize], bounded: bool, grants_rows: bool) -> World {
    let frame: &[&str] = if grants_rows { &["hs"] } else { &[] };
    let model = with_work_operation(document(bounded), &[("age", CLOCK)], frame, &[], None);
    let reset = if grants_rows {
        "post ResetAge using v on M::Call::work { age = 0 ms }"
    } else {
        ""
    };
    world_holding(
        model,
        "",
        &only(
            &["work"],
            &format!("pre Old using v on M::Call::work {{ age >= 5 ms }}\n{reset}\n"),
        ),
        fields(counts),
    )
}

fn slots(name: &str) -> Vec<String> {
    let value: Json = serde_json::from_str(name).expect("clock argument");
    value["path"]
        .as_array()
        .expect("clock path")
        .iter()
        .filter(|entry| entry["type"] == "slot")
        .map(|entry| entry["index"].as_str().expect("selector index").to_owned())
        .collect()
}

fn names(timed: &TimedSystem<'_, '_>, state: &TimedState) -> Vec<Option<String>> {
    timed
        .resolved_clock_place_identities_with_budget(
            state.discrete(),
            Default::default(),
            &mut paid_initial::Budget::admitting(),
            &Cancel::new(),
        )
        .expect("funded identities")
        .into_iter()
        .map(|name| name.map(|bytes| String::from_utf8(bytes).expect("clock name")))
        .collect()
}

#[test]
#[trace("FR-230-AC-78")]
fn even_an_empty_snapshot_funds_physical_banks_before_expansion() {
    use filament_exact::{CancelCause, LimitKind};
    use fsl_eval::simulation::model::TimedSubjectRefusal;
    use fsl_eval::simulation::ExpansionLimit;

    let world = rows(&[], false);
    for (count, limits, expected) in [
        (
            1_u64 << 40,
            ScalarLimits {
                work_units: 65_536,
                ..METER
            },
            LimitKind::WorkUnits,
        ),
        (
            65_536,
            ScalarLimits {
                result_units: 65_536,
                ..METER
            },
            LimitKind::ResultUnits,
        ),
    ] {
        let held = system_metered(&world, &["c"], 1_000_000, limits);
        let result =
            TimedSystem::with_max_clocks(&held, "M", NonZeroU64::new(count).expect("bank"), &crate::ctx());
        assert!(
            matches!(result, Err(TimedSubjectRefusal::Construction(stop))
            if stop.limit == Some(ExpansionLimit::EvaluationMeter(expected))
                && stop.allocation_requested.is_none())
        );
    }
    let held = system(&world);
    // Trip after the bulk charge and vector reservation, during rank copies.
    let token = std::sync::Arc::new(std::sync::OnceLock::<Cancel>::new());
    let observer = std::sync::Arc::downgrade(&token);
    let polls = std::sync::atomic::AtomicUsize::new(0);
    let cancel = Cancel::observing(move || {
        if polls.fetch_add(1, std::sync::atomic::Ordering::Relaxed) == 64 {
            observer
                .upgrade()
                .expect("owner")
                .get()
                .expect("signal")
                .cancel(CancelCause::Deadline);
        }
    });
    assert!(token.set(cancel.clone()).is_ok());
    held.cancel_plan_with(&cancel);
    assert!(matches!(
        TimedSystem::new(&held, "M", &crate::ctx()),
        Err(TimedSubjectRefusal::Cancelled(CancelCause::Deadline))
    ));
}

#[test]
#[trace("FR-230-AC-78")]
fn sparse_snapshot_guards_and_arguments_use_original_paths() {
    let world = rows(&[0, 0, 1], false);
    let held = system(&world);
    let timed = TimedSystem::with_max_clocks(&held, "M", NonZeroU64::MIN, &crate::ctx()).expect("subject");
    let initial = timed.initial().expect("snapshot").remove(0);
    assert_eq!(timed.live_clocks(initial.discrete()), 1);
    assert_eq!(timed.places().len(), 1);
    assert!(timed.carries_clocks());
    assert!(timed.clock_place_identity(0).is_none());
    let name = names(&timed, &initial).remove(0).expect("live clock");
    assert_eq!(slots(&name), ["2", "0"]);
    assert!(timed.steps(&initial).expect("initial guard").is_empty());
    let aged = TimedState::new(
        initial.discrete().clone(),
        ClockValuation::new(vec![exact(5, 1)]),
    );
    let steps = timed.steps(&aged).expect("aged guard");
    let [(step, next)] = steps.as_slice() else {
        panic!("one enabled clock argument")
    };
    assert_eq!(step.transition().arguments(), &[name]);
    assert_eq!(next.clocks(), aged.clocks());
    assert_ne!(
        timed.state_key(&initial).expect("zero"),
        timed.state_key(&aged).expect("aged")
    );
}

#[test]
#[trace("FR-230-AC-78")]
fn a_late_bag_clock_keeps_its_age_only_after_funded_matching() {
    use filament_exact::{CancelCause, ReservationDenied};
    use fsl_eval::simulation::model::ModelKeyError;

    const ROWS: usize = 37;
    // The used bitmap is the only ROWS-wide charge immediately followed
    // by ROWS bytes of storage. Observe its prefix in the public expansion.
    #[derive(Default)]
    struct Budget {
        last_work: u64,
        matching: bool,
        match_work: u64,
        max_work: Option<u64>,
        bitmap_bound: Option<usize>,
        interrupt: Option<Cancel>,
    }
    impl filament_exact::Reservation for Budget {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            if bytes == ROWS && self.last_work == ROWS as u64 {
                self.matching = true;
                if self.bitmap_bound.is_some_and(|bound| bytes > bound) {
                    return Err(ReservationDenied);
                }
            }
            Ok(())
        }
    }
    impl filament_exact::IntegerDecimalBudget for Budget {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.last_work = units;
            if self.matching {
                let next = self.match_work + units;
                if self.max_work.is_some_and(|bound| next > bound) {
                    return Err(ReservationDenied);
                }
                self.match_work = next;
                if next > 2 {
                    if let Some(signal) = self.interrupt.take() {
                        signal.cancel(CancelCause::Deadline);
                    }
                }
            }
            Ok(())
        }
    }
    impl ModelKeyBudget for Budget {
        fn integer(&mut self, _: &Integer) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }

    let mut doc: Json = serde_json::from_slice(&document(false)).expect("document");
    let hs = doc["types"][1]["fields"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|field| field["name"] == "hs")
        .unwrap();
    hs["multiplicity"] = shape(None, false, false);
    let mut counts = [0; ROWS];
    counts[ROWS - 1] = 1;
    let world = world_holding(
        with_work_operation(
            serde_json::to_vec(&doc).unwrap(),
            &[("age", CLOCK)],
            &[],
            &[],
            None,
        ),
        "",
        &only(
            &["work"],
            "pre Old using v on M::Call::work { age >= 5 ms }",
        ),
        json!({"hs":{"bag": fields(&counts)["hs"]["sequence"]}}),
    );
    let held = system(&world);
    let timed = TimedSystem::with_max_clocks(&held, "M", NonZeroU64::MIN, &crate::ctx()).expect("one clock");
    let initial = timed.initial().expect("snapshot").remove(0);
    let aged = TimedState::new(
        initial.discrete().clone(),
        ClockValuation::new(vec![exact(7, 1)]),
    );
    assert_eq!(
        slots(&names(&timed, &aged).remove(0).expect("clock")),
        ["36", "0"]
    );
    let expand = |budget: &mut Budget, cancel: &Cancel| {
        timed.steps_with_budget_and_findings(&aged, Default::default(), budget, cancel)
    };
    let cancel = Cancel::new();
    let mut full = Budget::default();
    let (Ok(Some(steps)), None) = expand(&mut full, &cancel).expect("admission") else {
        panic!("complete steps")
    };
    assert!(full.match_work >= (ROWS * (ROWS + 1) / 2) as u64);
    let [(_, next)] = steps.as_slice() else {
        panic!("one step")
    };
    assert_eq!(next.clocks(), aged.clocks());

    let mut short = Budget {
        bitmap_bound: Some(ROWS - 1),
        ..Budget::default()
    };
    assert!(matches!(
        expand(&mut short, &cancel),
        Err(ModelKeyError::Denied)
    ));
    assert!(short.matching && short.match_work == 0);
    // After the first output row visit, the first candidate costs one more unit.
    let mut probe = Budget {
        max_work: Some(1),
        ..Budget::default()
    };
    assert!(matches!(
        expand(&mut probe, &cancel),
        Err(ModelKeyError::Denied)
    ));
    assert_eq!(probe.match_work, 1);
    let mut interrupted = Budget {
        interrupt: Some(cancel.clone()),
        ..Budget::default()
    };
    assert!(matches!(
        expand(&mut interrupted, &cancel),
        Err(ModelKeyError::Cancelled(CancelCause::Deadline))
    ));
    assert!(interrupted.match_work > 2 && interrupted.match_work < full.match_work);
}

#[test]
#[trace("FR-230-AC-78")]
fn a_rank_shift_preserves_the_original_tuple_and_new_slots_start_at_zero() {
    let world = rows(&[1, 1], false);
    let held = system(&world);
    let timed = TimedSystem::with_max_clocks(&held, "M", NonZeroU64::new(2).expect("limit"), &crate::ctx())
        .expect("subject");
    let initial = timed.initial().expect("snapshot").remove(0);
    let aged = TimedState::new(
        initial.discrete().clone(),
        ClockValuation::new(vec![exact(3, 1), exact(7, 1)]),
    );
    let steps = timed.steps(&aged).expect("only second age passes");
    let [(step, _)] = steps.as_slice() else {
        panic!("one enabled argument")
    };
    let transition = step.transition();
    assert_eq!(slots(&transition.arguments()[0]), ["1", "0"]);
    let invocation = ModelTransition::new(
        transition.operation().to_owned(),
        transition.receiver().map(str::to_owned),
        vec![],
        filament_canonical::Limits::new(1 << 20),
    )
    .expect("native invocation");
    // Exercise just the candidate timing relation over supplied snapshots.
    // The unbounded field remains outside the frame for domain expansion.
    for (counts, expected_age, path) in [
        (vec![0, 1], 7, ["1", "0"]),
        (vec![1], 3, ["0", "0"]),
        (vec![0, 0, 1], 0, ["2", "0"]),
    ] {
        let target = rows(&counts, false);
        let target_system = system(&target);
        let target_timed =
            TimedSystem::with_max_clocks(&target_system, "M", NonZeroU64::new(2).expect("limit"), &crate::ctx())
                .expect("target");
        let post = target_timed.initial().expect("post snapshot").remove(0);
        let moved = timed
            .steps_for_candidate(&aged, &invocation, step.receiver(), &[], post.discrete())
            .expect("candidate");
        let [(candidate, next)] = moved.as_slice() else {
            panic!("one enabled argument")
        };
        assert_eq!(candidate.transition(), transition);
        assert_eq!(next.clocks().values()[0], exact(expected_age, 1));
        let identities = names(&timed, next);
        assert_eq!(slots(identities[0].as_deref().expect("active rank")), path);
        assert!(identities[1].is_none());
        assert_eq!(
            timed
                .live_mask(next.discrete(), &mut Meter::new(METER), &Cancel::new())
                .expect("mask"),
            [true, false]
        );
    }
}

#[test]
#[trace("FR-230-AC-78")]
fn bounded_nested_reset_changes_only_the_enabled_clock_argument() {
    let world = rows(&[1, 1], true);
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("subject");
    assert!(!timed.has_nested_banks());
    let initial = timed.initial().expect("snapshot").remove(0);
    let aged = TimedState::new(
        initial.discrete().clone(),
        ClockValuation::new(vec![exact(3, 1), exact(7, 1)]),
    );
    let steps = timed.steps(&aged).expect("bounded expansion");
    let (step, next) = steps
        .iter()
        .find(|(_, next)| timed.live_clocks(next.discrete()) == 2)
        .expect("both clocks retained");
    assert_eq!(slots(&step.transition().arguments()[0]), ["1", "0"]);
    assert_eq!(next.clocks().values(), [exact(3, 1), exact(0, 1)]);
}

#[trace("FR-230-AC-78", "FR-120-AC-26")]
#[test]
fn a_live_clock_limit_does_not_bound_a_granted_nested_data_field() {
    let world = snapshot(&[1], false, true);
    let held = system(&world);
    assert!(matches!(
        TimedSystem::with_max_clocks(&held, "M", NonZeroU64::MIN, &crate::ctx()),
        Err(
            fsl_eval::simulation::model::TimedSubjectRefusal::NotSimulated(
                NotSimulated::RequiresBound(_)
            )
        )
    ));
}
