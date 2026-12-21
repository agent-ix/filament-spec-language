// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-186-AC-7: the admitted bounded timed Eventually form.

use super::*;
use fsl_analyze::exact_probabilistic::{
    build_product, decide_bounded_event, DeadlineKind, DeadlinePhase, FhResult, MonitorState,
    ProbBuild,
};

pub(super) fn fixture_item<'a>(
    root: &'a crate::route::TestRoot,
    limits: &ExactProbLimits,
) -> ItemExec<'a> {
    ItemExec::new(root.exec(), limits.max_state_edge_visits)
}

/// FR-204-AC-14: a false initial observation refutes bounded Always with an
/// empty, unit-mass witness whose initial key is the product's initial key.
#[trace("FR-204-AC-14")]
#[test]
fn an_initial_always_violation_has_an_empty_replayed_witness() {
    let claims = "\
        probabilistic InitialFalse using ev on M over (c: M::Call) under every scheduler on origin { probability >= 0.99 [ always[0 ms, 4 ms] holds(c.late) ] }\n";
    let world = retx(GUARD, true, "", claims);
    let record = settle(&world, "InitialFalse");
    assert!(is_refuted(&record), "{record:#?}");

    let reproduced = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the checker reproduces the refutation");
    let evidence = reproduced.evidence();
    let root = crate::route::TestRoot::new();
    let limits = ExactProbLimits::default();
    let mut item = fixture_item(&root, &limits);
    let product = match fsl_analyze::exact_probabilistic::build_product(
        request(&world, "InitialFalse"),
        &mut item,
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ) {
        Ok(fsl_analyze::exact_probabilistic::ProbBuild::Built(product)) => product,
        other => panic!("the bounded claim has a complete product: {other:?}"),
    };
    let (_, _, initial_id) = product.initial[0];
    let expected_initial_key = product.states[initial_id.index()]
        .certificate_state
        .as_ref()
        .expect("the timed product initial state has a certificate key");

    assert_eq!(&evidence.initial_key, expected_initial_key, "{evidence:#?}");
    assert_eq!(evidence.paths.len(), 1, "{evidence:#?}");
    assert!(evidence.paths[0].steps.is_empty(), "{evidence:#?}");
    assert_eq!(
        reproduced.mass().expect("replayed path-set mass"),
        &ratio(1, 1),
        "{evidence:#?}"
    );
}

#[trace("FR-186-AC-7")]
#[test]
fn timed_eventually_with_closed_horizon_settles_at_ninety_nine_percent() {
    let claims = "\
        probabilistic Eventually using ev on M over (c: M::Call) under every scheduler on origin { probability >= 0.99 [ eventually[0 ms, 4 ms] holds(c.late) ] }\n";
    let delay_two_ms = "delay M::Call::send ~ discrete { 2 ms: 1 };\n";
    let world = retx(GUARD, true, delay_two_ms, claims);
    let record = settle(&world, "Eventually");
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("timed bounded claim has a terminal: {record:#?}"));
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, .. },
        certification: fsl_replay::Certification::Certified,
    } = terminal.value()
    else {
        panic!("timed bounded claim settles with a checked proof: {record:#?}");
    };
    assert_eq!(value.value(), &ratio(99, 100));

    let document = document(&record);
    let terminal_timeout = document["values"]
        .as_array()
        .expect("certificate values")
        .iter()
        .any(|row| {
            let encoded = row["state"].as_str().expect("encoded ProductKey");
            let bytes = URL_SAFE_NO_PAD.decode(encoded).expect("base64 ProductKey");
            let key: Value = serde_json::from_slice(&bytes).expect("canonical ProductKey");
            let clocks = key[4][1][4].as_array().expect("digital clocks");
            let x = clocks
                .iter()
                .find(|clock| clock[0][1] == "x")
                .expect("clock x");
            x[1] == "2" && key[4][1][5] == json!(["deadline", "4", "5"])
        });
    assert!(
        terminal_timeout,
        "producer's t=5 rejecting state retains x=2 ms"
    );
    assert!(matches!(
        check(&world, "Eventually", &document),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
}

/// A refutation decided by the drawn delay alone: `step` is drawn at
/// 3 ms, past the window.
#[trace("FR-204-AC-21")]
#[test]
fn repro_a_drawn_delay_decides_a_refuted_event() {
    let claim = claim_under(
        "Crossed",
        "under every scheduler",
        ">= 0.99",
        "eventually[0 ms, 2 ms] holds(c.retried)",
    );
    let world = one_step("", "delay M::Call::step ~ discrete { 3 ms: 1 };\n", &claim);
    let record = settle(&world, "Crossed");
    assert!(is_refuted(&record), "{record:#?}");
}

/// Hand value (FSpec FR-416 "Pointwise meaning", FR-204 R1-R3; QSL-3324 B1,
/// re-derived, not product output): the invariant always applies, so no
/// behaviour ends; `step` is drawn at 1 ms after each reset, so the positions
/// are 0 at 0 ms (`late` false) and one `step` at each of 1, 2, 3, … ms
/// (`late` true). At position 0 `always[0, 0]` reads position 0 and fails; at
/// the step at 1 ms (in `[0, 1]`) it reads that step alone and holds. Value 1
/// on the only behaviour.
#[trace("FR-204-AC-21")]
#[test]
fn nested_punctual_always_consumes_the_initial_position() {
    let claims = "\
        probabilistic InitialNested using ev on M over (c: M::Call) under every scheduler on origin { probability >= 0.99 [ eventually[0 ms, 1 ms] always[0 ms, 0 ms] holds(c.late) ] }\n";
    let package_document = timed_world::document(&["x"], &[("step", &["late", "x"])]);
    let body = format!(
        "{}\
         pre Step using v on M::Call::step {{ true }}\n\
         post Stepped using v on M::Call::step {{ self.late = true and self.x = 0 ms }}\n\
         delay M::Call::step ~ discrete {{ 1 ms: 1 }};\n\
         time invariant ClockWindow when {{ true }} {{ self.x <= 4 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world(&package_document, super::PROFILES, &body);
    let record = settle(&world, "InitialNested");
    assert_eq!(proved_value(&record), ratio(1, 1));
    assert!(accepted(&world, "InitialNested", &document(&record)));
}

/// Hand value (FR-416, FR-204 R1-R3; B1 re-derivation): `first` and `second`
/// fire at 0 ms, then phase 2 has no step and the invariant `x <= 0 ms`, a
/// time-lock at 0 ms whose stutters are its one last position (FR-416
/// "Time-locks"). Positions: 0 (`late` false), `first` (true), `second`
/// (false), all at 0 ms. Every `i` in `[0, 1]` has `second` at or after it
/// at 0 ms, so `always[0, 0] late` fails at each: value 0.
#[trace("FR-204-AC-21")]
#[test]
fn nested_punctual_always_rejects_a_true_hop_before_a_false_same_time_hop() {
    let claims = "\
        probabilistic HopNested using ev on M over (c: M::Call) under every scheduler on origin { probability <= 0.01 [ eventually[0 ms, 1 ms] always[0 ms, 0 ms] holds(c.late) ] }\n";
    let package_document = timed_world::document(
        &["x"],
        &[
            ("first", &["phase", "late", "x"]),
            ("second", &["phase", "late", "x"]),
        ],
    );
    let body = format!(
        "{}\
         pre First using v on M::Call::first {{ self.phase = 0 }}\n\
         post FirstDone using v on M::Call::first {{ self.phase = 1 and self.late = true and self.x = 0 ms }}\n\
         pre Second using v on M::Call::second {{ self.phase = 1 }}\n\
         post SecondDone using v on M::Call::second {{ self.phase = 2 and self.late = false and self.x = 0 ms }}\n\
         delay M::Call::first ~ discrete {{ 0 ms: 1 }};\n\
         delay M::Call::second ~ discrete {{ 0 ms: 1 }};\n\
         time invariant ZeroClock when {{ true }} {{ self.x <= 0 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world(&package_document, super::PROFILES, &body);
    let record = settle(&world, "HopNested");
    assert_eq!(proved_value(&record), ratio(0, 1));
    assert!(accepted(&world, "HopNested", &document(&record)));
}

/// A zero-delay cycle with an unchanged false observation has a finite key.
#[trace("FR-186-AC-7")]
#[test]
fn timed_eventually_zero_delay_cycle_has_a_finite_repeated_key() {
    let claims = "\
        probabilistic ZeroCycle using ev on M over (c: M::Call) under every scheduler on origin { probability <= 0.5 [ eventually[0 ms, 4 ms] holds(c.inflight) ] }\n";
    let package_document = timed_world::document(&["x"], &[("toggle", &["retried", "x"])]);
    let body = format!(
        "{}\
         pre Toggle using v on M::Call::toggle {{ self.x <= 1 ms }}\n\
         post Toggled using v on M::Call::toggle {{ self.retried = not pre(self.retried) and self.x = 0 ms }}\n\
         delay M::Call::toggle ~ discrete {{ 0 ms: 1, 1 ms: 1 }};\n\
         time invariant ClockWindow when {{ true }} {{ self.x <= 4 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world(&package_document, super::PROFILES, &body);
    let checked_claim = crate::claims::claim_ref(world.package.checker_record(), "ZeroCycle");
    assert!(matches!(
        &checked_claim.form(),
        filament_checked::model::probabilistic::ProbForm::Probability {
            event: filament_checked::model::probabilistic::Event::Formula {
                timed_horizon: Some(_),
                ..
            },
            ..
        }
    ));
    let mut request = request(&world, "ZeroCycle");
    request.limits.model.limits.max_states = 128;
    let limits = request.limits;
    let root = crate::route::TestRoot::new();
    let mut item = fixture_item(&root, &limits);
    let product = match fsl_analyze::exact_probabilistic::build_product(
        request,
        &mut item,
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ) {
        Ok(fsl_analyze::exact_probabilistic::ProbBuild::Built(product)) => product,
        other => panic!("the zero-delay timed product closes its finite key cycle: {other:?}"),
    };
    // FR-196's deadline monitor, which stays pending while the target is false.
    let pending = Some(MonitorState::Deadline {
        kind: DeadlineKind::Eventually,
        phase: DeadlinePhase::Pending,
    });
    let pending_at_zero = |state: &fsl_analyze::exact_probabilistic::ProbKey| {
        let bytes = state
            .certificate_state
            .as_ref()
            .expect("a timed state has a ProductKey")
            .as_bytes();
        let key: Value = serde_json::from_slice(bytes).expect("canonical ProductKey");
        state.monitor == pending && key[4][1][5] == json!(["deadline", "4", "0"])
    };
    assert!(
        product.states.len() < 128,
        "the product closes below its state bound"
    );
    let zero = ratio(0, 1);
    let one = ratio(1, 1);
    assert!(
        product.edges.iter().any(|edge| *edge.elapsed == zero),
        "the mixed delay law has a literal zero-ms edge"
    );
    assert!(
        product.edges.iter().any(|edge| *edge.elapsed == one),
        "the mixed delay law has a literal one-ms edge"
    );
    let repeated_keys = product
        .ids()
        .zip(&product.states)
        .filter_map(|(id, state)| pending_at_zero(state).then_some(id))
        .collect::<Vec<_>>();
    assert!(
        repeated_keys.len() >= 2,
        "the retry toggle visits distinct states under the same pending monitor at time zero"
    );
    let reaches_zero_time =
        |start: fsl_analyze::exact_probabilistic::ProbStateId,
         target: fsl_analyze::exact_probabilistic::ProbStateId| {
            let mut seen = vec![false; product.states.len()];
            let mut pending = vec![start];
            while let Some(state) = pending.pop() {
                if state == target {
                    return true;
                }
                if seen[state.index()] {
                    continue;
                }
                seen[state.index()] = true;
                pending.extend(
                    product
                        .outgoing(state)
                        .iter()
                        .filter(|edge| *edge.elapsed == zero)
                        .map(|edge| edge.to),
                );
            }
            false
        };
    assert!(
        product.edges.iter().any(|edge| {
            *edge.elapsed == zero
                && pending_at_zero(&product.states[edge.from.index()])
                && pending_at_zero(&product.states[edge.to.index()])
                && reaches_zero_time(edge.to, edge.from)
        }),
        "the zero-delay cycle returns to a repeated canonical product key"
    );

    assert!(
        product.states.iter().all(|state| {
            matches!(
                state.monitor,
                Some(MonitorState::Deadline {
                    kind: DeadlineKind::Eventually,
                    phase: DeadlinePhase::Pending | DeadlinePhase::Reject,
                })
            )
        }),
        "the literal target is false at every observation, so no state accepts"
    );
    let exact = fsl_analyze::exact_probabilistic::decide_bounded_event(
        &product,
        &filament_checked::model::probabilistic::Bound::AtMost(ratio(1, 2)),
        &limits,
        &item,
    )
    .expect("the mixed-delay finite product has an exact bounded value");
    let fsl_analyze::exact_probabilistic::FhResult::Exact { values, .. } = exact else {
        panic!("exact zero-cycle value: {exact:?}");
    };
    assert_eq!(
        *values[product.initial[0].2.index()],
        ratio(0, 1),
        "the false target gives literal bounded Eventually probability zero"
    );
    let record = settle(&world, "ZeroCycle");
    assert_eq!(proved_value(&record), ratio(0, 1));
    assert!(accepted(&world, "ZeroCycle", &document(&record)));
}

#[trace("FR-186-AC-7")]
#[test]
fn forged_always_value_cannot_merge_false_and_true_same_time_reads() {
    let claims = "\
        probabilistic Always using ev on M over (c: M::Call) under every scheduler on origin { probability <= 0.5 [ always[0 ms, 4 ms] holds(c.late) ] }\n";
    let package_document = timed_world::document(&["x"], &[("toggle", &["late", "x"])]);
    let body = format!(
        "{}\
         pre Toggle using v on M::Call::toggle {{ self.x <= 1 ms }}\n\
         post Toggled using v on M::Call::toggle {{ self.late = true and self.x = 0 ms }}\n\
         delay M::Call::toggle ~ discrete {{ 0 ms: 1, 1 ms: 1 }};\n\
         time invariant ClockWindow when {{ true }} {{ self.x <= 4 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world(&package_document, super::PROFILES, &body);
    let record = settle(&world, "Always");
    assert_eq!(proved_value(&record), ratio(0, 1));

    let mut forged = document(&record);
    for row in forged["values"].as_array_mut().expect("certificate values") {
        row["value"] = json!({ "numerator": "1", "denominator": "1" });
    }
    assert!(
        !matches!(
            check(&world, "Always", &forged),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ),
        "replay preserves the initial false Always read despite a same-time true successor"
    );
}

#[trace("FR-204-AC-21")]
#[test]
fn bounded_always_does_not_accept_its_true_initial_observation() {
    let claims = "\
        probabilistic AlwaysAfterChange using ev on M over (c: M::Call) under every scheduler on origin { probability <= 0.01 [ always[0 ms, 4 ms] holds(c.late) ] }\n";
    let package_document = timed_world::document(&["x"], &[("toggle", &["late", "x"])]);
    let body = format!(
        "{}\
         pre Toggle using v on M::Call::toggle {{ self.x <= 1 ms }}\n\
         post Toggled using v on M::Call::toggle {{ self.late = false and self.x = 0 ms }}\n\
         delay M::Call::toggle ~ discrete {{ 1 ms: 1 }};\n\
         time invariant ClockWindow when {{ true }} {{ self.x <= 4 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world_holding(
        &package_document,
        super::PROFILES,
        &body,
        &json!({ "late": { "boolean": true } }),
    );
    let record = settle(&world, "AlwaysAfterChange");
    assert_eq!(proved_value(&record), ratio(0, 1), "{record:#?}");
}

/// Hand value (FR-416, FR-204 R1-R3; B1 re-derivation): `rise` and `fall`
/// fire at 0 ms; phase 2 has no step and a bounded delay, a time-lock with no
/// later position. Positions: 0 (false), `rise` (true), `fall` (false), all
/// at 0 ms, and `fall` follows every one of them at 0 ms, so
/// `always[0, 0] late` fails at each: value 0, and `>= 0.99` is refuted.
#[trace("FR-204-AC-21")]
#[test]
fn nested_always_does_not_use_a_transient_true_atom_as_its_witness() {
    let claims = "\
        probabilistic NestedAfterChange using ev on M over (c: M::Call) under every scheduler on origin { probability <= 0.01 [ eventually[0 ms, 4 ms] always[0 ms, 0 ms] holds(c.late) ] }\n\
        probabilistic NestedRefuted using ev on M over (c: M::Call) under every scheduler on origin { probability >= 0.99 [ eventually[0 ms, 4 ms] always[0 ms, 0 ms] holds(c.late) ] }\n";
    let package_document = timed_world::document(
        &["x"],
        &[
            ("rise", &["phase", "late", "x"]),
            ("fall", &["phase", "late", "x"]),
        ],
    );
    let body = format!(
        "{}\
         pre Rise using v on M::Call::rise {{ self.phase = 0 }}\n\
         post Risen using v on M::Call::rise {{ self.phase = 1 and self.late = true }}\n\
         pre Fall using v on M::Call::fall {{ self.phase = 1 }}\n\
         post Fallen using v on M::Call::fall {{ self.phase = 2 and self.late = false }}\n\
         delay M::Call::rise ~ discrete {{ 0 ms: 1 }};\n\
         delay M::Call::fall ~ discrete {{ 0 ms: 1 }};\n\
         time invariant ClockWindow when {{ true }} {{ self.x <= 4 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world(&package_document, super::PROFILES, &body);
    let record = settle(&world, "NestedAfterChange");
    assert_eq!(proved_value(&record), ratio(0, 1), "{record:#?}");
    assert!(accepted(&world, "NestedAfterChange", &document(&record)));
    let refuted = settle(&world, "NestedRefuted");
    assert!(is_refuted(&refuted), "{refuted:#?}");
}

/// Hand values (FR-416, FR-204 R1-R3; B1 re-derivation). `late` is true
/// initially; `rise` fires at 1 ms and `fall` right after it at 1 ms; phase 2
/// has no step and a bounded delay, a time-lock at 1 ms with no later
/// position (FR-416 "Time-locks", "How claims read a time-lock"). Positions:
/// 0 at 0 ms (true), `rise` at 1 ms (true), `fall` at 1 ms (false).
/// - `always[0, 0] always[1, 1] late` reads position 0 only, whose targets at
///   1 ms include `fall`: value 0. This is the same-time check the test is
///   named for.
/// - `eventually[0, 4] always[1, 1] late`: at `rise` (1 ms, in `[0, 4]`) no
///   position is at 2 ms, so the inner `always` holds vacuously: value 1.
///   QSL-3324 B1 disagrees here with the value 0 this test asserted before:
///   that value does not read the vacuous later positions.
#[trace("FR-204-AC-21")]
#[test]
fn nested_positive_offset_always_checks_all_same_time_target_observations() {
    let claims = "\
        probabilistic NestedPositiveOffset using ev on M over (c: M::Call) under every scheduler on origin { probability <= 0.01 [ always[0 ms, 0 ms] always[1 ms, 1 ms] holds(c.late) ] }\n\
        probabilistic NestedVacuousLater using ev on M over (c: M::Call) under every scheduler on origin { probability >= 0.99 [ eventually[0 ms, 4 ms] always[1 ms, 1 ms] holds(c.late) ] }\n";
    let package_document = timed_world::document(
        &["x"],
        &[
            ("rise", &["phase", "late", "x"]),
            ("fall", &["phase", "late", "x"]),
        ],
    );
    let body = format!(
        "{}\
         pre Rise using v on M::Call::rise {{ self.phase = 0 }}\n\
         post Risen using v on M::Call::rise {{ self.phase = 1 and self.late = true and self.x = 0 ms }}\n\
         pre Fall using v on M::Call::fall {{ self.phase = 1 }}\n\
         post Fallen using v on M::Call::fall {{ self.phase = 2 and self.late = false and self.x = 0 ms }}\n\
         delay M::Call::rise ~ discrete {{ 1 ms: 1 }};\n\
         delay M::Call::fall ~ discrete {{ 0 ms: 1 }};\n\
         time invariant ClockWindow when {{ true }} {{ self.x <= 4 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world_holding(
        &package_document,
        super::PROFILES,
        &body,
        &json!({ "late": { "boolean": true } }),
    );
    for (claim, value) in [
        ("NestedPositiveOffset", ratio(0, 1)),
        ("NestedVacuousLater", ratio(1, 1)),
    ] {
        let record = settle(&world, claim);
        assert_eq!(proved_value(&record), value, "{claim}: {record:#?}");
        assert!(accepted(&world, claim, &document(&record)), "{claim}");
    }
}

/// A dual nested window needs one true observation at each target time: a
/// later false hop at that time does not retract it, and every target time of
/// the outer window is checked.
///
/// Hand values (FR-416, FR-204 R1-R3; B1 re-derivation): positions 0 at 0 ms
/// (false), `rise` at 1 ms (true), `fall` at 1 ms (false), then a time-lock
/// with no later position. `FirstTarget`: only position 0 is at 0 ms, and
/// `rise` is at 1 ms with `late`: value 1. `SecondTarget`: `rise` is in
/// `[0, 1]` and no position is at 2 ms: value 0.
#[trace("FR-204-AC-21")]
#[test]
fn nested_eventually_inside_always_checks_every_target_time() {
    let claims = "\
        probabilistic FirstTarget using ev on M over (c: M::Call) under every scheduler on origin { probability >= 0.99 [ always[0 ms, 0 ms] eventually[1 ms, 1 ms] holds(c.late) ] }\n\
        probabilistic SecondTarget using ev on M over (c: M::Call) under every scheduler on origin { probability <= 0.01 [ always[0 ms, 1 ms] eventually[1 ms, 1 ms] holds(c.late) ] }\n";
    let world = rise_and_fall(1, 0, CLOCK_WINDOW, claims);
    for (claim, value) in [("FirstTarget", ratio(1, 1)), ("SecondTarget", ratio(0, 1))] {
        let record = settle(&world, claim);
        assert_eq!(proved_value(&record), value, "{record:#?}");
        assert!(accepted(&world, claim, &document(&record)));
    }
}

/// At zero offset the last position at a timestamp can witness only itself,
/// so an earlier true hop does not satisfy a dual nested window.
///
/// Hand value (FR-416, FR-204 R1-R3; B1 re-derivation): positions 0, `rise`
/// (true) and `fall` (false), all at 0 ms, then a time-lock whose stutters
/// are `fall` itself. At `fall` the only position at or after it at 0 ms is
/// `fall`: value 0.
#[trace("FR-204-AC-21")]
#[test]
fn nested_zero_offset_eventually_is_decided_by_the_last_same_time_hop() {
    let claims = "\
        probabilistic LastHop using ev on M over (c: M::Call) under every scheduler on origin { probability <= 0.01 [ always[0 ms, 0 ms] eventually[0 ms, 0 ms] holds(c.late) ] }\n";
    let world = rise_and_fall(0, 0, CLOCK_WINDOW, claims);
    let record = settle(&world, "LastHop");
    assert_eq!(proved_value(&record), ratio(0, 1), "{record:#?}");
    assert!(accepted(&world, "LastHop", &document(&record)));
}

/// The time invariant of [`rise_and_fall`]'s same-time fall.
const CLOCK_WINDOW: &str = "time invariant ClockWindow when { true } { self.x <= 4 ms }\n";

/// `late` is false, rises after `rise_ms` and falls again `fall_ms` after
/// that, under the time invariants `invariants`.
fn rise_and_fall(rise_ms: u64, fall_ms: u64, invariants: &str, claims: &str) -> World {
    let package_document = timed_world::document(
        &["x"],
        &[
            ("rise", &["phase", "late", "x"]),
            ("fall", &["phase", "late", "x"]),
        ],
    );
    let body = format!(
        "{}\
         pre Rise using v on M::Call::rise {{ self.phase = 0 }}\n\
         post Risen using v on M::Call::rise {{ self.phase = 1 and self.late = true and self.x = 0 ms }}\n\
         pre Fall using v on M::Call::fall {{ self.phase = 1 }}\n\
         post Fallen using v on M::Call::fall {{ self.phase = 2 and self.late = false and self.x = 0 ms }}\n\
         delay M::Call::rise ~ discrete {{ {rise_ms} ms: 1 }};\n\
         delay M::Call::fall ~ discrete {{ {fall_ms} ms: 1 }};\n\
         {invariants}\
         {claims}",
        timed_world::DENSE,
    );
    timed_world::world(&package_document, super::PROFILES, &body)
}

#[trace("FR-204-AC-21", "FR-204-AC-47", "FR-921-AC-5")]
#[test]
fn until_preserves_a_false_left_observation_before_same_time_right_target() {
    let claims = "\
        probabilistic OrderedUntil using ev on M over (c: M::Call) under every scheduler on origin { probability <= 0.01 [ holds(c.late) until[1 ms, 4 ms] holds(c.inflight) ] }\n";
    let package_document = timed_world::document(
        &["x"],
        &[("drop", &["late", "x"]), ("deliver", &["inflight", "x"])],
    );
    let body = format!(
        "{}\
         pre Drop using v on M::Call::drop {{ self.x <= 1 ms }}\
         post Dropped using v on M::Call::drop {{ self.late = false and self.x = 0 ms }}\
         pre Deliver using v on M::Call::deliver {{ not self.late }}\
         post Delivered using v on M::Call::deliver {{ self.inflight = true }}\
         delay M::Call::drop ~ discrete {{ 1 ms: 1 }};\
         delay M::Call::deliver ~ discrete {{ 0 ms: 1 }};\
         time invariant ClockWindow when {{ true }} {{ self.x <= 4 ms }}\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world_holding(
        &package_document,
        super::PROFILES,
        &body,
        &json!({ "late": { "boolean": true }, "inflight": { "boolean": false } }),
    );
    let record = settle(&world, "OrderedUntil");
    assert_eq!(proved_value(&record), ratio(0, 1), "{record:#?}");
    assert_eq!(
        document(&record)["objective"]["timed"]["route"],
        json!("region")
    );
    assert!(accepted(&world, "OrderedUntil", &document(&record)));
    assert_opposite_window_value_rejected(&world, "OrderedUntil", &record, false);
}

/// Both identities draw 1 ms. Delivering first satisfies until; dropping
/// first falsifies its left operand. Only the minimum tie is weighted, so
/// Deliver's weight 3 against Drop's weight 1 gives probability 3/4.
#[trace("FR-204-AC-29", "FR-204-AC-47", "FR-921-AC-5")]
#[test]
fn a_drawn_window_tie_uses_workload_weights_for_operation_order() {
    let package_document =
        timed_world::document(&["x"], &[("drop", &["late"]), ("deliver", &["inflight"])]);
    let body = format!(
        "{}\
         pre Drop using v on M::Call::drop {{ self.late }}\n\
         post Dropped using v on M::Call::drop {{ self.late = false }}\n\
         pre Deliver using v on M::Call::deliver {{ not self.inflight }}\n\
         post Delivered using v on M::Call::deliver {{ self.inflight = true }}\n\
         delay M::Call::drop ~ discrete {{ 1 ms: 1 }};\n\
         delay M::Call::deliver ~ discrete {{ 1 ms: 1 }};\n\
         time invariant ClockWindow when {{ true }} {{ self.x <= 4 ms }}\n\
         workload Skew on M {{ weight Call::drop = 1; weight Call::deliver = 3; }}\n\
         probabilistic WeightedUntil using ev on M over (c: M::Call) under Skew on origin \
         {{ probability >= 0.75 [ holds(c.late) until[1 ms, 4 ms] holds(c.inflight) ] }}\n",
        timed_world::DENSE,
    );
    let world = timed_world::world_holding(
        &package_document,
        super::PROFILES,
        &body,
        &json!({ "late": { "boolean": true }, "inflight": { "boolean": false } }),
    );
    let record = settle(&world, "WeightedUntil");
    assert_eq!(proved_value(&record), ratio(3, 4), "{record:#?}");
    assert_eq!(
        document(&record)["objective"]["timed"]["route"],
        json!("region")
    );
    assert!(accepted(&world, "WeightedUntil", &document(&record)));
}

#[trace("FR-186-AC-7")]
#[test]
fn timed_eventually_latches_initial_hit_before_immediate_time_lock() {
    let claims = "\
        probabilistic InitialHit using ev on M over (c: M::Call) under every scheduler on origin { probability >= 0.99 [ eventually[0 ms, 4 ms] holds(c.late) ] }\n";
    let package_document = timed_world::document(&["x"], &[("toggle", &["late", "x"])]);
    let body = format!(
        "{}\
         pre Toggle using v on M::Call::toggle {{ false }}\n\
         post Toggled using v on M::Call::toggle {{ self.late = true and self.x = 0 ms }}\n\
         delay M::Call::toggle ~ discrete {{ 1 ms: 1 }};\n\
         time invariant ClockWindow when {{ true }} {{ self.x <= 0 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world_holding(
        &package_document,
        super::PROFILES,
        &body,
        &json!({ "late": { "boolean": true } }),
    );
    let record = settle(&world, "InitialHit");
    assert_eq!(proved_value(&record), ratio(1, 1));
    assert!(accepted(&world, "InitialHit", &document(&record)));
}

#[trace("FR-186-AC-7")]
#[test]
fn timed_eventually_latches_in_window_hit_before_time_lock() {
    let claims = "\
        probabilistic TimedHit using ev on M over (c: M::Call) under every scheduler on origin { probability >= 0.99 [ eventually[0 ms, 4 ms] holds(c.late) ] }\n";
    let package_document = timed_world::document(&["x"], &[("toggle", &["late", "x"])]);
    let body = format!(
        "{}\
         pre Toggle using v on M::Call::toggle {{ not self.late }}\n\
         post Toggled using v on M::Call::toggle {{ self.late = true and self.x = 1 ms }}\n\
         delay M::Call::toggle ~ discrete {{ 1 ms: 1 }};\n\
         time invariant ClockWindow when {{ self.late }} {{ self.x <= 1 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world(&package_document, super::PROFILES, &body);
    let record = settle(&world, "TimedHit");
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("the bounded claim has a terminal: {record:#?}"));
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, .. },
        ..
    } = terminal.value()
    else {
        panic!("the t=1 lock settles with an exact proof: {record:#?}");
    };
    assert_eq!(value.value(), &ratio(1, 1));
    assert!(accepted(&world, "TimedHit", &document(&record)));
}

/// One `step` from phase 0 sets `late`, with the invariant `x <= 3 ms` until
/// it has. `guard` and `delay` fix when it happens.
fn one_step(guard: &str, delay: &str, claims: &str) -> World {
    let package_document = timed_world::document(&["x"], &[("step", &["phase", "late", "x"])]);
    let body = format!(
        "{}\
         pre Step using v on M::Call::step {{ self.phase = 0{guard} }}\n\
         post Stepped using v on M::Call::step {{ self.phase = 1 and self.late = true }}\n\
         {delay}\
         time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
         workload One on M {{ weight Call::step = 1; }}\n\
         {claims}",
        timed_world::DENSE,
    );
    timed_world::world(&package_document, super::PROFILES, &body)
}

fn claim_under(name: &str, scheduler: &str, bound: &str, formula: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) {scheduler} on origin \
         {{ probability {bound} [ {formula} ] }}\n"
    )
}

/// Claims over [`one_step`] whose `step` fires after 2 ms and no later than
/// 3 ms, each with its value. The positions are the initial state at 0 ms,
/// the post-state of `step` and idle observations after it, so none has a
/// time in [1 ms, 2 ms]: an `eventually` or `until` there is false and an
/// `always` there is true, whatever the state holds during the delay.
const EMPTY_WINDOW: [(&str, &str, bool); 4] = [
    (
        "EventuallyNot",
        "eventually[1 ms, 2 ms] holds(not c.late)",
        false,
    ),
    (
        "UntilNot",
        "holds(not c.late) until[1 ms, 2 ms] holds(not c.late)",
        false,
    ),
    ("AlwaysLate", "always[1 ms, 2 ms] holds(c.late)", true),
    ("AlwaysNever", "always[1 ms, 2 ms] holds(c.retried)", true),
];

/// The claims of [`EMPTY_WINDOW`] under `scheduler` over [`one_step`]: for
/// each, a lower bound `Low` and an upper bound `High`.
fn empty_window_world(scheduler: &str, guard: &str, delay: &str) -> World {
    let claims = EMPTY_WINDOW
        .iter()
        .map(|(name, formula, _)| {
            claim_under(&format!("{name}Low"), scheduler, ">= 0.99", formula)
                + &claim_under(&format!("{name}High"), scheduler, "<= 0.01", formula)
        })
        .collect::<String>();
    one_step(guard, delay, &claims)
}

/// The bound each value of [`EMPTY_WINDOW`] meets is proved with that value
/// and an accepted certificate.
fn assert_window_proofs(world: &World) {
    for (name, _, holds) in EMPTY_WINDOW {
        let claim = format!("{name}{}", if holds { "Low" } else { "High" });
        let record = settle(world, &claim);
        assert_eq!(
            proved_value(&record),
            ratio(i64::from(holds), 1),
            "{claim}: {record:#?}"
        );
        assert!(accepted(world, &claim, &document(&record)), "{claim}");
    }
}

/// The bound each value of [`EMPTY_WINDOW`] misses is refuted.
fn assert_window_refutations(world: &World) {
    for (name, _, holds) in EMPTY_WINDOW {
        let claim = format!("{name}{}", if holds { "High" } else { "Low" });
        let record = settle(world, &claim);
        assert!(is_refuted(&record), "{claim}: {record:#?}");
    }
}

/// A delay the scheduler chooses unit by unit passes through 1 ms and 2 ms
/// without a position there.
#[trace("FR-204-AC-21")]
#[test]
fn a_free_delay_instant_is_not_a_predicate_position() {
    for scheduler in ["under every scheduler", "under One"] {
        let world = empty_window_world(scheduler, " and self.x >= 3 ms", "");
        assert_window_proofs(&world);
        assert_window_refutations(&world);
    }
}

/// The free-delay half of the test above under every scheduler.
#[trace("FR-204-AC-21")]
#[test]
fn a_free_delay_instant_is_not_a_predicate_position_under_every_scheduler() {
    let world = empty_window_world("under every scheduler", " and self.x >= 3 ms", "");
    assert_window_proofs(&world);
    assert_window_refutations(&world);
}

/// Raises the `Phase` bound of a wire document to `max`.
fn widen_phase(value: &mut Value, max: &str) {
    match value {
        Value::Object(map) => {
            if map.get("keyword") == Some(&json!("max")) {
                if let Some(operand) = map.get_mut("operands").and_then(|o| o.get_mut("value")) {
                    *operand = json!(max);
                }
            }
            for member in map.values_mut() {
                widen_phase(member, max);
            }
        }
        Value::Array(items) => items.iter_mut().for_each(|item| widen_phase(item, max)),
        _ => {}
    }
}

/// `count` clocks reset one after another by `count` steps, each held to 1 ms
/// by an invariant, under the nested window claim `Win`
/// (`probability <= 0.5`, value 0 as `late` never rises). After the last
/// step the clocks hold `count` distinct fractional parts.
fn clock_chain(count: usize) -> World {
    let names: Vec<String> = (0..count).map(|index| format!("c{index}")).collect();
    let clocks: Vec<&str> = names.iter().map(String::as_str).collect();
    let members: Vec<Vec<&str>> = clocks.iter().map(|clock| vec!["phase", *clock]).collect();
    let operations: Vec<(String, &[&str])> = members
        .iter()
        .enumerate()
        .map(|(index, members)| (format!("s{index}"), members.as_slice()))
        .collect();
    let operations: Vec<(&str, &[&str])> = operations
        .iter()
        .map(|(name, members)| (name.as_str(), *members))
        .collect();
    let mut document: Value =
        serde_json::from_slice(&timed_world::document(&clocks, &operations)).expect("a document");
    widen_phase(&mut document, "12");
    let mut body = String::from(timed_world::DENSE);
    for (index, clock) in clocks.iter().enumerate() {
        body.push_str(&format!(
            "pre P{index} using v on M::Call::s{index} {{ self.phase = {index} }}\n\
             post Q{index} using v on M::Call::s{index} {{ self.phase = {} and self.{clock} = 0 ms }}\n",
            index + 1,
        ));
    }
    let bounds: Vec<String> = clocks
        .iter()
        .map(|clock| format!("self.{clock} <= 1 ms"))
        .collect();
    body.push_str(&format!(
        "time invariant Cap when {{ true }} {{ {} }}\n\
         probabilistic Win using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability <= 0.5 [ eventually[0 ms, 1 ms] always[0 ms, 1 ms] holds(c.late) ] }}\n",
        bounds.join(" and "),
    ));
    timed_world::world(
        &serde_json::to_vec(&document).expect("a document"),
        super::PROFILES,
        &body,
    )
}

/// `Win` of [`clock_chain`] over `count` clocks with `exact_prob.max_clocks`
/// raised to 40.
fn settle_chain(count: usize) -> AnalyzeRecord {
    let world = clock_chain(count);
    let mut item = request(&world, "Win");
    item.limits.max_clocks = 40;
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let analysis_request = item;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    analyze_items(
        &engines,
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
        )],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0)
}

/// FR-922-AC-10: the checker has no clock bound of its own, so with
/// `exact_prob.max_clocks` raised a window claim over more model clocks than
/// the retired grid walk held (ten, each reset at a time of its own, plus the
/// claim's obligation clock) settles `proved`, value 0, and the independent
/// checker accepts the document, as over fewer clocks.
/// Twelve clocks exceed the shared writer's storage charge (QSL-4241).
#[trace("TC-2491", "FR-922-AC-10")]
#[test]
fn a_window_claim_over_many_clocks_settles_with_its_value() {
    for count in [9, 10, 11] {
        let record = settle_chain(count);
        assert_eq!(
            proved_value(&record),
            ratio(0, 1),
            "{count} clocks: {record:#?}"
        );
    }
}

/// A drawn delay of 3 ms passes the window in one race edge, under every
/// scheduler and under a workload.
#[trace("FR-204-AC-21", "FR-204-AC-47", "FR-921-AC-5")]
#[test]
fn a_drawn_delay_instant_is_not_a_predicate_position() {
    let delay = "delay M::Call::step ~ discrete { 3 ms: 1 };\n";
    for scheduler in ["under every scheduler", "under One"] {
        for guard in ["", " and self.x >= 3 ms"] {
            let world = empty_window_world(scheduler, guard, delay);
            for (name, _, holds) in EMPTY_WINDOW {
                let claim = format!("{name}{}", if holds { "Low" } else { "High" });
                let record = settle(&world, &claim);
                assert!(
                    matches!(
                        record.terminal().map(|terminal| terminal.value()),
                        Some(TerminalValue::Proved {
                            basis: ProofBasis::ExactValue { .. },
                            ..
                        })
                    ),
                    "{scheduler}: {guard}: {claim}: {record:#?}"
                );
                assert_eq!(
                    proved_value(&record),
                    ratio(i64::from(holds), 1),
                    "{scheduler}: {guard}: {claim}: {record:#?}"
                );
                assert_eq!(
                    document(&record)["objective"]["timed"]["route"],
                    json!("region")
                );
                assert!(
                    accepted(&world, &claim, &document(&record)),
                    "{scheduler}: {guard}: {claim}"
                );
                assert_opposite_window_value_rejected(&world, &claim, &record, holds);
            }
            assert_window_refutations(&world);
        }
    }
}

fn assert_opposite_window_value_rejected(
    world: &World,
    claim: &str,
    record: &AnalyzeRecord,
    holds: bool,
) {
    let mut forged = document(record);
    for row in forged["values"].as_array_mut().expect("certificate values") {
        row["value"] = json!({ "numerator": if holds { "0" } else { "1" }, "denominator": "1" });
    }
    assert!(
        matches!(
            check(world, claim, &forged),
            Ok(ExactProbabilityCertificateCheck::Rejected(_))
        ),
        "{claim}: the independent checker rejects the opposite value"
    );
}

/// A strict guard takes the region route, where `step` fires after 2 ms.
#[trace("FR-204-AC-21")]
#[test]
fn a_region_delay_instant_is_not_a_predicate_position() {
    let world = empty_window_world("under every scheduler", " and self.x > 2 ms", "");
    assert_window_proofs(&world);
    assert_window_refutations(&world);
}

/// The original free-delay characterization now has a checked exact ratio.
#[trace("FR-204-AC-41", "FR-921-AC-24")]
#[test]
fn a_free_delay_weighted_long_run_fraction_has_a_replayed_exact_refutation() {
    let claims = "\
        probabilistic DelayLongRun using inf on M over (c: M::Call) under every scheduler on origin { long_run_fraction holds(c.phase = 0) weighted by delay <= rational(3, 5) }\n";
    let package_document = timed_world::document(
        &["x"],
        &[("up", &["phase", "x"]), ("down", &["phase", "x"])],
    );
    let body = format!(
        "{}\
         pre Up using v on M::Call::up {{ self.phase = 0 and self.x > 1 ms }}\n\
         post Upped using v on M::Call::up {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Down using v on M::Call::down {{ self.phase = 1 and self.x >= 1 ms }}\n\
         post Downed using v on M::Call::down {{ self.phase = 0 and self.x = 0 ms }}\n\
         time invariant UpTime when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
         time invariant DownTime when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world(&package_document, PROFILES, &body);
    let record = settle(&world, "DelayLongRun");

    assert!(is_refuted(&record), "{record:#?}");
    assert!(record.region_cause.is_none());
    assert_eq!(refuted_ratio_value(&record), ratio(3, 4));
}

/// QSL-3324: a strict guard `x > 2 ms` puts `step` at some `t` in (2, 3] ms,
/// and nothing moves before it, so the positions are 0 (`late` false), `t`
/// and the idle observations after `t` (`late` true). Only position 0 is
/// stamped in [0, 0], and no position is stamped 2 ms, so `eventually[2 ms,
/// 2 ms]` is false there and `always[0 ms, 0 ms] eventually[2 ms, 2 ms]
/// holds(not c.late)` is 0 on every behaviour (FSpec FR-416 "Pointwise
/// meaning"; FR-196: a delay is no predicate position).
///
/// The region route reads it with the FR-196 window monitor, which reads
/// positions only, so the grid tick at 2 ms inside the delay is no position:
/// `>= 0.99` is refuted and `<= 0.01` proved with value 0, both certified.
/// A certificate stating the value 1 (the reading of a position at the 2 ms
/// instant) at every state is rejected by the checker's own window monitor.
#[trace("FR-921-AC-5", "FR-204-AC-21")]
#[trace("FSpec-FR-331-AC-74")]
#[test]
fn a_strict_nested_window_reads_no_position_inside_a_delay() {
    let formula = "always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(not c.late)";
    let claims = claim_under("Low", "under every scheduler", ">= 0.99", formula)
        + &claim_under("High", "under every scheduler", "<= 0.01", formula);
    let world = one_step(" and self.x > 2 ms", "", &claims);
    let low = settle(&world, "Low");
    assert!(is_refuted(&low), "{low:#?}");
    let high = settle(&world, "High");
    assert_eq!(proved_value(&high), ratio(0, 1), "{high:#?}");
    assert!(accepted(&world, "High", &document(&high)));
    for record in [&low, &high] {
        assert_eq!(record.region_cause, None, "{record:#?}");
    }
    let mut forged = document(&high);
    for row in forged["values"].as_array_mut().expect("certificate values") {
        row["value"] = json!({ "numerator": "1", "denominator": "1" });
    }
    assert!(
        !matches!(
            check(&world, "High", &forged),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ),
        "a strict nested window's stated value 1 is not accepted"
    );
}

/// FR-922-AC-9: the public builder reads no admission table and builds the
/// nested window above with FR-196's window monitor, strict or closed. By
/// hand (FSpec FR-416): `step` runs after 2 ms (anywhere in (2, 3] ms under
/// the strict guard, at exactly 3 ms under the closed one), so position 0 is
/// the only position at 0 ms and none is at 2 ms; the minimum is 0, never the
/// 1 a reading at the 2 ms instant inside the delay would give.
#[trace("TC-2491", "FR-922-AC-9")]
#[test]
fn the_public_builder_gives_a_nested_window_its_pointwise_value() {
    let formula = "always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(not c.late)";
    let claims = claim_under("Low", "under every scheduler", ">= 0.99", formula);
    for guard in [" and self.x > 2 ms", " and self.x >= 3 ms"] {
        let world = one_step(guard, "", &claims);
        let limits = ExactProbLimits::default();
        let root = crate::route::TestRoot::new();
        let mut item = fixture_item(&root, &limits);
        let built = build_product(
            request(&world, "Low"),
            &mut item,
            &Cancel::new(),
            crate::prob_world::native_operations::NativeProbabilityOperations,
        );
        let Ok(ProbBuild::Built(product)) = built else {
            panic!("{guard}: {built:?}");
        };
        let decided = decide_bounded_event(
            &product,
            &filament_checked::model::probabilistic::Bound::AtLeast(ratio(99, 100)),
            &limits,
            &item,
        );
        let Ok(FhResult::Exact { values, .. }) = decided else {
            panic!("{guard}: {decided:?}");
        };
        assert_eq!(
            *values[product.initial[0].2.index()],
            ratio(0, 1),
            "{guard}"
        );
    }
}

/// The certificate main emitted for the claim above before the window
/// monitor, value 1 for a true value of 0, which the checker then accepted:
/// grid-walk keys with a nested deadline monitor. The checker reads the claim
/// with its own window monitor on the region route and does not accept it.
#[trace("FR-921-AC-5", "FR-204-AC-21")]
#[test]
fn the_checker_refuses_the_false_nested_window_certificate() {
    let formula = "always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(not c.late)";
    let claims = claim_under("Low", "under every scheduler", ">= 0.99", formula);
    let world = one_step(" and self.x > 2 ms", "", &claims);
    let certificate: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../testdata/timed/false_nested_window_certificate.json"
    ))
    .expect("a JSON document");
    let values = certificate["values"].as_array().expect("the values");
    let one = serde_json::json!({ "denominator": "1", "numerator": "1" });
    assert!(
        !values.is_empty() && values.iter().all(|entry| entry["value"] == one),
        "the false certificate states 1/1: {values:?}"
    );
    let checked = check(&world, "Low", &certificate);
    assert!(
        !matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{checked:?}"
    );
}

/// A step at exactly a window's closed end is a position inside it.
#[trace("FR-204-AC-21")]
#[test]
fn a_step_at_a_closed_window_end_is_read() {
    let claims = claim_under(
        "AtLower",
        "under every scheduler",
        ">= 0.99",
        "eventually[3 ms, 4 ms] holds(c.late)",
    ) + &claim_under(
        "AtUpper",
        "under every scheduler",
        ">= 0.99",
        "eventually[1 ms, 3 ms] holds(c.late)",
    );
    let world = one_step(" and self.x >= 3 ms", "", &claims);
    for claim in ["AtLower", "AtUpper"] {
        let record = settle(&world, claim);
        assert_eq!(proved_value(&record), ratio(1, 1), "{claim}: {record:#?}");
        assert!(accepted(&world, claim, &document(&record)));
    }
}

/// A quiescent state with `late` true has one behaviour per choice of idle
/// observation times: one that observes inside [1 ms, 2 ms] satisfies the
/// event and one that first observes later does not, so the minimum is 0 and
/// the maximum 1, and each bound is refuted.
#[trace("FR-204-AC-21")]
#[test]
fn an_idle_observation_is_a_position_and_the_delay_before_it_is_not() {
    let formula = "eventually[1 ms, 2 ms] holds(c.late)";
    let claims = claim_under("Minimum", "under every scheduler", ">= 0.01", formula)
        + &claim_under("Maximum", "under every scheduler", "<= 0.99", formula);
    let package_document = timed_world::document(&["x"], &[("step", &["late", "x"])]);
    let body = format!(
        "{}\
         pre Step using v on M::Call::step {{ false }}\n\
         post Stepped using v on M::Call::step {{ self.late = false }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world_holding(
        &package_document,
        super::PROFILES,
        &body,
        &json!({ "late": { "boolean": true } }),
    );
    for claim in ["Minimum", "Maximum"] {
        let record = settle(&world, claim);
        assert!(is_refuted(&record), "{claim}: {record:#?}");
    }
}

/// `set` and `clear` tie at 1 ms and fire at that instant in either order, so
/// one of the positions at 1 ms has `late` true whatever follows it: the
/// probability is 1, both in the certificate and in the replayed paths that
/// refute the upper bound.
#[trace("FR-204-AC-21")]
#[test]
fn a_tied_step_does_not_retract_an_event_already_met() {
    let formula = "eventually[0 ms, 1 ms] holds(c.late)";
    let claims = claim_under("Met", "under Both", ">= 0.99", formula)
        + &claim_under("Missed", "under Both", "<= 0.99", formula);
    let package_document =
        timed_world::document(&["x"], &[("set", &["phase", "late"]), ("clear", &["late"])]);
    let body = format!(
        "{}\
         pre CanSet using v on M::Call::set {{ self.phase = 0 }}\n\
         post DidSet using v on M::Call::set {{ self.phase = 1 and self.late = true }}\n\
         pre CanClear using v on M::Call::clear {{ true }}\n\
         post DidClear using v on M::Call::clear {{ self.late = false }}\n\
         delay M::Call::set ~ discrete {{ 1 ms: 1 }};\n\
         delay M::Call::clear ~ discrete {{ 1 ms: 1 }};\n\
         workload Both on M {{ weight Call::set = 1; weight Call::clear = 1; }}\n\
         time invariant ClockWindow when {{ true }} {{ self.x <= 2 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world(&package_document, super::PROFILES, &body);
    let record = settle(&world, "Met");
    assert_eq!(proved_value(&record), ratio(1, 1), "{record:#?}");
    assert!(accepted(&world, "Met", &document(&record)));
    let record = settle(&world, "Missed");
    assert!(is_refuted(&record), "{record:#?}");
}

/// Under a workload a refutation whose paths fire `step` names the choice
/// that lets the workload resolve it, and the independent replay admits it.
#[trace("FR-204-AC-5")]
#[test]
fn a_workload_refutation_through_a_resolution_replays() {
    let claim = claim_under(
        "Hit",
        "under One",
        "<= 0.5",
        "eventually[0 ms, 5 ms] holds(c.late)",
    );
    let world = one_step(" and self.x >= 3 ms", "", &claim);
    let record = settle(&world, "Hit");
    assert!(is_refuted(&record), "{record:#?}");
    let counterexample = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation has reproduced path evidence");
    let resolves = counterexample
        .evidence()
        .scheduler
        .iter()
        .any(|(_, choice)| {
            matches!(
                choice,
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                    fsl_replay::ProductAction::WorkloadResolve { delay: 0, .. }
                )
            )
        });
    assert!(resolves, "{counterexample:#?}");
}

/// `a` fires by 1 ms and resets `x`, and `b` fires 2 ms later: a path with a
/// step in [1 ms, 2 ms] refutes `always` there at a lower bound and
/// `eventually` there at an upper bound, with a free and with a drawn delay of
/// `b`.
#[trace("FR-204-AC-5", "FR-204-AC-21")]
#[test]
fn a_workload_refutes_a_window_through_the_step_inside_it() {
    workload_window_refuted("");
}

/// The mixed half of the test above: `b` draws its delay while `a` is free,
/// so the window refutation uses the region race kernel.
#[trace("FR-204-AC-5", "FR-204-AC-21")]
#[test]
fn a_workload_refutes_a_window_through_the_step_inside_it_with_a_drawn_delay() {
    workload_window_refuted("delay M::Call::b ~ discrete { 2 ms: 1 };\n");
}

fn workload_window_refuted(delay: &str) {
    let claims = claim_under(
        "Always",
        "under W",
        ">= 0.5",
        "always[1 ms, 2 ms] holds(false)",
    ) + &claim_under(
        "Eventually",
        "under W",
        "<= 0.5",
        "eventually[1 ms, 2 ms] holds(true)",
    );
    let package_document =
        timed_world::document(&["x"], &[("a", &["phase", "x"]), ("b", &["phase"])]);
    let body = format!(
        "{}\
         pre CanA using v on M::Call::a {{ self.phase = 0 }}\n\
         post DidA using v on M::Call::a {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre CanB using v on M::Call::b {{ self.phase = 1 and self.x >= 2 ms }}\n\
         post DidB using v on M::Call::b {{ self.phase = 2 }}\n\
         {delay}\
         workload W on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
         time invariant WaitA when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
         time invariant WaitB when {{ self.phase = 1 }} {{ self.x <= 2 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world(&package_document, super::PROFILES, &body);
    for claim in ["Always", "Eventually"] {
        let record = settle(&world, claim);
        assert!(is_refuted(&record), "{claim} {delay}: {record:#?}");
    }
}

// --- QSL-3324: the ticket's `Step` claims (FR-204-AC-21, A5 split) ----------
//
// Hand values (FR-204 "Worked example: pointwise values", `Step`; re-derived
// for B1 from FR-204 R1-R3 and FSpec FR-416, not product output): `step` is
// guarded by `phase = 0 and x >= 3 ms` under the invariant `x <= 3 ms`, so it
// fires at exactly 3 ms, and its post-state is quiescent. The positions are 0
// at 0 ms (`late` false), the `step` at 3 ms (`late` true) and stutters after
// 3 ms (`late` true). No position is in `[1, 2]` ms and none is at 2 ms.

/// `Step` with `claims` over every scheduler, `guard` and `delay` as
/// [`one_step`] takes them.
fn ticket_step(guard: &str, delay: &str, claims: &[(&str, &str, &str)]) -> World {
    let claims = claims
        .iter()
        .map(|(name, bound, formula)| claim_under(name, "under every scheduler", bound, formula))
        .collect::<String>();
    one_step(guard, delay, &claims)
}

/// `eventually[1, 2] not late` has no position in its window (value 0) and
/// `always[1, 2] late` holds vacuously (value 1). Both are single windows with
/// a lower end above 0, which the window monitor serves once step 6's
/// `SingleWindow` admits them (QSL-3495).
#[trace("FR-204-AC-21")]
#[test]
fn a_delay_without_a_step_is_not_a_predicate_position() {
    let world = ticket_step(
        " and self.x >= 3 ms",
        "",
        &[
            (
                "Empty",
                "<= 0.01",
                "eventually[1 ms, 2 ms] holds(not c.late)",
            ),
            ("Vacuous", ">= 0.99", "always[1 ms, 2 ms] holds(c.late)"),
        ],
    );
    for (claim, value) in [("Empty", ratio(0, 1)), ("Vacuous", ratio(1, 1))] {
        let record = settle(&world, claim);
        assert_eq!(proved_value(&record), value, "{claim}: {record:#?}");
        assert!(accepted(&world, claim, &document(&record)), "{claim}");
    }
}

/// `always[0, 0] eventually[2, 2] not late`: position 0 is the only position
/// at 0 ms and no position is at 2 ms, so the inner `eventually` fails at
/// position 0: value 0.
#[trace("FR-204-AC-21")]
#[test]
fn a_nested_target_time_with_no_position_is_false() {
    let world = ticket_step(
        " and self.x >= 3 ms",
        "",
        &[(
            "NoTarget",
            "<= 0.01",
            "always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(not c.late)",
        )],
    );
    let record = settle(&world, "NoTarget");
    assert_eq!(proved_value(&record), ratio(0, 1), "{record:#?}");
    assert!(accepted(&world, "NoTarget", &document(&record)));
}

/// The drawn variant: `step` guarded by `phase = 0` only, its delay drawn at
/// 3 ms with probability 1, inside the `[0, 3]` the invariant leaves, so the
/// positions are the same. `late` is false at position 0, the only position
/// at 0 ms, and no position is at 2 ms: `always[0, 0] eventually[2, 2] late`
/// has value 0.
#[trace("FR-204-AC-21")]
#[test]
fn a_drawn_delay_past_a_nested_target_time_does_not_satisfy_it() {
    let world = ticket_step(
        "",
        "delay M::Call::step ~ discrete { 3 ms: 1 };\n",
        &[(
            "Drawn",
            "<= 0.01",
            "always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(c.late)",
        )],
    );
    let record = settle(&world, "Drawn");
    assert_eq!(proved_value(&record), ratio(0, 1), "{record:#?}");
    assert!(accepted(&world, "Drawn", &document(&record)));
}

/// Each `(claim, value)` of `claims` settles `proved` with that exact value,
/// and the independent checker accepts its certificate.
fn assert_proved_values(world: &World, claims: &[(&str, Rational)]) {
    for (claim, value) in claims {
        let record = settle(world, claim);
        assert_eq!(&proved_value(&record), value, "{claim}: {record:#?}");
        assert!(
            accepted(world, claim, &document(&record)),
            "independent replay accepts {claim}"
        );
    }
}

/// The claims `Low` (`>= low`) and `High` (`<= high`) of `formula` over
/// every scheduler.
fn low_and_high(prefix: &str, low: &str, high: &str, formula: &str) -> String {
    claim_under(
        &format!("{prefix}Low"),
        "under every scheduler",
        &format!(">= {low}"),
        formula,
    ) + &claim_under(
        &format!("{prefix}High"),
        "under every scheduler",
        &format!("<= {high}"),
        formula,
    )
}

/// `Retx` (FR-204 "Worked example: pointwise values", `late` is `D`): `D`
/// is false at position 0 (0 ms) and at every lost attempt; attempts come at
/// `t1` in `[1, 2]` and gaps in `[1, 2]`, each lost with `1/10`; the delivery
/// at `T` is a position with `D`, and after it only stutter positions with
/// `D` follow (rules R1 to R3 there). Attempts by 4 ms: at least 2 (2, 4),
/// at most 4 (1, 2, 3, 4).
///
/// `eventually[1 ms, 4 ms] D` (item 1): a position with `D` in `[1, 4]` exists
/// exactly when `T <= 4`. `(not D) until[1 ms, 4 ms] D` (item 3): the only
/// candidate `j` is the delivery position, every earlier position has
/// `not D`, so it holds exactly when `T <= 4`. Both: minimum, two attempts by
/// 4 ms, `1 - (1/10)^2 = 99/100`; maximum, four, `1 - (1/10)^4 =
/// 9999/10000`.
#[trace("FR-204-AC-21")]
#[test]
fn lower_bound_eventually_and_until_are_met_by_a_delivery_by_four_ms() {
    let claims = low_and_high(
        "LowerEventually",
        "0.99",
        "0.9999",
        "eventually[1 ms, 4 ms] holds(c.late)",
    ) + &low_and_high(
        "LowerUntil",
        "0.99",
        "0.9999",
        "holds(not c.late) until[1 ms, 4 ms] holds(c.late)",
    );
    let world = retx(GUARD, true, "", &claims);
    assert_proved_values(
        &world,
        &[
            ("LowerEventuallyLow", ratio(99, 100)),
            ("LowerEventuallyHigh", ratio(9999, 10000)),
            ("LowerUntilLow", ratio(99, 100)),
            ("LowerUntilHigh", ratio(9999, 10000)),
        ],
    );
}

/// `Retx` as above; `eventually[0 ms, 4 ms] always[1 ms, 2 ms] D` needs a
/// position `i` with `τ_i <= 4` whose every position at `τ_i + [1, 2]` has `D`.
///
/// - `i` is the delivery at `T <= 4`: every position from `T` on has `D`, so
///   the formula holds whenever `T <= 4`.
/// - `i` is position 0 or the attempt `k` (`D` false): the next attempt is
///   `1` to `2` ms later, so it is always in `i`'s inner window, and no
///   window is vacuous. If it is lost the inner `always` fails at `i`; if it
///   is the delivery, every position in the window has `D` and it holds.
///
/// So the formula is false exactly when every attempt by 4 ms and the next
/// attempt after them are lost: with `m` attempts by 4 ms, probability
/// `(1/10)^(m + 1)`. The minimizer takes `m = 2` (attempts at 2 and 4, the
/// third at 5 or 6 ms, inside the attempt at 4's window `[5, 6]`):
/// `1 - (1/10)^3 = 999/1000`. The maximizer takes `m = 4` (1, 2, 3, 4):
/// `1 - (1/10)^5 = 99999/100000`.
#[trace("FR-204-AC-21")]
#[test]
fn non_punctual_nested_always_reads_the_next_attempt_in_its_window() {
    let claims = low_and_high(
        "NestedWindow",
        "0.99",
        "0.99999",
        "eventually[0 ms, 4 ms] always[1 ms, 2 ms] holds(c.late)",
    );
    let world = retx(GUARD, true, "", &claims);
    assert_proved_values(
        &world,
        &[
            ("NestedWindowLow", ratio(999, 1000)),
            ("NestedWindowHigh", ratio(99999, 100000)),
        ],
    );
}

/// `Retx` as above; `eventually[1 ms, 4 ms] D and always[0 ms, 1 ms] not D`
/// is read at position 0.
///
/// - The left conjunct holds exactly when `T <= 4` (item 1).
/// - The right one reads the positions stamped in `[0, 1]`: position 0
///   (`D` false) and an attempt at exactly 1 ms, if there is one; stutters
///   come after `T`, so one in `[0, 1]` needs `T < 1`, which no behaviour has.
///   It fails exactly when the attempt at 1 ms is the delivery: it holds
///   exactly when `T > 1`.
///
/// The conjunction holds exactly when `1 < T <= 4`; neither conjunct implies
/// the other (alone, the left has minimum `99/100` and the right maximum
/// `1`). Attempts in `(1, 4]` are at most 3, since gaps are at least 1 ms.
///
/// - Minimum `9/100`: attempt at 1 ms, delivered with `9/10` (the right
///   conjunct fails); after a loss attempt at 3 ms, then at 5 ms. Only the
///   attempt at 3 is in `(1, 4]`: `1/10 * 9/10`. A first attempt after 1 ms
///   is itself in `(1, 4]` with a second one by 4 ms, `99/100`; so no
///   scheduler does lower.
/// - Maximum `999/1000`: attempts at 2, 3 and 4 ms, three in `(1, 4]`:
///   `1 - (1/10)^3`. An attempt at 1 ms leaves at most three more by 4 ms
///   after a loss, `1/10 * 999/1000`, which is lower.
#[trace("FR-204-AC-21")]
#[test]
fn a_conjunction_of_windows_needs_a_delivery_after_one_and_by_four_ms() {
    let claims = low_and_high(
        "Conjunction",
        "0.05",
        "0.999",
        "eventually[1 ms, 4 ms] holds(c.late) and always[0 ms, 1 ms] holds(not c.late)",
    );
    let world = retx(GUARD, true, "", &claims);
    assert_proved_values(
        &world,
        &[
            ("ConjunctionLow", ratio(9, 100)),
            ("ConjunctionHigh", ratio(999, 1000)),
        ],
    );
}

/// `Retx` as above; `eventually[1 ms, 4 ms] D or always[0 ms, 1 ms] not D` is
/// read at position 0.
///
/// - The left disjunct holds exactly when `T <= 4` (item 1 above).
/// - The right one holds exactly when `T > 1` (the attempt at exactly 1 ms is
///   not the delivery), as in the conjunction.
///
/// `T <= 4` or `T > 1` holds for every `T`, including a run that never
/// delivers, so the minimum over every scheduler is `1`, and so is the maximum
/// (a probability is at most `1`; an upper threshold of `1` is refused as
/// qualitative, so only the minimum is claimed). The conjunction of the same
/// two windows has minimum `9/100`, so the combinator is read, not an operand.
#[trace("FR-204-AC-21")]
#[test]
fn a_disjunction_of_windows_holds_whatever_the_delivery_time() {
    let claims = claim_under(
        "DisjunctionLow",
        "under every scheduler",
        ">= 0.999",
        "eventually[1 ms, 4 ms] holds(c.late) or always[0 ms, 1 ms] holds(not c.late)",
    );
    let world = retx(GUARD, true, "", &claims);
    assert_proved_values(&world, &[("DisjunctionLow", ratio(1, 1))]);
}

/// `Retx` as above; `eventually[1 ms, 4 ms] D or eventually[0 ms, 0 ms] D`:
/// position 0 is the only position at 0 ms and `D` is false there, so the
/// right disjunct is false on every behaviour and the disjunction has the
/// value of the left window alone: minimum `99/100`, maximum `9999/10000`
/// (at least two and at most four attempts by 4 ms, each lost with `1/10`).
#[trace("FR-204-AC-21")]
#[test]
fn a_disjunction_with_a_false_window_has_the_value_of_the_other() {
    let claims = low_and_high(
        "FalseArm",
        "0.99",
        "0.9999",
        "eventually[1 ms, 4 ms] holds(c.late) or eventually[0 ms, 0 ms] holds(c.late)",
    );
    let world = retx(GUARD, true, "", &claims);
    assert_proved_values(
        &world,
        &[
            ("FalseArmLow", ratio(99, 100)),
            ("FalseArmHigh", ratio(9999, 10000)),
        ],
    );
}

/// The nested window of FR-186-AC-3 under the timed profile.
const HORIZON_110: &str = "eventually[0 ms, 100 ms] always[0 ms, 10 ms] holds(c.late)";

/// [`rise_and_fall`] with `late` rising at exactly 100 ms and falling
/// `fall_ms` later, each step held to its drawn time by an invariant on its
/// phase; phase 2 is quiescent. The claims `Holds` (`>= 0.99`) and `Fails`
/// (`<= 0.01`) read [`HORIZON_110`].
fn horizon_110_world(fall_ms: u64) -> World {
    let claims = claim_under("Holds", "under every scheduler", ">= 0.99", HORIZON_110)
        + &claim_under("Fails", "under every scheduler", "<= 0.01", HORIZON_110);
    let invariants = format!(
        "time invariant WaitRise when {{ self.phase = 0 }} {{ self.x <= 100 ms }}\n\
         time invariant WaitFall when {{ self.phase = 1 }} {{ self.x <= {fall_ms} ms }}\n"
    );
    rise_and_fall(100, fall_ms, &invariants, &claims)
}

/// FR-186-AC-3: the nested `eventually[0, 100] always[0, 10]` checks with
/// time horizon 110 (ms), the sum of its upper bounds.
#[trace("FR-186-AC-3")]
#[test]
fn nested_timed_window_checks_with_horizon_110() {
    let world = horizon_110_world(11);
    let checked = crate::claims::claim_ref(world.package.checker_record(), "Holds");
    assert!(
        matches!(
            &checked.form(),
            filament_checked::model::probabilistic::ProbForm::Probability {
                event: filament_checked::model::probabilistic::Event::Formula {
                    timed_horizon: Some(horizon),
                    ..
                },
                ..
            } if *horizon == ratio(110, 1)
        ),
        "the nested claim's time horizon is 110 ms: {:#?}",
        checked.form()
    );
}

/// [`HORIZON_110`] over [`horizon_110_world`]. `Retx` would give
/// `1 - (1/10)^50` (at least 50 attempts by 100 ms), so this deterministic
/// model keeps the value exact and small. Phases 0 and 1 have an invariant,
/// so no behaviour ends there (R2); phase 2's stutters, after
/// `100 + fall_ms`, have `late` false.
///
/// Positions with time stamp at most 100: position 0 (`late` false) and
/// `rise` at 100 (`late` true); stutters come only after `fall`. Position 0
/// fails `always[0, 10]` at itself. At `rise` the window `[100, 110]` holds
/// `rise` and, exactly when `100 + fall_ms <= 110`, `fall` with `late` false.
/// So the value is `1` on every behaviour at `fall_ms = 11` and `0` at
/// `fall_ms = 10`, the closed end 110 being read.
#[trace("FR-204-AC-21")]
#[test]
fn nested_window_with_horizon_110_reads_its_closed_end() {
    for (fall_ms, holds) in [(11, true), (10, false)] {
        let world = horizon_110_world(fall_ms);
        let (proved, refuted) = if holds {
            ("Holds", "Fails")
        } else {
            ("Fails", "Holds")
        };
        assert_proved_values(&world, &[(proved, ratio(i64::from(holds), 1))]);
        let record = settle(&world, refuted);
        assert!(is_refuted(&record), "{fall_ms} ms {refuted}: {record:#?}");
    }
}

/// A given-delay workload uses the same pointwise nested monitor: the fall
/// at 110 ms belongs to the inner closed window, whereas the fall at 111 ms
/// does not. Each phase has one enabled given identity, so both values and
/// the refutation masses are deterministic.
#[trace("FR-204-AC-21", "FR-921-AC-5")]
#[test]
fn a_given_workload_nested_window_reads_its_closed_end_and_real_limits() {
    for (fall_ms, holds) in [(11, true), (10, false)] {
        let claims = claim_under("Holds", "under One", ">= 0.99", HORIZON_110)
            + &claim_under("Fails", "under One", "<= 0.01", HORIZON_110)
            + "workload One on M { weight Call::rise = 1; weight Call::fall = 1; }\n";
        let invariants = format!(
            "time invariant WaitRise when {{ self.phase = 0 }} {{ self.x <= 100 ms }}\n\
             time invariant WaitFall when {{ self.phase = 1 }} {{ self.x <= {fall_ms} ms }}\n"
        );
        let world = rise_and_fall(100, fall_ms, &invariants, &claims);
        let (proved, refuted) = if holds {
            ("Holds", "Fails")
        } else {
            ("Fails", "Holds")
        };
        let record = settle(&world, proved);
        assert_eq!(proved_value(&record), ratio(i64::from(holds), 1));
        let mut forged = document(&record);
        assert_eq!(forged["objective"]["timed"]["route"], json!("region"));
        assert!(accepted(&world, proved, &forged));

        let limits = ExactProbLimits::default();
        let root = crate::route::TestRoot::new();
        let mut item = fixture_item(&root, &limits);
        let product = match build_product(
            request(&world, proved),
            &mut item,
            &Cancel::new(),
            crate::prob_world::native_operations::NativeProbabilityOperations,
        ) {
            Ok(ProbBuild::Built(product)) => product,
            other => panic!("the nested workload product builds: {other:?}"),
        };
        let initial = product.initial[0].2;
        let initial = URL_SAFE_NO_PAD.encode(
            product.states[initial.index()]
                .certificate_state
                .as_ref()
                .expect("initial region key")
                .as_bytes(),
        );
        let row = forged["values"]
            .as_array_mut()
            .expect("certificate values")
            .iter_mut()
            .find(|row| row["state"].as_str() == Some(initial.as_str()))
            .expect("the certificate states the actual initial value");
        row["value"] = json!({"numerator": "1", "denominator": "7"});
        assert_eq!(
            rejected_rule(&world, proved, &forged),
            ProbabilityCertificateRule::InequalityFails
        );

        let record = settle(&world, refuted);
        assert!(is_refuted(&record), "{fall_ms} ms: {record:#?}");
        assert_eq!(
            record
                .probabilistic_counterexample
                .as_ref()
                .expect("the independent replay accepts the refutation")
                .mass()
                .expect("finite path mass"),
            &ratio(1, 1)
        );

        let stopped = settle_limited(&world, proved, |limits| {
            limits.model.limits.max_states = 1;
        });
        let terminal = stopped.terminal().expect("the configured stop is terminal");
        assert!(matches!(
            terminal.value(),
            TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: 1,
                required: None,
            })
        ));
        assert!(terminal.exact_certificate_document().is_none());
        assert!(stopped.probabilistic_counterexample.is_none());
    }
}
