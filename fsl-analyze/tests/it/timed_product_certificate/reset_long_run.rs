// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hand-derived reset-position ratios and adverse source/certificate controls.

use super::*;

mod strict_endpoints;

fn two_phase(
    clocks: &[&str],
    extra_operations: &[(&str, &[&str])],
    extra: &str,
    claims: &str,
) -> World {
    let mut modifies = vec!["phase"];
    modifies.extend_from_slice(clocks);
    let mut operations = vec![("up", modifies.as_slice()), ("down", modifies.as_slice())];
    operations.extend_from_slice(extra_operations);
    let document = timed_world::document(clocks, &operations);
    let body = format!(
        "{}\
        pre Up using v on M::Call::up {{ self.phase = 0 and self.x > 1 ms }}\n\
        post Upped using v on M::Call::up {{ self.phase = 1 and self.x = 0 ms }}\n\
        pre Down using v on M::Call::down {{ self.phase = 1 and self.x >= 1 ms }}\n\
        post Downed using v on M::Call::down {{ self.phase = 0 and self.x = 0 ms }}\n\
        time invariant UpTime when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
        time invariant DownTime when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
        {extra}\n{claims}",
        timed_world::DENSE
    );
    timed_world::world(&document, PROFILES, &body)
}

fn claim(name: &str, activation: &str, comparison: &str) -> String {
    format!(
        "probabilistic {name} using inf on M over (c: M::Call) under every scheduler {activation} \
        {{ long_run_fraction holds(c.phase = 0) weighted by delay {comparison} }}\n"
    )
}

fn checked_value(record: &AnalyzeRecord) -> Rational {
    if is_refuted(record) {
        refuted_ratio_value(record)
    } else {
        proved_value(record)
    }
}

fn checked_document(record: &AnalyzeRecord) -> Value {
    if is_refuted(record) {
        let evidence = record
            .probabilistic_counterexample
            .as_ref()
            .expect("replayed refutation")
            .found
            .evidence();
        serde_json::from_slice(evidence.subsystem.as_ref().expect("subsystem").as_bytes())
            .expect("the replayed certificate document")
    } else {
        document(record)
    }
}

fn numerically_checked(world: &World, claim: &str, document: &Value) -> bool {
    // ThresholdMissed is returned only after independent reconstruction and
    // all numerical checks; it is the expected claim-side result for a
    // certificate whose extremum strictly refutes the interior threshold.
    matches!(
        check(world, claim, document),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
            | Ok(ExactProbabilityCertificateCheck::Rejected(
                fsl_replay::ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::ThresholdMissed,
                    ..
                }
            ))
    )
}

fn incomplete(record: &AnalyzeRecord) {
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(
                IncompleteCause::RouteUnavailableRegionMdp
            ))
        ),
        "{record:#?}"
    );
    assert!(
        record.exact_probabilistic.is_none(),
        "an unavailable route has no exact value"
    );
}

/// The General solve stopped at the policy-iteration limit: a bounded stop with
/// no exact value and no completed certificate.
fn policy_iteration_stop(world: &World, name: &str, record: &AnalyzeRecord) {
    let limit = request(world, name).limits.max_policy_iterations;
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::ExactProbMaxPolicyIterations,
                value,
                ..
            })) if *value == limit
        ),
        "{record:#?}"
    );
    assert!(
        record.exact_probabilistic.is_none(),
        "a limit stop has no exact value"
    );
}

#[trace("FR-204-AC-41", "FR-920-AC-6", "FR-922-AC-12")]
#[test]
fn strict_two_phase_ratio_has_exact_infimum_and_closed_maximum() {
    let claims = claim("Lower", "on origin", ">= rational(1, 2)")
        + &claim("Upper", "on origin", "<= rational(3, 4)");
    let world = two_phase(&["x"], &[], "", &claims);
    for (name, expected, reading, realization) in [
        ("Lower", ratio(1, 2), "liminf", "reset-epsilon/v1"),
        ("Upper", ratio(3, 4), "limsup", "fixed/v1"),
    ] {
        let record = settle(&world, name);
        assert_eq!(proved_value(&record), expected);
        let document = document(&record);
        assert_eq!(
            document["objective"]["timed"]["semantics"],
            "directional-limits/v1"
        );
        assert_eq!(document["objective"]["timed"]["reading"], reading);
        assert_eq!(
            document["objective"]["timed"]["projection"],
            "reset-position/v1"
        );
        assert_eq!(document["realization"]["kind"], realization);
        assert!(accepted(&world, name, &document));
        let components = document["components"].as_array().expect("components");
        assert_eq!(components.len(), 1);
        assert_eq!(components[0]["gain"], components[0]["value"]);
    }
}

#[trace("FR-196-AC-27", "FR-921-AC-31")]
#[test]
fn an_unreachable_fresh_constructor_still_contributes_to_the_static_lcd() {
    let base = two_phase(
        &["x"],
        &[],
        "",
        &claim("Upper", "on origin", "<= rational(3, 4)"),
    );
    let header = timed_world::unit_text(timed_world::PACKAGE, PROFILES, "");
    let body = std::str::from_utf8(&base.extra.unit)
        .unwrap()
        .strip_prefix(&header)
        .unwrap();
    let mut package: Value = serde_json::from_slice(&timed_world::timers_document(
        1,
        &[
            ("up", &["phase", "x"]),
            ("down", &["phase", "x"]),
            ("seed", &["ts"]),
        ],
    ))
    .unwrap();
    package["types"][1]["fields"]
        .as_array_mut()
        .unwrap()
        .push(timed_world::wire_field("x", "ix://filament/native/Clock"));
    let world = timed_world::world_holding(
        &serde_json::to_vec(&package).unwrap(),
        PROFILES,
        &format!(
            "{body}\nunit us : Time = rational(1, 1000000) * s;\n\
             pre Seed using v on M::Call::seed {{ false }}\n\
             post Seeded using v on M::Call::seed {{ \
             self.ts = sequence[M::Timer {{ x: 4500 us, n: 0 }}] }}\n"
        ),
        &json!({"ts":{"sequence":[]}}),
    );
    let record = settle(&world, "Upper");
    assert_eq!(proved_value(&record), ratio(3, 4));
    let mut proof = document(&record);
    assert_eq!(proof["objective"]["timed"]["scale"], "2");
    assert_eq!(
        proof["objective"]["timed"]["projection"],
        "reset-position/v1"
    );
    assert!(accepted(&world, "Upper", &proof));
    proof["objective"]["timed"]["scale"] = json!("1");
    assert!(!accepted(&world, "Upper", &proof));
}

/// The selected package supplies both timing and delay declarations, even
/// when a second unit binds the same alias to different clocks and rates.
#[trace("FR-480-AC-22", "FR-480-AC-23", "FR-204-AC-41", "FR-921-AC-25")]
#[test]
fn reset_ratios_bind_same_named_models_to_the_claims_own_package() {
    use crate::prob_world::{Model, Operation, World as PairedWorld};
    let model = |package, name, up, down, given: bool| Model {
        package,
        object: "Call",
        population: "calls",
        key: "c",
        integers: vec![("Phase", 0, 1)],
        fields: vec![
            ("phase", format!("ix://{package}/Phase")),
            ("x", "ix://filament/native/Clock".to_owned()),
        ],
        operations: ["up", "down"]
            .into_iter()
            .map(|name| Operation {
                name,
                parameters: Vec::new(),
                modifies: vec!["phase", "x"],
                deletes: false,
            })
            .collect(),
        body: format!(
            "{}\
             pre Up{name} using v on M::Call::up {{ self.phase = 0 and self.x = {up} ms }}\n\
             post Upped{name} using v on M::Call::up {{ self.phase = 1 and self.x = 0 ms }}\n\
             pre Down{name} using v on M::Call::down {{ self.phase = 1 and self.x = {down} ms }}\n\
             post Downed{name} using v on M::Call::down {{ self.phase = 0 and self.x = 0 ms }}\n\
             time invariant UpTime{name} when {{ self.phase = 0 }} {{ self.x <= {up} ms }}\n\
             time invariant DownTime{name} when {{ self.phase = 1 }} {{ self.x <= {down} ms }}\n\
             {}{}",
            timed_world::DENSE,
            if given {
                format!("delay M::Call::up ~ discrete {{ {up} ms: 1 }};\n")
            } else {
                String::new()
            },
            claim(name, "on origin", ">= rational(1, 5)"),
        ),
        initial: json!({"phase": {"integer": "0"}}),
    };
    let a = || model("test/reset-alias-a", "CA", 1, 3, false);
    let b = |given| model("test/reset-alias-b", "CB", 3, 1, given);
    for (selected, mut other, name, expected) in [
        (a(), b(false), "CA", ratio(1, 4)),
        (b(false), a(), "CB", ratio(3, 4)),
        (a(), b(true), "CA", ratio(1, 4)),
    ] {
        // Quantity declarations are package-wide and Time has one root.
        // Mirror the public alias-identity fixture: the selected unit owns
        // the shared Time/s/ms graph; the companion refers to that same graph.
        let (quantities, _) = timed_world::DENSE
            .split_once("time M dense unit ms;\n")
            .expect("the shared timed fixture separates quantities and source");
        assert!(other.body.starts_with(quantities));
        other.body = other.body[quantities.len()..].to_owned();
        for selected_first in [true, false] {
            let world = PairedWorld::alongside(&selected, &other, selected_first);
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_owner =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let record = fsl_analyze::analyze::settle_exact_engine_report(
                world.request(name, fsl_replay::ModelCheckLimits::default()),
                &mut output_owner,
                &Cancel::new(),
            )
            .expect("the declared exact request admits terminal settlement");
            assert_eq!(proved_value(&record), expected);
            let bytes = serde_json::to_vec(&document(&record)).expect("certificate JSON");
            let identity = claim_identity(world.claim(name)).expect("checked identity");
            let checked = world.checker().check_document(
                world.package.graph().probabilistic_model().claims(),
                &identity,
                &bytes,
                limits(),
                &Cancel::new(),
            );
            assert!(
                matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
                "{name}, selected_first={selected_first}: {checked:?}"
            );
        }
    }
}

#[trace("FR-204-AC-41", "FR-204-AC-45", "FR-921-AC-24")]
#[test]
fn fractional_residence_keeps_physical_bias_units_and_clock_limits() {
    let package = timed_world::document(
        &["x"],
        &[("up", &["phase", "x"]), ("down", &["phase", "x"])],
    );
    let body = format!(
        "{}\
        pre Up using v on M::Call::up {{ self.phase = 0 and self.x > 0.5 ms }}\n\
        post Upped using v on M::Call::up {{ self.phase = 1 and self.x = 0 ms }}\n\
        pre Down using v on M::Call::down {{ self.phase = 1 and self.x >= 0.5 ms }}\n\
        post Downed using v on M::Call::down {{ self.phase = 0 and self.x = 0 ms }}\n\
        time invariant UpTime when {{ self.phase = 0 }} {{ self.x <= 1.5 ms }}\n\
        time invariant DownTime when {{ self.phase = 1 }} {{ self.x <= 0.5 ms }}\n{}",
        timed_world::DENSE,
        claim("Upper", "on origin", "<= rational(3, 4)")
    );
    let world = timed_world::world(&package, PROFILES, &body);
    let record = settle(&world, "Upper");
    assert_eq!(proved_value(&record), ratio(3, 4));
    let proof = document(&record);
    assert_eq!(proof["objective"]["timed"]["scale"], "2");
    assert!(accepted(&world, "Upper", &proof));
    let typed = fsl_replay::read_reset_long_run_probability_certificate(
        record
            .terminal()
            .unwrap()
            .exact_certificate_document()
            .unwrap(),
        limits(),
        &Cancel::new(),
    )
    .expect("typed certificate");
    let mut true_bias = None;
    let mut false_bias = None;
    for row in &typed.certificate.components[0].bias {
        let key: Value = serde_json::from_slice(row.state.as_bytes()).expect("canonical key");
        if key[5][1] == "reset" {
            if key[5][2].as_bool().expect("held bit") {
                assert!(true_bias.replace(row.value.clone()).is_none());
            } else {
                assert!(false_bias.replace(row.value.clone()).is_none());
            }
        }
    }
    // h(true)-h(false) = (1-rho)*1.5 = 3/8 ms. Counting scaled
    // integer ticks instead of physical residence would incorrectly give 3/4.
    assert_eq!(true_bias.unwrap().sub(&false_bias.unwrap()), ratio(3, 8));
    let mut wrong_scale = proof;
    wrong_scale["objective"]["timed"]["scale"] = json!("1");
    assert!(matches!(
        check(&world, "Upper", &wrong_scale),
        Err(ProbabilityDocumentError::ObjectiveMismatch)
    ));

    for (scale, expected) in [
        (true, ModelCheckLimit::ExactProbMaxClockScale),
        (false, ModelCheckLimit::ExactProbMaxClockCap),
    ] {
        let mut input = request(&world, "Upper");
        if scale {
            input.limits.max_clock_scale = 1;
        } else {
            input.limits.max_clock_cap = 2;
        }
        let analysis_request = input;
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let record = analyze_items(
            &Engines::fsl().expect("engines"),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                analysis_request,
            )],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0);
        assert!(matches!(record.terminal().unwrap().value(),
            TerminalValue::Incomplete(IncompleteCause::LimitReached { limit, .. })
                if *limit == expected));
        assert!(record.exact_probabilistic.is_none());
        assert!(record.probabilistic_counterexample.is_none());
    }
}

#[trace("FR-199-AC-7", "FR-920-AC-7")]
#[test]
fn directional_unit_delay_bounds_include_a_nonconvergent_history() {
    let package = timed_world::document(&["x"], &[("set", &["late", "x"])]);
    let body = format!(
        "{}\
        pre CanSet using v on M::Call::set {{ self.x = 1 ms }}\n\
        post Setted using v on M::Call::set {{ self.x = 0 ms }}\n\
        time invariant Unit when {{ true }} {{ self.x <= 1 ms }}\n\
        probabilistic Lower using inf on M over (c: M::Call) under every scheduler on origin \
        {{ long_run_fraction holds(c.late) weighted by delay >= rational(1, 2) }}\n\
        probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
        {{ long_run_fraction holds(c.late) weighted by delay <= rational(1, 2) }}",
        timed_world::DENSE
    );
    let world = timed_world::world(&package, PROFILES, &body);
    for (name, value, reading) in [("Lower", 0, "liminf"), ("Upper", 1, "limsup")] {
        let record = settle(&world, name);
        assert_eq!(checked_value(&record), ratio(value, 1));
        let proof = checked_document(&record);
        assert_eq!(proof["objective"]["timed"]["reading"], reading);
        assert!(numerically_checked(&world, name, &proof));
    }
    // This admitted deterministic history chooses each next late value in
    // alternating blocks B_k=2^(2^k), all with unit elapsed residence. The
    // previous prefix/B_k tends to zero, so its pathwise liminf/limsup are
    // 0/1 although its ordinary ratio limit does not exist. Count blocks,
    // without expanding billions of operation occurrences.
    let mut elapsed = 1_u64; // the mandatory initial false residence
    let mut true_time = 0_u64;
    for k in 0..6 {
        let block = 1_u64 << (1_u32 << k);
        elapsed += block;
        if k % 2 == 1 {
            true_time += block;
        }
        if k == 4 {
            assert!(100 * true_time < elapsed);
        }
        if k == 5 {
            assert!(100 * (elapsed - true_time) < elapsed);
        }
    }
}

#[trace("FR-199-AC-8", "FR-921-AC-24")]
#[test]
fn a_current_random_branch_averages_ratios_instead_of_pooling_elapsed_weights() {
    let mut package: Value = serde_json::from_slice(&timed_world::document(
        &["x"],
        &[
            ("choose", &["phase", "late", "x"]),
            ("up", &["phase", "x"]),
            ("down", &["phase", "x"]),
        ],
    ))
    .expect("package JSON");
    package["types"][1]["operations"][0]["params"] = json!([{
        "identity":timed_world::ident("Call/choose/flip"),"name":"flip",
        "typeRef":"ix://filament/native/Boolean","presence":"required","nullable":false,
        "defaultKind":"none","multiplicity":{"lower":1,"upper":1,"ordered":false,"unique":true},
        "origin":{"source":{"sourceIdentity":timed_world::ident("spec"),"path":"spec.fspec","startLine":1,"startColumn":1}},
    }]);
    let body = format!("{}\
        pre Choose using v on M::Call::choose {{ self.phase = 0 and self.x = 1 ms }}\n\
        post Chosen using v on M::Call::choose {{ self.phase = 1 and self.late = flip and self.x = 0 ms }}\n\
        random M::Call::choose(flip) ~ {{ false: 1, true: 1 }};\n\
        pre Up using v on M::Call::up {{ self.phase = 1 and ((self.late and self.x = 6 ms) or (not self.late and self.x = 1 ms)) }}\n\
        post Upped using v on M::Call::up {{ self.phase = 2 and self.x = 0 ms }}\n\
        pre Down using v on M::Call::down {{ self.phase = 2 and ((self.late and self.x = 2 ms) or (not self.late and self.x = 3 ms)) }}\n\
        post Downed using v on M::Call::down {{ self.phase = 1 and self.x = 0 ms }}\n\
        time invariant ChooseTime when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
        time invariant UpA when {{ self.phase = 1 and not self.late }} {{ self.x <= 1 ms }}\n\
        time invariant UpB when {{ self.phase = 1 and self.late }} {{ self.x <= 6 ms }}\n\
        time invariant DownA when {{ self.phase = 2 and not self.late }} {{ self.x <= 3 ms }}\n\
        time invariant DownB when {{ self.phase = 2 and self.late }} {{ self.x <= 2 ms }}\n\
        probabilistic Lower using inf on M over (c: M::Call) under every scheduler on origin \
        {{ long_run_fraction holds(c.phase = 1) weighted by delay >= rational(1, 2) }}\n\
        probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
        {{ long_run_fraction holds(c.phase = 1) weighted by delay <= rational(1, 2) }}", timed_world::DENSE);
    let world = timed_world::world(
        &serde_json::to_vec(&package).expect("package"),
        PROFILES,
        &body,
    );
    for name in ["Lower", "Upper"] {
        let record = settle(&world, name);
        assert_eq!(proved_value(&record), ratio(1, 2));
        assert_ne!(proved_value(&record), ratio(7, 12));
        let proof = document(&record);
        let mut ratios = proof["components"]
            .as_array()
            .expect("components")
            .iter()
            .map(|component| {
                assert_eq!(component["gain"], component["value"]);
                (
                    component["value"]["numerator"].as_str().expect("numerator"),
                    component["value"]["denominator"]
                        .as_str()
                        .expect("denominator"),
                )
            })
            .collect::<Vec<_>>();
        ratios.sort();
        assert_eq!(ratios, vec![("1", "4"), ("3", "4")]);
        assert!(accepted(&world, name, &proof));
    }
}

#[trace("FR-204-AC-41", "FR-921-AC-24")]
#[test]
fn two_live_reset_clocks_keep_the_same_exact_residence_ratio() {
    let extra = "post UpY using v on M::Call::up { self.y = 0 ms }\n\
        post DownY using v on M::Call::down { self.y = 0 ms }\n\
        pre YBound using v on M::Call::up { self.y < 4 ms }";
    let world = two_phase(
        &["x", "y"],
        &[],
        extra,
        &claim("Upper", "on origin", "<= rational(3, 4)"),
    );
    let record = settle(&world, "Upper");
    assert_eq!(proved_value(&record), ratio(3, 4));
    let proof = document(&record);
    assert!(accepted(&world, "Upper", &proof));
    for row in proof["values"].as_array().expect("values") {
        let bytes = URL_SAFE_NO_PAD
            .decode(row["state"].as_str().expect("key"))
            .expect("base64");
        let key: Value = serde_json::from_slice(&bytes).expect("key JSON");
        assert_eq!(key[4][1][4].as_array().expect("region clocks").len(), 2);
    }
}

#[trace("FR-920-AC-8", "FR-921-AC-28")]
#[test]
fn strict_transient_endpoint_has_its_own_quotient_anchor() {
    let package = timed_world::document(
        &["x"],
        &[
            ("start", &["phase", "x"]),
            ("up", &["phase", "x"]),
            ("down", &["phase", "x"]),
        ],
    );
    let body = format!(
        "{}\
        pre Start using v on M::Call::start {{ self.phase = 0 and self.x > 1 ms }}\n\
        post Started using v on M::Call::start {{ self.phase = 1 and self.x = 0 ms }}\n\
        pre Up using v on M::Call::up {{ self.phase = 1 and self.x > 1 ms }}\n\
        post Upped using v on M::Call::up {{ self.phase = 2 and self.x = 0 ms }}\n\
        pre Down using v on M::Call::down {{ self.phase = 2 and self.x >= 1 ms }}\n\
        post Downed using v on M::Call::down {{ self.phase = 1 and self.x = 0 ms }}\n\
        time invariant StartTime when {{ self.phase = 0 }} {{ self.x <= 2 ms }}\n\
        time invariant UpTime when {{ self.phase = 1 }} {{ self.x <= 3 ms }}\n\
        time invariant DownTime when {{ self.phase = 2 }} {{ self.x <= 1 ms }}\n\
        probabilistic Lower using inf on M over (c: M::Call) under every scheduler on origin \
        {{ long_run_fraction holds(c.phase = 1) weighted by delay >= rational(1, 2) }}",
        timed_world::DENSE
    );
    let world = timed_world::world(&package, PROFILES, &body);
    let record = settle(&world, "Lower");
    assert_eq!(proved_value(&record), ratio(1, 2));
    let mut proof = document(&record);
    let anchors = proof["realization"]["anchors"]
        .as_array_mut()
        .expect("global epsilon anchors");
    assert!(anchors
        .iter()
        .any(|anchor| anchor["scope"] == json!(["quotient"])));
    assert!(anchors
        .iter()
        .any(|anchor| anchor["scope"][0] == "component"));
    anchors.retain(|anchor| anchor["scope"] != json!(["quotient"]));
    assert!(
        !accepted(&world, "Lower", &proof),
        "component anchors cannot replace a transient anchor"
    );
}

#[trace("FR-204-AC-44")]
#[test]
fn terminal_idle_truth_and_true_lock_have_distinct_long_run_payoffs() {
    for (name, predicate, invariant, value) in [
        ("TrueIdle", "c.phase = 0", "", 1),
        ("FalseIdle", "c.phase = 1", "", 0),
        (
            "TrueLock",
            "c.phase = 0",
            "time invariant NoWait when { true } { self.x <= 0 ms }",
            0,
        ),
    ] {
        let package = timed_world::document(&["x"], &[]);
        let comparison = if value == 1 { ">=" } else { "<=" };
        let body = format!("{}{invariant}\n probabilistic {name} using inf on M over (c: M::Call) \
            under every scheduler on origin {{ long_run_fraction holds({predicate}) weighted by delay {comparison} rational(1, 2) }}", timed_world::DENSE);
        let world = timed_world::world(&package, PROFILES, &body);
        let record = settle(&world, name);
        assert_eq!(proved_value(&record), ratio(value, 1));
        let proof = document(&record);
        assert!(proof["components"]
            .as_array()
            .expect("components")
            .is_empty());
        assert!(accepted(&world, name, &proof));
    }
}

#[trace("FR-204-AC-44", "FR-921-AC-27")]
#[test]
fn an_available_flow_to_lock_changes_the_minimum_but_not_the_maximum() {
    let package = timed_world::document(&["x"], &[("tick", &["x"])]);
    let claims = claim("Lower", "on origin", ">= rational(1, 2)")
        + &claim("Upper", "on origin", "<= rational(1, 2)");
    let body = format!(
        "{}\
        pre Tick using v on M::Call::tick {{ self.x = 1 ms }}\n\
        post Ticked using v on M::Call::tick {{ self.x = 0 ms }}\n\
        time invariant Bounded when {{ true }} {{ self.x <= 2 ms }}\n{claims}",
        timed_world::DENSE
    );
    let world = timed_world::world(&package, PROFILES, &body);
    for (name, value) in [("Lower", 0), ("Upper", 1)] {
        let record = settle(&world, name);
        assert_eq!(checked_value(&record), ratio(value, 1));
        assert!(numerically_checked(
            &world,
            name,
            &checked_document(&record)
        ));
    }
}

#[trace("FR-921-AC-24", "FR-921-AC-28", "FR-920-AC-8", "FSpec-FR-331-AC-46")]
#[test]
fn reset_ratio_checker_rejects_objective_bias_and_anchor_tampering() {
    let world = two_phase(
        &["x"],
        &[],
        "",
        &claim("Lower", "on origin", ">= rational(1, 2)"),
    );
    let honest = document(&settle(&world, "Lower"));
    let mut variants = Vec::new();
    let mut wrong = honest.clone();
    wrong["objective"]["timed"]["reading"] = json!("limsup");
    assert!(matches!(
        check(&world, "Lower", &wrong),
        Ok(ExactProbabilityCertificateCheck::Rejected(
            fsl_replay::ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::Malformed,
                at: fsl_replay::ProbabilityCertificateLocus::Member("reading"),
            }
        ))
    ));
    let mut wrong = honest.clone();
    wrong["components"][0]["gain"] = json!({"numerator":"0","denominator":"1"});
    variants.push(wrong);
    let mut wrong = honest.clone();
    wrong["components"][0]["bias"][0]["value"] = json!({"numerator":"1","denominator":"1"});
    variants.push(wrong);
    let mut wrong = honest.clone();
    wrong["realization"]["anchors"] = json!([]);
    assert!(matches!(
        check(&world, "Lower", &wrong),
        Ok(ExactProbabilityCertificateCheck::Rejected(
            fsl_replay::ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::Malformed,
                at: fsl_replay::ProbabilityCertificateLocus::Member("anchors"),
            }
        ))
    ));
    let mut wrong = honest.clone();
    wrong["realization"]["anchors"][0]["anchor"] = json!({"numerator":"1","denominator":"1"});
    variants.push(wrong);
    for wrong in variants {
        assert!(
            !accepted(&world, "Lower", &wrong),
            "tampered evidence must fail: {wrong}"
        );
    }
}

#[trace("FR-204-AC-46")]
#[test]
fn on_each_delay_ratio_is_certified_by_original_general_conditioning() {
    for activation in [
        "on each (q: M::Call) when (true)",
        "on each (q: M::Call) when (q.phase = 1)",
    ] {
        let world = two_phase(
            &["x"],
            &[],
            "",
            &claim("Each", activation, ">= rational(1, 2)"),
        );
        let record = settle(&world, "Each");
        assert_eq!(proved_value(&record), ratio(1, 2));
        let proof = document(&record);
        assert_eq!(proof["conditional"]["mode"], "optimum");
        assert!(matches!(
            super::general_source_oracles::general_check(&world, "Each", &proof),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ));
    }
}

#[trace("FR-204-AC-45")]
#[test]
fn a_named_workload_free_delay_race_outside_the_stage_requires_the_general_route() {
    let extra = "pre Skip using v on M::Call::skip { self.phase = 0 and self.x > 1 ms }\n\
        workload W on M { weight Call::up = 1; weight Call::down = 1; weight Call::skip = 1; }";
    let world = two_phase(
        &["x"],
        &[("skip", &[])],
        extra,
        "probabilistic Race using inf on M over (c: M::Call) under W on origin \
        { long_run_fraction holds(c.phase = 0) weighted by delay >= rational(1, 2) }\n",
    );
    // The General solve owns this race; its MEC has too many free-delay choices
    // for the policy-iteration limit, so it stops without a value.
    let record = settle(&world, "Race");
    policy_iteration_stop(&world, "Race", &record);
}

#[trace("FSpec-FR-411-AC-12")]
#[test]
fn an_undefined_on_each_reset_ratio_predicate_replays_before_the_general_route() {
    let world = timed_world::world_with_mode(
        &timed_world::document(&["x"], &[]),
        PROFILES,
        &format!(
            "{}\n function q using v(x: Integer): Integer pure {{ 6 mod x }}\n\
         probabilistic Undefined using inf on M over (c: M::Call) under every scheduler \
         on each (p: M::Call) when (true) \
         {{ long_run_fraction holds(q(c.phase) = 0) weighted by delay <= rational(3, 4) }}",
            timed_world::DENSE
        ),
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let record = settle(&world, "Undefined");
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Refuted)
        ),
        "{:?}",
        record.settlement
    );
}

/// FR-875-AC-9: an `on each` activation guard that is undefined at the initial
/// position (`6 mod 0`) is the stop locus. The timed replay reproduces that
/// witness instead of refusing it for an instance that never activated.
#[trace("FR-875-AC-9")]
#[test]
fn an_undefined_on_each_activation_guard_is_the_replayed_stop_locus() {
    let world = timed_world::world_with_mode(
        &timed_world::document(&["x"], &[]),
        PROFILES,
        &format!(
            "{}\n function q using v(x: Integer): Integer pure {{ 6 mod x }}\n\
         probabilistic Undefined using inf on M over (c: M::Call) under every scheduler \
         on each (p: M::Call) when (q(p.phase) = 0) \
         {{ long_run_fraction holds(c.phase = 0) weighted by delay <= rational(3, 4) }}",
            timed_world::DENSE
        ),
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let record = settle(&world, "Undefined");
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Refuted)
        ),
        "{:?}",
        record.settlement
    );
    // The stop is the waiting instance's guard read, not a claim predicate and
    // not a guessed ratio, and it carries the guard's own cause.
    let undefined = record
        .probabilistic_counterexample
        .as_ref()
        .expect("a concrete replayed counterexample")
        .found
        .undefined()
        .expect("an undefined activation guard");
    assert_eq!(
        undefined.evaluation.site.locus,
        fsl_replay::UndefinedLocus::Activation
    );
    assert_eq!(
        undefined.evaluation.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    assert!(record.exact_probabilistic.is_none());
}

#[trace("FR-204-AC-46", "FR-920-AC-9")]
#[test]
fn a_partly_reachable_on_each_guard_cannot_reuse_an_origin_certificate() {
    // The first draw fixes late with probability 9/10 and is never sampled
    // again. Both branches then enter the same unit-delay two-phase cycle.
    let declarations = "pre Once using v on M::Call::send { self.phase = 0 }\n\
        post Chosen using v on M::Call::send { self.phase = 1 }\n\
        pre Up using v on M::Call::up { self.phase = 1 and self.x >= 1 ms }\n\
        post Upped using v on M::Call::up { self.phase = 2 and self.x = 0 ms }\n\
        pre Down using v on M::Call::down { self.phase = 2 and self.x >= 1 ms }\n\
        post Downed using v on M::Call::down { self.phase = 1 and self.x = 0 ms }\n\
        time invariant Cycle when { self.phase = 1 or self.phase = 2 } { self.x <= 1 ms }\n";
    let claims = "probabilistic Origin using inf on M over (c: M::Call) under every scheduler on origin \
        { long_run_fraction holds(c.phase = 1) weighted by delay >= rational(1, 2) }\n\
        probabilistic Each using inf on M over (c: M::Call) under every scheduler on each (q: M::Call) when (q.late) \
        { long_run_fraction holds(c.phase = 1) weighted by delay >= rational(1, 2) }\n";
    let world = retx_with(
        &[
            ("send", &["phase", "late", "x"]),
            ("up", &["phase", "x"]),
            ("down", &["phase", "x"]),
        ],
        GUARD,
        true,
        declarations,
        claims,
    );
    let origin = settle(&world, "Origin");
    assert_eq!(proved_value(&origin), ratio(1, 2));
    let each = settle(&world, "Each");
    assert_eq!(proved_value(&each), ratio(1, 2));
    assert_eq!(document(&each)["conditional"]["mode"], "optimum");
    assert!(
        !accepted(&world, "Each", &document(&origin)),
        "original activation cannot be overwritten by origin-shaped evidence"
    );
}

#[trace("FR-204-AC-42", "FR-204-AC-44", "FR-921-AC-25")]
#[test]
fn an_authored_empty_frame_operation_cannot_hide_an_unreset_age() {
    let extra = "pre Observe using v on M::Call::observe { self.phase = 0 and self.x = 2 ms }";
    let world = two_phase(
        &["x"],
        &[("observe", &[])],
        extra,
        &claim("Observe", "on origin", ">= rational(1, 2)"),
    );
    // The unreset age keeps the claim off the reset stage. The empty-frame
    // observation changes no state and adds no time, but under every
    // scheduler `up` may also fire after `observe`'s window [2, 2] closed
    // unfired. The free source cannot wait past that mandatory proposal, so
    // the claim stops unavailable instead of proving the infimum 1/2 from an
    // incomplete source (FR-204-AC-44).
    incomplete(&settle(&world, "Observe"));
}

#[trace("FR-204-AC-42", "FR-196-AC-23")]
#[test]
fn a_positive_time_full_reset_noop_remains_an_actual_macro_operation() {
    let extra = "pre Again using v on M::Call::again { self.phase = 0 and self.x = 2 ms }\n\
        post Repeated using v on M::Call::again { self.x = 0 ms }";
    let world = two_phase(
        &["x"],
        &[("again", &["x"])],
        extra,
        &claim("Again", "on origin", "<= rational(1, 2)"),
    );
    let record = settle(&world, "Again");
    assert_eq!(
        checked_value(&record),
        ratio(1, 1),
        "repeating the real operation keeps true residence forever"
    );
    assert!(numerically_checked(
        &world,
        "Again",
        &checked_document(&record)
    ));
}

#[trace("FR-204-AC-42", "FR-204-AC-44", "FR-924-AC-8")]
#[test]
fn a_schedulable_zero_time_full_reset_operation_prevents_the_stage() {
    let extra = "pre Again using v on M::Call::again { self.phase = 0 and self.x = 0 ms }\n\
        post Repeated using v on M::Call::again { self.x = 0 ms }";
    let world = two_phase(
        &["x"],
        &[("again", &["x"])],
        extra,
        &claim("Zero", "on origin", ">= rational(1, 2)"),
    );
    // The stage is prevented, and no General answer exists. Under every
    // scheduler the free identities have free windows, not given delays: `up`
    // (window after 1 ms) may fire after `again`'s window [0, 0] closed
    // unfired, UnitDelay is admissible (FR-204 "Over every scheduler, each
    // digital timed state's actions"), so the `again` cycle holds a delay exit
    // and is no time-lock (an end component with no exit is). The free source
    // races draw one proposal per identity and cannot wait past `again`'s
    // mandatory one, so the source is incomplete: the claim stops unavailable.
    // It is never Refuted 0 (FR-204-AC-44: an unproved classifier never
    // fabricates a numerical answer) and not a proved 1/2, whose hand
    // derivation needs the missing waits.
    let record = settle(&world, "Zero");
    incomplete(&record);
    assert_restricted_r_requires_general(&world, "Zero", "zero-time full reset");
}

#[trace("FR-204-AC-43", "FR-196-AC-24", "FR-921-AC-25")]
#[test]
fn one_current_draw_preserves_both_feasible_post_choices_and_idle_payoffs() {
    let package = timed_world::document(&["x"], &[("choose", &["phase", "x"])]);
    let body = format!("{}\
        pre Choose using v on M::Call::choose {{ self.phase = 0 and self.x = 1 ms }}\n\
        post Chosen using v on M::Call::choose {{ (self.phase = 1 or self.phase = 2) and self.x = 0 ms }}\n\
        time invariant Before when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
        probabilistic Lower using inf on M over (c: M::Call) under every scheduler on origin \
        {{ long_run_fraction holds(c.phase = 1) weighted by delay >= rational(1, 2) }}\n\
        probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
        {{ long_run_fraction holds(c.phase = 1) weighted by delay <= rational(1, 2) }}", timed_world::DENSE);
    let world = timed_world::world(&package, PROFILES, &body);
    for (name, value) in [("Lower", 0), ("Upper", 1)] {
        let record = settle(&world, name);
        assert_eq!(checked_value(&record), ratio(value, 1));
        let proof = checked_document(&record);
        let keys = proof["values"]
            .as_array()
            .expect("values")
            .iter()
            .map(|row| {
                let raw = URL_SAFE_NO_PAD
                    .decode(row["state"].as_str().expect("key"))
                    .expect("base64");
                serde_json::from_slice::<Value>(&raw).expect("key JSON")
            })
            .collect::<Vec<_>>();
        assert_eq!(keys.iter().filter(|key| key[5][1] == "reset").count(), 3);
        assert_eq!(
            keys.iter().filter(|key| !key[7].is_null()).count(),
            1,
            "singleton draw still has one D"
        );
        assert!(numerically_checked(&world, name, &proof));
        if name == "Lower" {
            let mut omitted = proof.clone();
            omitted["values"]
                .as_array_mut()
                .expect("values")
                .retain(|row| {
                    let raw = URL_SAFE_NO_PAD
                        .decode(row["state"].as_str().expect("key"))
                        .expect("base64");
                    let key: Value = serde_json::from_slice(&raw).expect("key JSON");
                    key[5] != json!(["delay-long-run", "reset", true])
                });
            assert!(
                !numerically_checked(&world, name, &omitted),
                "the unselected true idle post remains mandatory"
            );
        }
    }
}

#[trace("FR-204-AC-48", "FR-196-AC-26", "FR-921-AC-30", "FSpec-FR-725-AC-10")]
#[test]
fn an_unread_surviving_clock_has_the_same_exact_observed_reset_ratio() {
    let claims = format!(
        "{}{}",
        claim("Lower", "on origin", ">= rational(1, 2)"),
        claim("Upper", "on origin", "<= rational(3, 4)")
    );
    let world = two_phase(&["x", "y"], &[], "", &claims);
    for (name, value) in [("Lower", ratio(1, 2)), ("Upper", ratio(3, 4))] {
        let record = settle(&world, name);
        assert_eq!(proved_value(&record), value, "{record:#?}");
        let proof = document(&record);
        assert_eq!(
            proof["objective"]["timed"]["projection"],
            "observed-reset-position/v1"
        );
        assert!(accepted(&world, name, &proof));
        for key in document_keys(&proof) {
            let clocks = key[4][1][4].as_array().expect("region clocks");
            assert_eq!(clocks.len(), 1);
            assert_eq!(clocks[0][0][1], "x");
        }
        let mut literal = proof.clone();
        literal["objective"]["timed"]["projection"] = json!("reset-position/v1");
        assert!(
            !accepted(&world, name, &literal),
            "literal reset still scans unreset y"
        );
    }
}

#[trace("FR-204-AC-48", "FR-196-AC-26", "FR-921-AC-30", "FSpec-FR-725-AC-12")]
#[test]
fn observed_reset_membership_excludes_an_unread_fully_reset_clock() {
    let extra = "post UpZ using v on M::Call::up { self.z = 0 ms }\n\
        post DownZ using v on M::Call::down { self.z = 0 ms }";
    let world = two_phase(
        &["x", "y", "z"],
        &[],
        extra,
        &claim("Upper", "on origin", "<= rational(3, 4)"),
    );
    let record = settle(&world, "Upper");
    assert_eq!(proved_value(&record), ratio(3, 4), "{record:#?}");
    let proof = document(&record);
    assert!(accepted(&world, "Upper", &proof));
    let keys = document_keys(&proof);
    for key in &keys {
        let clocks = key[4][1][4].as_array().expect("region clocks");
        assert_eq!(clocks.len(), 1);
        assert_eq!(clocks[0][0][1], "x");
    }
    let mut extra_root = keys
        .into_iter()
        .find(|key| key[5][1] == "reset")
        .expect("reset root");
    let mut omitted_root = extra_root.clone();
    omitted_root[4][1][4] = json!([]);
    omitted_root[4][1][7] = json!([]);
    let mut z = extra_root[4][1][4][0].clone();
    z[0][1] = json!("z");
    z[1] = json!("0");
    z[2] = json!("1");
    z[3] = json!("0");
    extra_root[4][1][4].as_array_mut().unwrap().push(z);
    extra_root[4][1][7].as_array_mut().unwrap().push(json!("0"));
    for bad_root in [extra_root, omitted_root] {
        let mut forged = proof.clone();
        forged["values"].as_array_mut().unwrap().push(json!({
            "state": URL_SAFE_NO_PAD.encode(serde_json::to_vec(&bad_root).unwrap()),
            "value": {"numerator":"3", "denominator":"4"}
        }));
        forged["values"].as_array_mut().unwrap().sort_by_key(|row| {
            URL_SAFE_NO_PAD
                .decode(row["state"].as_str().unwrap())
                .unwrap()
        });
        fsl_replay::read_reset_long_run_probability_certificate(
            &serde_json::to_vec(&forged).unwrap(),
            limits(),
            &Cancel::new(),
        )
        .expect("the forged key is structurally well formed");
        assert!(
            !accepted(&world, "Upper", &forged),
            "extra z or omitted observed x is outside the derived quotient"
        );
    }
}

// The true phase lasts (1, 3] ms and the false phase lasts exactly 1 ms.
// The extra ages and their presence do not affect either guard or phase post,
// so the original initial lower envelope is inf(t / (t + 1)) = 1/2.
fn assert_general_lower_half(world: &World, name: &str, fixture: &str) {
    let record = settle(world, name);
    assert_general_lower_half_record(world, name, fixture, &record);
}

fn assert_general_lower_half_record(
    world: &World,
    name: &str,
    fixture: &str,
    record: &AnalyzeRecord,
) {
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Proved { .. })
        ),
        "{fixture}: expected an exact General proof, got {:?}",
        record.terminal().map(|terminal| terminal.value())
    );
    assert_eq!(proved_value(record), ratio(1, 2), "{fixture}");
    let proof = document(record);
    assert_eq!(proof["objective"]["timed"]["route"], "region", "{fixture}");
    assert_eq!(
        proof["objective"]["timed"]["projection"], "region-corner-envelope/v1",
        "{fixture}"
    );
    let checked = super::general_source_oracles::general_check(world, name, &proof);
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{fixture}: independent General acceptance, got {:?}",
        checked.as_ref().err()
    );

    assert_restricted_r_requires_general(world, name, fixture);
}

fn assert_restricted_r_requires_general(world: &World, name: &str, fixture: &str) {
    // Supply a well-formed restricted-R candidate with this exact claim
    // identity. The independent source premise scan must reject it before
    // any transported numerical rows can establish an R reduction.
    let reference = two_phase(
        &["x"],
        &[],
        "",
        &claim(name, "on origin", ">= rational(1, 2)"),
    );
    let reference = document(&settle(&reference, name));
    let cancel = Cancel::new();
    let original = request(world, name);
    let document_limits = fsl_replay::ProbabilityDocumentLimits::for_exact(
        &original.limits,
        original.subject.simulation.meter,
    );
    let mut restricted = fsl_replay::read_reset_long_run_probability_certificate(
        &serde_json::to_vec(&reference).unwrap(),
        document_limits,
        &cancel,
    )
    .expect("the reference has an honest restricted-R document");
    restricted.certificate.identity = claim_identity(
        world
            .package
            .graph()
            .probabilistic_model()
            .claim(name)
            .expect("the original claim"),
    )
    .expect("the original claim identity");
    for projection in [
        fsl_replay::ResetLongRunProjection::Reset,
        fsl_replay::ResetLongRunProjection::ObservedReset,
    ] {
        restricted.projection = projection;
        let bytes = fsl_replay::write_reset_long_run_probability_certificate(
            &restricted,
            document_limits,
            &cancel,
        )
        .expect("a closed restricted-R candidate");
        let candidate = serde_json::from_slice(&bytes).expect("the native R writer emits JSON");
        let checked = super::general_source_oracles::general_check(world, name, &candidate);
        assert!(
            matches!(checked.as_ref(), Err(ProbabilityDocumentError::Build(issue))
                if matches!(issue.as_ref(), fsl_replay::ExactProbBuildIssue::RegionNotBuilt(
                    fsl_eval::simulation::model::RegionCause::DelayWeightedFraction))),
            "{fixture}: {projection:?} must require General, got {:?}",
            checked.as_ref().err()
        );
    }
}

#[trace(
    "FR-204-AC-48",
    "FR-921-AC-30",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-10",
    "FSpec-FR-725-AC-16"
)]
#[test]
fn an_observed_surviving_clock_still_requires_the_general_route() {
    let world = two_phase(
        &["x", "y"],
        &[],
        "pre ObserveY using v on M::Call::up { self.y >= 0 ms }",
        &claim("Observed", "on origin", ">= rational(1, 2)"),
    );
    assert_general_lower_half(&world, "Observed", "observed surviving y");
}

#[trace("FR-204-AC-45", "FR-921-AC-30", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn unestablished_presence_and_aggregate_masks_keep_the_general_route() {
    let base = two_phase(
        &["x", "y", "v"],
        &[],
        "",
        &claim("Lower", "on origin", ">= rational(1, 2)"),
    );
    let header = timed_world::unit_text(timed_world::PACKAGE, PROFILES, "");
    let body = std::str::from_utf8(&base.extra.unit)
        .unwrap()
        .strip_prefix(&header)
        .unwrap();
    let mut optional: Value = serde_json::from_slice(&base.documents.document).unwrap();
    optional["types"][1]["fields"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|field| field["name"] == "v")
        .unwrap()["presence"] = json!("optional");
    let optional = timed_world::world(&serde_json::to_vec(&optional).unwrap(), PROFILES, body);
    let mut aggregate: Value = serde_json::from_slice(&timed_world::timers_document(
        1,
        &[
            ("up", &["phase", "x", "ts"]),
            ("down", &["phase", "x", "ts"]),
        ],
    ))
    .unwrap();
    aggregate["types"][1]["fields"]
        .as_array_mut()
        .unwrap()
        .push(timed_world::wire_field("x", "ix://filament/native/Clock"));
    let timer =
        json!({"record":{"type":timed_world::ident("Timer"),"fields":{"n":{"integer":"0"}}}});
    let aggregate = timed_world::world_holding(
        &serde_json::to_vec(&aggregate).unwrap(),
        PROFILES,
        body,
        &json!({"ts":{"sequence":[timer]}}),
    );
    assert_general_lower_half(&optional, "Lower", "optional v");

    // The complete aggregate source is built within its working ceiling and
    // then stops at the policy-iteration limit of the General solve. A known
    // hand-derived ratio must not turn that bounded run into a proof.
    let record = settle(&aggregate, "Lower");
    let terminal = record.terminal().expect("aggregate timer clock settles");
    policy_iteration_stop(&aggregate, "Lower", &record);
    assert!(
        record.exact_probabilistic.is_none(),
        "aggregate timer clock: no accepted exact value"
    );
    assert!(
        terminal.exact_certificate_document().is_none(),
        "aggregate timer clock: no completed certificate"
    );
    assert_restricted_r_requires_general(&aggregate, "Lower", "aggregate timer clock");
}

#[trace("FR-204-AC-42", "FR-921-AC-25")]
#[test]
fn colliding_collection_clock_slots_require_the_general_route() {
    let document = timed_world::timers_document(2, &[]);
    let timer = |n: &str| json!({"record":{"type":timed_world::ident("Timer"),"fields":{"n":{"integer":n}}}});
    let world = timed_world::world_holding(
        &document,
        PROFILES,
        &format!(
            "{}{}",
            timed_world::DENSE,
            claim("Slots", "on origin", ">= rational(1, 2)")
        ),
        &json!({"ts":{"sequence":[timer("0"),timer("1")]}}),
    );
    incomplete(&settle(&world, "Slots"));
}

#[trace("FR-921-AC-25", "FR-196-AC-25")]
#[test]
fn clock_parameter_choices_keep_both_full_selector_identities() {
    let mut package: Value = serde_json::from_slice(&timed_world::document(
        &["x", "y"],
        &[("choose", &["x", "y"])],
    ))
    .expect("package JSON");
    package["types"][1]["operations"][0]["params"] = json!([{
        "identity":timed_world::ident("Call/choose/c"),"name":"c",
        "typeRef":"ix://filament/native/Clock","presence":"required","nullable":false,
        "defaultKind":"none","multiplicity":{"lower":1,"upper":1,"ordered":false,"unique":true},
        "origin":{"source":{"sourceIdentity":timed_world::ident("spec"),"path":"spec.fspec","startLine":1,"startColumn":1}},
    }]);
    let body = format!(
        "{}\
        pre Choose using v on M::Call::choose {{ c >= 1 ms }}\n\
        post Chosen using v on M::Call::choose {{ self.x = 0 ms and self.y = 0 ms }}\n\
        time invariant Bound when {{ true }} {{ self.x <= 2 ms }}\n\
        probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
        {{ long_run_fraction holds(true) weighted by delay <= rational(1, 2) }}",
        timed_world::DENSE
    );
    let world = timed_world::world(
        &serde_json::to_vec(&package).expect("JSON"),
        PROFILES,
        &body,
    );
    let record = settle(&world, "Upper");
    assert_eq!(checked_value(&record), ratio(1, 1));
    let proof = checked_document(&record);
    assert!(numerically_checked(&world, "Upper", &proof));
    let mut selectors = std::collections::BTreeSet::new();
    let mut boundary_rows = Vec::new();
    for (index, row) in proof["values"]
        .as_array()
        .expect("values")
        .iter()
        .enumerate()
    {
        let bytes = URL_SAFE_NO_PAD
            .decode(row["state"].as_str().expect("key"))
            .expect("base64");
        let key: Value = serde_json::from_slice(&bytes).expect("JSON");
        if key[5][1] == "endpoint" && key[7].is_null() {
            selectors.insert(serde_json::to_string(&key[5][4]).expect("identity"));
            boundary_rows.push(index);
        }
    }
    assert_eq!(
        selectors.len(),
        2,
        "both x/y scheduled choices survive before the draw"
    );
    let mut missing = proof.clone();
    missing["values"]
        .as_array_mut()
        .expect("values")
        .remove(boundary_rows[0]);
    assert!(
        !numerically_checked(&world, "Upper", &missing),
        "source coverage requires both selectors"
    );
}

#[trace("FR-204-AC-43", "FR-921-AC-24")]
#[test]
fn a_newly_present_reset_clock_uses_authenticated_timed_action_context() {
    let mut package: Value =
        serde_json::from_slice(&timed_world::document(&["x", "v"], &[("set", &["x", "v"])]))
            .expect("package JSON");
    let fields = package["types"][1]["fields"]
        .as_array_mut()
        .expect("fields");
    fields
        .iter_mut()
        .find(|field| field["name"] == "v")
        .expect("v")["presence"] = json!("optional");
    let body = format!("{}\
        pre CanSet using v on M::Call::set {{ self.x = 1 ms }}\n\
        post Setted using v on M::Call::set {{ self.x = 0 ms and self.v = 0 ms and present(self.v) }}\n\
        time invariant Bound when {{ true }} {{ self.x <= 1 ms }}\n\
        probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
        {{ long_run_fraction holds(true) weighted by delay >= rational(1, 2) }}", timed_world::DENSE);
    let world = timed_world::world(
        &serde_json::to_vec(&package).expect("JSON"),
        PROFILES,
        &body,
    );
    let system = world.system();
    let timed = fsl_eval::simulation::model::TimedSystem::new(&system, "M").expect("timed");
    let initial = timed
        .initial()
        .expect("the fixture native initial domain constructs");
    assert!(!initial.is_empty());
    let mut saw_absent = false;
    for state in &initial {
        let v = timed
            .places()
            .iter()
            .find(|place| {
                timed
                    .model()
                    .clock(place.clock())
                    .is_some_and(|clock| clock.name() == "v")
            })
            .expect("v place");
        saw_absent |= !timed.live(v, state.discrete());
        // Ordinary data actions keep their existing fail-closed treatment
        // of a post-presence read without authenticated timed context.
        let ordinary = system
            .actions(state.discrete())
            .expect_err("unqualified post-presence evaluation remains fail closed");
        assert_eq!(
            ordinary.cause,
            filament_semantic_value::catalog::CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken"
            )
        );
        assert_eq!(ordinary.limit, None);
        let actions = timed
            .actions_with_cancel(state.discrete(), &Cancel::new())
            .expect("timed expansion")
            .expect("decided");
        assert_eq!(actions.len(), 1);
        let posts = &actions[0].draws[0].successors;
        assert!(!posts.is_empty());
        assert!(posts.iter().all(|(_, post)| timed.live(v, post)));
    }
    assert!(saw_absent, "the source really creates a newly live clock");
    let record = settle(&world, "Upper");
    assert_eq!(proved_value(&record), ratio(1, 1));
    assert!(accepted(&world, "Upper", &document(&record)));
}

#[trace("FR-204-AC-45")]
#[test]
fn reset_ratio_limits_stop_at_the_actual_source_or_expansion_phase() {
    let world = two_phase(
        &["x"],
        &[],
        "",
        &claim("Upper", "on origin", "<= rational(3, 4)"),
    );
    let engines = Engines::fsl().expect("engines");
    for (setting, expected) in [
        (0, ModelCheckLimit::ExactProbMaxStates),
        (1, ModelCheckLimit::ExactProbMaxTransitions),
        (2, ModelCheckLimit::CertificateMaxWorkingBytes),
        (3, ModelCheckLimit::ExactProbMaxRationalBits),
        (4, ModelCheckLimit::ExactProbMaxClocks),
    ] {
        let mut input = request(&world, "Upper");
        match setting {
            0 => input.limits.model.limits.max_states = 1,
            1 => input.limits.model.limits.max_transitions = 1,
            2 => input.limits.document.storage_bytes = 1,
            3 => input.limits.max_rational_bits = 1,
            4 => input.limits.max_clocks = 0,
            _ => unreachable!(),
        }
        let analysis_request = input;
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(RequestIndex::new(0), analysis_request);
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let record = analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0);
        assert!(
            matches!(record.terminal().expect("terminal").value(),
            TerminalValue::Incomplete(IncompleteCause::LimitReached { limit, .. }) if *limit == expected),
            "setting {setting}: {record:#?}"
        );
        assert!(record.exact_probabilistic.is_none());
    }
}

/// FR-204 "Time-locks": an unproved or strict unreachable lock boundary is never
/// made a terminal state, whether or not the model has other operations. The
/// model has two: `Stay` (enabled on `[1, 2) ms`, resets `x`) and `Go`, whose
/// phase 1 enables no operation. There time only approaches the strict bound
/// 3 ms. A run that goes to phase 1 never lets time diverge, so it is no
/// behaviour (FSpec FR-416) and no locked endpoint with payoff 0 may stand in
/// for it: the claim has no fabricated numerical answer and stops with the
/// route unavailable, as for an operation-free model. (The closed bound
/// `x <= 3 ms`, a locked terminal of payoff 0, is the `<=` half of
/// `an_unreached_strict_boundary_is_not_a_flow_to_lock`.)
#[trace("FR-204-AC-44")]
#[test]
fn a_strict_boundary_in_a_state_with_no_operation_is_not_a_flow_to_lock() {
    let package = timed_world::document(&["x"], &[("stay", &["x"]), ("go", &["phase", "x"])]);
    let body = format!(
        "{}\
        pre Stay using v on M::Call::stay {{ self.phase = 0 and self.x >= 1 ms and self.x < 2 ms }}\n\
        post Stayed using v on M::Call::stay {{ self.x = 0 ms }}\n\
        pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
        post Went using v on M::Call::go {{ self.phase = 1 and self.x = 0 ms }}\n\
        time invariant Waiting when {{ self.phase = 0 }} {{ self.x <= 2 ms }}\n\
        time invariant Stuck when {{ self.phase = 1 }} {{ self.x < 3 ms }}\n\
        probabilistic Lower using inf on M over (c: M::Call) under every scheduler on origin \
        {{ long_run_fraction holds(true) weighted by delay >= rational(1, 2) }}",
        timed_world::DENSE
    );
    let world = timed_world::world(&package, PROFILES, &body);
    incomplete(&settle(&world, "Lower"));
}

#[trace("FR-204-AC-44", "FR-921-AC-25")]
#[test]
fn an_unreached_strict_boundary_is_not_a_flow_to_lock() {
    let package = timed_world::document(&["x"], &[("tick", &["x"])]);
    let mut strict_proof = None;
    let mut strict_world = None;
    for (invariant, expected) in [("<", 1), ("<=", 0)] {
        let body = format!(
            "{}\
            pre Tick using v on M::Call::tick {{ self.x >= 1 ms and self.x < 3 ms }}\n\
            post Ticked using v on M::Call::tick {{ self.x = 0 ms }}\n\
            time invariant Bound when {{ true }} {{ self.x {invariant} 3 ms }}\n\
            probabilistic Lower using inf on M over (c: M::Call) under every scheduler on origin \
            {{ long_run_fraction holds(true) weighted by delay >= rational(1, 2) }}",
            timed_world::DENSE
        );
        let world = timed_world::world(&package, PROFILES, &body);
        let record = settle(&world, "Lower");
        assert_eq!(checked_value(&record), ratio(expected, 1));
        let proof = checked_document(&record);
        assert!(numerically_checked(&world, "Lower", &proof));
        let has_lock = proof["values"]
            .as_array()
            .expect("values")
            .iter()
            .any(|row| {
                let bytes = URL_SAFE_NO_PAD
                    .decode(row["state"].as_str().expect("key"))
                    .expect("base64");
                let key: Value = serde_json::from_slice(&bytes).expect("JSON");
                key[5][1] == "stop"
            });
        assert_eq!(has_lock, invariant == "<=");
        if invariant == "<" {
            strict_proof = Some(proof);
            strict_world = Some(world);
        }
    }
    let world = strict_world.expect("strict source");
    let mut forged = strict_proof.expect("strict proof");
    let root_bytes = forged["values"]
        .as_array()
        .expect("values")
        .iter()
        .find_map(|row| {
            let bytes = URL_SAFE_NO_PAD.decode(row["state"].as_str()?).ok()?;
            let key: Value = serde_json::from_slice(&bytes).ok()?;
            (key[5][1] == "reset").then_some(bytes)
        })
        .expect("source reset root");
    let root: Value = serde_json::from_slice(&root_bytes).expect("root");
    let source = fsl_replay::ProbabilityProductKey::from_canonical_bytes(root_bytes);
    let region = &root[4][1];
    // Construct a structurally valid physical point x=3 through the shared
    // encoder. Only the original strict source makes this lock unreachable.
    let lock = fsl_replay::RegionKey {
        binding: (!root[1].is_null()).then(|| root[1].clone()),
        discrete: region[1].clone(),
        unit: region[2].clone(),
        scale: region[3]
            .as_str()
            .expect("scale")
            .parse()
            .expect("scale integer"),
        clocks: vec![fsl_replay::RegionClock {
            identity: region[4][0][0].clone(),
            cap: region[4][0][2]
                .as_str()
                .expect("cap")
                .parse()
                .expect("cap integer"),
            place: fsl_replay::ClockPlace::Integer(3),
        }],
        claim_clocks: Vec::new(),
        tail: fsl_replay::DigitalTail::Running,
        monitor: Some(
            fsl_replay::ResetLongRunControl::StopLock { held: true, source }
                .to_json()
                .expect("control")
                .into(),
        ),
        accumulator: None,
        pending: None,
        corner: Some(fsl_replay::Corner {
            coordinates: vec![3],
            ticks_per_unit: 1,
        }),
    }
    .encode()
    .expect("well-formed physical boundary key");
    forged["values"].as_array_mut().expect("values").push(json!({
        "state":URL_SAFE_NO_PAD.encode(lock.as_bytes()), "value":{"numerator":"0","denominator":"1"}
    }));
    forged["values"]
        .as_array_mut()
        .expect("values")
        .sort_by_key(|row| {
            URL_SAFE_NO_PAD
                .decode(row["state"].as_str().expect("key"))
                .expect("base64")
        });
    assert!(
        !accepted(&world, "Lower", &forged),
        "an excluded limit is never an actual L row"
    );

    let no_operations = timed_world::world(
        &timed_world::document(&["x"], &[]),
        PROFILES,
        &format!(
            "{}\n time invariant Excluded when {{ true }} {{ self.x < 3 ms }}\n{}",
            timed_world::DENSE,
            claim("NoReset", "on origin", ">= rational(1, 2)")
        ),
    );
    incomplete(&settle(&no_operations, "NoReset"));
}

#[trace("FR-204-AC-41", "FR-199-AC-2", "FR-199-AC-6")]
#[test]
fn unit_reward_and_position_twins_differ_from_physical_residence_weight() {
    // Erasing residence constraints leaves the same alternating phase graph.
    // Both actual-operation positions and declared unit rewards weigh it 1/2.
    let package = timed_world::document(&[], &[("up", &["phase"]), ("down", &["phase"])]);
    let body = "pre Up using v on M::Call::up { self.phase = 0 }\n\
        post Upped using v on M::Call::up { self.phase = 1 }\n\
        pre Down using v on M::Call::down { self.phase = 1 }\n\
        post Downed using v on M::Call::down { self.phase = 0 }\n\
        reward cost on Call::up = 1;\nreward cost on Call::down = 1;\n\
        probabilistic Positions using inf on M over (c: M::Call) under every scheduler on origin \
        { long_run_fraction holds(c.phase = 0) <= rational(3, 5) }\n\
        probabilistic Rewards using inf on M over (c: M::Call) under every scheduler on origin \
        { long_run_fraction holds(c.phase = 0) weighted by cost <= rational(3, 5) }";
    let world = timed_world::world(&package, PROFILES, body);
    for name in ["Positions", "Rewards"] {
        assert_eq!(proved_value(&settle(&world, name)), ratio(1, 2));
    }
    let timed = two_phase(
        &["x"],
        &[],
        "",
        &claim("Delay", "on origin", "<= rational(3, 5)"),
    );
    let record = settle(&timed, "Delay");
    assert!(is_refuted(&record));
    assert_eq!(refuted_ratio_value(&record), ratio(3, 4));
}

#[trace("FR-204-AC-45")]
#[test]
fn reset_ratio_cancellation_keeps_its_cause_at_actual_construction_polls() {
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Arc, OnceLock};

    let world = two_phase(
        &["x"],
        &[],
        "",
        &claim("Upper", "on origin", "<= rational(3, 4)"),
    );
    let engines = Engines::fsl().expect("engines");
    let run = |cancel: &Cancel| {
        let analysis_request = request(&world, "Upper");
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(RequestIndex::new(0), analysis_request);
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![item],
            cancel,
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0)
    };
    let live = Cancel::new();
    let _counting = live.count_charges();
    assert_eq!(proved_value(&run(&live)), ratio(3, 4));
    let total = live.charges();
    assert!(
        total > 10,
        "the actual source/solve/check path polls cancellation"
    );
    let cause = filament_exact::CancelCause::Requested;
    let mut interrupted_after_entry = false;
    for at in [1, total / 4, total / 2, total.saturating_sub(1)] {
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let polls = Arc::new(AtomicU32::new(0));
        let seen = Arc::clone(&polls);
        let cancel = Cancel::observing(move || {
            if seen.fetch_add(1, Ordering::Relaxed) + 1 == at {
                weak.upgrade()
                    .expect("live run")
                    .get()
                    .expect("initialized token")
                    .cancel(cause);
            }
        });
        slot.set(cancel.clone()).expect("initialized once");
        let record = run(&cancel);
        match record.terminal().expect("terminal").value() {
            TerminalValue::Incomplete(IncompleteCause::Cancelled { source }) => {
                assert_eq!(*source, cause);
                interrupted_after_entry |= at > 1;
            }
            TerminalValue::Proved { .. } => assert_eq!(proved_value(&record), ratio(3, 4)),
            other => panic!("cancel at poll {at}/{total}: {other:?}"),
        }
    }
    assert!(
        interrupted_after_entry,
        "a genuine in-construction cut must stop before a numerical verdict"
    );
}

#[trace("FR-204-AC-45", "FR-921-AC-29")]
#[test]
fn original_guard_and_action_evaluations_share_work_and_cancellation() {
    use fsl_eval::simulation::model::{ClauseOutcome, TimedStop, TimedSystem};
    use fsl_eval::simulation::ExpansionLimit;

    let world = two_phase(
        &["x"],
        &[],
        "",
        &claim("Upper", "on origin", "<= rational(3, 4)"),
    );
    let system = world.system();
    for guard in [true, false] {
        let cancel = Cancel::new();
        let warm_scope = filament_exact::WorkScope::new(world.request().meter);
        let warm = system
            .scoped_probability_worker(warm_scope.clone(), &cancel)
            .expect("worker");
        let warm_timed = TimedSystem::new(&warm, "M").expect("timed worker");
        let warm_state = warm_timed
            .initial()
            .expect("the fixture native initial domain constructs")
            .remove(0);
        let before = warm_scope.consumed_work();
        if guard {
            let expanded = warm_timed
                .guarded_expansion(warm_state.discrete())
                .expect("guarded expansion");
            assert!(expanded.undefined.is_none() && expanded.refused.is_none());
        } else {
            assert!(!warm_timed
                .actions_with_cancel(warm_state.discrete(), &cancel)
                .expect("actions")
                .expect("decided")
                .is_empty());
        }
        let cost = warm_scope.consumed_work().saturating_sub(before);
        assert!(
            cost > 0,
            "original evaluation, not only graph/key work, spends the shared scope"
        );
        let mut accounting = world.request().meter;
        accounting.work_units = before.saturating_add(cost.saturating_mul(2));
        let scope = filament_exact::WorkScope::new(accounting);
        let worker = system
            .scoped_probability_worker(scope.clone(), &Cancel::new())
            .expect("bounded worker");
        let timed = TimedSystem::new(&worker, "M").expect("timed");
        let state = timed
            .initial()
            .expect("the fixture native initial domain constructs")
            .remove(0);
        let mut stopped = false;
        for _ in 0..8 {
            if guard {
                match timed.guarded_expansion(state.discrete()) {
                    Err(TimedStop::Expansion(stop)) => {
                        assert_eq!(
                            stop.limit,
                            Some(ExpansionLimit::EvaluationMeter(
                                filament_exact::LimitKind::WorkUnits
                            ))
                        );
                        stopped = true;
                    }
                    Ok(expanded) => {
                        if let Some(finding) = expanded.refused {
                            assert!(
                                matches!(finding.refused_evaluation(), Some(ClauseOutcome::Incomplete(incomplete))
                                if incomplete.limit_kind == filament_exact::LimitKind::WorkUnits)
                            );
                            stopped = true;
                        }
                    }
                    other => panic!("original guard stop: {other:?}"),
                }
            } else {
                match timed.actions_with_cancel(state.discrete(), &Cancel::new()) {
                    Err(stop) => {
                        assert_eq!(
                            stop.limit,
                            Some(ExpansionLimit::EvaluationMeter(
                                filament_exact::LimitKind::WorkUnits
                            ))
                        );
                        stopped = true;
                    }
                    Ok(Ok(_)) => {}
                    other => panic!("original action must retain its work stop: {other:?}"),
                }
            }
            if stopped {
                break;
            }
        }
        assert!(
            stopped,
            "repeated original evaluations cannot get fresh work allowances"
        );
        assert!(scope.consumed_work() <= accounting.work_units);

        cancel.cancel(filament_exact::CancelCause::Requested);
        if guard {
            match warm_timed.guarded_expansion(warm_state.discrete()) {
                Ok(expanded) => assert!(expanded.refused.is_some()),
                Err(TimedStop::Expansion(stop)) => assert_eq!(
                    stop.limit,
                    Some(ExpansionLimit::EvaluationMeter(
                        filament_exact::LimitKind::WorkUnits
                    ))
                ),
                other => panic!("original guard cancellation: {other:?}"),
            }
        } else {
            assert!(warm_timed
                .actions_with_cancel(warm_state.discrete(), &cancel)
                .is_err());
        }
        assert_eq!(
            cancel.tripped(),
            Some(filament_exact::CancelCause::Requested)
        );
    }
}

#[trace("FR-921-AC-24", "FR-921-AC-29")]
#[test]
fn mismatched_source_metadata_precedes_scoped_worker_evaluation() {
    let cheap = two_phase(
        &["x"],
        &[],
        "",
        &claim("Upper", "on origin", "<= rational(3, 4)"),
    );
    let record = settle(&cheap, "Upper");
    let mut offered = fsl_replay::read_reset_long_run_probability_certificate(
        record
            .terminal()
            .expect("terminal")
            .exact_certificate_document()
            .expect("document"),
        limits(),
        &Cancel::new(),
    )
    .expect("typed document");
    let rewards = (0..96)
        .map(|index| format!("reward audit{index} on Call::up = 1 + 1;\n"))
        .collect::<String>();
    let world = two_phase(
        &["x"],
        &[],
        &rewards,
        &claim("Upper", "on origin", "<= rational(3, 4)"),
    );
    let system = world.system();
    let mut small = world.request().meter;
    small.work_units = 32;
    let factory_scope = filament_exact::WorkScope::new(small);
    assert!(
        matches!(system.scoped_probability_worker(factory_scope, &Cancel::new()),
        Err(fsl_eval::simulation::model::ProbabilityAdmissionFailure::Evaluation(incomplete))
        if incomplete.limit_kind == filament_exact::LimitKind::WorkUnits),
        "the real reward-admitting factory cannot fit in the metadata-only padding"
    );
    let claim = world
        .package
        .graph()
        .probabilistic_model()
        .claim("Upper")
        .expect("claim");
    let item = claim_identity(claim).expect("identity");
    offered.certificate.identity = item.clone();
    offered.certificate.optimization = fsl_replay::LongRunOptimization::Minimum;
    offered.certificate.values.clear();
    offered.certificate.components.clear();
    offered.certificate.predicate_states.clear();
    offered.ranking.clear();
    offered.policy.clear();
    offered.realization = fsl_replay::ResetLongRunRealization::Fixed;
    let bytes = fsl_replay::write_reset_long_run_probability_certificate(
        &offered,
        limits(),
        &Cancel::new(),
    )
    .expect("wire");
    let mut bound = limits();
    bound.accounting.work_units = u64::try_from(bytes.len()).expect("small document") + 32;
    let scope = filament_exact::WorkScope::new(bound.accounting);
    let result = world.checker().check_document_as_with_work_scope(
        world.package.graph().probabilistic_model().claims(),
        &item,
        &bytes,
        fsl_replay::CertificateRole::Claim,
        bound,
        &Cancel::new(),
        &scope,
    );
    assert!(
        matches!(result, Err(ProbabilityDocumentError::OptimizationMismatch)),
        "{result:?}"
    );
    assert!(scope.consumed_work() <= bound.accounting.work_units);
}

#[trace("FR-203-AC-33")]
#[test]
fn an_undefined_reset_ratio_predicate_replays_before_a_numerical_verdict() {
    let world = timed_world::world_with_mode(
        &timed_world::document(&["x"], &[]),
        PROFILES,
        &format!(
            "{}\n function q using v(x: Integer): Integer pure {{ 6 mod x }}\n\
         probabilistic Undefined using inf on M over (c: M::Call) under every scheduler on origin \
         {{ long_run_fraction holds(q(c.phase) = 0) weighted by delay <= rational(3, 4) }}",
            timed_world::DENSE
        ),
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let record = settle(&world, "Undefined");
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Refuted)
        ),
        "{:?}",
        record.settlement
    );
    let undefined = record
        .probabilistic_counterexample
        .as_ref()
        .expect("a concrete replayed counterexample")
        .found
        .undefined()
        .expect("an undefined predicate, not a guessed ratio");
    assert_eq!(
        undefined.evaluation.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    assert!(record.exact_probabilistic.is_none());
}
