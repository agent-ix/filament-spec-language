// SPDX-License-Identifier: AGPL-3.0-or-later
//! Five request routes over the filament-examples `rover`, `architecture`
//! and `parts-saga` inputs that once settled `internal-failure`
//! (`runtime_invariant`, exit 30) on valid input. Each now settles the result
//! or refusal its owning requirement names.
//!
//! The inputs are copied from filament-examples into
//! `fsl-command/tests/fixtures/internal-failure-routes`; each request names
//! its model, program and documents relative to its own file.

use std::path::{Path, PathBuf};

use filament_exact::Cancel;
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, CommandLimits, RunLimits};
use fsl_foundation::SettingName;
use fsl_replay::Operation;
use ix_trace_rs::trace;
use serde_json::Value;

use super::Outcome;

/// The request fixture `relative` under the route fixtures directory.
fn fixture(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/internal-failure-routes")
        .join(relative)
}

/// `fsl analyze <path>` with each `--limit name=value` in `settings`.
fn analyze_with(path: &Path, settings: &[(&str, u64)]) -> Outcome {
    let mut caller = CommandLimits::analyze();
    for (name, value) in settings {
        let name = SettingName::from_name(name).expect("a published setting name");
        caller
            .set(name, *value)
            .expect("analyze exposes the setting");
    }
    match command::analyze_with_providers_and_limits(
        path,
        RunLimits::default(),
        &caller,
        &crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
    ) {
        Ok(result) => Outcome::from_value(result.value.as_value(), result.exit_code),
        Err(error) => Outcome::refusal(&error, Operation::Analyze),
    }
}

/// `fsl prove <path>` with the driver's defaults.
fn prove(path: &Path) -> Outcome {
    match command::prove(path, &crate::negotiation::Fr290, &Cancel::new()) {
        Ok(result) => Outcome::from_value(&result.outcome.as_json(), result.exit_code),
        Err(error) => Outcome::refusal(&error, Operation::Prove),
    }
}

/// The item settling `claim`.
fn item<'a>(outcome: &'a Outcome, claim: &str) -> &'a Value {
    outcome.document["items"]
        .as_array()
        .and_then(|items| items.iter().find(|item| item["claim_name"] == claim))
        .unwrap_or_else(|| panic!("no {claim} item: {}", outcome.document))
}

/// No item and no whole-request diagnostic of `outcome` is an internal
/// failure, and the run does not exit 30.
fn assert_no_internal_failure(outcome: &Outcome) {
    let document = &outcome.document;
    assert_ne!(outcome.exit, 30, "{document}");
    assert_ne!(document["category"], "internal-failure", "{document}");
    for item in document["items"].as_array().into_iter().flatten() {
        assert_ne!(item["category"], "internal-failure", "{item}");
        assert_ne!(
            item["record"]["cause"]["code"], "runtime_invariant",
            "{item}"
        );
    }
}

/// FR-125-AC-4, FR-126: the rover `SampleIsDeterministic` step relation over a
/// subject with no initial state (the request supplies no documents) settles
/// `inconclusive`, `no-initial-state`, before any state is explored.
#[test]
#[trace("FR-125-AC-4")]
fn analyze_relation_without_initial_state_is_inconclusive_no_initial_state() {
    let outcome = analyze_with(
        &fixture("rover/requests/hyperproperties/sample-is-deterministic.json"),
        &[],
    );
    assert_no_internal_failure(&outcome);
    super::assert_outcome_schema(&outcome.document);
    let relation = item(&outcome, "SampleIsDeterministic");
    assert_eq!(relation["record"]["result"], "inconclusive", "{relation}");
    assert_eq!(
        relation["record"]["cause"]["kind"], "no-initial-state",
        "{relation}"
    );
}

/// FR-741-AC-6, FSpec FR-408-AC-8: the architecture example's sampled
/// availability claim under `clopper-pearson` draws its 92,104 samples and
/// then needs more cumulative clause work for the exact binomial tails than
/// `accounting.work_units` allows. The item settles `incomplete`,
/// `LimitReached{work_units, B, accounting.work_units}` with the published
/// default and with a caller bound alike; under a bound that pays for the
/// tails the method runs and measures the claim.
#[test]
#[trace("FR-741-AC-6", "FSpec-FR-408-AC-8")]
fn analyze_clopper_pearson_beyond_the_work_allowance_is_limit_reached() {
    let request = fixture("architecture/requests/availability-sampled-clopper-pearson.json");
    for (settings, bound) in [
        (&[][..], 1_000_000_u64),
        (&[("accounting.work_units", 2_000_000_u64)][..], 2_000_000),
    ] {
        let outcome = analyze_with(&request, settings);
        assert_no_internal_failure(&outcome);
        super::assert_outcome_schema(&outcome.document);
        let claim = item(&outcome, "CheckoutAvailable");
        assert_eq!(claim["record"]["result"], "incomplete", "{claim}");
        assert_eq!(claim["record"]["cause"]["kind"], "limit-reached", "{claim}");
        assert_eq!(claim["record"]["cause"]["limit"], "work_units", "{claim}");
        assert_eq!(claim["record"]["cause"]["value"], bound, "{claim}");
        assert_eq!(
            claim["record"]["cause"]["setting"], "accounting.work_units",
            "{claim}"
        );
        assert!(claim["record"].get("truth").is_none(), "{claim}");
        assert!(claim["record"].get("decision").is_none(), "{claim}");
        assert!(claim["record"].get("measured").is_none(), "{claim}");
        assert!(claim.get("verdict").is_none(), "{claim}");
    }

    let outcome = analyze_with(&request, &[("accounting.work_units", 100_000_000)]);
    assert_eq!(outcome.exit, 0, "{}", outcome.document);
    let claim = item(&outcome, "CheckoutAvailable");
    assert_eq!(claim["record"]["result"], "measured", "{claim}");
}

/// FSpec FR-833-AC-20, FR-621-AC-15: `fsl prove` over the architecture
/// example's sampled availability claim (a `with` clause, so the default
/// evidence is sampled) writes the `measured` item, whose
/// `witnesses-beyond-limit` note the published `prove` schema admits, and
/// exits 0.
#[test]
#[trace("FSpec-FR-833-AC-20", "FR-621-AC-15")]
fn prove_sampled_availability_settles_the_measured_claim() {
    let outcome = prove(&fixture(
        "architecture/requests/availability-sampled-prove.json",
    ));
    assert_no_internal_failure(&outcome);
    let document = outcome.expect("prove", "success", 0);
    let claim = item(&outcome, "CheckoutAvailable");
    assert_eq!(claim["result"], "measured", "{document}");
    assert_eq!(claim["record"]["result"], "measured", "{claim}");
    assert_eq!(
        claim["notes"][0]["code"], "witnesses-beyond-limit",
        "{claim}"
    );
}

/// FR-621-AC-31: the parts-saga `PartFlow` deadlock-freedom item, whose
/// compensation reads the clock `line-clock`, over a request with no `clocks`
/// member. The run finds a deadlock, and the replay its settlement needs
/// reads a package emission the emitter refuses for the missing clock
/// selection, so the item settles the unavailable-graph disposition with
/// that original typed refusal (`missing_declaration`, `missing-selection`),
/// as an item whose ids need the unavailable graph does.
#[test]
#[trace("FR-621-AC-31")]
fn analyze_protocol_with_unconfigured_clock_reports_the_missing_selection() {
    let outcome = analyze_with(
        &fixture("parts-saga/requests/analyze/part-flow-unconfigured-clock.json"),
        &[],
    );
    assert_no_internal_failure(&outcome);
    let document = outcome.expect("analyze", "refusal", 20);
    let flow = item(&outcome, "PartFlow");
    assert_eq!(flow["category"], "refusal", "{document}");
    assert_eq!(flow["record"]["settled_by"], "disposition", "{flow}");
    assert_eq!(
        flow["record"]["diagnostic"]["code"], "missing_declaration",
        "{flow}"
    );
    assert_eq!(
        flow["record"]["diagnostic"]["cause"], "missing-selection",
        "{flow}"
    );
    assert!(
        flow["record"]["diagnostic"]["detail"]["reason"]
            .as_str()
            .is_some_and(|reason| reason.contains("no selected clock configuration")),
        "{flow}"
    );
}

/// FR-621-AC-31: an authored untimed temporal clause over the parts-saga
/// `PartFlow` protocol, `always[0,1] holds(job.reworks = 1)`, is violated
/// from the start. Without a `clocks` member, the source's compensation
/// clock `line-clock` has no selection, so the replay that settles the
/// counterexample needs an emission the emitter refuses, and the item
/// reports that typed refusal (`missing_declaration`, `missing-selection`).
/// With the clock selected, the run settles without an internal failure and
/// no item reports the missing selection.
#[test]
#[trace("FR-621-AC-31")]
fn analyze_authored_protocol_formula_with_unconfigured_clock_reports_the_missing_selection() {
    let outcome = analyze_with(
        &fixture("parts-saga/requests/analyze/formula-unconfigured-clock.json"),
        &[],
    );
    assert_no_internal_failure(&outcome);
    let document = outcome.expect("analyze", "refusal", 20);
    let formula = item(&outcome, "ReworkedAtOnce");
    assert_eq!(formula["category"], "refusal", "{document}");
    assert_eq!(formula["record"]["settled_by"], "disposition", "{formula}");
    assert_eq!(
        formula["record"]["diagnostic"]["code"], "missing_declaration",
        "{formula}"
    );
    assert_eq!(
        formula["record"]["diagnostic"]["cause"], "missing-selection",
        "{formula}"
    );

    let selected = analyze_with(
        &fixture("parts-saga/requests/analyze/formula-selected-clock.json"),
        &[],
    );
    assert_no_internal_failure(&selected);
    let document = &selected.document;
    for diagnostic in document["diagnostics"].as_array().into_iter().flatten() {
        assert_ne!(diagnostic["cause"], "missing-selection", "{document}");
    }
    for settled in document["items"].as_array().into_iter().flatten() {
        assert_ne!(
            settled["record"]["diagnostic"]["cause"], "missing-selection",
            "{document}"
        );
    }
    // QSL-4605: with `line-clock` selected the request is admitted, not
    // refused `invalid_package`/`timed-node-reference` at the authored
    // clause's temporal binding, and the clause settles refuted (exit 10).
    selected.expect("analyze", "refuted", 10);
    let formula = item(&selected, "ReworkedAtOnce");
    assert_eq!(formula["record"]["result"], "refuted", "{formula}");
}
