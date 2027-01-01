// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-3680's focused exact `on each` time-window acceptance check.

#[path = "../support/claims.rs"]
pub mod claims;
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine as _;
use filament_exact::{Cancel, Integer, Rational};
use fsl_analyze::analyze::AnalyzeRecord;
use fsl_eval::model_subject::ModelSubject;
use fsl_foundation::evidence::EvidenceMode;
use fsl_replay::TerminalValue;
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_effective, fixture_object_reference, fixture_storage, fixture_universe,
    prelude::*,
};
use ix_trace_rs::trace;
use serde_json::Value as Json;

#[path = "../support/route.rs"]
mod route;
#[path = "../support/world.rs"]
mod shared_world;

mod timed_probability_checker;
#[path = "../support/timed_world.rs"]
mod timed_world;

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn item_value<T>(
    result: Result<T, fsl_analyze::exact_probabilistic::Fail>,
) -> T {
    match result {
        Ok(value) => value,
        Err(fsl_analyze::exact_probabilistic::Fail::Stopped(stop)) => {
            std::panic::panic_any(stop)
        }
        Err(fsl_analyze::exact_probabilistic::Fail::Kernel(stop)) => {
            std::panic::panic_any(stop)
        }
    }
}

fn finite_horizon_value<T>(
    result: Result<T, fsl_analyze::exact_probabilistic::FhError>,
) -> T {
    match result {
        Ok(value) => value,
        Err(fsl_analyze::exact_probabilistic::FhError::Stopped(stop)) => {
            std::panic::panic_any(stop)
        }
        Err(error) => panic!("finite horizon decision failed: {error}"),
    }
}

fn unbounded_value<T>(
    result: Result<T, fsl_analyze::exact_probabilistic::UnboundedError>,
) -> T {
    match result {
        Ok(value) => value,
        Err(fsl_analyze::exact_probabilistic::UnboundedError::Stopped(stop)) => {
            std::panic::panic_any(stop)
        }
        Err(error) => panic!("unbounded decision failed: {error}"),
    }
}

fn timed_world_with(operations: &[(&str, &[&str])], declarations: &str) -> timed_world::World {
    let body = format!("{}\n{declarations}", timed_world::DENSE);
    let document = timed_world::document(&["x"], operations);
    timed_world::world_over(
        &document,
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
        &["c"],
    )
}

#[trace("FR-204-AC-57")]
fn on_each_window_world(claim: &str) -> timed_world::World {
    on_each_window_world_for(claim, "c.phase = 1")
}

#[trace("FR-204-AC-57", "FR-204-AC-59")]
fn on_each_window_world_for(claim: &str, guard: &str) -> timed_world::World {
    timed_world_with(
        &[("send", &["phase"]), ("reply", &["phase"])],
        &format!(
            "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
             pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
             post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
             delay M::Call::reply ~ discrete {{ 10 ms: 1 }};\n\
             reward cost on M::Call::send = 1;\n\
             reward cost on M::Call::reply = 3;\n\
             workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; }}\n\
             probabilistic Probe using ev on M under Even on each (c: M::Call) when ({guard})\n\
                 with alpha 0.4, beta 0.4, indifference 0.05 {{ {claim} }}\n"
        ),
    )
}

fn on_each_multi_instance_world() -> timed_world::World {
    let body = format!(
        "{}\n{}",
        timed_world::DENSE,
        "pre Send using v on M::Call::send { self.phase = 0 }\n\
         post Sent using v on M::Call::send { self.phase = 1 }\n\
         delay M::Call::send ~ discrete { 2 ms: 1 };\n\
         pre Reply using v on M::Call::reply { self.phase = 1 }\n\
         post Replied using v on M::Call::reply { self.phase = 2 }\n\
         delay M::Call::reply ~ discrete { 10 ms: 1 };\n\
         reward cost on M::Call::send = 1;\n\
         reward cost on M::Call::reply = 3;\n\
         workload Even on M { weight Call::send = 1; weight Call::reply = 1; }\n\
         probabilistic Probe using ev on M under Even on each (c: M::Call) when (c.phase = 1)\n\
             with alpha 0.4, beta 0.4, indifference 0.05 { mean of (fraction holds(c.late = true) over [0, 5 ms] weighted by cost) <= 0.9 }"
    );
    let document =
        timed_world::scoped_document(&["x"], &[("send", &["phase"]), ("reply", &["phase"])]);
    let mut world = timed_world::world_over(
        &document,
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
        &["c", "d"],
    );
    let snapshot = world
        .documents
        .snapshots
        .values_mut()
        .next()
        .expect("initial snapshot");
    let mut value: Json = serde_json::from_slice(snapshot).expect("snapshot JSON");
    let objects = value["populations"][0]["objects"]
        .as_array_mut()
        .expect("population objects");
    let c = objects
        .iter_mut()
        .find(|object| object["key"] == "c")
        .unwrap();
    c["fields"]["late"] = serde_json::json!({"boolean": false});
    let d = objects
        .iter_mut()
        .find(|object| object["key"] == "d")
        .unwrap();
    d["fields"]["phase"] = serde_json::json!({"integer": "1"});
    d["fields"]["late"] = serde_json::json!({"boolean": true});
    *snapshot = value.to_string().into_bytes();
    world
}

fn on_each_fork_window_world() -> timed_world::World {
    timed_world_with(
        &[("activate", &["phase"]), ("skip", &["phase"]), ("reply", &["phase"])],
        "pre Activate using v on M::Call::activate { self.phase = 0 }\n\
         post Activated using v on M::Call::activate { self.phase = 1 }\n\
         delay M::Call::activate ~ discrete { 1 ms: 1 };\n\
         pre Skip using v on M::Call::skip { self.phase = 0 }\n\
         post Skipped using v on M::Call::skip { self.phase = 2 }\n\
         delay M::Call::skip ~ discrete { 1 ms: 1 };\n\
         pre Reply using v on M::Call::reply { self.phase = 1 }\n\
         post Replied using v on M::Call::reply { self.phase = 2 }\n\
         delay M::Call::reply ~ discrete { 1 ms: 1 };\n\
         workload Even on M { weight Call::activate = 1; weight Call::skip = 1; weight Call::reply = 1; }\n\
         probabilistic Probe using ev on M under Even on each (c: M::Call) when (c.phase = 1)\n\
             with alpha 0.4, beta 0.4, indifference 0.05 { probability >= 0.75 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 1] }\n",
    )
}

#[trace("FR-203-AC-42", "FR-204-AC-57")]
fn settle_with_evidence(
    world: &timed_world::World,
    mode: EvidenceMode,
) -> (AnalyzeRecord, fsl_foundation::budget::OutputAdmission) {
    settle_with_window_limits(
        world,
        mode,
        fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
    )
}

#[trace("FR-203-AC-42", "FR-204-AC-57")]
fn settle_with_window_limits(
    world: &timed_world::World,
    mode: EvidenceMode,
    mut limits: fsl_analyze::exact_probabilistic::ExactProbLimits,
) -> (AnalyzeRecord, fsl_foundation::budget::OutputAdmission) {
    if !mode.is_checked() {
        limits.document.bytes = 1;
    }
    let request = fsl_analyze::exact_probabilistic::ProductRequest {
        subject: ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim: crate::claims::claim_ref(world.package.checker_record(), "Probe"),
        limits,
    };
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the linked engines are admitted");
    let analysis_request = request;
    let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let record = fsl_analyze::analyze::analyze_items(
        &engines,
        vec![fsl_analyze::analyze::exact_probabilistic_item_with_evidence(
            fsl_foundation::RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
            mode,
        )],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
    .remove(0);
    (record, output_admission)
}

fn subsystem_value(record: &AnalyzeRecord) -> Option<Rational> {
    let witness = record.probabilistic_counterexample.as_ref()?;
    let evidence = witness.evidence();
    let envelope: Json = serde_json::from_slice(evidence.subsystem.as_ref()?.as_bytes()).ok()?;
    let initial = URL_SAFE_NO_PAD.encode(evidence.initial_key.as_bytes());
    let root = envelope["roots"]
        .as_array()?
        .iter()
        .find(|root| root["initial"] == initial)?;
    let row = &root["reset"]["value"];
    let integer = |name: &str| -> Option<Integer> {
        Some(fixture_integer_value(i128::from(
            row[name].as_str()?.parse::<i64>().ok()?,
        )))
    };
    Rational::from_parts(
        &integer("numerator")?,
        &integer("denominator")?,
        fixture_bounds(),
    )
    .map(Some)
    .unwrap_or_else(|error| std::panic::panic_any(error))
}

fn settled_record(
    record: &AnalyzeRecord,
    context: &str,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> (String, Option<Rational>) {
    let Some(terminal) = record.terminal() else {
        panic!("{context}: expected a terminal result for this exact route: {record:#?}");
    };
    let wire = fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage());
    let outcome =
        fsl_replay::OutcomeItem::wire_from_terminal_using(terminal, output_admission, &wire)
            .unwrap_or_else(|error| std::panic::panic_any(error));
    let word = outcome["result"]
        .as_str()
        .expect("a result word")
        .to_owned();
    if word != "proved" && word != "refuted" {
        panic!("{context}: unexpected exact result {word}: {record:#?}");
    }
    let value = if let TerminalValue::Proved {
        basis: fsl_replay::ProofBasis::ExactValue { value, .. },
        ..
    } = terminal.value().native_value()
    {
        Some(value.value().fixture_copy())
    } else if let Some(value) = subsystem_value(record) {
        Some(value)
    } else {
        record
            .probabilistic_counterexample
            .as_ref()
            .map(|witness| fixture_sub(&ratio(1, 1), witness.mass().expect("a witness mass")))
    };
    (word, value)
}

#[trace("FR-203-AC-42", "FR-204-AC-57")]
fn exact_settled(
    world: &timed_world::World,
    context: &str,
    mode: EvidenceMode,
) -> (String, Option<Rational>) {
    let (record, mut output_admission) = settle_with_evidence(world, mode);
    settled_record(&record, context, &mut output_admission)
}

fn proved(value: Rational) -> (String, Option<Rational>) {
    ("proved".to_owned(), Some(value))
}

fn refuted(value: Rational) -> (String, Option<Rational>) {
    ("refuted".to_owned(), Some(value))
}

/// FR-204-AC-57: one shared workload free-delay action before
/// two activation roots has conditional extrema 1/3 and 2/5. The waiting loop
/// and reset action are improper; both extrema select a proper activation edge.
#[trace("FR-196-AC-16", "FR-198-AC-3", "FR-203-AC-28", "FR-204-AC-57")]
#[test]
fn reset_process_shares_free_delay_choice_and_selects_proper_extrema() {
    use fsl_analyze::exact_probabilistic::{
        build_reset_process_for_test, decide_reset_process_for_test, FreeDelayRow, ItemExec,
        ProbEdge, ProbKey, ProbProduct, ProductAction, ProductKind, UnboundedError,
        UnboundedObjective,
    };
    use fsl_eval::simulation::model::ScheduledIdentity;

    let key = |model| ProbKey {
        binding: None,
        activation_binding: None,
        model: vec![model],
        monitor: None,
        accumulator: None,
        pending: None,
        certificate_state: None,
    };
    let mut prefix = ProbProduct {
        states: vec![key(0), key(1), key(2), key(3)],
        kind: ProductKind::Mdp,
        edges: Vec::new(),
        initial: Vec::new(),
        decided: Vec::new(),
        labels: vec![Vec::new(); 4],
        fairness_operations: Vec::new(),
        fairness: Vec::new(),
    };
    let ids = prefix.ids().collect::<Vec<_>>();
    assert_eq!(ids.len(), 4);
    let initial = ids[0];
    let row = ids[1];
    let lower_root = ids[2];
    let upper_root = ids[3];
    prefix.initial = vec![(0, None, initial)];
    let identity = || ScheduledIdentity {
        operation: "fixture::choose".to_owned(),
        receiver: fixture_object_reference(fixture_universe(1), fixture_effective(2), "c"),
        arguments: Vec::new(),
    };
    let root = route::TestRoot::new();
    let limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
    let item = ItemExec::new(root.exec(), limits.max_state_edge_visits);
    let free_delays = |rows| item_value(item.boxed(rows));
    let edge = |from, choice, to| ProbEdge {
        from,
        choice,
        action: None,
        draw: None,
        to,
        probability: item_value(item.integer(1)),
        elapsed: item_value(item.integer(0)),
        rewards: item_value(item.boxed(Vec::new())),
    };
    prefix.edges = vec![
        edge(initial, ProductAction::UnitDelay, initial),
        edge(
            initial,
            ProductAction::FreeDelays(free_delays(Vec::new())),
            row,
        ),
        edge(
            row,
            ProductAction::FreeDelays(free_delays(vec![FreeDelayRow {
                given: Vec::new(),
                free: vec![(identity(), fsl_replay::FreeDelay::Tick(0))],
            }])),
            lower_root,
        ),
        edge(
            row,
            ProductAction::FreeDelays(free_delays(vec![FreeDelayRow {
                given: Vec::new(),
                free: vec![(identity(), fsl_replay::FreeDelay::Tick(1))],
            }])),
            upper_root,
        ),
        edge(lower_root, ProductAction::TerminalStutter, lower_root),
        edge(upper_root, ProductAction::TerminalStutter, upper_root),
    ];
    let payoff = |numerator, denominator| {
        item_value(item.ratio(&Integer::from(numerator), &Integer::from(denominator)))
    };
    let (reset, terminal) = finite_horizon_value(build_reset_process_for_test(
        &prefix,
        &[(lower_root, payoff(1_u64, 3_u64)), (upper_root, payoff(2, 5))],
        &item,
    ))
    .expect("activation is reachable");
    for (objective, expected, choice) in [
        (UnboundedObjective::Min, ratio(1, 3), 1),
        (UnboundedObjective::Max, ratio(2, 5), 2),
    ] {
        let (values, policy) = unbounded_value(decide_reset_process_for_test(
            &reset, &terminal, objective, &limits, &item,
        ));
        assert_eq!(&*values[initial.index()], &expected);
        assert_eq!(policy[initial.index()], Some(1));
        assert_eq!(policy[row.index()], Some(choice - 1));
        assert!(matches!(
            &reset.outgoing(row)[choice - 1].choice,
            ProductAction::FreeDelays(_)
        ));
    }
    let tight = fsl_analyze::exact_probabilistic::ExactProbLimits {
        max_rational_bits: 3,
        ..limits
    };
    assert!(matches!(
        decide_reset_process_for_test(&reset, &terminal, UnboundedObjective::Min, &tight, &item),
        Err(UnboundedError::MaxRationalBits)
    ));
}

#[trace("TC-709", "FR-203-AC-42", "FR-204-AC-57", "FR-875-AC-11")]
#[test]
fn exact_on_each_windows_reset_and_condition_on_activation() {
    for (claim, expected, mode) in [
        (
            "mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by cost) <= 0.25",
            refuted(ratio(1, 1)),
            EvidenceMode::Checked,
        ),
        (
            "probability >= 0.5 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 1]",
            proved(ratio(1, 1)),
            EvidenceMode::Off,
        ),
        (
            "probability >= 0.5 [accumulate cost from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 3]",
            proved(ratio(1, 1)),
            EvidenceMode::Off,
        ),
    ] {
        assert_eq!(
            exact_settled(&on_each_window_world(claim), claim, mode),
            expected,
            "{claim}"
        );
    }
    assert_eq!(
        exact_settled(&on_each_fork_window_world(), "Fork", EvidenceMode::Off),
        proved(ratio(1, 1)),
        "the non-activating half is excluded from the conditional value"
    );
}

#[trace("FR-203-AC-42", "FR-204-AC-57", "FR-204-AC-59")]
#[test]
fn ordinary_on_each_delay_weighted_windows_settle_without_certificate_bytes() {
    // The window starts at activation after send. It reads phase 1 for
    // reply's 10 ms delay and phase 2 for the last 2 ms.
    for (claim, expected) in [
        (
            "mean of (fraction holds(c.phase = 1) over [0, 12 ms] weighted by delay) >= 0.8",
            ratio(5, 6),
        ),
        (
            "probability >= 0.8 [fraction holds(c.phase = 1) over [0, 12 ms] \
             weighted by delay <= rational(5, 6)]",
            ratio(1, 1),
        ),
    ] {
        let world = on_each_window_world(claim);
        let (ordinary, _) = settle_with_evidence(&world, EvidenceMode::Off);
        let (checked, _) = settle_with_evidence(&world, EvidenceMode::Checked);
        let TerminalValue::Proved {
            basis: basis @ fsl_replay::ProofBasis::ExactValue { value, .. },
            certification: fsl_replay::Certification::Uncertified,
        } = ordinary
            .terminal()
            .expect("ordinary terminal")
            .value()
            .native_value()
        else {
            panic!("{claim}: ordinary settlement {ordinary:?}");
        };
        let TerminalValue::Proved {
            basis: checked_basis,
            certification: fsl_replay::Certification::Certified,
        } = checked
            .terminal()
            .expect("checked terminal")
            .value()
            .native_value()
        else {
            panic!("{claim}: checked settlement {checked:?}");
        };
        assert_eq!(value.value(), &expected, "{claim}");
        assert_eq!(basis, checked_basis, "{claim}");
        assert!(ordinary.exact_probabilistic.is_none());
        assert!(checked.exact_probabilistic.is_some());
    }
}

#[trace(
    "FR-197-AC-3",
    "FR-197-AC-4",
    "FR-203-AC-42",
    "FR-204-AC-57",
    "FR-204-AC-59"
)]
#[test]
fn ordinary_initial_delay_weighted_window_retains_both_rounded_bounds() {
    use fsl_replay::{BoundsExploration, BoundsMethod, ExactBound, ExactOrBounds};

    let limits = fsl_analyze::exact_probabilistic::ExactProbLimits {
        max_rational_bits: 1,
        precision_bits: 4,
        max_precision_bits: 4,
        ..fsl_analyze::exact_probabilistic::ExactProbLimits::default()
    };
    let world = |bound| {
        let claim = format!(
            "mean of (fraction holds(c.phase = 1) over [0, 3 ms] weighted by delay) {bound}"
        );
        on_each_window_world_for(&claim, "c.phase = 0")
    };
    // Immediate activation precedes send's 2 ms delay, so exactly 1 ms
    // of the 3 ms window holds the predicate.
    for bound in [">= 0.25", "<= 0.4"] {
        let world = world(bound);
        let (ordinary, _) = settle_with_window_limits(&world, EvidenceMode::Off, limits);
        let TerminalValue::Proved {
            basis:
                fsl_replay::ProofBasis::ValueBounds {
                    lower,
                    upper: ExactBound::Finite(upper),
                    method: BoundsMethod::BackwardInduction { precision_bits: 4 },
                    exploration: BoundsExploration::Complete,
                    entries,
                    ..
                },
            certification: fsl_replay::Certification::Uncertified,
        } = ordinary
            .terminal()
            .expect("ordinary terminal")
            .value()
            .native_value()
        else {
            panic!("{bound}: ordinary settlement {ordinary:?}");
        };
        assert_eq!(lower.value(), &ratio(5, 16));
        assert_eq!(upper.value(), &ratio(3, 8));
        let [entry] = entries.as_slice() else {
            panic!("{bound}: expected the one activated root");
        };
        assert_eq!(entry.initial, 0);
        assert!(entry.instance.is_some());
        assert!(matches!(
            &entry.value,
            ExactOrBounds::Bounds { lower: lo, upper: ExactBound::Finite(hi) }
                if lo == lower && hi == upper
        ));
        assert!(ordinary.exact_probabilistic.is_none());
        assert_eq!(
            exact_settled(&world, bound, EvidenceMode::Checked),
            proved(ratio(1, 3))
        );
    }
    let (straddling, _) =
        settle_with_window_limits(&world("<= rational(1, 3)"), EvidenceMode::Off, limits);
    assert!(!matches!(
        straddling
            .terminal()
            .map(|terminal| terminal.value().native_value()),
        Some(TerminalValue::Proved { .. })
    ));
}

#[trace("TC-709", "FR-203-AC-42", "FR-204-AC-57")]
#[test]
fn exact_on_each_window_keeps_distinct_multi_instance_activation_values() {
    let (record, mut output_admission) =
        settle_with_evidence(&on_each_multi_instance_world(), EvidenceMode::Checked);
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("expected terminal analysis: {record:#?}"));
    let wire = fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage());
    let outcome =
        fsl_replay::OutcomeItem::wire_from_terminal_using(terminal, &mut output_admission, &wire)
            .unwrap_or_else(|error| std::panic::panic_any(error));
    assert_eq!(outcome["result"], "refuted", "{record:#?}");
    let document = record
        .probabilistic_counterexample
        .as_ref()
        .and_then(|witness| witness.evidence().subsystem.as_ref())
        .expect("the refutation carries the full exact certificate");
    let document = document.as_bytes();
    let envelope: Json = serde_json::from_slice(document).expect("certificate JSON");
    let roots = envelope["roots"].as_array().expect("instance roots");
    assert_eq!(roots.len(), 2, "{envelope:#}");
    let mut value_positions = Vec::new();
    let mut instances = Vec::new();
    for root in roots {
        instances.push(root["instance"].clone());
        let activations = root["activations"].as_array().expect("activation roots");
        assert_eq!(activations.len(), 1, "{root:#}");
        let activated_at_initial = activations[0]["key"] == root["initial"];
        let row = &root["reset"]["value"];
        let numerator = row["numerator"].as_str().unwrap().parse::<i64>().unwrap();
        let denominator = row["denominator"].as_str().unwrap().parse::<i64>().unwrap();
        let value = fixture_rational(numerator, denominator);
        value_positions.push((value, activated_at_initial));
    }
    instances.sort_by_key(|instance| instance.to_string());
    instances.dedup();
    assert_eq!(instances.len(), 2, "{envelope:#}");
    value_positions.sort_by(|left, right| {
        if fixture_less(&left.0, &right.0) {
            std::cmp::Ordering::Less
        } else if fixture_less(&right.0, &left.0) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    assert_eq!(
        value_positions,
        vec![(ratio(0, 1), false), (ratio(1, 1), true)],
        "one instance activates after the initial position and the other at it: {envelope:#}"
    );
}

const WINDOW_CLAIM: &str =
    "probability >= 0.5 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 1]";

fn window_limits() -> fsl_replay::ProbabilityDocumentLimits {
    fsl_replay::ProbabilityDocumentLimits {
        bytes: 1 << 20,
        storage_bytes: 1 << 22,
        states: 4096,
        edges: 65_536,
        scalar_bits: 1 << 20,
        state_edge_visits: 1_000_000,
    }
}

/// The separate checker's verdict on `bytes` as the claim `Probe` of `world`.
#[derive(Debug)]
enum WindowDocumentFailure {
    Check(fsl_replay::ExactProbabilityCertificateCheck),
    Document(fsl_replay::ProbabilityDocumentError),
}

fn check_window_document(
    world: &timed_world::World,
    bytes: &[u8],
) -> Result<(), WindowDocumentFailure> {
    let claims = world.package.checked().probabilistic_model().claims();
    let identity = fsl_analyze::analyze::claim_identity(crate::claims::claim_ref(
        world.package.checker_record(),
        "Probe",
    ))
    .unwrap_or_else(|error| std::panic::panic_any(error));
    match world
        .checker()
        .check_document(claims, &identity, bytes, window_limits(), &Cancel::new())
    {
        Ok(
            fsl_replay::ExactProbabilityCertificateCheck::Accepted(_)
            | fsl_replay::ExactProbabilityCertificateCheck::AcceptedVacuous(_),
        ) => Ok(()),
        Err(error) => Err(WindowDocumentFailure::Document(error)),
        Ok(check) => Err(WindowDocumentFailure::Check(check)),
    }
}

fn probability_document_has_no_verdict(error: &fsl_replay::ProbabilityDocumentError) -> bool {
    use fsl_replay::{ChainRefusal, ProbabilityDocumentError};

    match error {
        ProbabilityDocumentError::Subject(_)
        | ProbabilityDocumentError::Graph(_)
        | ProbabilityDocumentError::Build(_)
        | ProbabilityDocumentError::ReferenceOutput(_) => true,
        ProbabilityDocumentError::Limit { .. }
        | ProbabilityDocumentError::Cancelled(_)
        | ProbabilityDocumentError::Stopped(_)
        | ProbabilityDocumentError::Kernel(_) => true,
        ProbabilityDocumentError::Chain(ChainRefusal::LimitReached) => true,
        ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Limit(_)
            | fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. },
        ) => true,
        _ => false,
    }
}

#[trace("FR-203-AC-42", "FR-204-AC-57")]
fn honest_window_document(world: &timed_world::World) -> Json {
    let (record, _output_admission) = settle_with_evidence(world, EvidenceMode::Checked);
    let terminal = record.terminal().expect("a terminal result");
    let bytes = terminal
        .exact_certificate_document()
        .expect("a retained document");
    serde_json::from_slice(bytes).expect("canonical document JSON")
}

/// FR-204-AC-57, FR-1051-AC-11, FR-1051-AC-13 (R-63): every single mutation of
/// the accepted on-each window envelope is rejected by the separate checker.
#[trace("FR-204-AC-57", "FR-1051-AC-11", "FR-1051-AC-13")]
#[test]
fn on_each_timed_window_document_rejects_each_single_mutation() {
    let world = on_each_window_world(WINDOW_CLAIM);
    let document = honest_window_document(&world);
    assert_eq!(
        document["objective"]["profile"],
        "filament.probability-objective/on-each-timed-window/v1"
    );
    // The reset ranking is an existence witness of descent toward the
    // target: raising one rank keeps every row's own descent and survives where
    // no predecessor sits exactly one rank above it. Each such survivor is
    // listed with that reason; any other survivor fails the test.
    let mut allowed = Vec::new();
    let result = loop {
        let outcome = fsl_certificate_mutation::check_document(
            fsl_certificate_mutation::Fixture {
                route: "R-63 on-each-timed-window/v1",
                name: "on-each-window-steps",
                document: document.clone(),
                allowed_to_survive: allowed.clone(),
            },
            |bytes| match check_window_document(&world, bytes) {
                Ok(()) => fsl_certificate_mutation::MutationCheckVerdict::Accepted,
                Err(WindowDocumentFailure::Check(
                    fsl_replay::ExactProbabilityCertificateCheck::Rejected(_),
                )) => fsl_certificate_mutation::MutationCheckVerdict::Rejected,
                Err(WindowDocumentFailure::Document(error))
                    if probability_document_has_no_verdict(&error) =>
                {
                    panic!("mutation checker returned no verdict: {error:?}")
                }
                Err(WindowDocumentFailure::Document(_)) => {
                    fsl_certificate_mutation::MutationCheckVerdict::Rejected
                }
                Err(other) => panic!("mutation checker did not reject semantically: {other:?}"),
            },
        );
        match outcome {
            Ok(count) => break count,
            Err(fsl_certificate_mutation::HarnessError::UnexpectedSurvivor {
                member,
                mutation: fsl_certificate_mutation::MutationKind::RankPlus,
                ..
            }) if member.contains("/reset/ranking/") && member.ends_with("/rank") => {
                allowed.push(fsl_certificate_mutation::AllowedMutation {
                    id: fsl_certificate_mutation::MutationId {
                        member,
                        kind: fsl_certificate_mutation::MutationKind::RankPlus,
                    },
                    reason: "A higher rank still descends to the target and no predecessor needs the old rank, so the reset process remains a valid proof of descent.".into(),
                });
            }
            Err(error) => panic!("every unlisted mutation is rejected: {error:?}"),
        }
    };
    assert!(result > 0, "the fixture has generated single mutations");
    let registered = fsl_certificate_mutation::registered_routes();
    fsl_certificate_mutation::require_routes(&["R-63"], registered.iter().map(String::as_str))
        .expect("R-63 is registered by its Routes-table id");
}

/// FR-204-AC-57, FND-001: an activation document whose route is forged to the
/// region route is refused although the envelope is otherwise honest: the
/// checker decides the route itself.
#[trace("FR-204-AC-57")]
#[test]
fn on_each_timed_window_checker_refuses_a_forged_route() {
    let world = on_each_window_world(WINDOW_CLAIM);
    let honest = honest_window_document(&world);
    check_window_document(&world, &serde_json::to_vec(&honest).unwrap())
        .expect("the honest document is accepted");
    let mut forged = honest.clone();
    let mut changed = 0;
    for root in forged["roots"].as_array_mut().expect("roots") {
        for activation in root["activations"].as_array_mut().expect("activations") {
            let inner = URL_SAFE_NO_PAD
                .decode(activation["document"].as_str().expect("document"))
                .expect("base64");
            let mut inner: Json = serde_json::from_slice(&inner).expect("inner JSON");
            assert_eq!(inner["objective"]["timed"]["route"], "digital");
            inner["objective"]["timed"]["route"] = "region".into();
            activation["document"] = URL_SAFE_NO_PAD
                .encode(serde_json::to_vec(&inner).unwrap())
                .into();
            changed += 1;
        }
    }
    assert!(changed > 0, "the fixture has activations");
    let error = check_window_document(&world, &serde_json::to_vec(&forged).unwrap())
        .expect_err("a forged route is refused");
    assert!(
        matches!(
            &error,
            WindowDocumentFailure::Document(
                fsl_replay::ProbabilityDocumentError::ObjectiveMismatch
            )
        ),
        "{error:?}"
    );
}
