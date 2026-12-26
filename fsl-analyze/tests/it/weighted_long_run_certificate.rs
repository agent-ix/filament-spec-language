// SPDX-License-Identifier: AGPL-3.0-or-later
//! Weighted long-run proofs checked from actual named draw rewards.

use super::long_run_certificate::{availability_with_claims, produce};
use crate::long_run_support::limits;
use crate::prob_world::{self, Model, Operation, World};
use crate::route::TestRoot;
use filament_exact::{Cancel, CancelCause, Rational};
use fsl_analyze::analyze::claim_identity;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, DispositionKind, Engines};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::RequestIndex;
use fsl_replay::{
    read_weighted_long_run_probability_certificate,
    write_weighted_long_run_probability_certificate, ExactProbabilityCertificateCheck,
    ModelCheckLimits, ProbabilityCertificateLocus, ProbabilityCertificateRejection,
    ProbabilityCertificateRule, ProbabilityDocumentError, ProbabilityDocumentLimits,
    WeightedLongRunProbabilityDocument,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

fn ratio(n: i64, d: i64) -> Rational {
    fixture_rational(n, d)
}

/// FR-199-AC-6: Reward weights affect the MEC optimum, and the checker
/// independently validates each weighted policy certificate.
#[trace("TC-2177", "FR-199-AC-6")]
#[test]
fn every_scheduler_reward_weighting_checks_minimum_and_maximum_mec_values() {
    use fsl_replay::LongRunOptimization;

    let world = World::new(&prob_world::avail2(
        "reward cost on Server::tick = 1;\n\
         reward cost on Server::repair_fast = 1;\n\
         reward cost on Server::repair_slow = 3;\n\
         probabilistic Minimum using inf on M over (s: M::Server) under every scheduler on origin { long_run_fraction holds(s.up) weighted by cost >= rational(1000,1003) }\n\
         probabilistic Maximum using inf on M over (s: M::Server) under every scheduler on origin { long_run_fraction holds(s.up) weighted by cost <= rational(1800,1801) }\n",
    ));

    for (name, optimization, value) in [
        ("Minimum", LongRunOptimization::Minimum, ratio(1000, 1003)),
        ("Maximum", LongRunOptimization::Maximum, ratio(1800, 1801)),
    ] {
        let bytes = produce(&world, name);
        let document =
            read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new())
                .expect("the every-scheduler result carries weighted MEC evidence");
        assert_eq!(document.certificate.optimization, optimization, "{name}");
        assert_eq!(document.certificate.components.len(), 1, "{name}");
        assert_eq!(document.certificate.components[0].value, value, "{name}");
        assert!(accepted(&world, name, &document), "{name}");
    }
}

/// A zero-weight accepting recurrence remains an available scheduler
/// alternative even when the same MEC contains a positive-weight rejecting
/// recurrence.
#[trace("TC-2177", "FR-199-AC-6")]
#[test]
fn checker_rejects_weighted_maximum_that_hides_zero_weight_accepting_class() {
    assert_forged_mixed_zero_weight_maximum_rejected(false);
}

/// A zero-weight accepting recurrence is still checked when the forged
/// selected policy sends its state transiently to a weighted rejecting class.
#[trace("TC-2177", "FR-199-AC-6")]
#[test]
fn checker_rejects_weighted_maximum_with_transient_zero_weight_accepting_state() {
    assert_forged_mixed_zero_weight_maximum_rejected(true);
}

fn assert_forged_mixed_zero_weight_maximum_rejected(transient_at_a: bool) {
    use fsl_replay::{LongRunOptimization, LongRunPolicyChoice, ProductAction, Schedule};

    let package = "test/weighted-longrun-mixed-zero-mec";
    let world = World::new(&Model {
        package,
        object: "Server",
        population: "servers",
        key: "s",
        integers: Vec::new(),
        fields: vec![("at_a", prob_world::BOOLEAN.to_owned())],
        operations: vec![
            Operation { name: "stay_a", parameters: vec![], modifies: vec![], deletes: false },
            Operation { name: "to_b", parameters: vec![], modifies: vec!["at_a"], deletes: false },
            Operation { name: "to_a", parameters: vec![], modifies: vec!["at_a"], deletes: false },
            Operation { name: "stay_b", parameters: vec![], modifies: vec![], deletes: false },
        ],
        body: "pre AtA using v on M::Server::stay_a { self.at_a }\n\
                pre ToB using v on M::Server::to_b { self.at_a }\n\
                post AtB using v on M::Server::to_b { self.at_a = false }\n\
                pre ToA using v on M::Server::to_a { not self.at_a }\n\
                post AtAAgain using v on M::Server::to_a { self.at_a = true }\n\
                pre AtBStay using v on M::Server::stay_b { not self.at_a }\n\
                reward cost on Server::stay_a = 0;\n\
                reward cost on Server::to_b = 0;\n\
                reward cost on Server::to_a = 0;\n\
                reward cost on Server::stay_b = 1;\n\
                probabilistic Maximum using inf on M over (s: M::Server) under every scheduler on origin { long_run_fraction holds(s.at_a) weighted by cost <= rational(999,1000) }\n\
                probabilistic Minimum using inf on M over (s: M::Server) under every scheduler on origin { long_run_fraction holds(true) weighted by cost >= rational(999,1000) }\n".to_owned(),
        initial: serde_json::json!({"at_a":{"boolean":true}}),
    });
    let bytes = produce(&world, "Minimum");
    let mut forged =
        read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new())
            .expect("analyzer supplies a structurally valid weighted certificate");
    assert_eq!(
        forged.certificate.optimization,
        LongRunOptimization::Minimum
    );
    forged.certificate.optimization = LongRunOptimization::Maximum;
    forged.certificate.identity = claim_identity(world.claim("Maximum")).unwrap();
    assert_eq!(forged.certificate.components.len(), 1);

    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let root = TestRoot::new();
    let exec =
        fsl_analyze::exact_probabilistic::ItemExec::new(root.exec(), limits().state_edge_visits);
    let target_shell = fsl_analyze::analyze::weighted_long_run_document(
        &system,
        world.claim("Maximum"),
        &forged.certificate.identity,
        vec![],
        vec![],
        limits(),
        &Cancel::new(),
        &exec,
    )
    .expect("the maximum claim has a checked weighted objective");
    forged.certificate.predicate_states = target_shell.certificate.predicate_states;
    let a_key = forged.certificate.predicate_states[0].clone();
    let state_a = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let actions_a = system
        .actions(&state_a, &mut crate::route::TestRoot::new().exec())
        .unwrap()
        .unwrap();
    let action_a = actions_a
        .iter()
        .find(|action| action.identity.operation.contains("stay_a"))
        .unwrap();
    let action_to_b = actions_a
        .iter()
        .find(|action| action.identity.operation.contains("to_b"))
        .unwrap();
    let state_b = &action_to_b.draws[0].successors[0].1;
    let actions_b = system
        .actions(state_b, &mut crate::route::TestRoot::new().exec())
        .unwrap()
        .unwrap();
    let action_b = actions_b
        .iter()
        .find(|action| action.identity.operation.contains("stay_b"))
        .unwrap();
    let action_to_a = actions_b
        .iter()
        .find(|action| action.identity.operation.contains("to_a"))
        .unwrap();

    let component = &mut forged.certificate.components[0];
    component.value = ratio(0, 1);
    component.gain = ratio(0, 1);
    for bias in &mut component.bias {
        bias.value = ratio(0, 1);
    }
    for value in &mut forged.certificate.values {
        value.value = ratio(0, 1);
    }
    let policy = component
        .policy
        .as_mut()
        .expect("scheduler certificate has a policy");
    let row_a = policy.iter_mut().find(|row| row.state == a_key).unwrap();
    let selected_a = if transient_at_a {
        action_to_b
    } else {
        action_a
    };
    row_a.choice = LongRunPolicyChoice::Deterministic(ProductAction::Identity(
        Schedule::of(&system, &selected_a.identity).unwrap(),
    ));
    let row_b = policy.iter_mut().find(|row| row.state != a_key).unwrap();
    row_b.choice = LongRunPolicyChoice::Deterministic(ProductAction::Identity(
        Schedule::of(&system, &action_b.identity).unwrap(),
    ));
    // Supply a correct independent zero pair, so this control reaches the
    // combination of the zero optimum with the incorrect primary value.
    let zero = component.zero_weight.as_mut().unwrap();
    zero.value = ratio(1, 1);
    zero.gain = ratio(0, 1);
    for row in &mut zero.bias {
        row.value = if row.state == a_key {
            ratio(0, 1)
        } else {
            ratio(-1, 1)
        };
    }
    for row in &mut zero.policy {
        row.choice = LongRunPolicyChoice::Deterministic(ProductAction::Identity(
            Schedule::of(
                &system,
                if row.state == a_key {
                    &action_a.identity
                } else {
                    &action_to_a.identity
                },
            )
            .unwrap(),
        ));
    }

    let encoded =
        write_weighted_long_run_probability_certificate(&forged, limits(), &Cancel::new())
            .expect("the false proof remains structurally encodable");
    let result = check(&world, "Maximum", &encoded, &Cancel::new(), limits()).unwrap();
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("Maximum"))
        .unwrap()
        .reference;
    let b_key = fsl_replay::model_state_product_key(
        Some(&binding),
        &system
            .state_key(
                state_b,
                Default::default(),
                &crate::route::TestRoot::new().exec(),
            )
            .unwrap()
            .0,
    )
    .unwrap();
    let first = a_key.min(b_key);
    assert!(
        matches!(
            &result,
            ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::InequalityFails,
                at: ProbabilityCertificateLocus::ProductState(key),
            }) if *key == first
        ),
        "the zero optimum must reject the combined value at the least component key: {result:?}"
    );
}

fn claim(name: &str, predicate: &str, bound: &str) -> String {
    format!(
        "probabilistic {name} using inf on M over (s: M::Server) under Steady on origin {{ long_run_fraction holds({predicate}) weighted by duration {bound} }}\n"
    )
}
fn availability() -> World {
    availability_with_claims(
        [
            claim("Lower", "s.phase = 0", ">= rational(600,601)"),
            claim("Upper", "s.phase = 0", "<= rational(600,601)"),
            claim("HighControl", "s.phase = 0", "<= rational(999,1000)"),
            claim("TooHigh", "s.phase = 0", ">= rational(999,1000)"),
            claim("TooLow", "s.phase = 0", "<= rational(599,600)"),
        ]
        .concat(),
        "reward duration on Server::tick = 1;\nreward duration on Server::repair = 3;\n",
    )
}
fn check(
    world: &World,
    name: &str,
    bytes: &[u8],
    cancel: &Cancel,
    limits: ProbabilityDocumentLimits,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let subject = world.checker();
    let identity = claim_identity(world.claim(name)).unwrap();
    subject.check_document(
        world.package.checked().probabilistic_model().claims(),
        &identity,
        bytes,
        limits,
        cancel,
    )
}
fn accepted(world: &World, name: &str, document: &WeightedLongRunProbabilityDocument) -> bool {
    let bytes = write_weighted_long_run_probability_certificate(document, limits(), &Cancel::new())
        .unwrap();
    matches!(
        check(world, name, &bytes, &Cancel::new(), limits()).unwrap(),
        ExactProbabilityCertificateCheck::Accepted(_)
    )
}

/// Reject stale identity before rebinding the unchanged offered evidence.
fn rebound(
    world: &World,
    name: &str,
    document: &WeightedLongRunProbabilityDocument,
) -> WeightedLongRunProbabilityDocument {
    let bytes = write_weighted_long_run_probability_certificate(document, limits(), &Cancel::new())
        .unwrap();
    assert!(matches!(
        check(world, name, &bytes, &Cancel::new(), limits()),
        Err(ProbabilityDocumentError::IdentityMismatch)
    ));
    let mut rebound =
        read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new())
            .expect("the original certificate reads");
    rebound.certificate.identity = claim_identity(world.claim(name)).unwrap();
    let bytes = write_weighted_long_run_probability_certificate(&rebound, limits(), &Cancel::new())
        .unwrap();
    let canonical =
        read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new()).unwrap();
    assert_eq!(canonical.certificate.values, document.certificate.values);
    assert_eq!(
        canonical.certificate.components,
        document.certificate.components
    );
    assert_eq!(
        canonical.certificate.predicate_states,
        document.certificate.predicate_states
    );
    assert_eq!(canonical.weight, document.weight);
    canonical
}
#[trace("TC-1402", "FR-201-AC-31", "FR-201-AC-33", "FR-199-AC-3")]
#[test]
fn weighted_availability_checks_ratio_gain_bias_and_strict_objective() {
    let world = availability();
    for name in ["Lower", "Upper", "HighControl"] {
        let bytes = produce(&world, name);
        let document =
            read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new())
                .unwrap();
        assert_eq!(document.weight.name.as_str(), "duration");
        assert!(document.weight.unit.is_none());
        assert_eq!(document.certificate.components.len(), 1);
        let component = &document.certificate.components[0];
        assert_eq!(component.value, ratio(600, 601));
        assert_eq!(component.gain, ratio(600, 601));
        assert_eq!(component.bias[0].value, ratio(0, 1));
        assert_eq!(component.bias[1].value, ratio(-2000, 601));
        assert!(document
            .certificate
            .values
            .iter()
            .all(|row| row.value == ratio(600, 601)));
        assert_eq!(
            write_weighted_long_run_probability_certificate(&document, limits(), &Cancel::new())
                .unwrap(),
            bytes
        );
        assert!(accepted(&world, name, &document));
        for mutation in 0..4 {
            let mut bad =
                read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new())
                    .expect("the original certificate reads");
            match mutation {
                0 => bad.certificate.components[0].gain = ratio(0, 1),
                1 => bad.certificate.components[0].bias[1].value = ratio(-2001, 601),
                2 => {
                    for row in &mut bad.certificate.components[0].bias {
                        row.value = fixture_add(&row.value, &ratio(1, 1));
                    }
                }
                _ => bad.certificate.values[0].value = ratio(1800, 1801),
            }
            assert!(!accepted(&world, name, &bad), "mutation {mutation}");
        }
        let mut bad =
            read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new())
                .expect("the original certificate reads");
        bad.weight.name = filament_exact::Identifier::construct(
            "other".to_owned(),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .unwrap();
        let bytes = write_weighted_long_run_probability_certificate(&bad, limits(), &Cancel::new())
            .unwrap();
        assert!(matches!(
            check(&world, name, &bytes, &Cancel::new(), limits()),
            Err(ProbabilityDocumentError::ObjectiveMismatch)
        ));
    }
}
fn periodic(initial: i64, a_rewards: &str, b_reward: &str, terminal: bool) -> World {
    World::new(&periodic_model(initial, a_rewards, b_reward, terminal))
}
fn periodic_model(initial: i64, a_rewards: &str, b_reward: &str, terminal: bool) -> Model {
    let package = "test/weighted-longrun-periodic";
    let operations = vec![
        Operation {
            name: "a",
            parameters: vec![("d", format!("ix://{package}/Weight"))],
            modifies: vec!["phase"],
            deletes: false,
        },
        Operation {
            name: "b",
            parameters: vec![],
            modifies: vec!["phase"],
            deletes: false,
        },
        Operation {
            name: "enter",
            parameters: vec![("heads", prob_world::BOOLEAN.to_owned())],
            modifies: vec!["phase"],
            deletes: false,
        },
        Operation {
            name: "stay",
            parameters: vec![],
            modifies: vec![],
            deletes: false,
        },
    ];
    let mut model = Model {
        package,
        object: "Server",
        population: "servers",
        key: "s",
        integers: vec![("Phase", 0, 3), ("Weight", 1, 6)],
        fields: vec![("phase", format!("ix://{package}/Phase"))],
        operations,
        body: format!(
            "pre A using v on M::Server::a {{ self.phase = 0 }}\npost NextA using v on M::Server::a {{ self.phase = 1 }}\npre B using v on M::Server::b {{ self.phase = 1 }}\npost NextB using v on M::Server::b {{ self.phase = 0 }}\npre Enter using v on M::Server::enter {{ self.phase = 2 }}\npost Entered using v on M::Server::enter {{ (heads and self.phase = 0) or (not heads and self.phase = 3) }}\npre Stay using v on M::Server::stay {{ self.phase = 3 }}\nrandom Server::a(d) ~ {{ {a_rewards} }};\nrandom Server::enter(heads) ~ {{ true: 1, false: 3 }};\nreward duration on Server::a = d;\nreward duration on Server::b = {b_reward};\nreward duration on Server::stay = 1;\nworkload Steady on M {{ weight Server::a = 1; weight Server::b = 1; weight Server::enter = 1; weight Server::stay = 1; }}\n{}{}",
            if terminal {
                "terminal End using v on M when { self.phase = 3 };\n"
            } else {
                ""
            },
            [
                claim(
                    "Fraction",
                    "s.phase = 0 or s.phase = 3",
                    if initial == 2 {
                        ">= rational(11,12)"
                    } else {
                        ">= rational(2,3)"
                    }
                ),
                claim(
                    "Upper",
                    "s.phase = 0 or s.phase = 3",
                    if initial == 2 {
                        "<= rational(11,12)"
                    } else {
                        "<= rational(2,3)"
                    }
                )
            ]
            .concat()
        ),
        initial: serde_json::json!({"phase":{"integer":initial.to_string()}}),
    };
    if terminal {
        model.body = model.body.replace(
            "pre Stay using v on M::Server::stay { self.phase = 3 }",
            "pre Stay using v on M::Server::stay { false }",
        );
    }
    model
}

#[trace("TC-1402", "FR-201-AC-32", "FR-201-AC-33")]
#[test]
fn weighted_draws_and_transients_use_component_fractions_not_pooled_payoffs() {
    for initial in [0, 2] {
        let world = periodic(initial, "1: 1, 3: 1", "1", false);
        let bytes = produce(&world, "Fraction");
        let doc = read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new())
            .unwrap();
        assert!(doc
            .certificate
            .components
            .iter()
            .any(|c| c.value == ratio(2, 3)
                && c.bias[0].value == ratio(0, 1)
                && c.bias[1].value == ratio(-2, 3)));
        assert!(accepted(&world, "Fraction", &doc));
        if initial == 2 {
            assert!(doc
                .certificate
                .values
                .iter()
                .any(|r| r.value == ratio(11, 12)));
            let mut bad =
                read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new())
                    .expect("the original certificate reads");
            bad.certificate
                .values
                .iter_mut()
                .find(|r| r.value == ratio(11, 12))
                .unwrap()
                .value = ratio(8, 9);
            assert!(!accepted(&world, "Fraction", &bad));
            // Under the upper bound,8/9 would meet the threshold. Its rejection
            // must therefore come from the independent transient equation.
            let upper_bytes = produce(&world, "Upper");
            let mut upper = read_weighted_long_run_probability_certificate(
                &upper_bytes,
                limits(),
                &Cancel::new(),
            )
            .unwrap();
            upper
                .certificate
                .values
                .iter_mut()
                .find(|row| row.value == ratio(11, 12))
                .unwrap()
                .value = ratio(8, 9);
            let bytes =
                write_weighted_long_run_probability_certificate(&upper, limits(), &Cancel::new())
                    .unwrap();
            assert!(
                matches!(check(&world,"Upper",&bytes,&Cancel::new(),limits()).unwrap(),ExactProbabilityCertificateCheck::Rejected(ref rejection) if rejection.rule==fsl_replay::ProbabilityCertificateRule::InequalityFails)
            );
        }
        let swapped = periodic(initial, "3: 1, 1: 1", "1", false);
        let swapped_doc = rebound(&swapped, "Fraction", &doc);
        assert!(accepted(&swapped, "Fraction", &swapped_doc));
        let scaled = periodic(initial, "2: 1, 6: 1", "2", false);
        let scaled_bytes = produce(&scaled, "Fraction");
        let scaled_doc =
            read_weighted_long_run_probability_certificate(&scaled_bytes, limits(), &Cancel::new())
                .unwrap();
        assert_eq!(scaled_doc.certificate.components[0].value, ratio(2, 3));
        assert_eq!(
            scaled_doc.certificate.components[0].bias[1].value,
            ratio(-4, 3)
        );
        let stale_scaled = rebound(&scaled, "Fraction", &doc);
        assert!(!accepted(&scaled, "Fraction", &stale_scaled));
        let changed = periodic(initial, "1: 1, 5: 1", "1", false);
        let changed_doc = rebound(&changed, "Fraction", &doc);
        assert!(!accepted(&changed, "Fraction", &changed_doc));
    }
}
#[trace("TC-1402", "FR-201-AC-32", "FR-201-AC-34")]
#[test]
fn reachable_zero_weight_components_take_their_unweighted_fraction() {
    let world = periodic(2, "1: 1, 3: 1", "1", true);
    // The zero-weight component uses its unweighted fraction, and its own
    // certificate is accepted by the independent checker.
    let analysis_request = world.request("Fraction", ModelCheckLimits::default());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            output_limits.value,
        )],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    let terminal = records[0]
        .terminal()
        .unwrap_or_else(|| panic!("the analysis did not settle: {:?}", records[0].settlement));
    assert!(
        matches!(terminal.value(), fsl_replay::TerminalValue::Proved { .. }),
        "the zero-weight component's unweighted fraction proves the claim: {terminal:?}"
    );
    let own = produce(&world, "Fraction");
    assert!(matches!(
        check(&world, "Fraction", &own, &Cancel::new(), limits()),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
}
#[trace("TC-1402", "FR-201-AC-34")]
#[test]
fn weighted_phase_controls_preserve_actual_cancellation_and_limits() {
    use fsl_replay::{LongRunProbabilityPhase as Phase, PhaseProbe};
    let world = availability();
    let bytes = produce(&world, "Lower");
    let subject = world.checker();
    let identity = claim_identity(world.claim("Lower")).unwrap();
    for phase in [
        Phase::Admission,
        Phase::Key,
        Phase::Unit,
        Phase::Weight,
        Phase::Predicate,
        Phase::Workload,
        Phase::Components,
        Phase::Membership,
        Phase::Arithmetic,
    ] {
        let mut probe = PhaseProbe::watching();
        let baseline = FixtureContext::new();
        assert!(matches!(
            subject
                .check_long_run_observing(
                    world.package.checked().probabilistic_model().claims(),
                    &identity,
                    &bytes,
                    limits(),
                    baseline.bounds().cancel(),
                    &mut probe
                )
                .unwrap(),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        assert!(probe.has_reached(phase), "{phase:?}");
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancelled = FixtureContext::new();
            let mut probe = PhaseProbe::stopping_at(phase, cause);
            assert!(matches!(
                subject.check_long_run_observing(
                    world.package.checked().probabilistic_model().claims(),
                    &identity,
                    &bytes,
                    limits(),
                    cancelled.bounds().cancel(),
                    &mut probe
                ),
                Err(ProbabilityDocumentError::Cancelled(actual)) if actual == cause
            ));
            assert!(probe.has_reached(phase));
        }
    }
    // The row-sum phase must be observed after component membership, rather
    // than the earlier expected-weight arithmetic that uses the same bounds.
    for cause in [
        None,
        Some(CancelCause::Requested),
        Some(CancelCause::Deadline),
    ] {
        let cancelled = FixtureContext::new();
        let mut probe = match cause {
            Some(cause) => PhaseProbe::stopping_after(Phase::Membership, Phase::Arithmetic, cause),
            None => PhaseProbe::watching(),
        };
        let result = subject.check_long_run_observing(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            &bytes,
            limits(),
            cancelled.bounds().cancel(),
            &mut probe,
        );
        let reached = probe.has_reached_after(Phase::Membership, Phase::Arithmetic);
        assert!(reached);
        match cause {
            Some(cause) => assert!(
                matches!(result, Err(ProbabilityDocumentError::Cancelled(actual)) if actual == cause)
            ),
            None => assert!(matches!(
                result.unwrap(),
                ExactProbabilityCertificateCheck::Accepted(_)
            )),
        }
    }
    let mut exact_bytes = limits();
    exact_bytes.bytes = bytes.len() as u64;
    assert!(matches!(
        check(&world, "Lower", &bytes, &Cancel::new(), exact_bytes).unwrap(),
        ExactProbabilityCertificateCheck::Accepted(_)
    ));
    exact_bytes.bytes -= 1;
    assert!(matches!(
        check(&world, "Lower", &bytes, &Cancel::new(), exact_bytes),
        Err(ProbabilityDocumentError::Stopped(ref stop))
            if stop.cause == fsl_foundation::stop_record::StopCause::InputLimit
                && stop.setting == Some("certificate_check.max_certificate_bytes")
                && stop.bound == Some(exact_bytes.bytes)
                && stop.needed.as_ref().is_some_and(|needed|
                    needed.unit == fsl_foundation::stop_record::StopUnit::Bytes
                        && needed.amount == filament_exact::Needed::Exact(bytes.len() as u64))
    ));
    // Independent numeric oracle:2000 is the largest normalized magnitude in
    // this two-state proof and its original probabilities (eleven bits).
    let mut exact_bits = limits();
    exact_bits.scalar_bits = 11;
    assert!(matches!(
        check(&world, "Lower", &bytes, &Cancel::new(), exact_bits).unwrap(),
        ExactProbabilityCertificateCheck::Accepted(_)
    ));
    exact_bits.scalar_bits = 10;
    assert!(matches!(
        check(&world, "Lower", &bytes, &Cancel::new(), exact_bits),
        Err(ProbabilityDocumentError::Stopped(ref stop))
            if stop.cause == fsl_foundation::stop_record::StopCause::ValueLimit
                && stop.setting == Some("exact_prob.max_rational_bits")
                && stop.bound == Some(10)
                && stop.needed.as_ref().is_some_and(|needed|
                    needed.unit == fsl_foundation::stop_record::StopUnit::Bits
                        && matches!(
                            needed.amount,
                            filament_exact::Needed::Exact(n)
                                | filament_exact::Needed::AtLeast(n) if n > 10
                        ))
    ));
    for control in 0..4 {
        let mut cap = limits();
        let result = match control {
            0 => {
                cap.storage_bytes = 0;
                check(&world, "Lower", &bytes, &Cancel::new(), cap)
            }
            1 => {
                cap.bytes = 1;
                check(&world, "Lower", &bytes, &Cancel::new(), cap)
            }
            2 => {
                cap.states = 1;
                check(&world, "Lower", &bytes, &Cancel::new(), cap)
            }
            _ => {
                cap.scalar_bits = 1;
                check(&world, "Lower", &bytes, &Cancel::new(), cap)
            }
        };
        if control == 0 {
            assert!(
                matches!(
                    &result,
                    Err(ProbabilityDocumentError::Stopped(record))
                        if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                            && record.setting == Some("certificate_check.max_working_bytes")
                            && record.bound == Some(0)
                            && record.needed.is_some_and(|needed|
                                needed.unit == fsl_foundation::stop_record::StopUnit::Bytes
                                    && matches!(
                                        needed.amount,
                                        filament_exact::Needed::Exact(n)
                                            | filament_exact::Needed::AtLeast(n) if n > 0
                                    ))
                ),
                "control {control}: {result:?}"
            );
        } else {
            let (expected_limit, expected_bound) = match control {
                1 => (fsl_replay::ProbabilityDocumentLimit::Bytes, 1),
                2 => (fsl_replay::ProbabilityDocumentLimit::States, 1),
                _ => (fsl_replay::ProbabilityDocumentLimit::RationalBits, 1),
            };
            let (cause, unit) = match expected_limit {
                fsl_replay::ProbabilityDocumentLimit::Bytes => (
                    fsl_foundation::stop_record::StopCause::InputLimit,
                    fsl_foundation::stop_record::StopUnit::Bytes,
                ),
                fsl_replay::ProbabilityDocumentLimit::States => (
                    fsl_foundation::stop_record::StopCause::SearchLimit,
                    fsl_foundation::stop_record::StopUnit::Count,
                ),
                fsl_replay::ProbabilityDocumentLimit::RationalBits => (
                    fsl_foundation::stop_record::StopCause::ValueLimit,
                    fsl_foundation::stop_record::StopUnit::Bits,
                ),
                _ => unreachable!(),
            };
            assert!(
                matches!(
                    &result,
                    Err(ProbabilityDocumentError::Stopped(record))
                        if record.cause == cause
                            && record.setting == Some(expected_limit.setting())
                            && record.bound == Some(expected_bound)
                            && record.needed.as_ref().is_some_and(|needed|
                                needed.unit == unit
                                    && matches!(
                                        needed.amount,
                                        filament_exact::Needed::Exact(n)
                                            | filament_exact::Needed::AtLeast(n) if n > expected_bound
                                    ))
                ),
                "control {control}: {result:?}"
            );
        }
    }
}

#[trace("TC-1402", "FR-201-AC-34")]
#[test]
fn actual_weight_representation_and_numeric_arithmetic_limits_are_separate() {
    let mut model = periodic_model(0, "65536: 1", "65536", false);
    model
        .integers
        .iter_mut()
        .find(|(name, _, _)| *name == "Weight")
        .unwrap()
        .2 = 65536;
    model.body = model.body.replace(">= rational(2,3)", ">= rational(1,2)");
    let world = World::new(&model);
    let bytes = produce(&world, "Fraction");
    let document =
        read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new()).unwrap();
    assert_eq!(
        document.certificate.components[0].bias[1].value,
        ratio(-32768, 1)
    );
    let mut control = limits();
    control.scalar_bits = 16;
    assert!(matches!(
        check(&world, "Fraction", &bytes, &Cancel::new(), control),
        Err(ProbabilityDocumentError::Stopped(ref stop))
            if stop.cause == fsl_foundation::stop_record::StopCause::ValueLimit
                && stop.setting == Some("exact_prob.max_rational_bits")
                && stop.bound == Some(16)
                && stop.needed.as_ref().is_some_and(|needed|
                    needed.unit == fsl_foundation::stop_record::StopUnit::Bits
                        && needed.amount == filament_exact::Needed::Exact(17))
    ));
    use fsl_replay_certificate_check::probability_certificate::{
        ProbabilityBounds, ProbabilityCheck,
    };
    let cancel = Cancel::new();
    let bounds = ProbabilityBounds::new(&control, &cancel);
    let exec = ProbabilityCheck::start(&bounds);
    assert!(
        matches!(
            world.checker().check_document_as_with_work_scope(
                world.package.checked().probabilistic_model().claims(),
                &claim_identity(world.claim("Fraction")).unwrap(),
                &bytes,
                fsl_replay::CertificateRole::Claim,
                limits(),
                &cancel,
                &exec,
            ),
            Err(ProbabilityDocumentError::Stopped(_))
        ),
        "an exhausted integer-bits value limit stops the check"
    );
}

#[trace("TC-1402", "FR-201-AC-34")]
#[trace("TC-3241", "FR-203-AC-34")]
#[test]
fn global_negative_admission_precedes_proofs_and_zero_binding_invents_nothing() {
    for initial in [0, 2] {
        let model = periodic_model(initial, "1: 1, 3: 1", "-1", false);
        let world = World::try_new_with_evaluator(&model, &prob_world::ZeroRewardEvaluator)
            .expect("a fixture evaluator lets S3 build the graph for ModelSystem re-check");
        let error = ModelSystem::new(
            world.subject().simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .err()
        .expect("ModelSystem's evaluator re-check rejects an enumerable negative reward");
        let fsl_semantics::model::observation::AdmissionFailure::Refused(ref record) = error else {
            panic!("{error:?}");
        };
        assert_eq!(record.catalog.code(), "invalid_probabilistic_model");
        assert_eq!(record.catalog.cause(), "negative-reward");
        let analysis_request = world.request("Fraction", ModelCheckLimits::default());
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let records = analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                analysis_request,
                output_limits.value,
            )],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output");
        assert!(matches!(
            records[0].terminal().unwrap().value(),
            fsl_replay::TerminalValue::Declined {
                cause: fsl_replay::ProofRefusalCause::InvalidInput,
                ..
            }
        ));
        assert!(records[0].exact_probabilistic.is_none());
        assert!(records[0].counterexample().is_none());
    }
    let model = periodic_model(0, "1: 1, 3: 1", "1", false);
    let world = World::with_objects(&model, &[]);
    let analysis_request = world.request("Fraction", ModelCheckLimits::default());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            output_limits.value,
        )],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    assert!(matches!(
        records[0]
            .terminal()
            .expect("no instance is a terminal record")
            .value(),
        fsl_replay::TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInstance)
    ));
    assert!(records[0].exact_probabilistic.is_none());
}

/// The checker's reading of the producer's empty weighted document for
/// `name`: the checker rereads the subject with its own code.
fn checker_reading(
    world: &World,
    name: &str,
    system: &ModelSystem<'_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let item = claim_identity(world.claim(name)).unwrap();
    let root = TestRoot::new();
    let exec =
        fsl_analyze::exact_probabilistic::ItemExec::new(root.exec(), limits().state_edge_visits);
    let document = fsl_analyze::analyze::weighted_long_run_document(
        system,
        world.claim(name),
        &item,
        vec![],
        vec![],
        limits(),
        &Cancel::new(),
        &exec,
    )?;
    let bytes =
        write_weighted_long_run_probability_certificate(&document, limits(), &Cancel::new())?;
    world.checker().check_document(
        world.package.checked().probabilistic_model().claims(),
        &item,
        &bytes,
        limits(),
        &Cancel::new(),
    )
}

fn deferred_reward_model(transient: bool, undefined: bool) -> Model {
    let mut model = periodic_model(if transient { 2 } else { 0 }, "1: 1, 3: 1", "1", false);
    let operation = if transient { 2 } else { 0 };
    model.operations[operation]
        .parameters
        .push(("who", format!("ix://{}/Server", model.package)));
    let expression = if undefined {
        model
            .body
            .push_str("\nfunction undefined_weight using v(): Integer pure { 1 mod 0 }\n");
        "if who = who then undefined_weight() else 1"
    } else {
        "if who = who then -1 else 1"
    };
    if transient {
        model.body.push_str(&format!(
            "\nreward duration on Server::enter = {expression};\n"
        ));
    } else {
        model.body = model.body.replace(
            "reward duration on Server::a = d;",
            &format!("reward duration on Server::a = {expression};"),
        );
    }
    model
}

#[trace("TC-1402", "FR-201-AC-34")]
#[test]
fn admitted_object_parameter_draws_do_not_coerce_negative_weight_to_zero() {
    for transient in [false, true] {
        let world = World::new(&deferred_reward_model(transient, false));
        let system = ModelSystem::new(
            world.subject().simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("object-domain reward is deferred by FR187 admission");
        // The producer writes the objective it reads; the checker's own
        // subject refuses the negative reachable weight.
        assert!(matches!(
            checker_reading(&world, "Fraction", &system),
            Err(ProbabilityDocumentError::Unsupported)
        ));
        let analysis_request = world.request("Fraction", ModelCheckLimits::default());
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let records = analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                analysis_request,
                output_limits.value,
            )],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output");
        let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &records[0].settlement
        else {
            panic!("{:?}", records[0]);
        };
        assert_eq!(disposed.kind, DispositionKind::Unsupported);
        assert!(records[0].terminal().is_none());
        assert!(records[0].exact_probabilistic.is_none());
    }
}

#[trace("TC-1402", "FR-201-AC-34")]
#[test]
fn undefined_actual_weights_and_predicates_preserve_typed_nonacceptance() {
    for transient in [false, true] {
        let world = World::new_with_mode(
            &deferred_reward_model(transient, true),
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let system = ModelSystem::new(
            world.subject().simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("object-domain reward is deferred by FR187 admission");
        // The checker's own subject keeps the undefined weight's typed stop.
        assert!(matches!(
            checker_reading(&world, "Fraction", &system),
            Err(ProbabilityDocumentError::Build(_))
        ));
        let analysis_request = world.request("Fraction", ModelCheckLimits::default());
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let records = analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                analysis_request,
                output_limits.value,
            )],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output");
        assert!(records[0].exact_probabilistic.is_none());
        assert!(!matches!(
            records[0].terminal().map(|record| record.value()),
            Some(fsl_replay::TerminalValue::Proved { .. } | fsl_replay::TerminalValue::Refuted)
        ));
    }
    let source = "reward duration on Coin::drop = 1;\nprobabilistic Fraction using inf on M over (c: M::Coin) under Even on origin { long_run_fraction holds(c.v = 0) weighted by duration >= rational(1,2) }\n";
    let world = World::new(&prob_world::coin(source));
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let identity = claim_identity(world.claim("Fraction")).unwrap();
    let root = TestRoot::new();
    let exec =
        fsl_analyze::exact_probabilistic::ItemExec::new(root.exec(), limits().state_edge_visits);
    assert!(
        matches!(fsl_analyze::analyze::weighted_long_run_document(&system,world.claim("Fraction"),&identity,vec![],vec![],limits(),&Cancel::new(),&exec),Err(ProbabilityDocumentError::UndefinedPredicate(fsl_eval::temporal::UndefinedCause::Family(ref cause))) if cause.reason==filament_semantic_value::catalog::UndefinedReason::AbsentKey)
    );
}

fn quantity_availability(tick: &str, repair: &str) -> World {
    let extra = format!(
        "dimension Time;\nunit ms : Time = rational(1,1);\nunit s : Time = rational(1000,1) * ms;\ndimension Length;\nunit m : Length = rational(1,1);\nreward duration on Server::tick = {tick};\nreward duration on Server::repair = {repair};\n"
    );
    availability_with_claims(
        claim("Lower", "s.phase = 0", ">= rational(600,601)"),
        &extra,
    )
}
#[trace("TC-1402", "FR-201-AC-31", "FR-201-AC-33")]
#[test]
fn checked_weight_units_and_equivalent_expressions_are_not_display_aliases() {
    let world = quantity_availability("1 ms", "3 ms");
    let bytes = produce(&world, "Lower");
    let document =
        read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new()).unwrap();
    assert!(document
        .weight
        .unit
        .as_ref()
        .unwrap()
        .declared_key()
        .is_some());
    assert_eq!(document.certificate.components[0].value, ratio(600, 601));
    assert_eq!(
        document.certificate.components[0].bias[1].value,
        ratio(-2000, 601)
    );
    let equivalent = quantity_availability(
        "convert<Quantity<ms>>(rational(1,1000) s)",
        "convert<Quantity<ms>>(rational(3,1000) s)",
    );
    let equivalent_bytes = produce(&equivalent, "Lower");
    let equivalent_doc =
        read_weighted_long_run_probability_certificate(&equivalent_bytes, limits(), &Cancel::new())
            .unwrap();
    assert_eq!(equivalent_doc.weight, document.weight);
    assert_eq!(
        equivalent_doc.certificate.components,
        document.certificate.components
    );
    let rebound = rebound(&equivalent, "Lower", &document);
    assert!(accepted(&equivalent, "Lower", &rebound));
    let other = quantity_availability("1 s", "3 s");
    let other_doc = read_weighted_long_run_probability_certificate(
        &produce(&other, "Lower"),
        limits(),
        &Cancel::new(),
    )
    .unwrap();
    assert_ne!(other_doc.weight.unit, document.weight.unit);
    let mut wrong = document;
    wrong.weight.unit = other_doc.weight.unit;
    let bytes =
        write_weighted_long_run_probability_certificate(&wrong, limits(), &Cancel::new()).unwrap();
    assert!(matches!(
        check(&world, "Lower", &bytes, &Cancel::new(), limits()),
        Err(ProbabilityDocumentError::ObjectiveMismatch)
    ));
    let compound = quantity_availability("(1 ms) / (1 m)", "(3 ms) / (1 m)");
    let compound_bytes = produce(&compound, "Lower");
    let compound_doc =
        read_weighted_long_run_probability_certificate(&compound_bytes, limits(), &Cancel::new())
            .unwrap();
    assert_eq!(
        compound_doc
            .weight
            .unit
            .as_ref()
            .unwrap()
            .compound_terms()
            .unwrap()
            .len(),
        2
    );
    assert!(accepted(&compound, "Lower", &compound_doc));
}

/// FR-199-AC-4 and AC-5 (TC-2177): a component whose every cycle has weight 0
/// takes its unweighted fraction, `1800/1801` for the availability model, and
/// its certificate passes the independent check; a positive-weight document
/// rebound to that claim is rejected.
#[trace("TC-2177", "FR-199-AC-4", "FR-199-AC-5")]
#[test]
fn zero_weight_certificate_checks() {
    let zero_claim = || claim("Zero", "s.phase = 0", ">= rational(999,1000)");
    let world = availability_with_claims(
        zero_claim(),
        "reward duration on Server::tick = 0;\nreward duration on Server::repair = 0;\n",
    );
    let bytes = produce(&world, "Zero");
    let document =
        read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new()).unwrap();
    assert_eq!(document.certificate.components.len(), 1);
    assert_eq!(document.certificate.components[0].value, ratio(1800, 1801));
    assert!(accepted(&world, "Zero", &document));

    // The positive weights differ, so their gain-bias pair is not the
    // unweighted one, while their fraction still meets the claim's bound: only
    // the weights the checker derives from the checked rewards can reject it.
    let positive = availability_with_claims(
        zero_claim(),
        "reward duration on Server::tick = 1000;\nreward duration on Server::repair = 1001;\n",
    );
    let positive_document = read_weighted_long_run_probability_certificate(
        &produce(&positive, "Zero"),
        limits(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(positive_document.certificate.components.len(), 1);
    let component = &positive_document.certificate.components[0];
    assert_eq!(component.value, ratio(1_800_000, 1_801_001));
    assert!(accepted(&positive, "Zero", &positive_document));

    let offered = rebound(&world, "Zero", &positive_document);
    let offered_bytes =
        write_weighted_long_run_probability_certificate(&offered, limits(), &Cancel::new())
            .unwrap();
    assert!(matches!(
        check(&world, "Zero", &offered_bytes, &Cancel::new(), limits()),
        Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
            if rejection.rule == ProbabilityCertificateRule::InequalityFails
                && matches!(&rejection.at, ProbabilityCertificateLocus::ProductState(state) if state == &component.bias[0].state)
    ));
}
