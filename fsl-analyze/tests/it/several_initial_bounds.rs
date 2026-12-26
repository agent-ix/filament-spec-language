// SPDX-License-Identifier: AGPL-3.0-or-later
//! Claims over two initial states with different values (FR-203, FR-1042):
//! the producer settles, bounds and lists every initial state, and the
//! independent checker reads a document at the least favourable one,
//! whichever comes first.

use crate::prob_world::{self, World};
use crate::probability_forgery_support::check;
use base64::Engine as _;
use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::{
    analyze_items, claim_identity, exact_probabilistic_item, AnalyzeRecord, Engines,
};
use fsl_replay::{
    ExactOrBounds, ExactProbabilityCertificateCheck, IncompleteCause, ModelCheckLimits,
    ProbabilityCertificateLocus, ProbabilityCertificateRule, ProofBasis, TerminalValue,
};
use fsl_replay_base::test_support::{fixture_less, fixture_rational, fixture_sub};
use ix_trace_rs::trace;

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

/// Two loops over `phase`, one operation each: `fast` from 0 and `slow` from
/// 2, each drawing the next phase by its weights. Phases 1 and 3 are terminal.
fn two_loops(fast: &str, slow: &str, claims: &[(&str, &str)], initials: &[i64]) -> World {
    two_loops_with("Even", fast, slow, "", claims, initials)
}

/// [`two_loops`] under `scheduler`, with `extra` declarations.
fn two_loops_with(
    scheduler: &str,
    fast: &str,
    slow: &str,
    extra: &str,
    claims: &[(&str, &str)],
    initials: &[i64],
) -> World {
    let claims = claims
        .iter()
        .map(|(name, body)| format!("probabilistic {name} using inf on M over (x: M::Item) under {scheduler} on origin {{ {body} }}"))
        .collect::<Vec<_>>()
        .join("\n");
    let phase = "ix://test/qsl4498/Phase";
    let model = prob_world::Model {
        package: "test/qsl4498",
        object: "Item",
        population: "items",
        key: "x",
        integers: vec![("Phase", 0, 3)],
        fields: vec![("phase", phase.to_owned())],
        operations: ["fast", "slow"]
            .into_iter()
            .map(|name| prob_world::Operation {
                name,
                parameters: vec![("next", phase.to_owned())],
                modifies: vec!["phase"],
                deletes: false,
            })
            .collect(),
        body: format!(
            "pre LiveFast using v on M::Item::fast {{ self.phase = 0 }}\n\
             post Fasted using v on M::Item::fast {{ self.phase = next }}\n\
             pre LiveSlow using v on M::Item::slow {{ self.phase = 2 }}\n\
             post Slowed using v on M::Item::slow {{ self.phase = next }}\n\
             random Item::fast(next) ~ {{ {fast} }};\n\
             random Item::slow(next) ~ {{ {slow} }};\n\
             terminal Done using v on M when {{ self.phase = 1 or self.phase = 3 }};\n\
             {extra}\
             workload Even on M {{ weight Item::fast = 1; weight Item::slow = 1; }}\n{claims}\n"
        ),
        initial: serde_json::json!({"phase": {"integer": "0"}}),
    };
    let initials = initials
        .iter()
        .map(|phase| serde_json::json!({"phase": {"integer": phase.to_string()}}))
        .collect::<Vec<_>>();
    World::with_initials(&model, &initials)
}

/// Retry loops into phase 1 paying 20 a try at 1/2 (cost 40) and 1 at 1/10
/// (cost 10), with claims on both sides of their costs.
pub(crate) fn costs(initials: &[i64]) -> World {
    costs_under("Even", initials)
}

/// [`costs`] under `scheduler`.
pub(crate) fn costs_under(scheduler: &str, initials: &[i64]) -> World {
    let claims = [
        ("True", ">= rational(1, 2)"),
        ("False", ">= rational(15, 1)"),
        ("Capped", "<= rational(15, 1)"),
        ("Floor", ">= rational(5, 1)"),
        ("Ceiling", "<= rational(50, 1)"),
    ]
    .map(|(name, bound)| {
        (
            name,
            format!("expected accumulate cost until holds(x.phase = 1) {bound}"),
        )
    });
    let claims = claims
        .iter()
        .map(|(name, body)| (*name, body.as_str()))
        .collect::<Vec<_>>();
    two_loops_with(
        scheduler,
        "0: 1, 1: 1",
        "2: 9, 1: 1",
        "reward cost on Item::fast = 20;\n reward cost on Item::slow = 1;\n",
        &claims,
        initials,
    )
}

/// [`costs`] with the two loops joined: `fast` moves to phase 2 or 1 and
/// `slow` back to phase 0 or on to 1, so each initial state reaches the other.
pub(crate) fn chained_costs(scheduler: &str, initials: &[i64]) -> World {
    two_loops_with(
        scheduler,
        "2: 1, 1: 1",
        "0: 1, 1: 9",
        "reward cost on Item::fast = 20;\n reward cost on Item::slow = 1;\n",
        &[
            (
                "False",
                "expected accumulate cost until holds(x.phase = 1) >= rational(15, 1)",
            ),
            (
                "Capped",
                "expected accumulate cost until holds(x.phase = 1) <= rational(15, 1)",
            ),
        ],
        initials,
    )
}

/// A long-run fraction of phase 1 on each side of 3/5.
const FRACTIONS: &[(&str, &str)] = &[
    (
        "Floor",
        "long_run_fraction holds(x.phase = 1) >= rational(1,4)",
    ),
    (
        "Ceiling",
        "long_run_fraction holds(x.phase = 1) <= rational(7,8)",
    ),
    (
        "High",
        "long_run_fraction holds(x.phase = 1) >= rational(3,5)",
    ),
    (
        "Tight",
        "long_run_fraction holds(x.phase = 1) <= rational(3,5)",
    ),
];

/// The loops of [`reachability`] as long-run fractions of phase 1: 1/2 from
/// phase 0 and 3/4 from phase 2.
fn fractions(scheduler: &str, initials: &[i64]) -> World {
    two_loops_with(
        scheduler,
        "0: 1, 1: 1, 3: 1",
        "2: 1, 1: 3, 3: 1",
        "",
        FRACTIONS,
        initials,
    )
}

/// `name` is refuted by a witness rooted at the initial state that violates
/// its bound: the one `violating` alone starts from.
fn refuted_from(world: &World, alone: &World, name: &str, context: &str) -> Option<String> {
    let record = run(world, name, |_| {});
    let value = record.terminal().map(|terminal| terminal.value());
    if !matches!(value, Some(TerminalValue::Refuted)) {
        return Some(format!("{context} {name}: not refuted: {value:?}"));
    }
    let expected = run(alone, name, |_| {});
    let key = |record: &AnalyzeRecord| {
        record
            .probabilistic_counterexample
            .as_ref()
            .map(|witness| witness.evidence().initial_key.clone())
    };
    (key(&record).is_none() || key(&record) != key(&expected)).then(|| {
        format!("{context} {name}: the witness is not rooted at the violating initial state")
    })
}

/// One initial state meets the bound and the other misses it, in both orders:
/// the refutation is reproduced from the state that misses it.
#[trace("FR-203-AC-24", "FR-202-AC-49")]
#[test]
fn qsl4498_a_split_expected_reward_is_refuted_from_the_violating_initial_state() {
    let mut wrong = Vec::new();
    for scheduler in ["Even", "every scheduler"] {
        for order in [[0, 2], [2, 0]] {
            let world = costs_under(scheduler, &order);
            let context = format!("{scheduler} {order:?}");
            // Cost 10 misses `>= 15`; cost 40 misses `<= 15`.
            for (name, violating) in [("False", 2), ("Capped", 0)] {
                let alone = costs_under(scheduler, &[violating]);
                wrong.extend(refuted_from(&world, &alone, name, &context));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Both initial states meet the bound: proved, whichever comes first.
#[trace("FR-203-AC-24")]
#[test]
fn qsl4498_a_workload_expected_reward_proves_over_two_initial_states() {
    let mut wrong = Vec::new();
    for order in [[0, 2], [2, 0]] {
        for name in ["Floor", "Ceiling"] {
            let record = run(&costs(&order), name, |_| {});
            let value = record.terminal().map(|terminal| terminal.value());
            if !matches!(value, Some(TerminalValue::Proved { .. })) {
                wrong.push(format!("{order:?} {name}: {value:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// A long-run fraction split over two initial states, in both orders.
#[trace("FR-203-AC-25", "FR-202-AC-49")]
#[test]
fn qsl4498_a_split_long_run_fraction_is_refuted_from_the_violating_initial_state() {
    let mut wrong = Vec::new();
    for scheduler in ["Even", "every scheduler"] {
        for order in [[0, 2], [2, 0]] {
            let world = fractions(scheduler, &order);
            let context = format!("{scheduler} {order:?}");
            for (name, violating) in [("High", 0), ("Tight", 2)] {
                let alone = fractions(scheduler, &[violating]);
                wrong.extend(refuted_from(&world, &alone, name, &context));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Reachability of phase 1 is 1/2 from phase 0 and 3/4 from phase 2: each
/// loop ends in 1 or 3, in the ratio 1:1 and 3:1.
pub(crate) fn reachability(initials: &[i64]) -> World {
    let claims = [
        ("Low", ">= rational(1,4)"),
        ("High", ">= rational(3,5)"),
        ("Wide", "<= rational(9,10)"),
        ("Tight", "<= rational(3,5)"),
        ("AtLeast", ">= rational(1,2)"),
        ("AtMost", "<= rational(3,4)"),
    ]
    .map(|(name, bound)| {
        (
            name,
            format!("probability {bound} [ eventually holds(x.phase = 1) ]"),
        )
    });
    let claims = claims
        .iter()
        .map(|(name, body)| (*name, body.as_str()))
        .collect::<Vec<_>>();
    two_loops("0: 1, 1: 1, 3: 1", "2: 1, 1: 3, 3: 1", &claims, initials)
}

pub(crate) fn run(
    world: &World,
    name: &str,
    set: impl FnOnce(&mut fsl_analyze::exact_probabilistic::ExactProbLimits),
) -> AnalyzeRecord {
    let mut request = world.request(name, ModelCheckLimits::default());
    set(&mut request.limits);
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = crate::route::TestRoot::new();
    analyze_items(
        &Engines::fsl().expect("EN-5 registers"),
        vec![exact_probabilistic_item(
            fsl_foundation::RequestIndex::new(0),
            request,
            output_limits.value,
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the analysis output allowance admits this request")
    .remove(0)
}

/// The proof basis of a `proved` record and its claim-side document.
pub(crate) fn proved(record: &AnalyzeRecord) -> (&ProofBasis, serde_json::Value) {
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("the claim settles: {record:#?}"));
    let TerminalValue::Proved { basis, .. } = terminal.value() else {
        panic!("proved: {record:#?}");
    };
    let document = terminal
        .exact_certificate_document()
        .expect("a certified proof keeps its document");
    (
        basis,
        serde_json::from_slice(document).expect("a certificate document is JSON"),
    )
}

/// `document` written for claim `name`: its identity alone changes, since
/// claims of one event differ only in their bound, which no document carries.
pub(crate) fn for_claim(
    world: &World,
    name: &str,
    document: &serde_json::Value,
) -> serde_json::Value {
    let identity = claim_identity(world.claim(name)).expect("the claim has a checked identity");
    let mut written = document.clone();
    let node = fsl_foundation::node_wire::WireNodeId(identity.node().clone());
    written["identity"] = serde_json::json!({
        "model": identity.model().map(|model| model.as_str()),
        "node_id": serde_json::to_value(node).expect("a node identity encodes"),
        "ordinal": identity.ordinal(),
    });
    written
}

/// The product state a `ThresholdMissed` rejection names.
fn missed_at(
    world: &World,
    name: &str,
    document: &serde_json::Value,
) -> ProbabilityCertificateLocus {
    let checked = check(world, name, document);
    let Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) = checked else {
        panic!("{name}: a false claim is rejected: {checked:?}");
    };
    assert_eq!(
        rejection.rule,
        ProbabilityCertificateRule::ThresholdMissed,
        "{name}"
    );
    rejection.at
}

/// A true claim's entries, in initial-state order, enclose `values` and its
/// aggregate encloses `claim_value`.
fn assert_entries(basis: &ProofBasis, values: &[Rational], claim_value: &Rational, exact: bool) {
    let entries = match basis {
        ProofBasis::ExactValue { value, entries, .. } if exact => {
            assert_eq!(value.value(), claim_value);
            entries
        }
        ProofBasis::ValueBounds {
            lower,
            upper,
            entries,
            ..
        } if !exact => {
            assert!(!fixture_less(claim_value, lower.value()));
            assert!(
                matches!(upper, fsl_replay::ExactBound::Finite(upper) if !fixture_less(upper.value(), claim_value))
            );
            entries
        }
        other => panic!("exact {exact}: {other:?}"),
    };
    assert_eq!(entries.len(), values.len());
    for (index, (entry, value)) in entries.iter().zip(values).enumerate() {
        assert_eq!(usize::try_from(entry.initial).ok(), Some(index));
        match &entry.value {
            ExactOrBounds::Exact { value: offered } => assert_eq!(offered.value(), value),
            ExactOrBounds::Bounds { lower, upper } => {
                assert!(!fixture_less(value, lower.value()));
                assert!(
                    matches!(upper, fsl_replay::ExactBound::Finite(upper) if !fixture_less(upper.value(), value))
                );
            }
        }
    }
}

/// Exact and interval documents of a true claim, rewritten for a claim whose
/// threshold one initial state misses, are rejected at that state in both
/// orders; the true claim lists both states.
#[trace("FR-1042-AC-36", "FR-203-AC-23")]
#[test]
fn qsl4498_reachability_is_read_at_the_least_favourable_initial_state() {
    for exact in [true, false] {
        for (order, values) in [
            ([0, 2], [ratio(1, 2), ratio(3, 4)]),
            ([2, 0], [ratio(3, 4), ratio(1, 2)]),
        ] {
            let world = reachability(&order);
            let roots = super::probability_settlement_identity::known_roots(&world, "Low");
            let bits = |limits: &mut fsl_analyze::exact_probabilistic::ExactProbLimits| {
                if !exact {
                    limits.max_rational_bits = 1;
                }
            };
            for (truth, falsity, claim_value) in
                [("Low", "High", ratio(1, 2)), ("Wide", "Tight", ratio(3, 4))]
            {
                let record = run(&world, truth, bits);
                let (basis, document) = proved(&record);
                assert_entries(basis, &values, &claim_value, exact);
                assert!(matches!(
                    check(&world, truth, &document),
                    Ok(ExactProbabilityCertificateCheck::Accepted(_))
                ));
                let at = missed_at(&world, falsity, &for_claim(&world, falsity, &document));
                let offending = if falsity == "High" { 0 } else { 2 };
                let index = order
                    .iter()
                    .position(|phase| *phase == offending)
                    .expect("the known phase is initial");
                assert_eq!(at, ProbabilityCertificateLocus::ProductState(roots[index].clone()),
                    "exact {exact}, {order:?}, {falsity}: the independently keyed phase-{offending} root");
                let record = run(&world, falsity, bits);
                assert!(
                    !matches!(
                        record.terminal().map(|terminal| terminal.value()),
                        Some(TerminalValue::Proved { .. })
                    ),
                    "{order:?} {falsity}: {record:#?}"
                );
            }
        }
    }
}

/// One initial state equal to the threshold never separates from it, so the
/// interval stops at the precision limit with the claim's own ends: the least
/// under `>=` and the greatest under `<=`.
#[trace("FR-203-AC-23", "FR-198-AC-8")]
#[test]
fn qsl4498_a_reachability_precision_budget_reports_the_claim_ends() {
    for order in [[0, 2], [2, 0]] {
        let world = reachability(&order);
        for (name, value) in [("AtLeast", ratio(1, 2)), ("AtMost", ratio(3, 4))] {
            let record = run(&world, name, |limits| {
                limits.max_rational_bits = 1;
                limits.max_iterations = 40;
                limits.precision_bits = 8;
                limits.max_precision_bits = 8;
            });
            let Some(TerminalValue::Incomplete(IncompleteCause::PrecisionBudget { lower, upper })) =
                record.terminal().map(|terminal| terminal.value())
            else {
                panic!("{order:?} {name}: a precision budget: {record:#?}");
            };
            let (lower, upper) = (lower.value(), upper.value());
            assert!(
                !fixture_less(&value, lower)
                    && !fixture_less(upper, &value)
                    && !fixture_less(&ratio(1, 8), &fixture_sub(upper, lower)),
                "{order:?} {name}: {lower:?} {value:?} {upper:?}"
            );
            let other_root = if name == "AtLeast" {
                ratio(3, 4)
            } else {
                ratio(1, 2)
            };
            assert!(
                fixture_less(&other_root, lower) || fixture_less(upper, &other_root),
                "{order:?} {name}: the aggregate encloses only the least-favourable root's value"
            );
        }
    }
}

/// Successful fraction proofs retain each root rather than the aggregate alone.
#[trace("FR-203-AC-25")]
#[test]
fn qsl4498_long_run_exact_entries_keep_both_roots_in_both_modes() {
    for scheduler in ["Even", "every scheduler"] {
        for (order, values) in [
            ([0, 2], [ratio(1, 2), ratio(3, 4)]),
            ([2, 0], [ratio(3, 4), ratio(1, 2)]),
        ] {
            let world = fractions(scheduler, &order);
            for (name, aggregate) in [("Floor", ratio(1, 2)), ("Ceiling", ratio(3, 4))] {
                let record = run(&world, name, |_| {});
                let (basis, _) = proved(&record);
                assert_entries(basis, &values, &aggregate, true);
                let root = crate::route::TestRoot::new();
                let mut exec = root.exec();
                let system = fsl_eval::simulation::model::ModelSystem::new(
                    world.subject().simulation,
                    &mut exec,
                )
                .expect("the initial binding is independently admitted");
                let binding = crate::prob_world::fixture_claim_binding(&system, world.claim(name))
                    .expect("the claim has its authored over binding")
                    .reference;
                let ProofBasis::ExactValue { entries, .. } = basis else {
                    unreachable!()
                };
                assert!(entries
                    .iter()
                    .all(|entry| entry.binding.as_ref() == Some(&binding)
                        && entry.instance.is_none()));
                for (phase, value) in order.iter().zip(&values) {
                    let alone = fractions(scheduler, &[*phase]);
                    let record = run(&alone, name, |_| {});
                    assert_entries(proved(&record).0, std::slice::from_ref(value), value, true);
                }
            }
        }
    }
}

/// FR-201: a state-event document over one initial state does not prove the
/// claim over two: the checker values every initial state, acyclic or cyclic.
#[trace("FR-201-AC-17", "FR-201-AC-62", "FR-203-AC-23")]
#[test]
fn qsl4498_a_state_event_document_of_one_initial_state_does_not_cover_two() {
    let claims = [
        (
            "Until",
            "probability >= rational(2,5) [ holds(x.phase <= 2) until holds(x.phase = 1) ]",
        ),
        (
            "UntilFloor",
            "probability >= rational(1,10) [ holds(x.phase <= 2) until holds(x.phase = 1) ]",
        ),
    ];
    for (fast, slow) in [
        ("1: 1, 3: 1", "1: 1, 3: 4"),
        ("0: 1, 1: 1, 3: 1", "2: 1, 1: 1, 3: 4"),
    ] {
        let one = two_loops(fast, slow, &claims, &[0]);
        let record = run(&one, "Until", |_| {});
        let (_, document) = proved(&record);
        for order in [[0, 2], [2, 0]] {
            let two = two_loops(fast, slow, &claims, &order);
            let checked = check(&two, "Until", &document);
            assert!(
                matches!(checked, Ok(ExactProbabilityCertificateCheck::Rejected(ref rejection))
                    if rejection.rule == ProbabilityCertificateRule::Malformed),
                "{fast} {order:?}: {checked:?}"
            );
            let record = run(&two, "UntilFloor", |_| {});
            let (basis, full) = proved(&record);
            let values = order.map(|phase| if phase == 0 { ratio(1, 2) } else { ratio(1, 5) });
            assert_entries(basis, &values, &ratio(1, 5), true);
            assert!(
                matches!(
                    check(&two, "UntilFloor", &full),
                    Ok(ExactProbabilityCertificateCheck::Accepted(_))
                ),
                "{fast} {order:?}: complete coverage proves the true claim"
            );
        }
    }
}

/// Both initials reach the same stopped graph: p0 = p2/2 and
/// p2 = 9/10 + p0/10, so p0 = 9/19 and p2 = 18/19.
#[trace("FR-202-AC-51", "FR-203-AC-23")]
#[test]
fn a_cyclic_until_witness_naming_a_satisfying_initial_state_misses_the_threshold() {
    use fsl_eval::simulation::{model::ModelSystem, TransitionSystem as _};
    for order in [[0, 2], [2, 0]] {
        let world = two_loops_with(
            "Even",
            "2: 1, 3: 1",
            "0: 1, 1: 9",
            "",
            &[(
                "V",
                "probability >= rational(3,5) [ holds(x.phase <= 2) until holds(x.phase = 1) ]",
            )],
            &order,
        );
        let record = run(&world, "V", |_| {});
        assert!(
            matches!(
                record.terminal().map(|terminal| terminal.value()),
                Some(TerminalValue::Refuted)
            ),
            "{record:#?}"
        );
        let evidence = record
            .probabilistic_counterexample
            .as_ref()
            .unwrap()
            .evidence();
        let mut witness = crate::state_probabilistic_replay::copy_witness(&world, evidence);
        let checker = world.checker();
        let limits = fsl_replay::ExactProbLimits::default();
        assert!(matches!(
            checker.replay_witness(&witness.item, &witness, &limits, &Cancel::new()),
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ));
        let system = ModelSystem::new(
            world.subject().simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap();
        let good = system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .unwrap()
            .remove(order.iter().position(|phase| *phase == 2).unwrap());
        let raw = system
            .state_key(
                &good,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &crate::route::TestRoot::new().exec(),
            )
            .unwrap()
            .0;
        let key = fsl_replay::model_state_product_key(witness.binding.as_ref(), &raw).unwrap();
        assert_ne!(key, witness.initial_key);
        assert!(
            witness.scheduler.is_empty(),
            "resolved workload has no scheduler"
        );
        witness.initial = good;
        witness.initial_key = key.clone();
        let replay = checker.replay_witness(&witness.item, &witness, &limits, &Cancel::new());
        assert!(
            matches!(replay,Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(ref rejection))
            if rejection.rule == ProbabilityCertificateRule::ThresholdMissed && rejection.at == ProbabilityCertificateLocus::ProductState(key)),
            "{replay:?}"
        );
    }
}

/// A long-run witness renamed to the initial state that meets the bound is
/// rejected at that root. Both transient states reach one another: x = y/2,
/// y = x/10 + 9/10, giving fractions 9/19 and 18/19. The same scheduler rows
/// and certificate cover either root, so policy admission cannot mask the check.
#[trace("FR-202-AC-49")]
#[test]
fn qsl4498_a_long_run_witness_naming_a_satisfying_initial_state_is_rejected() {
    let mut wrong = Vec::new();
    for scheduler in ["Even", "every scheduler"] {
        for order in [[0, 2], [2, 0]] {
            let world =
                two_loops_with(scheduler, "2: 1, 3: 1", "0: 1, 1: 9", "", FRACTIONS, &order);
            let satisfying = std::cell::RefCell::new(None);
            crate::false_claim_witnesses::tampered(&world, "Tight", |witness| {
                *satisfying.borrow_mut() =
                    Some((witness.initial.clone(), witness.initial_key.clone()));
            });
            let (state, key) = satisfying.into_inner().expect("the phase 2 witness");
            let record = crate::false_claim_witnesses::tampered(&world, "High", |witness| {
                assert!(witness.initial_key != key, "the forgery changes the root");
                witness.initial = state.clone();
                witness.initial_key = key.clone();
            });
            let value = record.terminal().map(|terminal| terminal.value());
            let rule = if scheduler == "Even" {
                fsl_replay::CertificateRule::ThresholdMissed
            } else {
                fsl_replay::CertificateRule::InequalityFails
            };
            let rejected = matches!(value,
                Some(TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::CertificateRejected { rule: actual, at }
                )) if *actual == rule && matches!(at.as_locus(),
                    fsl_replay::CertificateLocus::ProbabilityProductState(actual) if actual == &key)
            );
            if !rejected {
                wrong.push(format!("{scheduler} {order:?}: {value:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// A finite-horizon budget stop reports the claim's interval, not that of
/// whichever initial state straddles the threshold first. Within three steps
/// phase 1 is reached with 13/27 from phase 0 and 93/125 from phase 2.
#[trace("FR-197-AC-4", "FR-203-AC-23")]
#[test]
fn qsl4498_a_finite_horizon_precision_budget_reports_the_claim_ends() {
    let claims = [("Below", "<= rational(12,25)"), ("Above", ">= rational(18,25)")]
        .map(|(name, bound)| {
            format!("probabilistic {name} using ev on M over (x: M::Item) under Even on origin {{ probability {bound} [ eventually[0,3] holds(x.phase = 1) ] }}\n")
        })
        .concat();
    let mut wrong = Vec::new();
    for order in [[0, 2], [2, 0]] {
        let world = two_loops_with(
            "Even",
            "0: 1, 1: 1, 3: 1",
            "2: 1, 1: 3, 3: 1",
            &claims,
            &[],
            &order,
        );
        // `<=` reads the greater value and `>=` the lesser.
        for (name, value) in [("Below", ratio(93, 125)), ("Above", ratio(13, 27))] {
            let record = run(&world, name, |limits| {
                limits.max_rational_bits = 2;
                limits.precision_bits = 4;
                limits.max_precision_bits = 4;
            });
            let terminal = record.terminal().map(|terminal| terminal.value());
            let Some(TerminalValue::Incomplete(IncompleteCause::PrecisionBudget { lower, upper })) =
                terminal
            else {
                wrong.push(format!("{order:?} {name}: {terminal:?}"));
                continue;
            };
            if fixture_less(&value, lower.value()) || fixture_less(upper.value(), &value) {
                wrong.push(format!(
                    "{order:?} {name}: {:?} .. {:?} misses {value:?}",
                    lower.value(),
                    upper.value()
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// FR-1042-AC-36's basis and rejection clauses, in both orders: past the
/// rational budget each entry encloses its own state's cost (40 from phase 0,
/// 10 from phase 2), the claim's interval encloses 10, the restated `>= 15`
/// document is rejected at the state of cost 10, and `<= 15` is not proved.
#[trace("FR-1042-AC-36", "FR-203-AC-24")]
#[test]
fn qsl4498_a_value_bound_basis_encloses_each_initial_value() {
    let cheapest = run(&costs(&[2]), "False", |_| {})
        .probabilistic_counterexample
        .expect("10 misses `>= 15`")
        .evidence()
        .initial_key
        .clone();
    let budget = |limits: &mut fsl_analyze::exact_probabilistic::ExactProbLimits| {
        limits.max_rational_bits = 5;
    };
    for order in [[0, 2], [2, 0]] {
        let world = costs(&order);
        let record = run(&world, "Floor", budget);
        let (basis, document) = proved(&record);
        let ProofBasis::ValueBounds { entries, .. } = basis else {
            panic!("{order:?}: value bounds: {basis:?}");
        };
        assert_entries(
            basis,
            &order.map(|phase| ratio(if phase == 0 { 40 } else { 10 }, 1)),
            &ratio(10, 1),
            false,
        );
        assert_eq!(entries.len(), 2, "{order:?}");
        assert_eq!(
            missed_at(&world, "False", &for_claim(&world, "False", &document)),
            ProbabilityCertificateLocus::ProductState(cheapest.clone()),
            "{order:?}"
        );
        let capped = run(&world, "Capped", budget);
        assert!(
            !matches!(
                capped.terminal().map(|terminal| terminal.value()),
                Some(TerminalValue::Proved { .. })
            ),
            "{order:?}: {capped:#?}"
        );
    }
}

/// Finite rewards retain root identity at exact and interval limits, including
/// the unchanged single-root controls, under either admitted scheduler mode.
#[trace("FR-1042-AC-36", "FR-203-AC-24")]
#[test]
fn qsl4498_reward_entries_cover_both_orders_modes_and_single_root_controls() {
    for scheduler in ["Even", "every scheduler"] {
        for order in [&[0, 2][..], &[2, 0][..], &[0][..], &[2][..]] {
            for bits in [5, 65_536] {
                let world = costs_under(scheduler, order);
                let values = order
                    .iter()
                    .map(|phase| ratio(if *phase == 0 { 40 } else { 10 }, 1))
                    .collect::<Vec<_>>();
                let ceiling = if order == [2] { "Capped" } else { "Ceiling" };
                let floor = values.iter().fold(&values[0], |best, value| {
                    if fixture_less(value, best) {
                        value
                    } else {
                        best
                    }
                });
                let maximum = values.iter().fold(&values[0], |best, value| {
                    if fixture_less(best, value) {
                        value
                    } else {
                        best
                    }
                });
                for (name, aggregate) in [("Floor", floor), (ceiling, maximum)] {
                    let record = run(&world, name, |limits| limits.max_rational_bits = bits);
                    let (basis, document) = proved(&record);
                    // The single cost-10 control fits the five-bit exact budget;
                    // cost 40 needs six bits and takes the interval path.
                    assert_entries(basis, &values, aggregate, bits != 5 || order == [2]);
                    assert!(
                        matches!(
                            check(&world, name, &document),
                            Ok(ExactProbabilityCertificateCheck::Accepted(_))
                        ),
                        "{scheduler} {order:?} bits={bits} {name}"
                    );
                    if name == "Floor" && order.contains(&2) {
                        let forged = for_claim(&world, "False", &document);
                        let rejected = check(&world, "False", &forged);
                        assert!(
                            matches!(rejected, Ok(ExactProbabilityCertificateCheck::Rejected(ref rejection))
                            if rejection.rule == ProbabilityCertificateRule::ThresholdMissed),
                            "{scheduler} {order:?} bits={bits}: {rejected:?}"
                        );
                    }
                }
            }
        }
    }
}

/// Omitting an initial lower row uses the base's least value. It cannot turn
/// a multi-root document into unchecked singleton coverage in either order.
#[trace("FR-1042-AC-18", "FR-1042-AC-36")]
#[test]
fn qsl4498_an_omitted_initial_lower_row_is_compared_at_that_root() {
    for scheduler in ["Even", "every scheduler"] {
        let alone = costs_under(scheduler, &[2]);
        let root = run(&alone, "False", |_| {})
            .probabilistic_counterexample
            .expect("the cost-10 state violates >=15")
            .evidence()
            .initial_key
            .clone();
        let encoded = base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(root.as_bytes());
        for order in [[0, 2], [2, 0]] {
            let world = costs_under(scheduler, &order);
            let record = run(&world, "Floor", |limits| limits.max_rational_bits = 5);
            let (_, mut document) = proved(&record);
            assert_eq!(document["kind"], "lower");
            for member in ["values", "ranking"] {
                let Some(rows) = document
                    .get_mut(member)
                    .and_then(serde_json::Value::as_array_mut)
                else {
                    assert_eq!(member, "ranking", "only the optional ranking may be absent");
                    continue;
                };
                let before = rows.len();
                rows.retain(|row| row["state"].as_str() != Some(encoded.as_str()));
                assert_eq!(
                    before,
                    rows.len() + 1,
                    "the initial root had a {member} row"
                );
            }
            assert_eq!(
                missed_at(&world, "Floor", &document),
                ProbabilityCertificateLocus::ProductState(root.clone()),
                "{scheduler} {order:?}"
            );
        }
    }
}
