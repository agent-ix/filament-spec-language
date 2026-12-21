// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 false-claim corpus entries for the EN-5 witness routes R-19 (the
//! probability witness) and R-20 (the undefined witness), QSL-3550. For a
//! witness route the entry is a true claim with a forged witness for it,
//! which the replay does not reproduce (`Parity`). The truth of each claim
//! is derived by hand in the test.

use crate::prob_world::{self, World};
use crate::probability_forgery_support::{never_proved, settled};
use filament_exact::Cancel;
use fsl_analyze::analyze::{analyze_items, claim_identity, exact_probabilistic_item, Engines};
use fsl_foundation::RequestIndex;
use fsl_replay::{
    ExactProbLimits, ModelCheckLimits, ProbabilisticCounterexample, ProbabilityUndefinedWitness,
    ProbabilityWitnessReplay, TerminalValue,
};
use ix_trace_rs::trace;

/// The refuted record analysis settles claim `claim` of `world` to.
fn refuted(world: &World, claim: &str) -> fsl_analyze::analyze::AnalyzeRecord {
    let record = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("the analyzer engines are available"),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                world.request(claim, ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(
        matches!(
            record
                .terminal()
                .expect("a terminal")
                .value()
                .native_value(),
            TerminalValue::Refuted
        ),
        "{claim}"
    );
    record
}

fn witness_of(world: &World, claim: &str) -> ProbabilisticCounterexample {
    let evidence = refuted(world, claim)
        .probabilistic_counterexample
        .expect("a refutation carries its witness");
    crate::state_probabilistic_replay::copy_witness(world, evidence.evidence())
}

/// R-19, the probability witness: on the `Link` a send is lost with 1/10
/// (`a`) or 1/5 (`b`) and the link stops after two sends.
///
/// Hand derivation: the least delivery mass over every scheduler is `1 -
/// (1/5)^2 = 24/25`, so at least 0.95 holds (`True95`) and at least 0.97
/// (`False97`) is false, its refutation being the scheduler that sends `b`
/// twice and its paths of non-delivery mass `1/25`. That witness written for
/// `True95` names paths whose mass `1/25 = 0.04` does not exceed the `0.05`
/// that a violation of at least 0.95 needs, so the replay does not reproduce
/// it.
#[trace("FR-1051-AC-16")]
#[test]
fn r19_a_witness_forged_for_a_true_probability_claim_is_not_reproduced() {
    let world = World::new(&prob_world::link(
        "probabilistic True95 using inf on M over (m: M::Msg) under every scheduler on origin { probability >= 0.95 [ eventually holds(m.delivered) ] }\n\
         probabilistic False97 using inf on M over (m: M::Msg) under every scheduler on origin { probability >= 0.97 [ eventually holds(m.delivered) ] }\n",
    ));
    let subject = world.checker();
    let limits = ExactProbLimits::default();
    let mut witness = witness_of(&world, "False97");
    assert!(matches!(
        subject.replay_witness(&witness.item, &witness, &limits, &Cancel::new()),
        Ok(ProbabilityWitnessReplay::Reproduced(_))
    ));
    witness.item = claim_identity(world.claim("True95")).expect("the claim has an identity");
    let forged = subject.replay_witness(&witness.item, &witness, &limits, &Cancel::new());
    assert!(
        matches!(forged, Ok(ProbabilityWitnessReplay::Parity)),
        "{forged:?}"
    );
    assert!(matches!(
        settled(&world, "True95"),
        TerminalValue::Proved { .. }
    ));
    assert!(never_proved(&world, "False97"));
}

/// The undefined witness analysis writes for claim `claim` of `world`.
fn undefined_witness(world: &World, claim: &str) -> ProbabilityUndefinedWitness {
    crate::exact_probabilistic_item::undefined_evidence(world, claim)
}

/// R-20, the undefined witness: the `Coin` has `v` 0 and `drop`, which
/// deletes the coin with 1/2, so the claim `always[0,3] holds(c.v = 0)`
/// reads `c.v` of a deleted coin.
///
/// Hand derivation: at position 0 the coin exists and `c.v = 0` is defined
/// and true; at position 1 the coin is gone on the dropped branch and the
/// read is undefined (`absent-key`), the first undefined read. A witness that
/// puts the undefined read at position 0, gives it another cause (division
/// by zero) or places it at the initial state names a read that is defined,
/// and the replay does not reproduce it (`Parity`).
#[trace("FR-1051-AC-16")]
#[test]
fn r20_an_undefined_witness_forged_at_a_defined_read_is_not_reproduced() {
    let world = World::new(&prob_world::coin(
        "probabilistic Open using ev on M over (c: M::Coin) under Even on origin \
         { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }",
    ));
    let subject = world.checker();
    let limits = world.request("Open", ModelCheckLimits::default()).limits;
    let replay = |witness: &ProbabilityUndefinedWitness| {
        subject.replay_undefined(&witness.path.item, witness, &limits, &Cancel::new())
    };
    let mut witness = undefined_witness(&world, "Open");
    assert!(matches!(
        replay(&witness),
        Ok(ProbabilityWitnessReplay::Reproduced(_))
    ));
    assert_eq!(witness.evaluation.site.position, 1);
    let assert_parity = |name: &str, forged: &ProbabilityUndefinedWitness| {
        let replayed = replay(forged);
        assert!(
            matches!(replayed, Ok(ProbabilityWitnessReplay::Parity)),
            "{name}: {replayed:?}"
        );
    };
    let original_position = std::mem::replace(&mut witness.evaluation.site.position, 0);
    assert_parity("position 0", &witness);
    witness.evaluation.site.position = original_position;
    let original_cause = std::mem::replace(
        &mut witness.evaluation.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero),
    );
    assert_parity("division by zero", &witness);
    witness.evaluation.cause = original_cause;
    witness.product_state = witness.path.initial_key.clone();
    assert_parity("the initial state", &witness);
    assert!(never_proved(&world, "Open"));
}

/// R-19, a reward subsystem witness over two initial states whose chains are
/// one, so the rows and the certificate cover the state a forgery names.
///
/// Hand derivation: from `phase = 0` a try costs 20 and moves to 2 or to 1,
/// each with 1/2; from `phase = 2` it costs 1 and moves to 0 with 1/10, else
/// to 1. So `x = 20 + y/2` and `y = 1 + x/10`: `x = 410/19`, `y = 60/19`.
/// `<= 15` is refuted from phase 0 alone; a witness naming phase 2 is false.
#[trace("FR-1051-AC-16", "FR-202-AC-49")]
#[test]
fn r19_a_witness_naming_a_satisfying_initial_state_is_rejected_threshold_missed() {
    let mut wrong = Vec::new();
    for scheduler in ["Even", "every scheduler"] {
        for order in [[0, 2], [2, 0]] {
            let world = crate::several_initial_bounds::chained_costs(scheduler, &order);
            // `>= 15` is refuted from the phase 2 state: its witness names it.
            let satisfying = std::cell::RefCell::new(None);
            tampered(&world, "False", |witness| {
                *satisfying.borrow_mut() =
                    Some((witness.initial.clone(), witness.initial_key.clone()));
            });
            let (state, key) = satisfying.into_inner().expect("the phase 2 witness");
            let record = tampered(&world, "Capped", |witness| {
                assert!(witness.initial_key != key, "the forgery changes the root");
                witness.initial = state.clone();
                witness.initial_key = key.clone();
            });
            let value = record.terminal().map(|terminal| terminal.value());
            let rejected = matches!(
                value,
                Some(TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::CertificateRejected {
                        rule: fsl_replay::CertificateRule::ThresholdMissed,
                        at,
                    }
                ))
                    if matches!(at.as_locus(), fsl_replay::CertificateLocus::ProbabilityProductState(actual) if actual == &key)
            );
            if !rejected {
                wrong.push(format!("{scheduler} {order:?}: {value:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// A disconnected scheduler witness cannot be renamed to a satisfying root:
/// its scheduler rows cover the old component, not the named root's chain.
/// This malformed scheduler is refused at replay admission; the connected
/// control above reaches the threshold check with valid scheduler coverage.
#[trace("FR-202-AC-49")]
#[test]
fn r19_a_witness_naming_a_satisfying_initial_state_is_rejected_malformed() {
    for order in [[0, 2], [2, 0]] {
        let world = crate::several_initial_bounds::costs_under("every scheduler", &order);
        let satisfying = std::cell::RefCell::new(None);
        tampered(&world, "False", |witness| {
            *satisfying.borrow_mut() = Some((witness.initial.clone(), witness.initial_key.clone()));
        });
        let (state, key) = satisfying.into_inner().expect("the cost-10 initial state");
        let record = tampered(&world, "Capped", |witness| {
            witness.initial = state.clone();
            witness.initial_key = key.clone();
        });
        let value = record.terminal().expect("the forgery settles").value();
        assert!(
            matches!(
                value,
                TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::ReplayRefused(
                    fsl_foundation::diagnostic::Code::InvalidRuntimeInput
                ))
            ),
            "{order:?}: {value:?}"
        );
    }
}

/// Analyze `claim` of `world`, altering its witness before replay.
pub(crate) fn tampered<'a>(
    world: &'a World,
    claim: &str,
    tamper: impl Fn(&mut ProbabilisticCounterexample) + 'a,
) -> fsl_analyze::analyze::AnalyzeRecord {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    analyze_items(
        &Engines::fsl().expect("the analyzer engines are available"),
        vec![
            fsl_analyze::analyze::exact_probabilistic_item_witness_tampered(
                RequestIndex::new(0),
                world.request(claim, ModelCheckLimits::default()),
                tamper,
                crate::route::value_limits(),
            ),
        ],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the declared analysis output allowance admits this request")
    .remove(0)
}
