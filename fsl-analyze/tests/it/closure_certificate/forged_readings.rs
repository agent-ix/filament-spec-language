// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 "No producer objects" guards for the closure checker (QSL-3501,
//! rows O-2 and O-9): a certificate written from a reading the checked
//! package does not give, checked by `check_closure` over the Counter
//! subject (`crate::counter`).
//!
//! Before QSL-3501 commit H the closure checker read a clause's atoms through
//! the letters the request carried (F-1), and evaluated an invariant by the
//! name the request carried (F-4), so both forged certificates were accepted
//! (recorded on main by commit A). The request now names the item by its
//! claim occurrence alone, and the checker builds its own letters and reads
//! the invariant's name from the checked package, so each forged
//! certificate is rejected as the hand-derived truth names.
//!
//! The truths are derived by hand from the Counter arithmetic: one counter
//! `c` from 0, `inc` enabled while `value < 3`, so `value` reaches 0, 1, 2
//! and 3 and no other value.

use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::InvariantClause;

use super::*;

/// F-1 (QSL-3501 O-2): `always holds(c.value <= 2)` is false at `value = 3`.
/// Lying letters that read every atom true make the producer's search write
/// a closure certificate, which the checker accepted on main while it read
/// atoms through the same letters. The package's own letters
/// (`clause_letters`) refute the clause, so the certificate is a forgery:
/// the checker, reading atoms with its own letters, rejects it `BadState` at
/// `value = 3` under the rejecting automaton state.
#[trace("TC-525", "FR-338-AC-1")]
#[test]
fn f1_lying_letters_certificate_is_rejected() {
    let world = world(CONTRACT, &[("c", 0)]);
    let reachable = world.reachable();
    assert_eq!(
        reachable.iter().map(|(_, values)| values[0]).max(),
        Some(3),
        "value reaches 3"
    );

    let honest = world.invariant("always holds(c.value <= 2)", |v| Some(v <= 2));
    let node = honest
        .package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause() == honest.clause())
        .expect("the clause is listed in its package graph");
    let system = ModelSystem::new(
        subject(
            &honest.package,
            &world.documents,
            world.initial.clone(),
            &world.extra.keys,
        )
        .simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let own = system.clause_letters(node, &crate::route::TestRoot::new().exec()).expect("the package's letters");
    let own_item = ModelCheckItem::Clause {
        clause: honest.clause(),
        letters: &own,
    };
    assert!(
        matches!(
            world.run_in(&honest.package, own_item),
            ModelCheckOutcome::Violated { .. }
        ),
        "the package's own reading refutes the clause"
    );

    let lying = world.invariant("always holds(c.value <= 2)", |_| Some(true));
    let forged = certificate(&lying.run(&world));
    super::assert_temporal_check(
        &check(&lying.request(&world), &forged),
        &rejected(
            CertificateRule::BadState,
            ProductStateRef {
                model_state: world.state_key(&[3]),
                automaton_state: honest
                    .translation(&world.objects()[0])
                    .key(SafetyState::Rejected)
                    .expect("encodes"),
            },
        ),
    );
}

/// F-4 (QSL-3501 O-2/O-9): `AtMostTwo` is false at `value = 3` and the weaker
/// `AtMostThree` holds everywhere. A producer item that names `AtMostTwo`'s
/// node and claim with `AtMostThree`'s name settles `AtMostTwo`'s key-context
/// root while it evaluates `AtMostThree`: the producer's search writes a
/// closure certificate under `AtMostTwo`'s root, which the checker accepted
/// on main while it evaluated the name the request carried. The request now
/// names the invariant by its node and claim alone, so the checker reads the
/// name `AtMostTwo` from the package and rejects the certificate `BadState`
/// at `value = 3`, as it rejects it for the honest `AtMostTwo` item.
#[trace("TC-2661", "FR-951-AC-1")]
#[test]
fn f4_invariant_named_by_a_weaker_invariant_is_rejected() {
    let body = format!("{CONTRACT}{AT_MOST}");
    let world = world(&body, &[("c", 0)]);
    let reachable = world.reachable();
    let two = state_clause(&world, "AtMostTwo");
    let three = state_clause(&world, "AtMostThree");
    let forged_item = ModelCheckItem::Invariant {
        clause: InvariantClause {
            name: three.name(),
            node: two.identity(),
            claim: two.claim(),
        },
    };
    let forged = certificate(&world.run_in(&world.package, forged_item));
    let root = invariant_translation(two);
    let bad = rejected(
        CertificateRule::BadState,
        ProductStateRef {
            model_state: world.state_key(&[3]),
            automaton_state: root.key(SafetyState::Rejected).expect("encodes"),
        },
    );
    let mut expected = closure(&reachable, &root).states;
    expected.sort();
    let mut states = forged.states.clone();
    states.sort();
    assert_eq!(states, expected, "keyed by AtMostTwo's root");
    super::assert_temporal_check(
        &check(&world.request(forged_item), &forged),
        &bad,
    );

    super::assert_temporal_check(
        &check(
            &world.request(
                ModelCheckItem::Invariant {
                    clause: InvariantClause::of(two),
                },
            ),
            &forged,
        ),
        &bad,
    );
}

/// V2 (QSL-3501 O-9): is a forged model evaluator reachable? The request's
/// subject reads every table from package `a`, whose invariant `AtMost` is
/// `value <= 2` (false at `value = 3`), and its evaluator is package `b`,
/// which differs from `a` only in that body (`value <= 3`, true
/// everywhere). On main `b` cannot serve `a`'s forms: the producer's search
/// over the paired input faults `model-expansion-invariant`, and the closure
/// checker given the hand-built closure of every reachable state under
/// `a`'s carried root over the same paired input does not accept it. So no
/// forged-evaluator certificate (F-3) was reachable on this route, and the
/// evaluator removal is structural: since QSL-3501 commit H the request
/// names package `a` alone and carries no evaluator, so the checker's leg
/// over the paired input cannot be written. Over `a`'s own evaluator, the
/// only one the checker reads, that closure is rejected `BadState` at
/// `value = 3`.
#[trace("TC-2661", "FR-951-AC-1")]
#[test]
fn v2_a_forged_evaluator_writes_no_accepted_certificate() {
    let a_body = format!(
        "{CONTRACT}invariant AtMost using v on M::Counter at current {{ self.value <= 2 }}\n"
    );
    let b_body = format!(
        "{CONTRACT}invariant AtMost using v on M::Counter at current {{ self.value <= 3 }}\n"
    );
    let world = world(&a_body, &[("c", 0)]);
    let b = crate::counter::package_with_mode(
        &world.documents.document,
        &b_body,
        world.extra.check_mode,
    );
    let reachable = world.reachable();
    let at_most = state_clause(&world, "AtMost");
    let item = ModelCheckItem::Invariant {
        clause: InvariantClause::of(at_most),
    };
    let mut subject = subject(
        &world.package,
        &world.documents,
        world.initial.clone(),
        &world.extra.keys,
    );
    subject.simulation.input.evaluator = &b;
    let searched = check_model(
        ModelCheckRequest {
            native_execution_limits: Default::default(),
            workers: 1,
            temporal_clock_selections: &[],
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject,
            item,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut TestRoot::new().exec(),
    );
    assert!(
        matches!(
            &searched,
            Err(ModelCheckRefusal::Fault(fault))
                if format!("{fault:?}").contains("model-expansion-invariant")
        ),
        "{searched:?}"
    );
    let root = invariant_translation(at_most);
    let hand = closure(&reachable, &root);
    super::assert_temporal_check(
        &check(&world.request(item), &hand),
        &rejected(
            CertificateRule::BadState,
            ProductStateRef {
                model_state: world.state_key(&[3]),
                automaton_state: root.key(SafetyState::Rejected).expect("encodes"),
            },
        ),
    );
}
