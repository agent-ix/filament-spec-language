// SPDX-License-Identifier: AGPL-3.0-or-later
//! Literal position and key controls over genuinely checked source formulas.

use super::{Automaton, AutomatonError, Letter};
use filament_exact::Cancel;
use fsl_foundation::SourceIdentity;
use fsl_semantics::check::HyperForm;
use ix_trace_rs::trace;

fn fixture(body: &str) -> crate::spine::ComposedUnit {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.infinite-trace/v1\";\n\
         record Counter {{ level: Int[0,9]; }}\n\
         temporal C using t over (c: Counter) clock \"events\" on origin {{ {body} }}\n"
    );
    crate::spine::compose(
        SourceIdentity::new("checker-product", "automaton-vectors"),
        "product-automaton.native",
        source.as_bytes(),
        &fsl_semantics::model::intake::PackageInput::new(),
        &crate::spine::DependencyInput::default(),
        crate::spine::SpineLimits::default(),
    )
    .expect("the genuine source formula checks and emits")
}

fn strategy<'r>(
    unit: &crate::spine::ComposedUnit,
    form: HyperForm,
    cancel: &'r Cancel,
) -> Automaton<'r> {
    let [node] = unit.package.graph().temporal_clauses() else {
        panic!("the fixture has exactly one checked source clause");
    };
    let checked = node.clause().evaluator_view();
    Automaton::build(
        form,
        checked.formula(),
        checked.profile(),
        256,
        None,
        cancel,
    )
    .expect("the actual checked formula has this property strategy")
}

#[test]
#[trace("FR-338-AC-4", "FR-338-AC-7")]
fn run_keys_follow_configurations_when_letter_order_changes_local_addresses() {
    let unit=fixture(
        "(holds(c.level = 0) and next holds(c.level = 1)) or (not holds(c.level = 0) and next holds(c.level = 2))",
    );
    let cancel = Cancel::new();
    let mut first = strategy(&unit, HyperForm::SingleExistential, &cancel);
    let mut second = strategy(&unit, HyperForm::SingleExistential, &cancel);
    assert_eq!(first.atoms().len(), 4);
    let initial_first = first.initial().unwrap().unwrap();
    let initial_second = second.initial().unwrap().unwrap();
    assert_eq!(
        first.engine_key(initial_first, 8192).unwrap(),
        second.engine_key(initial_second, 8192).unwrap()
    );
    // p is atom 0 and its repeated occurrence is atom 2. The two branches
    // require q and r at the next position respectively.
    let q = first
        .next(initial_first, Letter::from_bits(0b0101))
        .unwrap();
    let r = first.next(initial_first, Letter::from_bits(0)).unwrap();
    let reverse_r = second.next(initial_second, Letter::from_bits(0)).unwrap();
    let reverse_q = second
        .next(initial_second, Letter::from_bits(0b0101))
        .unwrap();
    let ([q], [r], [reverse_r], [reverse_q]) = (&q[..], &r[..], &reverse_r[..], &reverse_q[..])
    else {
        panic!("each literal branch leaves exactly its next obligation");
    };
    assert_ne!(q, reverse_q, "discovery order changes the local address");
    assert_ne!(r, reverse_r);
    assert_eq!(
        first.engine_key(*q, 8192).unwrap(),
        second.engine_key(*reverse_q, 8192).unwrap()
    );
    assert_eq!(
        first.engine_key(*r, 8192).unwrap(),
        second.engine_key(*reverse_r, 8192).unwrap()
    );
    assert_ne!(
        first.engine_key(*q, 8192).unwrap(),
        first.engine_key(*r, 8192).unwrap()
    );
    assert!(first.next(*q, Letter::from_bits(0)).unwrap().is_empty());
    assert_eq!(first.next(*q, Letter::from_bits(0b0010)).unwrap().len(), 1);
}

#[test]
#[trace("FR-338-AC-7")]
fn universal_negation_keeps_pending_and_discharged_acceptance_distinct() {
    let unit = fixture("always holds(c.level = 0)");
    let cancel = Cancel::new();
    let mut automaton = strategy(&unit, HyperForm::Universal, &cancel);
    assert_eq!(automaton.acceptance_set_count(), 1);
    let before = automaton.initial().unwrap().unwrap();
    let pending = automaton.next(before, Letter::from_bits(1)).unwrap();
    assert!(!pending.is_empty());
    assert!(pending
        .iter()
        .all(|state| !automaton.is_accepting_in(0, *state)));
    let witnessed = automaton.next(before, Letter::from_bits(0)).unwrap();
    let discharged = witnessed
        .iter()
        .find(|state| automaton.is_accepting_in(0, **state))
        .expect("false p witnesses eventually not p at this position");
    assert_ne!(
        automaton.engine_key(pending[0], 8192).unwrap(),
        automaton.engine_key(*discharged, 8192).unwrap()
    );
    assert_eq!(
        automaton.engine_key(before, 0),
        Err(AutomatonError::KeyEncodingLimit { limit: 0 })
    );
}

#[test]
#[trace("FR-178-AC-3")]
fn projected_prefix_rejects_at_its_first_false_visible_position() {
    let unit = fixture("always holds(c.level = 0)");
    let cancel = Cancel::new();
    let mut automaton = strategy(&unit, HyperForm::ProjectionAligned, &cancel);
    let before = automaton.initial().unwrap().unwrap();
    let first = automaton.next(before, Letter::from_bits(1)).unwrap()[0];
    let second = automaton.next(first, Letter::from_bits(1)).unwrap()[0];
    assert!(!automaton.projected_rejects(first).unwrap());
    assert!(!automaton.projected_rejects(second).unwrap());
    let bad = automaton.next(second, Letter::from_bits(0)).unwrap()[0];
    assert!(automaton.projected_rejects(bad).unwrap());
    assert!(automaton
        .projected_configurations(bad, 8192)
        .unwrap()
        .is_empty());
    assert_eq!(
        automaton.next(bad, Letter::from_bits(1)).unwrap(),
        vec![bad]
    );
}

#[test]
#[trace("FR-338-AC-6")]
fn witness_strategy_keeps_only_states_with_an_infinite_satisfying_suffix() {
    let unit = fixture("eventually[0,1] holds(c.level = 0)");
    let cancel = Cancel::new();
    let mut automaton = strategy(&unit, HyperForm::ForallExistsSafety, &cancel);
    let before = automaton.initial().unwrap().unwrap();
    let holding = automaton.next(before, Letter::from_bits(0)).unwrap();
    assert_eq!(holding.len(), 1);
    assert!(automaton
        .next(holding[0], Letter::from_bits(0))
        .unwrap()
        .is_empty());
    assert_eq!(
        automaton
            .next(holding[0], Letter::from_bits(1))
            .unwrap()
            .len(),
        1
    );
}

#[test]
#[trace("FR-338-AC-6")]
fn each_strategy_preserves_its_original_zero_state_limit_locus() {
    let unit = fixture("always holds(c.level = 0)");
    let [node] = unit.package.graph().temporal_clauses() else {
        panic!("one actual clause");
    };
    let checked = node.clause().evaluator_view();
    let cancel = Cancel::new();
    assert!(matches!(
        Automaton::build(
            HyperForm::Universal,
            checked.formula(),
            checked.profile(),
            0,
            None,
            &cancel
        ),
        Err(AutomatonError::StateLimit { limit: 0 }),
    ));
    let mut projected = Automaton::build(
        HyperForm::ProjectionAligned,
        checked.formula(),
        checked.profile(),
        0,
        None,
        &cancel,
    )
    .expect("projected construction does not yet reach a monitor state");
    assert_eq!(
        projected.initial(),
        Err(AutomatonError::StateLimit { limit: 0 })
    );
}
