// SPDX-License-Identifier: AGPL-3.0-or-later
//! Query the native snapshots through source and strictly admitted model inputs.

use super::{
    option_bits, option_sequence_world, system, with_bare_system, ModelSystem, TimedSystem,
};
use ix_trace_rs::trace;

fn enabled(held: &ModelSystem<'_>, bits: &[bool]) -> bool {
    let timed = TimedSystem::new(held, "M").expect("a timed subject");
    let initial = timed
        .initial()
        .expect("native initial domain")
        .into_iter()
        .find(|state| option_bits(state) == bits)
        .expect("requested slot presence pattern");
    timed
        .steps(&initial)
        .expect("native steps")
        .iter()
        .any(|(step, _)| step.operation().contains("Call/work\""))
}

fn check(guard: &str, cases: &[(&[bool], bool)]) {
    let world = option_sequence_world(
        &[],
        &format!("pre Query using v on M::Call::work {{ {guard} }}\n"),
    );
    let source = system(&world);
    with_bare_system(&world, true, &["c"], |package| {
        let package = package.expect("admitted package");
        for &(bits, expected) in cases {
            assert_eq!(enabled(&source, bits), expected, "source {guard} {bits:?}");
            assert_eq!(
                enabled(&package, bits),
                expected,
                "package {guard} {bits:?}"
            );
        }
    });
}

#[trace("FR-940-AC-86", "FR-953-AC-2", "TC-2663")]
#[test]
fn checked_slot_quantifiers_test_actual_presence_on_both_routes() {
    check(
        "forall(e in self.q: present(e))",
        &[(&[], true), (&[true, false], false)],
    );
    check(
        "exists(e in self.q: present(e))",
        &[(&[], false), (&[true, false], true)],
    );
}

#[trace("FR-940-AC-86")]
#[test]
fn checked_only_reads_the_selected_population_member_on_both_routes() {
    check("only(c in M::calls: c.phase) = 0", &[(&[], true)]);
    check("only(c in M::calls: c.phase) = 1", &[(&[], false)]);
}

#[trace("FR-940-AC-86", "FR-230-AC-67")]
#[test]
fn standalone_slot_domain_under_a_record_keeps_the_source_refusal() {
    use super::{ident, json, only, shape, timer_sequence_document, world_holding, Json};
    let mut model: Json = serde_json::from_slice(&timer_sequence_document(Some(2))).unwrap();
    let timer = model["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Timer"))
        .expect("Timer");
    timer["fields"][0]["multiplicity"] = shape(Some(2), true, false);
    let record = json!({"record":{"type":ident("Timer"),"fields":{"n":{"integer":"0"}}}});
    let world = world_holding(
        serde_json::to_vec(&model).unwrap(), "",
        &only(&["work"], "pre Nested using v on M::Call::work { size(self.ts) >= 1 and size(self.ts[0].x) > 0 }\n"),
        json!({"t":record,"ts":{"sequence":[record]}}),
    );
    let refusal = |model: &ModelSystem<'_>| {
        let timed = TimedSystem::new(model, "M").expect("nested clock subject");
        let state = timed.initial().expect("initial state").remove(0);
        let Err(stop) = timed.steps(&state) else {
            panic!("standalone slot domain was read as a clock")
        };
        format!("{stop:?}")
    };
    let expected = refusal(&system(&world));
    assert!(
        expected.contains("place-reference-result-type-expected"),
        "{expected}"
    );
    with_bare_system(&world, true, &["c"], |model| {
        assert_eq!(refusal(&model.expect("package")), expected);
    });
}
