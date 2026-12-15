// SPDX-License-Identifier: AGPL-3.0-or-later
//! Query the native snapshots through source and strictly admitted model inputs.

use super::{
    model_request, option_bits, option_sequence_world, system, with_bare, ModelSystem, TimedStop,
    TimedSystem, World, METER,
};
use ix_trace_rs::trace;

fn with_timed_system(
    world: &World,
    check: impl FnOnce(&fsl_package::BarePackage<'_>, &ModelSystem<'_>),
) {
    with_bare(world, |bare| {
        // A supplied trace authenticates stamps separately. Executing a guard
        // requires the dense tables and their original model data.
        let input = fsl_eval::simulation::model::PackageModelInput::of(
            &bare,
            &world.packages,
            super::ModelNormalizationLimits::default(),
        )
        .expect("dense model input");
        let mut request = model_request(world, &["c"], 1_000_000, METER);
        request.input = input.input();
        let model = ModelSystem::new(request).expect("admitted package");
        check(&bare, &model);
    });
}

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
    with_timed_system(&world, |_, package| {
        for &(bits, expected) in cases {
            assert_eq!(enabled(&source, bits), expected, "source {guard} {bits:?}");
            assert_eq!(enabled(package, bits), expected, "package {guard} {bits:?}");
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
        let Err(TimedStop::Expansion(stop)) = timed.steps(&state) else {
            panic!("standalone slot domain was read as a clock")
        };
        assert_eq!(stop.cause.code(), "runtime_invariant");
        assert_eq!(stop.cause.cause(), "established-invariant-broken");
        stop
    };
    let expected = refusal(&system(&world));
    with_timed_system(&world, |bare, model| {
        assert_domain(&world, bare);
        assert_eq!(refusal(model), expected);
    });
}

fn assert_domain(world: &super::World, bare: &fsl_package::BarePackage<'_>) {
    use filament_checked::node::{CheckedLiteral, NodeKind};
    use filament_exact::{Integer, Value, ValueType};
    let clause = bare
        .state_clause_declarations()
        .unwrap()
        .into_iter()
        .find(|clause| clause.name == "Nested")
        .unwrap();
    let projected = bare
        .project_state_clause(&clause.identity, &clause.name)
        .unwrap();
    let expression = projected.projection();
    let (index, node) = expression
        .nodes
        .iter()
        .enumerate()
        .find(|(i, node)| {
            matches!(node.kind, NodeKind::PlaceReference { .. })
                && matches!(expression.value_type(*i), Some(ValueType::Collection(_)))
        })
        .expect("collection-typed selector domain");
    let NodeKind::PlaceReference {
        reference,
        place,
        slots,
    } = &node.kind
    else {
        unreachable!()
    };
    assert!(
        matches!(expression.kind(*reference), Some(NodeKind::Local(slot)) if *slot == projected.parameters()[0].1)
    );
    let [outer] = slots.as_slice() else {
        panic!("one retained selector")
    };
    assert!(
        matches!(expression.kind(*outer), Some(NodeKind::Literal(CheckedLiteral(Value::Integer(n)))) if *n == Integer::from(0_i64))
    );
    let body = world
        .package
        .checked()
        .state_clause("Nested")
        .unwrap()
        .body();
    let mut pending = vec![body.root()];
    while let Some(node) = pending.pop() {
        if let NodeKind::PlaceReference {
            place: original, ..
        } = node.kind()
        {
            assert_eq!(place, original);
            assert_eq!(expression.value_type(index), Some(node.value_type()));
            return;
        }
        pending.extend(node.children());
    }
    panic!("source has no checked selector domain")
}
