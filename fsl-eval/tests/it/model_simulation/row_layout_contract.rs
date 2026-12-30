// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordinary checked models exercise the C1 row contract.

use super::*;
use fsl_eval::simulation::model::PackedLayout;
use fsl_eval::simulation::runtime_contract::{RowLayout, RowLayoutErrorCode};
use fsl_eval_kernel::row_view::{RowBuffer, ValueRef};
use ix_trace_rs::trace;

fn first_state(system: &ModelSystem<'_>) -> fsl_eval::simulation::model::ModelSimState {
    system
        .initial_states(&route::root(&route::bounds()))
        .expect("the fixture's initial state is admitted")
        .first()
        .expect("the fixture has an initial state")
        .clone()
}

fn prepared_layout(system: &ModelSystem<'_>) -> PackedLayout {
    PackedLayout::try_new(system, &route::bounds()).expect("the checked model has a row layout")
}

#[test]
#[trace("FR-1097-AC-7")]
fn equal_models_reject_foreign_row_and_field_handles() {
    let mut first_world = world(Vec::new(), "");
    let first_snapshot = first_world.start("row-owner-a", &[Obj("c1", 0, 0, None)]);
    let first_system = system(&first_world, vec![first_snapshot], &["c1"]);

    let mut second_world = world(Vec::new(), "");
    let second_snapshot = second_world.start("row-owner-b", &[Obj("c1", 0, 0, None)]);
    let second_system = system(&second_world, vec![second_snapshot], &["c1"]);

    let first_layout = prepared_layout(&first_system);
    let second_layout = prepared_layout(&second_system);
    assert_eq!(first_layout.packed_row_bytes(), second_layout.packed_row_bytes());
    assert_ne!(first_layout.schema(), second_layout.schema());

    let first_state = first_state(&first_system);
    let second_state = first_state(&second_system);
    let mut first_bytes = RowBuffer::new();
    let mut second_bytes = RowBuffer::new();
    first_layout
        .encode(&first_state, &mut first_bytes, &route::bounds())
        .expect("first row encodes");
    second_layout
        .encode(&second_state, &mut second_bytes, &route::bounds())
        .expect("second row encodes");

    assert_eq!(
        second_layout.validate(first_bytes.as_slice()).unwrap_err().code,
        RowLayoutErrorCode::WrongSchema,
        "equal local row bytes cannot cross independent layout owners"
    );

    let first_field = first_layout
        .field_id(&counters(), &first_world.reference("c1"), &field("value"))
        .expect("first layout resolves the field");
    let second_row = second_layout
        .validate(second_bytes.as_slice())
        .expect("second row validates under its own layout");
    assert_eq!(
        second_layout.read(second_row, first_field).unwrap_err().code,
        RowLayoutErrorCode::WrongSchema,
        "equal field ordinals cannot cross independent layout owners"
    );
}

#[test]
#[trace("FR-1097-AC-7")]
fn unequal_layouts_with_equal_byte_length_reject_foreign_rows() {
    let mut first_world = world_with_level_bound(Vec::new(), "", 2);
    let first_snapshot = first_world.start("row-shape-a", &[Obj("c1", 1, 0, None)]);
    let first_system = system(&first_world, vec![first_snapshot], &["c1"]);

    let mut second_world = world_with_level_bound(Vec::new(), "", 3);
    let second_snapshot = second_world.start("row-shape-b", &[Obj("c1", 1, 0, None)]);
    let second_system = system(&second_world, vec![second_snapshot], &["c1"]);

    let first_layout = prepared_layout(&first_system);
    let second_layout = prepared_layout(&second_system);
    assert_ne!(first_layout, second_layout, "the checked field domains differ");
    assert_eq!(
        first_layout.row_schema().byte_len(),
        second_layout.row_schema().byte_len(),
        "the layouts have equal encoded byte lengths"
    );

    let mut bytes = RowBuffer::new();
    first_layout
        .encode(&first_state(&first_system), &mut bytes, &route::bounds())
        .expect("first row encodes");
    assert_eq!(
        second_layout.validate(bytes.as_slice()).unwrap_err().code,
        RowLayoutErrorCode::WrongSchema,
        "byte length alone does not establish row compatibility"
    );
}

#[test]
#[trace("FR-1097-AC-7")]
fn ordinary_collection_model_encodes_and_visits_compound_values() {
    let mut world = float_world_with_body("", Vec::new());
    let snapshot = float_snapshot(
        &mut world,
        "row-compound-set",
        json!({"levels": {"set": [
            {"kind": "float64", "bits": "3ff0000000000000"},
            {"kind": "float64", "bits": "4000000000000000"}
        ]}}),
    );
    let system = system(&world, vec![snapshot], &["c1"]);
    let layout = prepared_layout(&system);
    let state = first_state(&system);
    let field_id = layout
        .field_id(&counters(), &world.reference("c1"), &field("levels"))
        .expect("the collection field resolves");
    let mut bytes = RowBuffer::new();
    layout
        .encode(&state, &mut bytes, &route::bounds())
        .expect("collection row encodes");
    let row = layout
        .validate(bytes.as_slice())
        .expect("the encoded collection row validates");
    assert!(matches!(
        layout.read(row, field_id).expect("the collection reads"),
        ValueRef::Set(_)
    ));

    let mut children = Vec::new();
    layout
        .visit_children(row, field_id, &[], |child| {
            children.push(child.value);
            Ok(())
        })
        .expect("collection members are exposed through the row contract");
    assert_eq!(children.len(), 2);
    assert!(children
        .iter()
        .all(|child| matches!(child, ValueRef::Binary64Bits(_))));
}

#[test]
#[trace("FR-1097-AC-7")]
fn ordinary_reference_model_encodes_a_checked_target() {
    let mut world = world(Vec::new(), "");
    let snapshot = world.start(
        "row-reference",
        &[Obj("c1", 0, 0, Some("c2")), Obj("c2", 1, 0, None)],
    );
    let system = system(&world, vec![snapshot], &["c1", "c2"]);
    let layout = prepared_layout(&system);
    let state = first_state(&system);
    let field_id = layout
        .field_id(&counters(), &world.reference("c1"), &field("next"))
        .expect("the reference field resolves");
    let mut bytes = RowBuffer::new();
    layout
        .encode(&state, &mut bytes, &route::bounds())
        .expect("reference row encodes");
    let row = layout
        .validate(bytes.as_slice())
        .expect("the encoded reference row validates");
    assert!(matches!(
        layout.read(row, field_id).expect("the reference reads"),
        ValueRef::Reference(_)
    ));
}

#[test]
#[trace("FR-1097-AC-7")]
fn ordinary_exact_integer_model_retains_unbounded_integer_payload() {
    let mut world = world_with_unbounded_fields(Vec::new());
    let mut object = object_json(&Obj("c1", 0, 0, None), true, false);
    let exact_integer = "18446744073709551616000000000000000000001";
    object["fields"]["id"] = json!({"integer": exact_integer});
    let snapshot = store_counter_snapshot(&mut world, "row-exact-integer", object);
    let system = system(&world, vec![snapshot], &["c1"]);
    let layout = prepared_layout(&system);
    let state = first_state(&system);
    let field_id = layout
        .field_id(&counters(), &world.reference("c1"), &field("id"))
        .expect("the exact integer field resolves");
    let mut bytes = RowBuffer::new();
    layout
        .encode(&state, &mut bytes, &route::bounds())
        .expect("unbounded exact integer row encodes");
    let row = layout
        .validate(bytes.as_slice())
        .expect("the exact integer row validates");
    assert!(matches!(
        layout.read(row, field_id).expect("the exact integer reads"),
        ValueRef::Dynamic { .. }
    ));
}
