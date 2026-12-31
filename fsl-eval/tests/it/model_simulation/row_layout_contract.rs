// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordinary checked models exercise the C1 row contract.

use super::*;
use fsl_eval::simulation::model::PackedLayout;
use fsl_eval::simulation::runtime_contract::{RowLayout, RowLayoutErrorCode};
use fsl_eval_kernel::model_rows::{ModelRowArena, ModelRowError};
use fsl_eval_kernel::row_view::{RowBuffer, RowField, RowReadError, ValueRef, ValueSelector};
use ix_trace_rs::trace;

fn initial_model_state(system: &ModelSystem<'_>) -> fsl_eval::simulation::model::ModelSimState {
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

fn field_view(layout: &PackedLayout, world: &World, name: &str) -> RowField {
    let field_id = layout
        .field_id(&counters(), &world.reference("c1"), &field(name))
        .expect("the prepared layout resolves the field identity");
    layout
        .field(field_id)
        .expect("the prepared layout issues an owner-bound field view")
}

fn pair_ident() -> String {
    ident("Pair")
}

fn pair_field(name: &str, type_ref: &str) -> Json {
    let identity = ident(&format!("Pair/{name}"));
    json!({
        "identity": identity, "name": name, "typeRef": type_ref, "presence": "required",
        "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": origin(&identity),
    })
}

fn pair_world() -> World {
    let mut document: Json =
        serde_json::from_slice(&counters_document_with(Vec::new(), false, Vec::new()))
            .expect("fixture JSON");
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(json!({
            "kind": {"module": PACKAGE, "name": "record"}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record",
                "members": {"identityFields": "optional"},
                "meaning": meaning::RECORD_VALUE_TYPE}
        }));
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(wire_type(
            &pair_ident(),
            "record",
            json!({"supertypes": [], "fields": [
                pair_field("left", &ident("Level")),
                pair_field("right", &ident("Flag")),
                pair_field("active", "ix://filament/native/Boolean"),
            ]}),
        ));
    document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Counter"))
        .expect("Counter")["fields"]
        .as_array_mut()
        .expect("fields")
        .extend([
            wire_field("pair", &pair_ident(), "required"),
            wire_field("active", "ix://filament/native/Boolean", "required"),
        ]);
    build_world_document(
        serde_json::to_vec(&document).expect("the fixture serializes"),
        "",
        false,
        false,
    )
    .expect("the pair model checks")
}

fn pair_snapshot(world: &mut World, name: &str) -> DocumentRef {
    let mut object = object_json(&Obj("c1", 0, 0, None), false, false);
    object["fields"]["pair"] = json!({"record": {
        "type": pair_ident(),
        "fields": {
            "left": {"integer": "1"},
            "right": {"integer": "0"},
            "active": {"boolean": true}
        }
    }});
    object["fields"]["active"] = json!({"boolean": true});
    store_counter_snapshot(world, name, object)
}

#[test]
#[trace("FR-1097-AC-7")]
fn equal_models_reject_foreign_row_and_field_handles() {
    let mut first_world = pair_world();
    let first_snapshot = pair_snapshot(&mut first_world, "row-owner-a");
    let first_system = system(&first_world, vec![first_snapshot], &["c1"]);

    let mut second_world = pair_world();
    let second_snapshot = pair_snapshot(&mut second_world, "row-owner-b");
    let second_system = system(&second_world, vec![second_snapshot], &["c1"]);

    let first_layout = prepared_layout(&first_system);
    let second_layout = prepared_layout(&second_system);
    assert_eq!(
        first_layout.packed_row_bytes(),
        second_layout.packed_row_bytes()
    );
    assert_ne!(first_layout.schema(), second_layout.schema());

    let first_state = initial_model_state(&first_system);
    let second_state = initial_model_state(&second_system);
    let mut first_bytes = RowBuffer::new();
    let mut second_bytes = RowBuffer::new();
    first_layout
        .encode(&first_state, &mut first_bytes, &route::bounds())
        .expect("first row encodes");
    second_layout
        .encode(&second_state, &mut second_bytes, &route::bounds())
        .expect("second row encodes");

    let first_field_id = first_layout
        .field_id(&counters(), &first_world.reference("c1"), &field("value"))
        .expect("first layout resolves the field");
    let second_field_id = second_layout
        .field_id(&counters(), &second_world.reference("c1"), &field("value"))
        .expect("second layout resolves the field");
    assert_eq!(first_field_id.ordinal(), second_field_id.ordinal());
    assert_ne!(first_field_id.schema_id(), second_field_id.schema_id());
    let first_field = first_layout
        .field(first_field_id)
        .expect("first layout issues its field view");
    let second_field = second_layout
        .field(second_field_id)
        .expect("second layout issues its field view");

    let first_row = first_bytes
        .try_row(first_layout.schema())
        .expect("first row retains its layout identity");
    let second_row = second_bytes
        .try_row(second_layout.schema())
        .expect("second row retains its layout identity");
    assert!(matches!(
        first_layout
            .read(first_row, &first_field)
            .expect("owner-matched row and field read"),
        ValueRef::Integer(b"0")
    ));
    assert!(matches!(
        second_layout
            .read(second_row, &second_field)
            .expect("second owner-matched row and field read"),
        ValueRef::Integer(b"0")
    ));
    assert_eq!(
        second_layout
            .read(first_row, &second_field)
            .unwrap_err()
            .code,
        RowLayoutErrorCode::WrongSchema,
        "a retained row handle cannot cross independent layout owners"
    );
    assert_eq!(
        second_layout
            .read(second_row, &first_field)
            .unwrap_err()
            .code,
        RowLayoutErrorCode::WrongSchema,
        "equal field ordinals cannot cross independent layout owners"
    );
    assert_eq!(
        first_layout
            .read(
                first_row,
                &field_view(&first_layout, &first_world, "active")
            )
            .expect("the owner-matched Boolean field reads"),
        ValueRef::Bool(true)
    );
    assert_eq!(
        second_layout
            .read(
                second_row,
                &field_view(&second_layout, &second_world, "active")
            )
            .expect("the second owner-matched Boolean field reads"),
        ValueRef::Bool(true)
    );

    let mut first_owner = ModelRowArena::new();
    let mut second_owner = ModelRowArena::new();
    let first_id = first_owner
        .intern(
            first_bytes
                .try_row(first_layout.schema())
                .expect("first row can be retained"),
        )
        .expect("first model owner retains its row");
    let second_id = second_owner
        .intern(
            second_bytes
                .try_row(second_layout.schema())
                .expect("second row can be retained"),
        )
        .expect("second model owner retains its row");
    assert_eq!(first_id.offset(), second_id.offset());
    assert_eq!(
        first_owner.row(second_id).err(),
        Some(ModelRowError::WrongOwner),
        "a row ID from the independently prepared second model cannot be read by the first"
    );

    // Object references carry semantic identities. Resolving an equal value
    // must issue a fresh field handle under the receiving schema.
    let reference = first_world.reference("c1");
    assert_eq!(
        second_layout
            .field_id(&counters(), &reference, &field("value"))
            .unwrap(),
        second_field_id,
    );
    let foreign_reference = crate::object_reference(
        crate::support::ids::universe_id("foreign-counter"),
        reference.object_type().clone(),
        reference.object().clone(),
    );
    assert_eq!(
        second_layout
            .field_id(&counters(), &foreign_reference, &field("value"))
            .unwrap_err()
            .code,
        RowLayoutErrorCode::UnknownTarget,
        "a reference from another universe cannot select a field"
    );

    assert_eq!(
        first_layout
            .encode(&second_state, &mut RowBuffer::new(), &route::bounds())
            .unwrap_err()
            .code,
        RowLayoutErrorCode::WrongSchema,
        "a ModelSimState cannot be encoded by a foreign model layout"
    );

    assert!(first_layout
        .equivalent_rows(first_row, &second_layout, second_row)
        .expect("semantic row comparison uses independently prepared layouts"));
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
    assert_ne!(
        first_layout, second_layout,
        "the checked field domains differ"
    );
    assert_eq!(
        first_layout.row_schema().byte_len(),
        second_layout.row_schema().byte_len(),
        "the layouts have equal encoded byte lengths"
    );

    let mut bytes = RowBuffer::new();
    let mut second_bytes = RowBuffer::new();
    first_layout
        .encode(
            &initial_model_state(&first_system),
            &mut bytes,
            &route::bounds(),
        )
        .expect("first row encodes");
    second_layout
        .encode(
            &initial_model_state(&second_system),
            &mut second_bytes,
            &route::bounds(),
        )
        .expect("second row encodes");
    let first_row = bytes
        .try_row(first_layout.schema())
        .expect("first row retains its layout identity");
    let second_row = second_bytes
        .try_row(second_layout.schema())
        .expect("second row retains its layout identity");
    assert_eq!(
        second_layout
            .read(
                first_row,
                &field_view(&second_layout, &second_world, "value")
            )
            .unwrap_err()
            .code,
        RowLayoutErrorCode::WrongSchema,
        "equal byte length does not make retained rows interchangeable"
    );
    assert!(!first_layout
        .equivalent_rows(first_row, &second_layout, second_row)
        .expect("incompatible same-length rows compare semantically"));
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
    let state = initial_model_state(&system);
    let field = field_view(&layout, &world, "levels");
    let mut bytes = RowBuffer::new();
    layout
        .encode(&state, &mut bytes, &route::bounds())
        .expect("collection row encodes");
    let row = bytes
        .try_row(layout.schema())
        .expect("the encoded collection row validates");
    assert!(matches!(
        layout.read(row, &field).expect("the collection reads"),
        ValueRef::Collection {
            kind: filament_exact::CollectionKind::Set,
            length: 2
        }
    ));

    let mut children = Vec::new();
    layout
        .visit_children(row, &field, &[], |child| {
            children.push(child.value);
            Ok(())
        })
        .expect("collection members are exposed through the row contract");
    assert_eq!(children.len(), 2);
    assert_eq!(
        children,
        vec![
            ValueRef::Binary64Bits(0x3ff0_0000_0000_0000),
            ValueRef::Binary64Bits(0x4000_0000_0000_0000),
        ]
    );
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
    let state = initial_model_state(&system);
    let field = field_view(&layout, &world, "next");
    let mut bytes = RowBuffer::new();
    layout
        .encode(&state, &mut bytes, &route::bounds())
        .expect("reference row encodes");
    let row = bytes
        .try_row(layout.schema())
        .expect("the encoded reference row validates");
    let ValueRef::Reference(reference_bytes) =
        layout.read(row, &field).expect("the reference reads")
    else {
        panic!("the reference is exposed as a canonical reference value");
    };
    assert_eq!(reference_bytes.object(), "c2");
}

#[test]
#[trace("FR-1097-AC-7")]
fn ordinary_enum_model_reads_the_checked_variant_ordinal() {
    let mut world = build_world_with_enum_mode(Vec::new(), "").expect("enum fixture checks");
    let snapshot = world.start("row-enum", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![snapshot], &["c1"]);
    let layout = prepared_layout(&system);
    let field = field_view(&layout, &world, "mode");
    let mut bytes = RowBuffer::new();
    layout
        .encode(&initial_model_state(&system), &mut bytes, &route::bounds())
        .expect("enum row encodes");
    let row = bytes
        .try_row(layout.schema())
        .expect("enum row retains its layout owner");
    let ValueRef::Enumeration { ordinal, .. } =
        layout.read(row, &field).expect("the enum field reads")
    else {
        panic!("the checked variant is exposed as an enumeration");
    };
    assert_eq!(ordinal, 1, "the checked domain orders Busy before Ready");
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
    let state = initial_model_state(&system);
    let field = field_view(&layout, &world, "id");
    let mut bytes = RowBuffer::new();
    layout
        .encode(&state, &mut bytes, &route::bounds())
        .expect("unbounded exact integer row encodes");
    let row = bytes
        .try_row(layout.schema())
        .expect("the exact integer row validates");
    let ValueRef::Integer(encoded) = layout.read(row, &field).expect("the exact integer reads")
    else {
        panic!("the exact integer is borrowed as canonical integer bytes");
    };
    assert_eq!(encoded, exact_integer.as_bytes());
}

#[test]
#[trace("FR-1097-AC-7")]
fn ordinary_record_model_rejects_a_foreign_nested_field_selector() {
    let mut first_world = pair_world();
    let first_snapshot = pair_snapshot(&mut first_world, "row-pair-a");
    let first_system = system(&first_world, vec![first_snapshot], &["c1"]);
    let mut second_world = pair_world();
    let second_snapshot = pair_snapshot(&mut second_world, "row-pair-b");
    let second_system = system(&second_world, vec![second_snapshot], &["c1"]);
    let first_layout = prepared_layout(&first_system);
    let second_layout = prepared_layout(&second_system);
    let first_field_id = first_layout
        .field_id(&counters(), &first_world.reference("c1"), &field("pair"))
        .expect("first record field resolves");
    let second_field_id = second_layout
        .field_id(&counters(), &second_world.reference("c1"), &field("pair"))
        .expect("second record field resolves");
    let first_field = first_layout
        .field(first_field_id)
        .expect("first layout issues its record field view");
    let second_field = second_layout
        .field(second_field_id)
        .expect("second layout issues its record field view");
    let mut first_bytes = RowBuffer::new();
    let mut second_bytes = RowBuffer::new();
    first_layout
        .encode(
            &initial_model_state(&first_system),
            &mut first_bytes,
            &route::bounds(),
        )
        .expect("first record row encodes");
    second_layout
        .encode(
            &initial_model_state(&second_system),
            &mut second_bytes,
            &route::bounds(),
        )
        .expect("second record row encodes");
    let first_row = first_bytes
        .try_row(first_layout.schema())
        .expect("first record row retains its owner");
    let second_row = second_bytes
        .try_row(second_layout.schema())
        .expect("second record row retains its owner");

    let mut first_children = Vec::new();
    first_layout
        .visit_children(first_row, &first_field, &[], |child| {
            first_children.push(child);
            Ok(())
        })
        .expect("first record fields are visited");
    assert_eq!(
        first_children
            .iter()
            .map(|child| child.value)
            .collect::<Vec<_>>(),
        vec![
            ValueRef::Bool(true),
            ValueRef::Integer(b"1"),
            ValueRef::Integer(b"0"),
        ]
    );
    assert_eq!(
        first_children
            .iter()
            .map(|child| child.member.unwrap().name())
            .collect::<Vec<_>>(),
        ["active", "left", "right"]
    );
    let ValueSelector::Field(foreign_nested_field) = first_children[0].selector else {
        panic!("record members use schema-bound field selectors");
    };
    let mut second_children = Vec::new();
    second_layout
        .visit_children(second_row, &second_field, &[], |child| {
            second_children.push(child);
            Ok(())
        })
        .expect("second record fields are visited by their own layout");
    assert_eq!(
        second_children
            .iter()
            .map(|child| child.value)
            .collect::<Vec<_>>(),
        vec![
            ValueRef::Bool(true),
            ValueRef::Integer(b"1"),
            ValueRef::Integer(b"0"),
        ]
    );
    let ValueSelector::Field(second_nested_field) = second_children[0].selector else {
        panic!("record members use schema-bound field selectors");
    };
    assert_eq!(
        second_nested_field.ordinal(),
        foreign_nested_field.ordinal()
    );
    assert_ne!(
        second_nested_field.schema_id(),
        foreign_nested_field.schema_id()
    );
    second_layout
        .visit_children(
            second_row,
            &second_field,
            &[ValueSelector::Field(second_nested_field)],
            |_| Ok(()),
        )
        .expect("the second layout accepts its matching nested field selector");
    let selector = [ValueSelector::Field(foreign_nested_field)];
    assert_eq!(
        second_layout
            .visit_children(second_row, &second_field, &selector, |_| Ok(()))
            .unwrap_err()
            .code,
        RowLayoutErrorCode::WrongSchema,
        "a nested field selector cannot cross independently prepared layouts"
    );
}

#[test]
#[trace("FR-1097-AC-7")]
fn retained_row_ids_are_owner_scoped_and_compare_semantically() {
    let mut first_world = world_with_unbounded_fields(Vec::new());
    let mut first_object = object_json(&Obj("c1", 0, 0, None), true, false);
    first_object["fields"]["id"] = json!({"integer": "7"});
    let first_snapshot = store_counter_snapshot(&mut first_world, "row-id-a", first_object);
    let first_system = system(&first_world, vec![first_snapshot], &["c1"]);

    let mut second_world = world_with_unbounded_fields(Vec::new());
    let mut second_object = object_json(&Obj("c1", 0, 0, None), true, false);
    second_object["fields"]["id"] = json!({"integer": "7"});
    let second_snapshot = store_counter_snapshot(&mut second_world, "row-id-b", second_object);
    let second_system = system(&second_world, vec![second_snapshot], &["c1"]);

    let mut unequal_world = world_with_unbounded_fields(Vec::new());
    let mut unequal_object = object_json(&Obj("c1", 0, 0, None), true, false);
    unequal_object["fields"]["id"] = json!({"integer": "8"});
    let unequal_snapshot =
        store_counter_snapshot(&mut unequal_world, "row-id-unequal", unequal_object);
    let unequal_system = system(&unequal_world, vec![unequal_snapshot], &["c1"]);

    let first_layout = prepared_layout(&first_system);
    let second_layout = prepared_layout(&second_system);
    let unequal_layout = prepared_layout(&unequal_system);
    let mut first_buffer = RowBuffer::new();
    let mut second_buffer = RowBuffer::new();
    let mut unequal_buffer = RowBuffer::new();
    first_layout
        .encode(
            &initial_model_state(&first_system),
            &mut first_buffer,
            &route::bounds(),
        )
        .expect("first prepared model encodes its row");
    second_layout
        .encode(
            &initial_model_state(&second_system),
            &mut second_buffer,
            &route::bounds(),
        )
        .expect("second prepared model encodes its row");
    unequal_layout
        .encode(
            &initial_model_state(&unequal_system),
            &mut unequal_buffer,
            &route::bounds(),
        )
        .expect("unequal prepared model encodes its row");

    let mut first_owner = ModelRowArena::new();
    let mut second_owner = ModelRowArena::new();
    let first_id = first_owner
        .intern(
            first_buffer
                .try_row(first_layout.schema())
                .expect("first row validates"),
        )
        .expect("first row is retained");
    let second_id = second_owner
        .intern(
            second_buffer
                .try_row(second_layout.schema())
                .expect("second row validates"),
        )
        .expect("second row is retained");
    let unequal_id = second_owner
        .intern(
            unequal_buffer
                .try_row(unequal_layout.schema())
                .expect("unequal row validates"),
        )
        .expect("unequal row is retained");

    assert_eq!(first_id.offset(), second_id.offset());
    assert_ne!(first_id, second_id);
    let first_row = first_owner
        .row(first_id)
        .expect("first owner reads its retained row");
    let second_row = second_owner
        .row(second_id)
        .expect("second owner reads its retained row");
    let unequal_row = second_owner
        .row(unequal_id)
        .expect("second owner reads its unequal retained row");
    let first_field = field_view(&first_layout, &first_world, "id");
    let second_field = field_view(&second_layout, &second_world, "id");
    assert_eq!(
        first_layout
            .read(first_row, &first_field)
            .expect("first field reads"),
        ValueRef::Integer(b"7")
    );
    assert_eq!(
        second_layout
            .read(second_row, &second_field)
            .expect("second field reads"),
        ValueRef::Integer(b"7")
    );
    assert_eq!(
        first_owner.row(second_id).unwrap_err(),
        ModelRowError::WrongOwner,
        "a retained row ID cannot be read through another owner"
    );
    assert!(first_layout
        .equivalent_rows(first_row, &second_layout, second_row)
        .expect("cross-owner semantic comparison uses the checked layouts"));
    assert!(!first_layout
        .equivalent_rows(first_row, &unequal_layout, unequal_row)
        .expect("unequal retained rows compare through the checked layouts"));
}

#[test]
#[trace("FR-1097-AC-7")]
fn indirect_payload_locations_cannot_cross_row_buffer_owners() {
    let exact_integer = "18446744073709551616000000000000000000001";
    let mut first_world = world_with_unbounded_fields(Vec::new());
    let mut first_object = object_json(&Obj("c1", 0, 0, None), true, false);
    first_object["fields"]["id"] = json!({"integer": exact_integer});
    let first_snapshot =
        store_counter_snapshot(&mut first_world, "row-payload-owner-a", first_object);
    let first_system = system(&first_world, vec![first_snapshot], &["c1"]);

    let mut second_world = world_with_unbounded_fields(Vec::new());
    let mut second_object = object_json(&Obj("c1", 0, 0, None), true, false);
    second_object["fields"]["id"] = json!({"integer": exact_integer});
    let second_snapshot =
        store_counter_snapshot(&mut second_world, "row-payload-owner-b", second_object);
    let second_system = system(&second_world, vec![second_snapshot], &["c1"]);
    let first_layout = prepared_layout(&first_system);
    let second_layout = prepared_layout(&second_system);

    let mut first_bytes = RowBuffer::new();
    let mut second_bytes = RowBuffer::new();
    first_layout
        .encode(
            &initial_model_state(&first_system),
            &mut first_bytes,
            &route::bounds(),
        )
        .expect("first dynamic row encodes");
    second_layout
        .encode(
            &initial_model_state(&second_system),
            &mut second_bytes,
            &route::bounds(),
        )
        .expect("second dynamic row encodes");

    let first_row = first_bytes
        .try_row(first_layout.schema())
        .expect("first row preserves its payload owner");
    let second_row = second_bytes
        .try_row(second_layout.schema())
        .expect("second row preserves its payload owner");
    let first_location = first_row
        .payload_locator(0)
        .expect("the first row carries a dynamic payload");
    let second_location = second_row
        .payload_locator(0)
        .expect("the second row carries a dynamic payload");
    assert_eq!(
        first_location.segment().index(),
        second_location.segment().index()
    );
    assert_eq!(
        first_row
            .payload(first_location)
            .expect("first owner resolves its payload"),
        second_row
            .payload(second_location)
            .expect("second owner resolves its own payload")
    );
    assert_eq!(
        second_row.payload(first_location),
        Err(RowReadError::InvalidSchema),
        "equal local payload indices cannot exchange segment handles"
    );
}

#[test]
#[trace("FR-1097-AC-7")]
fn equivalent_rows_compare_equal_and_unequal_indirect_values() {
    let mut first_world = world_with_unbounded_fields(Vec::new());
    let mut first_object = object_json(&Obj("c1", 0, 0, None), true, false);
    first_object["fields"]["id"] = json!({"integer": "18446744073709551616000000000000000000001"});
    let first_snapshot = store_counter_snapshot(&mut first_world, "row-equal-a", first_object);
    let first_system = system(&first_world, vec![first_snapshot], &["c1"]);

    let mut equal_world = world_with_unbounded_fields(Vec::new());
    let mut equal_object = object_json(&Obj("c1", 0, 0, None), true, false);
    equal_object["fields"]["id"] = json!({"integer": "18446744073709551616000000000000000000001"});
    let equal_snapshot = store_counter_snapshot(&mut equal_world, "row-equal-b", equal_object);
    let equal_system = system(&equal_world, vec![equal_snapshot], &["c1"]);

    let mut different_world = world_with_unbounded_fields(Vec::new());
    let mut different_object = object_json(&Obj("c1", 0, 0, None), true, false);
    different_object["fields"]["id"] =
        json!({"integer": "18446744073709551616000000000000000000002"});
    let different_snapshot =
        store_counter_snapshot(&mut different_world, "row-unequal", different_object);
    let different_system = system(&different_world, vec![different_snapshot], &["c1"]);

    let first_layout = prepared_layout(&first_system);
    let equal_layout = prepared_layout(&equal_system);
    let different_layout = prepared_layout(&different_system);
    let mut first_bytes = RowBuffer::new();
    let mut equal_bytes = RowBuffer::new();
    let mut different_bytes = RowBuffer::new();
    first_layout
        .encode(
            &initial_model_state(&first_system),
            &mut first_bytes,
            &route::bounds(),
        )
        .expect("first exact row encodes");
    equal_layout
        .encode(
            &initial_model_state(&equal_system),
            &mut equal_bytes,
            &route::bounds(),
        )
        .expect("equal exact row encodes");
    different_layout
        .encode(
            &initial_model_state(&different_system),
            &mut different_bytes,
            &route::bounds(),
        )
        .expect("different exact row encodes");
    let first_row = first_bytes
        .try_row(first_layout.schema())
        .expect("first row keeps its indirect payload");
    let equal_row = equal_bytes
        .try_row(equal_layout.schema())
        .expect("equal row keeps its indirect payload");
    let different_row = different_bytes
        .try_row(different_layout.schema())
        .expect("different row keeps its indirect payload");
    assert_eq!(
        first_row
            .payload_locator(0)
            .expect("first row has local payload zero")
            .segment()
            .index(),
        equal_row
            .payload_locator(0)
            .expect("equal row has local payload zero")
            .segment()
            .index()
    );
    assert_eq!(
        first_row
            .payload_locator(0)
            .expect("first row has local payload zero")
            .segment()
            .index(),
        different_row
            .payload_locator(0)
            .expect("different row has local payload zero")
            .segment()
            .index()
    );

    assert!(equal_layout
        .equivalent_rows(equal_row, &first_layout, first_row)
        .expect("compatible exact rows compare by payload contents"));
    assert_eq!(
        first_layout
            .equivalent_rows(equal_row, &equal_layout, equal_row)
            .unwrap_err()
            .code,
        RowLayoutErrorCode::WrongSchema,
        "a retained row cannot be compared through the wrong layout owner"
    );
    assert!(!different_layout
        .equivalent_rows(different_row, &first_layout, first_row)
        .expect("different exact payloads compare unequal"));
}

#[test]
#[trace("FR-1097-AC-7")]
fn exact_model_arithmetic_and_row_bytes_preserve_large_integer_values() {
    let exact_integer = "18446744073709551616000000000000000000001";
    let exact_increment = "18446744073709551616000000000000000000002";
    let mut world = world_with_unbounded_fields(Vec::new());
    let mut object = object_json(&Obj("c1", 0, 0, None), true, false);
    object["fields"]["id"] = json!({"integer": exact_integer});
    let snapshot = store_counter_snapshot(&mut world, "row-exact-add", object);
    let system = system(&world, vec![snapshot], &["c1"]);
    let state = initial_model_state(&system);
    // An unbounded integer has no finite successor domain. Evaluate the
    // increment on the admitted value and publish it through the C1 update.
    let id = field("id");
    let Value::Integer(before) = &*state.state().populations[&counters()]["c1"].fields[&id] else {
        panic!("integer input expected")
    };
    let filament_exact::Outcome::Completed(after) = filament_exact::evaluate_integer_arithmetic(
        filament_exact::IntegerArithmetic::Add(before, &filament_exact::Integer::from(1_i64)),
        None,
        &route::bounds(),
    ) else {
        panic!("exact increment stopped")
    };

    let layout = prepared_layout(&system);
    let field = field_view(&layout, &world, "id");
    let mut bytes = RowBuffer::new();
    layout
        .encode(&state, &mut bytes, &route::bounds())
        .expect("the input row encodes");
    let mut updated = RowBuffer::new();
    layout
        .apply_updates(
            bytes.try_row(layout.schema()).unwrap(),
            &[fsl_eval::simulation::model::RowUpdate::Field {
                population: &counters(),
                object: &world.reference("c1"),
                field: &id,
                value: &filament_exact::FieldValue::Present(Value::Integer(after)),
            }],
            &mut updated,
            &route::bounds(),
        )
        .expect("the exact increment updates the retained row");
    let row = updated
        .try_row(layout.schema())
        .expect("the retained exact integer row keeps its payload owner");
    let ValueRef::Integer(encoded) = layout
        .read(row, &field)
        .expect("the exact arithmetic result reads")
    else {
        panic!("the exact integer is borrowed as canonical integer bytes");
    };
    assert_eq!(encoded, exact_increment.as_bytes());
}
