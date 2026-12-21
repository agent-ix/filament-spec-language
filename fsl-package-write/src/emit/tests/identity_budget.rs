// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531 identity producer inputs, native admission and owned output charges.

use super::*;
use crate::{IdentityFileRefusal, NativeRowError, NativeRowErrorCode, ReadIdentityRows};
use filament_contract_model::SelectedExactIdentities;
use filament_exact::{Bounds, StorageBudget, StorageClass};
use filament_semantic_value::checking::CheckMode;

fn fixture() -> (Emission, Arc<filament_contract_model::CheckedPackageV2>) {
    let text = format!(
        "{}\n{}\n{}",
        child_composite::UNIT,
        source_record_rows::RECORDS,
        source_union_rows::SHAPE
    );
    let (emission, _, read) = child_composite::emit_unit(&text);
    let Read::Verified { admitted, .. } = read else {
        panic!("genuine combined package admits")
    };
    assert!(!emission.selected_exact_declaration_rows().is_empty());
    assert!(!emission.selected_exact_field_rows().is_empty());
    assert_eq!(emission.selected_source_record_rows().len(), 2);
    assert_eq!(emission.selected_source_union_rows().len(), 1);
    (emission, admitted)
}

fn ledger<'a>(bounds: &'a Bounds, storage: &'a StorageBudget) -> fsl_package_base::NativeLedger<'a> {
    fsl_package_base::NativeLedger::new(bounds, storage).expect("an empty reservation is admitted")
}

fn adapter_error(error: IdentityFileRefusal) -> NativeRowError {
    match error {
        IdentityFileRefusal::Rows(error) => error,
        other => panic!("compact adapter denial, got {other:?}"),
    }
}

#[test]
#[trace("TC-1331", "FR-531-AC-31")]
fn authentic_identity_rows_preserve_native_values() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (emission, package) = fixture();
    let (declarations, fields) =
        crate::emit::identity_rows::identity_input_rows(&emission, &mut ledger(&bounds, &storage))
            .expect("producer inputs");
    let joined =
        SelectedExactIdentities::from_stage_rows_bounded(
            &package, declarations, fields, &bounds, &storage,
        )
            .expect("one actual native join");
    let expected = crate::emit::identity_rows::identity_output_rows(
        &emission,
        &package,
        &joined,
        &mut ledger(&bounds, &storage),
    )
    .expect("post-join owned output");
    let actual = crate::emit::identity_rows::identity_rows(&emission, &package, &bounds, &storage)
        .expect("complete materialization");
    assert_eq!(actual, expected);
    assert_eq!(
        actual.declarations(),
        joined.declaration_rows().cloned().collect::<Vec<_>>()
    );
    assert_eq!(actual.fields(), joined.field_rows());
    assert_eq!(
        actual.source_unions(),
        emission.selected_source_union_rows()
    );
    assert_eq!(
        actual.source_records().len(),
        emission.selected_source_record_rows().len()
    );
    for (original, copied) in emission
        .selected_source_record_rows()
        .iter()
        .zip(actual.source_records())
    {
        assert_eq!(
            (
                &original.structural_node,
                &original.record_key,
                &original.qualified_declaration
            ),
            (
                &copied.structural_node,
                &copied.record_key,
                &copied.qualified_declaration
            )
        );
        assert_eq!(original.members.len(), copied.members.len());
        for (original, copied) in original.members.iter().zip(&copied.members) {
            assert_eq!(
                (
                    &original.original_member_identity,
                    &original.admitted_name,
                    original.presence,
                    &original.type_node,
                    &original.value_type
                ),
                (
                    &copied.original_member_identity,
                    &copied.admitted_name,
                    copied.presence,
                    &copied.type_node,
                    &copied.value_type
                )
            );
        }
    }
    let bytes = actual
        .to_bytes(&package, &bounds, &storage)
        .expect("genuine carrier");
    let read = ReadIdentityRows::read(&bytes, &package, &bounds, &storage).expect("native carrier join");
    assert_eq!(read, actual);
    let selected = actual
        .selected(&package, &bounds, &storage)
        .expect("native record and union joins");
    for row in actual.source_records() {
        let projected = package
            .project_exact_type_bounded(&row.structural_node, &selected, &bounds, &storage)
            .expect("actual native record projection");
        assert_eq!(projected.source_record_view(), Some(row));
        assert_eq!(
            projected.value_type(),
            &ValueType::Composite(row.record_key.clone())
        );
    }
    for row in actual.source_unions() {
        let projected = package
            .project_exact_type_bounded(&row.structural_node, &selected, &bounds, &storage)
            .expect("actual native union projection");
        assert_eq!(
            projected.value_type(),
            &ValueType::Composite(row.type_handle.clone())
        );
    }
}

#[test]
#[trace("TC-1331", "FR-531-AC-31")]
#[trace("TC-1331", "FR-531-AC-33")]
fn identity_rows_without_storage_refuse_without_allocating() {
    let (emission, package) = fixture();
    let (bounds, _) = execution();
    let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
    let _ = allocation_counter::measure(|| {});
    let mut outcome = None;
    let allocations = allocation_counter::measure(|| {
        outcome = Some(crate::emit::identity_rows::identity_rows(
            &emission,
            &package,
            &bounds,
            &storage,
        ))
    });
    let error = adapter_error(
        outcome
            .expect("call ran")
            .expect_err("zero storage refuses"),
    );
    assert_eq!(error.code(), NativeRowErrorCode::Stopped);
    assert_eq!(storage.live(), 0);
    assert_eq!(allocations.count_total, 0);
    assert_eq!(allocations.bytes_total, 0);
}

#[test]
#[trace("TC-1331", "FR-531-AC-33")]
fn denied_identity_output_copies_do_not_allocate_payloads_or_diagnostics() {
    let (emission, package) = fixture();
    let (bounds, storage) = execution();
    let (declarations, fields) =
        crate::emit::identity_rows::identity_input_rows(&emission, &mut ledger(&bounds, &storage))
            .expect("real producer inputs");
    let joined =
        SelectedExactIdentities::from_stage_rows_bounded(
            &package, declarations, fields, &bounds, &storage,
        )
            .expect("actual native join");
    let owner = StorageBudget::new(StorageClass::Workspace, 0);
    let mut budget = ledger(&bounds, &owner);
    let _ = allocation_counter::measure(|| {});
    let mut result = None;
    let observed = allocation_counter::measure(|| {
        result = Some(crate::emit::identity_rows::identity_output_rows(
            &emission,
            &package,
            &joined,
            &mut budget,
        ))
    });
    let denied = adapter_error(
        result
            .expect("call executed")
            .expect_err("unpaid output refuses"),
    );
    assert_eq!(denied.code(), NativeRowErrorCode::Stopped);
    assert_eq!(
        denied.locus().expect("output location").form,
        "identity_declaration_output"
    );
    assert_eq!(observed.bytes_total, 0);
    assert_eq!(observed.count_total, 0);
}

#[test]
#[trace("TC-1331", "FR-531-AC-31")]
fn final_emission_input_selection_matches_the_existing_native_stage_filter() {
    let (emission, package) = fixture();
    let (bounds, storage) = execution();
    let existing = fsl_semantics::model::intake::selected_exact_identities_from_rows(
        &package,
        emission.selected_exact_declaration_rows(),
        emission.selected_exact_field_rows(),
        &bounds,
        &storage,
    )
    .expect("existing selected membership");
    let actual = crate::emit::identity_rows::identity_rows(&emission, &package, &bounds, &storage)
        .expect("accounted selected membership");
    assert_eq!(
        actual.declarations(),
        existing.declaration_rows().cloned().collect::<Vec<_>>()
    );
    assert_eq!(actual.fields(), existing.field_rows());
}

#[test]
#[trace("TC-1331", "FR-531-AC-31")]
#[trace("TC-1331", "FR-531-AC-33")]
fn source_record_admitted_i128_endpoint_types_are_copied_exactly() {
    // Authored Int bounds are admitted only within i128. Heap-backed values
    // beyond that boundary are covered at the actual shared copy helper.
    let source = "record Boundary { sample: Int[-170141183460469231731687303715884105728, 170141183460469231731687303715884105727]; }\nfunction keep using v(b: Boundary): Boolean pure { true }\n";
    let (_, checked) = package_from_text(source);
    let emission = emit_checked(&checked).expect("genuine boundary record emits");
    let package = source_union_rows::admit_bytes(&emission, &wire(&emission));
    assert_eq!(emission.selected_source_record_rows().len(), 1);
    let _ = allocation_counter::measure(|| {});
    let (bounds, storage) = crate::emit::tests::execution();
    let mut copied = None;
    let observed = allocation_counter::measure(|| {
        copied = Some(crate::emit::identity_rows::identity_rows(
            &emission,
            &package,
            &bounds,
            &storage,
        ))
    });
    let copied = copied.expect("call executed").expect("boundary output");
    assert!(observed.bytes_total > 0);
    let Some(ValueType::Int(interval)) =
        copied.source_records()[0].members[0].value_type.as_deref()
    else {
        panic!("original bounded integer retained")
    };
    let lower: filament_exact::Integer = filament_exact::Integer::parse_canonical(
        "-170141183460469231731687303715884105728",
        &bounds,
        &storage,
    )
    .unwrap();
    let upper: filament_exact::Integer = filament_exact::Integer::parse_canonical(
        "170141183460469231731687303715884105727",
        &bounds,
        &storage,
    )
    .unwrap();
    assert_eq!(interval.lower(), &lower);
    assert_eq!(interval.upper(), &upper);
}

#[test]
#[trace("TC-1331", "FR-531-AC-31")]
fn final_monitor_plan_carry_recomputes_producer_membership_after_real_writer_rekeys() {
    use super::admission_corpus::config_version_unit;
    use crate::emit::{emit_monitor_plan_over, MonitorPlanWire};
    let body = "temporal C using tt over (c: Config::ConfigVersion) clock \"model-time\" on origin { always holds(c.versionNumber = 2) }\n\
record State { now: Integer; }\n\
record Inputs { x: Integer; }\n\
record Scope { y: Integer; }\n\
record Result { lab: String; }\n\
record Pair { fst: Integer; }\n\
function mkPair using v(): Pair pure { Pair { fst: 1 } }\n\
function results using v(): Sequence<Result> pure { sequence[Result { lab: \"a\" }] }\n\
function e0 using v(s: State): State pure { s }\n\
function e1 using v(s: State, i: Inputs): State pure { s }\n\
function e2 using v(s: State, p: Scope): State pure { s }\n\
function e3 using v(s: State, g: Integer): State pure { s }\n";
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let record_document =
        serde_json::to_vec(&child_composite::fixture::document()).expect("real record domain");
    let packages = crate::emit::tests::model_input([document, record_document.as_slice()])
        .expect("both actual domain packages");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
profile v = \"filament.model.complete/v1\";\n\
profile t = \"filament.temporal.complete/v1\";\n\
profile tt = \"filament.temporal.timed/v1\";\n\
model Config = {config:?};\n\
model M = {records:?};\n\
dimension Time;\n\
unit ms : Time = rational(1, 1);\n\
time Config dense unit ms;\n\
function occurredAt using v(e: M::OrderPlaced): Integer pure {{ e.occurred_at }}\n\
function fromExpress using v(e: M::ExpressOrderPlaced): Integer pure {{ occurredAt(e) }}\n\
function fromRush using v(e: M::RushOrderPlaced): Integer pure {{ occurredAt(e) }}\n\
{body}",
        config = config_version_unit::PACKAGE_IDENTITY,
        records = child_composite::fixture::PACKAGE,
    );
    let (graph, owner) = check_prepared(
        assemble_with_models(source.as_bytes(), &packages).expect("author unit"),
        CheckMode::Linked,
        CheckingLimits::default(),
    )
    .expect("checked unit");
    let checked = crate::link_prepared(graph, owner).expect("the original source owner links");
    let base = emit_checked(&checked).expect("original emission");
    let clause = &checked.checked().temporal_clauses()[0];
    let key = clause.identity();
    let formula = clause.clause().formula();
    let mut evidence = base.evidence().clone();
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .expect("real domain evidence");
    evidence
        .insert_domain_package_document(
            package_identity(&record_document),
            record_document.as_slice(),
        )
        .expect("the selected record domain evidence");
    let rate = {
        let (b, s) = crate::emit::tests::execution();
        filament_exact::Rational::from_parts(&1_i64.into(), &500_i64.into(), &b, &s)
            .expect("a rational")
    };
    let zero = {
        let (b, s) = crate::emit::tests::execution();
        filament_exact::Rational::from_parts(
            &0_i64.into(),
            &filament_exact::Integer::from(1_i64),
            &b,
            &s,
        )
        .expect("a rational")
    };
    let plan = MonitorPlanWire {
        clause: key,
        formula,
        counter: "counter",
        counter_width_bits: 12,
        max_reading_gap: 3600,
        max_event_rate: &rate,
        uncertainty: &zero,
        buffers: &[],
        tick_unit: "ms",
        activation_capacity: 8,
        state: "State",
        inputs: "Inputs",
        scope: "Scope",
        result: "Result",
        entries: ["e0", "e1", "e2", "e3"],
        renamed_records: &["Pair"],
        renames: &[("fst", "one")],
    };
    let rooted = emit_monitor_plan_over(
        &base,
        LibraryName::new(base.package().name()).unwrap(),
        &evidence,
        &plan,
        V2ReadLimits::fixture(),
        crate::EmitLimits::fixture(),
    )
    .expect("real writer carry");
    // This writer fixture exercises final carry and rename. Its separate
    // monitor-entry ABI is not a native identity-admission oracle; genuine
    // admitted identity rows are projected in the combined fixture above.
    let rooted_nodes =
        crate::emit::monitor_plan::WRITTEN_NODES.with(|written| written.borrow().clone());
    let base_nodes = emitted_document_nodes(
        &checked,
        |location| checked.checker_record().region(location),
        ceiling(),
    )
    .expect("original emission");
    let expected_declarations: Vec<usize> = rooted
        .selected_exact_declaration_rows()
        .iter()
        .enumerate()
        .filter_map(|(index, row)| {
            rooted_nodes
                .iter()
                .any(|node| {
                    fsl_semantics::model::intake::selected_exact_declaration_row_matches_node(
                        row, node,
                    )
                })
                .then_some(index)
        })
        .collect();
    let expected_fields: Vec<usize> = rooted
        .selected_exact_field_rows()
        .iter()
        .enumerate()
        .filter_map(|(index, row)| {
            rooted_nodes
                .iter()
                .any(|node| {
                    fsl_semantics::model::intake::selected_exact_field_row_matches_node(row, node)
                })
                .then_some(index)
        })
        .collect();
    assert!(
        !expected_declarations.is_empty(),
        "the actual carried model declarations are selected"
    );
    assert!(
        !expected_fields.is_empty(),
        "real selected model record fields survive carry"
    );
    let (declarations, fields) = fsl_package_base::internal::emission_identity_selection(&rooted);
    assert_eq!(declarations, expected_declarations);
    assert_eq!(fields, expected_fields);
    assert_ne!(
        base.package().bytes(),
        rooted.package().bytes(),
        "the actual writer changed its package"
    );
    let original_pair = base
        .selected_source_record_rows()
        .iter()
        .find(|row| {
            row.qualified_declaration
                .iter()
                .map(AsRef::as_ref)
                .eq(["Pair"])
        })
        .expect("original authored record");

    let pair = rooted
        .selected_source_record_rows()
        .iter()
        .find(|row| {
            row.qualified_declaration
                .iter()
                .map(AsRef::as_ref)
                .eq(["Pair"])
        })
        .expect("real renamed source record");
    assert_eq!(pair.members[0].original_member_identity.as_ref(), "fst");
    assert_eq!(pair.members[0].admitted_name.as_ref(), "one");
    assert_eq!(pair.record_key, original_pair.record_key);
    assert_eq!(pair.source_authority, original_pair.source_authority);
    assert_eq!(pair.source_identity, original_pair.source_identity);
    assert_eq!(
        pair.structural_node, original_pair.structural_node,
        "the named declaration retains its original structural identity"
    );
    let before_value = base_nodes
        .iter()
        .find(|node| {
            node.semantic_form.as_ref() == "record_value"
                && node.semantic_type == original_pair.structural_node
        })
        .expect("the real authored mkPair value");
    let after_value = rooted_nodes
        .iter()
        .find(|node| {
            node.semantic_form.as_ref() == "record_value"
                && node.semantic_type == pair.structural_node
        })
        .expect("the actual writer carried the renamed Pair value");
    assert_ne!(
        before_value.node_id, after_value.node_id,
        "renaming the value's binding really rekeys its content node"
    );
    assert!(
        !rooted_nodes
            .iter()
            .any(|node| node.node_id == before_value.node_id),
        "the stale value id is absent from the final graph"
    );
}

#[test]
#[trace("TC-1331", "FR-531-AC-31")]
#[trace("TC-1331", "FR-531-AC-33")]
fn source_record_and_union_copies_without_storage_refuse_without_allocating() {
    use crate::emit::identity_rows::{copy_source_record, copy_source_union};
    use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
    let (emission, _) = fixture();
    let (bounds, storage) = execution();
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(0),
        form: "identity_record_output",
    };
    let record = &emission.selected_source_record_rows()[0];
    let union = &emission.selected_source_union_rows()[0];
    copy_source_record(record, &mut ledger(&bounds, &storage), locus)
        .expect("a genuine record copies");
    copy_source_union(union, &mut ledger(&bounds, &storage), locus).expect("a genuine union copies");
    let owner = StorageBudget::new(StorageClass::Workspace, 0);
    let mut budget = ledger(&bounds, &owner);
    let _ = allocation_counter::measure(|| {});
    let mut refused = None;
    let observed = allocation_counter::measure(|| {
        refused = Some((
            copy_source_record(record, &mut budget, locus).map(drop),
            copy_source_union(union, &mut budget, locus).map(drop),
        ));
    });
    let (record, union) = refused.expect("both calls ran");
    for failure in [record, union] {
        assert_eq!(
            failure.expect_err("no storage admits no row").code(),
            NativeRowErrorCode::Stopped
        );
    }
    assert_eq!(observed.count_total, 0);
    assert_eq!(observed.bytes_total, 0);
}

#[test]
#[trace("TC-1331", "FR-531-AC-31")]
fn sparse_producer_input_selection_keeps_its_retained_field_index() {
    let (mut emission, _) = fixture();
    let (bounds, storage) = execution();
    let (_, selected_fields) = fsl_package_base::internal::emission_identity_selection(&emission);
    let original_index = selected_fields
        .iter()
        .copied()
        .find(|index| *index > 0)
        .expect("the authentic retained field population has a later row");
    let expected = emission.selected_exact_field_rows()[original_index].clone();
    // Exercise the producer-copy phase only. A subset is not claimed to be
    // a complete or authoritative native identity join.
    fsl_package_base::internal::set_emission_identity_selection(
        &mut emission,
        Vec::new(),
        vec![original_index],
    );
    let (declarations, fields) =
        crate::emit::identity_rows::identity_input_rows(&emission, &mut ledger(&bounds, &storage))
            .expect("the original retained field copies");
    assert!(declarations.is_empty());
    assert_eq!(fields, vec![expected]);
    let empty = StorageBudget::new(StorageClass::Workspace, 0);
    let refusal = adapter_error(
        crate::emit::identity_rows::identity_input_rows(
            &emission,
            &mut ledger(&bounds, &empty),
        )
        .expect_err("no storage admits no field row"),
    );
    assert!(refusal.stop().is_some());
}

#[trace("TC-1331", "FR-531-AC-31", "FR-531-AC-33")]
#[test]
fn source_witness_supplier_refuses_without_storage_or_allocation() {
    use crate::read::{EvaluationWitnessSupplier, SourceWitnessSupplier, WitnessSupplyFailure};
    let (emission, package) = fixture();
    let emission = std::sync::Arc::new(emission);
    let supplier = SourceWitnessSupplier::new(&emission);
    let (bounds, _) = execution();
    let empty = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
    let _ = allocation_counter::measure(|| {});
    let mut outcome = None;
    let observed = allocation_counter::measure(|| {
        outcome = Some(supplier.supply(&package, &bounds, &empty));
    });
    let error = match outcome.expect("supplier ran").expect_err("no storage") {
        WitnessSupplyFailure::Rows(error) => error,
        other => panic!("the supplier retains the original row denial: {other:?}"),
    };
    assert_eq!(error.code(), NativeRowErrorCode::Stopped);
    assert_eq!(observed.count_total, 0);
    assert_eq!(observed.bytes_total, 0);
}
