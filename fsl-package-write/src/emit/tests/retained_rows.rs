// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-251-AC-42 (TC-1081 step 26): the plan-root writer carries every witness
//! row of the emission it writes onto, with each node id re-keyed through the
//! writer's renames. Each test builds one emission holding rows of every
//! kind, re-keys it through a rename of every node id the rows name, and
//! reads each id field of each row back.

use filament_contract_model::{
    CheckedNodeId, CheckedNodePathSegment, ClockConfiguration, SelectedTupleDeclarationRow,
    TemporalBinding,
};
use filament_semantic_value::checking::CheckMode;

use super::converted_equality::emitted as emitted_quantities;
use super::state_transition::{operation_member_rows, operation_unit};
use super::variant_types::{emitted_enums, UNIT};
use super::*;
use crate::emit::monitor_plan::carry_rows;
use crate::emit::{EqualityFactWitness, OmissionCause, OmittedNode};

/// The id the writer renames `id` to in these tests: a different package.
fn renamed(id: &CheckedNodeId) -> CheckedNodeId {
    CheckedNodeId {
        package: format!("renamed:{}", id.package).into(),
        path: id.path.clone(),
        ordinal: id.ordinal,
    }
}

/// One emission whose rows of every kind are non-empty: the quantity
/// equality fixture's producer and fact rows (unit, dimension, conversion),
/// the enum fixture's enum rows and enum-member facts, and synthetic rows of
/// the kinds those fixtures do not produce.
/// Also returns the ids of every node of the graphs merged into it.
fn composite() -> (Emission, Vec<CheckedNodeId>) {
    let (bounds, storage) = crate::emit::tests::execution();
    let base = emitted_quantities(
        "dimension Time; unit s : Time = rational(1, 1); unit ms : Time = rational(1, 1000) * s;\n\
         function same using v(a: Quantity<ms>, b: Quantity<ms>): Boolean pure { a = b and convert<Quantity<ms>>(a) = b }",
    );
    let mut node_ids = typed_node_ids(&base);
    let mut base = fsl_package_base::internal::into_emission_parts(base);
    let compound = emitted_quantities(
        "dimension Length; dimension Area = Length;\n\
         unit m : Length = rational(1, 1); unit cm : Length = rational(1, 100) * m;\n\
         unit mm : Length = rational(1, 10) * cm;\n\
         unit sqm : Area = rational(1, 1);\n\
         function quantity using v(a: Quantity<mm>, b: Quantity<m>): Boolean pure { convert<Quantity<m>>(a) = b }\n\
         function area using v(a: Quantity<sqm>, b: Quantity<sqm>): Boolean pure { a = b }\n\
         function compound using v(a: Quantity<m>, b: Quantity<m>): Boolean pure { a * b = a * b }",
    );
    node_ids.extend(typed_node_ids(&compound));
    let compound = fsl_package_base::internal::into_emission_parts(compound);
    base.equality_producer_identity_rows
        .extend(compound.equality_producer_identity_rows);
    base.equality_fact_witness_rows
        .extend(compound.equality_fact_witness_rows);
    let enums = emitted_enums(UNIT);
    base.selected_model_enum_declaration_rows =
        enums.selected_model_enum_declaration_rows().to_vec();
    base.selected_model_enum_member_rows = enums.selected_model_enum_member_rows().to_vec();
    let (_, source_enums) = emit_from_text(super::source_enum_rows::STATUS);
    base.selected_enum_declaration_rows = source_enums.selected_enum_declaration_rows().to_vec();
    base.selected_enum_member_rows = source_enums.selected_enum_member_rows().to_vec();
    node_ids.extend(typed_node_ids(&source_enums));
    let (_, source_unions) = emit_from_text(super::source_union_rows::SHAPE);
    base.selected_source_union_rows = source_unions.selected_source_union_rows().to_vec();
    let (_, source_records) = emit_from_text(super::source_record_rows::RECORDS);
    base.selected_source_record_rows = source_records.selected_source_record_rows().to_vec();
    node_ids.extend(typed_node_ids(&source_records));
    node_ids.extend(typed_node_ids(&source_unions));
    node_ids.extend(typed_node_ids(&enums));
    let enums = fsl_package_base::internal::into_emission_parts(enums);
    base.equality_producer_identity_rows
        .extend(enums.equality_producer_identity_rows);
    base.equality_fact_witness_rows
        .extend(enums.equality_fact_witness_rows);
    let id = |name: &str| CheckedNodeId {
        package: "p".into(),
        path: vec![filament_contract_model::CheckedNodePathSegment::Name(
            name.into(),
        )],
        ordinal: 0,
    };
    base.selected_operation_member_rows = operation_member_rows(&operation_unit());
    assert!(!base.selected_operation_member_rows.is_empty());
    base.selected_tuple_declaration_rows = vec![SelectedTupleDeclarationRow::new(
        id("tuple"),
        "doc",
        "Pair",
        base.equality_producer_identity_rows[0]
            .application()
            .clone(),
    )];
    base.selected_exact_declaration_rows =
        vec![filament_contract_model::SelectedExactDeclarationRow::new(
            id("declaration"),
            "doc",
            filament_contract_model::SelectedExactDeclarationForm::RecordValueType,
            "R",
            filament_contract_model::SelectedExactIdentity::Record(
                base.equality_producer_identity_rows[0]
                    .application()
                    .clone(),
            ),
        )];
    base.selected_exact_field_rows = vec![filament_contract_model::SelectedExactFieldRow::new(
        id("record"),
        "doc",
        "R",
        "f",
        filament_exact::MemberId::construct(
            filament_exact::MemberOwner::Node(
                base.equality_producer_identity_rows[0]
                    .application()
                    .clone(),
            ),
            "f".to_owned(),
            &bounds,
            &storage,
        )
        .expect("a member id"),
    )];
    base.selected_source_unit_rows = vec![filament_contract_model::SelectedSourceUnitRow::new(
        id("unit"),
        "authority",
        "identity",
        vec!["ms".into()],
        filament_exact::UnitId::Declared(
            base.equality_producer_identity_rows[0]
                .application()
                .clone(),
        ),
    )];
    base.omitted = vec![
        OmittedNode {
            node: id("omitted"),
            cause: OmissionCause::NamesAbsentNode(id("absent")),
        },
        OmittedNode {
            node: id("omitted-2"),
            cause: OmissionCause::NamesOmittedNode(id("omitted")),
        },
    ];
    base.temporal_binding_rows = fsl_package_base::internal::temporal_binding_rows(
        vec![(
            base.equality_producer_identity_rows[0]
                .application()
                .clone(),
            TemporalBinding {
                declaration: id("clause"),
                occurrence: 0,
                clock_name: "model-time".into(),
                clock: ClockConfiguration::EventPosition {
                    sequence_authority: "authority".into(),
                },
                source_unit: None,
                trace: None,
            },
        )],
        Vec::new(),
    );
    base.temporal_rows = fsl_package_base::internal::temporal_rows(
        vec![crate::emit::TemporalClauseRef {
            declaration: id("clause"),
            occurrence: 0,
            clause: 0,
        }],
        Vec::new(),
        vec![TemporalBinding {
            declaration: id("clause"),
            occurrence: 0,
            clock_name: "model-time".into(),
            clock: ClockConfiguration::EventPosition {
                sequence_authority: "authority".into(),
            },
            source_unit: None,
            trace: None,
        }],
    );
    (fsl_package_base::internal::emission(base), node_ids)
}

/// The renames of every node id in `node_ids` (the nodes of the graphs merged
/// into `emission`) and of every id any row of `emission` names.
fn renames_of(
    emission: &Emission,
    node_ids: &[CheckedNodeId],
) -> Vec<(CheckedNodeId, CheckedNodeId)> {
    let mut ids: Vec<CheckedNodeId> = node_ids.to_vec();
    let mut push = |id: &CheckedNodeId| ids.push(id.clone());
    for row in emission.selected_operation_member_rows() {
        push(&row.anchor);
    }
    for row in emission.selected_tuple_declaration_rows() {
        push(&row.structural_node);
    }
    for row in emission.selected_source_unit_rows() {
        push(&row.structural_node);
    }
    for row in emission.selected_source_record_rows() {
        push(&row.structural_node);
        row.members
            .iter()
            .filter_map(|m| m.type_node.as_ref())
            .for_each(&mut push);
    }
    for row in emission.selected_source_union_rows() {
        push(&row.structural_node);
        for member in &row.members {
            member.payload_nodes.iter().for_each(&mut push);
        }
    }
    for row in emission.selected_exact_declaration_rows() {
        push(&row.structural_node);
    }
    for row in emission.selected_exact_field_rows() {
        push(&row.record_node);
    }
    for row in emission.omitted() {
        push(&row.node);
        if let OmissionCause::NamesAbsentNode(id) | OmissionCause::NamesOmittedNode(id) = &row.cause
        {
            push(id);
        }
    }
    for (_, row) in emission.temporal_binding_rows().rows() {
        push(&row.declaration);
    }
    for row in emission.temporal_rows().clauses() {
        push(&row.declaration);
    }
    for row in emission.temporal_rows().bindings() {
        push(&row.declaration);
    }
    ids.sort();
    ids.dedup();
    ids.iter().map(|id| (id.clone(), renamed(id))).collect()
}

fn fact_kind(fact: &EqualityFactWitness) -> &'static str {
    match fact {
        EqualityFactWitness::Unit { .. } => "unit",
        EqualityFactWitness::DimensionTerm { .. } => "dimension term",
        EqualityFactWitness::ConversionEdge { .. } => "conversion edge",
        EqualityFactWitness::EnumMember { .. } => "enum member",
        _ => "other",
    }
}

/// The node ids a fact names.
fn fact_ids(fact: &EqualityFactWitness) -> Vec<&CheckedNodeId> {
    match fact {
        EqualityFactWitness::OperandType { .. }
        | EqualityFactWitness::DimensionDeclaration { .. }
        | EqualityFactWitness::TextPlanType { .. } => Vec::new(),
        EqualityFactWitness::Unit { quantity_type, .. } => vec![quantity_type],
        EqualityFactWitness::DimensionTerm { base_node, .. } => vec![base_node],
        EqualityFactWitness::ConversionEdge { target_node, .. } => vec![target_node],
        EqualityFactWitness::EnumMember {
            source_declaration_node,
            declaration_node,
            member_node,
            ..
        } => vec![source_declaration_node, declaration_node, member_node],
    }
}

/// Every row kind is carried, and each node id each row holds is the renamed
/// id of the id the original row held.
#[trace("TC-1081", "FR-251-AC-42")]
#[test]
fn every_retained_row_kind_is_carried_with_its_node_ids_rekeyed() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (emission, node_ids) = composite();
    let changes = renames_of(&emission, &node_ids);
    let rows = carry_rows(&emission, &changes, &bounds, &storage).expect("the rows carry");

    assert!(!emission.selected_operation_member_rows().is_empty());
    assert_eq!(
        rows.selected_operation_member_rows.len(),
        emission.selected_operation_member_rows().len()
    );
    for (got, was) in rows
        .selected_operation_member_rows
        .iter()
        .zip(emission.selected_operation_member_rows())
    {
        assert_eq!(got.anchor, renamed(&was.anchor), "operation-member anchor");
    }

    assert_eq!(rows.selected_tuple_declaration_rows.len(), 1);
    assert_eq!(
        rows.selected_tuple_declaration_rows[0].structural_node,
        renamed(&emission.selected_tuple_declaration_rows()[0].structural_node),
        "tuple declaration"
    );

    assert_eq!(rows.selected_source_unit_rows.len(), 1);
    assert_eq!(
        rows.selected_source_unit_rows[0].structural_node,
        renamed(&emission.selected_source_unit_rows()[0].structural_node),
        "source unit"
    );

    assert!(!emission.selected_model_enum_declaration_rows().is_empty());
    assert_eq!(
        rows.selected_model_enum_declaration_rows.len(),
        emission.selected_model_enum_declaration_rows().len()
    );
    for (got, was) in rows
        .selected_model_enum_declaration_rows
        .iter()
        .zip(emission.selected_model_enum_declaration_rows())
    {
        assert_eq!(got.structural_node, renamed(&was.structural_node), "enum");
    }
    assert!(!emission.selected_model_enum_member_rows().is_empty());
    assert_eq!(
        rows.selected_model_enum_member_rows.len(),
        emission.selected_model_enum_member_rows().len()
    );
    for (got, was) in rows
        .selected_model_enum_member_rows
        .iter()
        .zip(emission.selected_model_enum_member_rows())
    {
        assert_eq!(got.structural_node, renamed(&was.structural_node), "member");
        assert_eq!(
            got.declaration_node,
            renamed(&was.declaration_node),
            "member's declaration"
        );
    }

    assert!(!emission.selected_enum_declaration_rows().is_empty());
    assert_eq!(
        rows.selected_enum_declaration_rows.len(),
        emission.selected_enum_declaration_rows().len()
    );
    for (got, was) in rows
        .selected_enum_declaration_rows
        .iter()
        .zip(emission.selected_enum_declaration_rows())
    {
        let mut want = was.clone();
        want.structural_node = renamed(&was.structural_node);
        assert_eq!(got, &want, "source enum");
    }
    assert!(!emission.selected_enum_member_rows().is_empty());
    assert_eq!(
        rows.selected_enum_member_rows.len(),
        emission.selected_enum_member_rows().len()
    );
    for (got, was) in rows
        .selected_enum_member_rows
        .iter()
        .zip(emission.selected_enum_member_rows())
    {
        let mut want = was.clone();
        want.structural_node = renamed(&was.structural_node);
        want.declaration_node = renamed(&was.declaration_node);
        assert_eq!(got, &want, "source member");
    }

    assert_eq!(rows.selected_source_union_rows.len(), 1);
    for (got, was) in rows
        .selected_source_union_rows
        .iter()
        .zip(emission.selected_source_union_rows())
    {
        let mut want = was.clone();
        want.structural_node = renamed(&was.structural_node);
        for member in &mut want.members {
            member.payload_nodes = member.payload_nodes.iter().map(renamed).collect();
        }
        assert_eq!(got, &want, "source union");
        assert!(want.members.iter().any(|m| !m.payload_nodes.is_empty()));
    }

    assert_eq!(
        rows.selected_source_record_rows.len(),
        emission.selected_source_record_rows().len()
    );
    assert!(!rows.selected_source_record_rows.is_empty());
    for (got, was) in rows
        .selected_source_record_rows
        .iter()
        .zip(emission.selected_source_record_rows())
    {
        let mut want = was.clone();
        want.structural_node = renamed(&was.structural_node);
        for member in &mut want.members {
            member.type_node = member.type_node.as_ref().map(renamed);
        }
        assert_eq!(got, &want, "source record");
    }

    assert_eq!(rows.selected_exact_declaration_rows.len(), 1);
    assert_eq!(
        rows.selected_exact_declaration_rows[0].structural_node,
        renamed(&emission.selected_exact_declaration_rows()[0].structural_node),
        "exact declaration"
    );
    assert_eq!(rows.selected_exact_field_rows.len(), 1);
    assert_eq!(
        rows.selected_exact_field_rows[0].record_node,
        renamed(&emission.selected_exact_field_rows()[0].record_node),
        "exact field's record"
    );

    assert!(!emission.equality_producer_identity_rows().is_empty());
    assert_eq!(
        rows.equality_producer_identity_rows.len(),
        emission.equality_producer_identity_rows().len()
    );
    for (got, was) in rows
        .equality_producer_identity_rows
        .iter()
        .zip(emission.equality_producer_identity_rows())
    {
        assert_eq!(*got.checked_node(), renamed(was.checked_node()));
        assert_eq!(
            got.source_map_entry().node_id,
            renamed(&was.source_map_entry().node_id)
        );
    }

    assert!(!emission.equality_fact_witness_rows().is_empty());
    assert_eq!(
        rows.equality_fact_witness_rows.len(),
        emission.equality_fact_witness_rows().len()
    );
    let mut seen: Vec<&'static str> = Vec::new();
    for (got, was) in rows
        .equality_fact_witness_rows
        .iter()
        .zip(emission.equality_fact_witness_rows())
    {
        assert_eq!(
            *got.checked_application(),
            renamed(was.checked_application())
        );
        assert_eq!(*got.structural_node(), renamed(was.structural_node()));
        assert_eq!(
            got.source_map_entry().node_id,
            renamed(&was.source_map_entry().node_id)
        );
        let (got_ids, was_ids) = (fact_ids(got.fact()), fact_ids(was.fact()));
        assert_eq!(got_ids.len(), was_ids.len());
        for (got_id, was_id) in got_ids.into_iter().zip(was_ids) {
            assert_eq!(*got_id, renamed(was_id), "{:?}", was.fact());
            let kind = fact_kind(was.fact());
            if !seen.contains(&kind) {
                seen.push(kind);
            }
        }
    }
    // The fixtures hold a node-naming fact of each variant that names one.
    for kind in ["unit", "dimension term", "conversion edge", "enum member"] {
        assert!(
            seen.contains(&kind),
            "no {kind} fact names a node: {seen:?}"
        );
    }

    assert_eq!(rows.omitted.len(), 2);
    assert_eq!(rows.omitted[0].node, renamed(&emission.omitted()[0].node));
    assert_eq!(
        rows.omitted[0].cause,
        OmissionCause::NamesAbsentNode(renamed(&emission_id(&emission.omitted()[0].cause)))
    );
    assert_eq!(
        rows.omitted[1].cause,
        OmissionCause::NamesOmittedNode(renamed(&emission_id(&emission.omitted()[1].cause)))
    );

    assert_eq!(rows.temporal_binding_rows.rows().len(), 1);
    assert_eq!(
        rows.temporal_binding_rows.rows()[0].1.declaration,
        renamed(&emission.temporal_binding_rows().rows()[0].1.declaration),
        "temporal binding declaration"
    );
    assert_eq!(rows.temporal_rows.clauses().len(), 1);
    assert_eq!(
        rows.temporal_rows.clauses()[0].declaration,
        renamed(&emission.temporal_rows().clauses()[0].declaration),
        "temporal clause reference"
    );
    assert_eq!(rows.temporal_rows.clauses()[0].occurrence, 0);
    assert_eq!(rows.temporal_rows.bindings().len(), 1);
    assert_eq!(
        rows.temporal_rows.bindings()[0].declaration,
        renamed(&emission.temporal_rows().bindings()[0].declaration),
        "temporal row declaration"
    );
}

fn emission_id(cause: &OmissionCause) -> CheckedNodeId {
    match cause {
        OmissionCause::NamesAbsentNode(id) | OmissionCause::NamesOmittedNode(id) => id.clone(),
        other => panic!("{other:?} names no node"),
    }
}

/// An id no rename names is carried unchanged, and a row naming a renamed
/// node and one naming another are each re-keyed independently.
#[trace("TC-1081", "FR-251-AC-42")]
#[test]
fn a_row_naming_a_node_no_rename_touches_is_carried_unchanged() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (emission, _) = composite();
    let rows = carry_rows(&emission, &[], &bounds, &storage).expect("the rows carry");
    assert_eq!(rows.omitted, emission.omitted());
    assert_eq!(
        rows.selected_operation_member_rows,
        emission.selected_operation_member_rows()
    );
    assert_eq!(
        rows.selected_tuple_declaration_rows,
        emission.selected_tuple_declaration_rows()
    );
    assert_eq!(
        rows.equality_producer_identity_rows,
        emission.equality_producer_identity_rows()
    );
    assert_eq!(
        rows.equality_fact_witness_rows,
        emission.equality_fact_witness_rows()
    );
    assert_eq!(
        &rows.temporal_binding_rows,
        emission.temporal_binding_rows()
    );
    assert_eq!(&rows.temporal_rows, emission.temporal_rows());
    let one = emission.omitted()[0].node.clone();
    let rows = carry_rows(
        &emission,
        &[(one.clone(), renamed(&one))],
        &bounds,
        &storage,
    )
    .expect("the rows carry");
    assert_eq!(rows.omitted[0].node, renamed(&one));
    assert_eq!(rows.omitted[1].node, emission.omitted()[1].node);
    assert_eq!(
        rows.omitted[1].cause,
        OmissionCause::NamesOmittedNode(renamed(&one)),
        "a cause naming the renamed node follows it"
    );
}

/// FR-251-AC-42 end to end: `emit_monitor_plan_over` hands the renames it
/// performs (a renamed record's value node and the four entry functions, whose
/// ids become declaration-less content keys) to the row carry, so a retained
/// row that names either by its id in the base package names it by its new id
/// in the returned package.
#[trace("TC-1081", "FR-251-AC-42", "FR-576-AC-1")]
#[test]
fn the_writers_renames_reach_the_rows_it_carries() {
    let (bounds, storage) = crate::emit::tests::execution();
    use super::admission_corpus::config_version_unit;
    use crate::emit::{emit_monitor_plan_over, MonitorPlanWire};

    let body = "temporal C using tt over (c: Config::ConfigVersion) clock \"model-time\" on origin { always holds(c.versionNumber = 2) }\n\
        record State { now: Integer; }\n\
        record Inputs { x: Integer; }\n\
        record Scope { y: Integer; }\n\
        record Result { lab: String; }\n\
        record Pair { fst: Integer; }\n\
        function mkPair using v(): Pair pure { Pair { fst: 1 } }\n\
        function pick using v(p: Pair): Integer pure { p.fst }\n\
        function results using v(): Sequence<Result> pure { sequence[Result { lab: \"a\" }] }\n\
        function e0 using v(s: State): State pure { s }\n\
        function e1 using v(s: State, i: Inputs): State pure { s }\n\
        function e2 using v(s: State, p: Scope): State pure { s }\n\
        function e3 using v(s: State, g: Integer): State pure { s }\n\
        body updateBody using v on Config::ConfigVersion::attemptUpdate() { true }\n";
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = super::clock_places::clocked_unit(body).replace(
        "profile t = \"filament.temporal.complete/v1\";\n",
        "profile t = \"filament.temporal.complete/v1\";\nprofile tt = \"filament.temporal.timed/v1\";\n",
    );
    let (graph, owner) = check_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles"),
        CheckMode::Linked,
        CheckingLimits::default(),
    )
    .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let package = crate::link_prepared(graph, owner).expect("the original source owner links");
    let emission = emit_checked(&package).expect("the package emits");

    let wire_before = wire(&emission);
    let nodes_before = nodes(&wire_before);
    let id_of = |found: &Value| -> CheckedNodeId {
        serde_json::from_value(found["node_id"].clone()).expect("a node id")
    };
    let entry_names = ["e0", "e1", "e2", "e3"];
    let entries_before: Vec<CheckedNodeId> = entry_names
        .iter()
        .map(|name| {
            id_of(
                nodes_before
                    .iter()
                    .find(|n| n["declaration"]["qualified_name"] == json!([name]))
                    .expect("an entry"),
            )
        })
        .collect();
    let pair = nodes_before
        .iter()
        .find(|n| n["declaration"]["qualified_name"] == json!(["Pair"]))
        .expect("the renamed record");
    let value_before = id_of(
        nodes_before
            .iter()
            .find(|n| n["semantic_form"] == "record_value" && n["semantic_type"] == pair["node_id"])
            .expect("the renamed record's value node"),
    );
    let projected = |found: &&Value| {
        found["body"]["operation"]["identity"] == "filament.op.record.project"
            && found["body"]["operation"]["member"]["declaration"] == pair["node_id"]
    };
    let projection_before = id_of(
        nodes_before
            .iter()
            .find(projected)
            .expect("the renamed record's field projection"),
    );
    let mut parts = fsl_package_base::internal::into_emission_parts(emission);
    parts.omitted = entries_before
        .iter()
        .chain([&value_before, &projection_before])
        .map(|node| OmittedNode {
            node: node.clone(),
            cause: OmissionCause::DeclarationOccurrenceMismatch,
        })
        .collect();
    let emission = fsl_package_base::internal::emission(parts);

    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .expect("a fresh evidence key");
    let clause_key = package.checked().temporal_clauses()[0].identity();
    let formula = package.checked().temporal_clauses()[0]
        .clause()
        .formula();
    let rate =
        filament_exact::Rational::from_parts(&1_i64.into(), &500_i64.into(), &bounds, &storage)
            .unwrap();
    let zero =
        filament_exact::Rational::from_parts(&0_i64.into(), &1_i64.into(), &bounds, &storage)
            .unwrap();
    let wire_plan = MonitorPlanWire {
        clause: clause_key,
        clause_occurrence: package.checked().temporal_clauses()[0].claim().ordinal(),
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
        &emission,
        fsl_semantics::library::LibraryName::new(emission.package().name()).unwrap(),
        &evidence,
        &wire_plan,
        crate::V2ReadLimits::fixture(),
        crate::EmitLimits::fixture(),
        &bounds,
        &storage,
    )
    .expect("the plan root is written");

    let bodies = body_rows(&emission).expect("the base carries operation_bodies");
    assert!(!bodies.is_empty());
    assert_eq!(
        body_rows(&rooted),
        Some(bodies),
        "the plan writer carries the operation bodies"
    );
    let after_ids = typed_node_ids(&rooted);
    let after: Vec<&CheckedNodeId> = after_ids.iter().collect();
    let carried: Vec<&CheckedNodeId> = rooted.omitted().iter().map(|row| &row.node).collect();
    // Four entries, the record value and the field projection.
    assert_eq!(carried.len(), 6);
    for (carried, before) in carried.iter().zip(
        entries_before
            .iter()
            .chain([&value_before, &projection_before]),
    ) {
        assert_ne!(
            *carried, before,
            "the row names the new id, not the base id"
        );
        assert!(
            after.contains(carried),
            "the new id is a node of the package"
        );
        assert!(
            !after.contains(&before),
            "the base id is gone from the package"
        );
    }

    // The projection's body and its id name the field by one spelling.
    let wire_after = wire(&rooted);
    let projection = nodes(&wire_after)
        .iter()
        .find(projected)
        .expect("the renamed record's field projection");
    assert_eq!(projection["body"]["operation"]["member"]["name"], "one");
    let spelled = id_of(projection)
        .path
        .iter()
        .filter_map(|segment| match segment {
            CheckedNodePathSegment::Name(name) if matches!(name.as_ref(), "fst" | "one") => {
                Some(name.to_string())
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(spelled, ["one"]);
}
