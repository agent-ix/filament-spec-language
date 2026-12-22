// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531: real shared-budget row materialization and allocation refusals.

use super::*;
use crate::{NativeRowError, NativeRowErrorCode};
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{PhysicalStop, Stop};
use filament_semantic_value::checking::CheckMode;
use fsl_package_base::NativeLedger;

fn ample() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
    crate::emit::tests::execution()
}

const ROWS: &str = "\
dimension Time; unit s : Time = rational(1, 1); unit ms : Time = rational(1, 1000) * s;
enum Status { READY, DONE }
ordered enum Level { LOW, MID, HIGH }
record R { statuses: Sequence<Status>[0, 3]; flags: Set<Boolean>; }
function status using v(s: Status, l: Level, r: R): Boolean pure { s = Status::READY }
function quantity using v(a: Quantity<ms>, b: Quantity<s>): Boolean pure { convert<Quantity<s>>(a) = b }
function text using v(a: Text[0, 8; nfc], b: Text[0, 8; nfc]): Boolean pure { a = b }
";

fn emission() -> Emission {
    super::converted_equality::emitted(ROWS)
}

fn mixed_emission() -> Emission {
    super::variant_types::emitted_complete_enums(&format!(
        "{ROWS}\nfunction tier using v(a: M::Tier): Boolean pure {{ a = M::Tier::Gold }}\n\
         function accounts using v(a: M::Account, b: M::Account): Boolean pure {{ a = b }}"
    ))
}

fn native(emission: &Emission) -> CheckedPackageV2 {
    super::source_union_rows::admit_bytes(emission, &wire(emission))
}

/// A storage bound of zero refuses `materialize` with the storage stop, and no
/// byte stays live; an ample allowance materializes.
fn refuses_without_storage<T: std::fmt::Debug>(
    mut materialize: impl FnMut(
        &filament_exact::Bounds,
        &filament_exact::StorageBudget,
    ) -> Result<T, NativeRowError>,
) {
    let (bounds, storage) = ample();
    materialize(&bounds, &storage).expect("ample allowance materializes real rows");
    let limited = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
    let error = materialize(&bounds, &limited).expect_err("no storage is admitted");
    assert_eq!(error.code(), NativeRowErrorCode::Stopped);
    assert!(matches!(
        error.stop(),
        Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
            bound: 0,
            ..
        }))
    ));
    assert!(error.locus().is_some());
    assert_eq!(limited.live(), 0);
}

#[trace("TC-1331", "FR-531-AC-29")]
#[test]
fn equality_witness_materializes_complete_original_rows() {
    let (bounds, storage) = crate::emit::tests::execution();
    let emission = emission();
    let package = native(&emission);
    refuses_without_storage(|bounds, storage| {
        crate::emit::equality_reader::equality_witness(&emission, &package, bounds, storage)
    });
    let witness =
        crate::emit::equality_reader::equality_witness(&emission, &package, &bounds, &storage)
            .expect("real witness");
    let applications = emission.equality_producer_identity_rows();
    assert_eq!(witness.applications().len(), applications.len());
    for (row, original) in witness.applications().iter().zip(applications) {
        assert_eq!(&row.application, original.checked_node());
        assert_eq!(&row.occurrence, original.occurrence());
        assert_eq!(&row.source_map_entry, original.source_map_entry());
        assert_eq!(&row.node_key, original.application());
        assert_eq!(&row.location, original.location());
    }
    assert_eq!(witness.source_units(), emission.selected_source_unit_rows());
    let expected: Vec<_> = emission
        .equality_fact_witness_rows()
        .iter()
        .filter(|row| {
            row.checked_application().package == row.structural_node().package
                && typed_nodes(&emission)
                    .iter()
                    .any(|node| &node.node_id == row.structural_node())
        })
        .collect();
    assert_eq!(witness.facts().len(), expected.len());
    for (row, original) in witness.facts().iter().zip(expected) {
        assert_eq!(&row.application, original.application());
        assert_eq!(&row.checked_application, original.checked_application());
        assert_eq!(&row.structural_node, original.structural_node());
        assert_eq!(&row.structural_key, original.structural_key());
        assert_eq!(row.owner.as_ref(), original.owner());
        assert_eq!(row.value_type.as_deref(), original.value_type());
    }
    let bytes = witness
        .to_bytes(&package, &bounds, &storage)
        .expect("authentic rows encode");
    assert_eq!(
        crate::ReadEqualityRows::read(&bytes, &package, &bounds, &storage)
            .expect("native witness round-trip"),
        witness
    );
}

#[trace("TC-1331", "FR-531-AC-30")]
#[test]
fn enum_and_collection_conversions_preserve_owner_values_under_one_allowance() {
    let emission = mixed_emission();
    refuses_without_storage(|bounds, storage| {
        crate::emit::selected_rows::selected_source_enum_rows(
            &emission,
            &mut NativeLedger::new(bounds, storage).expect("an empty reservation is admitted"),
        )
    });
    refuses_without_storage(|bounds, storage| {
        crate::emit::selected_rows::selected_ir_model_enum_shape_rows(
            &emission,
            &mut NativeLedger::new(bounds, storage).expect("an empty reservation is admitted"),
        )
    });
    for (index, row) in emission
        .selected_source_collection_rows()
        .iter()
        .enumerate()
    {
        refuses_without_storage(|bounds, storage| {
            fsl_package_base::selected_source_collection_row_to_ir(
                row,
                bounds,
                storage,
                bounds.cancel(),
                collection_locus(index),
            )
        });
    }
    let (shared_bounds, shared_storage) = ample();
    let source = crate::emit::selected_rows::selected_source_enum_rows(
        &emission,
        &mut NativeLedger::new(&shared_bounds, &shared_storage)
            .expect("an empty reservation is admitted"),
    )
    .expect("source rows");
    let model = crate::emit::selected_rows::selected_ir_model_enum_shape_rows(
        &emission,
        &mut NativeLedger::new(&shared_bounds, &shared_storage)
            .expect("an empty reservation is admitted"),
    )
    .expect("model shape rows");
    let collections: Vec<_> = emission
        .selected_source_collection_rows()
        .iter()
        .enumerate()
        .map(|(index, row)| {
            fsl_package_base::selected_source_collection_row_to_ir(
                row,
                &shared_bounds,
                &shared_storage,
                shared_bounds.cancel(),
                collection_locus(index),
            )
            .expect("selected collection row")
        })
        .collect();
    for (name, ordered, expected) in [
        ("Status", false, ["DONE", "READY"].as_slice()),
        ("Level", true, ["LOW", "MID", "HIGH"].as_slice()),
    ] {
        let row = source
            .iter()
            .find(|row| {
                row.declaration
                    .qualified_declaration
                    .last()
                    .map(AsRef::as_ref)
                    == Some(name)
            })
            .expect("source declaration");
        assert_eq!(row.declaration.shape.is_ordered(), ordered);
        assert_eq!(
            row.members
                .iter()
                .map(|member| member.case.as_ref())
                .collect::<Vec<_>>(),
            expected
        );
        assert_eq!(
            row.members
                .iter()
                .map(|member| &member.variant)
                .collect::<Vec<_>>(),
            row.declaration.shape.variants().collect::<Vec<_>>()
        );
    }
    assert_eq!(model.len(), emission.selected_model_enum_shape_rows().len());
    for (row, original) in model.iter().zip(emission.selected_model_enum_shape_rows()) {
        assert_eq!(row.structural_node, original.structural_node);
        assert_eq!(row.node_key, original.node_key);
        assert_eq!(row.selected_document, original.selected_document);
        assert_eq!(row.original_identity, original.original_identity);
        assert_eq!(row.shape, original.shape);
        assert_eq!(row.cases.len(), original.cases.len());
        for (case, original) in row.cases.iter().zip(&original.cases) {
            assert_eq!(case.case, original.case);
            assert_eq!(case.structural_node, original.structural_node);
            assert_eq!(case.member_key, original.member_key);
            assert_eq!(
                case.member_original_identity,
                original.member_original_identity
            );
            assert_eq!(case.variant, original.variant);
        }
    }
    assert_eq!(
        collections.len(),
        emission.selected_source_collection_rows().len()
    );
    for (row, original) in collections
        .iter()
        .zip(emission.selected_source_collection_rows())
    {
        assert_eq!(row.structural_node, original.structural_node);
        assert_eq!(row.base_node, original.base_node);
        assert_eq!(row.element_node, original.element_node);
        assert_eq!(row.value_type, original.value_type);
        assert_eq!(row.key_node, original.key_node);
    }
}

#[trace("TC-1331", "FR-531-AC-30")]
#[test]
fn a_retained_map_never_loses_its_key_or_poisons_another_collection() {
    let map_package = mixed_collection_package();
    let maps = emit_package(&map_package, whole_unit).expect("real source map emission");
    assert!(maps
        .selected_source_collection_rows()
        .iter()
        .any(|row| row.key_node.is_some()));
    let (supported_index, supported) = maps
        .selected_source_collection_rows()
        .iter()
        .enumerate()
        .find(|(_, row)| row.key_node.is_none())
        .expect("same emission retains a representable collection");
    let (conversion_bounds, conversion_storage) = ample();
    let converted = fsl_package_base::selected_source_collection_row_to_ir(
        supported,
        &conversion_bounds,
        &conversion_storage,
        conversion_bounds.cancel(),
        collection_locus(supported_index),
    )
    .expect("unrelated map must not poison selected collection conversion");
    assert_eq!(converted.value_type, supported.value_type);
    assert!(
        matches!(&*converted.value_type, ValueType::Collection(value) if value.kind() == CollectionKind::Sequence)
    );
    assert_eq!(converted.element_node, supported.element_node);
    let package = native(&maps);
    let joined = filament_contract_model::SelectedExactIdentities::empty()
        .with_source_collection_rows_bounded(
            &package,
            [converted],
            &conversion_bounds,
            &conversion_storage,
        )
        .expect("IR joins only the requested supported collection despite the retained map");
    let projected = package
        .project_exact_type_bounded(
            &supported.structural_node,
            &joined,
            &conversion_bounds,
            &conversion_storage,
        )
        .expect("IR projects the authentic converted supported collection");
    assert_eq!(projected.value_type(), &*supported.value_type);

    let (map_index, map_row) = maps
        .selected_source_collection_rows()
        .iter()
        .enumerate()
        .find(|(_, row)| row.key_node.is_some())
        .expect("same emission retains map");
    refuses_without_storage(|bounds, storage| {
        fsl_package_base::selected_source_collection_row_to_ir(
            map_row,
            bounds,
            storage,
            bounds.cancel(),
            collection_locus(map_index),
        )
    });
    let (shared_bounds, shared_storage) = ample();
    let converted = fsl_package_base::selected_source_collection_row_to_ir(
        map_row,
        &shared_bounds,
        &shared_storage,
        shared_bounds.cancel(),
        collection_locus(map_index),
    )
    .expect("selected map preserves its real key and value");
    assert_eq!(converted.key_node, map_row.key_node);
    assert_eq!(converted.element_node, map_row.element_node);
    assert_eq!(converted.value_type, map_row.value_type);
    assert!(matches!(&*converted.value_type, ValueType::Map(_)));
    assert_ne!(converted.key_node.as_ref(), Some(&converted.element_node));
    let original_key = converted.key_node.clone().expect("the original map key");
    let identity_rows =
        crate::emit::identity_rows::identity_rows(&maps, &package, &shared_bounds, &shared_storage)
            .expect("authentic record witnesses");
    let identities = identity_rows
        .selected(&package, &shared_bounds, &shared_storage)
        .expect("native source-record identity joins");
    let joined = identities
        .with_source_collection_rows_bounded(
            &package,
            [converted.clone()],
            &shared_bounds,
            &shared_storage,
        )
        .expect("native map join");
    let projected = package
        .project_exact_type_bounded(
            &map_row.structural_node,
            &joined,
            &shared_bounds,
            &shared_storage,
        )
        .expect("native bounded map and record value projection");
    assert_eq!(projected.value_type(), &*map_row.value_type);
    let ValueType::Map(map_type) = projected.value_type() else {
        panic!("the original map must not become another collection kind");
    };
    assert!(matches!(map_type.values(), ValueType::Composite(_)));

    let mut missing_key = converted.clone();
    missing_key.key_node = None;
    let mut wrong_key = converted.clone();
    wrong_key.key_node = Some(converted.element_node.clone());
    let (conversion_bounds, conversion_storage) = ample();
    let mut misplaced_key = fsl_package_base::selected_source_collection_row_to_ir(
        supported,
        &conversion_bounds,
        &conversion_storage,
        conversion_bounds.cancel(),
        collection_locus(supported_index),
    )
    .expect("the unrelated sequence still converts");
    misplaced_key.key_node = Some(original_key);
    for candidate in [missing_key, wrong_key, misplaced_key] {
        let requested = candidate.structural_node.clone();
        let (bounds, storage) = ample();
        let result = identities.with_source_collection_rows_bounded(
            &package,
            [candidate],
            &bounds,
            &storage,
        );
        let error = result.expect_err("invalid map-key association must not join");
        assert!(matches!(
            error,
            filament_contract_model::ExactTypeProjectionBoundedError::Refused(refusal)
                if refusal.code == filament_contract_model::ExactTypeProjectionErrorCode::MismatchedIdentityWitness
                    && refusal.requested.as_deref() == Some(&requested)
                    && refusal.stop.is_none()
        ));
    }
    assert_eq!(map_row.key_node, converted.key_node);
    assert_eq!(map_row.value_type, converted.value_type);
}

#[trace("TC-1331", "FR-531-AC-29")]
#[test]
fn final_row_membership_matches_the_original_filter_after_carry_and_rekey() {
    let (bounds, storage) = crate::emit::tests::execution();
    let emission = emission();
    assert!(!emission.equality_fact_witness_rows().is_empty());
    let mut facts = emission.equality_fact_witness_rows().to_vec();
    let mut foreign = facts[0].clone();
    let (checked_application, _, _, _) =
        fsl_package_base::internal::equality_fact_rekey_parts_mut(&mut foreign);
    checked_application.package = "different-application-package".into();
    facts.push(foreign);
    let omitted = facts[0].structural_node().clone();
    let remaining: Vec<_> = typed_nodes(&emission)
        .iter()
        .filter(|node| node.node_id != omitted)
        .cloned()
        .collect();
    super::super::monitor_plan::refresh_equality_membership(&mut facts, &remaining);
    for row in &facts {
        assert_eq!(
            row.selected_for_emission(),
            row.checked_application().package == row.structural_node().package
                && remaining
                    .iter()
                    .any(|node| node.node_id == *row.structural_node())
        );
    }
    assert!(!facts
        .last()
        .expect("foreign control")
        .selected_for_emission());
    assert!(
        !facts[0].selected_for_emission(),
        "omitted actual node is excluded"
    );
    let mut parts = fsl_package_base::internal::into_emission_parts(self::emission());
    parts.equality_fact_witness_rows = facts;
    let retained = fsl_package_base::internal::emission(parts);
    let renamed = CheckedNodeId {
        package: omitted.package.clone(),
        path: omitted.path.clone(),
        ordinal: omitted.ordinal + 1,
    };
    let mut carried = super::super::monitor_plan::carry_rows(
        &retained,
        &[(omitted.clone(), renamed.clone())],
        &bounds,
        &storage,
    );
    let mut final_nodes = typed_nodes(&emission);
    for node in &mut final_nodes {
        if node.node_id == omitted {
            node.node_id = renamed.clone();
        }
    }
    super::super::monitor_plan::refresh_equality_membership(
        &mut carried
            .as_mut()
            .expect("the rows carry")
            .equality_fact_witness_rows,
        &final_nodes,
    );
    for row in &carried
        .as_ref()
        .expect("the rows carry")
        .equality_fact_witness_rows
    {
        assert_eq!(
            row.selected_for_emission(),
            row.checked_application().package == row.structural_node().package
                && final_nodes
                    .iter()
                    .any(|node| node.node_id == *row.structural_node())
        );
    }
    assert!(
        carried.expect("the rows carry").equality_fact_witness_rows[0].selected_for_emission(),
        "final emitted rekey refreshes a stale omission hint"
    );
}

fn collection_locus(index: usize) -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(index),
        form: "selected_source_collection_row",
    }
}

fn mixed_collection_package() -> CheckedPackage {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_exact::{CardinalityBound, MapType, Presence};
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration,
    };
    use fsl_forms::TypeForm;

    let handle = crate::emit::tests::node_key(
        "pkg",
        vec![filament_exact::PathSegment::Text("R".into())],
        0,
    );
    let value_handle = crate::emit::tests::node_key(
        "pkg",
        vec![filament_exact::PathSegment::Text("V".into())],
        0,
    );
    let value_record = CompositeDeclaration::new(
        value_handle.clone(),
        "V",
        CompositeShape::Record(vec![FieldDeclaration::new(
            "value",
            ValueType::Boolean,
            Presence::Required,
        )]),
    );
    let map = |values, bound: Option<(u64, u64)>| {
        ValueType::map(
            MapType::new(
                ValueType::String,
                values,
                bound.map(|(lower, upper)| CardinalityBound::new(lower, upper).expect("a bound")),
            )
            .expect("a leaf key"),
            &bounds,
            &storage,
        )
    };
    let collection = ValueType::collection(
        CollectionType::new(CollectionKind::Sequence, ValueType::Boolean, None),
        &bounds,
        &storage,
    );
    let record = CompositeDeclaration::new(
        handle,
        "R",
        CompositeShape::Record(vec![
            FieldDeclaration::new(
                "m",
                map(ValueType::Composite(value_handle), Some((1, 4)))
                    .expect("the generous fixture allowance admits"),
                Presence::Required,
            ),
            FieldDeclaration::new(
                "n",
                collection.expect("the generous fixture allowance admits"),
                Presence::Required,
            ),
        ]),
    );
    let span = fsl_foundation::Span { start: 0, end: 0 };
    let mut declarations = fsl_semantics::check::depth_forms::declarations(
        fsl_semantics::check::depth_forms::Form::And,
        1,
    );
    declarations.functions = vec![fsl_semantics::check::depth_forms::function(
        "f",
        &[("r", TypeForm::name("R", span))],
        fsl_semantics::check::depth_forms::boolean(),
        None,
        fsl_forms::Expression::boolean(true),
    )];
    declarations.package_name = "pkg".to_owned();
    declarations.types = crate::emit::tests::type_environment([value_record, record], []);
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

#[trace("TC-1331", "FR-531-AC-33")]
#[test]
fn cold_integer_payloads_refuse_inside_the_real_equality_adapter_without_allocating() {
    cold_integer_adapter_controls(&cold_integer_emission);
}

#[trace("TC-1331", "FR-531-AC-33")]
#[test]
fn fresh_signed_boundary_payloads_remain_exact_through_the_observed_equality_adapter() {
    for (lower, upper) in [
        ("0", "170141183460469231731687303715884105728"),
        ("-170141183460469231731687303715884105729", "0"),
        (
            "-1361129467683753853853498429727072845825",
            "1361129467683753853853498429727072845825",
        ),
    ] {
        let copied =
            cold_integer_adapter_controls(&|| cold_integer_emission_with_bounds(lower, upper));
        // These independent numeric oracles are constructed only after the
        // observed call; no formatting or comparison warms its input payloads.
        let expected = filament_exact::IntegerInterval::construct(
            exact_integer(lower),
            exact_integer(upper),
            &crate::emit::tests::execution().0,
            &crate::emit::tests::execution().1,
        )
        .expect("ordered endpoints");
        let types: Vec<_> = copied
            .facts()
            .iter()
            .filter_map(|row| match row.value_type.as_deref() {
                Some(ValueType::Int(interval)) => Some(interval),
                _ => None,
            })
            .collect();
        assert!(
            !types.is_empty(),
            "the actual adapter retained operand types"
        );
        for interval in types {
            assert_eq!(interval, &expected);
            assert_eq!(interval.lower(), expected.lower());
            assert_eq!(interval.upper(), expected.upper());
        }
    }
}

fn cold_integer_adapter_controls(emit: &dyn Fn() -> Emission) -> crate::ReadEqualityRows {
    let emission = emit();
    let package = native(&emission);
    let (bounds, storage) = crate::emit::tests::execution();
    let expected =
        crate::emit::equality_reader::equality_witness(&emission, &package, &bounds, &storage)
            .expect("independent complete materialization");
    // A newly built emission holds empty lazy caches. It is built outside
    // observation and is never inspected first.
    let cold = emit();
    let no_storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
    let _ = allocation_counter::measure(|| {});
    let mut outcome = None;
    let observed = allocation_counter::measure(|| {
        outcome = Some(crate::emit::equality_reader::equality_witness(
            &cold,
            &package,
            &bounds,
            &no_storage,
        ));
    });
    let error = outcome.expect("adapter ran").expect_err("no storage");
    assert_eq!(observed.count_total, 0);
    assert_eq!(observed.bytes_total, 0);
    assert_eq!(error.code(), NativeRowErrorCode::Stopped);
    assert_eq!(no_storage.live(), 0);
    let fresh = emit();
    let mut copied = None;
    let admitted = allocation_counter::measure(|| {
        copied = Some(crate::emit::equality_reader::equality_witness(
            &fresh, &package, &bounds, &storage,
        ));
    });
    assert!(
        admitted.count_total > 0,
        "successful owned adapter materialization is observed"
    );
    let copied = copied
        .expect("real adapter ran")
        .expect("cold payloads copy under an ample allowance");
    assert_eq!(copied, expected);
    copied
}

fn exact_integer(digits: &str) -> filament_exact::Integer {
    let (bounds, storage) = crate::emit::tests::execution();
    filament_exact::Integer::parse_canonical(digits, &bounds, &storage)
        .expect("canonical integer digits")
}

fn cold_integer_emission() -> Emission {
    cold_integer_emission_with_bounds("0", "340282366920938463463374607431768211457")
}

fn cold_integer_emission_with_bounds(lower: &str, upper: &str) -> Emission {
    // The source syntax deliberately limits Int bounds to i128. The typed
    // composer accepts the Exact interval directly, through the same genuine
    // declaration/check/emission route as the source collection fixtures.
    let handle = crate::emit::tests::node_key(
        "pkg",
        vec![filament_exact::PathSegment::Text("R".into())],
        0,
    );
    let interval = filament_exact::IntegerInterval::construct(
        exact_integer(lower),
        exact_integer(upper),
        &crate::emit::tests::execution().0,
        &crate::emit::tests::execution().1,
    )
    .expect("exact interval");
    let record = CompositeDeclaration::new(
        handle,
        "R",
        CompositeShape::Record(vec![FieldDeclaration::new(
            "value",
            ValueType::Int(interval),
            Presence::Required,
        )]),
    );
    let mut declarations = fsl_semantics::check::depth_forms::declarations(
        fsl_semantics::check::depth_forms::Form::And,
        1,
    );
    let operand = || Expression::field(Expression::name("r"), "value");
    declarations.functions = vec![fsl_semantics::check::depth_forms::function(
        "same",
        &[(
            "r",
            TypeForm::name("R", fsl_foundation::Span { start: 0, end: 0 }),
        )],
        fsl_semantics::check::depth_forms::boolean(),
        None,
        Expression::binary(BinaryOperator::Equal, operand(), operand()),
    )];
    declarations.package_name = "pkg".into();
    declarations.types = crate::emit::tests::type_environment([record], []);
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("typed Exact interval checks: {refusals:?}"));
    emit_package(&CheckedPackage::link(graph), whole_unit)
        .expect("genuine checked numeric emission")
}

#[trace("FSpec-FR-825-AC-1")]
#[test]
fn synthesized_value_validity_region_names_its_application_occurrence() {
    let (bounds, storage) = crate::emit::tests::execution();
    const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
                      profile v = \"filament.value.complete/v1\";\n";
    // The spanless tests above prove that caller placement is consulted; this
    // source-backed case checks that the record names the comparison inside
    // a larger function body.
    let declarations = "record R { amount: Int[0, 9]; }\n\
        function same using v(r: R): Boolean pure { r.amount = r.amount and true }";
    let source_text = format!("{HEADER}{declarations}\n");
    let graph = super::converted_equality::checked_graph(declarations);
    let placements: HashMap<_, _> = graph
        .occurrences(&bounds, &storage)
        .expect("the generous fixture allowance admits")
        .filter_map(|(_, _, location)| {
            graph
                .region(location)
                .map(|region| (location.clone(), region))
        })
        .collect();
    let emission = emit_package(&CheckedPackage::link(graph), |location| {
        placements.get(location).cloned()
    })
    .expect("the synthesized source emits");
    let wire = wire(&emission);
    let entries = wire["source_map"]
        .as_array()
        .expect("source map is an array");
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic nodes are an array");
    let value_validity = nodes
        .iter()
        .find(|node| node["semantic_form"] == "value_validity")
        .expect("the scalar application has a value-validity record node");
    let generated = entries
        .iter()
        .find(|entry| entry["role"] == "generated" && entry["node_id"] == value_validity["node_id"])
        .expect("the scalar application has a generated value-validity record");
    let region = &generated["regions"][0];
    let start = usize::try_from(
        region["start"]
            .as_u64()
            .expect("region start is an integer"),
    )
    .expect("region start fits usize");
    let end = usize::try_from(region["end"].as_u64().expect("region end is an integer"))
        .expect("region end fits usize");
    let body_start = source_text.find("pure {").expect("function body") + "pure {".len();
    let body_end = source_text.rfind('}').expect("function body close");
    assert!(body_start < start && start < end && end < body_end);
    assert_eq!(
        source_text
            .as_bytes()
            .get(start..end)
            .expect("the generated region is within the synthesized source"),
        b"r.amount = r.amount"
    );
}

#[trace("FSpec-FR-825-AC-1")]
#[test]
fn shared_value_validity_application_uses_each_occurrence_region() {
    let (bounds, storage) = crate::emit::tests::execution();
    const COUNT: usize = 2_000;
    const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
                      profile v = \"filament.value.complete/v1\";\n";
    let expressions = std::iter::repeat_n("x + 1 = 0", COUNT)
        .collect::<Vec<_>>()
        .join(" and ");
    let declarations =
        format!("function repeated using v(x: Int[0, 9]): Boolean pure {{ {expressions} }}");
    let source_text = format!("{HEADER}{declarations}\n");
    let graph = super::converted_equality::checked_graph(&declarations);
    let placements: HashMap<_, _> = graph
        .occurrences(&bounds, &storage)
        .expect("the generous fixture allowance admits")
        .filter_map(|(_, _, location)| {
            graph
                .region(location)
                .map(|region| (location.clone(), region))
        })
        .collect();
    let emission = emit_package(&CheckedPackage::link(graph), |location| {
        placements.get(location).cloned()
    })
    .expect("the repeated shared application emits");
    let wire = wire(&emission);
    let entries = wire["source_map"].as_array().expect("source map array");
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic nodes array");
    let generated_regions: HashSet<_> = nodes
        .iter()
        .filter(|node| node["semantic_form"] == "value_validity")
        .filter_map(|node| {
            entries
                .iter()
                .find(|entry| entry["role"] == "generated" && entry["node_id"] == node["node_id"])
                .and_then(|entry| entry["regions"].as_array()?.first())
                .and_then(|region| {
                    let start = region["start"].as_u64()?;
                    let end = region["end"].as_u64()?;
                    let text = source_text
                        .as_bytes()
                        .get(usize::try_from(start).ok()?..usize::try_from(end).ok()?)?;
                    matches!(text, b"x + 1" | b"x + 1 = 0").then_some((start, end))
                })
        })
        .collect();
    let expression_regions: HashSet<_> = entries
        .iter()
        .filter(|entry| entry["role"] == "expression")
        .filter_map(|entry| {
            let region = entry["regions"].as_array()?.first()?;
            let start = region["start"].as_u64()?;
            let end = region["end"].as_u64()?;
            matches!(
                source_text
                    .as_bytes()
                    .get(usize::try_from(start).ok()?..usize::try_from(end).ok()?)?,
                b"x + 1" | b"x + 1 = 0"
            )
            .then_some((start, end))
        })
        .collect();
    let five_byte_regions = expression_regions
        .iter()
        .filter(|(start, end)| end - start == 5)
        .count();
    let nine_byte_regions = expression_regions
        .iter()
        .filter(|(start, end)| end - start == 9)
        .count();
    assert_eq!(five_byte_regions, COUNT);
    assert_eq!(nine_byte_regions, COUNT);
    assert_eq!(generated_regions, expression_regions);
}
