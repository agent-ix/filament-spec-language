// SPDX-License-Identifier: AGPL-3.0-or-later
//! The abstract join bundle is admitted against the checked package before
//! the checker constructs its model input.

use super::{bare_from_abstract_model_join_supply, AbstractModelJoinSupply};
use crate::exec_fixture::Root;
use fsl_package_base::V2ReadLimits;
use ix_trace_rs::trace;
use serde_json::json;

#[path = "../../../../fsl-semantics/tests/support/child_composite.rs"]
#[allow(
    clippy::duplicate_mod,
    reason = "use the checked model fixture for selected exact rows"
)]
mod child_composite_fixture;

struct Fixture {
    package: filament_contract_model::CheckedPackageV2,
    supply: AbstractModelJoinSupply,
}

fn fixture() -> Fixture {
    let id = |node: &str| format!("ix://{}/{node}", child_composite_fixture::PACKAGE);
    let origin = |node: &str| {
        let identity = id(node);
        json!({"generated": {
            "generatorIdentity": identity,
            "generatorVersion": "1.0.0",
            "inputIdentities": [identity],
        }})
    };
    let mut model = child_composite_fixture::document();
    model["types"].as_array_mut().expect("model types").extend([
        json!({"identity": id("ModelPair"), "displayName": "ModelPair",
            "kind": {"module": "test/business", "name": "tuple_type"},
            "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "positions": [
                {"identity": id("ModelPair/p0"), "typeRef": "ix://filament/native/Integer",
                 "origin": origin("ModelPair/p0")},
                {"identity": id("ModelPair/p1"), "typeRef": "ix://filament/native/Integer",
                 "origin": origin("ModelPair/p1")},
            ], "origin": origin("ModelPair")}),
        json!({"identity": id("ModelChoice"), "displayName": "ModelChoice",
            "kind": {"module": "test/business", "name": "variant_type"},
            "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "variants": [
                {"identity": id("variant/ModelChoice-Ready"),
                 "name": "Ready",
                 "origin": {"source": {"sourceIdentity": id("spec"), "path": "spec.fspec",
                    "startLine": 10, "startColumn": 3}},
                 "payloadType": "ix://filament/native/Integer"},
                {"identity": id("variant/ModelChoice-None"),
                 "name": "None",
                 "origin": {"source": {"sourceIdentity": id("spec"), "path": "spec.fspec",
                    "startLine": 11, "startColumn": 3}}},
            ], "origin": origin("ModelChoice")}),
    ]);
    model["constructs"]
        .as_array_mut()
        .expect("model constructs")
        .extend([
            json!({
                "kind": {"module": "test/business", "name": "tuple_type"},
                "moduleVersion": "1.0.0",
                "construct": {"identity": "none", "shape": "tuple",
                    "members": {"positions": "required"},
                    "meaning": fsl_semantics::model::intake::meaning::TUPLE_VALUE_TYPE},
            }),
            json!({
                "kind": {"module": "test/business", "name": "variant_type"},
                "moduleVersion": "1.0.0",
                "construct": {"identity": "none", "shape": "enumeration",
                    "members": {"variants": "required"},
                    "meaning": fsl_semantics::model::intake::meaning::VARIANT_TYPE},
            }),
        ]);
    let model_document = serde_json::to_vec(&model).expect("model fixture serializes");
    let root = Root::new();
    let ctx = root.ctx();
    let packages =
        fsl_model_intake::package_input([model_document.as_slice()], ctx.bounds(), ctx.builder())
            .expect("model fixture admits");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = {package:?};\n\
         record Money {{ amount_minor: Integer; }}\n\
         record MoneyAlt {{ amount_minor: Integer; }}\n\
         tuple Pair(Integer, Integer);\n\
         union Shape {{ Empty, Circle(Integer), Rect(Integer, Integer) }}\n\
         function shape using v(): Shape pure {{ Shape::Empty }}\n\
         function occurredAt using v(e: M::OrderPlaced): Integer pure {{ e.occurred_at }}\n\
         function fromExpress using v(e: M::ExpressOrderPlaced): Integer pure {{ occurredAt(e) }}\n\
         function fromRush using v(e: M::RushOrderPlaced): Integer pure {{ occurredAt(e) }}\n",
        package = child_composite_fixture::PACKAGE,
    );
    let dependencies = crate::DependencyInput::default();
    let compiled = crate::compile_package(crate::CompileRequest::new(
        crate::CompileUnit {
            source: fsl_foundation::SourceIdentity::new("fixture", "identity"),
            package_name: "fixture".to_owned(),
            path: "identity.native",
            bytes: source.as_bytes(),
        },
        &packages,
        &dependencies,
        crate::StageLimits::default(),
        crate::ReplayLimits::default(),
    ))
    .expect("the identity source compiles");
    let package =
        fsl_package_read::internal::test_support::package_admission::admit_checked_package(
            compiled.package().bytes(),
            &packages,
            V2ReadLimits::fixture(),
        )
        .expect("the checked package admits");
    let root = crate::exec_fixture::Root::new();
    let exec = root.exec();
    let identities = fsl_package_read::source_read::identity_rows(
        compiled.emission(),
        &package,
        exec.bounds(),
        exec.storage().budget(),
    )
    .expect("identity rows");
    let equality = fsl_package_read::source_read::equality_witness(
        compiled.emission(),
        &package,
        exec.bounds(),
        exec.storage().budget(),
    )
    .expect("equality rows");
    Fixture {
        package,
        supply: AbstractModelJoinSupply {
            identities,
            equality,
        },
    }
}

fn equality_fixture() -> Fixture {
    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        record Money { amount_minor: Integer; }\n\
        record MoneyAlt { amount_minor: Integer; }\n\
        union Shape { Empty, Circle(Integer), Rect(Integer, Integer) }\n\
        function shape using v(): Shape pure { Shape::Empty }\n\
        dimension Length;\n\
        unit Meter: Length = rational(1, 1);\n\
        function same using v(a: Text[0, 8; nfc], b: Text[0, 8; nfc]): Boolean pure { a = b }\n";
    let (fixture, _) = source_fixture(SOURCE);
    assert_eq!(fixture.supply.equality.applications().len(), 1);
    fixture
}

fn source_fixture(source: &str) -> (Fixture, Vec<Vec<fsl_package_base::SourceObjectMemberFacts>>) {
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = crate::DependencyInput::default();
    let compiled = crate::compile_package(crate::CompileRequest::new(
        crate::CompileUnit {
            source: fsl_foundation::SourceIdentity::new("fixture", "equality"),
            package_name: "fixture".to_owned(),
            path: "equality.native",
            bytes: source.as_bytes(),
        },
        &packages,
        &dependencies,
        crate::StageLimits::default(),
        crate::ReplayLimits::default(),
    ))
    .expect("the source fixture compiles");
    let package =
        fsl_package_read::internal::test_support::package_admission::admit_checked_package(
            compiled.package().bytes(),
            &packages,
            V2ReadLimits::fixture(),
        )
        .expect("the compiled package admits");
    let root = crate::exec_fixture::Root::new();
    let exec = root.exec();
    let identities = fsl_package_read::source_read::identity_rows(
        compiled.emission(),
        &package,
        exec.bounds(),
        exec.storage().budget(),
    )
    .expect("identity rows");
    let equality = fsl_package_read::source_read::equality_witness(
        compiled.emission(),
        &package,
        exec.bounds(),
        exec.storage().budget(),
    )
    .expect("equality rows");
    let members = compiled.emission().source_object_member_facts().to_vec();
    (
        Fixture {
            package,
            supply: AbstractModelJoinSupply {
                identities,
                equality,
            },
        },
        members,
    )
}

fn gate(fixture: &Fixture, supply: &AbstractModelJoinSupply) -> bool {
    let mut budget = V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    bare_from_abstract_model_join_supply::<()>(&fixture.package, supply, &mut budget).is_ok()
}

fn identity_file(fixture: &Fixture) -> serde_json::Value {
    let root = Root::new();
    let ctx = root.ctx();
    let bytes = fixture
        .supply
        .identities
        .to_bytes(&fixture.package, ctx.bounds(), ctx.builder())
        .expect("fixture identity rows serialize");
    serde_json::from_slice(&bytes).expect("fixture identity rows are JSON")
}

fn read_identity_file(
    fixture: &Fixture,
    file: &serde_json::Value,
) -> Result<fsl_package_read::bare::ReadIdentityRows, fsl_package_read::bare::IdentityFileRefusal> {
    let bytes = serde_json::to_vec(file).expect("mutated identity rows serialize");
    let mut budget = V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    fsl_package_read::bare::ReadIdentityRows::read(&bytes, &fixture.package, &mut budget)
}

#[trace("FR-245-AC-16")]
#[test]
fn source_anchor_and_parallel_object_facts_are_required_before_model_intake() {
    let (fixture, members) = source_fixture(
        r#"language "ix:native" edition "1-draft";
        profile P = "filament.model.complete/v1";
        object Node {
            n: Int[0, 9];
            operation step() modifies self.n;
        }
        pre Step using P on Node::step { self.n < 9 }
    "#,
    );
    let rows = &fixture.supply.identities;
    let anchors = rows.source_operations().to_vec();
    let operations = rows.source_object_operations().to_vec();
    assert_eq!(anchors.len(), 1);
    assert_eq!(anchors[0].source_identity.as_ref(), "Node::step");
    let admits = |anchors, members, operations| {
        let identities = fsl_package_read::bare::ReadIdentityRows::of_rows_with_source_rows(
            &fixture.package,
            vec![],
            vec![],
            vec![],
            vec![],
            rows.source_objects().to_vec(),
            anchors,
            members,
            operations,
        );
        gate(
            &fixture,
            &AbstractModelJoinSupply {
                identities,
                equality: fixture.supply.equality.clone(),
            },
        )
    };
    assert!(admits(anchors.clone(), members.clone(), operations.clone()));
    assert!(!admits(vec![], members.clone(), operations.clone()));
    let check_members = |facts| assert!(!admits(anchors.clone(), facts, operations.clone()));
    let check_operations = |facts| assert!(!admits(anchors.clone(), members.clone(), facts));
    check_members(vec![]);
    check_operations(vec![]);
    check_members(vec![vec![]]);
    check_operations(vec![vec![]]);
    let mut extra = members.clone();
    extra.push(members[0].clone());
    check_members(extra);
    let mut extra = operations.clone();
    extra.push(operations[0].clone());
    check_operations(extra);
    let mut wrong = members.clone();
    wrong[0][0].admitted_name = "other".into();
    check_members(wrong);
    let mut wrong = members.clone();
    wrong[0][0].original_member_identity = "ix://source/fixture/Other/n".into();
    check_members(wrong);
    let mut wrong = members.clone();
    wrong[0][0].presence = filament_exact::Presence::Optional;
    check_members(wrong);
    let mut wrong = members.clone();
    wrong[0][0].value_type = Some(std::sync::Arc::new(filament_exact::ValueType::Boolean));
    check_members(wrong);
    let mut wrong = operations.clone();
    wrong[0][0].identity = "Node::other".into();
    check_operations(wrong);
    let mut wrong = operations.clone();
    wrong[0][0].query = true;
    check_operations(wrong.clone());
    // Changing both copies still contradicts the admitted modifying frame.
    let mut objects = rows.source_objects().to_vec();
    objects[0].operations[0].query = true;
    let identities = fsl_package_read::bare::ReadIdentityRows::of_rows_with_source_rows(
        &fixture.package,
        vec![],
        vec![],
        vec![],
        vec![],
        objects,
        anchors,
        members,
        wrong,
    );
    assert!(!gate(
        &fixture,
        &AbstractModelJoinSupply {
            identities,
            equality: fixture.supply.equality.clone(),
        }
    ));
}

/// An empty effect frame does not say whether the operation has a result.
#[trace("FR-245-AC-16")]
#[test]
fn an_empty_frame_does_not_authenticate_the_query_flag() {
    let (fixture, members) = source_fixture(
        r#"language "ix:native" edition "1-draft";
        profile P = "filament.model.complete/v1";
        object Node { n: Integer; operation inspect(): Integer; }
    "#,
    );
    let rows = &fixture.supply.identities;
    assert!(gate(&fixture, &fixture.supply));
    let mut objects = rows.source_objects().to_vec();
    let mut operations = rows.source_object_operations().to_vec();
    assert!(operations[0][0].query);
    objects[0].operations[0].query = false;
    operations[0][0].query = false;
    let identities = fsl_package_read::bare::ReadIdentityRows::of_rows_with_source_rows(
        &fixture.package,
        vec![],
        vec![],
        vec![],
        vec![],
        objects,
        rows.source_operations().to_vec(),
        members,
        operations,
    );
    assert!(gate(
        &fixture,
        &AbstractModelJoinSupply {
            identities,
            equality: fixture.supply.equality.clone(),
        }
    ));
}

#[trace("FR-245-AC-16")]
#[test]
fn inherited_fields_keep_their_declaring_objects_facts() {
    let (fixture, mut members) = source_fixture(
        r#"language "ix:native" edition "1-draft";
        profile P = "filament.model.complete/v1";
        object Parent { n: Integer; }
        object Child extends Parent { flag: Boolean; }
    "#,
    );
    let rows = &fixture.supply.identities;
    assert!(gate(&fixture, &fixture.supply));
    let child = rows
        .source_objects()
        .iter()
        .position(|row| row.source_identity.as_ref() == "Child")
        .unwrap();
    let inherited = members[child]
        .iter_mut()
        .find(|fact| fact.admitted_name.as_ref() == "n")
        .unwrap();
    inherited.original_member_identity = "ix://source/fixture/Child/n".into();
    let identities = fsl_package_read::bare::ReadIdentityRows::of_rows_with_source_rows(
        &fixture.package,
        vec![],
        vec![],
        vec![],
        vec![],
        rows.source_objects().to_vec(),
        rows.source_operations().to_vec(),
        members,
        rows.source_object_operations().to_vec(),
    );
    assert!(!gate(
        &fixture,
        &AbstractModelJoinSupply {
            identities,
            equality: fixture.supply.equality.clone(),
        }
    ));
}

#[trace("FR-245-AC-16")]
#[test]
fn extra_operation_facts_without_any_object_refuse() {
    let fixture = equality_fixture();
    let rows = &fixture.supply.identities;
    assert!(rows.source_objects().is_empty());
    assert!(gate(&fixture, &fixture.supply));
    let identities = fsl_package_read::bare::ReadIdentityRows::of_rows_with_source_rows(
        &fixture.package,
        vec![],
        vec![],
        rows.source_records().to_vec(),
        rows.source_unions().to_vec(),
        vec![],
        vec![],
        vec![],
        vec![vec![fsl_package_base::SourceObjectOperationFacts {
            identity: "Absent::step".into(),
            query: false,
        }]],
    );
    assert!(!gate(
        &fixture,
        &AbstractModelJoinSupply {
            identities,
            equality: fixture.supply.equality.clone(),
        }
    ));
}

// Retain every unrelated row. The smaller fixture has no model or
// tuple rows, so its complete inventory round-trips through of_rows.
#[trace("FR-245-AC-16")]
#[test]
fn missing_foreign_duplicate_and_contradictory_source_rows_refuse() {
    let fixture = equality_fixture();
    let rows = &fixture.supply.identities;
    let records = rows.source_records().to_vec();
    let unions = rows.source_unions().to_vec();
    let admits = |records, unions| {
        let identities = fsl_package_read::bare::ReadIdentityRows::of_rows(
            &fixture.package,
            vec![],
            vec![],
            records,
            unions,
        );
        gate(
            &fixture,
            &AbstractModelJoinSupply {
                identities,
                equality: fixture.supply.equality.clone(),
            },
        )
    };
    assert!(admits(records.clone(), unions.clone()));
    assert!(!admits(records[1..].to_vec(), unions.clone()));
    assert!(!admits(records.clone(), vec![]));
    let mut duplicate = unions.clone();
    duplicate.push(unions[0].clone());
    assert!(!admits(records.clone(), duplicate));

    let mut foreign = records.clone();
    foreign[0].structural_node = serde_json::from_value(json!({
        "package": "foreign", "path": ["Money"], "ordinal": 0
    }))
    .expect("foreign node id");
    assert!(!admits(foreign, unions.clone()));
    let mut duplicate = records.clone();
    duplicate.push(records[0].clone());
    assert!(!admits(duplicate, unions.clone()));
    let mut repeated_field = records.clone();
    repeated_field[0]
        .members
        .push(records[0].members[0].clone());
    assert!(!admits(repeated_field, unions.clone()));
    let mut conflicting = records.clone();
    conflicting[0].record_key = records[1].record_key.clone();
    assert!(!admits(conflicting, unions));
}

#[trace("FR-245-AC-16", "FR-531-AC-51")]
#[test]
fn missing_model_rows_or_source_tuple_refuse_before_model_intake() {
    let fixture = fixture();
    let file = identity_file(&fixture);
    assert!(gate(&fixture, &fixture.supply));
    use filament_contract_model::ExactTypeProjectionErrorCode::{
        IncompleteIdentityWitness, UnavailableIdentityWitness,
    };
    // A field still referring to a removed record fails the native join.
    // An omitted object leaves no dangling field and reaches our count check.
    for (member, expected) in [
        ("declarations", UnavailableIdentityWitness),
        ("model_tuples", IncompleteIdentityWitness),
        ("model_unions", IncompleteIdentityWitness),
    ] {
        let mut changed = file.clone();
        changed[member]
            .as_array_mut()
            .expect("row array")
            .pop()
            .expect("selected row");
        assert!(
            matches!(
                read_identity_file(&fixture, &changed),
                Err(fsl_package_read::bare::IdentityFileRefusal::Native(error)) if error.code == expected
            ),
            "missing {member}"
        );
    }
    for member in ["declarations", "fields", "source_tuples"] {
        let mut changed = file.clone();
        let rows = changed[member].as_array_mut().expect("row array");
        let index = if member == "declarations" {
            rows.iter()
                .position(|row| row["exact_identity"]["kind"] == "object")
                .expect("selected object")
        } else {
            0
        };
        rows.remove(index);
        let identities = read_identity_file(&fixture, &changed)
            .expect("remaining rows are individually well-formed");
        let supply = AbstractModelJoinSupply {
            identities,
            equality: fixture.supply.equality.clone(),
        };
        assert!(!gate(&fixture, &supply), "missing {member}");
    }
}

#[trace("FR-245-AC-16")]
#[test]
fn equality_requires_complete_applications_facts_occurrences_and_units() {
    let fixture = equality_fixture();
    let rows = &fixture.supply.equality;
    let applications = rows.applications().to_vec();
    let facts = rows.facts().to_vec();
    let units = rows.source_units().to_vec();
    let admits = |applications, facts, units| {
        let equality = fsl_package_read::equality_file::ReadEqualityRows::of_rows(
            &fixture.package,
            applications,
            facts,
            units,
        );
        gate(
            &fixture,
            &AbstractModelJoinSupply {
                identities: fixture.supply.identities.clone(),
                equality,
            },
        )
    };
    assert!(admits(applications.clone(), facts.clone(), units.clone()));
    assert!(!admits(vec![], facts.clone(), units.clone()));
    assert!(!admits(
        applications.clone(),
        facts[1..].to_vec(),
        units.clone()
    ));
    assert!(!admits(applications.clone(), facts.clone(), vec![]));
    let mut duplicate = applications.clone();
    duplicate.push(applications[0].clone());
    assert!(!admits(duplicate, facts.clone(), units.clone()));
    let mut duplicate = facts.clone();
    duplicate.push(facts[0].clone());
    assert!(!admits(applications.clone(), duplicate, units.clone()));
    let mut wrong_occurrence = applications.clone();
    wrong_occurrence[0].occurrence.ordinal += 1;
    assert!(!admits(wrong_occurrence, facts.clone(), units.clone()));
    let mut unrelated = facts[0].clone();
    unrelated.occurrence.ordinal += 1;
    let mut extra = facts;
    extra.push(unrelated);
    assert!(!admits(applications, extra, units));
}

#[trace("FR-531-AC-13", "FR-245-AC-16")]
#[test]
fn a_well_formed_alternate_source_record_key_changes_the_admitted_mapping() {
    let fixture = fixture();
    let selected_model_records = fixture
        .package
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| fixture.package.model_record_fields(&node.node_id).is_ok())
        .count();
    let selected_model_objects = fixture
        .package
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| fixture.package.model_object_fields(&node.node_id).is_ok())
        .count();
    assert_eq!(selected_model_records, 20);
    assert_eq!(selected_model_objects, 2);
    assert_eq!(
        fixture.supply.identities.declarations().len(),
        selected_model_records + selected_model_objects,
        "all selected model record and object declarations are carried"
    );
    assert!(
        gate(&fixture, &fixture.supply),
        "original source supply admits"
    );
    let mut declaration_file = identity_file(&fixture);
    let declarations = declaration_file["declarations"]
        .as_array_mut()
        .expect("identity declarations");
    let first_record = declarations
        .iter()
        .position(|row| row["exact_identity"]["kind"] == "record")
        .expect("fixture has a held model record declaration");
    let original_identity = declarations[first_record]["original_identity"]
        .as_str()
        .expect("declaration original identity")
        .to_owned();
    let alternate_identity = declarations
        .iter()
        .enumerate()
        .find(|(index, row)| {
            *index != first_record
                && row["original_identity"].as_str() != Some(original_identity.as_str())
        })
        .and_then(|(_, row)| row["original_identity"].as_str())
        .expect("fixture has another admitted declaration identity")
        .to_owned();
    declarations[first_record]["original_identity"] = alternate_identity.into();
    assert!(matches!(
        read_identity_file(&fixture, &declaration_file),
        Err(fsl_package_read::bare::IdentityFileRefusal::Native(ref refusal))
            if refusal.code == filament_contract_model::ExactTypeProjectionErrorCode::MismatchedIdentityWitness
    ));

    let mut record_file = identity_file(&fixture);
    let source_records = record_file["source_records"]
        .as_array_mut()
        .expect("identity source records");
    assert_eq!(
        source_records.len(),
        2,
        "fixture has two held source records"
    );
    let source_rows = fixture.supply.identities.source_records();
    let first_name = source_rows[0].qualified_declaration[0].clone();
    let second_name = source_rows[1].qualified_declaration[0].clone();
    let first_key = source_records[0]["record_key"].clone();
    let second_key = source_records[1]["record_key"].clone();
    let first_record_key = source_rows[0].record_key.clone();
    let second_record_key = source_rows[1].record_key.clone();
    source_records[0]["record_key"] = second_key;
    source_records[1]["record_key"] = first_key;
    let identities = read_identity_file(&fixture, &record_file)
        .expect("the package-native join accepts swapped held source-record keys");
    let supply = AbstractModelJoinSupply {
        identities,
        equality: fixture.supply.equality.clone(),
    };
    assert!(
        gate(&fixture, &supply),
        "all other join inventory is complete"
    );
    let mut budget = V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let bare = fsl_package_read::bare::BarePackage::new(&fixture.package)
        .with_supply(
            fsl_package_read::bare::BareSupply {
                identities: &supply.identities,
                equality: Some(&supply.equality),
            },
            &mut budget,
        )
        .expect("the swapped supply stays within the native join budget");
    let root = Root::new();
    let ctx = root.ctx();
    let world = bare
        .world(ctx.bounds(), ctx.builder())
        .expect("the accepted swapped join builds a model world");
    assert!(world.types().composites().any(|record| {
        record.name() == first_name.as_ref() && record.key() == second_record_key
    }));
    assert!(world.types().composites().any(|record| {
        record.name() == second_name.as_ref() && record.key() == first_record_key
    }));
}
