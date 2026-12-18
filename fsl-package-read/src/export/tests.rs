// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-797 to TC-800, TC-802, TC-803, TC-806 and TC-807: the S3 check of an
//! abstraction relation (FR-304, FR-305) and its per-item export (FR-307),
//! over relations built in the test from checked packages.

use filament_checked::model::operation::OperationKey;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_checked::model::capability::Capability;
use filament_exact::Identifier;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::Code;
use fsl_semantics::check::{
    AbstractionKey, AbstractionRefusal, AuthoredBinding, CheckedBinding, FrameBinding,
    MalformedEntry, ObjectBinding, PackageDeclarations, PopulationBinding, RustField,
    RustParameter, RustPath, RustReceiver,
};
use ix_trace_rs::trace;

use super::{
    export_bindings, export_invariant_operation_bindings, AdmittedEntryEvidence, BoundItem,
    ExportRefusal,
};
use crate::CheckedPackage;

mod backend_routes;

#[path = "../../../fsl-semantics/tests/support/abstraction.rs"]
mod fixture;

/// The unit's clauses: a function reading `ConfigVersion` fields, an
/// invariant over `ConfigVersion` (so over its population), a
/// postcondition of `attemptUpdate`, and an invariant reading `Base`'s
/// field through a `Sub` receiver.
const CLAUSES: &str = "\
function bump using v(c: M::ConfigVersion): Integer pure { deref(c).version + 1 }\n\
invariant Versioned using v on M::ConfigVersion at current { self.version >= 0 }\n\
post Updated using v on M::ConfigVersion::attemptUpdate { true }\n\
invariant ThroughSub using v on M::Sub at current { self.f >= 0 }\n";

/// The unit with `clauses` against the fixture package, checked and linked.
fn package(clauses: &str) -> CheckedPackage {
    package_with_model(clauses, &fixture::document())
}

fn package_with_model(clauses: &str, model: &serde_json::Value) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let document = serde_json::to_vec(model).expect("the fixture serializes");
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {:?};\n{clauses}",
        fixture::PACKAGE,
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:abstraction"),
        "program.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    assert_eq!(parsed.diagnostics(), []);
    let raw = parsed.source().reference().clone();
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = fsl_semantics::model::intake::admit_unit(
        &built.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("the package admits");
    let graph = PackageDeclarations::assemble(raw, "pkg".to_owned(), built, models, Vec::new())
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

fn declaration(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: fixture::PACKAGE.to_owned(),
        node: fixture::id(suffix),
    }
}

fn name(text: &str) -> Identifier {
    Identifier::new(text).expect("an identifier")
}

fn object(owner: &str, rust_type: &str, fields: &[(&str, &str)]) -> AuthoredBinding {
    AuthoredBinding::Object {
        key: declaration(owner),
        value: ObjectBinding {
            rust_type: RustPath::new(rust_type),
            fields: fields
                .iter()
                .map(|(field, rust)| (name(field), RustField::new(*rust)))
                .collect(),
        },
    }
}

fn population() -> AuthoredBinding {
    AuthoredBinding::Population {
        key: declaration("configs"),
        value: PopulationBinding {
            collection: RustPath::new("state::configs"),
        },
    }
}

fn frame(owner: &str, operation: &str, parameters: &[(&str, &str)]) -> AuthoredBinding {
    AuthoredBinding::Frame {
        key: OperationKey {
            declaring: declaration(owner),
            operation: name(operation),
        },
        value: FrameBinding {
            function: RustPath::new("update"),
            receiver: RustReceiver::SelfValue,
            parameters: parameters
                .iter()
                .map(|(parameter, rust)| (name(parameter), RustParameter::new(*rust)))
                .collect::<BTreeMap<_, _>>(),
        },
    }
}

fn attempt_update() -> AuthoredBinding {
    frame(
        "ConfigVersion",
        "attemptUpdate",
        &[("n", "count"), ("m", "limit")],
    )
}

fn config_object() -> AuthoredBinding {
    object(
        "ConfigVersion",
        "ConfigVersion",
        &[("version", "version"), ("note", "note")],
    )
}

fn refused(package: &CheckedPackage, bindings: &[AuthoredBinding]) -> Vec<AbstractionRefusal> {
    package
        .checker_record()
        .check_abstraction(bindings)
        .expect_err("the relation refuses")
}

fn sole(refusals: Vec<AbstractionRefusal>) -> AbstractionRefusal {
    let [refusal] = <[AbstractionRefusal; 1]>::try_from(refusals).expect("exactly one refusal");
    refusal
}

fn clause_item(package: &CheckedPackage, clause: &str) -> OccurrenceKey {
    let clause = package.checked().state_clause(clause).expect("the clause");
    OccurrenceKey::new(clause.identity().clone(), clause.claim().clone())
}

fn frame_item(package: &CheckedPackage) -> OccurrenceKey {
    let graph = package.checker_record();
    let selection = graph
        .resolve_operation(&name("M"), &name("ConfigVersion"), &name("attemptUpdate"))
        .expect("the operation resolves");
    let (_, frame) = graph
        .operation_frame(&selection)
        .expect("the unit has the frame");
    OccurrenceKey::new(frame.frame(), frame.frame_origin().clone())
}

fn function_item(package: &CheckedPackage) -> OccurrenceKey {
    let mut items = package
        .checker_record()
        .requirements()
        .iter()
        .filter(|(_, record)| record.requirements().kind() == Capability::ValueValidity)
        .map(|(key, _)| key.clone());
    let (Some(item), None) = (items.next(), items.next()) else {
        panic!("one value-validity record");
    };
    item
}

fn config_key() -> AbstractionKey {
    AbstractionKey::Object(declaration("ConfigVersion"))
}

fn population_key() -> AbstractionKey {
    AbstractionKey::Population(declaration("configs"))
}

fn operation_key() -> AbstractionKey {
    AbstractionKey::Frame(OperationKey {
        declaring: declaration("ConfigVersion"),
        operation: name("attemptUpdate"),
    })
}

#[test]
#[trace("TC-797", "FR-304-AC-1")]
fn a_relation_checks_into_one_binding_per_key() {
    let package = package(CLAUSES);
    let relation = package
        .checker_record()
        .check_abstraction(&[config_object(), population(), attempt_update()])
        .expect("the relation checks");
    assert_eq!(relation.len(), 3);
    let keys: Vec<&AbstractionKey> = relation.iter().map(|(key, _)| key).collect();
    assert_eq!(keys, [&config_key(), &population_key(), &operation_key()]);
    let Some(CheckedBinding::Object(bound)) = relation.get(&config_key()) else {
        panic!("the object type is bound");
    };
    assert_eq!(bound.rust_type, RustPath::new("ConfigVersion"));
    assert_eq!(bound.fields.len(), 2);
    assert!(matches!(
        relation.get(&population_key()),
        Some(CheckedBinding::Population(PopulationBinding { collection }))
            if collection == &RustPath::new("state::configs")
    ));
}

#[test]
#[trace("TC-797", "FR-304-AC-2")]
fn a_partial_relation_checks() {
    let package = package(CLAUSES);
    let relation = package
        .checker_record()
        .check_abstraction(&[config_object()])
        .expect("the partial relation checks");
    assert_eq!(relation.len(), 1);
    assert!(relation.get(&population_key()).is_none());
}

#[test]
#[trace("TC-798", "FR-304-AC-3")]
fn a_key_that_resolves_to_nothing_refuses_missing_name() {
    let package = package(CLAUSES);
    for binding in [
        object("Missing", "Missing", &[]),
        frame("ConfigVersion", "rename", &[]),
    ] {
        let refusal = sole(refused(&package, std::slice::from_ref(&binding)));
        assert_eq!(refusal.code(), Code::MissingDeclaration);
        assert_eq!(refusal.cause(), "missing-name");
        assert_eq!(
            refusal,
            AbstractionRefusal::MissingDeclaration {
                key: binding.key(),
                package: fixture::PACKAGE.to_owned(),
            }
        );
    }
}

#[test]
#[trace("TC-799", "FR-304-AC-4")]
fn two_bindings_for_one_key_refuse_conflicting_binding() {
    let package = package(CLAUSES);
    let equal = config_object();
    let different = object("ConfigVersion", "Other", &[]);
    for (first, second) in [
        (equal.clone(), equal.clone()),
        (equal.clone(), different.clone()),
    ] {
        let refusal = sole(refused(&package, &[first.clone(), second.clone()]));
        assert_eq!(refusal.code(), Code::InvalidModelBinding);
        assert_eq!(refusal.cause(), "conflicting-binding");
        assert_eq!(
            refusal,
            AbstractionRefusal::ConflictingBinding {
                key: config_key(),
                first: Box::new(first),
                second: Box::new(second),
            }
        );
    }
}

#[test]
#[trace("TC-800", "FR-304-AC-5")]
fn malformed_parameter_and_field_maps_refuse_malformed_declaration() {
    let package = package(CLAUSES);
    let cases = [
        (
            frame("ConfigVersion", "attemptUpdate", &[("n", "count")]),
            MalformedEntry::OmittedParameter(name("m")),
        ),
        (
            frame(
                "ConfigVersion",
                "attemptUpdate",
                &[("n", "count"), ("m", "limit"), ("z", "extra")],
            ),
            MalformedEntry::UnknownParameter(name("z")),
        ),
        (
            frame(
                "ConfigVersion",
                "attemptUpdate",
                &[("n", "same"), ("m", "same")],
            ),
            MalformedEntry::SharedRustParameter {
                first: name("m"),
                second: name("n"),
                rust: RustParameter::new("same"),
            },
        ),
        (
            object("ConfigVersion", "ConfigVersion", &[("missing", "x")]),
            MalformedEntry::UnknownField(name("missing")),
        ),
    ];
    for (binding, entry) in cases {
        let refusal = sole(refused(&package, std::slice::from_ref(&binding)));
        assert_eq!(refusal.code(), Code::InvalidModelBinding);
        assert_eq!(refusal.cause(), "malformed-declaration");
        assert_eq!(
            refusal,
            AbstractionRefusal::MalformedDeclaration {
                key: binding.key(),
                entry,
            }
        );
    }
    let inherited = object("Sub", "Sub", &[("f", "f")]);
    let relation = package
        .checker_record()
        .check_abstraction(&[inherited])
        .expect("a subtype binds a field its supertype declares");
    let Some(CheckedBinding::Object(bound)) =
        relation.get(&AbstractionKey::Object(declaration("Sub")))
    else {
        panic!("Sub is bound");
    };
    assert!(bound.fields.contains_key(&name("f")));
}

#[test]
#[trace("TC-802", "FR-305-AC-1", "FR-305-AC-2")]
fn a_frame_binding_relates_to_its_frame_and_anchor_without_a_clause() {
    let without = package(
        "invariant Versioned using v on M::ConfigVersion at current { true }\n\
         abstraction A using v {\n\
           operation M::ConfigVersion::attemptUpdate to \"store::Version::update\" receiver \"store\" (n to \"count\", m to \"limit\");\n\
         }\n",
    );
    let relation = without
        .checker_record()
        .check_abstraction(&[attempt_update()])
        .expect("a frame no clause names still checks");
    let Some(CheckedBinding::Frame(unnamed)) = relation.get(&operation_key()) else {
        panic!("the frame is bound");
    };
    let selection = without
        .checker_record()
        .resolve_operation(&name("M"), &name("ConfigVersion"), &name("attemptUpdate"))
        .expect("the operation resolves");
    let (_, checked) = without
        .checker_record()
        .operation_frame(&selection)
        .expect("the abstraction binding retains the operation frame");
    let nodes = unnamed
        .frame_nodes()
        .expect("the abstraction names the operation");
    assert_eq!(nodes.frame(), checked.frame());
    assert_eq!(nodes.anchor(), checked.anchor());

    let with = package(CLAUSES);
    let relation = with
        .checker_record()
        .check_abstraction(&[attempt_update()])
        .expect("the relation checks");
    let Some(CheckedBinding::Frame(named)) = relation.get(&operation_key()) else {
        panic!("the frame is bound");
    };
    let selection = with
        .checker_record()
        .resolve_operation(&name("M"), &name("ConfigVersion"), &name("attemptUpdate"))
        .expect("the operation resolves");
    let (_, checked) = with
        .checker_record()
        .operation_frame(&selection)
        .expect("the frame");
    let nodes = named.frame_nodes().expect("a clause names the operation");
    assert_eq!(nodes.frame(), checked.frame());
    assert_eq!(nodes.anchor(), checked.anchor());
}

#[test]
#[trace("FR-105-AC-8", "FR-305-AC-1", "FR-307-AC-7")]
fn invariant_export_includes_an_abstraction_bound_operation_without_a_clause() {
    let clauses = "invariant Versioned using v on M::Sub at current { self.f >= 0 }\n\
                   abstraction A using v {\n\
                     type M::Sub to \"store::Sub\";\n\
                     type M::Base to \"store::Base\" { f to \"f\"; };\n\
                     operation M::Base::op to \"store::Base::op\" receiver \"store\" ();\n\
                   }\n";
    let package = package(clauses);
    let source_context = package
        .checker_record()
        .checked()
        .object_nodes()
        .get(&declaration("Sub"))
        .expect("Sub has a checked model node");
    let context = fsl_package_base::wire_id::structural_id(source_context);
    let binding_location = Location::root(Origin::TypeDeclaration {
        name: "abstraction A frame binding 2".to_owned(),
    });
    let binding_region = package
        .checker_record()
        .region(&binding_location)
        .expect("the authored frame binding's source identity resolves");
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {:?};\n{clauses}",
        fixture::PACKAGE,
    );
    let binding_text = "operation M::Base::op to \"store::Base::op\" receiver \"store\" ();";
    let binding_start =
        unit.find(binding_text)
            .expect("the authored operation binding occurs in the source") as u64;
    assert_eq!(binding_region.source(), package.checker_record().source());
    assert_eq!(binding_region.start(), binding_start);
    assert_eq!(
        binding_region.end(),
        binding_start + binding_text.len() as u64
    );
    let emission = fsl_package_write::emit(
        &package,
        &fsl_package_write::EmitRequest::new(fsl_package_write::EmitLimits::new(1 << 20)),
    )
    .expect("the package emits");
    let domain_document = serde_json::to_vec(&fixture::document()).expect("the fixture serializes");
    let domain_identity = serde_json::from_slice::<serde_json::Value>(&domain_document)
        .expect("the fixture is JSON")["package"]["identity"]
        .as_str()
        .expect("the fixture declares its package identity")
        .to_owned();
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(domain_identity, domain_document)
        .expect("the selected model package is reader evidence");
    let checked_model = match filament_contract_model::CheckedPackageV2::read(
        emission.package().bytes(),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageV2ReadResult::Admitted(checked) => checked,
        failure => panic!("the emitted checked package admits: {failure:?}"),
    };
    let operations = checked_model
        .model_operations(&context, 65_536)
        .expect("the context operation census is complete");
    let item = clause_item(&package, "Versioned");
    let links = export_invariant_operation_bindings(&package, &item, &context, &operations)
        .expect("the bound operation exports");

    assert_eq!(links.len(), 1);
    assert_eq!(links[0].context, context);
    assert_eq!(links[0].bound.item, item);
    assert_eq!(
        links[0]
            .bound
            .bindings
            .iter()
            .filter(|(key, _)| matches!(key, AbstractionKey::Frame(_)))
            .count(),
        1
    );
    let Some((AbstractionKey::Frame(_), CheckedBinding::Frame(frame))) = links[0]
        .bound
        .bindings
        .iter()
        .find(|(key, _)| matches!(key, AbstractionKey::Frame(_)))
    else {
        panic!("the operation frame binding is exported");
    };
    let nodes = frame
        .frame_nodes()
        .expect("the abstraction retains operation frame nodes");
    assert_eq!(
        fsl_package_base::wire_id::structural_key(&links[0].operation_node)
            .expect("the returned operation node is structural"),
        nodes.frame()
    );
    let wire: serde_json::Value =
        serde_json::from_slice(emission.package().bytes()).expect("the emitted package is JSON");
    let source_entry = wire["source_map"]
        .as_array()
        .expect("the package has a source map")
        .iter()
        .find(|entry| {
            entry["role"] == "anchor"
                && entry["regions"].as_array().is_some_and(|regions| {
                    regions.iter().any(|region| {
                        region["start"] == binding_start
                            && region["end"] == binding_start + binding_text.len() as u64
                    })
                })
        })
        .expect("the abstraction-owned anchor maps to the authored frame binding");
    let frame_id = serde_json::to_value(fsl_package_base::wire_id::structural_id(&nodes.frame()))
        .expect("the checked frame has a wire identity");
    let emitted_frame = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("the package has checked nodes")
        .iter()
        .find(|node| node["node_id"] == frame_id)
        .expect("the checked operation frame is emitted");
    let frame_source = wire["source_map"]
        .as_array()
        .expect("the package has a source map")
        .iter()
        .find(|entry| entry["node_id"] == emitted_frame["node_id"] && entry["role"] == "generated")
        .expect("the operation frame has a generated source entry");
    let frame_region = &frame_source["regions"][0];
    assert_eq!(frame_region["start"], binding_start);
    assert_eq!(
        frame_region["end"],
        binding_start + binding_text.len() as u64
    );
    let source_region = &source_entry["regions"][0];
    assert_eq!(source_region["start"], binding_start);
    assert_eq!(
        source_region["end"],
        binding_start + binding_text.len() as u64
    );
}

#[test]
#[trace("FR-307-AC-7")]
fn invariant_operation_export_refuses_a_foreign_context_census() {
    let package = package(
        "invariant Versioned using v on M::Sub at current { self.f >= 0 }\n\
         abstraction A using v { type M::Sub to \"store::Sub\"; operation M::Base::op to \"store::Base::op\" receiver \"store\" (); }\n",
    );
    let source_context = package
        .checker_record()
        .checked()
        .object_nodes()
        .get(&declaration("Sub"))
        .expect("Sub has a checked model node");
    let context = fsl_package_base::wire_id::structural_id(source_context);
    let foreign_source_context = package
        .checker_record()
        .checked()
        .object_nodes()
        .get(&declaration("ConfigVersion"))
        .expect("ConfigVersion has a checked model node");
    let foreign_context = fsl_package_base::wire_id::structural_id(foreign_source_context);
    let emission = fsl_package_write::emit(
        &package,
        &fsl_package_write::EmitRequest::new(fsl_package_write::EmitLimits::new(1 << 20)),
    )
    .expect("the package emits");
    let domain_document = serde_json::to_vec(&fixture::document()).expect("the fixture serializes");
    let domain_identity = serde_json::from_slice::<serde_json::Value>(&domain_document)
        .expect("the fixture is JSON")["package"]["identity"]
        .as_str()
        .expect("the fixture declares its package identity")
        .to_owned();
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(domain_identity, domain_document)
        .expect("the selected model package is reader evidence");
    let checked_model = match filament_contract_model::CheckedPackageV2::read(
        emission.package().bytes(),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageV2ReadResult::Admitted(checked) => checked,
        failure => panic!("the emitted checked package admits: {failure:?}"),
    };
    let local_operations = checked_model
        .model_operations(&context, 65_536)
        .expect("the local context operation census is complete");
    let operations = checked_model
        .model_operations(&foreign_context, 65_536)
        .expect("the foreign context operation census is complete");
    let item = clause_item(&package, "Versioned");

    assert!(matches!(
        export_invariant_operation_bindings(&package, &item, &context, &local_operations),
        Err(ExportRefusal::Unbound { .. })
    ));
    assert!(matches!(
        export_invariant_operation_bindings(&package, &item, &context, &operations),
        Err(ExportRefusal::ForeignOperation { .. })
    ));
}

#[test]
#[trace("TC-803", "FR-305-AC-3")]
fn an_inherited_operations_frame_binds_only_at_its_declaring_type() {
    let package = package(CLAUSES);
    let at_sub = frame("Sub", "op", &[]);
    let refusal = sole(refused(&package, std::slice::from_ref(&at_sub)));
    assert_eq!(
        refusal,
        AbstractionRefusal::MissingDeclaration {
            key: at_sub.key(),
            package: fixture::PACKAGE.to_owned(),
        }
    );
    package
        .checker_record()
        .check_abstraction(&[frame("Base", "op", &[])])
        .expect("the declaring type binds the operation");
}

/// The package with `bindings` bound.
fn bound(bindings: &[AuthoredBinding]) -> CheckedPackage {
    let mut package = package(CLAUSES);
    package
        .bind_abstraction(bindings)
        .expect("the relation checks");
    package
}

fn unbound_keys(refusal: &ExportRefusal) -> Vec<(&AbstractionKey, &str)> {
    let ExportRefusal::Unbound { elements, .. } = refusal else {
        panic!("{refusal:?}: expected an unbound refusal");
    };
    elements
        .iter()
        .map(|element| (&element.key, element.package.as_str()))
        .collect()
}

#[test]
#[trace("TC-806", "FR-307-AC-1", "FR-307-AC-2", "FR-307-AC-3")]
fn the_export_refuses_each_item_with_an_unbound_element_and_returns_the_others() {
    let package = bound(&[config_object()]);
    let reads_fields = function_item(&package);
    let over_population = clause_item(&package, "Versioned");
    let results = export_bindings(&package, &[reads_fields.clone(), over_population.clone()]);
    let [Ok(first), Err(second)] = &results[..] else {
        panic!("{results:?}: expected one bound and one refused item");
    };
    assert_eq!(first.item, reads_fields);
    assert_eq!(first.bindings.len(), 1);
    assert_eq!(first.bindings[0].0, config_key());
    assert!(matches!(first.bindings[0].1, CheckedBinding::Object(_)));
    assert_eq!(second.code(), Code::MissingDeclaration);
    assert_eq!(
        unbound_keys(second),
        [(&population_key(), fixture::PACKAGE)]
    );

    let two = export_bindings(&package, &[clause_item(&package, "Updated")]);
    let [Err(refusal)] = &two[..] else {
        panic!("{two:?}: expected one refusal");
    };
    assert_eq!(
        unbound_keys(refusal),
        [
            (&population_key(), fixture::PACKAGE),
            (&operation_key(), fixture::PACKAGE)
        ],
        "unbound elements: {:?}",
        unbound_keys(refusal)
    );

    let unknown = OccurrenceKey::new(
        filament_exact::NodeKey::new(
            "pkg".to_owned(),
            vec![filament_exact::PathSegment::Text("unknown".to_owned())],
            0,
        )
        .expect("a fixture key is a valid structural identity"),
        package
            .checked()
            .state_clause("Versioned")
            .expect("the clause")
            .claim()
            .clone(),
    );
    let mixed = export_bindings(&package, &[reads_fields, over_population, unknown.clone()]);
    assert_eq!(mixed[..2], results[..]);
    assert_eq!(mixed[2], Err(ExportRefusal::UnknownItem { item: unknown }));
}

#[test]
#[trace("TC-807", "FR-307-AC-4")]
fn the_export_references_the_receivers_static_type() {
    let item = |package: &CheckedPackage| clause_item(package, "ThroughSub");
    let base_only = bound(&[object("Base", "Base", &[("f", "f")])]);
    let results = export_bindings(&base_only, &[item(&base_only)]);
    let [Err(refusal)] = &results[..] else {
        panic!("{results:?}: expected one refusal");
    };
    assert_eq!(
        unbound_keys(refusal),
        [(
            &AbstractionKey::Object(declaration("Sub")),
            fixture::PACKAGE
        )]
    );

    let with_sub = bound(&[object("Sub", "Sub", &[("f", "f")])]);
    let results = export_bindings(&with_sub, &[item(&with_sub)]);
    let [Ok(exported)] = &results[..] else {
        panic!("{results:?}: expected one bound item");
    };
    assert_eq!(
        exported
            .bindings
            .iter()
            .map(|(key, _)| key)
            .collect::<Vec<_>>(),
        [&AbstractionKey::Object(declaration("Sub"))]
    );
}

#[test]
#[trace("TC-807", "FR-307-AC-5")]
fn frame_and_postcondition_items_reference_the_operation_and_its_object_type() {
    let with = bound(&[population(), config_object(), attempt_update()]);
    let items = |package: &CheckedPackage| [frame_item(package), clause_item(package, "Updated")];
    for result in export_bindings(&with, &items(&with)) {
        let exported = result.expect("the frame is bound");
        assert!(exported
            .bindings
            .iter()
            .any(|(key, binding)| key == &operation_key()
                && matches!(binding, CheckedBinding::Frame(_))));
        assert!(exported
            .bindings
            .iter()
            .any(|(key, binding)| key == &config_key()
                && matches!(binding, CheckedBinding::Object(_))));
    }

    let without = bound(&[population(), attempt_update()]);
    for result in export_bindings(&without, &items(&without)) {
        let refusal = result.expect_err("the declaring object type is unbound");
        assert_eq!(unbound_keys(&refusal), [(&config_key(), fixture::PACKAGE)]);
    }
}

#[test]
#[trace("TC-798")]
fn a_key_naming_a_declaration_of_another_kind_refuses_malformed_declaration() {
    let package = package(CLAUSES);
    let field = AuthoredBinding::Object {
        key: declaration("ConfigVersion/version"),
        value: ObjectBinding {
            rust_type: RustPath::new("Version"),
            fields: BTreeMap::new(),
        },
    };
    let not_a_population = AuthoredBinding::Population {
        key: declaration("ConfigVersion"),
        value: PopulationBinding {
            collection: RustPath::new("state::configs"),
        },
    };
    for (binding, entry) in [
        (field, MalformedEntry::NotAnObjectType),
        (not_a_population, MalformedEntry::NotAPopulation),
    ] {
        assert_eq!(
            sole(refused(&package, std::slice::from_ref(&binding))),
            AbstractionRefusal::MalformedDeclaration {
                key: binding.key(),
                entry,
            }
        );
    }
}

/// FR-304-AC-9: a systems interface is no object type, so a binding of it, or
/// of an operation it declares, refuses `MalformedDeclaration`.
#[test]
#[trace("FR-304-AC-9", "TC-1087")]
fn a_systems_interface_bound_as_an_object_type_refuses_malformed_declaration() {
    let package = package(CLAUSES);
    let panel = object("Panel", "Panel", &[("level", "level")]);
    assert_eq!(
        sole(refused(&package, std::slice::from_ref(&panel))),
        AbstractionRefusal::MalformedDeclaration {
            key: panel.key(),
            entry: MalformedEntry::NotAnObjectType,
        }
    );
    let operation = frame("Panel", "adjust", &[]);
    assert_eq!(
        sole(refused(&package, std::slice::from_ref(&operation))),
        AbstractionRefusal::MalformedDeclaration {
            key: operation.key(),
            entry: MalformedEntry::NotAnObjectType,
        }
    );
}

#[test]
#[trace("TC-800")]
fn a_parameter_mapped_to_the_receivers_spelling_refuses_malformed_declaration() {
    let package = package(CLAUSES);
    let mut binding = frame(
        "ConfigVersion",
        "attemptUpdate",
        &[("n", "store"), ("m", "limit")],
    );
    let AuthoredBinding::Frame { value, .. } = &mut binding else {
        panic!("a frame binding");
    };
    value.receiver = RustReceiver::Parameter(RustParameter::new("store"));
    assert_eq!(
        sole(refused(&package, std::slice::from_ref(&binding))),
        AbstractionRefusal::MalformedDeclaration {
            key: binding.key(),
            entry: MalformedEntry::ReceiverParameter {
                parameter: name("n"),
                rust: RustParameter::new("store"),
            },
        }
    );
}

#[test]
#[trace("TC-806", "FR-307-AC-1")]
fn a_let_bound_read_references_the_same_object_types_as_the_inline_read() {
    let through_let = package(
        "function bump using v(c: M::ConfigVersion): Integer pure { let x = deref(c).version in x + 1 }\n",
    );
    let inline = package(CLAUSES);
    for package in [&through_let, &inline] {
        let results = export_bindings(package, &[function_item(package)]);
        let [Err(refusal)] = &results[..] else {
            panic!("{results:?}: ConfigVersion is unbound, so the item refuses");
        };
        assert_eq!(unbound_keys(refusal), [(&config_key(), fixture::PACKAGE)]);
    }
}

#[test]
#[trace("TC-1082", "FR-307-AC-6")]
fn with_nothing_bound_every_item_is_refused_and_the_export_succeeds() {
    let package = package(CLAUSES);
    let items = [function_item(&package), clause_item(&package, "Versioned")];
    let results = export_bindings(&package, &items);
    assert_eq!(results.len(), items.len());
    for (result, item) in results.iter().zip(&items) {
        let Err(refusal @ ExportRefusal::Unbound { item: refused, .. }) = result else {
            panic!("{result:?}: an unbound item must be refused");
        };
        assert_eq!(refused, item);
        assert_eq!(refusal.code(), Code::MissingDeclaration);
    }
    assert!(results.iter().all(Result::is_err));
}

#[test]
#[trace("TC-1082", "FR-307-AC-6")]
fn an_item_that_references_no_element_is_bound_with_no_bindings() {
    let package = package(
        "function addBoth using v(x: Int[0, 9], y: Int[0, 9]): Int[0, 18] pure { x + y }\n",
    );
    let mut items = package.checker_record().requirements().keys().cloned();
    let (Some(item), None) = (items.next(), items.next()) else {
        panic!("one requirement record");
    };
    let results = export_bindings(&package, std::slice::from_ref(&item));
    assert_eq!(
        results,
        [Ok(BoundItem {
            item,
            bindings: Vec::new(),
            value_views: Vec::new(),
        })]
    );
}

fn admit_entry_value_fixture(
    source: &CheckedPackage,
) -> Box<filament_contract_model::CheckedPackageV2> {
    emit_entry_value_fixture(source, &fixture::document()).1
}

fn emit_entry_value_fixture(
    source: &CheckedPackage,
    model: &serde_json::Value,
) -> (
    fsl_package_base::Emission,
    Box<filament_contract_model::CheckedPackageV2>,
) {
    use filament_contract_model::{
        CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2ReadResult,
    };

    let emitted = fsl_package_write::emit(
        source,
        &fsl_package_write::EmitRequest::new(fsl_package_write::EmitLimits::new(1 << 20)),
    )
    .expect("the checked fixture emits");
    let bytes = emitted.package().bytes();
    let domain = serde_json::to_vec(model).expect("the model serializes");
    let mut evidence = emitted.evidence().clone();
    evidence
        .insert_domain_package_document(fixture::PACKAGE.to_owned(), domain)
        .expect("the model is admission evidence");
    let CheckedPackageV2ReadResult::Admitted(package) =
        CheckedPackageV2::read(bytes, CheckedPackageReadLimits::bounded(), &evidence)
    else {
        panic!("the emitted fixture admits");
    };
    (emitted, package)
}

#[test]
#[trace("FSpec-FR-331-AC-95")]
fn admitted_entry_values_select_read_formals_and_keep_their_declarations() {
    use super::{admitted_entry_values, EntryValueDomain, EntryValueSlot};
    use filament_contract_model::NativeJoinBudget;
    use filament_exact::{Cancel, CancelCause, IntegerInterval};

    let source = package(
        "function incr using v(ignored: Int[0, 9], choose: Boolean, amount: Int[1, 7]): Integer pure { if choose then amount + 1 else amount }\n",
    );
    let item = function_item(&source);
    let admitted = admit_entry_value_fixture(&source);
    let mut budget = NativeJoinBudget::new(200_000, 200_000);
    let values = admitted_entry_values(
        &admitted,
        &item,
        AdmittedEntryEvidence::default(),
        &mut budget,
        &Cancel::new(),
    )
    .expect("the package reads the selected value-validity claim");
    let [guard, value] = values.values() else {
        panic!("the guard and application each contribute one formal");
    };
    assert!(matches!(
        guard.slot(),
        EntryValueSlot::Parameter { name, position: 1, anchor: None, .. } if name == "choose"
    ));
    assert_eq!(guard.domain(), &EntryValueDomain::Boolean);
    assert!(guard.read());
    assert!(
        matches!(value.slot(), EntryValueSlot::Parameter { name, position: 2, anchor: None, .. } if name == "amount")
    );
    assert_eq!(
        value.domain(),
        &EntryValueDomain::Integer {
            bounds: Some(IntegerInterval::new(1_i64.into(), 7_i64.into()).unwrap())
        }
    );
    assert!(value.read());
    assert!(value.members().is_empty());
    let declaration = value
        .declaration(&admitted)
        .expect("the formal has a declaration occurrence");
    assert_eq!(
        &*admitted
            .parameter_declaration(&declaration.node.node_id)
            .unwrap()
            .name,
        "amount"
    );
    assert!(values.preservation().is_empty());

    let mut no_work = NativeJoinBudget::new(0, 200_000);
    assert!(matches!(
        admitted_entry_values(
            &admitted,
            &item,
            AdmittedEntryEvidence::default(),
            &mut no_work,
            &Cancel::new()
        ),
        Err(super::ProofInputError::Stopped(
            filament_contract_model::CheckedTraversalBudgetError::Exhausted { .. }
        ))
    ));
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Deadline);
    assert!(matches!(
        admitted_entry_values(
            &admitted,
            &item,
            AdmittedEntryEvidence::default(),
            &mut budget,
            &cancelled
        ),
        Err(super::ProofInputError::Stopped(
            filament_contract_model::CheckedTraversalBudgetError::Cancelled {
                cause: CancelCause::Deadline,
                ..
            }
        ))
    ));

    let foreign = admit_entry_value_fixture(&package(
        "function incr using v(ignored: Int[0, 9], choose: Boolean, amount: Int[1, 7]): Integer pure { if choose then amount + 2 else amount }\n",
    ));
    assert!(matches!(
        admitted_entry_values(&foreign, &item, AdmittedEntryEvidence::default(), &mut budget, &Cancel::new()),
        Err(super::ProofInputError::ProjectionUnavailable(claim)) if claim == item
    ));
}

#[test]
#[trace("FR-307-AC-7", "FSpec-FR-331-AC-95")]
fn admitted_entry_values_keep_the_inherited_field_and_link_only_operation() {
    use super::{admitted_entry_values, EntryValueSlot};
    use filament_contract_model::{CheckedOccurrenceRole, NativeJoinBudget};

    let source = package(
        "invariant Versioned using v on M::Sub at current { self.f >= 0 }\n\
         abstraction A using v {\n\
           type M::Sub to \"store::Sub\";\n\
           type M::Base to \"store::Base\" { f to \"f\"; };\n\
           operation M::Base::op to \"store::Base::op\" receiver \"store\" ();\n\
         }\n",
    );
    let item = clause_item(&source, "Versioned");
    let admitted = admit_entry_value_fixture(&source);
    let mut budget = NativeJoinBudget::new(200_000, 200_000);
    let values = admitted_entry_values(
        &admitted,
        &item,
        AdmittedEntryEvidence::default(),
        &mut budget,
        &filament_exact::Cancel::new(),
    )
    .expect("the admitted package exports the preservation inputs");
    let [operation] = values.preservation() else {
        panic!("the checked census has one bound operation");
    };
    assert!(operation.parameters().is_empty());
    let field = values
        .values()
        .iter()
        .find(|value| matches!(value.slot(), EntryValueSlot::Field { name, .. } if name == "f"))
        .expect("the inherited field remains available");
    assert!(field.read());
    assert_eq!(field.occurrence().role, CheckedOccurrenceRole::Generated);
    assert_eq!(field.occurrence().ordinal, 0);
    let declaration = field
        .declaration(&admitted)
        .expect("the field has an admitted declaration");
    assert_eq!(declaration.node.node_id, operation.declaring.type_id);
    assert_ne!(declaration.node.node_id, operation.receiver.type_id);
    let operations = admitted
        .model_operations(&operation.receiver.type_id, 65_536)
        .expect("the receiver has a complete census");
    let source_links = export_invariant_operation_bindings(
        &source,
        &item,
        &operation.receiver.type_id,
        &operations,
    )
    .expect("source export binds the same operation");
    assert_eq!(source_links.len(), 1);
    assert_eq!(source_links[0].operation_node, operation.operation_node);
}

#[test]
#[trace("FSpec-FR-331-AC-95")]
fn admitted_entry_values_distinguish_pre_post_and_missing_frame_formals() {
    use super::{admitted_entry_values, EntryValueSlot, ProofInputError};
    use filament_contract_model::NativeJoinBudget;
    use filament_exact::Cancel;

    let source = package(
        "pre Ready using v on M::ConfigVersion::attemptUpdate { self.version >= n }\n\
         post Updated using v on M::ConfigVersion::attemptUpdate { true }\n",
    );
    let admitted = admit_entry_value_fixture(&source);
    let mut budget = NativeJoinBudget::new(200_000, 200_000);
    let cancel = Cancel::new();
    let mut read = |item| {
        admitted_entry_values(
            &admitted,
            item,
            AdmittedEntryEvidence::default(),
            &mut budget,
            &cancel,
        )
    };

    let pre_item = clause_item(&source, "Ready");
    let post_item = clause_item(&source, "Updated");
    let frame = frame_item(&source);
    let pre = read(&pre_item).expect("the selected precondition reads");
    let [field, parameter] = pre.values() else {
        panic!("a no-call check reads just its two operands");
    };
    assert!(matches!(field.slot(), EntryValueSlot::Field { name, .. } if name == "version"));
    assert!(
        matches!(parameter.slot(), EntryValueSlot::Parameter { name, position: 0, anchor: Some(_), .. } if name == "n")
    );
    assert!(parameter.read());
    assert!(parameter.declaration(&admitted).is_ok());

    let post = read(&post_item).expect("the selected postcondition reads");
    let parameters: Vec<_> = post
        .values()
        .iter()
        .filter_map(|value| match value.slot() {
            EntryValueSlot::Parameter { name, position, .. } => Some((name.as_str(), *position)),
            _ => None,
        })
        .collect();
    assert_eq!(parameters, [("n", 0), ("m", 1)]);
    assert!(post
        .values()
        .iter()
        .any(|value| matches!(value.slot(), EntryValueSlot::Field { name, .. } if name == "note")));

    let frame_id = fsl_package_base::wire_id::structural_id(frame.node());
    let anchor = admitted
        .requirement_items()
        .iter()
        .find_map(|row| match &row.record {
            Some(filament_contract_model::RequirementRecord::OperationContract(record))
                if admitted.structural_key(&row.claim) == Some(&frame_id) =>
            {
                record.operation.as_ref()
            }
            _ => None,
        })
        .expect("the checked frame names its anchor");
    assert!(matches!(read(&frame), Err(ProofInputError::MissingBody(actual)) if &actual == anchor));
}

#[test]
#[trace("FR-307-AC-7")]
fn admitted_entry_values_match_complete_source_census_and_unbound_refusal() {
    use super::{admitted_entry_values, ProofInputError};
    use filament_contract_model::NativeJoinBudget;
    use filament_exact::Cancel;
    use fsl_package_base::wire_id::structural_id;

    let model = fixture::lineage_document();
    let declarations = "invariant Versioned using v on M::Leaf at current { self.f >= 0 }\n\
        pre ForOp using v on M::Base::op { true }\n\
        pre ForStep using v on M::Leaf::step { true }\n";
    let links = "type M::Leaf to \"store::Leaf\";\n\
        type M::Base to \"store::Base\" { f to \"f\"; };\n\
        operation M::Base::op to \"store::Base::op\" receiver \"store\" ();\n";
    for extra in [
        Some("operation M::Leaf::step to \"store::Leaf::step\" receiver \"store\" ();"),
        Some(""),
        None,
    ] {
        let text = match extra {
            Some(binding) => format!("{declarations}abstraction A using v {{ {links} {binding} }}"),
            None => declarations.to_owned(),
        };
        let source = package_with_model(&text, &model);
        let (_, admitted) = emit_entry_value_fixture(&source, &model);
        let item = clause_item(&source, "Versioned");
        let context = structural_id(
            source
                .checked()
                .object_nodes()
                .get(&declaration("Leaf"))
                .expect("the selected receiver"),
        );
        let census = admitted
            .model_operations(&context, 65_536)
            .expect("the complete census");
        assert_eq!(
            census
                .operations()
                .iter()
                .map(|operation| operation.name())
                .collect::<Vec<_>>(),
            ["op", "step"]
        );
        let source_links = export_invariant_operation_bindings(&source, &item, &context, &census);
        let admitted_values = admitted_entry_values(
            &admitted,
            &item,
            AdmittedEntryEvidence::default(),
            &mut NativeJoinBudget::new(200_000, 200_000),
            &Cancel::new(),
        );
        match extra {
            Some(binding) if !binding.is_empty() => {
                let source_links = source_links.expect("source exports both members");
                let projection = admitted_values.expect("package exports both members");
                assert_eq!(
                    projection
                        .preservation()
                        .iter()
                        .map(|member| &member.operation_node)
                        .collect::<Vec<_>>(),
                    source_links
                        .iter()
                        .map(|link| &link.operation_node)
                        .collect::<Vec<_>>(),
                );
                assert!(source_links
                    .iter()
                    .all(|link| link.bound.item == item && link.context == context));
            }
            _ => {
                let expected = source_links.expect_err("source refuses the missing binding");
                assert!(
                    matches!(&expected, ExportRefusal::Unbound { item: claim, elements }
                    if claim == &item && elements.iter().any(|element| matches!(&element.key,
                        AbstractionKey::Frame(operation) if operation.operation.as_str() ==
                            if extra.is_some() { "step" } else { "op" })))
                );
                assert!(
                    matches!(admitted_values, Err(ProofInputError::Export(actual)) if actual == expected)
                );
            }
        }
    }
}

#[test]
#[trace("FSpec-FR-331-AC-95")]
fn admitted_entry_values_keep_nested_record_path_interval_and_formal_locus() {
    use super::{admitted_entry_values, EntryValueDomain, EntryValueSlot};
    use filament_contract_model::{CheckedOccurrenceRole, NativeJoinBudget};
    use filament_exact::{Cancel, IntegerInterval};

    let source = package(
        "record Inner { level: Int[1, 7]; spare: Int[0, 9]; }\n\
         record Outer { inner: Inner; }\n\
         function Nested using v(payload: Outer): Integer pure { payload.inner.level + 1 }\n",
    );
    let item = function_item(&source);
    let admitted = admit_entry_value_fixture(&source);
    let values = admitted_entry_values(
        &admitted,
        &item,
        AdmittedEntryEvidence::default(),
        &mut NativeJoinBudget::new(200_000, 200_000),
        &Cancel::new(),
    )
    .expect("the record-valued formal reads from the package");
    let [root, level, spare] = values.values() else {
        panic!("the root and two integer leaves must be retained");
    };
    assert_eq!(level.members(), ["inner", "level"]);
    assert_eq!(spare.members(), ["inner", "spare"]);
    assert_eq!(
        level.domain(),
        &EntryValueDomain::Integer {
            bounds: Some(IntegerInterval::new(1_i64.into(), 7_i64.into()).unwrap())
        }
    );
    assert!(!root.read() && level.read() && !spare.read());
    assert_eq!(level.slot(), root.slot());
    assert!(
        matches!(level.slot(), EntryValueSlot::Parameter { name, position: 0, anchor: None, .. } if name == "payload")
    );
    assert_eq!(level.occurrence(), root.occurrence());
    assert_eq!(level.occurrence().ordinal, 0);
    let declaration = level
        .declaration(&admitted)
        .expect("the member has its original formal's declaration");
    assert_eq!(declaration.source.role, CheckedOccurrenceRole::Expression);
    let [region] = declaration.source.regions.as_slice() else {
        panic!("one formal declaration region");
    };
    assert!(region.start < region.end);
    assert_eq!(
        admitted
            .parameter_declaration(&declaration.node.node_id)
            .unwrap()
            .name
            .as_ref(),
        "payload"
    );
}

#[test]
#[trace("FR-940-AC-28")]
fn admitted_entry_values_use_the_selected_source_operation_witness() {
    use super::{admitted_entry_values, EntryValueDomain, EntryValueSlot, ProofInputError};
    use filament_contract_model::{NativeJoinBudget, SelectedOperationMemberErrorCode};
    use filament_exact::{Cancel, IntegerInterval};

    let model = fixture::document();
    let source = package_with_model(
        "object Wallet { balance: Int[0, 9]; operation grow(time: Clock, amount: Int[0, 4]): Integer; }\n\
         pre Ready using v on Wallet::grow { self.balance >= amount }\n\
         post Updated using v on Wallet::grow { result >= amount }\n",
        &model,
    );
    let (emitted, admitted) = emit_entry_value_fixture(&source, &model);
    let mut witness_budget = NativeJoinBudget::new(200_000, 200_000);
    let identities = crate::source_read::identity_rows(&emitted, &admitted, &mut witness_budget)
        .expect("the emitted native source identities read");
    let selected = identities
        .selected_source_operations(&admitted, 65_536)
        .expect("source operation witness joins the admitted package");
    let selected_objects = identities
        .selected_source_objects(&admitted)
        .expect("source object signature witness joins the admitted package");
    let [wallet] = identities.source_objects() else {
        panic!("the identity rows have one source object");
    };
    let [grow] = wallet.operations.as_slice() else {
        panic!("the source object has one operation");
    };
    assert_eq!(grow.clock_parameters.len(), 1);
    assert_eq!(&*grow.clock_parameters[0], "time");
    let [clock, data] = grow.parameters.as_slice() else {
        panic!("the operation has a clock then a data parameter");
    };
    assert_eq!(clock.name.as_ref(), "time");
    assert!(clock.type_node.is_none());
    assert_eq!(
        clock.member_type.as_deref(),
        Some("ix://filament/native/Clock")
    );
    assert!(clock.collections.is_empty());
    assert_eq!(data.name.as_ref(), "amount");
    assert!(data.type_node.is_some());
    assert!(data.member_type.is_none());
    assert!(data.collections.is_empty());
    let pre = clause_item(&source, "Ready");
    let post = clause_item(&source, "Updated");
    let frame = source
        .checker_record()
        .requirements()
        .iter()
        .find_map(|(key, row)| {
            (row.requirements().kind() == Capability::OperationContract
                && key.origin().role().as_str() != "claim")
                .then_some(key)
        })
        .expect("the source check also records the operation frame");
    let cancel = Cancel::new();
    let mut frame_work = None;
    for item in [&pre, &post, frame] {
        let mut budget = NativeJoinBudget::new(200_000, 200_000);
        let projection = admitted_entry_values(
            &admitted,
            item,
            AdmittedEntryEvidence {
                identities: None,
                source_operations: Some(&selected),
                source_objects: Some(&selected_objects),
                source_census: None,
            },
            &mut budget,
            &cancel,
        )
        .expect("the source declaration reads from its admitted witness");
        let formals: Vec<_> = projection
            .values()
            .iter()
            .filter(|value| matches!(value.slot(), EntryValueSlot::Parameter { .. }))
            .collect();
        let parameter = if item == frame {
            let [clock, parameter] = formals.as_slice() else {
                panic!("the frame contains both the clock and data parameters");
            };
            assert!(
                matches!(clock.slot(), EntryValueSlot::Parameter { name, position: 0, anchor: Some(_), .. } if name == "time")
            );
            parameter
        } else {
            let [parameter] = formals.as_slice() else {
                panic!("the pre/post expression reads only its data parameter");
            };
            parameter
        };
        assert!(
            matches!(parameter.slot(), EntryValueSlot::Parameter { name, position: 1, anchor: Some(_), .. } if name == "amount"),
            "item={item:?}; actual slot={:?}",
            parameter.slot(),
        );
        assert_eq!(
            parameter.domain(),
            &EntryValueDomain::Integer {
                bounds: Some(IntegerInterval::new(0_i64.into(), 4_i64.into()).unwrap()),
            }
        );
        assert!(parameter.declaration(&admitted).is_ok());
        if item == frame {
            frame_work = Some(budget.consumed().work);
        }
    }
    let successful_work = frame_work.expect("the frame projection completed");
    assert_eq!(successful_work, 0, "replace with the fixed measured work");
    let mut denied_budget = NativeJoinBudget::new(successful_work - 1, 200_000);
    assert!(matches!(
        admitted_entry_values(
            &admitted,
            frame,
            AdmittedEntryEvidence {
                identities: None,
                source_operations: Some(&selected),
                source_objects: Some(&selected_objects),
                source_census: None,
            },
            &mut denied_budget,
            &cancel,
        ),
        Err(ProofInputError::Stopped(_)),
    ));
    assert_eq!(denied_budget.consumed().work, successful_work - 1);
    let denied = denied_budget
        .first_unpaid()
        .expect("the final work unit is denied");
    assert_eq!(
        denied.kind,
        filament_contract_model::NativeJoinChargeKind::Work
    );
    assert_eq!(denied.amount, 1);

    let (_, foreign) = emit_entry_value_fixture(&source, &model);
    let mut foreign_budget = NativeJoinBudget::new(200_000, 200_000);
    assert!(matches!(
        admitted_entry_values(&foreign, &pre, AdmittedEntryEvidence {
            identities: None,
            source_operations: Some(&selected),
            source_objects: Some(&selected_objects),
            source_census: None,
        }, &mut foreign_budget, &cancel),
        Err(ProofInputError::SourceOperation(error)) if error.code == SelectedOperationMemberErrorCode::ForeignPackage,
    ));
}
