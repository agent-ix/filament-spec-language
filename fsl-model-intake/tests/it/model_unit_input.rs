// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-710-AC-5 (TC-1943): a package input supplies a model unit in place of
//! a domain package document, and intake admits it as it admits the compiled
//! document.

use crate::bounded::{
    compile_model_unit, compile_model_unit_with_causes, link_dispatch, package_input,
    package_input_from_sources, read_records,
};
use crate::kernel::{self, admit_unit, assemble, built, read_domain_package};
use crate::{neutral_package_input, reward_evaluator, TEST_PACKAGE_NAME};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_semantics::check::{PackageDeclarations, SourceCheckedGraph};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::DomainPackage;
use fsl_semantics::model::intake::{admit, ModelPackageInput};
use ix_trace_rs::trace;

/// FR-710-AC-1's model unit.
const SHOP: &str = "language \"ix:native\" edition \"1-draft\";
domain \"example/shop\";
object Order identity (id) {
  id: Int[0, 999];
  total: Int[0, 100];
  operation pay(): Boolean modifies self.total {
    pre CanPay { self.total > 0 };
    post Paid { self.total = pre(self.total) - 1 };
  }
  invariant Nonnegative { self.total >= 0 };
}
population orders: Order;
";

#[test]
#[trace("FR-710-AC-14")]
fn local_model_unit_paths_preserve_labels_and_valid_ir_origins() {
    let parser = fsl_cst::ParserContext::new();
    let mut documents = std::collections::BTreeMap::new();
    for (path, wire_path) in [
        ("shop.fsl", "shop.fsl"),
        ("models/shop.fsl", "models/shop.fsl"),
        ("sub/../models/shop.fsl", "models/shop.fsl"),
        ("models/./shop.fsl", "models/shop.fsl"),
        ("models\\shop.fsl", "models/shop.fsl"),
        ("other/shop.fsl", "other/shop.fsl"),
        ("models/../shop.fsl", "shop.fsl"),
        ("../x.fsl", "x.fsl"),
        ("../models/x.fsl", "x.fsl"),
        ("/models/shop.fsl", "shop.fsl"),
        ("/models/../shop.fsl", "shop.fsl"),
        ("models/../..", "model-unit.fsl"),
    ] {
        let source = fsl_foundation::Source::read_typed(
            fsl_foundation::SourceIdentity::new("agent-ix", "test:local-model"),
            path,
            SHOP.as_bytes(),
            fsl_cst::SyntaxLimits::default().source_bytes,
        )
        .unwrap_or_else(|_| panic!("source metadata is valid for {path:?}"));
        let parsed =
            fsl_forms::cst::parse_source(&parser, source.clone(), fsl_cst::SyntaxLimits::default())
                .unwrap();
        let compiled = compile_model_unit(&parsed, ModelNormalizationLimits::default()).unwrap();
        let document: serde_json::Value = serde_json::from_slice(compiled.bytes()).unwrap();
        assert_origin_sources(&document, "ix://agent-ix/test:local-model");
        let mut pending = vec![&document];
        let mut paths = 0;
        while let Some(value) = pending.pop() {
            match value {
                serde_json::Value::Object(members) => {
                    for (name, value) in members {
                        if name == "path" {
                            assert_eq!(value, wire_path, "{path}: {document}");
                            paths += 1;
                        }
                        pending.push(value);
                    }
                }
                serde_json::Value::Array(values) => pending.extend(values),
                _ => {}
            }
        }
        assert!(
            paths > 10,
            "origins, constraints and clause spans are all covered: {document}"
        );
        let packages = package_input_from_sources([("example/shop", &source)]).unwrap();
        assert_eq!(packages.get("example/shop").unwrap().tree(), &document);
        assert_eq!(source.path(), path);
        assert_eq!(parsed.source().path(), path);
        assert_eq!(source.identity().authority, "agent-ix");
        assert_eq!(source.identity().identity, "test:local-model");
        documents.insert(path, (compiled.bytes().to_vec(), document));
    }
    for alias in [
        "sub/../models/shop.fsl",
        "models/./shop.fsl",
        "models\\shop.fsl",
    ] {
        assert_eq!(
            documents["models/shop.fsl"].0, documents[alias].0,
            "{alias}"
        );
    }
    assert_ne!(
        documents["models/shop.fsl"].0,
        documents["other/shop.fsl"].0
    );
    let mut model = documents["models/shop.fsl"].1.clone();
    let mut other = documents["other/shop.fsl"].1.clone();
    for document in [&mut model, &mut other] {
        let mut pending = vec![document];
        while let Some(value) = pending.pop() {
            match value {
                serde_json::Value::Object(members) => {
                    for (name, value) in members {
                        if name == "path" {
                            *value = serde_json::json!("same-origin-path");
                        } else {
                            pending.push(value);
                        }
                    }
                }
                serde_json::Value::Array(values) => pending.extend(values),
                _ => {}
            }
        }
    }
    assert_eq!(
        model, other,
        "only the origin and source-span paths may differ"
    );
}

/// A unit selecting `identity` as `M`, with one invariant over `M::Order`.
fn unit(identity: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile P = \"filament.model.complete/v1\";\n\
         model M = \"{identity}\";\n\
         invariant I using P on M::Order at current {{ self.total >= 0 }}\n"
    )
}

fn assert_origin_sources(value: &serde_json::Value, source_identity: &str) {
    match value {
        serde_json::Value::Object(members) => {
            for (key, value) in members {
                if key == "origin" {
                    assert_eq!(
                        value["source"]["sourceIdentity"], source_identity,
                        "{value}"
                    );
                }
                assert_origin_sources(value, source_identity);
            }
        }
        serde_json::Value::Array(values) => {
            for value in values {
                assert_origin_sources(value, source_identity);
            }
        }
        _ => {}
    }
}

/// The unit's selections admitted against an input holding the model unit.
fn selected_unit_declarations(
    identity: &str,
    packages: &ModelPackageInput,
) -> Result<PackageDeclarations, String> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = unit(identity);
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "model-unit-input"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        packages,
        ModelNormalizationLimits::default(),
    )
    .map_err(|refusal| format!("{refusal:?}"))?;
    assemble(
        parsed.source().reference().clone(),
        TEST_PACKAGE_NAME.to_owned(),
        built,
        models,
        Vec::new(),
    )
    .map_err(|refusal| format!("{refusal:?}"))
}

#[trace("FR-710-AC-5", "TC-1943")]
#[test]
fn a_supplied_model_unit_is_admitted_as_its_compiled_document() {
    let source = fsl_cst::diagnostic::read_source(
        fsl_foundation::SourceIdentity::new("agent-ix", "test:shop-model"),
        "shop.fsl",
        SHOP.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .expect("the model source metadata is admitted");
    let source_packages = package_input_from_sources([("example/shop", &source)])
        .expect("the model unit compiles to a source-derived package");
    let compiled_document =
        serde_json::to_vec(source_packages.get("example/shop").unwrap().tree()).unwrap();
    let document_packages = package_input([compiled_document.as_slice()])
        .expect("the compiled document becomes package input");
    let checked_source = checked_domain_package("example/shop", &source_packages);
    let checked_document = checked_domain_package("example/shop", &document_packages);
    assert_eq!(checked_source, checked_document);
    let mut declarations = selected_unit_declarations("example/shop", &source_packages)
        .expect("the model unit is admitted");
    link_dispatch(&mut declarations, ModelNormalizationLimits::default()).expect("dispatch links");
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the invariant over M::Order checks");
}

fn checked_domain_package(identity: &str, packages: &ModelPackageInput) -> DomainPackage {
    let (selection, document) = admit(identity, packages, fsl_foundation::IntakeLimits::default())
        .expect("package document is admitted under its declared identity");
    read_domain_package(selection, &document).expect("admitted document reads as checked records")
}

#[trace("FR-710-AC-5", "TC-1943")]
#[test]
fn a_model_unit_for_another_identity_is_refused_wrong_model_selection() {
    let source = fsl_cst::diagnostic::read_source(
        fsl_foundation::SourceIdentity::new("agent-ix", "test:shop-model"),
        "shop.fsl",
        SHOP.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .expect("the model source metadata is admitted");
    let packages = package_input_from_sources([("example/other", &source)])
        .expect("the model is compiled under the caller's selected identity");
    let refusal =
        selected_unit_declarations("example/other", &packages).expect_err("the identities differ");
    assert!(refusal.contains("WrongModelSelection"), "{refusal}");
}

/// A hierarchical package identity keeps every path segment in the emitted
/// package and construct module identities, while malformed segments still
/// refuse at the authored domain string.
#[trace("FR-710-AC-17", "FR-710-AC-25", "TC-1942")]
#[test]
fn a_hierarchical_domain_identity_is_compiled_without_truncation() {
    let parser = fsl_cst::ParserContext::new();
    let domain = "example/qsl-5114/hanoi";
    let source = format!(
        "language \"ix:native\" edition \"1-draft\"; domain \"{domain}\"; \
         object Hanoi {{ disk: Integer; }} population towers: Hanoi;"
    );
    let parsed = fsl_forms::cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:qsl-5114-hanoi"),
        "hanoi.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("hierarchical model unit source parses");
    let compiled = compile_model_unit(&parsed, ModelNormalizationLimits::default())
        .expect("hierarchical model unit compiles");
    let repeated = compile_model_unit(&parsed, ModelNormalizationLimits::default())
        .expect("hierarchical model unit compiles deterministically");
    assert_eq!(compiled.identity(), domain);
    assert_eq!(compiled.bytes(), repeated.bytes());

    let document: serde_json::Value =
        serde_json::from_slice(compiled.bytes()).expect("compiled document is JSON");
    assert_eq!(document["package"]["identity"], domain);
    let expected_module = domain;
    for construct in document["constructs"].as_array().unwrap() {
        assert_eq!(construct["kind"]["module"], expected_module);
    }
    assert_eq!(
        document["types"][0]["identity"],
        format!("ix://{domain}/Hanoi")
    );
    assert_eq!(
        document["populations"][0]["identity"],
        format!("ix://{domain}/towers")
    );

    for malformed in [
        "example//hanoi",
        "Example/qsl-5114/hanoi",
        "example/qsl-5114/hanoi/",
        "shop",
    ] {
        let malformed_source = format!(
            "language \"ix:native\" edition \"1-draft\"; domain \"{malformed}\"; \
             object Hanoi {{ disk: Integer; }} population towers: Hanoi;"
        );
        let malformed_parsed = fsl_forms::cst::parse(
            &parser,
            fsl_foundation::SourceIdentity::new("agent-ix", "test:malformed-domain"),
            "malformed.fsl",
            malformed_source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("malformed identity source parses");
        let diagnostics =
            compile_model_unit_with_causes(&malformed_parsed, ModelNormalizationLimits::default())
                .expect_err("malformed identity refuses");
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("one domain identity refusal expected");
        };
        assert_eq!(
            diagnostic.code,
            fsl_forms::cst::CompleteCode::InvalidModelBinding
        );
        assert_eq!(diagnostic.cause().as_str(), "malformed-declaration");
        let span = diagnostic.byte_span().expect("domain string is located");
        assert_eq!(
            &malformed_source[span.start..span.end],
            format!("\"{malformed}\"")
        );
    }
}

#[trace("FR-710-AC-6", "TC-2998")]
#[trace("FR-710-AC-1", "TC-1942")]
#[trace("FSpec-FR-154-AC-54")]
#[test]
fn compile_model_unit_returns_its_identity_and_stable_document_bytes() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = fsl_cst::diagnostic::read_source(
        fsl_foundation::SourceIdentity::new("agent-ix", "test:shop-model"),
        "shop.fsl",
        SHOP.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .expect("source metadata admitted");
    let parsed = fsl_forms::cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:shop-model"),
        "shop.fsl",
        SHOP.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source metadata admitted");
    let compiled = compile_model_unit(&parsed, ModelNormalizationLimits::default())
        .expect("the model unit compiles");
    let repeated = compile_model_unit(&parsed, ModelNormalizationLimits::default())
        .expect("the same model unit compiles again");
    assert_eq!(compiled.identity(), "example/shop");
    assert_eq!(compiled.bytes(), repeated.bytes());
    let document: serde_json::Value =
        serde_json::from_slice(compiled.bytes()).expect("compiled document is JSON");
    assert_eq!(document["contractVersion"], "2.0.0");
    assert_eq!(document["package"]["identity"], "example/shop");
    let types = document["types"].as_array().unwrap();
    assert_eq!(types.len(), 3);
    let order = types
        .iter()
        .find(|node| node["identity"] == "ix://example/shop/Order")
        .unwrap();
    assert_eq!(
        order["fields"][0]["origin"]["source"]["sourceIdentity"],
        "ix://agent-ix/test:shop-model"
    );
    for (index, alias, upper, line, column, end_column) in [
        (0, "OrderId", "999", 4, 7, 18),
        (1, "OrderTotal", "100", 5, 10, 21),
    ] {
        let identity = format!("ix://example/shop/{alias}");
        assert_eq!(order["fields"][index]["typeRef"], identity);
        let scalar = types
            .iter()
            .find(|node| node["identity"] == identity)
            .unwrap();
        assert_eq!(scalar["kind"]["name"], "value_type");
        assert_eq!(scalar["scalar"], "integer");
        let origin = serde_json::json!({"source": {
            "sourceIdentity": "ix://agent-ix/test:shop-model", "path": "shop.fsl",
            "startLine": line, "startColumn": column, "endLine": line, "endColumn": end_column,
        }});
        assert_eq!(scalar["origin"], origin);
        let constraints = scalar["constraints"].as_array().unwrap();
        assert_eq!(constraints.len(), 2);
        for (constraint, keyword, bound) in [
            (&constraints[0], "min", "0"),
            (&constraints[1], "max", upper),
        ] {
            assert_eq!(
                constraint["identity"],
                format!("ix://example/shop/constraint/{alias}/{keyword}")
            );
            assert_eq!(constraint["keyword"], keyword);
            assert_eq!(constraint["operands"]["value"], bound);
            assert_eq!(constraint["origin"], origin);
        }
    }
    assert_eq!(order["fields"].as_array().unwrap().len(), 2);
    for (index, name) in ["id", "total"].into_iter().enumerate() {
        let field = &order["fields"][index];
        assert_eq!(field["identity"], format!("ix://example/shop/Order/{name}"));
        assert_eq!(field["multiplicity"]["lower"], 1);
        assert_eq!(field["multiplicity"]["upper"], 1);
        assert!(field["origin"].is_object());
    }
    assert_eq!(order["operations"].as_array().unwrap().len(), 1);
    let operation = &order["operations"][0];
    assert_eq!(operation["identity"], "ix://example/shop/Order/pay");
    assert_eq!(
        operation["returns"]["typeRef"],
        "ix://filament/native/Boolean"
    );
    assert_eq!(
        operation["frame"]["modifies_receiver"][0],
        "ix://example/shop/Order/total"
    );
    assert_eq!(operation["pre"], serde_json::json!(["CanPay"]));
    assert_eq!(operation["post"], serde_json::json!(["Paid"]));
    assert!(operation["origin"].is_object());
    assert_eq!(order["clauses"].as_array().unwrap().len(), 3);
    let clauses = order["clauses"].as_array().unwrap();
    let clause = |name: &str| {
        clauses
            .iter()
            .find(|clause| clause["clauseId"] == name)
            .unwrap_or_else(|| panic!("missing {name} clause"))
    };
    assert_eq!(clause("CanPay")["language"], "filament");
    assert_eq!(clause("CanPay")["text"], "self.total > 0");
    assert_eq!(clause("Paid")["language"], "filament");
    assert_eq!(clause("Paid")["text"], "self.total = pre(self.total) - 1");
    assert_eq!(clause("Nonnegative")["text"], "self.total >= 0");
    assert_eq!(clause("Nonnegative")["language"], "filament");
    let populations = document["populations"].as_array().unwrap();
    assert_eq!(populations.len(), 1);
    assert_eq!(populations[0]["identity"], "ix://example/shop/orders");
    assert_eq!(populations[0]["extent"], "closed");
    let constructs = document["constructs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|construct| {
            (
                construct["kind"]["name"].as_str().unwrap(),
                construct["construct"]["meaning"].as_str().unwrap(),
            )
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(
        constructs,
        std::collections::BTreeSet::from([
            ("object_type", "filament.meaning.model.object-type/v1"),
            ("value_type", "filament.meaning.model.value-type/v1"),
            ("population", "filament.meaning.model.population/v1"),
        ])
    );
    let admitted = package_input([SHOP.as_bytes()]).expect("model unit compiles to package input");
    let source_packages = package_input_from_sources([("example/shop", &source)])
        .expect("source-labelled model compiles");
    let mut declarations = selected_unit_declarations("example/shop", &source_packages)
        .expect("the source-supplied AC-1 model with its invariant is admitted");
    link_dispatch(&mut declarations, ModelNormalizationLimits::default()).expect("dispatch links");
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the invariant over the source-supplied model checks");
    let admitted_document: serde_json::Value =
        serde_json::from_value(admitted.get("example/shop").unwrap().tree().clone())
            .expect("admitted document is JSON");
    assert_eq!(
        admitted_document["types"]
            .as_array()
            .unwrap()
            .iter()
            .find(|node| node["identity"] == "ix://example/shop/Order")
            .unwrap()["operations"][0]["name"],
        "pay"
    );
}

#[trace("FR-710-AC-6", "TC-2998")]
#[trace("FR-710-AC-1", "TC-1942")]
#[test]
fn package_input_from_sources_keeps_source_labels_and_compiled_document_conflicts() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = fsl_cst::diagnostic::read_source(
        fsl_foundation::SourceIdentity::new("agent-ix", "test:shop-model"),
        "shop.fsl",
        SHOP.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .expect("source metadata admitted");
    let packages =
        package_input_from_sources([("example/shop", &source)]).expect("source compiles to input");
    let document: serde_json::Value =
        serde_json::from_value(packages.get("example/shop").unwrap().tree().clone())
            .expect("compiled document is JSON");
    assert_origin_sources(&document, "ix://agent-ix/test:shop-model");
    let selected = unit("example/shop");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "model-unit-source-intake"),
        "unit.native",
        selected.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the model-selection unit parses");
    let built = fsl_forms::build_unit(&parsed).expect("the model-selection unit builds");
    admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("source-compiled package input is admitted under its selected identity");
    let compiled = package_input([SHOP.as_bytes()]).expect("anonymous model unit compiles");
    let compiled_bytes = serde_json::to_vec(compiled.get("example/shop").unwrap().tree()).unwrap();
    let conflict = package_input([SHOP.as_bytes(), compiled_bytes.as_slice()])
        .expect_err("a model unit and its compiled document share one identity");
    assert!(
        format!("{conflict:?}").contains("ConflictingPackage"),
        "{conflict:?}"
    );
}

#[trace("FR-710-AC-2", "TC-1942")]
#[test]
fn a_model_unit_compiles_its_relationship_and_population() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = r#"language "ix:native" edition "1-draft";
domain "example/graph";
object Node { rank: Int[0, 9]; relationship next: Node [0, 1]; }
population nodes: Node;
"#;
    let parsed = fsl_forms::cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "graph-model"),
        "graph.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source metadata admitted");
    let compiled = compile_model_unit(&parsed, ModelNormalizationLimits::default())
        .expect("the relationship model compiles");
    let document: serde_json::Value =
        serde_json::from_slice(compiled.bytes()).expect("compiled document is JSON");
    let node = document["types"]
        .as_array()
        .unwrap()
        .iter()
        .find(|node| node["identity"] == "ix://example/graph/Node")
        .unwrap();
    assert_eq!(
        node["relationships"][0]["identity"],
        "ix://example/graph/relationship/Node-next-Node"
    );
    assert_eq!(
        node["relationships"][0]["targetEnd"]["multiplicity"]["lower"],
        0
    );
    let relationship = &node["relationships"][0];
    assert_eq!(relationship["sourceEnd"]["role"], "next");
    assert!(relationship["targetEnd"].get("role").is_none());
    assert_eq!(relationship["sourceEnd"]["multiplicity"]["lower"], 0);
    assert!(relationship["sourceEnd"]["multiplicity"]
        .get("upper")
        .is_none());
    assert_eq!(document["populations"][0]["extent"], "closed");
    let packages = package_input([source.as_bytes()]).expect("model unit becomes package input");
    let (_, admitted) = admit(
        "example/graph",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the compiled relationship document");
    read_records("example/graph", &admitted).expect("the relationship records are read");
}

#[trace("FR-710-AC-2", "TC-1942")]
#[test]
fn a_relationship_inverse_names_and_bounds_the_source_end() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/graph";
object Node { relationship next: Node [0, 1] inverse prev [0, 2]; }
population nodes: Node;
"#;
    let packages = package_input([source.as_bytes()]).expect("model unit becomes package input");
    let document: serde_json::Value =
        serde_json::from_value(packages.get("example/graph").unwrap().tree().clone())
            .expect("compiled document is JSON");
    let relationship = &document["types"][0]["relationships"][0];
    assert_eq!(relationship["sourceEnd"]["role"], "next");
    assert_eq!(relationship["targetEnd"]["role"], "prev");
    assert_eq!(relationship["targetEnd"]["multiplicity"]["upper"], 1);
    assert_eq!(relationship["sourceEnd"]["multiplicity"]["lower"], 0);
    assert_eq!(relationship["sourceEnd"]["multiplicity"]["upper"], 2);
    admit(
        "example/graph",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the inverse end");
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_names_every_native_type() {
    let natives = [
        "Boolean",
        "Integer",
        "Timestamp",
        "UUID",
        "String",
        "Bytes",
        "Duration",
        "JsonObject",
        "Decimal[0, 2; 10, 2; exact]",
    ];
    let fields = natives
        .iter()
        .enumerate()
        .map(|(position, native)| format!("  f{position}: {native};\n"))
        .collect::<String>();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\ndomain \"example/natives\";\nobject Holder {{\n{fields}}}\n"
    );
    let packages = neutral_package_input("example/natives", source.as_bytes());
    let document: serde_json::Value =
        serde_json::from_value(packages.get("example/natives").unwrap().tree().clone())
            .expect("compiled document is JSON");
    for (position, native) in natives.iter().enumerate() {
        let name = native.split('[').next().unwrap();
        assert_eq!(
            document["types"][0]["fields"][position]["typeRef"],
            format!("ix://filament/native/{name}")
        );
    }
    admit(
        "example/natives",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the native types");
}

#[trace("FR-710-AC-4", "TC-1943")]
#[test]
fn a_model_unit_with_an_unresolved_relationship_target_refuses_at_the_name() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = r#"language "ix:native" edition "1-draft";
domain "example/graph";
object Node { relationship next: Ghost [0, 1]; }
"#;
    let parsed = fsl_forms::cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "ghost-model"),
        "ghost.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source metadata admitted");
    let diagnostics = compile_model_unit_with_causes(&parsed, ModelNormalizationLimits::default())
        .expect_err("an undeclared relationship target is refused");
    let [diagnostic] = diagnostics.as_slice() else {
        panic!("one located refusal: {diagnostics:?}");
    };
    assert_eq!(
        diagnostic.code,
        fsl_forms::cst::CompleteCode::MissingDeclaration
    );
    assert_eq!(diagnostic.cause().as_str(), "missing-name");
    let span = diagnostic.byte_span().expect("located refusal");
    assert_eq!(span.start, source.find("Ghost").expect("target name"));
    assert_eq!(span.end, span.start + "Ghost".len());
}

#[trace("FR-710-AC-4", "TC-1943")]
#[test]
fn duplicate_object_declarations_refuse_at_the_second_name() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = r#"language "ix:native" edition "1-draft";
domain "example/graph";
object Node { }
object Node { }
"#;
    let parsed = fsl_forms::cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "duplicate-model"),
        "duplicate.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source metadata admitted");
    let diagnostics = compile_model_unit_with_causes(&parsed, ModelNormalizationLimits::default())
        .expect_err("duplicate object identities are refused");
    let [diagnostic] = diagnostics.as_slice() else {
        panic!("one located refusal: {diagnostics:?}");
    };
    assert_eq!(
        diagnostic.code,
        fsl_forms::cst::CompleteCode::AmbiguousDeclaration
    );
    assert_eq!(diagnostic.cause().as_str(), "ambiguous-name");
    let span = diagnostic.byte_span().expect("located refusal");
    let second_name = source.rfind("Node").expect("second declaration name");
    assert_eq!(span.start, second_name);
    assert_eq!(span.end, second_name + "Node".len());
}

#[trace("FR-710-AC-4", "TC-1943")]
#[test]
fn duplicate_process_steps_refuse_at_the_second_name() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/processes";
process Flow {
  step Start: begin;
  step Start: begin;
}
"#;
    let parsed = fsl_forms::cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "duplicate-process-step"),
        "duplicate-step.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the duplicate-step source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());

    let diagnostics = compile_model_unit_with_causes(&parsed, ModelNormalizationLimits::default())
        .expect_err(
            "the compiler must refuse duplicate process step members before writing a document",
        );
    let [diagnostic] = diagnostics.as_slice() else {
        panic!("one located refusal: {diagnostics:?}");
    };
    assert_eq!(
        diagnostic.code,
        fsl_forms::cst::CompleteCode::AmbiguousDeclaration
    );
    assert_eq!(diagnostic.cause().as_str(), "ambiguous-name");
    let span = diagnostic.byte_span().expect("located refusal");
    let second_name = source.rfind("Start").expect("second step name");
    assert_eq!(span.start, second_name);
    assert_eq!(span.end, second_name + "Start".len());
}

#[trace("FR-710-AC-4", "TC-1943")]
#[test]
fn an_operation_on_a_record_refuses_as_an_unsupported_construct() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = r#"language "ix:native" edition "1-draft";
domain "example/records";
record Row { amount: Integer; operation update(); }
"#;
    let parsed = fsl_forms::cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "record-operation-model"),
        "records.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source metadata admitted");
    let diagnostics = compile_model_unit_with_causes(&parsed, ModelNormalizationLimits::default())
        .expect_err("FSpec does not admit operations on record value types");
    let [diagnostic] = diagnostics.as_slice() else {
        panic!("one located refusal: {diagnostics:?}");
    };
    assert_eq!(
        diagnostic.code,
        fsl_forms::cst::CompleteCode::UnsupportedConstruct
    );
    assert_eq!(diagnostic.cause().as_str(), "declaration-form");
    let span = diagnostic.byte_span().expect("located refusal");
    let operation = source.find("operation").expect("operation token");
    assert_eq!(span.start, operation);
    assert_eq!(span.end, operation + "operation".len());
}

#[trace("FR-710-AC-4", "TC-1943")]
#[test]
fn a_reserved_domain_identity_refuses_at_the_string() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = r#"language "ix:native" edition "1-draft";
domain "filament/native/x";
"#;
    let parsed = fsl_forms::cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "reserved-model-unit"),
        "reserved.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source metadata admitted");
    let diagnostics = compile_model_unit_with_causes(&parsed, ModelNormalizationLimits::default())
        .expect_err("the native domain namespace is reserved");
    let [diagnostic] = diagnostics.as_slice() else {
        panic!("one located refusal: {diagnostics:?}");
    };
    assert_eq!(
        diagnostic.code,
        fsl_forms::cst::CompleteCode::InvalidModelBinding
    );
    assert_eq!(diagnostic.cause().as_str(), "malformed-declaration");
    let span = diagnostic.byte_span().expect("located refusal");
    let identity = source
        .find("\"filament/native/x\"")
        .expect("domain identity");
    assert_eq!(span.start, identity);
    assert_eq!(span.end, identity + "\"filament/native/x\"".len());
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_a_bounded_native_type_alias() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = r#"language "ix:native" edition "1-draft";
domain "example/scalars";
type Small = Int[0, 3];
object Item { amount: Small; }
population items: Item;
"#;
    let parsed = fsl_forms::cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "scalar-model"),
        "scalar.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source metadata admitted");
    let compiled = compile_model_unit(&parsed, ModelNormalizationLimits::default())
        .expect("the scalar alias model compiles");
    let document: serde_json::Value =
        serde_json::from_slice(compiled.bytes()).expect("compiled document is JSON");
    assert_eq!(document["types"][0]["scalar"], "integer");
    assert_eq!(
        document["types"][0]["constraints"][0]["operands"]["value"],
        "0"
    );
    assert_eq!(
        document["types"][0]["constraints"][1]["operands"]["value"],
        "3"
    );
    let packages =
        package_input([source.as_bytes()]).expect("compiled alias becomes package input");
    admit(
        "example/scalars",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the compiled scalar alias");
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_a_record_value_type() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/records";
record Point { x: Integer; }
"#;
    let packages = package_input([source.as_bytes()]).expect("record model unit compiles");
    let (_, document) = admit(
        "example/records",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the record value type");
    let records = read_records("example/records", &document).expect("record is read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::RecordValueType(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_enum_and_union_cases() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/variants";
enum Tier { Gold, Standard }
union Mark { Circle(Integer), Blank }
"#;
    let packages = package_input([source.as_bytes()]).expect("variant model unit compiles");
    let (_, document) = admit(
        "example/variants",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the variant types");
    let records = read_records("example/variants", &document).expect("variant cases are read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::Enum(_)
        )
    }));
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::Variant(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_a_map_type() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/maps";
map Index = Map<Text[0, 8; nfc], Integer>[0, 4];
"#;
    let packages = package_input([source.as_bytes()]).expect("map model unit compiles");
    let (_, document) = admit(
        "example/maps",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the map type");
    let records = read_records("example/maps", &document).expect("map type is read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::MapType(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_dimensions_and_units() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/units";
dimension Length;
unit m: Length = rational(1, 1);
"#;
    let packages = neutral_package_input("example/units", source.as_bytes());
    let compiled: serde_json::Value =
        serde_json::from_value(packages.get("example/units").unwrap().tree().clone())
            .expect("compiled model unit is JSON");
    assert_eq!(compiled["dimensions"][0]["name"], "Length");
    assert_eq!(compiled["units"][0]["name"], "m");
    admit(
        "example/units",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the dimension and unit");
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_an_event_type() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/events";
event Placed { timestamp: Timestamp; occurs timestamp; }
"#;
    let packages = package_input([source.as_bytes()]).expect("event model compiles");
    let (_, document) = admit(
        "example/events",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the event type");
    let records = read_records("example/events", &document).expect("event type is read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::EventType(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_a_namespace() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/namespaces";
object Node { amount: Integer; }
namespace Terms { members Node; term node_term = "a node"; }
"#;
    let packages = package_input([source.as_bytes()]).expect("namespace model compiles");
    let (_, document) = admit(
        "example/namespaces",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the namespace");
    let records = read_records("example/namespaces", &document).expect("namespace is read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::Namespace(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_a_systems_interface() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/systems";
interface Pump { rate: Integer; operation start(); }
"#;
    let packages = package_input([source.as_bytes()]).expect("interface model compiles");
    let (_, document) = admit(
        "example/systems",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the systems interface");
    let records = read_records("example/systems", &document).expect("interface is read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::ObjectType(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_systems_parts_ports_connections_and_allocations() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/topology";
object Sys { level: Integer; }
interface Pump { rate: Integer; }
part pump: Sys [1, 1] in Sys;
port out_port: Pump [1, 1] out on pump;
port in_port: Pump [1, 1] in on pump;
connection Pipe pump.out_port -> pump.in_port;
allocate Alloc from pump to pump;
"#;
    let packages = package_input([source.as_bytes()]).expect("systems model compiles");
    let (_, document) = admit(
        "example/topology",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits systems model declarations");
    let records = read_records("example/topology", &document).expect("systems records are read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::Component(_)
        )
    }));
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::Endpoint(_)
        )
    }));
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::Allocation(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_a_state_machine() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/machines";
event Placed { timestamp: Timestamp; occurs timestamp; }
machine Gate { active: Boolean; operation toggle(); states (Open, Shut); transition Open -> Shut on toggle emits Placed; }
"#;
    let packages = package_input([source.as_bytes()]).expect("state machine model compiles");
    let (_, document) = admit(
        "example/machines",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the state machine");
    let records = read_records("example/machines", &document).expect("machine is read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::StateMachine(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_a_process() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/processes";
event Placed { timestamp: Timestamp; occurs timestamp; }
process Flow { n: Integer; operation go(); step start: begin consumes Placed; }
"#;
    let packages = package_input([source.as_bytes()]).expect("process model compiles");
    let (_, document) = admit(
        "example/processes",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the process");
    let records = read_records("example/processes", &document).expect("process is read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::Process(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_a_persistence_interface() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/stores";
object Node { amount: Integer; }
store Nodes persists Node { operation write_record(entry: Reference<Node>); }
"#;
    let packages = package_input([source.as_bytes()]).expect("store model compiles");
    let (_, document) = admit(
        "example/stores",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the store");
    let records = read_records("example/stores", &document).expect("store is read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::PersistenceInterface(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_operation_contracts_and_invariants() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/contracts";
object Node {
  id: Integer;
  operation bump(): Boolean modifies self.id {
    pre Room { self.id < 9 };
    post Grew { self.id > pre(self.id) };
  }
  invariant Bounded { self.id >= 0 };
}
"#;
    let packages = package_input([source.as_bytes()]).expect("contract model compiles");
    let (_, document) = admit(
        "example/contracts",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the contracts and invariant");
    let records = read_records("example/contracts", &document).expect("contract records are read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::OperationMember(_)
        )
    }));
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::Clause(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn a_model_unit_compiles_and_admits_an_option_field_type() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/options";
object Holder { maybe: Option<Integer>; }
"#;
    let packages = package_input([source.as_bytes()]).expect("option field model compiles");
    let (_, document) = admit(
        "example/options",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the option field");
    let records = read_records("example/options", &document).expect("option records are read");
    assert!(records.iter().any(|record| {
        matches!(
            record,
            fsl_semantics::model::domain_package::DomainPackageRecord::OptionType(_)
        )
    }));
}

#[trace("FR-710-AC-3", "TC-1942")]
#[test]
fn one_model_unit_compiles_and_admits_every_declaration_form() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/all";
type Small = Int[0, 3];
record Point { x: Integer; }
tuple Pair(Integer, Boolean);
enum Tier { Gold, Standard }
union Mark { Circle(Integer), Blank }
map Index = Map<Text[0, 8; nfc], Integer>[0, 4];
dimension Length;
unit m: Length = rational(1, 1);
object Node identity (id) {
  id: Int[0, 9];
  note: Option<Integer>;
  tags: Integer [0, *] ordered unique;
  relationship next: Node [0, 1] inverse prev [0, 1];
  operation bump(): Boolean modifies self.id {
    pre Room { self.id < 9 };
    post Grew { self.id > pre(self.id) };
  }
  invariant Bounded { self.id >= 0 };
}
event Placed { timestamp: Timestamp; occurs timestamp; }
machine Gate { active: Boolean; operation toggle(); states (Open, Shut); transition Open -> Shut on toggle emits Placed; }
process Flow { n: Integer; operation go(); step start: begin consumes Placed; }
store Nodes persists Node { operation write_record(entry: Reference<Node>); }
namespace Terms { members Node, Gate; term node_term = "a node"; }
population nodes: Node;
open symmetric population peers: Node;
interface Pump { rate: Integer; operation start(); }
object Sys { level: Integer; }
part pump: Sys [1, 1] in Sys;
port out_port: Pump [1, 1] out on pump;
port in_port: Pump [1, 1] in on pump;
connection Pipe pump.out_port -> pump.in_port;
allocate Alloc from pump to pump;
"#;
    let packages = neutral_package_input("example/all", source.as_bytes());
    let document: serde_json::Value =
        serde_json::from_value(packages.get("example/all").unwrap().tree().clone())
            .expect("compiled model unit is JSON");
    let meanings = document["constructs"]
        .as_array()
        .expect("constructs is an array")
        .iter()
        .filter_map(|construct| construct["construct"]["meaning"].as_str())
        .collect::<std::collections::BTreeSet<_>>();
    for meaning in [
        "filament.meaning.model.object-type/v1",
        "filament.meaning.model.value-type/v1",
        "filament.meaning.model.record-value-type/v1",
        "filament.meaning.model.tuple-value-type/v1",
        "filament.meaning.model.variant-type/v1",
        "filament.meaning.model.event-type/v1",
        "filament.meaning.model.state-machine/v1",
        "filament.meaning.model.process/v1",
        "filament.meaning.model.persistence-interface/v1",
        "filament.meaning.model.namespace/v1",
        "filament.meaning.model.population/v1",
        "filament.meaning.systems.interface/v1",
        "filament.meaning.systems.part/v1",
        "filament.meaning.systems.port/v1",
        "filament.meaning.systems.connection/v1",
        "filament.meaning.systems.allocation/v1",
    ] {
        assert!(
            meanings.contains(meaning),
            "missing construct meaning {meaning}"
        );
    }
    let types = document["types"].as_array().expect("types is an array");
    let type_named = |name: &str| {
        let identity = format!("ix://example/all/{name}");
        types
            .iter()
            .find(|ty| ty["identity"].as_str() == Some(identity.as_str()))
            .unwrap_or_else(|| panic!("missing compiled type {name}"))
    };
    let machine = type_named("Gate");
    assert_eq!(machine["states"].as_array().unwrap().len(), 2);
    assert_eq!(machine["transitions"].as_array().unwrap().len(), 1);
    assert_eq!(
        machine["transitions"][0]["from"],
        "ix://example/all/Gate/Open"
    );
    assert_eq!(
        machine["transitions"][0]["to"],
        "ix://example/all/Gate/Shut"
    );
    assert_eq!(
        machine["transitions"][0]["trigger"],
        "ix://example/all/Gate/toggle"
    );
    let process = type_named("Flow");
    assert_eq!(process["identityFields"][0], "ix://example/all/Flow/n");
    assert_eq!(process["steps"][0]["name"], "start");
    assert_eq!(process["steps"][0]["stepKind"], "command");
    assert_eq!(
        process["steps"][0]["consumes"][0],
        "ix://example/all/Placed"
    );
    let store = type_named("Nodes");
    assert_eq!(store["persists"][0], "ix://example/all/Node");
    assert_eq!(
        store["operations"][0]["params"][0]["typeRef"],
        "ix://example/all/Node"
    );
    let node = type_named("Node");
    let option_identity = node["fields"][1]["typeRef"]
        .as_str()
        .expect("Option field references its option type");
    assert!(types
        .iter()
        .any(|ty| { ty["identity"].as_str() == Some(option_identity) && ty["kind"] == "option" }));
    let connection = type_named("Pipe");
    assert_eq!(connection["sourceEnd"]["type"], "ix://example/all/out_port");
    assert_eq!(connection["targetEnd"]["type"], "ix://example/all/in_port");
    admit(
        "example/all",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the all-form document");
}

/// A named model-unit range is a schema-valid type definition and reaches
/// the checked attribute with its authored bounds intact.
#[test]
#[trace("FR-710-AC-5", "TC-1943")]
fn a_named_integer_model_type_admits_and_retains_its_bounds() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/shop";
type Total = Int[0, 3];
object Order { total: Total; }
population orders: Order;
"#;
    let packages = package_input([source.as_bytes()])
        .expect("the authored model unit compiles to package input");
    let _checked_document = checked_domain_package("example/shop", &packages);
    let mut declarations = selected_unit_declarations("example/shop", &packages)
        .expect("the named type's compiled document passes strict intake");
    link_dispatch(&mut declarations, ModelNormalizationLimits::default()).expect("dispatch links");
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the invariant over the named bounded field checks");
    let types = graph.scope().types();
    let order = types
        .object_types()
        .find(|object| object.name() == "M::Order")
        .expect("the selected model declares M::Order");
    let attributes = types.attributes(order.key()).expect("Order has attributes");
    let total = attributes
        .iter()
        .find(|attribute| attribute.field().name() == "total")
        .expect("Order declares total");
    let filament_exact::ValueType::Int(bounds) = total.field().value_type() else {
        panic!(
            "the named field retains its integer range: {:?}",
            total.field().value_type()
        );
    };
    assert_eq!(kernel::integer_text(bounds.lower()), "0");
    assert_eq!(kernel::integer_text(bounds.upper()), "3");
}

/// Inline ranges use the existing constrained-field alias identity and reach
/// the same exact checked domain as an authored named bounded type.
#[test]
#[trace("FR-710-AC-1", "FR-710-AC-5", "FSpec-FR-154")]
fn inline_integer_fields_retain_exact_admitted_bounds_and_origins() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    use filament_exact::{Integer, Value, ValueType};
    let mut graphs = Vec::new();
    for (declaration, field_type) in [("", "Int[-2,3]"), ("type Amount = Int[-2,3];\n", "Amount")] {
        let source = format!("language \"ix:native\" edition \"1-draft\";\ndomain \"example/shop\";\n{declaration}object Order {{ total: {field_type}; }}\npopulation orders: Order;\n");
        let parsed = fsl_forms::cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "inline-bounds"),
            "inline.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        let compiled = compile_model_unit(&parsed, ModelNormalizationLimits::default())
            .expect("a valid declared range compiles");
        assert_eq!(
            compiled,
            compile_model_unit(&parsed, ModelNormalizationLimits::default()).unwrap(),
            "compilation is deterministic"
        );
        let document: serde_json::Value = serde_json::from_slice(compiled.bytes()).unwrap();
        let definitions = document["types"].as_array().unwrap();
        let order = definitions
            .iter()
            .find(|node| node["identity"] == "ix://example/shop/Order")
            .unwrap();
        let reference = order["fields"][0]["typeRef"].as_str().unwrap();
        let scalar = definitions
            .iter()
            .find(|node| node["identity"] == reference)
            .unwrap();
        assert_eq!(scalar["kind"]["name"], "value_type");
        assert_eq!(scalar["roles"], serde_json::json!([]));
        assert_eq!(scalar["scalar"], "integer");
        assert_eq!(scalar["constraints"][0]["operands"]["value"], "-2");
        assert_eq!(scalar["constraints"][1]["operands"]["value"], "3");
        assert_eq!(
            scalar["origin"]["source"]["sourceIdentity"],
            "ix://test/inline-bounds"
        );
        assert_eq!(scalar["origin"]["source"]["path"], "inline.native");
        assert_eq!(
            order["fields"][0]["origin"]["source"]["path"],
            "inline.native"
        );
        if declaration.is_empty() {
            assert_eq!(reference, "ix://example/shop/OrderTotal");
            assert_eq!(
                scalar["constraints"][0]["identity"],
                "ix://example/shop/constraint/OrderTotal/min"
            );
            assert_eq!(scalar["origin"]["source"]["startLine"], 3);
            assert_eq!(scalar["origin"]["source"]["startColumn"], 23);
        }
        let packages = package_input([compiled.bytes()]).unwrap();
        checked_domain_package("example/shop", &packages);
        let mut declarations = selected_unit_declarations("example/shop", &packages).unwrap();
        link_dispatch(&mut declarations, ModelNormalizationLimits::default()).unwrap();
        let graph = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &reward_evaluator::ZeroRewardEvaluator,
            )
            .unwrap();
        let value_type = order_total_type(&graph);
        let ValueType::Int(bounds) = value_type else {
            panic!("the actual admitted field must stay bounded: {value_type:?}");
        };
        assert_eq!(
            (
                kernel::integer_text(bounds.lower()),
                kernel::integer_text(bounds.upper())
            ),
            ("-2".to_owned(), "3".to_owned())
        );
        for (value, expected) in [(-3_i64, false), (-2, true), (3, true), (4, false)] {
            assert_eq!(
                built(value_type.admits(
                    &Value::Integer(Integer::from(value)),
                    &kernel::bounds(),
                    &kernel::storage(),
                )),
                expected,
                "admission of {value} under {field_type}"
            );
        }
        graphs.push(graph);
    }
    assert_eq!(order_total_type(&graphs[0]), order_total_type(&graphs[1]));
}

/// The admitted type of `M::Order`'s `total` field.
fn order_total_type(graph: &SourceCheckedGraph) -> &filament_exact::ValueType {
    let types = graph.scope().types();
    let order = types
        .object_types()
        .find(|object| object.name() == "M::Order")
        .unwrap();
    let total = types
        .attributes(order.key())
        .unwrap()
        .iter()
        .find(|attribute| attribute.field().name() == "total")
        .unwrap();
    total.field().value_type()
}

/// Invalid intervals reuse the scalar reader's refusals at the authored
/// inline type, rather than emitting an unbounded field or a broken document.
#[test]
#[trace("FR-710-AC-3", "FSpec-FR-154")]
fn inline_integer_fields_refuse_invalid_intervals_at_the_authored_type() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    for interval in [
        "Int[3,0]",
        "Int[-170141183460469231731687303715884105729,3]",
    ] {
        let source = format!("language \"ix:native\" edition \"1-draft\";\ndomain \"example/shop\";\nobject Order {{ total: {interval}; }}\npopulation orders: Order;\n");
        let parsed = fsl_forms::cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "invalid-inline-bounds"),
            "inline.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        let diagnostics =
            compile_model_unit_with_causes(&parsed, ModelNormalizationLimits::default())
                .expect_err("the same scalar bounds owner refuses the invalid interval");
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("one located bound refusal: {diagnostics:?}");
        };
        assert_eq!(
            diagnostic.code,
            fsl_forms::cst::CompleteCode::InvalidModelBinding
        );
        assert_eq!(diagnostic.cause().as_str(), "malformed-declaration");
        let span = diagnostic.byte_span().expect("located refusal");
        assert_eq!(&source[span.start..span.end], interval);
    }
}

/// Generated constrained-field identities participate in the existing global
/// declaration collision rules, without reserving an invented source name.
#[test]
#[trace("FR-710-AC-3", "FSpec-FR-154")]
fn inline_integer_fields_refuse_constrained_alias_identity_collisions() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    for declarations in [
        "type OrderTotal = Int[0,9]; object Order { total: Int[0,3]; }",
        "object Order { total: Int[0,3]; } type OrderTotal = Int[0,9];",
        "object Order { total: Int[0,3]; } object OrderTotal {}",
        "population OrderTotal: Order; object Order { total: Int[0,3]; }",
        "object Order { total: Int[0,3]; } population OrderTotal: Order;",
        "object Holder { Maybe: Option<Integer>; } object Option_Holder_ { maybe: Int[0,3]; }",
        "object A { bC: Int[0,3]; } object AB { c: Int[0,3]; }",
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\"; domain \"example/shop\"; {declarations}"
        );
        let parsed = fsl_forms::cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "inline-collision"),
            "inline.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        let diagnostics =
            compile_model_unit_with_causes(&parsed, ModelNormalizationLimits::default())
                .expect_err("the constrained alias cannot shadow an authored declaration");
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("one collision refusal: {diagnostics:?}");
        };
        assert_eq!(
            diagnostic.code,
            fsl_forms::cst::CompleteCode::AmbiguousDeclaration
        );
        assert_eq!(diagnostic.cause().as_str(), "ambiguous-name");
        let span = diagnostic.byte_span().expect("located refusal");
        assert_eq!(&source[span.start..span.end], "Int[0,3]");
    }
}

/// Machine and process fields retain the generated scalar through document
/// admission, including both endpoints and the field-to-scalar binding.
#[test]
#[trace("FR-710-AC-3", "TC-1942", "FSpec-FR-154")]
fn inline_integer_machine_and_process_fields_preserve_admitted_intervals() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    use fsl_semantics::model::domain_package::{DomainPackageRecord, ScalarValueDomain};
    for (declaration, kind, meaning) in [
        (
            "machine Level { number: Int[-2,3]; operation toggle(); states (Open, Shut); transition Open -> Shut on toggle; }",
            "machine",
            "filament.meaning.model.state-machine/v1",
        ),
        (
            "process Level { number: Int[-2,3]; operation go(); step start: begin; }",
            "process",
            "filament.meaning.model.process/v1",
        ),
    ] {
        let source = format!("language \"ix:native\" edition \"1-draft\";\ndomain \"example/bounded\";\n{declaration}\n");
        let parsed = fsl_forms::cst::parse(&qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "bounded-owners"),
            "bounded.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        let compiled = compile_model_unit(&parsed, ModelNormalizationLimits::default())
            .expect("bounded model compiles");
        let packages = package_input([compiled.bytes()]).unwrap();
        let document: serde_json::Value =
            serde_json::from_value(packages.get("example/bounded").unwrap().tree().clone()).unwrap();
        // States, transitions and steps are nested members; only the owner
        // and its generated scalar use custom kinds in these documents.
        let constructs = document["constructs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| {
                (
                    entry["kind"]["name"].as_str().unwrap(),
                    entry["construct"]["meaning"].as_str().unwrap(),
                )
            })
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(
            constructs,
            std::collections::BTreeSet::from([
                (kind, meaning),
                ("value_type", "filament.meaning.model.value-type/v1")
            ])
        );
        let types = document["types"].as_array().unwrap();
        let owner = types
            .iter()
            .find(|node| node["identity"] == "ix://example/bounded/Level")
            .unwrap();
        assert_eq!(
            owner["fields"][0]["typeRef"],
            "ix://example/bounded/LevelNumber"
        );
        let scalar = types
            .iter()
            .find(|node| node["identity"] == "ix://example/bounded/LevelNumber")
            .unwrap();
        let start = declaration.find("Int[-2,3]").unwrap() + 1;
        let origin = serde_json::json!({"source": {
            "sourceIdentity": "ix://test/bounded-owners", "path": "bounded.native",
            "startLine": 3, "startColumn": start, "endLine": 3, "endColumn": start + "Int[-2,3]".len(),
        }});
        assert_eq!(scalar["origin"], origin);
        for bound in scalar["constraints"].as_array().unwrap() {
            assert_eq!(bound["origin"], scalar["origin"]);
        }
        let (_, admitted) = admit(
            "example/bounded",
            &packages,
            ModelNormalizationLimits::default().intake,
        )
        .unwrap();
        let records = read_records("example/bounded", &admitted)
            .expect("the generated value type and owner are admitted together");
        let scalars: Vec<_> = records
            .iter()
            .filter_map(|record| match record {
                DomainPackageRecord::ScalarType(scalar) => Some(scalar),
                _ => None,
            })
            .collect();
        let [scalar] = scalars.as_slice() else {
            panic!("one admitted bounded scalar: {scalars:?}");
        };
        assert_eq!(
            scalar.domain,
            ScalarValueDomain::Integer {
                lower: -2,
                upper: 3
            }
        );
        let fields: Vec<_> = records
            .iter()
            .filter_map(|record| match record {
                DomainPackageRecord::FieldMember(field) => Some(field),
                _ => None,
            })
            .collect();
        let [field] = fields.as_slice() else {
            panic!("one admitted field: {fields:?}");
        };
        assert_eq!(field.value_type.as_package(), Some(&scalar.key));
    }
}

/// Both non-object owners reject invalid scalar intervals at the inline type.
#[test]
#[trace("FR-710-AC-3", "TC-1942", "FSpec-FR-154")]
fn inline_integer_machine_and_process_fields_refuse_invalid_intervals() {
    for (kind, body) in [
        (
            "machine",
            "operation toggle(); states (Open, Shut); transition Open -> Shut on toggle;",
        ),
        ("process", "operation go(); step start: begin;"),
    ] {
        for interval in [
            "Int[3,0]",
            "Int[-170141183460469231731687303715884105729,3]",
        ] {
            let source = format!("language \"ix:native\" edition \"1-draft\"; domain \"example/bounded\"; {kind} Level {{ number: {interval}; {body} }}");
            assert_inline_integer_refusal(
                &source,
                fsl_forms::cst::CompleteCode::InvalidModelBinding,
                "malformed-declaration",
                interval,
            );
        }
    }
}

/// Authored declarations cannot replace generated machine/process scalar
/// identities, in either source order, and generated identities cannot overlap.
#[test]
#[trace("FR-710-AC-3", "TC-1942", "FSpec-FR-154")]
fn inline_integer_machine_and_process_fields_refuse_identity_collisions() {
    for (kind, body) in [
        (
            "machine",
            "operation toggle(); states (Open, Shut); transition Open -> Shut on toggle;",
        ),
        ("process", "operation go(); step start: begin;"),
    ] {
        let bounded = format!("{kind} Level {{ number: Int[0,3]; {body} }}");
        for declarations in [
            format!("type LevelNumber = Int[0,9]; {bounded}"),
            format!("{bounded} type LevelNumber = Int[0,9];"),
            format!("{kind} A {{ bC: Int[0,3]; {body} }} {kind} AB {{ c: Int[0,3]; {body} }}"),
        ] {
            let source = format!("language \"ix:native\" edition \"1-draft\"; domain \"example/bounded\"; {declarations}");
            assert_inline_integer_refusal(
                &source,
                fsl_forms::cst::CompleteCode::AmbiguousDeclaration,
                "ambiguous-name",
                "Int[0,3]",
            );
        }
    }
}

fn assert_inline_integer_refusal(
    source: &str,
    code: fsl_forms::cst::CompleteCode,
    cause: &str,
    inline_type: &str,
) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_forms::cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "inline-owner-refusal"),
        "inline.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    let diagnostics = compile_model_unit_with_causes(&parsed, ModelNormalizationLimits::default())
        .expect_err("the invalid inline type must write no document");
    let [diagnostic] = diagnostics.as_slice() else {
        panic!("one located inline refusal: {diagnostics:?}");
    };
    assert_eq!(diagnostic.code, code);
    assert_eq!(diagnostic.cause().as_str(), cause);
    let span = diagnostic.byte_span().expect("located refusal");
    assert_eq!(&source[span.start..span.end], inline_type);
}

/// FR-710 requires duplicate clause members to refuse at the second source name.
#[trace("FR-710-AC-4", "TC-1943")]
#[test]
fn duplicate_operation_clauses_refuse_at_the_second_name() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/dup";
object Counter {
  number: Int[0,4];
  operation right() modifies self.number { pre Start { self.number = 0 }; }
  operation left() modifies self.number { pre Start { self.number = 0 }; }
}
population counters: Counter;
"#;
    let parsed = fsl_forms::cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "duplicate-operation-clause"),
        "duplicate-clause.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the duplicate-clause source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());

    let diagnostics = compile_model_unit_with_causes(&parsed, ModelNormalizationLimits::default())
        .expect_err("the compiler must refuse duplicate clause members before writing a document");
    let [diagnostic] = diagnostics.as_slice() else {
        panic!("one located refusal: {diagnostics:?}");
    };
    assert_eq!(
        diagnostic.code,
        fsl_forms::cst::CompleteCode::AmbiguousDeclaration
    );
    assert_eq!(diagnostic.cause().as_str(), "ambiguous-name");
    let span = diagnostic.byte_span().expect("located refusal");
    let second_name = source.rfind("Start").expect("second clause name");
    assert_eq!(span.start, second_name);
    assert_eq!(span.end, second_name + "Start".len());
}
