// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-804 (FR-306-AC-1, FR-306-AC-2): the abstraction relation of a checked
//! package is written as one `correspondence`/`abstraction_relation` v2 node
//! (FSpec FR-451) that enters the package. The relation is bound with
//! `CheckedPackage::bind_abstraction` (the source path is tested in
//! `fsl-replay`'s model-gate tests), and the bytes are read back through IR's
//! reader. The expected body is written here from FR-451.

use filament_checked::key::DeclarationKey;
use filament_checked::model::operation::OperationKey;
use filament_contract_model::CheckedNodeId;
use filament_exact::{Identifier, PathSegment};
use filament_semantic_value::checking::CheckMode;
use fsl_foundation::diagnostic::Code;
use fsl_package_read::PackageAbstractionBindings;
use fsl_semantics::check::{
    AbstractionKey, AbstractionRefusal, AuthoredBinding, BindingValueViews, CheckCause,
    FrameBinding, MalformedEntry, ObjectBinding, PopulationBinding, RustField, RustParameter,
    RustPath, RustReceiver, SemanticCheckRefusal, ValueView,
};

use super::*;

#[path = "../../../../fsl-semantics/tests/support/abstraction.rs"]
#[allow(
    clippy::duplicate_mod,
    reason = "the export tests load the same fixture"
)]
pub(super) mod fixture;

#[path = "../../../../fsl-semantics/tests/support/variant_fields.rs"]
#[allow(
    clippy::duplicate_mod,
    reason = "the fixture's shared package builder is reused"
)]
mod variant_fixture;

/// The unit: the `attemptUpdate` postcondition names `ConfigVersion`'s
/// operation, so the package holds its object type, frame and anchor nodes.
const CLAUSES: &str = "post Updated using v on M::ConfigVersion::attemptUpdate { true }\n";

fn declaration(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: fixture::PACKAGE.to_owned(),
        node: fixture::id(suffix),
    }
}

fn identifier(text: &str) -> Identifier {
    {
        let (b, s) = crate::emit::tests::execution();
        filament_exact::Identifier::construct(String::from(text), &b, &s)
    }
    .expect("an identifier")
}

/// `ConfigVersion` bound to `ConfigVersion`, its `version` field to
/// `version_field` and `note` to `note`.
fn config_object(version_field: &str) -> AuthoredBinding {
    AuthoredBinding::Object {
        key: declaration("ConfigVersion"),
        value: ObjectBinding {
            adapters: Default::default(),
            rust_type: RustPath::new("ConfigVersion"),
            identity: None,
            fields: BTreeMap::from([
                (identifier("version"), RustField::new(version_field)),
                (identifier("note"), RustField::new("note")),
            ]),
        },
    }
}

fn configs_population() -> AuthoredBinding {
    AuthoredBinding::Population {
        key: declaration("configs"),
        value: PopulationBinding {
            collection: RustPath::new("state::configs"),
        },
    }
}

fn attempt_update(function: &str) -> AuthoredBinding {
    AuthoredBinding::Frame {
        key: OperationKey {
            declaring: declaration("ConfigVersion"),
            operation: identifier("attemptUpdate"),
        },
        value: FrameBinding {
            adapters: Default::default(),
            function: RustPath::new(function),
            receiver: RustReceiver::SelfValue,
            parameters: BTreeMap::from([
                (identifier("n"), RustParameter::new("count")),
                (identifier("m"), RustParameter::new("limit")),
            ]),
        },
    }
}

/// FR-304-AC-1's relation, with `version` bound to `version_field`.
fn three_bindings(version_field: &str) -> Vec<AuthoredBinding> {
    vec![
        config_object(version_field),
        configs_population(),
        attempt_update("update"),
    ]
}

/// The fixture package: the document the unit is checked against
/// and the linked package.
fn linked() -> (Vec<u8>, CheckedPackage) {
    linked_with_abstraction("")
}

fn linked_with_abstraction(abstraction: &str) -> (Vec<u8>, CheckedPackage) {
    checked_with_abstraction(abstraction)
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"))
}

fn single_abstraction_refusal(refusals: Vec<SemanticCheckRefusal>) -> AbstractionRefusal {
    assert_eq!(refusals.len(), 1, "one binding refusal: {refusals:#?}");
    let refusal = refusals.into_iter().next().unwrap();
    assert_eq!(refusal.cause.code(), Code::InvalidModelBinding);
    match *refusal.cause {
        CheckCause::Abstraction(cause) => *cause,
        other => panic!("an abstraction binding refusal: {other:#?}"),
    }
}

fn relationship_source(name: &str, selectors: &str) -> String {
    format!(
        "abstraction Bad using v {{ type M::ConfigVersion to \"Version\" {{ version to \"version\"; }}; type M::Base to \"Base\" {{ f to \"f\"; }}; population M::configs to \"state::configs\"; relationship {name} to \"state::owns\" {{ {selectors} }}; }}"
    )
}

fn checked_with_abstraction(
    abstraction: &str,
) -> Result<(Vec<u8>, CheckedPackage), Vec<SemanticCheckRefusal>> {
    checked_with_abstraction_result_type(abstraction, None)
}

fn checked_with_abstraction_result_type(
    abstraction: &str,
    result_type: Option<&str>,
) -> Result<(Vec<u8>, CheckedPackage), Vec<SemanticCheckRefusal>> {
    checked_with_abstraction_options(abstraction, result_type, None)
}

fn checked_with_abstraction_relationship_order(
    abstraction: &str,
    source_ordered: bool,
    target_ordered: bool,
) -> Result<(Vec<u8>, CheckedPackage), Vec<SemanticCheckRefusal>> {
    checked_with_abstraction_options(abstraction, None, Some((source_ordered, target_ordered)))
}

fn checked_with_abstraction_options(
    abstraction: &str,
    result_type: Option<&str>,
    relationship_order: Option<(bool, bool)>,
) -> Result<(Vec<u8>, CheckedPackage), Vec<SemanticCheckRefusal>> {
    let mut document_value = fixture::document();
    if !abstraction.is_empty() {
        // Make ConfigVersion.note a nested object reference so this acceptance
        // path exercises recursive member identities and renames.
        let config = document_value["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|ty| ty["identity"] == fixture::id("ConfigVersion"))
            .expect("ConfigVersion is in the fixture");
        let note = config["fields"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|field| field["name"] == "note")
            .expect("ConfigVersion.note is in the fixture");
        note["typeRef"] = fixture::id("Metadata").into();
        if abstraction.contains("relationship M::owns") {
            let (source_ordered, target_ordered) = relationship_order.unwrap_or((true, true));
            config["relationships"] = json!([{
                "identity": fixture::id("relationship/ConfigVersion-owns-Base"),
                "category": "structural",
                "composite": false,
                "direction": "source-to-target",
                "origin": fixture::base::origin("relationship/ConfigVersion-owns-Base"),
                "sourceEnd": {
                    "type": fixture::id("ConfigVersion"),
                    "role": "owner",
                    "multiplicity": {"lower": 0, "upper": 8, "ordered": source_ordered, "unique": false}
                },
                "targetEnd": {
                    "type": fixture::id("Base"),
                    "role": "base",
                    "multiplicity": {"lower": 0, "upper": 8, "ordered": target_ordered, "unique": false}
                }
            }]);
        }
        let link = fixture::base::field("ConfigVersion", "link", &fixture::id("Base"));
        let mut bounded = fixture::base::declaration("Digit", "bounded", json!({}));
        bounded["scalar"] = json!("integer");
        bounded["constraints"] = json!([
            {"identity": fixture::id("constraint/Digit/min"), "keyword": "min", "operands": {"value": "0"}, "appliesTo": fixture::id("Digit"), "diagnosticCode": "digit.min", "origin": fixture::base::origin("Digit")},
            {"identity": fixture::id("constraint/Digit/max"), "keyword": "max", "operands": {"value": "9"}, "appliesTo": fixture::id("Digit"), "diagnosticCode": "digit.max", "origin": fixture::base::origin("Digit")}
        ]);
        let title = fixture::base::declaration(
            "Title",
            "scalar",
            json!({
                "scalar": "string",
                "constraints": [
                    {"identity": fixture::id("constraint/Title/minLength"), "keyword": "minLength", "operands": {"value": 1}, "appliesTo": fixture::id("Title"), "diagnosticCode": "title.min", "origin": fixture::base::origin("Title")},
                    {"identity": fixture::id("constraint/Title/maxLength"), "keyword": "maxLength", "operands": {"value": 8}, "appliesTo": fixture::id("Title"), "diagnosticCode": "title.max", "origin": fixture::base::origin("Title")},
                    {"identity": fixture::id("constraint/Title/format"), "keyword": "format", "operands": {"name": "text-profile:nfc"}, "appliesTo": fixture::id("Title"), "diagnosticCode": "title.format", "origin": fixture::base::origin("Title")}
                ]
            }),
        );
        let mut amount =
            fixture::base::field("ConfigVersion", "amount", "ix://filament/native/Decimal");
        amount["decimal"] = json!({"precision": 5, "scale": 2});
        let mut set =
            fixture::base::field("ConfigVersion", "members", "ix://filament/native/Integer");
        set["multiplicity"] = json!({"lower": 0, "upper": 8, "ordered": false, "unique": true});
        let mut sequence =
            fixture::base::field("ConfigVersion", "history", "ix://filament/native/Integer");
        sequence["multiplicity"] =
            json!({"lower": 0, "upper": 8, "ordered": true, "unique": false});
        document_value["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|ty| ty["identity"] == fixture::id("ConfigVersion"))
            .and_then(|ty| ty["fields"].as_array_mut())
            .expect("ConfigVersion has fields")
            .extend([
                link,
                fixture::base::field("ConfigVersion", "ready", "ix://filament/native/Boolean"),
                fixture::base::field("ConfigVersion", "status", &fixture::id("Status")),
                fixture::base::field("ConfigVersion", "bounded", &fixture::id("Digit")),
                amount,
                fixture::base::field("ConfigVersion", "measure", "ix://filament/unit/ms"),
                fixture::base::field("ConfigVersion", "title", &fixture::id("Title")),
                set,
                sequence,
            ]);
        if abstraction.contains("ratio to") {
            let constraint = |keyword: &str, value: i64| {
                let identity = fixture::id(&format!("Ratio/constraints/{keyword}"));
                json!({"identity":identity, "keyword":keyword, "operands":{"value":value},
                    "appliesTo":fixture::id("Ratio"),"diagnosticCode":format!("rational.{keyword}"),
                    "origin":fixture::base::origin("Ratio")})
            };
            let types = document_value["types"].as_array_mut().unwrap();
            types
                .iter_mut()
                .find(|ty| ty["identity"] == fixture::id("ConfigVersion"))
                .unwrap()["fields"]
                .as_array_mut()
                .unwrap()
                .push(fixture::base::field(
                    "ConfigVersion",
                    "ratio",
                    &fixture::id("Ratio"),
                ));
            types.push(fixture::base::declaration(
                "Ratio",
                "scalar",
                json!({
                    "scalar":"rational",
                    "constraints":[constraint("minNumerator",-3),constraint("maxNumerator",7),
                                   constraint("minDenominator",1),constraint("maxDenominator",12)]
                }),
            ));
        }
        if abstraction.contains("M::Pair") {
            document_value["types"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|ty| ty["identity"] == fixture::id("ConfigVersion"))
                .and_then(|ty| ty["fields"].as_array_mut())
                .expect("ConfigVersion has fields")
                .push(fixture::base::field(
                    "ConfigVersion",
                    "tuple",
                    &fixture::id("Pair"),
                ));
            document_value["types"].as_array_mut().unwrap().push(
                fixture::base::declaration(
                    "Pair",
                    "pair",
                    json!({
                        "positions": [
                            {"identity": fixture::id("Pair/p0"), "typeRef": "ix://filament/native/Boolean", "origin": fixture::base::origin("Pair/p0")},
                            {"identity": fixture::id("Pair/p1"), "typeRef": "ix://filament/native/Integer", "origin": fixture::base::origin("Pair/p1")},
                        ],
                    }),
                ),
            );
            document_value["constructs"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "kind": {"module": fixture::base::BUSINESS, "name": "pair"},
                    "moduleVersion": "1.0.0",
                    "construct": {
                        "identity": "none", "shape": "tuple", "members": {"positions": "required"},
                        "meaning": fsl_semantics::model::intake::meaning::TUPLE_VALUE_TYPE,
                    },
                }));
        }
        document_value["types"]
            .as_array_mut()
            .unwrap()
            .push(fixture::base::declaration(
                "Metadata",
                "money",
                json!({
                    "supertypes": [],
                    "fields": [
                        fixture::base::field("Metadata", "member", "ix://filament/native/Integer"),
                        fixture::base::field("Metadata", "other", "ix://filament/native/Integer"),
                    ],
                }),
            ));
        document_value["constructs"]
            .as_array_mut()
            .unwrap()
            .push(fixture::base::construct(
                "money",
                fsl_semantics::model::intake::meaning::RECORD_VALUE_TYPE,
            ));
        document_value["types"].as_array_mut().unwrap().extend([
            bounded,
            title,
            variant_fixture::variant_type("Status", &["ready", "inactive"]),
        ]);
        if result_type == Some(fixture::id("Outcome").as_str()) {
            let mut outcome = variant_fixture::variant_type("Outcome", &["success", "short"]);
            outcome["variants"][0]["payloadType"] = json!("ix://filament/native/Integer");
            document_value["types"]
                .as_array_mut()
                .unwrap()
                .push(outcome);
        }
        document_value["constructs"].as_array_mut().unwrap().extend([
            json!({
                "kind": {"module": fixture::base::BUSINESS, "name": "bounded"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none", "shape": "record", "members": {},
                    "meaning": fsl_semantics::model::intake::meaning::VALUE_TYPE,
                },
            }),
            json!({
                "kind": {"module": fixture::base::BUSINESS, "name": "scalar"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none", "shape": "record", "members": {},
                    "meaning": fsl_semantics::model::intake::meaning::VALUE_TYPE,
                },
            }),
            json!({
                "kind": {"module": fixture::base::BUSINESS, "name": "tier"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none", "shape": "enumeration", "members": {"variants": "required"},
                    "meaning": fsl_semantics::model::intake::meaning::VARIANT_TYPE,
                },
            }),
        ]);
        let operation = document_value["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|ty| ty["identity"] == fixture::id("ConfigVersion"))
            .and_then(|ty| ty["operations"].as_array_mut())
            .and_then(|operations| {
                operations
                    .iter_mut()
                    .find(|operation| operation["name"] == "attemptUpdate")
            })
            .expect("attemptUpdate is in the fixture");
        operation["returns"] = json!({
            "typeRef": fixture::id("Metadata"),
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "nullable": false,
        });
    }
    if let Some(result_type) = result_type {
        let operation = document_value["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|ty| ty["identity"] == fixture::id("ConfigVersion"))
            .and_then(|ty| ty["operations"].as_array_mut())
            .and_then(|operations| {
                operations
                    .iter_mut()
                    .find(|operation| operation["name"] == "attemptUpdate")
            })
            .expect("attemptUpdate is in the fixture");
        if operation["returns"].is_null() {
            operation["returns"] = json!({
                "typeRef": result_type,
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "nullable": false,
            });
        } else {
            operation["returns"]["typeRef"] = json!(result_type);
        }
    }
    let document = crate::emit::tests::wire_bytes(&document_value).expect("the fixture serializes");
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = unit_with_abstraction(abstraction);
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )?;
    Ok((document, CheckedPackage::link(graph)))
}

fn unit_with_abstraction(abstraction: &str) -> String {
    let profile = if abstraction.is_empty() {
        "filament.value.complete/v1"
    } else {
        "filament.model.complete/v1"
    };
    let units = if abstraction.is_empty() {
        ""
    } else {
        "dimension Time;\nunit ms : Time = rational(1, 1);\n"
    };
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"{profile}\";\n\
         model M = {package:?};\n\
         {units}\
         {CLAUSES}\n{abstraction}",
        package = fixture::PACKAGE,
    )
}

struct Emitted {
    emission: Emission,
    wire: Value,
    evidence: CheckedPackageEvidence,
    package: CheckedPackage,
}

/// The fixture package with `bindings` bound (none when `None`), emitted.
fn emit_with(bindings: Option<&[AuthoredBinding]>) -> Emitted {
    emit_with_result_type(bindings, None)
}

fn emit_with_result_type(
    bindings: Option<&[AuthoredBinding]>,
    result_type: Option<&str>,
) -> Emitted {
    let (bounds, storage) = crate::emit::tests::execution();
    let (document, mut package) =
        checked_with_abstraction_result_type("", result_type).expect("the package checks");
    if let Some(bindings) = bindings {
        package
            .bind_abstraction(bindings, &bounds, &storage)
            .expect("the relation checks");
    }
    // The relation's occurrence is at the package root, which names no region
    // of the unit until a source declaration places it, so the unit places
    // it; every other occurrence keeps its own region, which its
    // declaration's `declaration_region` contains (FSpec FR-322).
    let graph = package.checker_record();
    let source = graph.source().clone();
    let emission = emit_package(&package, |location| {
        graph
            .region(location)
            .or_else(|| Some(SourceRegion::new(source.clone(), 0, 1).expect("a nonempty region")))
    })
    .expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(&document), document.as_slice())
        .expect("a fresh evidence key");
    Emitted {
        emission,
        wire,
        evidence,
        package,
    }
}

fn emit_source_abstraction() -> Emitted {
    emit_source_abstraction_text(
        r#"abstraction RustLink using v {
        type M::ConfigVersion to "ConfigVersion" {
            version to "version_field" means Integer;
            note to "note" means M::Metadata { member to "base_field"; };
            link to "link" means Reference<M::Base>;
            ready to "ready" means Boolean;
            status to "status" means M::Status { ready to "active"; inactive to "inactive_rust"; };
            bounded to "bounded" means Int[0, 9];
            amount to "amount" means Decimal[-99999, 99999; 2, 2; exact];
            measure to "measure" means Quantity<ms>;
            title to "title" means Text[1, 8; nfc];
            members to "members" means Set<Integer>[0, 8];
            history to "history" means Sequence<Integer>[0, 8];
        };
        population M::configs to "state::configs";
        operation M::ConfigVersion::attemptUpdate to "update" receiver "self" (
            n to "count" means Integer,
            m to "limit" means Integer
        ) result means M::Metadata { member to "base_field"; };
    }"#,
    )
}

fn emit_source_abstraction_text(source: &str) -> Emitted {
    let (document, package) = linked_with_abstraction(source);
    emit_checked_abstraction(&document, package)
}

fn emit_checked_abstraction(document: &[u8], package: CheckedPackage) -> Emitted {
    let graph = package.checker_record();
    let source_ref = graph.source().clone();
    let emission = emit_package(&package, |location| {
        graph.region(location).or_else(|| {
            Some(SourceRegion::new(source_ref.clone(), 0, 1).expect("a nonempty region"))
        })
    })
    .expect("the source relation emits");
    let wire = wire(&emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .expect("a fresh evidence key");
    Emitted {
        emission,
        wire,
        evidence,
        package,
    }
}

const SOURCE_BINDING_ADAPTERS: &str = r#"abstraction WalletLink using v {
    type M::Base to "Account" identity field "id" construct "Account::new"(f, Base_id) {
        Base_id to "id" means Integer;
        f to get "Account::balance" via "to_model" inverse "from_model" means Integer;
    };
    type M::ConfigVersion to "Version" {
        version to get "Version::version";
    };
    population M::configs to "state::configs";
    operation M::ConfigVersion::attemptUpdate to "Version::debit" receiver "self" (
        n to "n" means Integer, m to "m" means Integer
    ) result means M::Outcome { success to "Ok"; short to "Short"; }
      cases { "Ok" as success; "Err::Short" as short; }
      types ("Currency", "Unit") effects (version) executor "run";
}"#;

#[trace("FSpec-FR-450-AC-13", "FSpec-FR-451-AC-13")]
#[test]
fn source_binding_adapters_reach_the_admitted_package() {
    let (document, package) = checked_with_abstraction_result_type(
        SOURCE_BINDING_ADAPTERS,
        Some(&fixture::id("Outcome")),
    )
    .unwrap_or_else(|refusals| panic!("source binding refused: {refusals:#?}"));
    let emitted = emit_checked_abstraction(&document, package);
    let Read::Verified { admitted, .. } = emitted.read() else {
        panic!("strict package read failed: {:?}", emitted.read());
    };
    let bindings = PackageAbstractionBindings::read(&admitted).unwrap();
    let object: CheckedNodeId =
        serde_json::from_value(emitted.object_type("Base")["node_id"].clone()).unwrap();
    let frame: CheckedNodeId =
        serde_json::from_value(emitted.object_type("ConfigVersion")["node_id"].clone()).unwrap();
    let constructor = bindings.constructor(&object).unwrap();
    assert_eq!(
        constructor
            .arguments
            .iter()
            .map(Box::as_ref)
            .collect::<Vec<_>>(),
        ["f", "Base_id"]
    );
    let field = &bindings.object_fields(&object).unwrap()["f"];
    let filament_contract_model::CheckedAbstractionFieldSelector::Getter(getter) = &field.selector
    else {
        panic!("a getter-backed field");
    };
    assert_eq!(getter[1].as_ref(), "balance");
    assert_eq!(
        field.conversion.as_ref().unwrap().inverse[0].as_ref(),
        "from_model"
    );
    let frame = bindings.frame(&frame, "attemptUpdate").unwrap();
    let short_outcome = &frame.outcomes.as_ref().unwrap()[0];
    assert_eq!(short_outcome.tag.as_ref(), "short");
    assert_eq!(
        short_outcome
            .path
            .iter()
            .map(Box::as_ref)
            .collect::<Vec<_>>(),
        ["Err", "Short"]
    );
    let result = frame.result_view.as_ref().unwrap();
    let [short, success] = result.members.as_slice() else {
        panic!("the complete result arm view must survive admission");
    };
    assert_eq!(short.name.as_ref(), "short");
    assert_eq!(short.view.type_id, result.type_id);
    assert!(short.view.members.is_empty());
    assert_eq!(success.name.as_ref(), "success");
    assert_ne!(success.view.type_id, result.type_id);
    assert_eq!(
        frame.type_arguments.as_ref().unwrap()[1][0].as_ref(),
        "Unit"
    );
    assert_eq!(frame.effects.as_ref().unwrap()[0].as_ref(), "version");
    assert_eq!(frame.executor.as_ref().unwrap()[0].as_ref(), "run");

    let (bounds, storage) = crate::emit::tests::execution();
    let items = emitted
        .package
        .checker_record()
        .requirements()
        .keys()
        .cloned()
        .collect::<Vec<_>>();
    let exported =
        fsl_package_read::export::export_bindings(&emitted.package, &items, &bounds, &storage)
            .expect("the export completes");
    let exported_bindings = || {
        exported
            .iter()
            .filter_map(|item| item.as_ref().ok())
            .flat_map(|item| &item.bindings)
    };
    let checked_frame = exported_bindings()
        .find_map(|(key, binding)| match (key, binding) {
            (AbstractionKey::Frame(key), fsl_semantics::check::CheckedBinding::Frame(binding))
                if key.operation.as_str() == "attemptUpdate" =>
            {
                Some(binding.binding())
            }
            _ => None,
        })
        .expect("the operation item retains its frame binding");
    assert_eq!(
        checked_frame.adapters.executor.as_ref().unwrap().as_str(),
        "run"
    );
    assert_eq!(checked_frame.adapters.outcomes.as_ref().unwrap().len(), 2);
    let checked_object = exported_bindings()
        .find_map(|(key, binding)| match (key, binding) {
            (
                AbstractionKey::Object(key),
                fsl_semantics::check::CheckedBinding::Object(binding),
            ) if key == &declaration("ConfigVersion") => Some(binding),
            _ => None,
        })
        .expect("the operation item retains its receiver binding");
    assert_eq!(
        checked_object.adapters.getters[&identifier("version")].as_str(),
        "Version::version"
    );
    let receiver_id: CheckedNodeId =
        serde_json::from_value(emitted.object_type("ConfigVersion")["node_id"].clone()).unwrap();
    let version_view = &bindings.object_fields(&receiver_id).unwrap()["version"].view;
    assert!(version_view.members.is_empty());

    let mut wrong = emitted.wire.clone();
    let relation = wrong["semantic_graph"]["nodes"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["semantic_form"] == "abstraction_relation")
        .unwrap();
    let outcomes = &mut relation["body"]["frames"][0]["outcomes"];
    outcomes[1]["path"] = outcomes[0]["path"].clone();
    let refused = read_v2(
        &jcs(&wrong),
        library(),
        V2ReadLimits::fixture(),
        &emitted.evidence,
    );
    let Read::Refused(crate::read::V2ReadRefusal::Envelope { refusal, .. }) = refused else {
        panic!("the strict reader must reject an overlapping outcome path: {refused:#?}");
    };
    assert_eq!(
        refusal.code,
        filament_contract_model::CheckedPackageRefusalCode::InvalidModelBinding
    );
    assert!(refusal.loci[0]
        .path
        .as_ref()
        .unwrap()
        .as_str()
        .ends_with("/body/frames/0/outcomes/1/path"));
}

#[trace("FSpec-FR-450-AC-13", "FSpec-FR-450-AC-14")]
#[test]
fn source_binding_adapters_refuse_incomplete_or_wrong_model_selections() {
    for (before, after, expected) in [
        ("(f, Base_id)", "(f)", "constructor argument coverage"),
        ("as short", "as success", "outcome tag"),
        ("effects (version)", "effects (other)", "effect"),
    ] {
        let changed = SOURCE_BINDING_ADAPTERS.replace(before, after);
        let refusal = checked_with_abstraction_result_type(&changed, Some(&fixture::id("Outcome")))
            .expect_err("the mutated binding must refuse");
        let cause = single_abstraction_refusal(refusal);
        assert_eq!(cause.cause(), "unpreserved-model-meaning");
        assert!(
            matches!(cause, AbstractionRefusal::InvalidAdapter { component, span: Some(_), .. } if component == expected)
        );
    }

    let wrong_payload =
        SOURCE_BINDING_ADAPTERS.replace(r#"success to "Ok";"#, r#"success to "Ok" means Boolean;"#);
    let refusal =
        checked_with_abstraction_result_type(&wrong_payload, Some(&fixture::id("Outcome")))
            .expect_err("the success payload is Integer");
    let cause = single_abstraction_refusal(refusal);
    assert!(matches!(
        cause,
        AbstractionRefusal::ValueViewTypeMismatch { .. }
    ));

    let nullary_mapping = SOURCE_BINDING_ADAPTERS.replace(
        r#"short to "Short";"#,
        r#"short to "Short" means M::Outcome { success to "Other"; };"#,
    );
    let refusal =
        checked_with_abstraction_result_type(&nullary_mapping, Some(&fixture::id("Outcome")))
            .expect_err("a nullary arm cannot carry nested payload mappings");
    assert!(matches!(
        single_abstraction_refusal(refusal),
        AbstractionRefusal::InvalidAdapter {
            component: "nullary outcome payload",
            span: Some(_),
            ..
        }
    ));
}

#[trace("FSpec-FR-450-AC-13")]
#[test]
fn missing_source_outcome_points_at_the_cases_closing_brace() {
    let changed = SOURCE_BINDING_ADAPTERS.replace(r#" "Err::Short" as short;"#, "\n        ");
    let refused = checked_with_abstraction_result_type(&changed, Some(&fixture::id("Outcome")))
        .expect_err("one branch of the operation's result union is missing");
    let AbstractionRefusal::InvalidAdapter {
        component: "outcome coverage",
        span: Some(span),
        ..
    } = single_abstraction_refusal(refused)
    else {
        panic!("the missing outcome must have a located coverage refusal");
    };
    let source = unit_with_abstraction(&changed);
    let cases = source.find("cases {").expect("the authored cases");
    let closing_brace = cases + source[cases..].find('}').expect("the cases closing brace");
    assert_eq!(span.start..span.end, closing_brace..closing_brace + 1);
}

#[trace("FSpec-FR-451-AC-7")]
#[test]
fn source_binding_duplicate_getters_keep_both_conflicting_selectors_and_spans() {
    for (first_clause, first_path, second_clause, second_path) in [
        (
            r#"f to "first";"#,
            "first",
            r#"f to get "Account::second";"#,
            "Account::second",
        ),
        (
            r#"f to get "Account::first";"#,
            "Account::first",
            r#"f to "second";"#,
            "second",
        ),
        (
            r#"f to get "Account::first";"#,
            "Account::first",
            r#"f to get "Account::second";"#,
            "Account::second",
        ),
    ] {
        let text = format!(
            r#"abstraction Link using v {{ type M::Base to "Account" {{ {first_clause} {second_clause} }}; }}"#,
        );
        let refusal = checked_with_abstraction(&text).expect_err("duplicate model field");
        let cause = single_abstraction_refusal(refusal);
        assert_eq!(cause.cause(), "conflicting-binding");
        let AbstractionRefusal::ConflictingField {
            field,
            first,
            second,
            first_span,
            second_span,
            ..
        } = cause
        else {
            panic!("expected both field entries: {cause:#?}");
        };
        assert_eq!(field.as_str(), "f");
        assert_eq!((first.as_str(), second.as_str()), (first_path, second_path));
        assert_eq!(first_span.end - first_span.start, first_clause.len());
        assert_eq!(second_span.end - second_span.start, second_clause.len());
        assert!(first_span.end < second_span.start);
    }
}

impl Emitted {
    fn read(&self) -> Read {
        read_with(&self.emission, &self.evidence)
    }

    /// The one node of `tag`/`form` that `matches`.
    fn node(&self, tag: &str, form: &str, matches: impl Fn(&Value) -> bool) -> &Value {
        let found: Vec<&Value> = super::owners::node_where(&self.wire, tag, form)
            .into_iter()
            .filter(|node| matches(node))
            .collect();
        let [node] = found[..] else {
            panic!("one {tag}/{form} node: {found:#?}");
        };
        node
    }

    /// The `model`/`object_type` node declared as `suffix`.
    fn object_type(&self, suffix: &str) -> &Value {
        self.node("model", "object_type", |node| {
            node["owner"]["node"] == fixture::id(suffix)
        })
    }

    /// The `relation`/`population` node of the population declared as
    /// `suffix`: the one whose model owner is its declaration's node.
    fn population(&self, suffix: &str) -> &Value {
        self.node("relation", "population", |node| {
            node["owner"]["node"] == fixture::id(suffix)
        })
    }

    /// The package's one relation node.
    fn relation(&self) -> &Value {
        self.node("correspondence", "abstraction_relation", |_| true)
    }
}

/// FR-306-AC-1 (TC-804 step 1): the unit with FR-304-AC-1's relation emits
/// one relation node whose body holds the three bindings the in-process
/// relation holds -- keyed by the object type's, the population's and the
/// operation's nodes, valued by the Rust spellings split into segments -- in
/// FR-451's canonical order, typed by itself, depending on exactly its
/// targets, with one `declaration` occurrence; IR's reader admits the bytes.
#[trace("TC-804", "FR-306-AC-1", "FSpec-FR-451-AC-1")]
#[test]
fn the_relation_is_written_as_one_node_holding_the_three_bindings() {
    let (bounds, storage) = crate::emit::tests::execution();
    let emitted = emit_with_result_type(
        Some(&three_bindings("version")),
        Some("ix://filament/native/Integer"),
    );
    let config = emitted.object_type("ConfigVersion")["node_id"].clone();
    let configs = emitted.population("configs")["node_id"].clone();
    let integer = emitted.node("scalar_type", "integer", |_| true)["node_id"].clone();
    let relation = emitted.relation();

    assert_eq!(
        relation["body"],
        json!({
            "term": "abstraction_relation",
            "objects": [{
                "type": config,
                "rust_type": ["ConfigVersion"],
                "fields": [
                    {"name": "note", "rust_field": "note", "view": {"type": integer, "members": []}},
                    {"name": "version", "rust_field": "version", "view": {"type": integer, "members": []}},
                ],
            }],
            "populations": [{"population": configs, "collection": ["state", "configs"]}],
            "frames": [{
                "context": config,
                "operation": "attemptUpdate",
                "function": ["update"],
                "receiver": "self",
                "parameters": [
                    {"name": "m", "rust_parameter": "limit", "view": {"type": integer, "members": []}},
                    {"name": "n", "rust_parameter": "count", "view": {"type": integer, "members": []}},
                ],
                "result_view": {"type": integer, "members": []},
            }],
        })
    );
    let mut targets = vec![config, configs, integer];
    let graph =
        crate::wire_id::WireGraph::of_package_value(&emitted.wire, &bounds, &storage).unwrap();
    targets.sort_by_key(|value| graph.key_of_value(value, &bounds, &storage).unwrap());
    assert_eq!(relation["dependencies"], json!(targets));
    assert_eq!(relation["semantic_type"], relation["node_id"]);
    assert_eq!(
        relation["occurrences"],
        json!([{"role": "declaration", "ordinal": 0}])
    );
    assert!(
        matches!(emitted.read(), Read::Verified { .. }),
        "{:?}",
        emitted.read()
    );
}

/// FR-450/451/307: source meanings survive strict package admission and the
/// per-item export carries the identical complete identity/rename map.
#[trace("FSpec-FR-450-AC-8", "FSpec-FR-451-AC-1", "FR-306-AC-1", "FR-307-AC-5")]
#[test]
fn source_value_views_round_trip_through_strict_read_and_item_export() {
    let (bounds, storage) = crate::emit::tests::execution();
    let emitted = emit_source_abstraction();
    let source_relation = emitted
        .package
        .abstraction()
        .expect("the source relation is retained");
    let source_views = source_relation
        .value_views(&AbstractionKey::Object(declaration("ConfigVersion")))
        .expect("the source object views are retained");
    let metadata_type = &source_views.fields[&identifier("note")].type_node;
    assert_eq!(
        emitted
            .package
            .checker_record()
            .source_value_members(metadata_type)
            .map(|members| members.len()),
        Some(2),
        "the selected external record retains its effective member types"
    );
    let read = emitted.read();
    assert!(
        matches!(read, Read::Verified { .. }),
        "{read:#?}\nfields={:#?}\ndependencies={:#?}",
        emitted.relation()["body"]["objects"][0]["fields"],
        emitted.relation()["dependencies"]
    );
    let admitted = match read {
        Read::Verified { admitted, .. } => admitted,
        other => panic!("strict reader admitted the package: {other:#?}"),
    };
    let admitted_bindings = PackageAbstractionBindings::read(&admitted)
        .expect("strict reader retains typed abstraction views");
    let selected_object: CheckedNodeId =
        serde_json::from_value(emitted.object_type("ConfigVersion")["node_id"].clone())
            .expect("the selected object node id is typed");
    let selected_base: CheckedNodeId =
        serde_json::from_value(emitted.object_type("Base")["node_id"].clone())
            .expect("the referenced model identity node id is typed");
    let admitted_fields = admitted_bindings
        .object_fields(&selected_object)
        .expect("the strict-read package retains the selected object binding");
    let strict_note = &admitted_fields["note"].view;
    assert_eq!(
        strict_note.members.len(),
        2,
        "wire={:#?}; admitted_fields={:#?}",
        emitted.relation()["body"]["objects"][0]["fields"],
        admitted_fields
    );
    assert_eq!(strict_note.members[0].name.as_ref(), "member");
    assert_eq!(strict_note.members[0].rust_name.as_ref(), "base_field");
    assert_eq!(strict_note.members[0].view.members.len(), 0);
    assert_eq!(strict_note.members[1].name.as_ref(), "other");
    assert_eq!(strict_note.members[1].rust_name.as_ref(), "other");
    let strict_pointer = &admitted_fields["link"].view;
    assert!(strict_pointer.members.is_empty());
    assert!(admitted.structural_key(&strict_pointer.type_id).is_some());
    let pointer_node = admitted
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == strict_pointer.type_id)
        .expect("the checked pointer value type is retained");
    assert!(
        pointer_node
            .dependencies
            .iter()
            .any(|dependency| dependency == &selected_base),
        "the checked reference identity points at the selected Base type"
    );
    let strict_frame = admitted_bindings
        .frame(&selected_object, "attemptUpdate")
        .expect("the strict-read package retains the selected frame");
    assert!(strict_frame.result_view.is_some());
    assert_eq!(
        strict_frame.result_view.as_ref().unwrap().members[0]
            .rust_name
            .as_ref(),
        "base_field"
    );
    let items = emitted
        .package
        .checker_record()
        .requirements()
        .keys()
        .cloned()
        .collect::<Vec<_>>();
    let results =
        fsl_package_read::export::export_bindings(&emitted.package, &items, &bounds, &storage)
            .expect("an uncancelled export walk");
    let mut object_view = None;
    let mut frame_view = None;
    for result in &results {
        let Ok(bound) = result else { continue };
        for (key, views) in &bound.value_views {
            match key {
                AbstractionKey::Object(_) => object_view = Some(views),
                AbstractionKey::Frame(_) => frame_view = Some(views),
                AbstractionKey::Population(_) | AbstractionKey::Relationship(_) => {}
            }
        }
    }
    let views = object_view.expect("an item exports the object view");
    let fields = &views.fields;
    assert_eq!(fields.len(), 11);
    assert_eq!(fields[&identifier("note")].members.len(), 2);
    assert_eq!(
        fields[&identifier("note")].members["member"]
            .rust_name
            .as_str(),
        "base_field"
    );
    assert_eq!(
        fields[&identifier("note")].members["other"]
            .rust_name
            .as_str(),
        "other"
    );
    assert_eq!(
        fields[&identifier("note")].members["member"]
            .view
            .members
            .len(),
        0
    );
    assert!(views.fields[&identifier("link")].members.is_empty());
    assert!(views.fields[&identifier("version")].members.is_empty());
    assert!(views.fields[&identifier("ready")].members.is_empty());
    assert!(views.fields[&identifier("bounded")].members.is_empty());
    assert!(views.fields[&identifier("amount")].members.is_empty());
    assert!(views.fields[&identifier("measure")].members.is_empty());
    assert!(views.fields[&identifier("title")].members.is_empty());
    assert!(views.fields[&identifier("members")].members.is_empty());
    assert!(views.fields[&identifier("history")].members.is_empty());
    assert_eq!(views.fields[&identifier("status")].members.len(), 2);
    assert_eq!(
        views.fields[&identifier("status")].members["ready"]
            .rust_name
            .as_str(),
        "active"
    );
    assert_eq!(
        views.fields[&identifier("status")].members["inactive"]
            .rust_name
            .as_str(),
        "inactive_rust"
    );
    let result = frame_view
        .and_then(|views| views.result.as_ref())
        .expect("the frame result view is exported");
    assert_eq!(result.members["member"].rust_name.as_str(), "base_field");
}

/// Identity fields and relationship extents survive checking, package writing,
/// strict reading, and the public abstraction binding view.
#[trace("FSpec-FR-451-AC-11", "FSpec-FR-451-AC-12")]
#[test]
fn source_identity_and_relationship_extent_round_trip_through_checked_package() {
    let emitted = emit_source_abstraction_text(
        r#"abstraction RustLink using v {
            type M::ConfigVersion to "Version" identity field "stable_id" {
                version to "version";
                note to "note" means M::Metadata { member to "member"; };
            };
            type M::Base to "Base" { f to "f"; };
            population M::configs to "state::configs";
            relationship M::owns to "state::owns" {
                source field "owner";
                target field "base";
                source_position field "owner_index";
                target_position field "base_index";
            };
            operation M::ConfigVersion::attemptUpdate to "update" receiver "self" (
                n to "count" means Integer, m to "limit" means Integer
            ) result means M::Metadata { member to "base_field"; };
        }"#,
    );
    let relation = emitted.relation();
    let objects = relation["body"]["objects"].as_array().unwrap();
    let config = objects
        .iter()
        .find(|object| object["type"] == emitted.object_type("ConfigVersion")["node_id"])
        .expect("ConfigVersion object binding");
    assert_eq!(config["identity"]["field"], "stable_id");

    let relationships = relation["body"]["relationships"].as_array().unwrap();
    assert_eq!(relationships.len(), 1);
    let relationship = &relationships[0];
    assert_eq!(relationship["collection"], json!(["state", "owns"]));
    assert_eq!(relationship["source"], "owner");
    assert_eq!(relationship["target"], "base");
    assert_eq!(relationship["source_position"], "owner_index");
    assert_eq!(relationship["target_position"], "base_index");

    let admitted = match emitted.read() {
        Read::Verified { admitted, .. } => admitted,
        other => panic!("the written package is strictly readable: {other:#?}"),
    };
    let bindings = PackageAbstractionBindings::read(&admitted).expect("abstraction bindings");
    let object_id: CheckedNodeId = serde_json::from_value(config["type"].clone()).unwrap();
    assert_eq!(
        bindings
            .object_identity(&object_id)
            .map(|identity| identity.field.as_ref()),
        Some("stable_id")
    );
    let relationship_id: CheckedNodeId =
        serde_json::from_value(relationship["relationship"].clone()).unwrap();
    let binding = bindings
        .relationship(&relationship_id)
        .expect("relationship extent binding retained");
    assert_eq!(
        binding
            .collection
            .iter()
            .map(AsRef::as_ref)
            .collect::<Vec<_>>(),
        ["state", "owns"]
    );
    assert_eq!(binding.source.as_ref(), "owner");
    assert_eq!(binding.target.as_ref(), "base");
    assert_eq!(binding.source_position.as_deref(), Some("owner_index"));
    assert_eq!(binding.target_position.as_deref(), Some("base_index"));
}

/// Ordered relationship ends cannot omit their position selectors.
#[trace("FSpec-FR-451-AC-12")]
#[test]
fn source_relationship_extent_requires_positions_for_ordered_ends() {
    let refusals = checked_with_abstraction(
        r#"abstraction RustLink using v {
            type M::ConfigVersion to "Version" { version to "version"; };
            type M::Base to "Base" { f to "f"; };
            population M::configs to "state::configs";
            relationship M::owns to "state::owns" {
                source field "owner";
                target field "base";
            };
        }"#,
    )
    .expect_err("ordered model ends require source and target positions");
    assert!(
        format!("{refusals:?}").contains("MissingRelationshipSelector(\"source_position\")"),
        "{refusals:?}"
    );
}

/// Relationship selector omissions and malformed combinations refuse at the
/// authored binding, including positions that do not match end ordering.
#[trace("FSpec-FR-450-AC-12")]
#[test]
fn source_relationship_selector_refusals_cover_ac12() {
    enum Expected {
        Malformed(MalformedEntry),
        InvalidRustField(&'static str),
    }

    let cases = [
        (
            "missing source endpoint",
            "target field \"base\"; source_position field \"owner_index\"; target_position field \"base_index\";",
            None,
            "M::owns",
            Expected::Malformed(MalformedEntry::MissingRelationshipSelector("source")),
        ),
        (
            "missing target endpoint",
            "source field \"owner\"; source_position field \"owner_index\"; target_position field \"base_index\";",
            None,
            "M::owns",
            Expected::Malformed(MalformedEntry::MissingRelationshipSelector("target")),
        ),
        (
            "repeated source endpoint",
            "source field \"owner\"; source field \"owner_again\"; target field \"base\"; source_position field \"owner_index\"; target_position field \"base_index\";",
            None,
            "M::owns",
            Expected::Malformed(MalformedEntry::DuplicateRelationshipSelector("source")),
        ),
        (
            "repeated target endpoint",
            "source field \"owner\"; target field \"base\"; target field \"base_again\"; source_position field \"owner_index\"; target_position field \"base_index\";",
            None,
            "M::owns",
            Expected::Malformed(MalformedEntry::DuplicateRelationshipSelector("target")),
        ),
        (
            "duplicate position selector",
            "source field \"owner\"; target field \"base\"; source_position field \"owner_index\"; source_position field \"owner_index_again\"; target_position field \"base_index\";",
            None,
            "M::owns",
            Expected::Malformed(MalformedEntry::DuplicateRelationshipSelector("source_position")),
        ),
        (
            "position on unordered source end",
            "source field \"owner\"; target field \"base\"; source_position field \"owner_index\"; target_position field \"base_index\";",
            Some((false, true)),
            "M::owns",
            Expected::Malformed(MalformedEntry::UnexpectedRelationshipPosition("source_position")),
        ),
        (
            "malformed Rust field spelling",
            "source field \"bad-name\"; target field \"base\"; source_position field \"owner_index\"; target_position field \"base_index\";",
            None,
            "M::owns",
            Expected::InvalidRustField("bad-name"),
        ),
        (
            "wrong-kind relationship target",
            "source field \"owner\"; target field \"base\"; source_position field \"owner_index\"; target_position field \"base_index\";",
            None,
            "M::ConfigVersion",
            Expected::Malformed(MalformedEntry::NotARelationship),
        ),
    ];

    for (label, selectors, order, name, expected) in cases {
        let source = relationship_source(name, selectors);
        let result = match order {
            Some((source_ordered, target_ordered)) => {
                checked_with_abstraction_relationship_order(&source, source_ordered, target_ordered)
            }
            None => checked_with_abstraction(&source),
        };
        let cause =
            single_abstraction_refusal(result.expect_err("the selector shape is inadmissible"));
        match expected {
            Expected::Malformed(expected) => assert!(
                matches!(&cause, AbstractionRefusal::MalformedDeclaration { entry, .. } if entry == &expected),
                "{label}: {cause:#?}"
            ),
            Expected::InvalidRustField(expected) => assert!(
                matches!(&cause, AbstractionRefusal::InvalidRustSpelling { segment, .. } if segment.as_str() == expected),
                "{label}: {cause:#?}"
            ),
        }
    }
}

/// FSpec FR-353/FR-450: absent required views and incompatible or unstable pointer
/// meanings refuse with source-directed correction text.
#[trace("FSpec-FR-353-AC-7", "FSpec-FR-450-AC-8", "FSpec-FR-450-AC-9")]
#[test]
fn source_value_view_required_wrong_and_unstable_pointer_meanings_refuse_with_corrections() {
    let cases = [
        (
            "missing means on renamed integer field",
            r#"abstraction Bad using v { type M::ConfigVersion to "Version" { version to "version_field"; }; }"#,
            "MissingRequiredValueView",
            "insert `means Integer` at this field",
        ),
        (
            "wrong record meaning",
            r#"abstraction Bad using v { type M::ConfigVersion to "Version" { note to "note" means Integer; }; }"#,
            "ValueViewTypeMismatch",
            "use `means` with the field, parameter, or result's declared FSL type",
        ),
        (
            "bounded integer is not an unbounded integer",
            r#"abstraction Bad using v { type M::ConfigVersion to "Version" { version to "version" means Int[0, 9]; }; }"#,
            "ValueViewTypeMismatch",
            "use `means` with the field, parameter, or result's declared FSL type",
        ),
        (
            "pointer without stable object identity",
            r#"abstraction Bad using v { type M::ConfigVersion to "Version" { link to "link" means Reference<M::Metadata>; }; }"#,
            "ValueViewTypeMismatch",
            "use `means` with the field, parameter, or result's declared FSL type",
        ),
        (
            "missing pointer identity meaning",
            r#"abstraction Bad using v { type M::ConfigVersion to "Version" { link to "link"; }; }"#,
            "MissingRequiredValueView",
            "insert `means Reference<M::Base>` at this field",
        ),
    ];
    for (case, source, refusal, correction) in cases {
        let refusals = checked_with_abstraction(source).expect_err(case);
        let detail = format!("{refusals:?}");
        assert!(detail.contains(refusal), "{case}: {detail}");
        assert!(detail.contains(correction), "{case}: {detail}");
        if case == "missing means on renamed integer field" {
            let refusal = &refusals[0];
            assert_eq!(refusal.cause.code(), Code::InvalidModelBinding);
            assert_eq!(refusal.cause.cause(), Some("unpreserved-model-meaning"));
            let CheckCause::Abstraction(abstraction) = refusal.cause.as_ref() else {
                panic!("missing view keeps its typed abstraction refusal")
            };
            let fsl_semantics::check::AbstractionRefusal::MissingRequiredValueView {
                member,
                span,
                correction,
                ..
            } = abstraction.as_ref()
            else {
                panic!("missing renamed integer has the required-value-view cause")
            };
            assert_eq!(member.as_str(), "version");
            assert_eq!(span.end - span.start, "version".len());
            assert_eq!(correction, "insert `means Integer` at this field");
            assert!(format!("{refusal}").contains("means Integer"));
        }
    }
}

/// Identity meanings need no `means`; a non-unit result still gets a complete
/// identity view in the strict package body.
#[trace("FSpec-FR-450-AC-8", "FSpec-FR-451-AC-1", "FR-306-AC-1")]
#[test]
fn source_value_view_identity_integer_record_enum_and_boolean_need_no_means() {
    let (bounds, storage) = crate::emit::tests::execution();
    let emitted = emit_source_abstraction_text(
        r#"abstraction Identity using v {
            type M::ConfigVersion to "Version" {
                version to "version";
                note to "note";
                ready to "ready";
                status to "status";
            };
            operation M::ConfigVersion::attemptUpdate to "update" receiver "self" (
                n to "n",
                m to "m"
            );
            population M::configs to "state::configs";
        }"#,
    );
    let read = emitted.read();
    assert!(matches!(read, Read::Verified { .. }), "{read:#?}");
    let frame = &emitted.relation()["body"]["frames"][0];
    assert!(!frame["result_view"].is_null());
    let items = emitted
        .package
        .checker_record()
        .requirements()
        .keys()
        .cloned()
        .collect::<Vec<_>>();
    let exports =
        fsl_package_read::export::export_bindings(&emitted.package, &items, &bounds, &storage)
            .expect("an uncancelled export walk");
    let object_views = exports
        .iter()
        .filter_map(|result| result.as_ref().ok())
        .flat_map(|bound| bound.value_views.iter())
        .find_map(|(key, views)| matches!(key, AbstractionKey::Object(_)).then_some(views))
        .expect("the item exports the identity value views");
    let status = &object_views.fields[&identifier("status")];
    assert_eq!(status.members.len(), 2);
    assert_eq!(status.members["ready"].rust_name.as_str(), "ready");
    assert_eq!(status.members["inactive"].rust_name.as_str(), "inactive");
}

/// A renamed integer parameter and a text result need the exact typed meaning
/// correction at their source member loci.
#[trace("FSpec-FR-450-AC-8", "FSpec-FR-353-AC-7")]
#[test]
fn source_value_view_missing_parameter_and_result_report_exact_corrections() {
    let parameter_source = r#"abstraction Bad using v {
        type M::ConfigVersion to "Version" {
            version to "version"; note to "note";
        };
        operation M::ConfigVersion::attemptUpdate to "update" receiver "self" (
            n to "count", m to "m"
        );
    }"#;
    let parameter_refusals = checked_with_abstraction(parameter_source)
        .expect_err("renamed integer parameter needs its identity type stated");
    let parameter_refusal = &parameter_refusals[0];
    assert_eq!(parameter_refusal.cause.code(), Code::InvalidModelBinding);
    assert_eq!(
        parameter_refusal.cause.cause(),
        Some("unpreserved-model-meaning")
    );
    let CheckCause::Abstraction(abstraction) = parameter_refusal.cause.as_ref() else {
        panic!("parameter missing view has an abstraction refusal")
    };
    let fsl_semantics::check::AbstractionRefusal::MissingRequiredValueView {
        member,
        span,
        correction,
        ..
    } = abstraction.as_ref()
    else {
        panic!("parameter missing view has the required-value-view cause")
    };
    assert_eq!(member.as_str(), "n");
    assert_eq!(span.end - span.start, "n".len());
    assert_eq!(correction, "insert `means Integer` at this parameter");
    assert!(format!("{parameter_refusal}").contains("means Integer"));

    let result_source = r#"abstraction Bad using v {
        type M::ConfigVersion to "Version" {
            version to "version"; note to "note";
        };
        operation M::ConfigVersion::attemptUpdate to "update" receiver "self" (
            n to "n", m to "m"
        );
    }"#;
    let title = fixture::id("Title");
    let result_refusals = checked_with_abstraction_result_type(result_source, Some(&title))
        .expect_err("text result needs its profile meaning stated");
    let result_refusal = &result_refusals[0];
    assert_eq!(result_refusal.cause.code(), Code::InvalidModelBinding);
    assert_eq!(
        result_refusal.cause.cause(),
        Some("unpreserved-model-meaning")
    );
    let CheckCause::Abstraction(abstraction) = result_refusal.cause.as_ref() else {
        panic!("result missing view has an abstraction refusal")
    };
    let fsl_semantics::check::AbstractionRefusal::MissingRequiredValueView {
        member,
        correction,
        ..
    } = abstraction.as_ref()
    else {
        panic!("result missing view has the required-value-view cause")
    };
    assert_eq!(member.as_str(), "result");
    assert_eq!(
        correction,
        "insert `result means Text[1, 8; nfc]` in this operation"
    );
    assert!(format!("{result_refusal}").contains("result means Text[1, 8; nfc]"));
}

/// Programmatic Frame and FrameWithViews bindings derive a typed result view
/// when the operation returns a non-unit value and the caller omitted one.
#[trace("FSpec-FR-451-AC-1", "FR-306-AC-1")]
#[test]
fn programmatic_frame_bindings_emit_default_nonunit_result_views() {
    let frame_key = OperationKey {
        declaring: declaration("ConfigVersion"),
        operation: identifier("attemptUpdate"),
    };
    let with_views = AuthoredBinding::FrameWithViews {
        key: frame_key,
        value: FrameBinding {
            adapters: Default::default(),
            function: RustPath::new("update"),
            receiver: RustReceiver::SelfValue,
            parameters: BTreeMap::from([
                (identifier("n"), RustParameter::new("count")),
                (identifier("m"), RustParameter::new("limit")),
            ]),
        },
        views: BindingValueViews::default(),
    };
    for frame in [attempt_update("update"), with_views] {
        let bindings = vec![config_object("version_field"), configs_population(), frame];
        let emitted = emit_with_result_type(Some(&bindings), Some("ix://filament/native/Integer"));
        let read = emitted.read();
        assert!(matches!(read, Read::Verified { .. }), "{read:#?}");
        assert!(!emitted.relation()["body"]["frames"][0]["result_view"].is_null());
    }
}

/// Public typed bindings are checked against the same retained field,
/// parameter, result, and recursive member types as source-authored views.
#[trace("FSpec-FR-451-AC-1", "FR-306-AC-1")]
#[test]
fn public_value_views_validate_selected_types_and_members() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (_, package) = linked();
    let graph = package.checker_record();
    let object_node = package
        .checked()
        .object_nodes()
        .get(&declaration("ConfigVersion"))
        .expect("the fixture object node is checked");
    let field_type = graph
        .source_value_member_node(object_node, "version")
        .expect("the fixture field type is retained")
        .clone();
    let object_binding = || AuthoredBinding::ObjectWithViews {
        key: declaration("ConfigVersion"),
        value: ObjectBinding {
            adapters: Default::default(),
            rust_type: RustPath::new("ConfigVersion"),
            identity: None,
            fields: BTreeMap::from([(identifier("version"), RustField::new("version"))]),
        },
        views: BTreeMap::from([(
            identifier("version"),
            ValueView {
                type_node: field_type.clone(),
                members: BTreeMap::new(),
            },
        )]),
    };
    let checked = graph
        .check_abstraction(&[object_binding()], &bounds, &storage)
        .expect("a view with the selected field type is accepted");
    assert_eq!(
        checked
            .value_views(&AbstractionKey::Object(declaration("ConfigVersion")))
            .expect("the typed field view is retained")
            .fields[&identifier("version")]
            .type_node,
        field_type
    );

    let wrong_type = crate::emit::tests::node_key(
        "wrong-package",
        vec![PathSegment::Text("wrong-type".to_owned())],
        0,
    );
    let wrong_field = AuthoredBinding::ObjectWithViews {
        key: declaration("ConfigVersion"),
        value: ObjectBinding {
            adapters: Default::default(),
            rust_type: RustPath::new("ConfigVersion"),
            identity: None,
            fields: BTreeMap::from([(identifier("version"), RustField::new("version"))]),
        },
        views: BTreeMap::from([(
            identifier("version"),
            ValueView {
                type_node: wrong_type.clone(),
                members: BTreeMap::new(),
            },
        )]),
    };
    assert!(matches!(
        graph.check_abstraction(&[wrong_field], &bounds, &storage),
        Err(refusals) if matches!(refusals.as_slice(), [fsl_semantics::check::AbstractionRefusal::ValueViewTypeMismatch { .. }])
    ));

    let (_, result_package) =
        checked_with_abstraction_result_type("", Some("ix://filament/native/Integer"))
            .expect("the fixture has a non-unit operation result");
    let result_graph = result_package.checker_record();
    let result_frame = result_package
        .checked()
        .object_nodes()
        .get(&declaration("ConfigVersion"))
        .and_then(|object| result_graph.source_result_node(object, "attemptUpdate"))
        .expect("the operation result type is retained");
    assert_ne!(result_frame, &wrong_type);
    let AuthoredBinding::Frame { key, value } = attempt_update("update") else {
        unreachable!("the helper constructs a legacy Frame")
    };
    let wrong_result = AuthoredBinding::FrameWithViews {
        key,
        value,
        views: BindingValueViews {
            result: Some(ValueView {
                type_node: wrong_type,
                members: BTreeMap::new(),
            }),
            ..BindingValueViews::default()
        },
    };
    assert!(matches!(
        result_graph.check_abstraction(&[wrong_result], &bounds, &storage),
        Err(refusals) if matches!(refusals.as_slice(), [fsl_semantics::check::AbstractionRefusal::ValueViewTypeMismatch { .. }])
    ));

    let emitted = emit_source_abstraction();
    let package = emitted.package;
    let object_key = AbstractionKey::Object(declaration("ConfigVersion"));
    let mut note = package
        .abstraction()
        .and_then(|relation| relation.value_views(&object_key))
        .expect("source views include the nested record")
        .fields[&identifier("note")]
        .clone();
    let matching_nested = AuthoredBinding::ObjectWithViews {
        key: declaration("ConfigVersion"),
        value: ObjectBinding {
            adapters: Default::default(),
            rust_type: RustPath::new("ConfigVersion"),
            identity: None,
            fields: BTreeMap::from([
                (identifier("version"), RustField::new("version_field")),
                (identifier("note"), RustField::new("note")),
            ]),
        },
        views: BTreeMap::from([(identifier("note"), note.clone())]),
    };
    package
        .checker_record()
        .check_abstraction(&[matching_nested], &bounds, &storage)
        .expect("a matching nested record/member map is accepted");
    let copied = note.members["member"].clone();
    note.members.insert("missingMember".to_owned(), copied);
    let unknown_nested = AuthoredBinding::ObjectWithViews {
        key: declaration("ConfigVersion"),
        value: ObjectBinding {
            adapters: Default::default(),
            rust_type: RustPath::new("ConfigVersion"),
            identity: None,
            fields: BTreeMap::from([
                (identifier("version"), RustField::new("version_field")),
                (identifier("note"), RustField::new("note")),
            ]),
        },
        views: BTreeMap::from([(identifier("note"), note)]),
    };
    assert!(matches!(
        package.checker_record().check_abstraction(&[unknown_nested], &bounds, &storage),
        Err(refusals) if matches!(
            refusals.as_slice(),
            [fsl_semantics::check::AbstractionRefusal::MalformedDeclaration {
                entry: fsl_semantics::check::MalformedEntry::UnknownValueMember(member),
                ..
            }] if member.as_str() == "missingMember"
        )
    ));

    let mut status = package
        .abstraction()
        .and_then(|relation| relation.value_views(&object_key))
        .expect("source views include the nested enum")
        .fields[&identifier("status")]
        .clone();
    let copied_case = status.members.values().next().unwrap().clone();
    status.members.insert("missingCase".to_owned(), copied_case);
    let unknown_enum = AuthoredBinding::ObjectWithViews {
        key: declaration("ConfigVersion"),
        value: ObjectBinding {
            adapters: Default::default(),
            rust_type: RustPath::new("ConfigVersion"),
            identity: None,
            fields: BTreeMap::from([(identifier("status"), RustField::new("status"))]),
        },
        views: BTreeMap::from([(identifier("status"), status)]),
    };
    assert!(matches!(
        package.checker_record().check_abstraction(&[unknown_enum], &bounds, &storage),
        Err(refusals) if matches!(
            refusals.as_slice(),
            [fsl_semantics::check::AbstractionRefusal::MalformedDeclaration {
                entry: fsl_semantics::check::MalformedEntry::UnknownValueMember(member),
                ..
            }] if member.as_str() == "missingCase"
        )
    ));
}

/// An explicit rename cannot collide with a synthesized identity member.
#[trace("FSpec-FR-450-AC-8")]
#[test]
fn source_value_view_rejects_explicit_rename_to_an_identity_member() {
    let source = r#"abstraction Bad using v {
        type M::ConfigVersion to "Version" {
            version to "version" means Integer;
            note to "note" means M::Metadata { member to "other"; };
        };
        population M::configs to "state::configs";
        operation M::ConfigVersion::attemptUpdate to "update" receiver "self" (
            n to "n" means Integer, m to "m" means Integer
        ) result means Integer;
    }"#;
    let refusals = checked_with_abstraction(source)
        .expect_err("`member` renamed to `other` collides with synthesized `other`");
    let refusal = &refusals[0];
    assert_eq!(refusal.cause.code(), Code::InvalidModelBinding);
    assert_eq!(refusal.cause.cause(), Some("conflicting-binding"));
    let CheckCause::Abstraction(abstraction) = refusal.cause.as_ref() else {
        panic!("duplicate Rust target has an abstraction refusal")
    };
    let fsl_semantics::check::AbstractionRefusal::ConflictingValueMember {
        first,
        second,
        rust_name,
        first_span,
        second_span,
        ..
    } = abstraction.as_ref()
    else {
        panic!("duplicate Rust target has its typed refusal")
    };
    assert_eq!(first, "member");
    assert_eq!(second, "other");
    assert_eq!(rust_name, "other");
    assert!(first_span.start < first_span.end);
    assert!(second_span.start < second_span.end);
}

/// Tuple view positions use canonical decimal keys and Rust tuple-field names.
#[trace("FSpec-FR-450-AC-8", "FR-306-AC-1", "FR-307-AC-5")]
#[test]
fn source_value_view_accepts_tuple_positions_as_rust_fields() {
    let (bounds, storage) = crate::emit::tests::execution();
    let emitted = emit_source_abstraction_text(
        r#"abstraction TupleLink using v {
            type M::ConfigVersion to "Version" {
                tuple to "tuple" means M::Pair { 0 to "0"; 1 to "1"; };
            };
            population M::configs to "state::configs";
            operation M::ConfigVersion::attemptUpdate to "update" receiver "self" (
                n to "n" means Integer, m to "m" means Integer
            ) result means M::Metadata { member to "member"; other to "other"; };
        }"#,
    );
    let read = emitted.read();
    assert!(matches!(read, Read::Verified { .. }), "{read:#?}");
    let items = emitted
        .package
        .checker_record()
        .requirements()
        .keys()
        .cloned()
        .collect::<Vec<_>>();
    let exports =
        fsl_package_read::export::export_bindings(&emitted.package, &items, &bounds, &storage)
            .expect("an uncancelled export walk");
    let object_views = exports
        .iter()
        .filter_map(|result| result.as_ref().ok())
        .flat_map(|bound| bound.value_views.iter())
        .find_map(|(key, views)| matches!(key, AbstractionKey::Object(_)).then_some(views))
        .expect("the item exports the tuple view");
    let tuple = &object_views.fields[&identifier("tuple")];
    assert_eq!(tuple.members["0"].rust_name.as_str(), "0");
    assert_eq!(tuple.members["1"].rust_name.as_str(), "1");
}

/// Named record members require Rust identifiers, not tuple-field indices.
#[trace("FSpec-FR-450-AC-8")]
#[test]
fn source_value_view_requires_rust_identifiers_for_named_record_members() {
    let record_source = r#"abstraction Bad using v {
        type M::ConfigVersion to "Version" {
            note to "note" means M::Metadata { member to "0"; };
        };
        population M::configs to "state::configs";
        operation M::ConfigVersion::attemptUpdate to "update" receiver "self" (
            n to "n" means Integer, m to "m" means Integer
        ) result means Integer;
    }"#;
    let refusals = checked_with_abstraction(record_source)
        .expect_err("a named record target is a Rust identifier, not tuple index syntax");
    let CheckCause::Abstraction(abstraction) = refusals[0].cause.as_ref() else {
        panic!("invalid record rust name has an abstraction refusal")
    };
    let fsl_semantics::check::AbstractionRefusal::InvalidRustSpelling {
        segment,
        span: Some(span),
        ..
    } = abstraction.as_ref()
    else {
        panic!("invalid record rust name has an invalid spelling refusal")
    };
    assert_eq!(segment, "0");
    assert!(span.start < span.end);
}

/// FSpec FR-451: a relation read from two `abstraction` declarations is one
/// node with a `declaration` occurrence for each, ordinals in source order.
#[trace("FR-306-AC-1", "FSpec-FR-451-AC-1")]
#[test]
fn a_relation_read_from_two_declarations_has_an_occurrence_for_each() {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_semantic_value::location::{
        ExpressionLocation as Location, ExpressionOwner as Origin,
    };

    let (_, mut package) = linked();
    let site = |name: &str| {
        Location::root(Origin::TypeDeclaration {
            name: name.to_owned(),
        })
    };
    package
        .bind_abstraction_at(
            &three_bindings("version"),
            vec![site("first"), site("second")],
            &bounds,
            &storage,
        )
        .expect("the relation checks");
    let source = package.checker_record().source().clone();
    let emission = emit_package(&package, move |_| {
        Some(SourceRegion::new(source.clone(), 0, 1).expect("a nonempty region"))
    })
    .expect("the package emits");
    let wire = wire(&emission);
    let [relation] = super::owners::node_where(&wire, "correspondence", "abstraction_relation")[..]
    else {
        panic!("one relation node");
    };
    assert_eq!(
        relation["occurrences"],
        json!([
            {"role": "declaration", "ordinal": 0},
            {"role": "declaration", "ordinal": 1},
        ])
    );
}

/// TC-804 step 1: a package that declares no relation holds no relation node.
#[test]
fn a_package_with_no_relation_writes_no_relation_node() {
    let emitted = emit_with(None);
    assert!(
        super::owners::node_where(&emitted.wire, "correspondence", "abstraction_relation")
            .is_empty()
    );
    assert!(super::owners::node_where(&emitted.wire, "relation", "population").is_empty());
    assert!(matches!(emitted.read(), Read::Verified { .. }));
}

/// FR-306-AC-2 (TC-804 step 2): an unchanged recompile gives an equal
/// relation node id and body. Changing an `ObjectBinding` field's
/// `RustField` keeps the node id, writes the new spelling in that type's
/// `objects` entry, and the changed package reads back.
#[trace("TC-804", "FR-306-AC-2", "FSpec-FR-451-AC-1")]
#[test]
fn a_rebinding_changes_the_relation_body() {
    let first = emit_with(Some(&three_bindings("version")));
    let again = emit_with(Some(&three_bindings("version")));
    let integer = first.node("scalar_type", "integer", |_| true)["node_id"].clone();
    assert_eq!(first.relation()["node_id"], again.relation()["node_id"]);
    assert_eq!(first.relation()["body"], again.relation()["body"]);

    let rebound = emit_with(Some(&three_bindings("revision")));
    assert_eq!(first.relation()["node_id"], rebound.relation()["node_id"]);
    assert_ne!(first.relation()["body"], rebound.relation()["body"]);
    let bound_fields = |emitted: &Emitted| {
        let objects = emitted.relation()["body"]["objects"]
            .as_array()
            .expect("the objects");
        let [object] = &objects[..] else {
            panic!("one objects entry: {objects:?}");
        };
        assert_eq!(
            object["type"],
            emitted.object_type("ConfigVersion")["node_id"]
        );
        object["fields"].clone()
    };
    assert_eq!(
        bound_fields(&first),
        json!([
            {"name": "note", "rust_field": "note", "view": {"type": integer, "members": []}},
            {"name": "version", "rust_field": "version", "view": {"type": integer, "members": []}},
        ])
    );
    assert_eq!(
        bound_fields(&rebound),
        json!([
            {"name": "note", "rust_field": "note", "view": {"type": integer, "members": []}},
            {"name": "version", "rust_field": "revision", "view": {"type": integer, "members": []}},
        ])
    );
    assert!(
        matches!(rebound.read(), Read::Verified { .. }),
        "{:?}",
        rebound.read()
    );
}

/// FR-304 AC-6 refuses an empty Rust path segment while binding, before
/// emission can attempt to encode it.
#[test]
#[trace("FR-304-AC-6", "TC-801")]
fn a_rust_path_with_an_empty_segment_refuses_binding() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (_, mut package) = linked();
    let mut bindings = three_bindings("version");
    bindings[2] = attempt_update("update::");
    let refusals = package
        .bind_abstraction(&bindings, &bounds, &storage)
        .expect_err("the empty path segment refuses at binding");
    assert!(matches!(
        refusals.as_slice(),
        [fsl_semantics::check::AbstractionRefusal::InvalidRustSpelling {
            segment,
            span: None,
            ..
        }] if segment.is_empty()
    ));
    assert_eq!(
        refusals[0].code(),
        fsl_foundation::Code::InvalidModelBinding
    );
    assert_eq!(refusals[0].cause(), "malformed-declaration");
}

/// The `occurrences` of each relation node of `emission`.
fn relation_occurrences(emission: &Emission) -> Vec<Value> {
    let wire = wire(emission);
    super::owners::node_where(&wire, "correspondence", "abstraction_relation")
        .into_iter()
        .map(|relation| relation["occurrences"].clone())
        .collect()
}

/// The unit's one clause: a site the unit's own regions resolve.
fn clause_site() -> filament_semantic_value::location::ExpressionLocation {
    use filament_semantic_value::location::{
        ExpressionLocation as Location, ExpressionOwner as Origin,
    };
    Location::root(Origin::StateClause {
        clause: "Updated".to_owned(),
        index: 0,
    })
}

/// NFR-015-AC-9 (TC-1111 step 7): `bind_abstraction` after an emission clears
/// the remembered emission, and `emit_package`, with the caller placing the
/// unsited relation, includes the bound relation.
#[trace("TC-1111", "NFR-015-AC-9")]
#[test]
fn a_binding_after_an_emission_emits_the_relation() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (_, mut package) = linked();
    let first = emit_checked(&package).expect("the package emits");
    assert_eq!(relation_occurrences(&first), Vec::<Value>::new());
    assert_eq!(crate::emitted_package_name(&package), Some("pkg"));

    package
        .bind_abstraction(&three_bindings("version"), &bounds, &storage)
        .expect("the relation checks");
    assert_eq!(crate::emitted_package_name(&package), None);
    // An unsited relation names no region of the unit, so `emit_checked`,
    // which places each occurrence from its own location, refuses the
    // generated occurrence of the population node the relation targets.
    let refusal = emit_checked(&package).expect_err("no region to place");
    let EmitRefusal::UnlocatedOccurrence {
        node,
        role: CheckedOccurrenceRole::Generated,
        ordinal: 0,
    } = &refusal
    else {
        panic!("an unlocated generated occurrence: {refusal:?}");
    };
    assert_eq!(
        crate::emit::tests::key_text(node),
        format!(
            "NodeKey({}:[\"relation\",\"population\",\"{}\",]:0)",
            fixture::PACKAGE,
            fixture::id("configs")
        )
    );
    // `emit_package` takes the caller's region for it.
    let graph = package.checker_record();
    let source = graph.source().clone();
    let second = emit_package(&package, |location| {
        graph
            .region(location)
            .or_else(|| Some(SourceRegion::new(source.clone(), 0, 1).expect("a nonempty region")))
    })
    .expect("the bound package emits");
    assert_eq!(
        relation_occurrences(&second),
        [json!([{"role": "declaration", "ordinal": 0}])]
    );
}

/// NFR-015-AC-10 (TC-1111 step 8): `bind_abstraction_at` after an emission
/// clears the remembered emission, so the next emission holds the relation
/// node and its `declaration` occurrence; a refused binding keeps the
/// remembered emission.
#[trace("TC-1111", "NFR-015-AC-10")]
#[test]
fn a_binding_at_a_site_after_an_emission_emits_the_relation() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (_, mut package) = linked();
    let first = emit_checked(&package).expect("the package emits");
    assert_eq!(relation_occurrences(&first), Vec::<Value>::new());
    assert_eq!(crate::emitted_package_name(&package), Some("pkg"));

    package
        .bind_abstraction_at(
            &three_bindings("version"),
            vec![clause_site()],
            &bounds,
            &storage,
        )
        .expect("the relation checks");
    assert_eq!(crate::emitted_package_name(&package), None);
    let second = emit_checked(&package).expect("the bound package emits");
    assert_eq!(
        relation_occurrences(&second),
        [json!([{"role": "declaration", "ordinal": 0}])]
    );

    let (_, mut refused) = linked();
    emit_checked(&refused).expect("the package emits");
    let absent = AuthoredBinding::Population {
        key: declaration("absent"),
        value: PopulationBinding {
            collection: RustPath::new("state::absent"),
        },
    };
    let refusals = refused
        .bind_abstraction_at(&[absent], vec![clause_site()], &bounds, &storage)
        .expect_err("the package holds no such declaration");
    assert!(
        matches!(
            &refusals[..],
            [fsl_semantics::check::AbstractionRefusal::MissingDeclaration { .. }]
        ),
        "{refusals:?}"
    );
    assert!(refused.abstraction().is_none());
    assert_eq!(crate::emitted_package_name(&refused), Some("pkg"));
    let kept = crate::remembered_emission(&refused).expect("the emission is kept");
    assert_eq!(relation_occurrences(&kept), Vec::<Value>::new());
}

#[trace("FSpec-FR-450-AC-10", "FSpec-FR-451-AC-10")]
#[test]
fn rational_record_view_has_two_integer_parts_in_the_admitted_package() {
    let (bounds, storage) = crate::emit::tests::execution();
    let source = r#"abstraction RatioLink using v {
        type M::ConfigVersion to "Version" {
            ratio to "ratio" means M::Ratio { numerator to "n"; denominator to "d"; };
        };
        population M::configs to "state::configs";
        operation M::ConfigVersion::attemptUpdate to "update" receiver "self" (
            n to "n" means Integer, m to "m" means Integer
        ) result means M::Metadata { member to "member"; other to "other"; };
    }"#;
    for (mapping, expected) in [
        (" { numerator to \"n\"; denominator to \"d\"; }", ["d", "n"]),
        ("", ["denominator", "numerator"]),
    ] {
        let emitted = emit_source_abstraction_text(
            &source.replace(" { numerator to \"n\"; denominator to \"d\"; }", mapping),
        );
        let admitted = match emitted.read() {
            Read::Verified { admitted, .. } => admitted,
            other => panic!("Rational record view refused: {other:#?}"),
        };
        let bindings = PackageAbstractionBindings::read(&admitted).unwrap();
        let object: CheckedNodeId =
            serde_json::from_value(emitted.object_type("ConfigVersion")["node_id"].clone())
                .unwrap();
        let fields = bindings.object_fields(&object).unwrap();
        let parts = &fields["ratio"].view.members;
        assert_eq!(parts.len(), 2);
        for (part, (name, rust)) in parts
            .iter()
            .zip(["denominator", "numerator"].into_iter().zip(expected))
        {
            assert_eq!(part.name.as_ref(), name);
            assert_eq!(part.rust_name.as_ref(), rust);
            assert!(part.view.members.is_empty());
            assert_eq!(part.view.type_id, parts[0].view.type_id);
        }
        let integer = admitted
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.node_id == parts[0].view.type_id)
            .unwrap();
        assert_eq!(integer.node_tag.as_ref(), "scalar_type");
        assert_eq!(integer.semantic_form.as_ref(), "integer");
        let items = emitted
            .package
            .checker_record()
            .requirements()
            .keys()
            .cloned()
            .collect::<Vec<_>>();
        let exports =
            fsl_package_read::export::export_bindings(&emitted.package, &items, &bounds, &storage)
                .expect("an uncancelled export walk");
        let exported = exports
            .iter()
            .filter_map(|item| item.as_ref().ok())
            .flat_map(|bound| bound.value_views.iter())
            .find_map(|(key, views)| matches!(key, AbstractionKey::Object(_)).then_some(views))
            .expect("exported object views");
        let ratio = &exported.fields[&identifier("ratio")];
        assert_eq!(ratio.members.len(), 2);
        assert_eq!(ratio.members["denominator"].rust_name.as_str(), expected[0]);
        assert_eq!(ratio.members["numerator"].rust_name.as_str(), expected[1]);
    }
    let missing = source.replace(
        " means M::Ratio { numerator to \"n\"; denominator to \"d\"; }",
        "",
    );
    let Err(refusals) = checked_with_abstraction(&missing) else {
        panic!("missing Rational means accepted")
    };
    let refusal = &refusals[0];
    assert_eq!(refusal.cause.code(), Code::InvalidModelBinding);
    assert_eq!(refusal.cause.cause(), Some("unpreserved-model-meaning"));
    assert!(format!("{refusal}").contains("means M::Ratio"), "{refusal}");
}
