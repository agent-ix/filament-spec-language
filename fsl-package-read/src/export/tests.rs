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
use filament_contract_model::{CheckedModelOperationsBounded, CheckedNodeId};
use filament_exact::{Bounds, Identifier, StorageBudget};
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::Code;
use fsl_semantics::check::{
    AbstractionKey, AbstractionRefusal, AuthoredBinding, CheckedBinding, FrameBinding,
    MalformedEntry, ObjectBinding, PackageDeclarations, PopulationBinding, RustField,
    RustParameter, RustPath, RustReceiver,
};
use ix_trace_rs::trace;

use super::{BoundItem, ExportRefusal, InvariantOperationBinding};
use crate::CheckedPackage;

mod backend_routes;

/// Bounds and a storage owner generous enough for every test input.
fn limits() -> (Bounds, StorageBudget) {
    crate::term_scan::deep::limits()
}

/// The export of `items` under the test bounds.
fn export_bindings(
    package: &CheckedPackage,
    items: &[OccurrenceKey],
) -> Vec<Result<BoundItem, ExportRefusal>> {
    let (bounds, storage) = limits();
    super::export_bindings(package, items, &bounds, &storage).expect("the export is within bounds")
}

/// The operation links exported for `item` under the test bounds.
fn export_invariant_operation_bindings(
    package: &CheckedPackage,
    item: &OccurrenceKey,
    context: &CheckedNodeId,
    operations: &CheckedModelOperationsBounded<'_>,
) -> Result<Vec<InvariantOperationBinding>, ExportRefusal> {
    let (bounds, storage) = limits();
    super::export_invariant_operation_bindings(
        package, item, context, operations, &bounds, &storage,
    )
    .expect("the export is within bounds")
}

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
    package_with_document(clauses, &fixture::document())
}

fn package_with_document(clauses: &str, document: &serde_json::Value) -> CheckedPackage {
    package_with_points(clauses, document, BTreeMap::new())
}

fn package_with_points(
    clauses: &str,
    document: &serde_json::Value,
    execution_points: BTreeMap<String, fsl_semantics::value::AcceptedPoint>,
) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let document = serde_json::to_vec(document).expect("the fixture serializes");
    let (bounds, storage) = limits();
    let packages =
        fsl_model_intake::package_input([document.as_slice()], &bounds, &storage).unwrap();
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
        &bounds,
        &storage,
    )
    .expect("the package admits");
    let graph = PackageDeclarations::assemble_with_execution_points_and_cancel(
        raw,
        "pkg".to_owned(),
        built,
        models,
        Vec::new(),
        Default::default(),
        fsl_semantics::check::AssemblyRun {
            bounds: &bounds,
            storage: &storage,
            execution_points,
        },
    )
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
    let (bounds, storage) = limits();
    crate::exact::identifier(text, &bounds, &storage)
        .expect("an identifier is within bounds")
        .expect("an identifier")
}

fn object(owner: &str, rust_type: &str, fields: &[(&str, &str)]) -> AuthoredBinding {
    AuthoredBinding::Object {
        key: declaration(owner),
        value: ObjectBinding {
            rust_type: RustPath::new(rust_type),
            identity: None,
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
    let (bounds, storage) = limits();
    package
        .checker_record()
        .check_abstraction(bindings, &bounds, &storage)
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
    let (bounds, storage) = limits();
    let graph = package.checker_record();
    let selection = graph
        .resolve_operation(&name("M"), &name("ConfigVersion"), &name("attemptUpdate"))
        .expect("the operation resolves");
    let (_, frame) = graph
        .operation_frame(&selection, &bounds, &storage)
        .expect("the frame resolves within bounds")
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
    let (bounds, storage) = limits();
    let package = package(CLAUSES);
    let relation = package
        .checker_record()
        .check_abstraction(
            &[config_object(), population(), attempt_update()],
            &bounds,
            &storage,
        )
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
    let (bounds, storage) = limits();
    let package = package(CLAUSES);
    let relation = package
        .checker_record()
        .check_abstraction(&[config_object()], &bounds, &storage)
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
    let (bounds, storage) = limits();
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
        .check_abstraction(&[inherited], &bounds, &storage)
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
    let (bounds, storage) = limits();
    let without = package(
        "invariant Versioned using v on M::ConfigVersion at current { true }\n\
         abstraction A using v {\n\
           operation M::ConfigVersion::attemptUpdate to \"store::Version::update\" receiver \"store\" (n to \"count\" means Integer, m to \"limit\" means Integer);\n\
         }\n",
    );
    let relation = without
        .checker_record()
        .check_abstraction(&[attempt_update()], &bounds, &storage)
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
        .operation_frame(&selection, &bounds, &storage)
        .expect("the frame resolves within bounds")
        .expect("the abstraction binding retains the operation frame");
    let nodes = unnamed
        .frame_nodes()
        .expect("the abstraction names the operation");
    assert_eq!(nodes.frame(), checked.frame());
    assert_eq!(nodes.anchor(), checked.anchor());

    let with = package(CLAUSES);
    let relation = with
        .checker_record()
        .check_abstraction(&[attempt_update()], &bounds, &storage)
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
        .operation_frame(&selection, &bounds, &storage)
        .expect("the frame resolves within bounds")
        .expect("the frame");
    let nodes = named.frame_nodes().expect("a clause names the operation");
    assert_eq!(nodes.frame(), checked.frame());
    assert_eq!(nodes.anchor(), checked.anchor());
}

fn bounded_operation_document() -> serde_json::Value {
    use serde_json::json;

    let mut document = fixture::document();
    let mut digit = fixture::base::declaration("Digit", "bounded", json!({}));
    digit["scalar"] = json!("integer");
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": fixture::id(&format!("Digit/{keyword}")), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": fixture::base::origin("Digit"),
        })
    };
    digit["constraints"] = json!([constraint("min", "0"), constraint("max", "9")]);
    document["types"][0]["operations"][0]["params"][0]["typeRef"] = json!(fixture::id("Digit"));
    document["types"].as_array_mut().unwrap().push(digit);
    document["constructs"].as_array_mut().unwrap().push(json!({
        "kind": {"module": fixture::base::BUSINESS, "name": "bounded"},
        "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "record", "members": {}, "meaning": "filament.meaning.model.value-type/v1"},
    }));
    document
}

const VERSIONED_SCOPE: &str =
    "invariant Versioned using v on M::ConfigVersion at current { true }\n";
const UPDATE_SCOPE_BINDING: &str = "type M::ConfigVersion to \"store::Version\" { version to \"number\" means Integer; };\n\
    operation M::ConfigVersion::attemptUpdate to \"store::Version::update\" receiver \"self\" (n to \"count\" means M::Digit, m to \"limit\" means Integer);\n";

fn emitted_operation_scope(
    document: &serde_json::Value,
    precondition: &str,
    other_binding: &str,
) -> (
    CheckedPackage,
    std::sync::Arc<fsl_package_base::Emission>,
    Box<filament_contract_model::CheckedPackageV2>,
) {
    let source = format!("{VERSIONED_SCOPE}{precondition}\nabstraction A using v {{\n{UPDATE_SCOPE_BINDING}{other_binding}\n}}\n");
    let package = package_with_document(&source, document);
    let (emission, checked) = emit_operation_scope(&package, document);
    (package, emission, checked)
}

fn emit_operation_scope(
    package: &CheckedPackage,
    document: &serde_json::Value,
) -> (
    std::sync::Arc<fsl_package_base::Emission>,
    Box<filament_contract_model::CheckedPackageV2>,
) {
    let emission = fsl_package_write::emit(
        package,
        &fsl_package_write::EmitRequest::new(fsl_package_write::EmitLimits::new(1 << 23)),
    )
    .expect("the checked frame and its argument declarations emit");
    let checked = read_operation_scope(emission.package().bytes(), &emission, document);
    (emission, checked)
}

fn read_operation_scope(
    bytes: &[u8],
    emission: &fsl_package_base::Emission,
    document: &serde_json::Value,
) -> Box<filament_contract_model::CheckedPackageV2> {
    let identity = document["package"]["identity"].as_str().unwrap().to_owned();
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(identity, serde_json::to_vec(document).unwrap())
        .unwrap();
    match filament_contract_model::CheckedPackageV2::read(
        bytes,
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageV2ReadResult::Admitted(checked) => checked,
        failure => panic!("the parameterized checked package must admit: {failure:?}"),
    }
}

fn source_operation_arguments<'a>(
    checked: &filament_contract_model::CheckedPackageV2,
    emission: &'a fsl_package_base::Emission,
    member: &super::OperationBinding<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> &'a [(filament_exact::NodeKey, filament_exact::Origin)] {
    let bare = crate::BarePackage::new(checked);
    let (context, operation) = bare
        .operation_anchor_ref(member.anchor(), bounds, storage)
        .unwrap()
        .unwrap();
    let declaring = bare.node_key(context, bounds, storage).unwrap().unwrap();
    emission
        .operation_argument_occurrences()
        .arguments(&declaring, operation)
        .unwrap()
}

fn assert_original_argument_range(
    checked: &filament_contract_model::CheckedPackageV2,
    row: &serde_json::Value,
    source: &[(filament_exact::NodeKey, filament_exact::Origin)],
) {
    let [(key, site), _] = source else {
        panic!("the checked operation retains both original argument occurrences");
    };
    assert_eq!(row["kind"], "effective-range");
    assert_eq!(row["lower"], "0");
    assert_eq!(row["upper"], "9");
    let locus = &row["locus"];
    assert!(locus.get("members").is_none());
    assert_eq!(locus["occurrence"]["role"], "expression");
    assert_eq!(
        locus["occurrence"]["ordinal"].as_u64(),
        Some(site.ordinal())
    );
    let parameter = serde_json::from_value(locus["node"].clone()).unwrap();
    assert_eq!(
        checked.structural_key(&parameter).unwrap(),
        &fsl_package_base::wire_id::structural_id(key)
    );
    let binder = checked.parameter_declaration(&parameter).unwrap();
    assert_eq!(binder.name.as_ref(), "n");
    assert_eq!(binder.level.as_ref(), "1");
}

fn without_abstraction_arguments(
    checked: &filament_contract_model::CheckedPackageV2,
    emission: &fsl_package_base::Emission,
    arguments: &[(filament_exact::NodeKey, filament_exact::Origin)],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Vec<u8> {
    use serde_json::{json, Value};

    // The historical producer had the clause's checked binder occurrences,
    // but did not issue the abstraction binding's own argument occurrences.
    let mut wire: Value = serde_json::from_slice(emission.package().bytes()).unwrap();
    for (argument, site) in arguments {
        let position =
            super::proof_job::source_node_position(checked, argument, bounds, storage).unwrap();
        let key = json!(checked.document_held_id(position).unwrap());
        let ordinal = site.ordinal();
        let keep = |row: &mut Value| {
            if row["role"] != "expression" {
                return true;
            }
            let observed = row["ordinal"].as_u64().unwrap();
            if observed > ordinal {
                row["ordinal"] = json!(observed - 1);
            }
            observed != ordinal
        };
        let argument = &mut wire["semantic_graph"]["nodes"][position];
        argument["occurrences"]
            .as_array_mut()
            .unwrap()
            .retain_mut(keep);
        wire["source_map"]
            .as_array_mut()
            .unwrap()
            .retain_mut(|row| row["node_id"] != key || keep(row));
    }
    serde_json::to_vec(&wire).unwrap()
}

#[test]
#[trace("FR-307-AC-7", "FSpec-FR-331-AC-95", "FSpec-FR-833-AC-27")]
fn parameterized_clauseless_member_keeps_its_scope_under_the_original_budget() {
    let (bounds, storage) = limits();
    let (package, emission, checked) =
        emitted_operation_scope(&bounded_operation_document(), "", "");
    let item = clause_item(&package, "Versioned");
    let proof = super::PreparedProof::select_from_source(
        &checked,
        &emission,
        &item,
        filament_contract_model::CapabilityKind::OperationContract,
        &bounds,
        &storage,
    )
    .expect("retain the original operation census");
    let job = proof.job();
    let Some(super::ProofMember::Call(member)) = job.member(1) else {
        panic!("the initial obligation and parameterized call must both be present");
    };
    let projected = job.member_scope(1, &bounds, &storage).unwrap();
    let rows = projected.as_slice();
    let [range] = rows else {
        panic!("only the bounded argument contributes a range: {rows:?}");
    };
    assert_original_argument_range(
        &checked,
        range,
        source_operation_arguments(&checked, &emission, member, &bounds, &storage),
    );
    let initial = job.member_scope(0, &bounds, &storage).unwrap();
    assert!(initial.as_slice().is_empty());
    let emitted = [
        super::EmittedMemberScope {
            anchor: None,
            artifact: "initial.rs",
            artifact_source: "fn initial() {}",
            contracts: &[],
            kani: None,
            entries: initial.as_slice(),
        },
        super::EmittedMemberScope {
            anchor: Some(member.anchor()),
            artifact: "update.rs",
            artifact_source: "fn update() {}",
            contracts: &[],
            kani: None,
            entries: rows,
        },
    ];
    let backend = fsl_foundation::BackendId::new("kani");
    let index = fsl_foundation::RequestIndex::new(0);
    let baseline = storage.live();
    let scope = job
        .admit_emitted_scope(index, &backend, &emitted, &bounds, &storage)
        .expect("check scope from the operation declaration with no sibling clauses");
    assert_eq!(scope.member_count(), 2);
    assert!(storage.live() > baseline);
    let (_, _, retained) = scope.into_parts();
    assert_eq!(retained.as_slice(), rows);
    assert!(storage.live() > baseline);
    drop(retained);
    assert_eq!(storage.live(), baseline);

    let identities = crate::identity_rows(&emission, &checked, &bounds, &storage).unwrap();
    let bare = super::PreparedProof::select(
        &checked,
        &item,
        filament_contract_model::CapabilityKind::OperationContract,
        Some(&identities),
        &bounds,
        &storage,
    )
    .unwrap();
    assert!(matches!(
        bare.job()
            .admit_emitted_scope(index, &backend, &emitted, &bounds, &storage),
        Err(super::ProofSelectionRefusal::ArgumentOccurrence)
    ));

    let tight = StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
    assert!(matches!(
        job.admit_emitted_scope(index, &backend, &emitted, &bounds, &tight),
        Err(super::ProofSelectionRefusal::Stopped(_))
    ));
    assert_eq!(tight.live(), 0);
}

#[test]
#[trace("FR-307-AC-7", "FSpec-FR-331-AC-95")]
fn admitted_clause_parameters_require_the_same_operation_and_unique_declarations() {
    use filament_contract_model::{CheckedOccurrenceRole, CheckedTerm, StateClauseKind};
    use serde_json::json;

    let (bounds, storage) = limits();
    let mut document = bounded_operation_document();
    let mut other_parameters = document["types"][0]["operations"][0]["params"].clone();
    for parameter in other_parameters.as_array_mut().unwrap() {
        let occurrence = format!("Base/op/{}", parameter["name"].as_str().unwrap());
        parameter["identity"] = json!(fixture::id(&occurrence));
        parameter["origin"] = fixture::base::origin(&occurrence);
    }
    document["types"][1]["operations"][0]["params"] = other_parameters;
    let same_precondition = "pre Allowed using v on M::ConfigVersion::attemptUpdate { true }";
    let other_precondition = "pre Allowed using v on M::Base::op { true }";
    let other_binding = "type M::Base to \"store::Base\" { f to \"number\" means Integer; };\n\
        operation M::Base::op to \"store::Base::op\" receiver \"self\" (n to \"count\" means M::Digit, m to \"limit\" means Integer);";

    for (precondition, other_binding, admitted) in [
        (same_precondition, "", true),
        (other_precondition, "", false),
        (same_precondition, other_binding, false),
    ] {
        let (package, emission, source_checked) =
            emitted_operation_scope(&document, precondition, other_binding);
        let item = clause_item(&package, "Versioned");
        let source = super::PreparedProof::select_from_source(
            &source_checked,
            &emission,
            &item,
            filament_contract_model::CapabilityKind::OperationContract,
            &bounds,
            &storage,
        )
        .unwrap();
        let Some(super::ProofMember::Call(source_member)) = source.job().member(1) else {
            panic!("the source retains its original preservation member");
        };
        let source_scope = source.job().member_scope(1, &bounds, &storage).unwrap();
        assert_eq!(
            source_scope.as_slice().len(),
            if precondition == same_precondition {
                2
            } else {
                1
            }
        );
        let mut range = source_scope.as_slice()[0].clone();
        let arguments = source_operation_arguments(
            &source_checked,
            &emission,
            source_member,
            &bounds,
            &storage,
        );
        assert_original_argument_range(&source_checked, &range, arguments);
        let legacy_bytes =
            without_abstraction_arguments(&source_checked, &emission, arguments, &bounds, &storage);
        let checked = read_operation_scope(&legacy_bytes, &emission, &document);
        range["locus"]["occurrence"]["ordinal"] = json!(0);
        let bare = super::PreparedProof::select(
            &checked,
            &item,
            filament_contract_model::CapabilityKind::OperationContract,
            None,
            &bounds,
            &storage,
        )
        .unwrap();
        let job = bare.job();
        let Some(super::ProofMember::Call(member)) = job.member(1) else {
            panic!("the original Update operation is the checked preservation member")
        };
        let authored = checked.requirement_items().iter().find(|row| {
            row.occurrence.role == CheckedOccurrenceRole::Claim
                && matches!(checked.term(&row.claim), Some(CheckedTerm::Application { operation, .. })
                    if matches!(operation.state_clause_kind(), Ok(Some(StateClauseKind::Precondition))))
        }).unwrap();
        let entries = [
            range,
            json!({"kind": "authored-precondition", "locus": {"node": authored.claim, "occurrence": authored.occurrence}}),
        ];
        let projected = job.member_scope(1, &bounds, &storage);
        let member_entries = match &projected {
            Ok(scope) if admitted => {
                assert_eq!(scope.as_slice(), entries);
                scope.as_slice()
            }
            Err(super::ProofSelectionRefusal::ArgumentOccurrence) if !admitted => &entries,
            unexpected => panic!("unexpected legacy argument projection: {unexpected:?}"),
        };
        let members = [
            super::EmittedMemberScope {
                anchor: None,
                artifact: "initial.rs",
                artifact_source: "fn initial() {}",
                contracts: &[],
                kani: None,
                entries: &[],
            },
            super::EmittedMemberScope {
                anchor: Some(member.anchor()),
                artifact: "update.rs",
                artifact_source: "fn update() {}",
                contracts: &[],
                kani: None,
                entries: member_entries,
            },
        ];
        let scope = job.admit_emitted_scope(
            fsl_foundation::RequestIndex::new(0),
            &fsl_foundation::BackendId::new("kani"),
            &members,
            &bounds,
            &storage,
        );
        if admitted {
            assert_eq!(scope.unwrap().scope(), entries);
        } else {
            assert!(
                matches!(
                    &scope,
                    Err(super::ProofSelectionRefusal::ArgumentOccurrence)
                ),
                "{scope:?}"
            );
        }
    }
}

#[test]
#[trace("FR-105-AC-12", "FR-307-AC-7", "FSpec-FR-331-AC-95")]
fn explicit_point_member_retains_the_original_argument_without_a_point_free_anchor() {
    use filament_contract_model::{AnchorName, CapabilityKind, CheckedTerm, ExecutionPoint};
    use fsl_foundation::{BackendId, RequestIndex};

    let (bounds, storage) = limits();
    let document = bounded_operation_document();
    let source = format!(
        "{VERSIONED_SCOPE}post Updated using v on M::ConfigVersion::attemptUpdate {{ true }}\n\
         abstraction A using v {{\n{UPDATE_SCOPE_BINDING}}}\n"
    );
    let point = ExecutionPoint::Post {
        operation: AnchorName::new("attemptUpdate").unwrap().into(),
    };
    let package = package_with_points(
        &source,
        &document,
        BTreeMap::from([(
            "Updated".to_owned(),
            fsl_semantics::value::AcceptedPoint::new(point.clone()),
        )]),
    );
    let (emission, checked) = emit_operation_scope(&package, &document);
    let bare = crate::BarePackage::new(&checked);
    let anchors: Vec<_> = checked
        .resolved_graph()
        .nodes
        .iter()
        .filter_map(|node| {
            let CheckedTerm::OperationAnchorBody(body) = &node.body else {
                return None;
            };
            let (_, operation) = bare
                .operation_anchor_ref(&node.node_id, &bounds, &storage)
                .unwrap()?;
            (operation == "attemptUpdate").then_some((&node.node_id, body.execution_point.as_ref()))
        })
        .collect();
    let [(original_anchor, Some(observed_point))] = anchors.as_slice() else {
        panic!("only the original explicit-point anchor can be emitted: {anchors:?}");
    };
    assert_eq!(*observed_point, &point);
    let updated = clause_item(&package, "Updated");
    let versioned = clause_item(&package, "Versioned");
    let select = |item| {
        super::PreparedProof::select_from_source(
            &checked,
            &emission,
            item,
            CapabilityKind::OperationContract,
            &bounds,
            &storage,
        )
        .unwrap()
    };
    let proof = select(&updated);
    let job = proof.job();
    let Some(super::ProofMember::Call(member)) = job.member(0) else {
        panic!("the explicit-point postcondition must select its original operation member");
    };
    assert_eq!(member.anchor(), *original_anchor);
    let projected = job.member_scope(0, &bounds, &storage).unwrap();
    let rows = projected.as_slice();
    let [range] = rows else {
        panic!("only the bounded argument contributes a range: {rows:?}");
    };
    assert_original_argument_range(
        &checked,
        range,
        source_operation_arguments(&checked, &emission, member, &bounds, &storage),
    );
    let scope = job
        .admit_emitted_scope(
            RequestIndex::new(0),
            &BackendId::new("kani"),
            &[super::EmittedMemberScope {
                anchor: Some(member.anchor()),
                artifact: "update.rs",
                artifact_source: "fn update() {}",
                contracts: &[],
                kani: None,
                entries: rows,
            }],
            &bounds,
            &storage,
        )
        .unwrap();
    assert_eq!(scope.scope(), rows);

    let invariant = select(&versioned);
    let job = invariant.job();
    let Some(super::ProofMember::Call(member)) = job.member(1) else {
        panic!("the invariant retains the checked operation for preservation");
    };
    assert_eq!(member.anchor(), *original_anchor);
    assert_eq!(
        job.member_scope(1, &bounds, &storage).unwrap().as_slice(),
        rows
    );
}

#[test]
#[trace("FR-105-AC-12", "FR-307-AC-7", "FSpec-FR-331-AC-95")]
fn explicit_pre_and_post_use_the_same_checked_operation_frame() {
    use filament_contract_model::{
        AnchorName, CapabilityKind, CheckedOccurrenceRole, CheckedTerm, ExecutionPoint,
        RequirementRecord, StateClauseKind,
    };
    use fsl_semantics::value::AcceptedPoint;
    use serde_json::json;

    let (bounds, storage) = limits();
    let document = bounded_operation_document();
    let source = format!(
        "{VERSIONED_SCOPE}pre Allowed using v on M::ConfigVersion::attemptUpdate {{ true }}\n\
         post Updated using v on M::ConfigVersion::attemptUpdate {{ true }}\n\
         abstraction A using v {{\n{UPDATE_SCOPE_BINDING}}}\n"
    );
    let operation = AnchorName::new("attemptUpdate").unwrap();
    let pre = ExecutionPoint::Pre {
        operation: operation.clone().into(),
    };
    let post = ExecutionPoint::Post {
        operation: operation.into(),
    };
    let package = package_with_points(
        &source,
        &document,
        BTreeMap::from([
            ("Allowed".to_owned(), AcceptedPoint::new(pre.clone())),
            ("Updated".to_owned(), AcceptedPoint::new(post.clone())),
        ]),
    );
    let (emission, checked) = emit_operation_scope(&package, &document);
    let mut points = checked.resolved_graph().nodes.iter().filter_map(|node| {
        let CheckedTerm::OperationAnchorBody(body) = &node.body else {
            return None;
        };
        Some((&node.node_id, body.execution_point.as_ref()))
    });
    let (pre_anchor, post_anchor) = match (points.next(), points.next(), points.next()) {
        (Some((a, Some(first))), Some((b, Some(second))), None)
            if first == &pre && second == &post =>
        {
            (a, b)
        }
        (Some((a, Some(first))), Some((b, Some(second))), None)
            if first == &post && second == &pre =>
        {
            (b, a)
        }
        other => panic!("the two original phase anchors must both be retained: {other:?}"),
    };
    let updated = clause_item(&package, "Updated");
    let invariant = clause_item(&package, "Versioned");
    let frame = frame_item(&package);
    let select = |item| {
        super::PreparedProof::select_from_source(
            &checked,
            &emission,
            item,
            CapabilityKind::OperationContract,
            &bounds,
            &storage,
        )
        .unwrap()
    };
    let selected = select(&updated);
    let Some(super::ProofMember::Call(post_binding)) = selected.job().member(0) else {
        panic!("the postcondition must retain the original call");
    };
    assert_eq!(post_binding.anchor(), post_anchor);
    let projected = selected.job().member_scope(0, &bounds, &storage).unwrap();
    let [_, premise] = projected.as_slice() else {
        panic!("the postcondition retains the range and its authored precondition");
    };
    let entry = checked
        .requirement_items()
        .iter()
        .find(|row| {
            row.occurrence.role == CheckedOccurrenceRole::Claim
                && matches!(checked.term(&row.claim), Some(CheckedTerm::Application { operation, .. })
                    if matches!(operation.state_clause_kind(), Ok(Some(StateClauseKind::Precondition))))
        })
        .unwrap();
    assert_eq!(
        premise,
        &json!({"kind": "authored-precondition", "locus": {"node": entry.claim, "occurrence": entry.occurrence}})
    );
    let Some(RequirementRecord::OperationContract(record)) = &entry.record else {
        panic!("the entry premise has its canonical operation record");
    };
    assert_eq!(record.operation.as_ref(), Some(pre_anchor));
    for (proof, position) in [(select(&invariant), 1), (select(&frame), 0)] {
        let job = proof.job();
        let Some(super::ProofMember::Call(member)) = job.member(position) else {
            panic!("the frame and preservation each retain the checked operation");
        };
        assert_eq!(member.anchor(), pre_anchor);
        assert_eq!(member.frame_node(), post_binding.frame_node());
        assert_eq!(
            job.member_scope(position, &bounds, &storage)
                .unwrap()
                .as_slice(),
            projected.as_slice()
        );
    }
}

#[test]
#[trace("FR-307-AC-7", "FSpec-FR-331-AC-95")]
fn invariant_excludes_an_entry_predicate_for_a_different_receiver() {
    use filament_contract_model::CapabilityKind;

    let (bounds, storage) = limits();
    let document = fixture::document();
    let source = "invariant SubInvariant using v on M::Sub at current { true }\n\
        invariant BaseInvariant using v on M::Base at current { true }\n\
        pre Allowed using v on M::Base::op { true }\n\
        abstraction A using v {\n\
            type M::Sub to \"store::Sub\";\n\
            type M::Base to \"store::Base\" { f to \"f\"; };\n\
            operation M::Base::op to \"store::Base::op\" receiver \"store\" ();\n\
        }";
    let package = package_with_document(source, &document);
    let (emission, checked) = emit_operation_scope(&package, &document);
    for (name, expected) in [("SubInvariant", 0), ("BaseInvariant", 1)] {
        let item = clause_item(&package, name);
        let proof = super::PreparedProof::select_from_source(
            &checked,
            &emission,
            &item,
            CapabilityKind::OperationContract,
            &bounds,
            &storage,
        )
        .unwrap();
        let scope = proof.job().member_scope(1, &bounds, &storage).unwrap();
        let premises = scope
            .as_slice()
            .iter()
            .filter(|row| row["kind"] == "authored-precondition");
        assert_eq!(premises.count(), expected);
    }
}

#[test]
#[trace("FR-105-AC-8", "FR-305-AC-1", "FR-307-AC-7")]
fn invariant_export_includes_an_abstraction_bound_operation_without_a_clause() {
    let (bounds, storage) = limits();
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
        .model_operations_bounded(&context, &bounds, &storage)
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
        fsl_package_base::wire_id::structural_key(&links[0].operation_node, &bounds, &storage)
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
#[trace("FSpec-FR-196-AC-12")]
fn joint_contract_members_keep_the_checked_call_occurrence_and_generated_contract() {
    use crate::AnalysisView;
    use filament_contract_model::{CheckedOccurrenceRole, CheckedPackageV2, CheckedTerm};

    let (bounds, storage) = limits();
    let package = package(
        "function Eligible using v(balance: Integer): Boolean pure { balance >= 0 }\n\
         function Submit using v(amount: Integer): Boolean pure { Eligible(amount) and Eligible(amount) }\n",
    );
    let emission = fsl_package_write::emit(
        &package,
        &fsl_package_write::EmitRequest::new(fsl_package_write::EmitLimits::new(1 << 23)),
    )
    .unwrap();
    let document = fixture::document();
    let identity = document["package"]["identity"].as_str().unwrap().to_owned();
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(identity, serde_json::to_vec(&document).unwrap())
        .unwrap();
    let checked = match CheckedPackageV2::read(
        emission.package().bytes(),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageV2ReadResult::Admitted(checked) => checked,
        failure => panic!("the checked function call must admit: {failure:?}"),
    };
    let view = crate::BarePackage::new(&checked);
    let body = |name| {
        let function = view.value_function(name).unwrap();
        view.value_function_clause(&function, &bounds, &storage)
            .unwrap()
            .unwrap()
    };
    let caller_body = body("Submit");
    let callee_body = body("Eligible");
    let prepare = |name, occurrence| {
        super::PreparedProof::select_boolean_function(
            &checked,
            occurrence,
            name,
            super::ProofSource::Emitted(&emission),
            &bounds,
            &storage,
        )
        .unwrap()
    };
    let caller = || prepare("Submit", &caller_body.occurrences[0]);
    let callee = prepare("Eligible", &callee_body.occurrences[0]);
    let mut sites: Vec<_> = checked
        .resolved_graph()
        .nodes
        .iter()
        .filter_map(|node| match &node.body {
            CheckedTerm::Application { operation, .. }
                if operation.identity() == Some("filament.op.function.call") =>
            {
                Some(node)
            }
            _ => None,
        })
        .flat_map(|node| {
            node.occurrences
                .iter()
                .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Expression)
                .map(|occurrence| super::ContractCallSite {
                    node: &node.node_id,
                    occurrence,
                })
        })
        .collect();
    sites.sort_unstable_by_key(|site| {
        checked
            .source_map()
            .iter()
            .find(|row| {
                &row.node_id == site.node
                    && row.role == site.occurrence.role
                    && row.ordinal == site.occurrence.ordinal
            })
            .unwrap()
            .regions[0]
            .start
    });
    assert_eq!(sites.len(), 2);
    let artifact = super::ContractArtifact {
        path: "eligible_contract.rs",
        bytes: b"checked contract bytes",
    };
    let artifacts = [artifact];
    let other = checked
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &node.node_id == callee.job().node())
        .unwrap();
    let wrong_use = [super::ContractCallSite {
        node: &other.node_id,
        occurrence: &other.occurrences[0],
    }];
    let selected = |sites| {
        vec![super::ContractProofSelection {
            caller_position: 0,
            sites,
            callee: &callee,
            caller_harness: "submit.rs",
            proof_harness: "eligible.rs",
            contract: artifact,
        }]
    };
    let proof = caller()
        .with_contract_proofs(selected(&sites), &bounds, &storage)
        .unwrap();
    let job = proof.job();
    assert_eq!(job.member_count(), 2);
    let Some(super::ProofMember::Contract(contract)) = job.member(1) else {
        panic!("the original caller owes its exact callee proof");
    };
    assert_eq!(contract.call_sites()[0].node, sites[0].node);
    assert_eq!(contract.parameters().len(), 1);
    assert_eq!(contract.contract(), artifact);

    let index = fsl_foundation::RequestIndex::new(0);
    let backend = fsl_foundation::BackendId::new("kani");
    let read = |members: &[super::EmittedMemberScope<'_>]| {
        job.admit_emitted_scope(index, &backend, members, &bounds, &storage)
            .map(|admitted| admitted.member_count())
    };
    let altered = [super::ContractArtifact {
        bytes: b"different contract bytes",
        ..artifact
    }];
    let mut scope = [
        super::EmittedMemberScope {
            anchor: None,
            artifact: "submit.rs",
            artifact_source: "fn submit() {}",
            contracts: &artifacts,
            kani: None,
            entries: &[],
        },
        super::EmittedMemberScope {
            anchor: None,
            artifact: "eligible.rs",
            artifact_source: "fn eligible() {}",
            contracts: &artifacts,
            kani: None,
            entries: &[],
        },
    ];
    assert_eq!(read(&scope).unwrap(), 2);
    assert!(read(&scope[..1]).is_err());
    scope[1].contracts = &altered;
    assert!(read(&scope).is_err());
    assert!(matches!(
        caller().with_contract_proofs(selected(&wrong_use), &bounds, &storage),
        Err(super::ProofSelectionRefusal::ContractInvocation)
    ));
    assert!(matches!(
        caller().with_contract_proofs(selected(&sites[..1]), &bounds, &storage),
        Err(super::ProofSelectionRefusal::ContractInvocation)
    ));
    let reversed = [sites[1], sites[0]];
    assert!(matches!(
        caller().with_contract_proofs(selected(&reversed), &bounds, &storage),
        Err(super::ProofSelectionRefusal::ContractInvocation)
    ));
}

#[test]
#[trace("FR-307-AC-7")]
fn invariant_operation_export_refuses_a_foreign_context_census() {
    let (bounds, storage) = limits();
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
        .model_operations_bounded(&context, &bounds, &storage)
        .expect("the local context operation census is complete");
    let operations = checked_model
        .model_operations_bounded(&foreign_context, &bounds, &storage)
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
    let (bounds, storage) = limits();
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
        .check_abstraction(&[frame("Base", "op", &[])], &bounds, &storage)
        .expect("the declaring type binds the operation");
}

/// The package with `bindings` bound.
fn bound(bindings: &[AuthoredBinding]) -> CheckedPackage {
    let (bounds, storage) = limits();
    let mut package = package(CLAUSES);
    package
        .bind_abstraction(bindings, &bounds, &storage)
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

    let (bounds, storage) = limits();
    let unknown = OccurrenceKey::new(
        fsl_semantics::check::structural_node_key(
            "pkg",
            vec![filament_exact::PathSegment::Text("unknown".to_owned())],
            0,
            &bounds,
            &storage,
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
            identity: None,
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
