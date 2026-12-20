// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-235 business-meaning vectors at the real FSL intake/normalization boundary.

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_semantic_value::checking::CheckMode;
use fsl_forms::build_unit;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::{IntakeLimits, SourceIdentity};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::{
    ModelNormalizationLimits, NormalizationChargePoint, NormalizationMeter,
};
use fsl_semantics::model::domain_package::{DomainPackage, DomainPackageRecord, ProcessStepKind};
use fsl_semantics::model::intake::{admit, meaning};
use fsl_semantics::model::normalize::{
    EffectiveView, MemberPath, ModelRefusal, ModelRefusalCause, NormalizeOutcome,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

use crate::tc235_k2::*;

fn package_key(node: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id(node),
    }
}

fn read_k2(document: &Value) -> Result<DomainPackage, Vec<ModelRefusal>> {
    let bytes = serde_json::to_vec(document).expect("K2 serializes");
    let offered = crate::package_input([bytes.as_slice()]).unwrap();
    let selection = DomainPackageRef {
        identity: PACKAGE.to_owned(),
    };
    let (_selection, admitted) = admit(
        selection.identity.as_str(),
        &offered,
        IntakeLimits::default(),
    )
    .expect("S1 admits the authored package bytes");
    crate::kernel::read_domain_package(selection, &admitted)
}

fn node_named_mut<'a>(value: &'a mut Value, identity: &str) -> Option<&'a mut Value> {
    if value.get("identity").and_then(Value::as_str) == Some(identity) {
        return Some(value);
    }
    match value {
        Value::Array(values) => values
            .iter_mut()
            .find_map(|value| node_named_mut(value, identity)),
        Value::Object(values) => values
            .values_mut()
            .find_map(|value| node_named_mut(value, identity)),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => None,
    }
}

fn tc213_fixture() -> Value {
    let mut count = declaration("Count", "value", json!({}));
    count["target"] = json!("ix://filament/native/Integer");
    let mut document = domain_document(
        vec![
            declaration(
                "A",
                "thing",
                json!({
                    "identityFields": [id("A/x")],
                    "fields": [field("A", "x", "ix://filament/native/UUID")],
                    "operations": [operation("A", "set")],
                }),
            ),
            declaration(
                "B",
                "thing",
                json!({
                    "identityFields": [id("A/x")],
                    "supertypes": [id("A")],
                }),
            ),
            count,
        ],
        vec![
            construct("thing", meaning::OBJECT_TYPE),
            construct("value", meaning::VALUE_TYPE),
        ],
    );
    let source = |node: &str, end: Option<(u64, u64)>| {
        let mut origin = json!({
            "source": {
                "sourceIdentity": "ix://test/origin/spec",
                "path": format!("spec/{node}.md"),
                "startLine": if node == "A" { 2 } else { 3 },
                "startColumn": if node == "A" { 1 } else { 2 },
            }
        });
        if let Some((line, column)) = end {
            origin["source"]["endLine"] = json!(line);
            origin["source"]["endColumn"] = json!(column);
        }
        origin
    };
    for (node, origin) in [
        ("A", source("A", Some((8, 9)))),
        ("B", source("B", None)),
        ("A/x", source("A-x", Some((4, 12)))),
        ("A/set", source("A-set", Some((5, 14)))),
        (
            "Count",
            json!({"generated": {
                "generatorIdentity": "ix://test/origin/generator",
                "generatorVersion": "1.2.3",
                "inputIdentities": [id("A"), id("B")],
            }}),
        ),
    ] {
        node_named_mut(&mut document, &id(node))
            .unwrap_or_else(|| panic!("TC-213 fixture has {node}"))["origin"] = origin;
    }
    document
}

fn tc213_retained_map(
    document: &Value,
) -> (BTreeSet<DeclarationKey>, BTreeMap<DeclarationKey, Value>) {
    let package = read_k2(document).expect("TC-213 fixture admits");
    let admitted_keys = package
        .records
        .iter()
        .map(|record| record.key().clone())
        .collect::<BTreeSet<_>>();
    let admitted_origins = package
        .records
        .iter()
        .map(|record| {
            (
                record.key().clone(),
                package
                    .original(record.key())
                    .expect("every TC-213 record has an origin")
                    .origin
                    .clone(),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let (outcome, _) =
        crate::kernel::normalize_with_meter(&package, ModelNormalizationLimits::UNLIMITED);
    let NormalizeOutcome::Completed(view) = outcome else {
        panic!("TC-213 fixture normalizes: {outcome:?}");
    };
    let retained = view.domain_package();
    let retained_origins = retained
        .records
        .iter()
        .map(|record| {
            (
                record.key().clone(),
                retained
                    .original(record.key())
                    .expect("normalized inventory retains every origin")
                    .origin
                    .clone(),
            )
        })
        .collect::<BTreeMap<_, _>>();
    assert_eq!(retained_origins, admitted_origins);
    assert_eq!(
        retained_origins.keys().cloned().collect::<BTreeSet<_>>(),
        admitted_keys
    );
    for entry in view.declarations() {
        assert!(admitted_keys.contains(entry.original()));
        for fact in &entry
            .derivation(&crate::kernel::bounds(), &crate::kernel::storage())
            .expect("the roomy test limits stop nothing")
        {
            for key in fact.inputs.iter() {
                assert!(
                    admitted_keys.contains(key),
                    "fact {:?} cites a key outside the retained inventory",
                    fact
                );
            }
        }
    }
    (admitted_keys, retained_origins)
}

fn tc213_type_identities(
    document: &Value,
) -> BTreeMap<DeclarationKey, fsl_semantics::model::key::EffectiveId> {
    let package = read_k2(document).expect("TC-213 fixture admits");
    let (outcome, _) =
        crate::kernel::normalize_with_meter(&package, ModelNormalizationLimits::UNLIMITED);
    let NormalizeOutcome::Completed(view) = outcome else {
        panic!("TC-213 fixture normalizes: {outcome:?}");
    };
    view.type_identities().clone()
}

#[trace("TC-213", "FR-081-AC-1", "FR-081-AC-7")]
#[test]
fn tc213_retains_exact_key_origin_map_across_order_selection_and_origin_controls() {
    let baseline = tc213_retained_map(&tc213_fixture());
    let baseline_ids = tc213_type_identities(&tc213_fixture());

    let mut reversed = tc213_fixture();
    reversed["types"].as_array_mut().unwrap().reverse();
    let reordered = tc213_retained_map(&reversed);
    assert_eq!(
        reordered, baseline,
        "record order cannot change correspondence"
    );
    assert_eq!(
        tc213_type_identities(&reversed),
        baseline_ids,
        "equal declaration keys and facts retain their type identities"
    );

    let mut selected = tc213_fixture();
    selected["types"][0]["origin"]["source"]["endColumn"] = json!(17);
    selected["types"].as_array_mut().unwrap().reverse();
    let changed_selection = tc213_retained_map(&selected);
    assert_eq!(changed_selection.0, baseline.0);
    assert_ne!(
        changed_selection.1, baseline.1,
        "the control changed one origin only"
    );
    assert_eq!(
        changed_selection.1[&DeclarationKey::fixture("ix://test/orders/A")]["source"]["endColumn"],
        17
    );
    assert_eq!(
        tc213_type_identities(&selected),
        baseline_ids,
        "equal declaration keys and facts retain their type identities"
    );

    for (label, mutate) in [
        (
            "swap source origins",
            Box::new(|document: &mut Value| {
                let a = node_named_mut(document, &id("A")).unwrap()["origin"].clone();
                let b = node_named_mut(document, &id("B")).unwrap()["origin"].clone();
                node_named_mut(document, &id("A")).unwrap()["origin"] = b;
                node_named_mut(document, &id("B")).unwrap()["origin"] = a;
            }) as Box<dyn Fn(&mut Value)>,
        ),
        (
            "change generated version",
            Box::new(|document: &mut Value| {
                node_named_mut(document, &id("Count")).unwrap()["origin"]["generated"]
                    ["generatorVersion"] = json!("9.9.9");
            }),
        ),
        (
            "reverse generated inputs",
            Box::new(|document: &mut Value| {
                node_named_mut(document, &id("Count")).unwrap()["origin"]["generated"]
                    ["inputIdentities"] = json!([id("B"), id("A")]);
            }),
        ),
        (
            "remove optional source endLine",
            Box::new(|document: &mut Value| {
                node_named_mut(document, &id("A")).unwrap()["origin"]["source"]
                    .as_object_mut()
                    .unwrap()
                    .remove("endLine");
            }),
        ),
        (
            "replace generated origin with source origin",
            Box::new(|document: &mut Value| {
                node_named_mut(document, &id("Count")).unwrap()["origin"] = json!({
                    "source": {
                        "sourceIdentity": "ix://test/origin/spec",
                        "path": "spec/Count.md",
                        "startLine": 9,
                        "startColumn": 1,
                    }
                });
            }),
        ),
    ] {
        let mut mutant = tc213_fixture();
        mutate(&mut mutant);
        let actual = tc213_retained_map(&mutant);
        assert_eq!(actual.0, baseline.0, "{label} must not re-key declarations");
        assert_ne!(
            actual.1, baseline.1,
            "{label} must remain observable by key"
        );
    }
}

/// Admit a K2-derived package as model `M` and assemble a source unit which
/// uses its record and event value types. This deliberately runs the public
/// intake -> normalization -> PackageDeclarations::assemble path.
fn assemble_k2_unit(document: &Value, declarations: &str) -> PackageDeclarations {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let bytes = serde_json::to_vec(document).expect("K2-derived fixture serializes");
    let packages = crate::package_input([bytes.as_slice()]).unwrap();
    assert_eq!(packages.iter().count(), 1, "one K2-derived model package");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {PACKAGE:?};\n\
         {declarations}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("test", "tc235-assembly"),
        "tc235-assembly.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the source unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the source unit");
    let selected = crate::kernel::admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("I1 admits and normalizes the K2-derived model");
    crate::kernel::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        selected,
        Vec::new(),
    )
    .unwrap_or_else(|refusal| panic!("model value assembly succeeds: {refusal:?}"))
}

/// Intake's own admitted record keys remain the exact original inventory of
/// the completed view, including declarations without effective entries.
#[trace("TC-213", "FR-081-AC-1")]
#[test]
fn admitted_original_keys_survive_normalization() {
    let document = k2();
    let bytes = serde_json::to_vec(&document).expect("K2 serializes");
    let offered = crate::package_input([bytes.as_slice()]).unwrap();
    let selection = DomainPackageRef {
        identity: PACKAGE.to_owned(),
    };
    let (_, admitted) = admit(
        selection.identity.as_str(),
        &offered,
        IntakeLimits::default(),
    )
    .expect("S1 admits K2");
    let admitted_records =
        crate::kernel::read_records(PACKAGE, &admitted).expect("reader admits K2 records");
    let admitted_keys: BTreeSet<_> = admitted_records
        .iter()
        .map(|record| record.key().clone())
        .collect();
    let package = crate::kernel::read_domain_package(selection, &admitted)
        .expect("reader retains K2 origins");
    let view = match crate::kernel::normalize_with_meter(
        &package,
        ModelNormalizationLimits::UNLIMITED,
    )
    .0
    {
        NormalizeOutcome::Completed(view) => view,
        other => panic!("K2 normalization must complete: {other:?}"),
    };
    let retained_keys: BTreeSet<_> = view
        .domain_package()
        .records
        .iter()
        .map(|record| record.key().clone())
        .collect();
    assert_eq!(retained_keys, admitted_keys);
    for key in &admitted_keys {
        assert!(
            view.domain_package().original(key).is_some(),
            "missing origin for {key:?}"
        );
    }
    let effective_origins: BTreeSet<_> = view
        .declarations()
        .iter()
        .map(|entry| entry.original().clone())
        .collect();
    assert!(effective_origins.is_subset(&admitted_keys));
    assert!(effective_origins.contains(&DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("OrderLifecycle/place")
    }));
    assert!(!effective_origins.contains(&DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("OrderManagement")
    }));
    assert!(!effective_origins.contains(&DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("Instant")
    }));
}

/// The original inventory includes a scalar even though phase 2 gives it no
/// effective entry or derivation charge.
#[trace("FR-081-AC-8", "FSpec-TC-195", "FSpec-FR-150-AC-9")]
#[test]
fn scalar_original_has_no_effective_entry_or_extra_charge() {
    let mut scalar = declaration("Instant", "value", json!({}));
    scalar["target"] = json!("ix://filament/native/Timestamp");
    let document = domain_document(
        vec![
            declaration(
                "Order",
                "thing",
                json!({
                    "identityFields": [id("Order/order_id")],
                    "fields": [field("Order", "order_id", "ix://filament/native/UUID")],
                    "operations": [operation("Order", "submit")],
                }),
            ),
            declaration(
                "Draft",
                "thing",
                json!({
                    "identityFields": [id("Order/order_id")],
                    "supertypes": [id("Order")],
                }),
            ),
            scalar,
        ],
        vec![
            construct("thing", meaning::OBJECT_TYPE),
            construct("value", meaning::VALUE_TYPE),
        ],
    );
    let package = read_k2(&document).expect("two objects, a field, operation, and scalar admit");
    let admitted_keys: BTreeSet<_> = package
        .records
        .iter()
        .map(|record| record.key().clone())
        .collect();
    let expected: BTreeSet<_> = [
        "Order",
        "Draft",
        "Order/order_id",
        "Order/submit",
        "Instant",
    ]
    .into_iter()
    .map(|node| DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id(node),
    })
    .collect();
    assert_eq!(admitted_keys, expected);
    for key in &expected {
        assert_eq!(
            package.original(key).map(|original| &original.origin),
            Some(&origin(
                key.node
                    .strip_prefix(&format!("ix://{PACKAGE}/"))
                    .expect("fixture key prefix")
            ))
        );
    }
    let (outcome, meter) =
        crate::kernel::normalize_with_meter(&package, ModelNormalizationLimits::UNLIMITED);
    let NormalizeOutcome::Completed(view) = outcome else {
        panic!("phase-2 fixture must normalize: {outcome:?}");
    };
    let effective: BTreeSet<_> = view
        .declarations()
        .iter()
        .map(|entry| entry.original().clone())
        .collect();
    assert_eq!(
        effective,
        expected
            .into_iter()
            .filter(|key| key.node != id("Instant"))
            .collect()
    );
    let without_scalar = domain_document(
        document["types"]
            .as_array()
            .expect("types array")
            .iter()
            .filter(|value| value["identity"] != id("Instant"))
            .cloned()
            .collect(),
        vec![construct("thing", meaning::OBJECT_TYPE)],
    );
    let control = read_k2(&without_scalar).expect("control admits");
    let (control_outcome, control_meter) =
        crate::kernel::normalize_with_meter(&control, ModelNormalizationLimits::UNLIMITED);
    assert!(matches!(control_outcome, NormalizeOutcome::Completed(_)));
    for charge in [
        NormalizationChargePoint::NormalizeFact,
        NormalizationChargePoint::NormalizeDeclaration,
    ] {
        let count = |meter: &fsl_semantics::model::accounting::NormalizationMeter| {
            meter
                .admitted_charges()
                .iter()
                .filter(|point| **point == charge)
                .count()
        };
        assert_eq!(
            count(&meter),
            count(&control_meter),
            "scalar must not add {charge:?}"
        );
    }
}

fn read_refusals(document: &Value) -> Vec<ModelRefusal> {
    let bytes = serde_json::to_vec(document).expect("fixture serializes");
    let offered = crate::package_input([bytes.as_slice()]).unwrap();
    let selection = DomainPackageRef {
        identity: PACKAGE.to_owned(),
    };
    let (_selection, admitted) = admit(
        selection.identity.as_str(),
        &offered,
        IntakeLimits::default(),
    )
    .expect("S1 admits the authored package bytes");
    crate::kernel::read_records(PACKAGE, &admitted).expect_err("mutation must refuse")
}

/// The typed member path for the spec's spelling of it.
fn member(path: &str) -> MemberPath {
    path.parse().expect("the row's member path is well-formed")
}

/// The typed member paths of a `derivation-conflict`: each `(type, path)`
/// is the spec's `<type>.<member>`, the redefining side first.
fn assert_derivation_paths(refusal: &ModelRefusal, expected: &[(&str, &str)]) {
    let ModelRefusalCause::DerivationConflict { paths, .. } = &refusal.cause else {
        panic!("expected derivation-conflict, got {refusal:?}");
    };
    let expected: Vec<_> = expected
        .iter()
        .map(|(owner, path)| (id(owner), member(path)))
        .collect();
    let actual: Vec<_> = paths
        .iter()
        .map(|path| (path.owner.node.clone(), path.member.clone()))
        .collect();
    assert_eq!(actual, expected);
}

/// One typed `invalid_model_binding`/`malformed-declaration` naming `node`
/// at member path `path`.
fn assert_malformed_refusal(document: &Value, node: &str, path: &str, charges: usize) {
    let refusals = normalized_refusals(document, charges);
    assert_eq!(refusals.len(), 1, "one M08/M09 refusal: {refusals:?}");
    assert_malformed_at(&refusals[0], &id(node), path);
}

/// One typed `unsupported_construct`/`declaration-form` naming `node` at
/// member path `path`.
fn assert_unsupported_refusal(document: &Value, node: &str, path: &str, charges: usize) {
    let refusals = normalized_refusals(document, charges);
    assert_eq!(refusals.len(), 1, "one M08/M09 refusal: {refusals:?}");
    assert_unsupported_at(&refusals[0], &id(node), path);
}

fn assert_unsupported_at(refusal: &ModelRefusal, node: &str, path: &str) {
    assert_eq!(refusal.code, Code::UnsupportedConstruct);
    assert_eq!(refusal.cause.as_str(), "declaration-form");
    let ModelRefusalCause::UnsupportedDeclarationForm {
        node: actual,
        member: actual_member,
        ..
    } = &refusal.cause
    else {
        panic!("expected declaration-form, got {refusal:?}");
    };
    assert_eq!(actual, node);
    assert_eq!(actual_member, &member(path));
}

/// One typed intake `missing_declaration`/`missing-name` on `node` whose
/// reader pointer is `path` and whose absent declaration is `reference`.
fn assert_missing_refusal(
    document: &Value,
    node: &str,
    path: &str,
    member_path: &str,
    reference: &str,
) {
    let refusals = intake_refusals(document);
    assert_eq!(refusals.len(), 1, "one M08/M09 refusal: {refusals:?}");
    assert_eq!(refusals[0].code, Code::MissingDeclaration);
    assert_eq!(refusals[0].cause.as_str(), "missing-name");
    let ModelRefusalCause::IntakeMissingDeclaration {
        node: actual,
        reference: absent,
        path: actual_path,
        member: actual_member,
        ..
    } = &refusals[0].cause
    else {
        panic!("expected intake missing-name, got {refusals:?}");
    };
    assert_eq!(actual, &id(node));
    assert_eq!(absent, &id(reference));
    assert_eq!(actual_path.as_str(), path);
    assert_eq!(actual_member, &member(member_path));
}

fn assert_process_duplicate_step_refusal(document: &Value) {
    let refusals = intake_refusals(document);
    assert_eq!(
        refusals.len(),
        1,
        "one process duplicate refusal: {refusals:?}"
    );
    assert_eq!(refusals[0].code, Code::InvalidModelBinding);
    let ModelRefusalCause::ConflictingBinding {
        key,
        member: actual,
    } = &refusals[0].cause
    else {
        panic!(
            "expected conflicting process step, got {:?}",
            refusals[0].cause
        );
    };
    assert_eq!(key.node, id("Fulfilment"));
    assert_eq!(actual.as_ref(), Some(&member("TypeDefinition.steps[3]")));
}

fn assert_process_non_event_refusal(document: &Value) {
    let refusals = normalized_refusals(document, 21);
    assert_eq!(
        refusals.len(),
        1,
        "one process non-event refusal: {refusals:?}"
    );
    assert_eq!(refusals[0].code, Code::InvalidModelBinding);
    assert_malformed_at(
        &refusals[0],
        &id("Fulfilment"),
        "TypeDefinition.steps[1].emits[0]",
    );
}

fn assert_process_missing_event_refusal(document: &Value, reference: &str) {
    let refusals = intake_refusals(document);
    assert_eq!(refusals.len(), 1, "one process event refusal: {refusals:?}");
    assert_eq!(refusals[0].code, Code::MissingDeclaration);
    let ModelRefusalCause::IntakeMissingDeclaration {
        node,
        reference: actual,
        path,
        member: actual_member,
        ..
    } = &refusals[0].cause
    else {
        panic!(
            "expected intake missing declaration, got {:?}",
            refusals[0].cause
        );
    };
    assert_eq!(node, &id("Fulfilment"));
    assert_eq!(actual, &id(reference));
    assert_eq!(path.as_str(), "/types/5/steps/1/emits/0");
    assert_eq!(actual_member, &member("TypeDefinition.steps[1].emits[0]"));
}

/// FR-506-AC-1: `normalize.record` is charged once per declaration record
/// intake builds from a domain-package IR node. Nested operation parameters,
/// results, frame entries and variant cases are not separate records.
fn assert_record_charge_count(meter: &NormalizationMeter, expected: usize) {
    assert_eq!(
        meter
            .admitted_charges()
            .iter()
            .filter(|charge| **charge == NormalizationChargePoint::NormalizeRecord)
            .count(),
        expected,
        "TC-235 normalize.record charge count",
    );
}

fn record_charges(
    document: &DomainPackage,
    expected: usize,
) -> fsl_semantics::model::normalize::EffectiveView {
    let (outcome, meter) =
        crate::kernel::normalize_with_meter(document, ModelNormalizationLimits::default());
    let NormalizeOutcome::Completed(view) = outcome else {
        panic!("normalization must complete, got {outcome:?}");
    };
    assert_record_charge_count(&meter, expected);
    view
}

/// M01: literal TC-235 K2 must admit as 21 declarations and normalize with
/// exactly 21 `normalize.record` charges. Instant uses FCD's native Timestamp
/// alias form, Money uses the canonical native Integer name, and the state
/// transition guard names the declared clauseId.
///
/// Mutation used (derived by reading `normalize` in `model/normalize.rs`,
/// not executed): shortening the `0..declared_record_count` charge loop by one
/// flips the `normalize.record` count assertion from 21 to 20. Dropping the
/// `intake` reader for any one meaning removes that record, which flips the
/// `package.records.len() == 21` assertion and the matching payload
/// assertion (states, transitions, steps, `persists`, namespace members).
#[test]
fn tc235_m01_literal_k2_is_admitted_as_declared() {
    let document = k2();
    let bytes = serde_json::to_vec(&document).expect("K2 serializes");
    let offered = crate::package_input([bytes.as_slice()]).unwrap();
    let selection = DomainPackageRef {
        identity: PACKAGE.to_owned(),
    };
    let (selection, admitted) = admit(
        selection.identity.as_str(),
        &offered,
        IntakeLimits::default(),
    )
    .expect("S1 admits the authored package bytes");
    let package = crate::kernel::read_domain_package(selection, &admitted)
        .expect("TC-235 K2 must reach the semantic model reader");
    assert_eq!(package.records.len(), 21, "K2's declared source count");
    let record = |node: &str| {
        package
            .records
            .iter()
            .find(|record| record.key() == &package_key(node))
            .unwrap_or_else(|| panic!("M01 retains source record {node}"))
    };

    let DomainPackageRecord::RecordValueType(money) = record("Money") else {
        panic!("M01 Money has record-value-type meaning");
    };
    assert!(money.identity_fields.is_empty());

    let DomainPackageRecord::EventType(event) = record("OrderPlaced") else {
        panic!("M01 OrderPlaced has event-type meaning");
    };
    assert_eq!(
        event.occurrence_field,
        Some(package_key("OrderPlaced/occurred_at"))
    );
    let DomainPackageRecord::FieldMember(occurrence) = record("OrderPlaced/occurred_at") else {
        panic!("M01 event occurrence remains an authored field");
    };
    assert_eq!(
        crate::kernel::built(
            occurrence
                .value_type
                .identity(&crate::kernel::bounds(), &crate::kernel::storage())
        ),
        id("Instant")
    );
    let DomainPackageRecord::ScalarType(instant) = record("Instant") else {
        panic!("M01 Instant remains a scalar alias");
    };
    assert_eq!(
        instant.domain,
        fsl_semantics::model::domain_package::ScalarValueDomain::Native(
            fsl_semantics::model::domain_package::NativeValueType::Timestamp,
        ),
    );

    let DomainPackageRecord::StateMachine(machine) = record("OrderLifecycle") else {
        panic!("M01 OrderLifecycle has state-machine meaning");
    };
    assert_eq!(
        machine
            .states
            .iter()
            .map(|state| state.name.as_str())
            .collect::<Vec<_>>(),
        ["Draft", "Placed", "Cancelled"],
    );
    assert_eq!(
        machine
            .transitions
            .iter()
            .map(|transition| transition.key.node.as_str())
            .collect::<Vec<_>>(),
        [
            id("OrderLifecycle/transition0"),
            id("OrderLifecycle/transition1"),
            id("OrderLifecycle/transition2")
        ],
    );
    assert_eq!(
        machine.transitions[0].from,
        package_key("OrderLifecycle/Draft")
    );
    assert_eq!(
        machine.transitions[0].to,
        package_key("OrderLifecycle/Placed")
    );
    assert_eq!(
        machine.transitions[0].trigger,
        package_key("OrderLifecycle/place")
    );
    assert_eq!(
        machine.transitions[0].guard.as_deref(),
        Some("NotYetPlaced")
    );
    assert_eq!(machine.transitions[0].emits, [package_key("OrderPlaced")]);
    for (index, from, to) in [(1, "Draft", "Cancelled"), (2, "Placed", "Cancelled")] {
        let transition = &machine.transitions[index];
        assert_eq!(
            transition.from,
            package_key(&format!("OrderLifecycle/{from}"))
        );
        assert_eq!(transition.to, package_key(&format!("OrderLifecycle/{to}")));
        assert_eq!(transition.trigger, package_key("OrderLifecycle/cancel"));
        assert!(transition.emits.is_empty());
        assert_eq!(transition.guard, None);
    }
    // A machine's invariants are its owned `quire` clauses that no
    // transition names as a guard; `NotYetPlaced` is the guard of `[0]`, so
    // K2's `OrderLifecycle` has none.
    let guards: Vec<_> = machine
        .transitions
        .iter()
        .filter_map(|transition| transition.guard.as_deref())
        .map(|guard| id(&format!("OrderLifecycle/{guard}")))
        .collect();
    let invariants: Vec<_> = package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::Clause(clause)
                if clause.owner == machine.key
                    && clause.language == "filament"
                    && !guards.contains(&clause.key.node) =>
            {
                Some(clause.key.node.clone())
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(guards, [id("OrderLifecycle/NotYetPlaced")]);
    assert!(invariants.is_empty(), "NotYetPlaced is no invariant");
    assert!(machine
        .transitions
        .iter()
        .all(|transition| transition.path.starts_with("/types/")));

    let DomainPackageRecord::Process(process) = record("Fulfilment") else {
        panic!("M01 Fulfilment has process meaning");
    };
    assert_eq!(
        process.identity_fields,
        [package_key("Fulfilment/correlation_id")]
    );
    assert_eq!(
        process
            .steps
            .iter()
            .map(|step| step.name.as_str())
            .collect::<Vec<_>>(),
        ["receive_order", "reserve_stock", "await_shipment"],
    );
    assert_eq!(process.steps[0].consumes, [package_key("OrderPlaced")]);
    assert_eq!(
        process
            .steps
            .iter()
            .map(|step| step.step_kind)
            .collect::<Vec<_>>(),
        [
            fsl_semantics::model::domain_package::ProcessStepKind::Event,
            fsl_semantics::model::domain_package::ProcessStepKind::Command,
            fsl_semantics::model::domain_package::ProcessStepKind::Wait,
        ],
    );
    assert!(process.steps.iter().all(|step| step.emits.is_empty()));

    let DomainPackageRecord::PersistenceInterface(storage) = record("OrderStore") else {
        panic!("M01 OrderStore has persistence-interface meaning");
    };
    assert_eq!(storage.persists, [package_key("Order")]);
    let operations = package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::OperationMember(operation)
                if operation.owner == package_key("OrderStore") =>
            {
                Some(operation.key.clone())
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        operations,
        [
            package_key("OrderStore/get"),
            package_key("OrderStore/save")
        ]
    );

    let DomainPackageRecord::Namespace(namespace) = record("OrderManagement") else {
        panic!("M01 OrderManagement has namespace meaning");
    };
    assert_eq!(
        namespace.members,
        [
            package_key("Order"),
            package_key("Money"),
            package_key("OrderPlaced")
        ],
    );
    assert_eq!(
        namespace
            .vocabulary
            .iter()
            .map(|term| term.term.as_str())
            .collect::<Vec<_>>(),
        ["Place"],
    );

    let mut keys: Vec<DeclarationKey> = package
        .records
        .iter()
        .map(|record| record.key().clone())
        .collect();
    keys.sort();
    let mut expected: Vec<DeclarationKey> = [
        "Order",
        "Order/order_id",
        "Order/total",
        "Instant",
        "Money",
        "Money/amount_minor",
        "Money/currency",
        "OrderPlaced",
        "OrderPlaced/occurred_at",
        "OrderPlaced/order_id",
        "OrderLifecycle",
        "OrderLifecycle/placed",
        "OrderLifecycle/place",
        "OrderLifecycle/cancel",
        "OrderLifecycle/NotYetPlaced",
        "Fulfilment",
        "Fulfilment/correlation_id",
        "OrderStore",
        "OrderStore/get",
        "OrderStore/save",
        "OrderManagement",
    ]
    .iter()
    .map(|node| DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id(node),
    })
    .collect();
    expected.sort();
    assert_eq!(keys, expected, "K2's 21 declared keys");
    assert!(
        package.records.iter().any(|record| matches!(record,
            DomainPackageRecord::RecordValueType(record) if record.key.node == id("Money"))),
        "Money is a record value type"
    );
    let (outcome, meter) =
        crate::kernel::normalize_with_meter(&package, ModelNormalizationLimits::default());
    let NormalizeOutcome::Completed(view) = outcome else {
        panic!("M01 K2 normalization must admit, got {outcome:?}");
    };
    assert_eq!(
        meter
            .admitted_charges()
            .iter()
            .filter(|charge| **charge == NormalizationChargePoint::NormalizeRecord)
            .count(),
        21,
        "M01 charges normalize.record once per original declaration",
    );
    assert!(view
        .type_identities()
        .contains_key(&filament_checked::key::DeclarationKey {
            package: PACKAGE.to_owned(),
            node: id("Money"),
        }));
    assert!(view
        .type_identities()
        .contains_key(&package_key("OrderPlaced")));
    assert!(view
        .type_identities()
        .contains_key(&package_key("OrderLifecycle")));
    let process = filament_checked::key::DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("Fulfilment"),
    };
    assert!(
        view.type_identities().contains_key(&process),
        "a process has an effective receiver type identity"
    );
    assert!(
        view.object_universe_of(&process).is_some(),
        "process runs retain their object universe"
    );
    let persistence = filament_checked::key::DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("OrderStore"),
    };
    assert!(
        view.type_identities().contains_key(&persistence),
        "a persistence interface has an effective operation-owner identity"
    );
    assert!(
        view.object_universe_of(&persistence).is_none(),
        "a persistence interface does not gain an object universe"
    );
    assert!(!view
        .type_identities()
        .contains_key(&filament_checked::key::DeclarationKey {
            package: PACKAGE.to_owned(),
            node: id("OrderManagement"),
        }));
}

/// M03: record-value meanings reject identity and operations, while retaining
/// both native `quire` invariants and foreign-language clauses as originals.
///
/// Mutation used (derived by reading `model/normalize.rs` and, for run 3 and
/// run 4, `read_clauses` in `model/intake.rs`; not executed), one per run: run
/// 1, removing the `identity_fields` refusal for a record value type flips `NormalizeOutcome::Refused` to `Completed`, failing the
/// `let ... else` before the code/locus asserts; run 2, skipping the
/// `declared_operations` refusal loop does the same for the 22-charge
/// operation run; run 3, dropping the clause record from `read_clauses` fails
/// the `package.original(&invariant_key).is_some()` assertion; run 4,
/// rewriting the clause language fails `assert_eq!(foreign.language, "ocl")`.
#[trace("FSpec-TC-235", "FSpec-FR-208-AC-4")]
#[test]
fn tc235_m03_record_shape_and_clause_meanings() {
    let identity_document = mutate_k2(|document| {
        type_named_mut(document, "Money")["identityFields"] = json!([id("Money/currency")]);
    });
    let package = read_k2(&identity_document).expect("reader retains the identity field");
    let (outcome, meter) =
        crate::kernel::normalize_with_meter(&package, ModelNormalizationLimits::default());
    assert_record_charge_count(&meter, 21);
    let NormalizeOutcome::Refused(refusals) = outcome else {
        panic!("M03 run 1 must refuse during normalization, got {outcome:?}");
    };
    assert_eq!(refusals.len(), 1);
    assert_eq!(refusals[0].code, Code::InvalidModelBinding);
    assert_malformed_at(&refusals[0], &id("Money"), "TypeDefinition.identityFields");

    let operation_document = mutate_k2(|document| {
        type_named_mut(document, "Money")["operations"] = json!([operation("Money", "add")]);
    });
    let package = read_k2(&operation_document).expect("reader retains the operation");
    let (outcome, meter) =
        crate::kernel::normalize_with_meter(&package, ModelNormalizationLimits::default());
    assert_record_charge_count(&meter, 22);
    let NormalizeOutcome::Refused(refusals) = outcome else {
        panic!("M03 run 2 must refuse during normalization, got {outcome:?}");
    };
    assert_eq!(refusals.len(), 1);
    assert_eq!(refusals[0].code, Code::UnsupportedConstruct);
    assert_unsupported_at(
        &refusals[0],
        &id("Money/add"),
        "TypeDefinition.operations[0]",
    );
    let ModelRefusalCause::UnsupportedDeclarationForm { what, .. } = &refusals[0].cause else {
        panic!("M03 run 2 must be declaration-form");
    };
    assert_eq!(what, &format!("{}:operations", meaning::RECORD_VALUE_TYPE));

    let invariant_document = mutate_k2(|document| {
        type_named_mut(document, "Money")["clauses"] =
            json!([clause("Money", "NonNegative", "self.amount_minor >= 0")]);
    });
    let package = read_k2(&invariant_document).expect("Filament clause is admitted");
    let invariant_key = filament_checked::key::DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("Money/NonNegative"),
    };
    assert!(package.original(&invariant_key).is_some());
    let view = record_charges(&package, 22);
    let owner = view.type_identities()[&filament_checked::key::DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("Money"),
    }]
        .clone();
    assert!(view.declarations().iter().any(|declaration| {
        declaration.visible()
            && *declaration.original() == invariant_key
            && declaration.owner_effective_type() == Some(owner.clone())
    }));

    let foreign_document = mutate_k2(|document| {
        let mut foreign = clause("Money", "NonNegative", "self.amount_minor >= 0");
        foreign["language"] = json!("ocl");
        let source = json!({
            "sourceIdentity": id("spec"),
            "path": "spec.fspec",
            "startLine": 7,
            "startColumn": 3,
            "endLine": 7,
            "endColumn": 40,
        });
        foreign["sourceSpan"] = source.clone();
        foreign["origin"] = json!({ "source": source });
        type_named_mut(document, "Money")["clauses"] = json!([foreign]);
    });
    let package = read_k2(&foreign_document).expect("foreign-language clause is retained");
    let foreign_key = filament_checked::key::DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("Money/NonNegative"),
    };
    let DomainPackageRecord::Clause(foreign) = package
        .records
        .iter()
        .find(|record| record.key() == &foreign_key)
        .expect("foreign clause remains a typed original")
    else {
        panic!("M03 run 4 must retain a clause record");
    };
    assert_eq!(foreign.language, "ocl");
    assert_eq!(foreign.text, "self.amount_minor >= 0");
    // The clause is kept with its source span, unchanged.
    assert_eq!(
        package
            .original(&foreign_key)
            .expect("the foreign clause keeps its original provenance")
            .origin,
        json!({ "source": {
            "sourceIdentity": id("spec"),
            "path": "spec.fspec",
            "startLine": 7,
            "startColumn": 3,
            "endLine": 7,
            "endColumn": 40,
        }}),
    );
    let view = record_charges(&package, 22);
    assert!(!view
        .declarations()
        .iter()
        .any(|declaration| *declaration.original() == foreign_key));
}

/// Supporting control for the later full M17 vector: a record subtype keeps
/// its inherited field and invariant with its local field under one effective
/// type, and its parent is not silently substituted for the subtype identity.
#[test]
fn record_value_subtype_preserves_effective_fields_support() {
    let types = vec![
        declaration(
            "Order",
            "thing",
            json!({
                "identityFields": [id("Order/order_id")],
                "fields": [field("Order", "order_id", "ix://filament/native/UUID"),
                           field("Order", "total", &id("Money"))],
            }),
        ),
        declaration(
            "Money",
            "money",
            json!({
                "fields": [field("Money", "amount_minor", "ix://filament/native/Integer"),
                           field("Money", "currency", "ix://filament/native/String")],
                "clauses": [clause("Money", "NonNegative", "self.amount_minor >= 0")],
            }),
        ),
        declaration(
            "TaxedMoney",
            "money",
            json!({
                "supertypes": [id("Money")],
                "fields": [field("TaxedMoney", "tax_minor", "ix://filament/native/Integer")],
            }),
        ),
    ];
    let document = domain_document(
        types,
        vec![
            construct("thing", meaning::OBJECT_TYPE),
            construct("money", meaning::RECORD_VALUE_TYPE),
        ],
    );
    let package = read_k2(&document)
        .expect("reader admits the record-value slice without event declarations");
    let view = record_charges(&package, 9);
    let taxed_key = filament_checked::key::DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("TaxedMoney"),
    };
    let taxed_type = view.type_identities()[&taxed_key].clone();
    let mut effective_fields: Vec<_> = view
        .declarations()
        .iter()
        .filter(|entry| entry.visible() && entry.owner_effective_type() == Some(taxed_type.clone()))
        .map(|entry| entry.original().node.clone())
        .collect();
    // FR-150 sorts effective declarations by identity; these same-package
    // node identities therefore use lexical order here.
    effective_fields.sort();
    assert_eq!(
        effective_fields,
        [
            id("Money/NonNegative"),
            id("Money/amount_minor"),
            id("Money/currency"),
            id("TaxedMoney/tax_minor")
        ]
    );
    assert!(view.object_universe_of(&taxed_key).is_none());
}

fn k2_record_event_subtype_slice(strip_money_string: bool) -> Value {
    mutate_k2(|document| {
        if strip_money_string {
            // QSL-781 owns native String admission. Keep this dependency out
            // of the record/event assembly control while preserving the
            // authored K2 subtype and inherited-field behavior.
            type_named_mut(document, "Money")["fields"] = json!([field(
                "Money",
                "amount_minor",
                "ix://filament/native/Integer"
            )]);
        }
        document["types"].as_array_mut().unwrap().retain(|ty| {
            ty["identity"] != id("OrderManagement") && ty["identity"] != id("OrderLifecycle")
        });
        document["constructs"]
            .as_array_mut()
            .unwrap()
            .retain(|construct| {
                construct["construct"]["meaning"] != meaning::NAMESPACE
                    && construct["construct"]["meaning"] != meaning::STATE_MACHINE
            });
        document["types"].as_array_mut().unwrap().extend([
            declaration(
                "TaxedMoney",
                "money",
                json!({
                    "supertypes": [id("Money")],
                    "fields": [field("TaxedMoney", "tax_minor", "ix://filament/native/Integer")],
                }),
            ),
            declaration(
                "ExpressOrderPlaced",
                "happened",
                json!({
                    "supertypes": [id("OrderPlaced")],
                    "occurrenceField": id("OrderPlaced/occurred_at"),
                    "fields": [field(
                        "ExpressOrderPlaced",
                        "promised_by",
                        &id("Instant"),
                    )],
                }),
            ),
        ]);
    })
}

#[trace("FR-056-AC-18", "FR-056-AC-21", "TC-235")]
#[test]
fn tc235_taxed_money_assembly_resolves_composite_name_and_inherited_fields() {
    let document = k2_record_event_subtype_slice(true);

    let package = read_k2(&document).expect("K2 record/event subtype slice reads");
    let view = record_charges(&package, package.records.len());
    for (child, parent) in [
        ("TaxedMoney", "Money"),
        ("ExpressOrderPlaced", "OrderPlaced"),
    ] {
        let key = filament_checked::key::DeclarationKey {
            package: PACKAGE.to_owned(),
            node: id(child),
        };
        let parent_key = filament_checked::key::DeclarationKey {
            package: PACKAGE.to_owned(),
            node: id(parent),
        };
        let record = package
            .records
            .iter()
            .find(|record| record.key() == &key)
            .expect("the subtype is retained as an original declaration");
        let supertypes = match record {
            DomainPackageRecord::RecordValueType(record) => &record.supertypes,
            DomainPackageRecord::EventType(record) => &record.supertypes,
            other => panic!("expected a record/event subtype, got {other:?}"),
        };
        assert_eq!(supertypes, &[parent_key]);
        let child_id = view.type_identities()[&key].clone();
        let effective_fields: Vec<_> = view
            .declarations()
            .iter()
            .filter(|entry| {
                entry.visible() && entry.owner_effective_type() == Some(child_id.clone())
            })
            .map(|entry| entry.original().node.as_str())
            .collect();
        assert!(
            effective_fields
                .iter()
                .any(|field| field.starts_with(&id(parent))),
            "{child} retains the parent's effective members: {effective_fields:?}"
        );
    }

    let assembled = assemble_k2_unit(
        &document,
        "function taxedTotal using v(money: M::TaxedMoney): Integer pure { 0 }",
    );
    let composite_fields = |name: &str| {
        let declaration = assembled
            .types
            .composites()
            .find(|declaration| declaration.name() == name)
            .unwrap_or_else(|| panic!("{name} is assembled"));
        let filament_semantic_value::declaration::CompositeShape::Record(fields) =
            declaration.shape()
        else {
            panic!("{name} is a record composite");
        };
        let mut names = fields
            .iter()
            .map(|field| field.name().to_owned())
            .collect::<Vec<_>>();
        names.sort();
        names
    };
    assert_eq!(
        composite_fields("M::TaxedMoney"),
        ["amount_minor", "tax_minor"]
    );
    assert_eq!(
        assembled
            .functions
            .iter()
            .map(|function| function.name.as_str())
            .collect::<Vec<_>>(),
        ["taxedTotal"]
    );
}

#[trace("FR-056-AC-18", "TC-235")]
#[test]
fn tc235_k2_money_and_order_placed_composites_require_qsl_781() {
    let document = k2();
    let assembled = assemble_k2_unit(
        &document,
        "function moneyValue using v(money: M::Money): Integer pure { 0 }\n\
         function eventValue using v(placed: M::OrderPlaced): Boolean pure { true }",
    );
    let money = assembled
        .types
        .composites()
        .find(|declaration| declaration.name() == "M::Money")
        .expect("K2 Money is assembled with its source name");
    let filament_semantic_value::declaration::CompositeShape::Record(fields) = money.shape() else {
        panic!("K2 Money is a record composite");
    };
    assert!(fields.iter().any(|field| field.name() == "currency"));
    assert!(assembled
        .types
        .composites()
        .any(|declaration| declaration.name() == "M::OrderPlaced"));
}

/// The Money / TaxedMoney record slice of K2, alone.
fn money_slice_document() -> Value {
    let mut document = k2_record_event_subtype_slice(true);
    // Only the record slice is under test: the rest of K2 does not check
    // today because of the String/Uuid/Timestamp lowering arm that PR #789
    // replaces.
    let kept = ["Money", "TaxedMoney"];
    document["types"]
        .as_array_mut()
        .unwrap()
        .retain(|ty| kept.iter().any(|name| ty["identity"] == id(name)));
    document["constructs"]
        .as_array_mut()
        .unwrap()
        .retain(|construct| construct["construct"]["meaning"] == meaning::RECORD_VALUE_TYPE);
    document
}

#[trace("FR-056-AC-18", "TC-235")]
#[test]
fn tc235_record_subtype_value_conforms_to_parent_typed_parameter() {
    let document = k2_record_event_subtype_slice(true);
    let declarations = assemble_k2_unit(
        &document,
        "function acceptsMoney using v(money: M::Money): Integer pure { 0 }\n\
         function taxedTotal using v(money: M::TaxedMoney): Integer pure { acceptsMoney(money) }",
    );
    assert!(declarations
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator
        )
        .is_ok());
}

/// A parent value is refused at a child-typed parameter at check time.
#[trace("FR-056-AC-18", "TC-235")]
#[test]
fn tc235_record_parent_value_is_refused_at_child_typed_parameter() {
    let declarations = assemble_k2_unit(
        &money_slice_document(),
        "function needsTaxed using v(money: M::TaxedMoney): Integer pure { 0 }\n\
         function plainTotal using v(money: M::Money): Integer pure { needsTaxed(money) }",
    );
    let refusals = declarations
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("a parent value does not conform to its child");
    assert!(
        refusals.iter().all(|refusal| matches!(
            refusal.cause.as_ref(),
            fsl_semantics::check::CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch)
        )),
        "{refusals:?}"
    );
}

/// M07: processes retain their run identity and ordered event steps, while
/// ordinary operations and invariants use the object-type member readers.
#[trace("FSpec-TC-235")]
#[test]
fn tc235_m07_process_binder() {
    let package = read_k2(&k2()).expect("process admission");
    let _view = record_charges(&package, 21);
    let process = package
        .records
        .iter()
        .find_map(|record| match record {
            DomainPackageRecord::Process(process) if process.key.node == id("Fulfilment") => {
                Some(process)
            }
            _ => None,
        })
        .expect("Fulfilment process record");
    assert_eq!(
        process.identity_fields,
        vec![DeclarationKey {
            package: PACKAGE.to_owned(),
            node: id("Fulfilment/correlation_id"),
        }]
    );
    assert_eq!(
        process
            .steps
            .iter()
            .map(|step| step.name.as_str())
            .collect::<Vec<_>>(),
        vec!["receive_order", "reserve_stock", "await_shipment"]
    );
    assert_eq!(
        process
            .steps
            .iter()
            .map(|step| step.step_kind)
            .collect::<Vec<_>>(),
        vec![
            ProcessStepKind::Event,
            ProcessStepKind::Command,
            ProcessStepKind::Wait
        ]
    );
    assert_eq!(
        process.steps[0].consumes,
        vec![DeclarationKey {
            package: PACKAGE.to_owned(),
            node: id("OrderPlaced"),
        }]
    );
    assert!(process.steps[0].emits.is_empty());
    assert!(process.steps[1].consumes.is_empty());
    assert!(process.steps[1].emits.is_empty());
    assert!(process.steps[2].consumes.is_empty());
    assert!(process.steps[2].emits.is_empty());

    let mut document = k2();
    type_named_mut(&mut document, "Fulfilment")["identityFields"] = json!([]);
    let refusals = intake_refusals(&document);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_malformed_at(
        &refusals[0],
        &id("Fulfilment"),
        "TypeDefinition.identityFields",
    );

    let mut document = k2();
    type_named_mut(&mut document, "Fulfilment")["steps"] = json!([]);
    assert_malformed_refusal(&document, "Fulfilment", "TypeDefinition.steps", 21);

    let mut document = k2();
    type_named_mut(&mut document, "Fulfilment")["steps"]
        .as_array_mut()
        .unwrap()
        .push(json!({
            "identity": id("Fulfilment/reserve_stock"),
            "name": "reserve_stock",
            "stepKind": "command",
            "consumes": [],
            "emits": [],
            "origin": origin("Fulfilment/reserve_stock"),
        }));
    assert_process_duplicate_step_refusal(&document);

    let mut document = k2();
    type_named_mut(&mut document, "Fulfilment")["steps"][0]["consumes"] = json!([id("Money")]);
    assert_malformed_refusal(
        &document,
        "Fulfilment",
        "TypeDefinition.steps[0].consumes[0]",
        21,
    );

    let mut document = k2();
    type_named_mut(&mut document, "Fulfilment")["steps"][1]["emits"] = json!([id("Order")]);
    assert_process_non_event_refusal(&document);

    let mut document = k2();
    type_named_mut(&mut document, "Fulfilment")["steps"][1]["emits"] = json!([id("StockReserved")]);
    assert_process_missing_event_refusal(&document, "StockReserved");

    let mut document = k2();
    type_named_mut(&mut document, "Fulfilment")["operations"]
        .as_array_mut()
        .unwrap()
        .push(operation("Fulfilment", "restart"));
    let package = read_k2(&document).expect("process operation admission");
    let _view = record_charges(&package, 22);
    assert!(package.records.iter().any(|record| {
        matches!(record, DomainPackageRecord::OperationMember(operation)
            if operation.key.node == id("Fulfilment/restart"))
    }));

    let mut document = k2();
    type_named_mut(&mut document, "Fulfilment")["clauses"] = json!([clause(
        "Fulfilment",
        "Bounded",
        "self.correlation_id = self.correlation_id"
    )]);
    let package = read_k2(&document).expect("process invariant admission");
    let _view = record_charges(&package, 22);
    assert!(package.records.iter().any(|record| {
        matches!(record, DomainPackageRecord::Clause(clause)
            if clause.key.node == id("Fulfilment/Bounded"))
    }));
}

/// M08: persistence interfaces bind their object targets and operation
/// signatures, while storage contracts and clauses remain outside this
/// structural binder.
#[test]
fn tc235_m08_persistence_interface_binder() {
    let package = read_k2(&k2()).expect("M08 positive K2 admission");
    let view = record_charges(&package, 21);
    assert!(view
        .type_identities()
        .contains_key(&filament_checked::key::DeclarationKey {
            package: PACKAGE.to_owned(),
            node: id("Order")
        }));
    // M01: `persists: [Order]`.
    assert!(package.records.iter().any(|record| matches!(
        record,
        DomainPackageRecord::PersistenceInterface(interface)
            if interface.key.node == id("OrderStore")
                && interface.persists.iter().map(|key| key.node.clone()).eq([id("Order")])
    )));
    // FR-322-AC-25: a persistence interface is a declaring `model` node for
    // its operations, so it has an effective identity; it has no object
    // universe (FR-208: only a process does).
    let store = filament_checked::key::DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("OrderStore"),
    };
    assert!(view.type_identities().contains_key(&store));
    assert!(view.object_universe_of(&store).is_none());

    let mut document = k2();
    type_named_mut(&mut document, "OrderStore")["fields"] =
        json!([field("OrderStore", "cache", &id("Order"))]);
    assert_malformed_refusal(
        &document,
        "OrderStore/cache",
        "TypeDefinition.fields[0]",
        22,
    );

    let mut document = k2();
    type_named_mut(&mut document, "OrderStore")["operations"] = json!([]);
    assert_malformed_refusal(&document, "OrderStore", "TypeDefinition.operations", 19);

    let mut document = k2();
    type_named_mut(&mut document, "OrderStore")["persists"] = json!([]);
    assert_malformed_refusal(&document, "OrderStore", "TypeDefinition.persists", 21);

    let mut document = k2();
    type_named_mut(&mut document, "OrderStore")["persists"] = json!([id("Money")]);
    assert_malformed_refusal(&document, "OrderStore", "TypeDefinition.persists[0]", 21);

    let mut document = k2();
    type_named_mut(&mut document, "OrderStore")["persists"] = json!([id("Invoice")]);
    assert_missing_refusal(
        &document,
        "OrderStore",
        "/types/6/persists/0",
        "TypeDefinition.persists[0]",
        "Invoice",
    );

    let mut document = k2();
    type_named_mut(&mut document, "OrderStore")["clauses"] =
        json!([clause("OrderStore", "SaveContract", "true")]);
    type_named_mut(&mut document, "OrderStore")["operations"][1]["pre"] = json!(["SaveContract"]);
    assert_unsupported_refusal(&document, "OrderStore/save", "Operation.pre", 22);

    let mut document = k2();
    type_named_mut(&mut document, "OrderStore")["clauses"] =
        json!([clause("OrderStore", "Healthy", "true")]);
    assert_unsupported_refusal(
        &document,
        "OrderStore/Healthy",
        "TypeDefinition.clauses[0]",
        22,
    );

    // A refused clause names its own position, not the first.
    let mut document = k2();
    let mut foreign = clause("OrderStore", "Foreign", "true");
    foreign["language"] = json!("ocl");
    type_named_mut(&mut document, "OrderStore")["clauses"] =
        json!([foreign, clause("OrderStore", "Healthy", "true")]);
    assert_unsupported_refusal(
        &document,
        "OrderStore/Healthy",
        "TypeDefinition.clauses[1]",
        23,
    );
}

/// M09: namespaces preserve their ordered payload, never become effective
/// types, and reject field/operation members, namespace members, duplicate
/// membership, an absent member and Quire clauses with the typed refusal.
#[test]
fn tc235_m09_namespace_binder() {
    let mut document = k2();
    let package = read_k2(&document).expect("M09 K2 baseline admission");
    let namespace = package
        .original(&filament_checked::key::DeclarationKey {
            package: PACKAGE.to_owned(),
            node: id("OrderManagement"),
        })
        .expect("OrderManagement original");
    assert_eq!(namespace.meaning.as_deref(), Some(meaning::NAMESPACE));
    assert_eq!(namespace.origin, origin("OrderManagement"));
    // M01: members `[Order, Money, OrderPlaced]`, vocabulary `[Place]`.
    let key = |name: &str| filament_checked::key::DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id(name),
    };
    let record = package
        .records
        .iter()
        .find_map(|record| match record {
            DomainPackageRecord::Namespace(namespace)
                if namespace.key == key("OrderManagement") =>
            {
                Some(namespace)
            }
            _ => None,
        })
        .expect("OrderManagement retains its namespace record");
    assert_eq!(
        record.members,
        [key("Order"), key("Money"), key("OrderPlaced")]
    );
    assert_eq!(record.vocabulary.len(), 1);
    assert_eq!(record.vocabulary[0].term, "Place");
    let view = record_charges(&package, 21);
    assert!(!view
        .type_identities()
        .contains_key(&filament_checked::key::DeclarationKey {
            package: PACKAGE.to_owned(),
            node: id("OrderManagement")
        }));

    type_named_mut(&mut document, "OrderManagement")["fields"] = json!([field(
        "OrderManagement",
        "name",
        "ix://filament/native/String"
    )]);
    assert_malformed_refusal(
        &document,
        "OrderManagement/name",
        "TypeDefinition.fields[0]",
        22,
    );

    let mut document = k2();
    type_named_mut(&mut document, "OrderManagement")["operations"] =
        json!([operation("OrderManagement", "close")]);
    assert_malformed_refusal(
        &document,
        "OrderManagement/close",
        "TypeDefinition.operations[0]",
        22,
    );

    let mut document = k2();
    document["types"].as_array_mut().unwrap().push(declaration(
        "Billing",
        "context",
        json!({
            "members": [id("Order")],
            "vocabulary": [{"term": "Bill", "doc": "Bill an order", "origin": origin("Billing")}],
        }),
    ));
    assert_malformed_refusal(
        &document,
        "OrderManagement",
        "TypeDefinition.members[0]",
        22,
    );

    let mut document = k2();
    document["types"].as_array_mut().unwrap().push(declaration(
        "Outer",
        "context",
        json!({
            "members": [id("OrderManagement")],
            "vocabulary": [{"term": "Scope", "doc": "An outer scope", "origin": origin("Outer")}],
        }),
    ));
    assert_malformed_refusal(&document, "Outer", "TypeDefinition.members[0]", 22);

    let mut document = k2();
    type_named_mut(&mut document, "OrderManagement")["members"] =
        json!([id("Order"), id("Money"), id("OrderPlaced"), id("Ghost")]);
    assert_missing_refusal(
        &document,
        "OrderManagement",
        "/types/7/members/3",
        "TypeDefinition.members[3]",
        "Ghost",
    );

    let mut document = k2();
    type_named_mut(&mut document, "OrderManagement")["clauses"] =
        json!([clause("OrderManagement", "Scoped", "true")]);
    assert_unsupported_refusal(
        &document,
        "OrderManagement/Scoped",
        "TypeDefinition.clauses[0]",
        22,
    );
}

/// A foreign-package or native identity in `persists` or `members` is not a
/// missing name of this package: the foreign/native guard still applies.
#[test]
fn foreign_identity_in_persists_and_members_is_not_a_missing_name() {
    for foreign in ["ix://other/pkg/Thing", "ix://filament/native/Integer"] {
        let mut persists = k2();
        type_named_mut(&mut persists, "OrderStore")["persists"] = json!([foreign]);
        let mut members = k2();
        type_named_mut(&mut members, "OrderManagement")["members"] = json!([foreign]);
        for document in [persists, members] {
            let refusals = read_refusals(&document);
            assert!(!refusals.is_empty());
            assert!(
                refusals
                    .iter()
                    .all(|refusal| refusal.code != Code::MissingDeclaration),
                "{foreign}: {refusals:?}"
            );
        }
    }
}

/// The refusals of a document the semantic-IR reader refuses. Intake ends
/// there (FR-056), so there is no package to normalize or charge.
fn intake_refusals(document: &Value) -> Vec<ModelRefusal> {
    read_k2(document).expect_err("the semantic-IR reader refuses the document")
}

/// Relationship meaning checks end at intake and retain the authored end
/// member and the relationship's own source coordinates.
fn relationship_intake_refusals(document: &Value, expected: &[(&str, &str)]) {
    let refusals = intake_refusals(document);
    assert_eq!(refusals.len(), expected.len(), "{refusals:?}");
    for (refusal, (node, path)) in refusals.iter().zip(expected) {
        let identity = id(node);
        assert_malformed_at(refusal, &identity, path);
        let ModelRefusalCause::IntakeMalformedDeclaration { artifact, span, .. } = &refusal.cause
        else {
            unreachable!("assert_malformed_at checks the typed cause");
        };
        assert_eq!(artifact.as_deref(), Some(identity.as_str()));
        let coordinates = span.expect("the relationship retains its authored coordinates");
        assert_eq!(coordinates.start.line.get(), 1);
        assert_eq!(coordinates.start.column.get(), 1);
        assert_eq!(coordinates.end, coordinates.start);
    }
}

/// The normalization refusals of a document intake reads, after exactly
/// `expected_charges` `normalize.record` charges.
fn normalized_refusals(document: &Value, expected_charges: usize) -> Vec<ModelRefusal> {
    let package = read_k2(document).expect("the semantic-IR reader admits the document");
    let (outcome, meter) =
        crate::kernel::normalize_with_meter(&package, ModelNormalizationLimits::default());
    assert_record_charge_count(&meter, expected_charges);
    let NormalizeOutcome::Refused(refusals) = outcome else {
        panic!("the TC-235 mutation must be refused, got {outcome:?}");
    };
    refusals.iter().cloned().collect()
}

/// Every refusal of an authored document, from intake or normalization, as
/// `(declaration, cycle)` pairs when each one is a `specialization-cycle`.
/// Any other refusal fails with the full list.
fn specialization_cycles(document: &Value) -> Vec<(DeclarationKey, Vec<DeclarationKey>)> {
    let refusals: Vec<ModelRefusal> = match read_k2(document) {
        Err(refusals) => refusals,
        Ok(package) => {
            match crate::kernel::normalize_with_meter(&package, ModelNormalizationLimits::default())
                .0
            {
                NormalizeOutcome::Refused(refusals) => refusals.iter().cloned().collect(),
                other => panic!("the cycle must be refused, got {other:?}"),
            }
        }
    };
    refusals
        .iter()
        .map(|refusal| match &refusal.cause {
            ModelRefusalCause::SpecializationCycle { declaration, cycle } => {
                assert_eq!(refusal.code, Code::InvalidModelBinding);
                (declaration.clone(), cycle.clone())
            }
            _ => panic!("expected only specialization-cycle refusals: {refusals:#?}"),
        })
        .collect()
}

/// `expected` is `(declaration, cycle)` by node name.
fn assert_specialization_cycles(document: &Value, expected: &[(&str, &[&str])]) {
    let expected: Vec<_> = expected
        .iter()
        .map(|(declaration, cycle)| {
            (
                package_key(declaration),
                cycle
                    .iter()
                    .map(|node| package_key(node))
                    .collect::<Vec<_>>(),
            )
        })
        .collect();
    assert_eq!(specialization_cycles(document), expected);
}

fn assert_malformed_at(refusal: &ModelRefusal, node: &str, path: &str) {
    assert_eq!(refusal.code, Code::InvalidModelBinding);
    assert_eq!(refusal.cause.as_str(), "malformed-declaration");
    let ModelRefusalCause::IntakeMalformedDeclaration {
        node: actual,
        member: actual_member,
        ..
    } = &refusal.cause
    else {
        panic!(
            "expected the typed intake malformed-declaration, got {:?}",
            refusal.cause
        );
    };
    assert_eq!(actual, node);
    assert_eq!(actual_member, &member(path));
}

/// M04: event-type identity, occurrence field, operation, and Timestamp rules.
///
/// Run 3 (`missing_declaration`/`missing-name`) asserts the typed
/// `IntakeMissingDeclaration` cause: referring node, absent node, origin and
/// the reader's document pointer. That cause carries no member-path field, so
/// `TypeDefinition.occurrenceField` is not asserted as a string there; the
/// pointer `/types/3/occurrenceField` is the typed locus the engine reports.
///
/// Runs 1 and 4 are normalization refusals. The semantic-IR reader refuses
/// runs 2, 3 and 5, so each ends intake.
///
/// Mutation used (derived by reading `model/normalize.rs` and `intake.rs`, not
/// executed), one per run: run 1, removing the event `identity_fields` refusal
/// leaves no refusal, so the `Refused` let-else inside `normalized_refusals`
/// panics before `refusals.len() == 1`; runs 2, 3 and 5, letting intake read
/// past a reader refusal panics the `expect_err` inside `intake_refusals`;
/// run 3, removing the reader's missing-name mapping in `intake.rs` flips the
/// code to `InvalidModelBinding`; run 4, removing the `declared_operations`
/// loop for events flips the 22-charge refusal to admission.
#[test]
fn tc235_m04_event_type_refusal_vectors() {
    let identity_document = mutate_k2(|document| {
        type_named_mut(document, "OrderPlaced")["identityFields"] =
            json!([id("OrderPlaced/order_id")]);
    });
    let refusals = normalized_refusals(&identity_document, 21);
    assert_eq!(refusals.len(), 1);
    assert_malformed_at(
        &refusals[0],
        &id("OrderPlaced"),
        "TypeDefinition.identityFields",
    );

    let wrong_timestamp_document = mutate_k2(|document| {
        type_named_mut(document, "OrderPlaced")["occurrenceField"] =
            json!(id("OrderPlaced/order_id"));
    });
    let refusals = intake_refusals(&wrong_timestamp_document);
    assert_eq!(refusals.len(), 1);
    assert_malformed_at(
        &refusals[0],
        &id("OrderPlaced"),
        "TypeDefinition.occurrenceField",
    );

    let absent_occurrence_document = mutate_k2(|document| {
        type_named_mut(document, "OrderPlaced")["occurrenceField"] = json!(id("OrderPlaced/at"));
    });
    let refusals = intake_refusals(&absent_occurrence_document);
    assert_eq!(refusals.len(), 1);
    assert_eq!(refusals[0].code, Code::MissingDeclaration);
    assert_eq!(refusals[0].cause.as_str(), "missing-name");
    assert_eq!(
        refusals[0].cause,
        ModelRefusalCause::IntakeMissingDeclaration {
            node: id("OrderPlaced"),
            reference: id("OrderPlaced/at"),
            origin: origin("OrderPlaced"),
            path: "/types/3/occurrenceField".parse().unwrap(),
            member: member("TypeDefinition.occurrenceField"),
        }
    );

    let operation_document = mutate_k2(|document| {
        type_named_mut(document, "OrderPlaced")["operations"] =
            json!([operation("OrderPlaced", "replay")]);
    });
    let refusals = normalized_refusals(&operation_document, 22);
    assert_eq!(refusals.len(), 1);
    assert_malformed_at(
        &refusals[0],
        &id("OrderPlaced/replay"),
        "TypeDefinition.operations[0]",
    );

    // The negative binding changes the alias target from native Timestamp
    // to native Integer, retaining the value construct and occurrence.
    let non_timestamp_document = mutate_k2(|document| {
        type_named_mut(document, "Instant")["target"] = json!("ix://filament/native/Integer");
    });
    let refusals = intake_refusals(&non_timestamp_document);
    assert_eq!(refusals.len(), 1);
    assert_malformed_at(
        &refusals[0],
        &id("OrderPlaced"),
        "TypeDefinition.occurrenceField",
    );
}

/// M18: event subtypes preserve the inherited occurrence field and reject a
/// conflicting occurrence field or an ancestor of another business meaning.
///
/// Run 3 is refused by the semantic-IR reader, so it ends intake.
///
/// Mutation used (derived by reading `model/normalize.rs` and `intake.rs`, not
/// executed): run 2, removing the `child != parent` `DerivationConflict`
/// branch leaves no refusal, so the `Refused` let-else inside
/// `normalized_refusals` panics; run 3, dropping either reader diagnostic from
/// intake fails the two ordered `assert_malformed_at` loci. Run 1 asserts the
/// inherited effective members, so dropping event supertype assembly fails
/// the `effective_members` equality.
#[trace("FSpec-TC-235", "FSpec-FR-208-AC-12")]
#[test]
fn tc235_m18_event_type_specialization_vectors() {
    let positive_document = mutate_k2(|document| {
        document["types"].as_array_mut().unwrap().push(declaration(
            "ExpressOrderPlaced",
            "happened",
            json!({
                "supertypes": [id("OrderPlaced")],
                "occurrenceField": id("OrderPlaced/occurred_at"),
                "fields": [field(
                    "ExpressOrderPlaced",
                    "promised_by",
                    &id("Instant"),
                )],
            }),
        ));
    });
    let package = read_k2(&positive_document).expect("M18 event subtype reads through K2");
    let event_key = filament_checked::key::DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("ExpressOrderPlaced"),
    };
    let DomainPackageRecord::EventType(event) = package
        .records
        .iter()
        .find(|record| record.key() == &event_key)
        .expect("the event subtype has a typed source record")
    else {
        panic!("ExpressOrderPlaced must retain its event-type meaning");
    };
    assert_eq!(
        event.occurrence_field,
        Some(filament_checked::key::DeclarationKey {
            package: PACKAGE.to_owned(),
            node: id("OrderPlaced/occurred_at"),
        })
    );
    assert_eq!(
        event.supertypes,
        [filament_checked::key::DeclarationKey {
            package: PACKAGE.to_owned(),
            node: id("OrderPlaced"),
        }]
    );
    let view = record_charges(&package, 23);
    let parent_key = filament_checked::key::DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("OrderPlaced"),
    };
    let event_type = view.type_identities()[&event_key].clone();
    let mut effective_members: Vec<_> = view
        .declarations()
        .iter()
        .filter(|entry| entry.visible() && entry.owner_effective_type() == Some(event_type.clone()))
        .map(|entry| entry.original().node.clone())
        .collect();
    effective_members.sort();
    assert_eq!(
        effective_members,
        [
            id("ExpressOrderPlaced/promised_by"),
            id("OrderPlaced/occurred_at"),
            id("OrderPlaced/order_id"),
        ]
    );
    assert!(view.type_identities().contains_key(&parent_key));
    assert!(view.object_universe_of(&event_key).is_none());

    let conflict_document = mutate_k2(|document| {
        document["types"].as_array_mut().unwrap().push(declaration(
            "ExpressOrderPlaced",
            "happened",
            json!({
                "supertypes": [id("OrderPlaced")],
                "occurrenceField": id("ExpressOrderPlaced/promised_by"),
                "fields": [field(
                    "ExpressOrderPlaced",
                    "promised_by",
                    &id("Instant"),
                )],
            }),
        ));
    });
    let refusals = normalized_refusals(&conflict_document, 23);
    assert_eq!(refusals.len(), 1);
    assert_eq!(refusals[0].code, Code::InvalidModelBinding);
    assert_eq!(refusals[0].cause.as_str(), "derivation-conflict");
    assert_derivation_paths(
        &refusals[0],
        &[
            ("ExpressOrderPlaced", "TypeDefinition.occurrenceField"),
            ("OrderPlaced", "TypeDefinition.occurrenceField"),
        ],
    );
    tc235_state_machine::assert_derivation_conflict(
        &refusals[0],
        "ExpressOrderPlaced",
        "OrderPlaced/occurred_at",
        "ExpressOrderPlaced/promised_by",
    );

    let wrong_general_document = mutate_k2(|document| {
        document["types"].as_array_mut().unwrap().push(declaration(
            "ExpressOrderPlaced",
            "happened",
            json!({
                "supertypes": [id("Money")],
                "occurrenceField": id("OrderPlaced/occurred_at"),
                "fields": [field(
                    "ExpressOrderPlaced",
                    "promised_by",
                    &id("Instant"),
                )],
            }),
        ));
    });
    let refusals = intake_refusals(&wrong_general_document);
    assert_eq!(refusals.len(), 2);
    assert_malformed_at(
        &refusals[0],
        &id("ExpressOrderPlaced"),
        "TypeDefinition.occurrenceField",
    );
    assert_malformed_at(
        &refusals[1],
        &id("ExpressOrderPlaced"),
        "TypeDefinition.supertypes[0]",
    );
}

#[path = "tc235_state_machine.rs"]
mod tc235_state_machine;

#[path = "tc235_record_event.rs"]
mod tc235_record_event;

#[path = "tc235_origin_retained.rs"]
mod tc235_origin_retained;

#[path = "tc235_process_runs.rs"]
mod tc235_process_runs;

#[path = "tc757_same_identity_collisions.rs"]
mod tc757_same_identity_collisions;
