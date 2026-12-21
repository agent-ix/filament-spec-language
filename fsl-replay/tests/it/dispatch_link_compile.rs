// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-793, TC-795, TC-1011 (FR-302-AC-1, FR-302-AC-5, FR-302-AC-8): the spine
//! compile links the dispatch table of each operation a unit's dispatched
//! calls name, from the unit's own `operation-body` declarations and `pre`
//! clauses and the admitted model view. As an integration test it reaches
//! only the crate's public API.
//!
//! The model is the `example/config-version` package with `ConfigVersion`
//! (`A`) declaring the operations under test and subtypes `Sub` (`B`), `C`
//! and `D` each redefining `size`.

use filament_checked::node::NodeKind;
use std::collections::BTreeMap;

use filament_eval::FamilyOutcome;
use filament_exact::{EffectiveId, FieldValue, Integer, ObjectReference, Outcome, Value as Quire};
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    AdmissionUsage, AdmittedObservations, DocumentRef, Observation,
};

use filament_checked::CheckedNode;
use filament_exact::Cancel;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_replay::spine::{self, CheckedUnit, CompileRefusal, ParseRequest, SpineLimits};
use fsl_replay::{Code, DependencyInput, SourceIdentity};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_object_reference, fixture_storage, fixture_universe,
};
use fsl_replay_spine::route::{route_bounds, route_ctx, route_exec, test_bounds};
use fsl_semantics::check::CheckCause;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const PACKAGE: &str = "example/config-version";
const EXAMPLE: &str = include_str!("../../../examples/config-version/model.semantic-ir.json");

/// `owner.name(params): Integer`, redefining `redefines.name` when given.
fn query(owner: &str, name: &str, params: &[&str], redefines: Option<&str>) -> Value {
    let identity = format!("ix://{PACKAGE}/{owner}/{name}");
    let parameters: Vec<Value> = params
        .iter()
        .map(|parameter| {
            let identity = format!("{identity}/{parameter}");
            json!({
                "identity": identity,
                "name": parameter,
                "typeRef": "ix://filament/native/Integer",
                "presence": "required",
                "nullable": false,
                "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": {"generated": {
                    "generatorIdentity": identity,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [identity],
                }},
            })
        })
        .collect();
    let mut operation = json!({
        "identity": identity,
        "name": name,
        "params": parameters,
        "returns": {
            "typeRef": "ix://filament/native/Integer",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "nullable": false,
        },
        "pre": [],
        "post": [],
        "origin": {"source": {
            "sourceIdentity": format!("ix://{PACKAGE}/spec"),
            "path": "spec.fspec",
            "startLine": 1,
            "startColumn": 1,
        }},
        "frame": {"modifies": [], "creates": [], "deletes": []},
    });
    if let Some(parent) = redefines {
        operation["redefines"] = json!(format!("ix://{PACKAGE}/{parent}/{name}"));
    }
    operation
}

/// The package: `ConfigVersion` declaring `operations`, and each of
/// `subtypes` as `(name, supertype, operations)`.
fn package(operations: Vec<Value>, subtypes: &[(&str, &str, Vec<Value>)]) -> Vec<u8> {
    let mut envelope: Value = serde_json::from_str(EXAMPLE).expect("the example parses");
    let types = envelope["types"].as_array_mut().expect("types");
    let config_version = types
        .iter_mut()
        .find(|node| node["identity"] == format!("ix://{PACKAGE}/ConfigVersion"))
        .expect("ConfigVersion");
    config_version["operations"] = json!(operations);
    for (name, supertype, operations) in subtypes {
        let identity = format!("ix://{PACKAGE}/{name}");
        types.push(json!({
            "identity": identity,
            "displayName": identity,
            "kind": {"module": PACKAGE, "name": "object_type"},
            "roles": [],
            "origin": {"generated": {
                "generatorIdentity": identity,
                "generatorVersion": "1.0.0",
                "inputIdentities": [identity],
            }},
            "constraints": [],
            "extensions": [],
            "unknownPolicy": "reject",
            "supertypes": if supertype.is_empty() {
                json!([])
            } else {
                json!([format!("ix://{PACKAGE}/{supertype}")])
            },
            "fields": [],
            "operations": operations,
        }));
    }
    serde_json::to_vec(&envelope).expect("valid JSON")
}

/// The unit selecting `document` as model `Config`, then `declarations`, and
/// its package input.
fn unit(
    document: &[u8],
    declarations: &str,
) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let packages = fsl_model_intake::package_input(
        [document],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {PACKAGE:?};\n\
         {declarations}\n"
    );
    (text, packages)
}

/// The spine's S1, I1 and S3/S4 over `declarations`.
fn compile(
    document: &[u8],
    declarations: &str,
    limits: SpineLimits,
) -> Result<CheckedUnit, Box<CompileRefusal>> {
    let (text, packages) = unit(document, declarations);
    let source = SourceIdentity::new("a", "u");
    let cancel = Cancel::new();
    let refusal = |failure| {
        spine::refusal_or_fault(failure).expect("the front end does not fault on this source")
    };
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .map_err(refusal)?
    .into_value();
    let models = spine::select(
        &parsed,
        &packages,
        limits.model,
        fixture_bounds(),
        fixture_storage(),
    )
    .map_err(refusal)?
    .into_value();
    Ok(spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            fixture_bounds(),
            fixture_storage(),
        ),
    )
    .map_err(refusal)?
    .into_value())
}

fn compile_with_execution_points(
    document: &[u8],
    declarations: &str,
    execution_points: &spine::StateClauseExecutionPoints,
    limits: SpineLimits,
) -> Result<CheckedUnit, Box<CompileRefusal>> {
    let (text, packages) = unit(document, declarations);
    compile_text_with_execution_points(&text, &packages, execution_points, limits)
}

fn compile_text_with_execution_points(
    text: &str,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    execution_points: &spine::StateClauseExecutionPoints,
    limits: SpineLimits,
) -> Result<CheckedUnit, Box<CompileRefusal>> {
    let source = SourceIdentity::new("a", "u");
    let cancel = fixture_bounds().cancel();
    let refusal = |failure| {
        spine::refusal_or_fault(failure).expect("the front end does not fault on this source")
    };
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        cancel,
    )
    .map_err(refusal)?
    .into_value();
    let models = spine::select(
        &parsed,
        packages,
        limits.model,
        fixture_bounds(),
        fixture_storage(),
    )
    .map_err(refusal)?
    .into_value();
    Ok(spine::check(
        fsl_replay::spine::CheckSubject {
            parsed: &parsed,
            execution_points: Some(execution_points),
        },
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            fixture_bounds(),
            fixture_storage(),
        ),
    )
    .map_err(refusal)?
    .into_value())
}

fn compiled(document: &[u8], declarations: &str, limits: SpineLimits) -> CheckedUnit {
    compile(document, declarations, limits)
        .unwrap_or_else(|refusal| panic!("the unit compiles, got {refusal:?}"))
}

#[trace("TC-475", "FR-104-AC-15", "FR-105-AC-12")]
#[test]
fn accepted_execution_points_are_keyed_to_authored_state_clauses_and_emitted() {
    use filament_contract_model::{AnchorName, ExecutionPoint};

    let document = package(vec![query("ConfigVersion", "probe", &[], None)], &[]);
    let limits = SpineLimits::default();
    let cancel = fixture_bounds().cancel();
    let cases = [
        (
            "invariant Boot using v on Config::ConfigVersion at current { true }\n",
            "Boot",
            ExecutionPoint::Initialization {
                name: AnchorName::new("boot").unwrap().into(),
            },
        ),
        (
            "invariant Validate using v on Config::ConfigVersion at current { true }\n",
            "Validate",
            ExecutionPoint::Handler {
                name: AnchorName::new("validate").unwrap().into(),
            },
        ),
        (
            "constraint Guard using v on Config::ConfigVersion at current { true }\n",
            "Guard",
            ExecutionPoint::Initialization {
                name: AnchorName::new("guard").unwrap().into(),
            },
        ),
        (
            "pre Before using v on Config::ConfigVersion::probe { true }\n",
            "Before",
            ExecutionPoint::Pre {
                operation: AnchorName::new("probe").unwrap().into(),
            },
        ),
        (
            "post After using v on Config::ConfigVersion::probe { true }\n",
            "After",
            ExecutionPoint::Post {
                operation: AnchorName::new("probe").unwrap().into(),
            },
        ),
    ];
    for (declaration, clause, point) in cases {
        let expected_point = serde_json::to_value(&point).unwrap();
        let mut points = spine::StateClauseExecutionPoints::new();
        points.insert(clause.to_owned(), point);
        let checked = compile_with_execution_points(&document, declaration, &points, limits)
            .unwrap_or_else(|refusal| panic!("the accepted point checks: {refusal:?}"));
        let emitted = spine::package(&checked, spine::PackageEmissionLimits::default(), cancel)
            .expect("the point-bearing package emits")
            .into_value();
        let bytes = emitted.package().bytes();
        let wire: Value = serde_json::from_slice(bytes).expect("emitted JSON");
        let nodes = wire["semantic_graph"]["nodes"]
            .as_array()
            .expect("semantic graph nodes");
        let state_clause = nodes
            .iter()
            .find(|node| node["semantic_form"] == "state_clause")
            .expect("the state clause node");
        assert_eq!(
            state_clause["body"]["operation"]["member"]["execution_point"], expected_point,
            "state clause carries its exact accepted point"
        );
        if clause == "Guard" {
            assert_eq!(
                state_clause["body"]["operation"]["member"]["clause"], "constraint",
                "constraint remains a distinct state-clause kind"
            );
        }
        if clause == "Before" || clause == "After" {
            let operation_anchor = nodes
                .iter()
                .find(|node| node["semantic_form"] == "operation_anchor")
                .expect("the operation anchor node");
            assert_eq!(
                operation_anchor["body"]["members"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|member| member["name"] == "execution_point")
                    .map(|member| &member["value"]),
                Some(&expected_point),
                "operation anchor carries the same accepted point"
            );
        }
    }
}

#[trace("TC-475", "FR-104-AC-15")]
#[test]
fn execution_point_refuses_unknown_clause_keys_and_mismatched_operation_names() {
    use filament_contract_model::{AnchorName, ExecutionPoint};

    let document = package(vec![query("ConfigVersion", "probe", &[], None)], &[]);
    let limits = SpineLimits::default();
    let declaration = "pre Before using v on Config::ConfigVersion::probe { true }\n";
    let collision = "function Before using v(): Boolean pure { true }\npre Before using m on Config::ConfigVersion::probe { true }\n";
    let mut unknown = spine::StateClauseExecutionPoints::new();
    unknown.insert(
        "NotAClause".to_owned(),
        ExecutionPoint::Pre {
            operation: AnchorName::new("probe").unwrap().into(),
        },
    );
    let (collision_text, packages) = unit(&document, collision);
    let collision_text = collision_text.replace(
        "profile v = \"filament.model.complete/v1\";",
        "profile m = \"filament.model.complete/v1\";\nprofile v = \"filament.value.complete/v1\";",
    );
    let no_points = spine::StateClauseExecutionPoints::new();
    let ordinary =
        compile_text_with_execution_points(&collision_text, &packages, &no_points, limits)
            .expect_err("the existing input already has a clause/function collision");
    assert!(
        matches!(
            ordinary.as_ref(),
            CompileRefusal::Check { refusals }
                if refusals.iter().any(|refusal| matches!(
                    refusal.cause.as_ref(),
                    CheckCause::AmbiguousName { ref name, .. } if name == "Before"
                ))
        ),
        "ordinary collision handling: {ordinary:?}"
    );
    let refusal = compile_text_with_execution_points(&collision_text, &packages, &unknown, limits)
        .expect_err("the existing clause/function ambiguity wins before bad map keys");
    match refusal.as_ref() {
        CompileRefusal::Check { refusals } => assert!(
            refusals.iter().any(|refusal| {
                matches!(
                    refusal.cause.as_ref(),
                    CheckCause::AmbiguousName { ref name, .. } if name == "Before"
                )
            }),
            "the name collision is the first priority: {refusals:?}"
        ),
        other => panic!("unexpected refusal: {other:?}"),
    }
    let refusal = compile_with_execution_points(&document, declaration, &unknown, limits)
        .expect_err("a non-clause key refuses");
    match refusal.as_ref() {
        CompileRefusal::Check { refusals } => {
            let region = refusals.first_region();
            assert!(matches!(
                refusals[0].cause.as_ref(),
                CheckCause::MissingName(ref name) if name == "NotAClause"
            ));
            assert_eq!(region.as_ref().map(|region| region.start()), Some(0));
            assert_eq!(region.as_ref().map(|region| region.end()), Some(0));
        }
        other => panic!("unexpected refusal: {other:?}"),
    }

    let mut mismatched = spine::StateClauseExecutionPoints::new();
    mismatched.insert(
        "Before".to_owned(),
        ExecutionPoint::Pre {
            operation: AnchorName::new("other").unwrap().into(),
        },
    );
    let refusal = compile_with_execution_points(&document, declaration, &mismatched, limits)
        .expect_err("a point for another operation refuses");
    match refusal.as_ref() {
        CompileRefusal::Check { refusals } => {
            let region = refusals.first_region();
            assert!(matches!(
                refusals[0].cause.as_ref(),
                CheckCause::ExecutionPointBinding(
                    fsl_semantics::check::ExecutionPointRefusal::OperationMismatch
                )
            ));
            let source = unit(&document, declaration).0;
            let name_start = source.find("Before").unwrap() as u64;
            assert_eq!(
                region.as_ref().map(|region| region.start()),
                Some(name_start)
            );
            assert_eq!(
                region.as_ref().map(|region| region.end()),
                Some(name_start + "Before".len() as u64)
            );
        }
        other => panic!("unexpected refusal: {other:?}"),
    }

    let mut inapplicable = spine::StateClauseExecutionPoints::new();
    inapplicable.insert(
        "Before".to_owned(),
        ExecutionPoint::Handler {
            name: AnchorName::new("validate").unwrap().into(),
        },
    );
    let refusal = compile_with_execution_points(&document, declaration, &inapplicable, limits)
        .expect_err("an inapplicable point variant refuses");
    match refusal.as_ref() {
        CompileRefusal::Check { refusals } => {
            let region = refusals.first_region();
            assert!(matches!(
                refusals[0].cause.as_ref(),
                CheckCause::ExecutionPointBinding(
                    fsl_semantics::check::ExecutionPointRefusal::InapplicableVariant
                )
            ));
            let source = unit(&document, declaration).0;
            let name_start = source.find("Before").unwrap() as u64;
            assert_eq!(
                region.as_ref().map(|region| region.start()),
                Some(name_start)
            );
        }
        other => panic!("unexpected refusal: {other:?}"),
    }
}

fn operation_name(owner: &str, name: &str) -> String {
    format!("ix://{PACKAGE}/{owner}/{name}")
}

/// Every dispatched call under `node`: its member name and the table it names.
fn calls(
    node: CheckedNode<'_>,
    operations: &[filament_checked::model::dispatch::DispatchOperation],
    found: &mut Vec<(String, usize)>,
) {
    if let NodeKind::Dispatch {
        table, operation, ..
    } = node.kind()
    {
        found.push((operations[*operation].member.clone(), *table));
    }
    for child in node.children() {
        calls(child, operations, found);
    }
}

/// FR-302-AC-1 (TC-793): `size` is declared at `A` and redefined at `B`
/// (`Sub`, a subtype of `A`), `area` at `A` only; each has a body. Two
/// preconditions call `self.size()` and `self.area()` on `A`, and one clause
/// on `B` calls both. The package carries exactly two tables, one per called
/// operation: `size` maps `A` to `A`'s candidate and `B` to `B`'s, `area`
/// maps `A` and `B` to `A`'s. Every call names the table of its operation.
#[trace("TC-793", "FR-302-AC-1")]
#[test]
fn unit_compile_carries_one_linked_table_per_called_operation() {
    let document = package(
        vec![
            query("ConfigVersion", "size", &[], None),
            query("ConfigVersion", "area", &[], None),
            query("ConfigVersion", "probe1", &[], None),
            query("ConfigVersion", "probe2", &[], None),
        ],
        &[(
            "Sub",
            "ConfigVersion",
            vec![query("Sub", "size", &[], Some("ConfigVersion"))],
        )],
    );
    let checked = compiled(
        &document,
        "body sizeA using v on Config::ConfigVersion::size() { 1 }\n\
         body sizeB using v on Config::Sub::size() { 2 }\n\
         body areaA using v on Config::ConfigVersion::area() { 3 }\n\
         pre c1 using v on Config::ConfigVersion::probe1 { self.size() + self.area() > 0 }\n\
         pre c2 using v on Config::ConfigVersion::probe2 { self.area() + self.size() > 1 }\n\
         pre c3 using v on Config::Sub::probe1 { self.size() + self.area() > 2 }\n",
        SpineLimits::default(),
    );
    let graph = checked.package().checker_record();
    let a = graph.checked().state_clause("c1").expect("c1").context();
    let b = graph.checked().state_clause("c3").expect("c3").context();
    assert_ne!(a, b);

    // The expected tables are literals: for each of A and B, the body the
    // table links.
    let named = |index: usize| {
        graph
            .checked()
            .functions()
            .function_state(index)
            .expect("a function")
            .name()
            .to_owned()
    };
    let mut tables: Vec<(String, String, usize)> = graph
        .checked()
        .dispatch_tables()
        .iter()
        .map(|table| {
            let linked = |subtype| named(table.linked_for(&subtype).expect("linked").body());
            (
                linked(a.clone()),
                linked(b.clone()),
                table.candidate_count() as usize,
            )
        })
        .collect();
    tables.sort();
    assert_eq!(
        tables,
        [
            (
                operation_name("ConfigVersion", "area"),
                operation_name("ConfigVersion", "area"),
                1
            ),
            (
                operation_name("ConfigVersion", "size"),
                operation_name("Sub", "size"),
                2
            ),
        ]
    );

    // Every call names the table of its own operation: the table a `size`
    // call names links the `size` candidates, the table an `area` call names
    // the `area` candidate, whichever table index each has.
    let linked_pair = |table: usize| {
        let table = &graph.checked().dispatch_tables()[table];
        let linked = |subtype| named(table.linked_for(&subtype).expect("linked").body());
        (linked(a.clone()), linked(b.clone()))
    };
    let mut found = Vec::new();
    for clause in ["c1", "c2", "c3"] {
        calls(
            graph
                .checked()
                .state_clause(clause)
                .expect("clause")
                .body()
                .root(),
            graph.scope().dispatch_operations(),
            &mut found,
        );
    }
    let sizes = (
        operation_name("ConfigVersion", "size"),
        operation_name("Sub", "size"),
    );
    let areas = (
        operation_name("ConfigVersion", "area"),
        operation_name("ConfigVersion", "area"),
    );
    let mut counts = BTreeMap::new();
    for (member, table) in &found {
        let expected = if member == "size" { &sizes } else { &areas };
        assert_eq!(&linked_pair(*table), expected, "a `{member}` call");
        *counts.entry(member.clone()).or_insert(0_usize) += 1;
    }
    assert_eq!(
        counts,
        BTreeMap::from([("area".to_owned(), 3), ("size".to_owned(), 3)])
    );
}

/// The chain `ConfigVersion <- Sub <- C <- D`, each declaring `size`, with a
/// body at each: three `redefines` edges.
fn chain() -> (Vec<u8>, &'static str) {
    (
        package(
            vec![
                query("ConfigVersion", "size", &[], None),
                query("ConfigVersion", "probe", &[], None),
            ],
            &[
                (
                    "Sub",
                    "ConfigVersion",
                    vec![query("Sub", "size", &[], Some("ConfigVersion"))],
                ),
                ("C", "Sub", vec![query("C", "size", &[], Some("Sub"))]),
                ("D", "C", vec![query("D", "size", &[], Some("C"))]),
            ],
        ),
        "body b0 using v on Config::ConfigVersion::size() { 0 }\n\
         body b1 using v on Config::Sub::size() { 1 }\n\
         body b2 using v on Config::C::size() { 2 }\n\
         body b3 using v on Config::D::size() { 3 }\n\
         pre c using v on Config::ConfigVersion::probe { self.size() > 0 }\n",
    )
}

fn limits_with_family_steps(family_steps: u64) -> SpineLimits {
    SpineLimits {
        model: ModelNormalizationLimits::default().with_family_steps(family_steps),
        ..SpineLimits::default()
    }
}

/// FR-302-AC-5 (TC-795): a called family with `n = 3` `redefines` edges
/// compiles at `family_steps = 3`, and at `family_steps = 2` refuses at S3
/// with `resource_exhausted`/`insufficient-next-charge` and the retained
/// charge, naming the setting that raises the limit and its value 2, with no
/// checked package.
#[trace("TC-795", "FR-302-AC-5")]
#[test]
fn unit_compile_refuses_a_family_past_the_callers_family_steps() {
    let (document, declarations) = chain();
    let checked = compiled(&document, declarations, limits_with_family_steps(3));
    assert_eq!(checked.package().checked().dispatch_tables().len(), 1);

    let refusal = compile(&document, declarations, limits_with_family_steps(2))
        .expect_err("the family walk is past the limit");
    let CompileRefusal::Check { refusals } = refusal.as_ref() else {
        panic!("an S3 refusal, got {refusal:?}");
    };
    let [failed] = refusals.as_slice() else {
        panic!("one failed family, got {refusals:?}");
    };
    let CheckCause::DispatchLink(cause) = &*failed.cause else {
        panic!("a dispatch link refusal, got {:?}", failed.cause);
    };
    assert_eq!(cause.code, Code::ResourceExhausted);
    assert_eq!(cause.catalog.code(), "resource_exhausted");
    assert_eq!(cause.catalog.cause(), "insufficient-next-charge");
    assert_eq!(
        cause.operation.node,
        operation_name("ConfigVersion", "size")
    );
    // The charge record reaches the report through the refusal's fields.
    assert_eq!(
        refusal.fields().expect("the retained charge"),
        BTreeMap::from([
            ("setting", "model.family_steps".to_owned()),
            ("limit", "2".to_owned()),
            ("actual", "3".to_owned()),
            ("stage", "model-normalization".to_owned()),
            (
                "accounting_contract",
                "ModelNormalizationLimitsV1".to_owned()
            ),
            ("limit_kind", "family_steps".to_owned()),
            ("consumed", "2".to_owned()),
            ("next_charge", "1".to_owned()),
            ("charge_point", "model.family-edge".to_owned()),
        ])
    );
}

/// A model with `A.add(amount: Integer): Integer` and the probe the call is
/// written in.
fn add_package() -> Vec<u8> {
    package(
        vec![
            query("ConfigVersion", "add", &["amount"], None),
            query("ConfigVersion", "probe", &[], None),
        ],
        &[],
    )
}

fn add_unit(body: &str) -> String {
    format!("{body}\npre c using v on Config::ConfigVersion::probe {{ self.add(1) > 0 }}\n")
}

/// FR-302-AC-8 (TC-1011): a body with more parameters than its operation,
/// and a body whose type is not the operation's result, each refuse at S3 as
/// `ill_typed`/`type-mismatch` located at the body, with no package; the
/// well-formed body compiles.
#[trace("TC-1011", "FR-302-AC-8")]
#[test]
fn unit_compile_checks_a_bodys_arity_and_type_against_its_operation() {
    let document = add_package();
    let ok = compiled(
        &document,
        &add_unit("body ok using v on Config::ConfigVersion::add(amount) { amount }"),
        SpineLimits::default(),
    );
    assert_eq!(ok.package().checked().dispatch_tables().len(), 1);

    for body in [
        "body tooMany using v on Config::ConfigVersion::add(amount, extra) { amount }",
        "body wrongType using v on Config::ConfigVersion::add(amount) { true }",
    ] {
        let refusal = compile(&document, &add_unit(body), SpineLimits::default())
            .expect_err("the body does not match its operation");
        assert_eq!(refusal.code(), Code::IllTyped, "{body}");
        let CompileRefusal::Check { refusals } = refusal.as_ref() else {
            panic!("an S3 refusal for {body}, got {refusal:?}");
        };
        let region = refusals.first_region();
        let [refusal] = refusals.as_slice() else {
            panic!("one refusal for {body}, got {refusals:?}");
        };
        assert_eq!(refusal.cause.cause(), Some("type-mismatch"), "{body}");
        assert!(region.is_some(), "{body}: located at the body");
        assert!(
            matches!(
                &refusal.location.origin,
                Origin::Body { function, .. } if function == &operation_name("ConfigVersion", "add")
            ),
            "{body}: {:?}",
            refusal.location
        );
    }
}

/// FR-302-AC-7, FR-103: a candidate's precondition comes from the unit `pre`
/// clauses that resolved to its operation, not from the domain package's
/// `requires` text. `A.size` has two unit `pre` clauses, conjoined; `B.size`
/// has none, so its effective precondition is `true` (FR-151: an absent own
/// precondition absorbs). Every domain `requires` is `false` and reaches
/// neither.
#[trace("TC-986", "FR-302-AC-7", "FR-103-AC-9")]
#[test]
fn a_candidates_precondition_is_the_units_pre_clauses_not_the_domain_requires() {
    let mut size = query("ConfigVersion", "size", &[], None);
    let mut sub_size = query("Sub", "size", &[], Some("ConfigVersion"));
    for operation in [&mut size, &mut sub_size] {
        operation["pre"] = json!(["sizeRequires"]);
    }
    let document = package(
        vec![size, query("ConfigVersion", "probe", &[], None)],
        &[("Sub", "ConfigVersion", vec![sub_size])],
    );
    // FR-103: each owning type declares the clause its operation's `pre` names.
    let mut envelope: Value = serde_json::from_slice(&document).expect("the package parses");
    for name in ["ConfigVersion", "Sub"] {
        let owner = format!("ix://{PACKAGE}/{name}");
        let identity = format!("{owner}/sizeRequires");
        let node = envelope["types"]
            .as_array_mut()
            .expect("types")
            .iter_mut()
            .find(|node| node["identity"] == owner)
            .expect("the owning type is declared");
        node["clauses"] = json!([{
            "identity": identity,
            "clauseId": "sizeRequires",
            "language": "filament",
            "text": "false",
            "origin": {"generated": {
                "generatorIdentity": identity,
                "generatorVersion": "1.0.0",
                "inputIdentities": [identity],
            }},
        }]);
    }
    let document = serde_json::to_vec(&envelope).expect("valid JSON");
    let declarations = "body sizeA using v on Config::ConfigVersion::size() { 1 }\n\
         body sizeB using v on Config::Sub::size() { 2 }\n\
         pre preA1 using v on Config::ConfigVersion::size { true }\n\
         pre preA2 using v on Config::ConfigVersion::size { 1 > 0 }\n\
         pre c1 using v on Config::ConfigVersion::probe { self.size() > 0 }\n\
         pre c2 using v on Config::Sub::probe { self.size() > 0 }\n";
    let checked = compiled(&document, declarations, SpineLimits::default());
    let graph = checked.package().checker_record();
    let a = graph.checked().state_clause("c1").expect("c1").context();
    let b = graph.checked().state_clause("c2").expect("c2").context();
    let [table] = graph.checked().dispatch_tables() else {
        panic!("one table for the one called operation");
    };
    assert!(table
        .linked_for(a)
        .expect("A links")
        .precondition()
        .is_some());
    assert!(table
        .linked_for(b)
        .expect("B links")
        .precondition()
        .is_none());

    // Without the unit `pre` clauses no candidate has a precondition,
    // whatever the domain `requires` says.
    let without = "body sizeA using v on Config::ConfigVersion::size() { 1 }\n\
         body sizeB using v on Config::Sub::size() { 2 }\n\
         pre c1 using v on Config::ConfigVersion::probe { self.size() > 0 }\n\
         pre c2 using v on Config::Sub::probe { self.size() > 0 }\n";
    let checked = compiled(&document, without, SpineLimits::default());
    let [table] = checked.package().checked().dispatch_tables() else {
        panic!("one table");
    };
    for subtype in [a, b] {
        assert!(table
            .linked_for(subtype)
            .expect("links")
            .precondition()
            .is_none());
    }
}

/// FR-302-AC-3: a called operation whose family has no body for a concrete
/// subtype is not applicable there. `A` is concrete and only `B.size` has a
/// body, so the compile refuses at S3 as `ambiguous_dispatch`/`no-applicable`
/// naming `A`, and produces no package.
#[trace("TC-794", "FR-302-AC-3")]
#[test]
fn a_family_with_no_body_for_a_concrete_subtype_refuses_at_s3() {
    let document = package(
        vec![
            query("ConfigVersion", "size", &[], None),
            query("ConfigVersion", "probe", &[], None),
        ],
        &[(
            "Sub",
            "ConfigVersion",
            vec![query("Sub", "size", &[], Some("ConfigVersion"))],
        )],
    );
    let refusal = compile(
        &document,
        "body sizeB using v on Config::Sub::size() { 2 }\n\
         pre c1 using v on Config::ConfigVersion::probe { self.size() > 0 }\n",
        SpineLimits::default(),
    )
    .expect_err("A has no applicable candidate");
    assert_eq!(refusal.code(), Code::AmbiguousDispatch);
    let CompileRefusal::Check { refusals } = refusal.as_ref() else {
        panic!("an S3 refusal, got {refusal:?}");
    };
    let [refusal] = refusals.as_slice() else {
        panic!("one failed family, got {refusals:?}");
    };
    let CheckCause::DispatchLink(cause) = &*refusal.cause else {
        panic!("a dispatch link refusal, got {:?}", refusal.cause);
    };
    assert_eq!(cause.catalog.cause(), "no-applicable");
    let Some(failure) = &cause.subtype else {
        panic!("a failing subtype, got none");
    };
    assert_eq!(
        failure.subtype.node,
        operation_name_of_type("ConfigVersion")
    );
    assert!(failure.candidates.is_empty());
}

fn operation_name_of_type(name: &str) -> String {
    format!("ix://{PACKAGE}/{name}")
}

/// FR-302: a body reads its receiver as `self` and its parameters under the
/// names it wrote, which need not be the operation's.
#[trace("TC-986", "FR-302-AC-7")]
#[test]
fn a_body_reads_its_receiver_and_its_renamed_parameter() {
    let checked = compiled(
        &add_package(),
        &add_unit(
            "body renamed using v on Config::ConfigVersion::add(n) { n + deref(self).versionNumber }",
        ),
        SpineLimits::default(),
    );
    assert_eq!(checked.package().checked().dispatch_tables().len(), 1);
}

/// FR-302, FR-060: the facade's `compile_package` emits the package the
/// linked unit checks to, with a body function and a precondition function
/// for each candidate and the disjunction `B.size` takes with the `A.size`
/// it redefines. E4 places every occurrence of those functions at the unit
/// declaration they came from, so the emission is whole and deterministic.
#[trace("TC-1018", "FR-096-AC-20")]
#[test]
fn a_unit_with_linked_dispatch_emits_a_package() {
    let document = package(
        vec![
            query("ConfigVersion", "size", &[], None),
            query("ConfigVersion", "probe", &[], None),
        ],
        &[(
            "Sub",
            "ConfigVersion",
            vec![query("Sub", "size", &[], Some("ConfigVersion"))],
        )],
    );
    let (text, _) = unit(
        &document,
        "body sizeA using v on Config::ConfigVersion::size() { 1 }\n\
         body sizeB using v on Config::Sub::size() { 2 }\n\
         pre preA using v on Config::ConfigVersion::size { true }\n\
         pre preB using v on Config::Sub::size { false }\n\
         pre c using v on Config::ConfigVersion::probe { self.size() > 0 }\n",
    );
    let route = test_bounds();
    let exec = route_exec(&route);
    let emit = || {
        fsl_replay::compile_package(
            fsl_replay::CompileRequest::new(
                fsl_replay::CompileUnit {
                    source: SourceIdentity::new("a", "u"),
                    package_name: "fixture".to_owned(),
                    path: "unit.native",
                    bytes: text.as_bytes(),
                },
                &fsl_model_intake::package_input(
                    [document.as_slice()],
                    fsl_replay_base::test_support::fixture_bounds(),
                    fsl_replay_base::test_support::fixture_storage(),
                )
                .expect("fixture model packages admit"),
                &DependencyInput::default(),
                fsl_replay::StageLimits::default(),
                fsl_replay::ReplayLimits::default(),
            ),
            &exec,
        )
        .unwrap_or_else(|refusal| panic!("the linked unit emits, got {refusal:?}"))
    };
    let (first, second) = (emit(), emit());
    assert!(!first.package().bytes().is_empty());
    assert_eq!(first.package().bytes(), second.package().bytes());
}

/// `document` with the object type `name` declared abstract.
fn abstract_type(document: &[u8], name: &str) -> Vec<u8> {
    let mut envelope: Value = serde_json::from_slice(document).expect("valid JSON");
    envelope["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|node| node["identity"] == format!("ix://{PACKAGE}/{name}"))
        .expect("the type")["abstract"] = json!(true);
    serde_json::to_vec(&envelope).expect("valid JSON")
}

fn refused_family(refusal: &CompileRefusal) -> &fsl_semantics::check::DispatchLinkCause {
    let CompileRefusal::Check { refusals } = refusal else {
        panic!("an S3 refusal, got {refusal:?}");
    };
    let [failed] = refusals.as_slice() else {
        panic!("one failed family, got {refusals:?}");
    };
    let CheckCause::DispatchLink(cause) = &*failed.cause else {
        panic!("a dispatch link refusal, got {:?}", failed.cause);
    };
    cause
}

/// FR-302-AC-9 (TC-1019): a family is called by the call that reaches it,
/// not by its member name. `Other` is unrelated to `ConfigVersion` and
/// declares a `size` of its own with no body. A unit whose only `size` call
/// is on a `ConfigVersion` receiver compiles; a unit with a `size` call on an
/// `Other` receiver refuses `ambiguous_dispatch`/`no-applicable`, naming
/// `Other.size`.
#[trace("TC-1019", "FR-302-AC-9")]
#[test]
fn an_unrelated_family_of_the_same_name_refuses_only_when_a_call_reaches_it() {
    let document = package(
        vec![
            query("ConfigVersion", "size", &[], None),
            query("ConfigVersion", "probe", &[], None),
        ],
        &[(
            "Other",
            "",
            vec![
                query("Other", "size", &[], None),
                query("Other", "probe", &[], None),
            ],
        )],
    );
    let declarations = "body sizeA using v on Config::ConfigVersion::size() { 1 }\n\
         pre c1 using v on Config::ConfigVersion::probe { self.size() > 0 }\n";
    let checked = compiled(&document, declarations, SpineLimits::default());
    assert!(!checked.package().checked().dispatch_tables().is_empty());

    let refusal = compile(
        &document,
        &format!("{declarations}pre c2 using v on Config::Other::probe {{ self.size() > 0 }}\n"),
        SpineLimits::default(),
    )
    .expect_err("the call on an Other receiver finds a family with no body");
    assert_eq!(refusal.code(), Code::AmbiguousDispatch);
    let cause = refused_family(&refusal);
    assert_eq!(cause.catalog.cause(), "no-applicable");
    assert_eq!(cause.operation.node, operation_name("Other", "size"));
    // The family's refusal is located at the call that needed it.
    assert_at_clause(&refusal, "c2");

    // A call on a receiver type that has no `size` anywhere is not that
    // family's: it refuses `missing_declaration`/`missing-name` at the call.
    let document = package(
        vec![
            query("ConfigVersion", "size", &[], None),
            query("ConfigVersion", "probe", &[], None),
        ],
        &[
            (
                "Other",
                "",
                vec![
                    query("Other", "size", &[], None),
                    query("Other", "probe", &[], None),
                ],
            ),
            ("Lone", "", vec![query("Lone", "probe", &[], None)]),
        ],
    );
    let refusal = compile(
        &document,
        &format!("{declarations}pre c3 using v on Config::Lone::probe {{ self.size() > 0 }}\n"),
        SpineLimits::default(),
    )
    .expect_err("Lone has no `size`");
    assert_eq!(refusal.code(), Code::MissingDeclaration);
    let CompileRefusal::Check { refusals } = refusal.as_ref() else {
        panic!("an S3 refusal, got {refusal:?}");
    };
    assert_eq!(refusals[0].cause.cause(), Some("missing-name"));
    assert_at_clause(&refusal, "c3");
}

/// The first refusal of the S3 refusal `refusal` is located at the clause
/// `clause`, and the refusal carries a source region.
fn assert_at_clause(refusal: &CompileRefusal, clause: &str) {
    let CompileRefusal::Check { refusals } = refusal else {
        panic!("an S3 refusal, got {refusal:?}");
    };
    let region = refusals.first_region();
    assert!(
        matches!(&refusals[0].location.origin, Origin::StateClause { clause: found, .. } if found == clause),
        "{:?}",
        refusals[0].location
    );
    assert!(region.is_some(), "a region at the call");
}

/// FR-302-AC-1 (TC-793): a call whose receiver's static type is an abstract
/// type conforming to the root's declaring type names the root's table.
/// `Mid` is abstract, between `ConfigVersion` and `Sub`, and a clause on
/// `Mid` calls `size`.
#[trace("TC-793", "FR-302-AC-1")]
#[test]
fn a_call_on_an_abstract_conforming_type_names_the_roots_table() {
    let document = abstract_type(
        &package(
            vec![
                query("ConfigVersion", "size", &[], None),
                query("ConfigVersion", "probe", &[], None),
            ],
            &[
                ("Mid", "ConfigVersion", vec![]),
                (
                    "Sub",
                    "Mid",
                    vec![query("Sub", "size", &[], Some("ConfigVersion"))],
                ),
            ],
        ),
        "Mid",
    );
    let checked = compiled(
        &document,
        "body sizeA using v on Config::ConfigVersion::size() { 1 }\n\
         body sizeB using v on Config::Sub::size() { 2 }\n\
         pre cm using v on Config::Mid::probe { self.size() > 0 }\n",
        SpineLimits::default(),
    );
    let graph = checked.package().checker_record();
    let mut found = Vec::new();
    calls(
        graph
            .checked()
            .state_clause("cm")
            .expect("cm")
            .body()
            .root(),
        graph.scope().dispatch_operations(),
        &mut found,
    );
    assert_eq!(found.len(), 1);
    assert_eq!(graph.checked().dispatch_tables().len(), 1);
}

/// FR-302 Inputs, TC-196 D07: a dispatched call in an operation body is no
/// input to linking. It refuses `ill_typed`/`operator-ineligible`, where the
/// body is checked.
#[trace("TC-1019", "FR-302-AC-9")]
#[test]
fn a_dispatched_call_in_an_operation_body_refuses_ill_typed() {
    let document = package(
        vec![
            query("ConfigVersion", "size", &[], None),
            query("ConfigVersion", "other", &[], None),
            query("ConfigVersion", "probe", &[], None),
        ],
        &[],
    );
    let refusal = compile(
        &document,
        "body sizeA using v on Config::ConfigVersion::size() { 1 }\n\
         body otherA using v on Config::ConfigVersion::other() { self.size() }\n\
         pre c using v on Config::ConfigVersion::probe { self.other() > 0 }\n",
        SpineLimits::default(),
    )
    .expect_err("a body cannot dispatch");
    assert_eq!(refusal.code(), Code::IllTyped);
    let CompileRefusal::Check { refusals } = refusal.as_ref() else {
        panic!("an S3 refusal, got {refusal:?}");
    };
    assert_eq!(refusals[0].cause.cause(), Some("operator-ineligible"));
}

/// FR-096-AC-20 (TC-1018): a function synthesized for dispatch from the
/// unit's declarations is located at them. The body function of `A.size`
/// resolves to the body expression of its `operation-body`, the precondition
/// function to the first unit `pre` clause of its operation (the
/// disjunction `B.size` takes with `A.size` too), and each clause function's
/// one `generated` occurrence to its body.
#[trace("TC-1018", "FR-096-AC-20")]
#[test]
fn a_function_synthesized_for_dispatch_is_located_at_the_declarations_it_came_from() {
    let document = package(
        vec![
            query("ConfigVersion", "size", &[], None),
            query("ConfigVersion", "probe", &[], None),
        ],
        &[(
            "Sub",
            "ConfigVersion",
            vec![query("Sub", "size", &[], Some("ConfigVersion"))],
        )],
    );
    let pre_a = "pre preA using v on Config::ConfigVersion::size { true }";
    let pre_b = "pre preB using v on Config::Sub::size { false }";
    let declarations = format!(
        "body sizeA using v on Config::ConfigVersion::size() {{ 11 }}\n\
         body sizeB using v on Config::Sub::size() {{ 22 }}\n\
         {pre_a}\n{pre_b}\n\
         pre c using v on Config::ConfigVersion::probe {{ self.size() > 0 }}\n"
    );
    let (text, _) = unit(&document, &declarations);
    let checked = compiled(&document, &declarations, SpineLimits::default());
    let graph = checked.package().checker_record();
    let region_text = |name: &str| -> (String, String) {
        let index = (0..)
            .map_while(|index| {
                graph
                    .checked()
                    .functions()
                    .function_state(index)
                    .map(|state| (index, state.name()))
            })
            .find_map(|(index, found)| (found == name).then_some(index))
            .unwrap_or_else(|| panic!("a function named {name}"));
        let location = Location::root(Origin::Body {
            function: name.to_owned(),
            index,
        });
        let region = graph
            .region(&location)
            .unwrap_or_else(|| panic!("{name} resolves to a region"));
        let text_of = |region: &fsl_foundation::source::provenance::SourceRegion| {
            let (start, end) = (region.start() as usize, region.end() as usize);
            text[start..end].to_owned()
        };
        // Its one occurrence is `generated`, at the same location.
        let key = graph.function_identity(name).expect("an identity");
        let occurrences: Vec<_> = graph
            .occurrences(
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("fixture graph occurrences admit")
            .filter(|(node, origin, _)| *node == key && origin.role().as_str() == "generated")
            .collect();
        let [(_, _, found)] = occurrences.as_slice() else {
            panic!("one generated occurrence of {name}, got {occurrences:?}");
        };
        assert_eq!(graph.region(found).as_ref(), Some(&region), "{name}");
        (text_of(&region), name.to_owned())
    };
    let size_a = operation_name("ConfigVersion", "size");
    let size_b = operation_name("Sub", "size");
    assert_eq!(region_text(&size_a).0, "11");
    assert_eq!(region_text(&size_b).0, "22");
    assert_eq!(region_text(&format!("{size_a}.precondition")).0, pre_a);
    assert_eq!(region_text(&format!("{size_b}.precondition")).0, pre_b);
    assert_eq!(
        region_text(&format!("{size_b}.precondition.effective")).0,
        pre_b
    );
}

/// `document` with the object type `name` given `supertypes` (its names).
fn with_supertypes(document: &[u8], name: &str, supertypes: &[&str]) -> Vec<u8> {
    let mut envelope: Value = serde_json::from_slice(document).expect("valid JSON");
    envelope["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|node| node["identity"] == format!("ix://{PACKAGE}/{name}"))
        .expect("the type")["supertypes"] = json!(supertypes
        .iter()
        .map(|supertype| format!("ix://{PACKAGE}/{supertype}"))
        .collect::<Vec<_>>());
    serde_json::to_vec(&envelope).expect("valid JSON")
}

/// `size` redefined at `Sub` (`B`) and at `C`, both subtypes of
/// `ConfigVersion` (`A`), with the concrete `D` inheriting from both and redefining it without a
/// body; `area`
/// redefined at `Sub` only. The probes the calls are written in.
fn diamond() -> Vec<u8> {
    with_supertypes(
        &package(
            vec![
                query("ConfigVersion", "size", &[], None),
                query("ConfigVersion", "area", &[], None),
                query("ConfigVersion", "probe1", &[], None),
                query("ConfigVersion", "probe2", &[], None),
            ],
            &[
                (
                    "Sub",
                    "ConfigVersion",
                    vec![
                        query("Sub", "size", &[], Some("ConfigVersion")),
                        query("Sub", "area", &[], Some("ConfigVersion")),
                    ],
                ),
                (
                    "C",
                    "ConfigVersion",
                    vec![query("C", "size", &[], Some("ConfigVersion"))],
                ),
                (
                    "D",
                    "ConfigVersion",
                    vec![query("D", "size", &[], Some("ConfigVersion"))],
                ),
            ],
        ),
        "D",
        &["Sub", "C"],
    )
}

/// The failing subtypes of `refusal`, as `(operation, cause, subtype)` in
/// report order.
fn failures(refusal: &CompileRefusal) -> Vec<(String, &'static str, String)> {
    let CompileRefusal::Check { refusals } = refusal else {
        panic!("an S3 refusal, got {refusal:?}");
    };
    refusals
        .iter()
        .map(|refusal| {
            let CheckCause::DispatchLink(cause) = &*refusal.cause else {
                panic!("a dispatch link refusal, got {:?}", refusal.cause);
            };
            assert_eq!(cause.code, Code::AmbiguousDispatch);
            assert_eq!(cause.catalog.code(), "ambiguous_dispatch");
            let failure = cause.subtype.as_ref().expect("a failing subtype");
            assert_eq!(cause.catalog.cause(), failure.cause);
            (
                cause.operation.node.clone(),
                failure.cause,
                failure.subtype.node.clone(),
            )
        })
        .collect()
}

/// FR-302-AC-2 and FR-302-AC-4 (TC-794 steps 1 and 3): `D` inherits `size`
/// from `Sub` and `C`, which both redefine `ConfigVersion.size` and neither
/// dominates the other, so the unit refuses `ambiguous_dispatch`/
/// `multiple-undominated` naming `D`, both candidates and the dominance
/// pairs. A unit whose second call is `area`, with bodies only at `Sub`, adds
/// `no-applicable` for `C` and `ConfigVersion`: one refusal names all three
/// failures in charge order (`area` before `size`, though the `size` call is
/// written first; subtypes by ascending effective identity), the same on a
/// second compile, with no checked package.
#[trace("TC-794", "FR-302-AC-2", "FR-302-AC-4")]
#[test]
fn a_unit_with_several_ambiguous_families_is_refused_once_naming_each() {
    let document = diamond();
    let size = "body sizeA using v on Config::ConfigVersion::size() { 1 }\n\
                body sizeB using v on Config::Sub::size() { 2 }\n\
                body sizeC using v on Config::C::size() { 3 }\n\
                pre c1 using v on Config::ConfigVersion::probe1 { self.size() > 0 }\n";
    let refusal = compile(&document, size, SpineLimits::default())
        .expect_err("D has two undominated candidates");
    assert_eq!(refusal.code(), Code::AmbiguousDispatch);
    assert_eq!(
        failures(&refusal),
        [(
            operation_name("ConfigVersion", "size"),
            "multiple-undominated",
            operation_name_of_type("D"),
        )]
    );
    let cause = refused_family(&refusal);
    let failure = cause.subtype.as_ref().expect("a failing subtype");
    assert_eq!(
        failure
            .candidates
            .iter()
            .map(|key| key.node.clone())
            .collect::<Vec<_>>(),
        [
            operation_name("C", "size"),
            operation_name("ConfigVersion", "size"),
            operation_name("Sub", "size"),
        ]
    );
    assert_eq!(
        failure
            .dominance_pairs
            .iter()
            .map(|(over, under)| (over.node.clone(), under.node.clone()))
            .collect::<Vec<_>>(),
        [
            (
                operation_name("C", "size"),
                operation_name("ConfigVersion", "size")
            ),
            (
                operation_name("Sub", "size"),
                operation_name("ConfigVersion", "size")
            ),
        ]
    );

    let both = format!(
        "{size}body areaB using v on Config::Sub::area() {{ 4 }}\n\
         pre c2 using v on Config::ConfigVersion::probe2 {{ self.area() > 0 }}\n"
    );
    let refusal = compile(&document, &both, SpineLimits::default()).expect_err("two families fail");
    let expected = [
        (
            operation_name("ConfigVersion", "area"),
            "no-applicable",
            operation_name_of_type("C"),
        ),
        (
            operation_name("ConfigVersion", "area"),
            "no-applicable",
            operation_name_of_type("ConfigVersion"),
        ),
        (
            operation_name("ConfigVersion", "size"),
            "multiple-undominated",
            operation_name_of_type("D"),
        ),
    ];
    assert_eq!(failures(&refusal), expected);
    let again = compile(&document, &both, SpineLimits::default()).expect_err("refused again");
    assert_eq!(failures(&again), expected);
}

fn object_reference(effective: EffectiveId, key: &str) -> ObjectReference {
    fixture_object_reference(fixture_universe(7), effective, key)
}

/// Evaluates clause `name` of `checked` over one object of type `receiver`,
/// a `ConfigVersion` with `versionNumber` 1 and no parent, and gives the
/// outcome.
fn run_pre(checked: &CheckedUnit, name: &str, receiver: EffectiveId) -> FamilyOutcome<Quire> {
    let observations = pre_observations(checked, name, receiver);
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, filament_eval::StorageLimits::default());
    let evaluation = checked
        .package()
        .evaluate_clause(
            &QualifiedName::unqualified(name, fixture_bounds(), fixture_storage()).unwrap(),
            &observations,
            &mut ctx,
        )
        .unwrap_or_else(|failure| panic!("{name} evaluates, got {failure:?}"))
        .evaluation;
    evaluation.outcome
}

fn pre_observations(
    checked: &CheckedUnit,
    name: &str,
    receiver: EffectiveId,
) -> AdmittedObservations {
    let package = checked.package();
    let graph = package.checker_record();
    let clause = graph.checked().state_clause(name).expect("the clause");
    let reference = object_reference(receiver, "self");
    let environment = ObjectEnvironment::new(
        ObjectClosure::new(
            graph.scope().types(),
            vec![(
                reference.clone(),
                vec![
                    (
                        "versionNumber",
                        FieldValue::Present(Quire::Integer(Integer::from(1_i64))),
                    ),
                    ("parent", FieldValue::Absent),
                ],
            )],
            &[],
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("a closed environment"),
    );
    AdmittedObservations {
        usage: AdmissionUsage::default(),
        clause: clause.identity().clone(),
        current: None,
        pre: Some(Observation {
            identity: DocumentRef {
                authority: "test".to_owned(),
                identity: "pre".to_owned(),
            },
            environment,
            populations: BTreeMap::new(),
            out_of_range: Vec::new(),
        }),
        post: None,
        self_object: reference,
        self_population: None,
        invocation: None,
        self_kind: fsl_semantics::model::observation::SelfKind::Object,
        receiver_pre: None,
        receiver_post: None,
        parameters: Vec::new(),
        value_origins: Default::default(),
        result: None,
        created: Vec::new(),
        deleted: Vec::new(),
    }
}

#[trace("TC-1269", "FR-107-AC-22", "FR-107-AC-23", "FR-109-AC-16")]
#[test]
fn observed_dispatch_records_the_actual_effective_precondition_and_body() {
    use fsl_eval::value::{ConsequentContextKind, ConsequentObservationLimits, ConsequentState};
    let document = package(
        vec![
            query("ConfigVersion", "size", &[], None),
            query("ConfigVersion", "probe", &[], None),
        ],
        &[],
    );
    let declarations = "body sizeA using v on Config::ConfigVersion::size() { if true implies true then 1 else 0 }\npre before using v on Config::ConfigVersion::size { false implies true }\npre c using v on Config::ConfigVersion::probe { self.size() > 0 }\n";
    let checked = compiled(&document, declarations, SpineLimits::default());
    let receiver = checked
        .package()
        .checked()
        .state_clause("c")
        .unwrap()
        .context();
    let ordinary = run_pre(&checked, "c", receiver.clone());
    assert!(matches!(
        ordinary,
        FamilyOutcome::Evaluated(Outcome::Completed(Quire::Boolean(true)))
    ));
    let observations = pre_observations(&checked, "c", receiver.clone());
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, filament_eval::StorageLimits::default());
    let observed = checked
        .package()
        .evaluate_clause_observed(
            &QualifiedName::unqualified("c", fixture_bounds(), fixture_storage()).unwrap(),
            &observations,
            &mut ctx,
            ConsequentObservationLimits {
                retained_bytes: 1_000_000,
            },
        )
        .expect("observed native dispatch");
    assert!(matches!(
        observed.evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Quire::Boolean(true)))
    ));
    let observation = observed.consequent_observation().unwrap();
    let events = observation.events().expect("complete native observation");
    assert_eq!(
        events.iter().map(|event| event.state).collect::<Vec<_>>(),
        [ConsequentState::Skipped, ConsequentState::Entered]
    );
    assert_ne!(events[0].context, events[1].context);
    for event in events {
        let context =
            &observation.contexts()[event.context.expect("actual dispatched body context")];
        assert!(matches!(&context.kind, ConsequentContextKind::Call { .. }));
        assert!(checked
            .package()
            .checker_record()
            .occurrence_region(event.implication.node().clone(), event.implication.origin())
            .is_some());
    }
}

/// [`run_pre`]'s completed Boolean.
fn evaluate_pre(checked: &CheckedUnit, name: &str, receiver: EffectiveId) -> bool {
    match run_pre(checked, name, receiver) {
        FamilyOutcome::Evaluated(Outcome::Completed(Quire::Boolean(value))) => value,
        other => panic!("a completed Boolean, got {other:?}"),
    }
}

/// FR-302-AC-6 (TC-809): `size` has a body at `ConfigVersion` (`A`) returning
/// 1 and a redefinition at `Sub` (`B`) returning 2; the precondition is
/// `self.size() = 2`. The unit compiles; the precondition is `true` for a
/// receiver whose most-specific type is `B` and `false` for one of type `A`.
#[trace("TC-809", "FR-302-AC-6")]
#[test]
fn evaluation_runs_the_body_the_linked_table_selects_for_the_receivers_type() {
    let document = package(
        vec![
            query("ConfigVersion", "size", &[], None),
            query("ConfigVersion", "probe", &[], None),
        ],
        &[(
            "Sub",
            "ConfigVersion",
            vec![query("Sub", "size", &[], Some("ConfigVersion"))],
        )],
    );
    let checked = compiled(
        &document,
        "body sizeA using v on Config::ConfigVersion::size() { 1 }\n\
         body sizeB using v on Config::Sub::size() { 2 }\n\
         pre onA using v on Config::ConfigVersion::probe { self.size() = 2 }\n\
         pre onB using v on Config::Sub::probe { self.size() = 2 }\n",
        SpineLimits::default(),
    );
    let graph = checked.package().checker_record();
    let a = graph.checked().state_clause("onA").expect("onA").context();
    let b = graph.checked().state_clause("onB").expect("onB").context();
    assert_ne!(a, b);
    assert!(evaluate_pre(&checked, "onA", b.clone()));
    assert!(!evaluate_pre(&checked, "onA", a.clone()));
}

/// FR-395-AC-12 (TC-1089 step 8): a function the checker synthesizes from an
/// operation `body` owns its arithmetic record though no call can name it,
/// and that record is no fault for a call to an unrelated function.
#[trace("TC-1089", "FR-395-AC-12")]
#[test]
fn a_clause_function_is_a_known_owner_and_no_fault() {
    let declarations = format!(
        "{}\nfunction inc using v(x: Int[0, 9]): Int[0, 10] pure {{ x + 1 }}",
        add_unit(
            "body renamed using v on Config::ConfigVersion::add(n) { n + deref(self).versionNumber }"
        )
    );
    let document = add_package();
    let checked = compiled(&document, &declarations, SpineLimits::default());
    let graph = checked.package().checker_record();
    let clause_owner = graph
        .requirements()
        .values()
        .filter_map(|record| record.owner())
        .find(|owner| *owner != "inc")
        .expect("the body's record has a clause function as owner");
    assert!(graph.declares_function(clause_owner));
    assert!(graph.checked().functions().callable(clause_owner).is_none());

    let (text, packages) = unit(&document, &declarations);
    let call = fsl_replay::Call {
        clocks: Default::default(),
        wire_arguments: Vec::new(),
        canonical_values: false,
        snapshot: None,
        function: "inc".to_owned(),
        arguments: vec![fsl_replay::CallArgument {
            parameter: "x".to_owned(),
            value: filament_exact::Value::Integer(Integer::from(3_i64)),
        }],
        accounting: fsl_replay_base::test_support::scalar_limits(),
        storage: filament_eval::StorageLimits::default(),
        supplied: filament_semantic_value::supplied_stop::SuppliedLimits::default(),
        backend: filament_eval::ExecutionBackendChoice::Interpreter,
        live_occurrences: fsl_replay::spine::DEFAULT_LIVE_OCCURRENCES,
    };
    let dependencies = DependencyInput::default();
    let objects = fsl_replay::ObjectEnvironment::default();
    let cancel = Cancel::new();
    let request = fsl_replay::RunRequest::new(
        fsl_replay::CompileUnit {
            source: SourceIdentity::new("a", "u"),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        &packages,
        &dependencies,
        SpineLimits::default(),
        &call,
        &objects,
        &cancel,
    );
    let route = route_bounds(fsl_replay_base::test_support::scalar_limits(), &cancel);
    let exec = route_exec(&route);
    let (result, ()) = fsl_replay::run_with_requirements(request, &exec, |_, _| ())
        .expect("a clause function's record is no fault");
    assert_eq!(result.requirements().members().len(), 1);
}

/// FR-290-AC-15 (TC-774), the synthesized-owner case: a `value-validity`
/// item whose owner is a function the checker synthesizes from an operation
/// `body` is no application item `replay` can select by name, so
/// `PluginReplayContext::request` refuses it `NotReplayable`.
#[trace("TC-774", "FR-290-AC-15")]
#[test]
fn a_synthesized_owners_application_item_is_not_replayable() {
    let declarations = format!(
        "{}\nfunction inc using v(x: Int[0, 9]): Int[0, 10] pure {{ x + 1 }}",
        add_unit(
            "body renamed using v on Config::ConfigVersion::add(n) { n + deref(self).versionNumber }"
        )
    );
    let document = add_package();
    let (text, packages) = unit(&document, &declarations);
    let source = SourceIdentity::new("a", "u");
    let cancel = fixture_bounds().cancel();
    let limits = SpineLimits::default();
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        cancel,
    )
    .expect("parses")
    .into_value();
    let models = spine::select(
        &parsed,
        &packages,
        limits.model,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("selects")
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            fixture_bounds(),
            fixture_storage(),
        ),
    )
    .expect("checks")
    .into_value();
    let emitted = spine::package(&checked, spine::PackageEmissionLimits::default(), cancel)
        .expect("packages")
        .into_value();
    let route = test_bounds();
    let exec = route_exec(&route);
    let context = fsl_replay::PluginReplayContext::new(
        &checked,
        &emitted,
        &models,
        fsl_replay::CallerLimits::default(),
        fsl_replay::PluginReplayInvocation::new(
            filament_semantic_value::value_path::InvocationDocumentRef {
                authority: "test".to_owned(),
                identity: "ix://test/invocation".to_owned(),
                revision_namespace: "commits".to_owned(),
                revision: "a1".to_owned(),
            },
            filament_semantic_value::value_path::InvocationDocumentRef {
                authority: "test".to_owned(),
                identity: "ix://test/invocation".to_owned(),
                revision_namespace: "commits".to_owned(),
                revision: "a1".to_owned(),
            },
            filament_semantic_value::value_path::ObservationIdentity {
                authority: "test".to_owned(),
                identity: "selected-observation".to_owned(),
            },
            Vec::new(),
        ),
        &exec,
    )
    .expect("the context builds");
    let graph = checked.package().checker_record();
    let (synthesized, inc): (Vec<_>, Vec<_>) = graph
        .requirements()
        .iter()
        .filter(|(_, record)| record.owner().is_some())
        .partition(|(_, record)| record.owner() != Some("inc"));
    assert!(!synthesized.is_empty() && !inc.is_empty());
    let plugin = fsl_replay::BackendId::new("acme");
    for (key, record) in synthesized {
        let owner = record.owner().expect("an owner");
        assert!(graph.checked().functions().callable(owner).is_none());
        let refusal = context
            .request(key, &[], &plugin, Vec::new(), &exec)
            .err()
            .expect("a synthesized owner is no function replay selects");
        assert_eq!(
            refusal,
            fsl_replay::PluginReplayRefusal::NotReplayable { key: key.clone() }
        );
        let settled = refusal
            .record(fsl_replay::RequestIndex::new(0), plugin.clone())
            .expect("a non-replayable owner settles an inconclusive record");
        assert!(matches!(
            (settled.value()).native_value(),
            fsl_replay::TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::ReplayRefused(
                Code::UnknownRequiredFeature
            ))
        ));
    }
    // The unit's own function is replayable.
    for (key, _) in inc {
        context
            .request(key, &[], &plugin, Vec::new(), &exec)
            .expect("an application item of `inc`");
    }
}

/// FR-151-AC-19, FSpec TC-196 D10 on the dispatch path (QSL-935): a member's
/// own `pre` clauses are conjoined in ascending clause name under FR-006's
/// short-circuit, whatever their source order. `ConfigVersion::size` has the
/// clauses `Aaa` and `Zzz`, one `false` and the other undefined (it calls
/// `other`, whose own precondition is `false`). With the false clause named
/// first the undefined clause is neither evaluated nor reported (the call is
/// undefined for `size`'s own false precondition); with the undefined clause
/// named first the false one is not reached (the call is undefined for
/// `other`'s). Swapping only the source order does not change the outcome.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-19", "FR-120-AC-15")]
#[test]
fn own_precondition_clauses_conjoin_in_ascending_name_whatever_the_source_order() {
    let document = package(
        vec![
            query("ConfigVersion", "size", &[], None),
            query("ConfigVersion", "other", &[], None),
            query("ConfigVersion", "probe", &[], None),
        ],
        &[],
    );
    let run = |first: &str, second: &str| {
        let declarations = format!(
            "body sizeA using v on Config::ConfigVersion::size() {{ 1 }}\n\
             body otherA using v on Config::ConfigVersion::other() {{ 1 }}\n\
             pre otherPre using v on Config::ConfigVersion::other {{ false }}\n\
             {first}\n{second}\n\
             pre c1 using v on Config::ConfigVersion::probe {{ self.size() > 0 }}\n"
        );
        let checked = compiled(&document, &declarations, SpineLimits::default());
        let receiver = checked
            .package()
            .checked()
            .state_clause("c1")
            .expect("c1")
            .context();
        let outcome = run_pre(&checked, "c1", receiver.clone());
        format!("{outcome:?}")
    };
    let falsy =
        |name: &str| format!("pre {name} using v on Config::ConfigVersion::size {{ false }}");
    let undefined = |name: &str| {
        format!("pre {name} using v on Config::ConfigVersion::size {{ self.other() > 0 }}")
    };

    // The false clause sorts first: the undefined one is never evaluated.
    let false_first = run(&falsy("Aaa"), &undefined("Zzz"));
    assert_eq!(false_first, run(&undefined("Zzz"), &falsy("Aaa")));
    // The undefined clause sorts first: the false one is never reached.
    let undefined_first = run(&undefined("Aaa"), &falsy("Zzz"));
    assert_eq!(undefined_first, run(&falsy("Zzz"), &undefined("Aaa")));
    // The two orders differ in what they evaluate: the false clause makes
    // `size`'s own precondition false, the undefined one carries `other`'s.
    assert!(
        false_first.contains("\"operation\": \"size\""),
        "{false_first:?}"
    );
    assert!(
        undefined_first.contains("\"operation\": \"other\""),
        "{undefined_first:?}"
    );
}

/// Runs `pre c1 ... Sub::probe { self.size() = 2 }` on a `Sub` receiver with
/// `sub_pre` as `Sub::size`'s own `pre` clauses and `a_pre` as
/// `ConfigVersion::size`'s: the clause's outcome.
fn run_sub_size_probe(sub_pre: &[(&str, bool)], a_pre: &[(&str, bool)]) -> FamilyOutcome<Quire> {
    let document = package(
        vec![
            query("ConfigVersion", "size", &[], None),
            query("ConfigVersion", "probe", &[], None),
        ],
        &[(
            "Sub",
            "ConfigVersion",
            vec![query("Sub", "size", &[], Some("ConfigVersion"))],
        )],
    );
    let mut declarations = String::from(
        "body sizeA using v on Config::ConfigVersion::size() { 1 }\n\
         body sizeB using v on Config::Sub::size() { 2 }\n",
    );
    for (name, value) in a_pre {
        declarations.push_str(&format!(
            "pre {name} using v on Config::ConfigVersion::size {{ {value} }}\n"
        ));
    }
    for (name, value) in sub_pre {
        declarations.push_str(&format!(
            "pre {name} using v on Config::Sub::size {{ {value} }}\n"
        ));
    }
    declarations.push_str("pre c1 using v on Config::Sub::probe { self.size() = 2 }\n");
    let checked = compiled(&document, &declarations, SpineLimits::default());
    let receiver = checked
        .package()
        .checked()
        .state_clause("c1")
        .expect("c1")
        .context();
    run_pre(&checked, "c1", receiver.clone())
}

fn is_precondition_false(outcome: &FamilyOutcome<Quire>) -> bool {
    let text = format!("{outcome:?}");
    text.contains("PreconditionFalse") && text.contains("\"operation\": \"size\"")
}

/// FR-151-AC-17: `B.size` with own clauses `PB1`, `PB2` and the redefined
/// `A.size`'s `PA` has the effective precondition `(PB1 and PB2) or PA`. With
/// `PB1` true, `PB2` false and `PA` true the call proceeds; with `PA` false
/// it is undefined for `precondition-false`, which a flat disjunction of the
/// three clauses (true through `PB1`) would not give.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-17")]
#[test]
fn effective_precondition_is_own_conjunction_or_the_redefined_precondition() {
    let sub = [("PB1", true), ("PB2", false)];
    let proceeds = run_sub_size_probe(&sub, &[("PA", true)]);
    assert!(
        matches!(
            &proceeds,
            FamilyOutcome::Evaluated(Outcome::Completed(Quire::Boolean(true)))
        ),
        "PA true admits the call: {proceeds:?}"
    );
    let refused = run_sub_size_probe(&sub, &[("PA", false)]);
    assert!(is_precondition_false(&refused), "PA false: {refused:?}");
    // Both own clauses true admit the call whatever `PA` says.
    let own = run_sub_size_probe(&[("PB1", true), ("PB2", true)], &[("PA", false)]);
    assert!(
        matches!(
            &own,
            FamilyOutcome::Evaluated(Outcome::Completed(Quire::Boolean(true)))
        ),
        "PB1 and PB2 true: {own:?}"
    );
}

/// FR-151-AC-18: an operation member with no own precondition clause has
/// `true` as `own(m)`, so its effective precondition is `true` whatever the
/// redefined member's precondition says.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-18")]
#[test]
fn a_member_without_own_precondition_clauses_is_unconditionally_admitted() {
    let outcome = run_sub_size_probe(&[], &[("PA", false)]);
    assert!(
        matches!(
            &outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Quire::Boolean(true)))
        ),
        "B without own clauses ignores a false PA: {outcome:?}"
    );
}

/// FR-576-AC-2, FR-302-AC-8 (TC-1011): an operation body no dispatched call
/// reaches is checked all the same. The uncalled well-formed body compiles;
/// an uncalled body of the wrong type and one with the wrong parameter count
/// each refuse `ill_typed`/`type-mismatch` located at the body.
#[trace("FR-576-AC-2", "TC-1011", "FR-302-AC-8")]
#[test]
fn an_uncalled_body_is_checked_for_its_type_and_arity() {
    let document = add_package();
    compiled(
        &document,
        "body ok using v on Config::ConfigVersion::add(amount) { amount }\n",
        SpineLimits::default(),
    );
    for body in [
        "body tooMany using v on Config::ConfigVersion::add(amount, extra) { amount }",
        "body wrongType using v on Config::ConfigVersion::add(amount) { true }",
    ] {
        let refusal = compile(&document, body, SpineLimits::default())
            .expect_err("the uncalled body does not match its operation");
        assert_eq!(refusal.code(), Code::IllTyped, "{body}");
        let CompileRefusal::Check { refusals } = refusal.as_ref() else {
            panic!("an S3 refusal for {body}, got {refusal:?}");
        };
        let region = refusals.first_region();
        let [refusal] = refusals.as_slice() else {
            panic!("one refusal for {body}, got {refusals:?}");
        };
        assert_eq!(refusal.cause.cause(), Some("type-mismatch"), "{body}");
        assert!(region.is_some(), "{body}: located at the body");
        assert!(
            matches!(
                &refusal.location.origin,
                Origin::Body { function, .. } if function == &operation_name("ConfigVersion", "add")
            ),
            "{body}: {:?}",
            refusal.location
        );
    }
}

/// FR-576-AC-8: an uncalled body that contains a dispatched call refuses
/// `ill_typed`/`operator-ineligible` at the body; without the call it
/// compiles.
#[trace("FR-576-AC-8", "TC-1011")]
#[test]
fn an_uncalled_body_with_a_dispatched_call_refuses_operator_ineligible() {
    let document = add_package();
    let refusal = compile(
        &document,
        "body bad using v on Config::ConfigVersion::add(amount) { self.probe() }\n",
        SpineLimits::default(),
    )
    .expect_err("a dispatched call in a body refuses");
    assert_eq!(refusal.code(), Code::IllTyped);
    let CompileRefusal::Check { refusals } = refusal.as_ref() else {
        panic!("an S3 refusal, got {refusal:?}");
    };
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal, got {refusals:?}");
    };
    assert_eq!(refusal.cause.cause(), Some("operator-ineligible"));
    assert!(matches!(
        &refusal.location.origin,
        Origin::Body { function, .. } if function == &operation_name("ConfigVersion", "add")
    ));
    compiled(
        &document,
        "body fine using v on Config::ConfigVersion::add(amount) { amount }\n",
        SpineLimits::default(),
    );
}

/// FR-576-AC-10 (TC-1011): an operation that declares no result and has an
/// `operation-body` refuses `ill_typed`/`type-mismatch` located at the body,
/// with no package; the same unit without the body compiles.
#[trace("FR-576-AC-10", "TC-1011")]
#[test]
fn a_body_on_an_operation_without_a_declared_result_refuses_type_mismatch() {
    let mut touch = query("ConfigVersion", "touch", &[], None);
    touch.as_object_mut().unwrap().remove("returns");
    let document = package(
        vec![query("ConfigVersion", "add", &["amount"], None), touch],
        &[],
    );
    let ok = "body ok using v on Config::ConfigVersion::add(amount) { amount }\n";
    let refusal = compile(
        &document,
        &format!("{ok}body noResult using v on Config::ConfigVersion::touch() {{ true }}\n"),
        SpineLimits::default(),
    )
    .expect_err("a body with no declared result to check against refuses");
    assert_eq!(refusal.code(), Code::IllTyped);
    let CompileRefusal::Check { refusals } = refusal.as_ref() else {
        panic!("an S3 refusal, got {refusal:?}");
    };
    let region = refusals.first_region();
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal, got {refusals:?}");
    };
    assert_eq!(refusal.cause.cause(), Some("type-mismatch"));
    assert!(region.is_some(), "located at the body");
    assert!(matches!(
        &refusal.location.origin,
        Origin::Body { function, .. } if function == &operation_name("ConfigVersion", "touch")
    ));
    compiled(&document, ok, SpineLimits::default());
}

/// FSpec FR-500-AC-1 (QSL-2685): the spine's own `parse` entry refuses a unit
/// that declares an edition other than `1-draft` with `unknown_edition` at the
/// edition literal and no other diagnostic, as `fsl-command`'s header check does.
#[trace("FSpec-FR-500-AC-1")]
#[test]
fn the_spine_parse_refuses_an_unsupported_edition_at_its_literal() {
    let source = SourceIdentity::new("a", "u");
    let text = "language \"ix:native\" edition \"0-draft\";\nfunction f(): Boolean pure { true }";
    let failure = match spine::parse(
        &ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        SpineLimits::default().source,
        &Cancel::new(),
    ) {
        Ok(_) => panic!("an unsupported edition is refused"),
        Err(failure) => failure,
    };
    let refusal = spine::refusal_or_fault(failure).expect("a refusal, not a fault");
    match *refusal {
        CompileRefusal::Source(diagnostic) => {
            assert_eq!(diagnostic.code.as_str(), "unknown_edition");
            let span = diagnostic.byte_span().expect("located");
            assert_eq!(&text[span.start..span.end], "\"0-draft\"");
        }
        other => panic!("expected the source refusal, got {other:?}"),
    }
}
