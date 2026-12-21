// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1090 (FR-396-AC-2 to FR-396-AC-4): `compile_admitted`'s context holds
//! every record, tuple and union declaration the check admitted, with the keys the
//! spine's own checked graph minted, and refuses as typed. Only the oracle
//! that produces the expected keys runs the spine directly. FR-396-AC-1 (the
//! crate root alone) is `admitted_composite_root_only.rs`.

use fsl_foundation::Setting;
use fsl_replay::spine::{self, ParseRequest, SpineLimits};
use fsl_replay::{
    compile_admitted, AdmittedCompositeForm, AdmittedContext, AdmittedLookupRefusal,
    DependencyInput, EmittedUnit, NodeKey, ReplayLimits, SourceIdentity, StageLimits,
    SuppliedLibrary,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_node, fixture_storage};
use fsl_replay_spine::route::{route_exec, test_bounds};
use ix_trace_rs::trace;
use std::collections::BTreeSet;

use filament_exact::Cancel;
use filament_exact::{ValueType, VariantId};
use filament_semantic_value::declaration::CompositeShape;
use fsl_semantics::check::NodeTag;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::value::enumeration::mint_union_variant_id;

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
// Two same-shaped records, tuples and unions, a union with a record payload,
// an enum and functions: the enum and the functions are the nodes a composite
// lookup refuses as the wrong kind.
const UNIT: &str = "record Left { a: Boolean; b: Boolean; }\n\
     record Right { a: Boolean; b: Boolean; }\n\
     tuple First(Boolean, Boolean);\n\
     tuple Second(Boolean, Boolean);\n\
     enum Color { BLUE, RED }\n\
     union Shape { Empty, Circle(Integer) }\n\
     union Twin { Empty, Circle(Integer) }\n\
     union Holder { Nothing, Has(Left, Boolean) }\n\
     union Nest { Flat, Deep(Shape, Holder) }\n\
     function is_blue using v(c: Color): Boolean pure { false }\n\
     function uses_left using v(x: Left): Boolean pure { x.a }\n";
const POINTS: &str = "record Point { x: Boolean; }\nunion Pick { A, B(Point) }\n";

fn unit_identity() -> SourceIdentity {
    SourceIdentity::new("a", "u")
}

fn limits() -> StageLimits {
    [(Setting::S1InputBytes, 1 << 20)].into_iter().collect()
}

fn wire(key: NodeKey) -> NodeKey {
    key.clone()
}

fn admit(text: &str, dependencies: &DependencyInput) -> EmittedUnit<AdmittedContext> {
    compile_admitted(
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: unit_identity(),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: text.as_bytes(),
            },
            &Default::default(),
            dependencies,
            limits(),
            ReplayLimits::default(),
        ),
        &fsl_replay_base::test_support::FixtureContext::new().exec(),
    )
    .expect("the unit compiles")
}

fn library(identity: &str, name: &str, body: &str) -> SuppliedLibrary {
    SuppliedLibrary {
        identity: identity.to_owned(),
        source: SourceIdentity::new("a", name),
        path: format!("{name}.native"),
        bytes: format!("{HEADER}{body}").into_bytes(),
    }
}

/// Run `read` over the spine's own checked graph of `text`.
fn with_spine_graph<T>(text: &str, read: impl FnOnce(&SourceCheckedGraph) -> T) -> T {
    with_spine_package(text, |package| read(package.checker_record()))
}

/// Run `read` over the spine's own checked package of `text`.
fn with_spine_package<T>(text: &str, read: impl FnOnce(&fsl_package::CheckedPackage) -> T) -> T {
    let source = unit_identity();
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("parses")
    .into_value();
    let models = spine::select(
        &parsed,
        &Default::default(),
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
    read(checked.package())
}

/// One record or tuple declaration as the spine's own checked package holds
/// it: the id of its `composite_type` semantic node, the key its checked
/// `TypeEnvironment` gives it (the key replay converts arguments against),
/// its name and form. Read from the type environment and the semantic graph,
/// not from the checked type nodes the facade reads.
type Expected = (NodeKey, NodeKey, String, AdmittedCompositeForm);

/// A union member as the producer's own minting gives it: the member name,
/// the `VariantId` of the FR-441 key over the union's node id, and the
/// payload position types from the checked `TypeEnvironment`.
type ExpectedMember = (String, VariantId, Vec<ValueType>);

/// Every record, tuple and union declaration of `graph`, ascending by node
/// id.
fn spine_composites(graph: &SourceCheckedGraph) -> Vec<Expected> {
    let mut composites = Vec::new();
    for declaration in graph.scope().types().composites() {
        let form = match declaration.shape() {
            CompositeShape::Record(_) => AdmittedCompositeForm::Record,
            CompositeShape::Tuple(_) => AdmittedCompositeForm::Tuple,
            CompositeShape::Union(_) => AdmittedCompositeForm::Union,
        };
        let name = declaration.name().to_owned();
        let node = graph
            .semantic_graph()
            .nodes()
            .find(|node| {
                node.node_tag() == NodeTag::CompositeType
                    && node
                        .declaration()
                        .and_then(|declared| declared.last())
                        .map(|last| last.as_str())
                        == Some(name.as_str())
            })
            .expect("the declaration's composite_type node")
            .key();
        composites.push((node, declaration.key(), name, form));
    }
    composites.sort_by_key(|(node, ..)| node.clone());
    composites
}

const MONEY_MODEL: &str = r#"language "ix:native" edition "1-draft";
domain "test/original-encoding";
record Money { amount: Integer; }"#;

fn selected_record(
    packages: &fsl_model_intake::ModelPackageInput,
    identity: &str,
    alias: &str,
    artifact: &str,
) -> (EmittedUnit<AdmittedContext>, NodeKey) {
    let text = format!(
        "{HEADER}model {alias} = \"{identity}\";\n\
         function keep using v(x: Integer): Integer pure {{ x }}"
    );
    let dependencies = DependencyInput::default();
    let request = || {
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: unit_identity(),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: text.as_bytes(),
            },
            packages,
            &dependencies,
            StageLimits::default(),
            ReplayLimits::default(),
        )
    };
    let route = test_bounds();
    let exec = route_exec(&route);
    let plain = fsl_replay::compile_package(request(), &exec).expect("checked emission");
    let admitted = compile_admitted(
        request(),
        &fsl_replay_base::test_support::FixtureContext::new().exec(),
    )
    .expect("selected record context");
    let context = admitted.context();
    assert_eq!(context.package_bytes(), plain.package().bytes());
    assert_eq!(context.package_bytes(), admitted.package().bytes());
    let wire: serde_json::Value = serde_json::from_slice(context.package_bytes()).unwrap();
    let owner = serde_json::json!({
        "kind": "model",
        "identity": identity,
        "node": format!("ix://{identity}/{artifact}")
    });
    let record = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|node| node["owner"] == owner)
        .expect("original Money declaration in the emitted model");
    let key = fsl_foundation::node_wire::node_key_from_json(
        &record["node_id"],
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let money = context.composite_declaration(&key).expect("model record");
    assert_eq!(money.form(), AdmittedCompositeForm::Record);
    assert_eq!(money.node(), &key);
    assert_eq!(money.key(), &key);
    assert_eq!(money.qualified_name(), [alias, artifact]);
    (admitted, key)
}

#[trace("TC-1090", "FR-396-AC-11")]
#[test]
fn selected_record_retains_the_original_model_node_and_package_bytes() {
    let original = "test/original-encoding";
    let other = "test/other-encoding";
    let second = MONEY_MODEL.replace(original, other);
    let packages = fsl_model_intake::package_input(
        [MONEY_MODEL.as_bytes(), second.as_bytes()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let (first, key) = selected_record(&packages, original, "M", "Money");
    let (_, renamed) = selected_record(&packages, original, "N", "Money");
    assert_eq!(key, renamed);
    let (_, foreign) = selected_record(&packages, other, "M", "Money");
    assert_ne!(key, foreign);
    assert_eq!(
        first.context().composite_declaration(&foreign),
        Err(AdmittedLookupRefusal::Unknown {
            declaration: foreign,
            case: None
        })
    );
}

#[trace("TC-1090", "FR-396-AC-11")]
#[test]
fn selected_record_preserves_domain_artifact_spelling() {
    let original = "test/original-encoding";
    let input = fsl_model_intake::package_input(
        [MONEY_MODEL.as_bytes()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    // Domain artifact ids have a wider alphabet than native identifiers.
    let document = input.get(original).unwrap().to_json_bytes();
    let mut domain: serde_json::Value = serde_json::from_slice(&document).unwrap();
    let record = &mut domain["types"][0];
    let uri = "ix://test/original-encoding/Money-Net";
    record["identity"] = uri.into();
    record["fields"][0]["identity"] = format!("{uri}/amount").into();
    let bytes = serde_json::to_vec(&domain).unwrap();
    let packages = fsl_model_intake::package_input(
        [bytes.as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    selected_record(&packages, original, "M", "Money-Net");
}

/// The context holds exactly the spine's record and tuple keys; same-shaped
/// declarations have distinct keys, and a repeated lookup returns the same.
#[trace("TC-1090", "FR-396-AC-2")]
#[test]
fn composite_keys_are_the_spines_distinct_and_stable() {
    let text = format!("{HEADER}{UNIT}");
    let (expected, parameter) = with_spine_graph(&text, |graph| {
        let parameter = graph
            .checked()
            .functions()
            .callable("uses_left")
            .expect("the function")
            .parameters()[0]
            .1
            .checked_copy(fixture_bounds(), fixture_storage())
            .expect("the parameter type copies");
        (spine_composites(graph), parameter)
    });
    let mut names: Vec<_> = expected.iter().map(|(.., name, _)| name.as_str()).collect();
    names.sort_unstable();
    assert_eq!(
        names,
        ["First", "Holder", "Left", "Nest", "Right", "Second", "Shape", "Twin"]
    );

    let admitted = admit(&text, &DependencyInput::default());
    let context = admitted.context();
    let table: Vec<Expected> = context
        .composites()
        .map(|composite| {
            (
                composite.node().clone(),
                composite.key().clone(),
                composite
                    .qualified_name()
                    .last()
                    .expect("a name")
                    .as_str()
                    .to_owned(),
                composite.form(),
            )
        })
        .collect();
    assert_eq!(table, expected);

    // The kernel key is the one the checked function signature carries for
    // a parameter of the record's type.
    let left = context
        .composites()
        .find(|composite| composite.qualified_name().last().map(|n| n.as_str()) == Some("Left"))
        .expect("Left");
    assert_eq!(parameter, ValueType::Composite(left.key().clone()));

    let keys: BTreeSet<_> = expected.iter().map(|(_, key, ..)| key.clone()).collect();
    assert_eq!(keys.len(), 8, "each declaration has its own key");

    for (node, key, ..) in &expected {
        let first = context
            .composite_declaration(&wire(node.clone()))
            .expect("found");
        let again = context
            .composite_declaration(&wire(node.clone()))
            .expect("found");
        assert_eq!(first.key().clone(), *key);
        assert_eq!(first, again);
    }
    let recompiled = admit(&text, &DependencyInput::default());
    let again: Vec<_> = recompiled.context().composites().collect();
    let first: Vec<_> = context.composites().collect();
    assert_eq!(again, first);
}

/// An id nobody admitted is `Unknown`; an enum and a function of this
/// package are `WrongKind`; no lookup returns a partial value.
#[trace("TC-1090", "FR-396-AC-3")]
#[test]
fn composite_lookups_refuse_unknown_and_wrong_kind_ids() {
    let admitted = admit(&format!("{HEADER}{UNIT}"), &DependencyInput::default());
    let context = admitted.context();

    let nobody = fixture_node(7);
    assert_eq!(
        context.composite_declaration(&nobody),
        Err(AdmittedLookupRefusal::Unknown {
            declaration: nobody,
            case: None
        })
    );

    let color = wire(context.enums().next().expect("the enum").key().clone());
    assert_eq!(
        context.composite_declaration(&color),
        Err(AdmittedLookupRefusal::WrongKind { declaration: color })
    );

    let function = with_spine_graph(&format!("{HEADER}{UNIT}"), |graph| {
        graph.function_identity("is_blue").expect("the function")
    });
    let id = wire(function);
    assert_eq!(
        context.composite_declaration(&id),
        Err(AdmittedLookupRefusal::WrongKind { declaration: id })
    );
}

/// The oracle for a union's members: the member keys the producer mints over
/// the union's node id, retyped as `VariantId`s, with the payload types the
/// checked `TypeEnvironment` declares, read independently of the facade.
fn spine_members(graph: &SourceCheckedGraph, name: &str) -> (NodeKey, Vec<ExpectedMember>) {
    let types = graph.scope().types();
    let declaration = types
        .composites()
        .find(|declaration| declaration.name() == name)
        .expect("the union");
    let node = types.union_key(declaration.key()).expect("sealed");
    let CompositeShape::Union(members) = declaration.shape() else {
        panic!("{name} is a union");
    };
    let members = members
        .iter()
        .map(|member| {
            let minted = mint_union_variant_id(
                node.clone(),
                member.identifier(),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("a variant id");
            // The sealed environment's own binding agrees with the minting.
            let sealed = types
                .union_member_named(
                    &declaration.key(),
                    member.identifier(),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("the member lookup completes")
                .and_then(|(_, declared)| declared.member())
                .expect("a sealed member");
            assert_eq!(sealed.variant(), &minted);
            (
                member.identifier().to_owned(),
                minted,
                member
                    .positions()
                    .iter()
                    .map(|position| {
                        position
                            .checked_copy(fixture_bounds(), fixture_storage())
                            .expect("the position type copies")
                    })
                    .collect(),
            )
        })
        .collect();
    (node, members)
}

/// FR-092-AC-20: the union rows the emission carries are read from the same
/// sealed declarations the admitted composites expose, not rebuilt: for every
/// admitted union, the row's settled key is the composite's node, its type
/// handle the composite's key, and each member entry the composite's sealed
/// `UnionMember` and payload positions in declared order.
#[trace("TC-1021", "FR-092-AC-20")]
#[test]
fn emitted_union_rows_carry_the_admitted_composites_sealed_members_and_payloads() {
    let text = format!("{HEADER}{UNIT}");
    let admitted = admit(&text, &DependencyInput::default());
    let rows = with_spine_package(&text, |package| {
        fsl_package::emit(
            package,
            &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
                .through_original_operation(),
        )
        .expect("the package emits")
        .selected_source_union_rows()
        .to_vec()
    });
    let unions: Vec<_> = admitted
        .context()
        .composites()
        .filter(|composite| composite.form() == AdmittedCompositeForm::Union)
        .collect();
    assert_eq!(unions.len(), 4, "Shape, Twin, Holder and Nest");
    assert_eq!(rows.len(), unions.len());
    for composite in unions {
        let row = rows
            .iter()
            .find(|row| &row.settled_key == composite.node())
            .expect("an admitted union has a row under its settled key");
        assert_eq!(&row.type_handle, composite.key());
        let members = composite.union_members().expect("a union has members");
        assert_eq!(row.members.len(), members.len());
        for (row, member) in row.members.iter().zip(members) {
            assert_eq!(&row.member, member.member());
            assert_eq!(row.payload.as_ref(), member.payload());
            assert_eq!(row.payload_nodes.len(), member.payload().len());
        }
    }
}

/// A union is found by its `composite_type` node id with its kernel key and
/// every member's `VariantId` and payload in declared order; two same-shaped
/// unions have distinct keys and member ids; a record payload position is
/// `ValueType::Composite` of the record's admitted key.
#[trace("TC-1090", "FR-396-AC-6", "FR-396-AC-8")]
#[test]
fn union_members_are_the_producers_minted_variants_in_declared_order() {
    let text = format!("{HEADER}{UNIT}");
    let admitted = admit(&text, &DependencyInput::default());
    let context = admitted.context();
    let by_name = |name: &str| {
        context
            .composites()
            .find(|composite| composite.qualified_name().last().map(|n| n.as_str()) == Some(name))
            .expect("admitted")
    };

    let shape_of = |name: &str| by_name(name).union_members().expect("members");
    let mut seen = BTreeSet::new();
    for name in ["Shape", "Twin", "Holder"] {
        let (node, expected) = with_spine_graph(&text, |graph| spine_members(graph, name));
        let found = by_name(name);
        assert_eq!(found.form(), AdmittedCompositeForm::Union);
        // The witness value of a union names the settled node.
        assert_eq!(found.node().clone(), node);
        assert_eq!(context.composite_declaration(&wire(node)), Ok(found));
        let members: Vec<ExpectedMember> = found
            .union_members()
            .expect("a union has members")
            .iter()
            .map(|member| {
                (
                    member.identifier().to_owned(),
                    member.variant(),
                    member
                        .payload()
                        .iter()
                        .map(|position| {
                            position
                                .checked_copy(fixture_bounds(), fixture_storage())
                                .expect("the position type copies")
                        })
                        .collect(),
                )
            })
            .collect();
        assert_eq!(members, expected);
        for (_, variant, _) in &members {
            assert!(
                seen.insert(variant.clone()),
                "member ids are distinct across unions"
            );
        }
    }
    assert_eq!(seen.len(), 2 + 2 + 2, "Shape, Twin and Holder: six members");

    let (shape, twin) = (by_name("Shape"), by_name("Twin"));
    assert_ne!(shape.key(), twin.key());
    assert_eq!(
        shape.union_members().map(<[_]>::len),
        twin.union_members().map(<[_]>::len)
    );

    // Literal payloads, independent of the environment the oracle reads.
    for union in [shape_of("Shape"), shape_of("Twin")] {
        let payloads: Vec<_> = union.iter().map(|m| m.payload()).collect();
        assert_eq!(payloads, [&[][..], &[ValueType::Integer][..]]);
    }

    // A record payload position carries the record's kernel key.
    let left = by_name("Left");
    let has = &by_name("Holder").union_members().expect("members")[1];
    assert_eq!(
        has.payload(),
        [ValueType::Composite(left.key().clone()), ValueType::Boolean]
    );
    assert!(by_name("Left").union_members().is_none());

    // A union position is `ValueType::Composite` of that union's kernel key
    // (its type handle), not of its node id; the checked signature of a
    // parameter of the union's type says the same.
    let (shape, holder) = (by_name("Shape"), by_name("Holder"));
    let deep = &by_name("Nest").union_members().expect("members")[1];
    assert_eq!(
        deep.payload(),
        [
            ValueType::Composite(shape.key().clone()),
            ValueType::Composite(holder.key().clone())
        ]
    );
    let parameter = with_spine_graph(
        &format!("{HEADER}{UNIT}function takes using v(s: Shape): Boolean pure {{ false }}\n"),
        |graph| {
            graph
                .checked()
                .functions()
                .callable("takes")
                .expect("function")
                .parameters()[0]
                .1
                .checked_copy(fixture_bounds(), fixture_storage())
                .expect("the parameter type copies")
        },
    );
    assert_eq!(parameter, ValueType::Composite(shape.key().clone()));

    // Recompiling returns the same union declarations.
    let again = admit(&text, &DependencyInput::default());
    assert_eq!(
        again.context().composites().collect::<Vec<_>>(),
        context.composites().collect::<Vec<_>>()
    );
}

/// A record a dependency admitted is `Foreign`, naming that dependency,
/// directly or through an intermediate library; the unit's own record is
/// found.
#[trace("TC-1090", "FR-396-AC-3")]
#[test]
fn a_dependencys_composite_is_foreign() {
    let points = library("test/points", "points", POINTS);
    let alone = compile_admitted(
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: points.source.clone(),
                package_name: points.identity.clone(),
                path: &points.path,
                bytes: &points.bytes,
            },
            &Default::default(),
            &DependencyInput::default(),
            limits(),
            ReplayLimits::default(),
        ),
        &fsl_replay_base::test_support::FixtureContext::new().exec(),
    )
    .expect("the library compiles");
    let found = |name: &str| {
        wire(
            alone
                .context()
                .composites()
                .find(|composite| {
                    composite.qualified_name().last().map(|n| n.as_str()) == Some(name)
                })
                .expect("the declaration")
                .node()
                .clone(),
        )
    };
    let (point_id, pick_id) = (found("Point"), found("Pick"));
    let package = alone.context().package_name().clone();
    let mid = library(
        "test/mid",
        "mid",
        "import \"test/points\" as p;\nfunction h using v(): Boolean pure { true }\n",
    );

    for (import, dependencies) in [
        ("test/points", vec![points.clone()]),
        ("test/mid", vec![points.clone(), mid.clone()]),
    ] {
        let text = format!("{HEADER}import \"{import}\" as d;\n{UNIT}");
        let admitted = admit(
            &text,
            &DependencyInput::new(dependencies).expect("a dependency input"),
        );
        let context = admitted.context();
        for declaration in [point_id.clone(), pick_id.clone()] {
            assert_eq!(
                context.composite_declaration(&declaration),
                Err(AdmittedLookupRefusal::Foreign {
                    declaration,
                    package: package.clone(),
                })
            );
        }
        assert_eq!(context.composites().count(), 8);
        for own in context.composites() {
            assert_eq!(
                context.composite_declaration(&wire(own.node().clone())),
                Ok(own)
            );
        }
    }
}
