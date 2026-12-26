// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-417, TC-418 and TC-419: FR-094's model-owned, `Reference<T>`,
//! `Population<T>[N]`, clause-function and quantity type nodes, checked
//! structurally: which nodes exist, what each preimage carries and which
//! node each reference names.

use filament_semantic_value::checking::CheckMode;
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{Integer, NodeKey, Presence, UnionMember};
use fsl_forms::{
    BinaryOperator, BuiltinType, DeclaredClauseKind, Expression, FunctionDeclaration, TypeForm,
    TypeFormHead,
};
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

use super::super::test_support::view::{node_ref, preimage};
use super::super::{generated_location, type_declaration, Lowering, SemanticGraph, SemanticNode};
use super::*;
use crate::check::checked_dispatch::{checked_dispatch_operation, DispatchRoot, OperationClauses};
use crate::check::family::fixtures::{empty_scope, fixture_source};
use crate::check::family::{DeclarationOccurrences, OccurrenceRole};
use crate::check::test_exact::{bounds, copied, exact, key_text, storage, type_environment};
use crate::check::{CheckCause, PackageDeclarations, Scope, SourceCheckedGraph};
use crate::model::accounting::ModelNormalizationLimits;
use crate::model::dispatch::GeneralizationClosure;
use crate::model::domain_package::{
    DomainPackage, DomainPackageRecord, EnumRecord, FieldMemberRecord, Multiplicity,
    NativeValueType, ObjectTypeRecord, OperationMemberRecord, OperationParameterRecord,
    OperationResult, PersistenceInterfaceRecord, RecordValueTypeRecord, RelationshipDirection,
    RelationshipEnd, RelationshipRecord, SequenceTypeRecord, StateMachineRecord,
    StateMachineStateRecord, StateMachineTransitionRecord, ValueTypeRef, VariantRecord,
};
use crate::model::normalize::{normalize, NormalizeOutcome};
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, ObjectTypeDeclaration, TypeEnvironment,
    UnionMemberDeclaration,
};
use filament_semantic_value::location::ExpressionLocation as Location;

mod expression_depth;
mod place_rows;

const SPAN: fsl_foundation::Span = fsl_foundation::Span { start: 0, end: 0 };

/// Every application node whose operation is `identity`.
fn applications<'g>(graph: &'g SemanticGraph, identity: &str) -> Vec<&'g SemanticNode> {
    graph
        .nodes()
        .filter(|node| preimage(node)["body"]["operation"]["identity"] == json!(identity))
        .collect()
}

/// The parameter node named `name` at `level`.
fn parameter<'g>(graph: &'g SemanticGraph, name: &str, level: u64) -> &'g SemanticNode {
    graph
        .nodes()
        .find(|node| {
            let preimage = preimage(node);
            node.semantic_form() == "parameter"
                && preimage["body"]["members"][0]["value"]["value"] == json!(name)
                && preimage["body"]["members"][1]["value"]["value"] == json!(level.to_string())
        })
        .unwrap_or_else(|| panic!("no parameter node {name} at level {level}"))
}

fn member_declaration(node: &SemanticNode) -> Json {
    preimage(node)["body"]["operation"]["member"]["declaration"]["digest"].clone()
}

/// The model node of the declaration `name` of `acme/orders` in `graph`.
fn model_node_of(graph: &SemanticGraph, name: &str) -> NodeKey {
    let found: Vec<NodeKey> = graph
        .nodes()
        .filter(|node| {
            preimage(node)["owner"]["node"] == json!(format!("ix://acme/orders/{name}"))
                && matches!(node.node_tag(), NodeTag::Model | NodeTag::Relation)
        })
        .map(SemanticNode::key)
        .collect();
    assert_eq!(found.len(), 1, "one model node for {name}");
    found[0].clone()
}

/// Lower external object declarations whose checked fields point back into
/// the same object graph. The semantic scope supplies those field types,
/// while the admitted package supplies their declaration identities.
fn lower_external_object_references(self_reference: bool, mutual_reference: bool) {
    let a = key("CycleA");
    let b = key("CycleB");
    let mut records = vec![object("CycleA", &[])];
    if mutual_reference {
        records.push(object("CycleB", &[]));
    }
    if self_reference {
        records.push(DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: key("CycleA/self"),
            owner: a.clone(),
            value_type: ValueTypeRef::Package(a.clone()),
            multiplicity: one(),
            presence: Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
        }));
    }
    if mutual_reference {
        records.extend([
            DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: key("CycleA/peer"),
                owner: a.clone(),
                value_type: ValueTypeRef::Package(b.clone()),
                multiplicity: one(),
                presence: Presence::Required,
                subsets: Vec::new(),
                redefines: None,
                position: usize::from(self_reference),
            }),
            DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: key("CycleB/peer"),
                owner: b.clone(),
                value_type: ValueTypeRef::Package(a.clone()),
                multiplicity: one(),
                presence: Presence::Required,
                subsets: Vec::new(),
                redefines: None,
                position: 0,
            }),
        ]);
    }
    let package = DomainPackage::new(
        DomainPackageRef {
            identity: PACKAGE.to_owned(),
        },
        records,
    );
    let NormalizeOutcome::Completed(view) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        bounds(),
        storage(),
    ) else {
        panic!("the cyclic object fixture normalizes");
    };
    let model = AdmittedModel::new(&package, &view, bounds(), storage())
        .expect("the normalized cyclic object fixture is admitted")
        .with_alias("M");
    let a_id = view.type_identities()[&a].clone();
    let mut a_fields = Vec::new();
    if self_reference {
        a_fields.push(FieldDeclaration::new(
            "self",
            ValueType::Reference(a_id.clone()),
            Presence::Required,
        ));
    }
    if mutual_reference {
        let b_id = view.type_identities()[&b].clone();
        a_fields.push(FieldDeclaration::new(
            "peer",
            ValueType::Reference(b_id.clone()),
            Presence::Required,
        ));
        let types = type_environment(
            [],
            [
                ObjectTypeDeclaration::new(a_id, "M::CycleA", a_fields),
                ObjectTypeDeclaration::new(
                    b_id,
                    "M::CycleB",
                    vec![FieldDeclaration::new(
                        "peer",
                        ValueType::Reference(view.type_identities()[&a].clone()),
                        Presence::Required,
                    )],
                ),
            ],
        );
        lower_external_object_graph(model, types, &a);
    } else {
        let types = type_environment(
            [],
            [ObjectTypeDeclaration::new(a_id, "M::CycleA", a_fields)],
        );
        lower_external_object_graph(model, types, &a);
    }
}

fn lower_external_object_graph(
    model: AdmittedModel,
    types: TypeEnvironment,
    root: &DeclarationKey,
) {
    let scope = Scope::new(
        types,
        filament_checked::model::operation::OperationTable::default(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        None,
        Vec::new(),
        bounds(),
        storage(),
    )
    .expect("the scope indexes");
    let (result, graph, _) = lower_in_scope(
        &scope,
        std::slice::from_ref(&model),
        Default::default(),
        |lowering| lowering.model_node(root, &generated_location()),
    );
    result.expect("external object references terminate");
    let object_nodes: Vec<_> = graph
        .nodes()
        .filter(|node| node.semantic_form() == "object_type")
        .collect();
    assert_eq!(
        object_nodes.len(),
        if model.declarations.records.contains_key(&key("CycleB")) {
            2
        } else {
            1
        },
        "each recursively reached external object is retained once"
    );
}

#[trace("FSpec-FR-322-AC-25")]
#[test]
fn external_object_self_reference_terminates_on_the_normal_stack() {
    lower_external_object_references(true, false);
}

#[trace("FSpec-FR-322-AC-25")]
#[test]
fn external_object_mutual_references_terminate_on_the_normal_stack() {
    lower_external_object_references(false, true);
}

/// Lower the selected external object `CycleA` under alias `M`, whose `self`
/// member has type `member` (`member_ref` in the package). When `denoted`, a
/// source region (a `type` occurrence) already denotes the member's type node.
/// Returns that node, the graph and the occurrences.
fn lower_selected_member(
    member_ref: ValueTypeRef,
    member: ValueType,
    denoted: bool,
) -> (NodeKey, SemanticGraph, DeclarationOccurrences<Location>) {
    let a = key("CycleA");
    let package = DomainPackage::new(
        DomainPackageRef {
            identity: PACKAGE.to_owned(),
        },
        vec![
            object("CycleA", &[]),
            DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: key("CycleA/self"),
                owner: a.clone(),
                value_type: member_ref,
                multiplicity: one(),
                presence: Presence::Required,
                subsets: Vec::new(),
                redefines: None,
                position: 0,
            }),
        ],
    );
    let NormalizeOutcome::Completed(view) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        bounds(),
        storage(),
    ) else {
        panic!("the object fixture normalizes");
    };
    let model = AdmittedModel::new(&package, &view, bounds(), storage())
        .expect("the normalized object fixture is admitted")
        .with_alias("M");
    let a_id = view.type_identities()[&a].clone();
    let types = type_environment(
        [],
        [ObjectTypeDeclaration::new(
            a_id,
            "M::CycleA",
            vec![FieldDeclaration::new("self", member, Presence::Required)],
        )],
    );
    let scope = crate::check::family::fixtures::scope_with(types, Vec::new());
    let region = type_declaration("Region");
    let (member_type, graph, occurrences) = lower_in_scope(
        &scope,
        std::slice::from_ref(&model),
        Default::default(),
        |lowering| {
            let object = lowering
                .model_node(&a, &generated_location())
                .expect("the selected object keys");
            let member_type =
                lowering.source_value_member_nodes[&(object, "self".to_owned())].clone();
            if denoted {
                lowering
                    .record(member_type.clone(), OccurrenceRole::Type, region.clone())
                    .expect("the region records");
            }
            member_type
        },
    );
    (member_type, graph, occurrences)
}

/// The `generated` occurrences of `node`, as their locations.
fn generated_sites(
    occurrences: &DeclarationOccurrences<Location>,
    node: &NodeKey,
) -> Vec<Location> {
    occurrences
        .iter_role(OccurrenceRole::Generated, exact())
        .expect("within the fixture limits")
        .filter(|(key, _, _)| key == node)
        .map(|(_, _, at)| at.clone())
        .collect()
}

/// FR-093-AC-80: a selected external member type that a source region denotes
/// carries no `generated` occurrence.
#[trace("FR-093-AC-80")]
#[test]
fn a_region_denoted_selected_member_type_has_no_generated_occurrence() {
    let (member_type, _, occurrences) = lower_selected_member(
        ValueTypeRef::Native(NativeValueType::Boolean),
        ValueType::Boolean,
        true,
    );
    assert_eq!(generated_sites(&occurrences, &member_type), Vec::new());
}

/// FR-093-AC-80: a selected external member type that nothing else reaches
/// keeps one `generated` occurrence at its model-selection site.
#[trace("FR-093-AC-80")]
#[test]
fn an_unreached_selected_member_type_keeps_its_selection_site() {
    let (member_type, _, occurrences) = lower_selected_member(
        ValueTypeRef::Native(NativeValueType::Boolean),
        ValueType::Boolean,
        false,
    );
    assert_eq!(
        generated_sites(&occurrences, &member_type),
        vec![type_declaration("M")]
    );
}

/// FR-093-AC-80: every node that only a selected member's type reaches, the
/// bound leaves under `Int[0, 10]` and under a many-valued `Text[0, 8; nfc]`
/// among them, takes the selection site, never the root that resolves to no
/// region.
#[trace("FR-093-AC-80")]
#[test]
fn nodes_reached_only_through_a_selected_member_type_take_its_selection_site() {
    let text = filament_exact::TextType::new(0, 8, filament_exact::TextProfile::Nfc)
        .expect("bounded text type");
    let text_set = crate::check::test_exact::collection_of(filament_exact::CollectionType::new(
        filament_exact::CollectionKind::Set,
        ValueType::Text(text),
        None,
    ));
    for (member_ref, member) in [
        (ValueTypeRef::Native(NativeValueType::Integer), int(0, 10)),
        (ValueTypeRef::Native(NativeValueType::Text), text_set),
    ] {
        let (_, graph, occurrences) = lower_selected_member(member_ref, member, false);
        assert!(
            graph
                .nodes()
                .any(|node| node.node_tag() == NodeTag::BoundedDomain),
            "the member type carries a bound leaf"
        );
        for node in graph.nodes() {
            if matches!(node.node_tag(), NodeTag::Model | NodeTag::Relation) {
                continue;
            }
            assert_eq!(
                generated_sites(&occurrences, &node.key()),
                vec![type_declaration("M")],
                "{:?} {}",
                node.node_tag(),
                node.semantic_form()
            );
        }
    }
}

/// FR-093-AC-80: a node shared by two selections takes the lesser selection
/// site, whichever selection is lowered first.
#[trace("FR-093-AC-80")]
#[test]
fn a_node_shared_by_two_selections_takes_the_lesser_site() {
    for order in [["M", "N"], ["N", "M"]] {
        let (key, occurrences) = {
            let scope = empty_scope();
            let (key, _, occurrences) =
                lower_in_scope(&scope, &[], Default::default(), |lowering| {
                    let mut shared = None;
                    for alias in order {
                        let site = type_declaration(alias);
                        let node = lowering.type_node(&int(0, 10), &site).expect("keys");
                        lowering.record_selected_model_type(&node, &site);
                        shared = Some(node);
                    }
                    shared.unwrap()
                });
            (key, occurrences)
        };
        assert_eq!(
            generated_sites(&occurrences, &key),
            vec![type_declaration("M")],
            "order {order:?}"
        );
    }
}

// ---------------------------------------------------------------------
// The `acme/orders` fixture of FR-094's Golden vectors section.
// ---------------------------------------------------------------------

const PACKAGE: &str = "acme/orders";

fn key(name: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: format!("ix://acme/orders/{name}"),
    }
}

/// FR-953-AC-1: a non-native map key keeps its declared type identity in the
/// rendered map type; unsupported key references have no rendering.
#[trace("TC-2663", "FR-953-AC-1")]
#[test]
fn a_package_map_key_renders_its_declared_type_name() {
    use crate::model::domain_package::AliasTypeRecord;

    let map_key = key("OrderKey");
    let records = BTreeMap::from([(
        map_key.clone(),
        DomainPackageRecord::AliasType(AliasTypeRecord {
            key: map_key.clone(),
            target: ValueTypeRef::Native(NativeValueType::Integer),
        }),
    )]);
    assert_eq!(
        rendered_map_type(
            &records,
            &ValueTypeRef::Package(map_key.clone()),
            "ix://filament/native/Clock"
        ),
        Some(format!("Map<{}, ix://filament/native/Clock>", map_key.node))
    );
    assert_eq!(
        rendered_map_type(
            &records,
            &ValueTypeRef::Native(NativeValueType::Text),
            "ix://filament/native/Clock"
        ),
        Some("Map<Text, ix://filament/native/Clock>".to_owned())
    );
    assert_eq!(
        rendered_map_type(
            &records,
            &ValueTypeRef::Native(NativeValueType::String),
            "ix://filament/native/Clock"
        ),
        Some("Map<String, ix://filament/native/Clock>".to_owned())
    );
    assert_eq!(
        rendered_map_type(&records, &ValueTypeRef::Clock, "ix://filament/native/Clock"),
        None
    );
}

fn one() -> Multiplicity {
    Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    }
}

fn object(name: &str, supertypes: &[&str]) -> DomainPackageRecord {
    DomainPackageRecord::ObjectType(ObjectTypeRecord {
        key: key(name),
        interface_features: None,
        abstract_type: false,
        supertypes: supertypes.iter().map(|name| key(name)).collect(),
    })
}

fn query(name: &str, owner: &str, redefines: Option<&str>) -> DomainPackageRecord {
    query_over(name, owner, redefines, &[])
}

/// [`query`] over the `Integer` parameters `parameters`, keyed
/// `<name>/<parameter>`.
fn query_over(
    name: &str,
    owner: &str,
    redefines: Option<&str>,
    parameters: &[&str],
) -> DomainPackageRecord {
    DomainPackageRecord::OperationMember(OperationMemberRecord {
        key: key(name),
        owner: key(owner),
        parameters: parameters
            .iter()
            .map(|parameter| OperationParameterRecord {
                key: key(&format!("{name}/{parameter}")),
                value_type: ValueTypeRef::Native(NativeValueType::Integer),
                multiplicity: one(),
                presence: filament_exact::Presence::Required,
            })
            .collect(),
        result: Some(OperationResult {
            value_type: ValueTypeRef::Native(NativeValueType::Integer),
            multiplicity: one(),
        }),
        effect: OperationEffect::default(),
        requires: Vec::new(),
        ensures: Vec::new(),
        has_body: true,
        redefines: redefines.map(key),
    })
}

/// `acme/orders` at `version`: object types `Order` (attribute `total`,
/// queries `size`, `count` and `scaled(n)`), `Invoice` and `Sub` (supertype
/// `Order`, redefining `size`, and `scaled` as `scaled(m)`), and the
/// relationship `billedTo`.
fn acme() -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef {
            identity: PACKAGE.to_owned(),
        },
        vec![
            object("Order", &[]),
            object("Invoice", &[]),
            object("Sub", &["Order"]),
            DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: key("Order/total"),
                owner: key("Order"),
                value_type: ValueTypeRef::Native(NativeValueType::Integer),
                multiplicity: one(),
                presence: Presence::Required,
                subsets: Vec::new(),
                redefines: None,
                position: 0,
            }),
            query("Order/size", "Order", None),
            query("Order/count", "Order", None),
            query("Sub/size", "Sub", Some("Order/size")),
            query_over("Order/scaled", "Order", None, &["n"]),
            query_over("Sub/scaled", "Sub", Some("Order/scaled"), &["m"]),
            DomainPackageRecord::Relationship(RelationshipRecord::test_support(
                key("billedTo"),
                None,
                RelationshipEnd {
                    type_identity: key("Order"),
                    role: Some("order".to_owned()),
                    multiplicity: Some(one()),
                },
                RelationshipEnd {
                    type_identity: key("Invoice"),
                    role: Some("invoice".to_owned()),
                    multiplicity: Some(one()),
                },
                RelationshipDirection::SourceToTarget,
                false,
            )),
        ],
    )
}

/// `acme/orders` at `version`, normalized and admitted.
struct Acme {
    view: EffectiveView,
    model: AdmittedModel,
    order: EffectiveId,
    invoice: EffectiveId,
    sub: EffectiveId,
}

fn admitted(version: &str) -> Acme {
    admitted_package(version, acme())
}

fn admitted_package(version: &str, package: DomainPackage) -> Acme {
    let NormalizeOutcome::Completed(view) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        bounds(),
        storage(),
    ) else {
        panic!("acme/orders {version} normalizes");
    };
    let model = AdmittedModel::new(&package, &view, bounds(), storage())
        .expect("the view is the package's own");
    let id = |name: &str| view.type_identities()[&key(name)].clone();
    Acme {
        order: id("Order"),
        invoice: id("Invoice"),
        sub: id("Sub"),
        model,
        view,
    }
}

/// The wire intake normally rules out inconsistent rows. Exercise the
/// authenticated lookup itself with a foreign binding and a second candidate
/// for a single declaration. Both failures must point at the member.
#[trace("TC-1334", "FR-230-AC-74", "FSpec-FR-415-AC-30")]
#[test]
fn qualified_time_owner_rejects_foreign_and_duplicate_candidates() {
    use fsl_foundation::diagnostic::Code;
    let Acme {
        mut model,
        order,
        invoice,
        ..
    } = admitted("1");
    let owner = fsl_forms::DeclaredName {
        name: "Order".to_owned(),
        span: fsl_foundation::Span { start: 8, end: 13 },
    };
    let foreign = DeclarationKey {
        package: "other/orders".to_owned(),
        ..key("Order")
    };
    model.declarations.types.insert(order.clone(), foreign);
    let cause = model
        .qualified_time_node(&owner, Some(&order), exact())
        .expect("within the fixture limits")
        .unwrap_err();
    assert_eq!(
        (cause.code(), cause.tag(), cause.span()),
        (Code::IllTyped, "type-mismatch", owner.span)
    );
    model.declarations.types.insert(order.clone(), key("Order"));
    model.declarations.types.insert(invoice, key("Order"));
    let cause = model
        .qualified_time_node(&owner, Some(&order), exact())
        .expect("within the fixture limits")
        .unwrap_err();
    assert_eq!(
        (cause.code(), cause.tag(), cause.span()),
        (Code::AmbiguousDeclaration, "ambiguous-name", owner.span)
    );
}

fn int(lower: i64, upper: i64) -> ValueType {
    ValueType::Int(
        exact()
            .interval(Integer::from(lower), Integer::from(upper))
            .unwrap(),
    )
}

/// `M::Order`, `M::Invoice` and `M::Sub`, as the acme model declares them:
/// `Order` declares `total: Int[0, 9]` and `Sub` inherits it.
fn types(acme: &Acme) -> TypeEnvironment {
    let total = vec![FieldDeclaration::new(
        "total",
        int(0, 9),
        Presence::Required,
    )];
    type_environment(
        [],
        [
            ObjectTypeDeclaration::new(acme.order.clone(), "M::Order", total),
            ObjectTypeDeclaration::new(acme.invoice.clone(), "M::Invoice", Vec::new()),
            ObjectTypeDeclaration::new(acme.sub.clone(), "M::Sub", Vec::new())
                .with_supertypes(vec![acme.order.clone()]),
        ],
    )
}

fn named(name: &str) -> TypeForm {
    TypeForm::name(name, SPAN)
}

fn population(target: &str, maximum: u64) -> TypeForm {
    TypeForm::new(TypeFormHead::Population, SPAN)
        .with_arguments(vec![named(target)])
        .with_bounds(vec![maximum.to_string()])
}

fn builtin(builtin: BuiltinType) -> TypeForm {
    TypeForm::builtin(builtin, SPAN)
}

fn name(name: &str) -> Expression {
    Expression::name(name.to_owned())
}

fn function(
    function_name: &str,
    parameters: &[(&str, TypeForm)],
    result: TypeForm,
    body: Expression,
) -> FunctionDeclaration {
    FunctionDeclaration::new(
        function_name,
        parameters
            .iter()
            .map(|(name, form)| ((*name).to_owned(), form.clone()))
            .collect(),
        result,
        None,
        body,
    )
}

fn check(acme: &Acme, functions: Vec<FunctionDeclaration>) -> SourceCheckedGraph {
    PackageDeclarations {
        types: types(acme),
        models: vec![acme.model.clone()],
        functions,
        ..PackageDeclarations::new(
            fixture_source(),
            "fixture",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::check::test_support::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("the acme functions check: {refusals:?}"))
}

/// The `OperationClauses` of `Order.size` (precondition `true`, body `7`),
/// `Order.count` (precondition `true`, body `1`) and `Sub.size`
/// (precondition `false`, body `8`), each over `self`; and of
/// `Order.scaled(self, n: Integer)` (precondition `true`, body `n`) and
/// `Sub.scaled(this, m: Integer)` (precondition `false`, body `m`), whose
/// redefinition renames both parameters.
fn clauses(acme: &Acme) -> OperationClauses {
    let mut clauses = OperationClauses::default();
    let literal = |value: i64| Expression::integer(value);
    let operations = [
        (
            "Order/size",
            "size",
            acme.order.clone(),
            "self",
            None,
            true,
            literal(7),
        ),
        (
            "Order/count",
            "count",
            acme.order.clone(),
            "self",
            None,
            true,
            literal(1),
        ),
        (
            "Sub/size",
            "size",
            acme.sub.clone(),
            "self",
            None,
            false,
            literal(8),
        ),
        (
            "Order/scaled",
            "scaled",
            acme.order.clone(),
            "self",
            Some("n"),
            true,
            name("n"),
        ),
        (
            "Sub/scaled",
            "scaled",
            acme.sub.clone(),
            "this",
            Some("m"),
            false,
            name("m"),
        ),
    ];
    for (operation, member, receiver, receiver_name, argument, precondition, body) in operations {
        let operation = key(operation);
        clauses.member.insert(operation.clone(), member.to_owned());
        let mut parameters = vec![(receiver_name.to_owned(), ValueType::Reference(receiver))];
        parameters.extend(argument.map(|argument| (argument.to_owned(), ValueType::Integer)));
        clauses.parameters.insert(operation.clone(), parameters);
        clauses.result.insert(operation.clone(), ValueType::Integer);
        clauses
            .own_precondition
            .insert(operation.clone(), Expression::boolean(precondition));
        clauses.own_body.insert(operation, body);
    }
    clauses
}

/// `checked_dispatch_operation` rooted at `root`, with the acme types.
fn dispatch(acme: &Acme, root: &str) -> PackageDeclarations {
    dispatch_with(acme, root, &clauses(acme))
}

/// [`dispatch`] over `clauses` in place of [`clauses`].
fn dispatch_with(acme: &Acme, root: &str, clauses: &OperationClauses) -> PackageDeclarations {
    let mut declarations = checked_dispatch_operation(
        &acme.view,
        crate::check::model_type_environment("fixture", &acme.view, bounds(), storage()).unwrap(),
        &DispatchRoot {
            key: key(root),
            closure: GeneralizationClosure::Closed,
        },
        clauses,
        fixture_source(),
        "fixture".to_owned(),
        &mut crate::model::accounting::NormalizationSteps::new(ModelNormalizationLimits::default()),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        bounds(),
        storage(),
    )
    .unwrap_or_else(|refusal| panic!("{root} links and checks: {refusal:?}"));
    declarations.types = types(acme);
    declarations
}

fn check_declarations(declarations: PackageDeclarations) -> SourceCheckedGraph {
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"))
}

/// A lowering over the admitted `models`, for keying a node directly.
fn lower<T>(
    models: &[AdmittedModel],
    units: filament_semantic_value::quantity::UnitTable,
    build: impl FnOnce(&mut Lowering<'_>) -> T,
) -> (T, SemanticGraph) {
    let (built, graph, _) = lower_with_occurrences(models, units, build);
    (built, graph)
}

/// Shared lowering setup for tests that need to inspect occurrences.
fn lower_with_occurrences<T>(
    models: &[AdmittedModel],
    units: filament_semantic_value::quantity::UnitTable,
    build: impl FnOnce(&mut Lowering<'_>) -> T,
) -> (T, SemanticGraph, DeclarationOccurrences<Location>) {
    let scope = empty_scope();
    lower_in_scope(&scope, models, units, build)
}

/// A scope carrying the checked types of the selected model `view` under
/// `alias`, as assembly builds it: lowering a selected object or record
/// value type reads that object's attributes or record fields from it.
fn model_scope(alias: &str, view: &EffectiveView) -> Scope {
    crate::check::family::fixtures::scope_with(
        crate::check::model_type_environment(alias, view, bounds(), storage())
            .expect("the model's types admit"),
        Vec::new(),
    )
}

/// Shared lowering setup over an explicit scope, for defensive model-shape
/// tests whose admitted union type must reach the payload lowering branch.
fn lower_in_scope<T>(
    scope: &Scope,
    models: &[AdmittedModel],
    units: filament_semantic_value::quantity::UnitTable,
    build: impl FnOnce(&mut Lowering<'_>) -> T,
) -> (T, SemanticGraph, DeclarationOccurrences<Location>) {
    let mut occurrences = DeclarationOccurrences::default();
    let owner = crate::check::SourceOwner::from(&fixture_source());
    let mut exec = crate::check::stage_exec::StageExec::roomy();
    let mut lowering = Lowering::new_with_source_owners(
        scope,
        &owner,
        &std::collections::BTreeMap::new(),
        models,
        &[],
        units,
        None,
        0,
        &mut occurrences,
        &mut exec,
        "fixture",
    );
    let built = build(&mut lowering);
    let graph = lowering
        .finish(&generated_location())
        .expect("lowering finishes")
        .graph;
    (built, graph, occurrences)
}

/// Exercise one malformed admitted union payload through the same lowering
/// branch that writes the selected model-union row.
fn model_union_refusal(
    payload_type: Option<ValueTypeRef>,
    retain_variant_record: bool,
) -> (KeyFault, bool) {
    let union_key = key("Phase");
    let case_key = key("variant/Phase-On");
    let mut records = vec![DomainPackageRecord::Enum(EnumRecord {
        key: union_key.clone(),
        name: "Phase".to_owned(),
        members: vec!["On".to_owned()],
    })];
    if payload_type
        .as_ref()
        .is_some_and(|payload| matches!(payload, ValueTypeRef::Package(target) if target == &key("ClockSequence")))
    {
        records.push(DomainPackageRecord::SequenceType(SequenceTypeRecord {
            key: key("ClockSequence"),
            items: ValueTypeRef::Clock,
        }));
    }
    records.push(DomainPackageRecord::Variant(VariantRecord {
        key: case_key.clone(),
        owner: union_key.clone(),
        case: "On".to_owned(),
        payload_type,
        position: 0,
    }));
    let package = DomainPackage::new(
        DomainPackageRef {
            identity: PACKAGE.to_owned(),
        },
        records,
    );
    let NormalizeOutcome::Completed(view) = normalize(
        &package,
        ModelNormalizationLimits::default(),
        bounds(),
        storage(),
    ) else {
        panic!("the malformed lowering fixture still normalizes")
    };
    let mut model = AdmittedModel::new(&package, &view, bounds(), storage())
        .expect("the admitted model is indexed");
    if !retain_variant_record {
        assert!(model.declarations.records.remove(&case_key).is_some());
    }
    let handle = model_declaration_key(
        PACKAGE,
        "model",
        "variant_type",
        union_key.node.as_str(),
        bounds(),
        storage(),
    )
    .expect("the model union handle is well formed");
    let member = UnionMember::construct(handle.clone(), "On".to_owned(), bounds(), storage())
        .expect("a case identity");
    let types = type_environment(
        [CompositeDeclaration::new(
            handle.clone(),
            "Phase",
            CompositeShape::Union(vec![UnionMemberDeclaration::from_verified(
                member,
                Vec::new(),
            )]),
        )],
        [],
    );
    let scope = crate::check::family::fixtures::scope_with(types, Vec::new());
    let models = [model];
    let location = generated_location();
    let ((refusal, no_union_row), graph, _) =
        lower_in_scope(&scope, &models, Default::default(), |lowering| {
            let refusal = lowering
                .model_union_payloads(&union_key, &handle, &handle, "M", &location)
                .expect_err("the malformed selected model union refuses");
            let no_union_row = lowering.graph.selected_model_unions().next().is_none();
            (refusal, no_union_row)
        });
    let CheckCause::InternalFault(fault) = *refusal.cause else {
        panic!(
            "a typed internal union-lowering fault, got {:?}",
            refusal.cause
        );
    };
    assert!(graph.selected_model_unions().next().is_none());
    (*fault, no_union_row)
}

/// FR-531-AC-49: both malformed union paths return their named typed fault and
/// leave no selected model-union row, so no case is silently dropped.
#[trace("TC-1331", "FR-531-AC-49")]
#[test]
fn malformed_selected_model_unions_refuse_without_emitting_a_union_row() {
    let missing = model_union_refusal(None, false);
    assert_eq!(missing.0, KeyFault::MissingUnionVariant(key("Phase")));
    assert_eq!(missing.0.invariant(), "union-case-variant-retained");
    assert!(missing.1, "a missing authored variant leaves no union row");

    let unsupported = model_union_refusal(Some(ValueTypeRef::Package(key("ClockSequence"))), true);
    assert_eq!(
        unsupported.0,
        KeyFault::UnsupportedUnionPayload(key("variant/Phase-On"))
    );
    assert_eq!(unsupported.0.invariant(), "union-payload-has-ir-form");
    assert!(unsupported.1, "an unsupported payload leaves no union row");
}

// ---------------------------------------------------------------------
// TC-417: model declaration, `Reference<T>` and `Population<T>[N]` nodes.
// ---------------------------------------------------------------------

/// TC-417 steps 1-2 (FR-094-AC-1, AC-2): `r`'s type node is a reference
/// type over `Order`'s model node and `s`'s is over `Invoice`'s; the
/// correspondence holds exactly those two model nodes and `Sub`'s, the
/// declaring node of FR-496 rows.
#[trace("FR-094-AC-1", "FR-094-AC-2", "FR-094-CON-2", "TC-417")]
#[test]
fn reference_types_key_over_their_model_nodes_and_record_the_correspondence() {
    let g = function(
        "g",
        &[("r", named("M::Order")), ("s", named("M::Invoice"))],
        builtin(BuiltinType::Boolean),
        Expression::boolean(true),
    );
    let acme = admitted("1.0.0");
    let checked = check(&acme, vec![g]);
    let graph = checked.semantic_graph();
    let r_type = parameter(graph, "r", 0).semantic_type().expect("typed");
    let s_type = parameter(graph, "s", 1).semantic_type().expect("typed");
    assert_ne!(r_type, s_type);
    let m1 = model_node_of(graph, "Order");
    let m3 = model_node_of(graph, "Invoice");
    let m1_preimage = preimage(graph.node(m1.clone()).unwrap());
    assert_eq!(
        m1_preimage["owner"],
        json!({"kind": "model", "identity": "acme/orders", "node": "ix://acme/orders/Order"})
    );
    assert!(
        m1_preimage["owner"].get("version").is_none(),
        "no version member"
    );
    assert!(m1_preimage["declaration"].is_null());
    let r = preimage(graph.node(r_type.clone()).unwrap());
    assert!(r["owner"].is_null());
    // The view renders a key as its display text, which JSON escapes.
    let escaped = serde_json::to_string(&key_text(&m1)).unwrap();
    assert!(
        serde_json::to_string(&r["body"])
            .unwrap()
            .contains(escaped.trim_matches('"')),
        "the reference type's body references Order's model node"
    );

    // FR-094-AC-2: exactly (Order, M1), (Invoice, M3) and (Sub, M5); M5 is
    // only the declaring node of `Sub`'s FR-496 rows.
    let m5 = model_node_of(graph, "Sub");
    let model_nodes: Vec<NodeKey> = graph
        .nodes()
        .filter(|node| matches!(node.node_tag(), NodeTag::Model | NodeTag::Relation))
        .map(SemanticNode::key)
        .collect();
    assert_eq!(model_nodes, {
        let mut expected = vec![m1.clone(), m3.clone(), m5.clone()];
        expected.sort();
        expected
    });
    assert_eq!(
        checked.checked().resolve_declaration(&m1),
        Some(&key("Order"))
    );
    assert_eq!(
        checked.checked().resolve_declaration(&m3),
        Some(&key("Invoice"))
    );
    assert_eq!(
        checked.checked().resolve_declaration(&m5),
        Some(&key("Sub"))
    );
    assert_eq!(checked.checked().resolve_declaration(&r_type), None);

    // FR-094-CON-2: every owned node without a source declaration is
    // model-owned and carries a `ModelOwner`.
    for node in graph.nodes().filter(|node| node.declaration().is_none()) {
        let owner = &preimage(node)["owner"];
        if !owner.is_null() {
            assert_eq!(owner["kind"], json!("model"), "{}", key_text(&node.key()));
        }
    }
}

/// FR-093 `Equality` row (FR-093-AC-3): `r = s` over two
/// `Reference<M::Order>` parameters is `filament.op.reference.eq`, with no
/// member, mode, law or leaf.
#[trace("FR-093-AC-3", "TC-415")]
#[test]
fn reference_equality_is_the_reference_eq_operation() {
    let acme = admitted("1.0.0");
    let checked = check(
        &acme,
        vec![function(
            "same",
            &[("r", named("M::Order")), ("s", named("M::Order"))],
            builtin(BuiltinType::Boolean),
            Expression::binary(BinaryOperator::Equal, name("r"), name("s")),
        )],
    );
    let equal = applications(checked.semantic_graph(), "filament.op.reference.eq");
    assert_eq!(equal.len(), 1);
    let equal = preimage(equal[0]);
    assert_eq!(equal["body"]["operator"], "binary");
    let operation = &equal["body"]["operation"];
    assert_eq!(operation["member"], Json::Null);
    assert_eq!(operation["mode"], Json::Null);
    assert_eq!(operation["laws"], json!([]));
    assert_eq!(operation["leaves"], json!([]));
    assert_eq!(equal["body"]["arguments"].as_array().map(Vec::len), Some(2));
}

/// TC-417 step 3 (FR-094-AC-1): the relationship `billedTo` keys to a
/// relation node.
#[trace("FR-094-AC-1", "TC-417")]
#[test]
fn a_relationship_keys_to_its_relation_node() {
    let acme = admitted("1.0.0");
    let (billed_to, graph) = lower(
        std::slice::from_ref(&acme.model),
        Default::default(),
        |lowering| lowering.model_node(&key("billedTo"), &generated_location()),
    );
    let node = graph
        .node(billed_to.expect("billedTo keys"))
        .expect("the relation node is in the graph");
    assert_eq!(node.node_tag(), NodeTag::Relation);
}

/// A selected relationship is a model graph root even when no checked value
/// or frame names it yet.
#[trace("FR-093-AC-27", "FR-094-AC-9", "TC-417")]
#[test]
fn selected_relationships_are_rooted_in_the_checked_graph() {
    let acme = admitted("1.0.0");
    let model = acme.model.clone().with_alias("M");
    let declaration = type_declaration("M");
    let (result, graph, occurrences) = lower_with_occurrences(
        std::slice::from_ref(&model),
        Default::default(),
        |lowering| {
            lowering.relationship_nodes(&BTreeMap::from([("M".to_owned(), declaration.clone())]))
        },
    );
    result.expect("the selected relationship keys");
    let relations: Vec<_> = graph
        .nodes()
        .filter(|node| node.node_tag() == NodeTag::Relation)
        .collect();
    assert_eq!(relations.len(), 1, "billedTo is one relation node");
    assert_eq!(relations[0].semantic_form(), "relationship");
    let generated: Vec<_> = occurrences
        .iter_role(OccurrenceRole::Generated, exact())
        .expect("within the fixture limits")
        .collect();
    assert_eq!(generated.len(), 1, "the unreferenced relation has one root");
    assert_eq!(generated[0].0, relations[0].key());
    assert_eq!(generated[0].2, &declaration);
}

/// FR-480-AC-10 (QSL-1578): a package selected under two aliases roots each
/// selected relationship once, at its first alias's declaration site.
#[trace("FR-480-AC-10", "FR-094-AC-9")]
#[test]
fn repeated_aliases_root_each_relationship_once_at_the_first_alias() {
    let acme = admitted("1.0.0");
    let models = [
        acme.model.clone().with_alias("M"),
        acme.model.clone().with_alias("N"),
    ];
    let first = type_declaration("M");
    let locations = BTreeMap::from([
        ("M".to_owned(), first.clone()),
        ("N".to_owned(), type_declaration("N")),
    ]);
    let (result, graph, occurrences) =
        lower_with_occurrences(&models, Default::default(), |lowering| {
            lowering.relationship_nodes(&locations)
        });
    result.expect("the selected relationship keys");
    let relations: Vec<_> = graph
        .nodes()
        .filter(|node| node.node_tag() == NodeTag::Relation)
        .collect();
    assert_eq!(relations.len(), 1, "billedTo is one relation node");
    let generated: Vec<_> = occurrences
        .iter_role(OccurrenceRole::Generated, exact())
        .expect("within the fixture limits")
        .collect();
    assert_eq!(
        generated.len(),
        1,
        "the relation has one root over both aliases"
    );
    assert_eq!(generated[0].0, relations[0].key());
    assert_eq!(generated[0].2, &first);
}

/// FR-093-AC-8: the checked `Attribute`, `AllInstances`, `Lookup` (both
/// absence modes) and `Dispatch` nodes lower to their rows' operation,
/// member, mode and arguments. A `Pre` node is checked only in a standalone
/// postcondition expression, which `check` does not lower into the package
/// graph.
#[trace("FR-094-AC-3", "FR-094-AC-4", "TC-417", "FR-093-AC-8", "TC-415")]
#[test]
fn population_reference_and_model_rows_lower_to_their_operations() {
    let acme = admitted("1.0.0");
    let parameters = [("p", population("M::Order", 3)), ("r", named("M::Order"))];
    let all_instances = Expression::all_instances(named("M::Order"), name("p"));
    let lookup = |absence| Expression::lookup(named("M::Order"), name("p"), name("r"), absence);
    let mut declarations = dispatch(&acme, "Order/size");
    declarations.functions.extend([
        function(
            "f1",
            &parameters,
            builtin(BuiltinType::Integer),
            Expression::size(all_instances, None),
        ),
        function(
            "f2",
            &parameters,
            named("M::Order"),
            lookup(filament_semantic_value::absence::AbsenceMode::Undefined),
        ),
        function(
            "f3",
            &parameters,
            builtin(BuiltinType::Boolean),
            Expression::present(lookup(filament_semantic_value::absence::AbsenceMode::Empty)),
        ),
        function(
            "f4",
            &parameters,
            builtin(BuiltinType::Int).with_bounds(vec!["0".to_owned(), "9".to_owned()]),
            Expression::field(Expression::deref(name("r")), "total".to_owned()),
        ),
        // A dispatched call checks only inside a clause (FR-151).
        FunctionDeclaration::clause(
            "f5",
            parameters
                .iter()
                .map(|(name, form)| ((*name).to_owned(), form.clone()))
                .collect(),
            builtin(BuiltinType::Boolean),
            None,
            Expression::binary(
                BinaryOperator::GreaterOrEqual,
                Expression::dispatch(name("r"), "size".to_owned(), Vec::new()),
                Expression::integer(0_i64),
            ),
            DeclaredClauseKind::Precondition,
        ),
        function(
            "f6",
            &[
                ("p", population("M::Order", 5)),
                ("q", population("M::Invoice", 3)),
            ],
            builtin(BuiltinType::Boolean),
            Expression::boolean(true),
        ),
    ]);
    let checked = check_declarations(declarations);
    let graph = checked.semantic_graph();
    let m1 = model_node_of(graph, "Order");

    // FR-094-AC-3: `p` is a population parameter at level 0 and `r` a
    // reference parameter at level 1.
    let p = parameter(graph, "p", 0);
    let r = parameter(graph, "r", 1);
    let population_type = graph
        .node(p.semantic_type().expect("typed"))
        .expect("the population type node");
    assert!(population_type.semantic_type().is_some());
    assert_ne!(p.semantic_type(), r.semantic_type());
    // A different bound or target gives a different population type node.
    let other_populations: BTreeSet<NodeKey> = graph
        .nodes()
        .filter(|node| node.semantic_form() == "parameter")
        .filter_map(|node| node.semantic_type())
        .collect();
    assert!(
        other_populations.len() >= 4,
        "[3], [5] and Invoice[3] differ"
    );

    let all = applications(graph, "filament.op.model.all_instances");
    assert_eq!(all.len(), 1);
    let lookups = applications(graph, "filament.op.model.lookup");
    assert_eq!(lookups.len(), 2, "one lookup node per absence mode");
    let modes: BTreeSet<String> = lookups
        .iter()
        .map(|node| preimage(node)["body"]["operation"]["mode"].to_string())
        .collect();
    assert_eq!(modes.len(), 2);
    assert!(
        modes
            .iter()
            .any(|mode| mode.contains("\"absence\"") && mode.contains("\"empty\"")),
        "a lookup with `absent empty` carries mode absence = empty: {modes:?}"
    );

    // FR-094-AC-4: the attribute and dispatch members name `Order`'s model
    // node.
    let deref = applications(graph, "filament.op.record.project");
    assert_eq!(deref.len(), 1);
    assert_eq!(member_declaration(deref[0]), json!(key_text(&m1)));
    let dispatch_call = applications(graph, "filament.op.model.dispatch_call");
    assert_eq!(dispatch_call.len(), 1);
    assert_eq!(member_declaration(dispatch_call[0]), json!(key_text(&m1)));
}

/// TC-417 step 6 (FR-094-AC-4): over `s: Reference<M::Sub>`, the attribute
/// and dispatch members name `Sub`'s model node, not `Order`'s, though
/// `Order` declares `total`.
#[trace("FR-094-AC-4", "TC-417")]
#[test]
fn model_members_name_the_static_object_type() {
    let acme = admitted("1.0.0");
    let mut declarations = dispatch(&acme, "Sub/size");
    declarations.functions.extend([
        function(
            "total_of",
            &[("s", named("M::Sub"))],
            builtin(BuiltinType::Int).with_bounds(vec!["0".to_owned(), "9".to_owned()]),
            Expression::field(Expression::deref(name("s")), "total".to_owned()),
        ),
        FunctionDeclaration::clause(
            "sized",
            vec![("s".to_owned(), named("M::Sub"))],
            builtin(BuiltinType::Boolean),
            None,
            Expression::binary(
                BinaryOperator::GreaterOrEqual,
                Expression::dispatch(name("s"), "size".to_owned(), Vec::new()),
                Expression::integer(0_i64),
            ),
            DeclaredClauseKind::Precondition,
        ),
    ]);
    let checked = check_declarations(declarations);
    let graph = checked.semantic_graph();
    assert!(parameter(graph, "s", 0).semantic_type().is_some());
    let m5 = model_node_of(graph, "Sub");
    assert_ne!(m5, model_node_of(graph, "Order"));
    let m5 = json!(key_text(&m5));
    let project = applications(graph, "filament.op.record.project");
    let call = applications(graph, "filament.op.model.dispatch_call");
    assert_eq!(project.len(), 1);
    assert_eq!(call.len(), 1);
    assert_eq!(member_declaration(project[0]), m5);
    assert_eq!(member_declaration(call[0]), m5);
}

/// TC-417 step 7 (FR-094-AC-7): an unmapped `EffectiveId`, an unadmitted
/// package, an empty node and a record kind no checked node names each
/// refuse as an internal fault naming the value, with no key.
#[trace("FR-094-AC-7", "TC-417")]
#[test]
fn unmappable_model_inputs_are_internal_faults() {
    let acme = admitted("1.0.0");
    let models = std::slice::from_ref(&acme.model);
    let location = generated_location();
    let unknown =
        crate::check::test_exact::effective_id(None, "acme/unknown", "ix://acme/unknown/Missing");
    let other = DeclarationKey {
        package: "acme/other".to_owned(),
        node: "ix://acme/other/Order".to_owned(),
    };
    let empty = DeclarationKey {
        package: PACKAGE.to_owned(),
        node: String::new(),
    };
    let ((by_id, by_package, by_node, by_kind), graph) =
        lower(models, Default::default(), |lowering| {
            (
                lowering.reference_type(unknown.clone(), &location),
                lowering.model_node(&other, &location),
                lowering.model_node(&empty, &location),
                lowering.model_node(&key("Order/total"), &location),
            )
        });
    let fault = |result: Result<NodeKey, SemanticCheckRefusal>| match result {
        Err(SemanticCheckRefusal { cause, .. }) => match *cause {
            CheckCause::InternalFault(fault) => *fault,
            cause => panic!("expected an internal fault cause, got {cause:?}"),
        },
        other => panic!("expected an internal fault, got {other:?}"),
    };
    assert_eq!(fault(by_id), KeyFault::UnknownEffectiveId(unknown.clone()));
    assert_eq!(fault(by_package), KeyFault::UnadmittedPackage(other));
    assert_eq!(fault(by_node), KeyFault::EmptyNode(empty));
    assert_eq!(
        fault(by_kind),
        KeyFault::UnnamedRecordKind(key("Order/total"))
    );
    assert_eq!(graph.nodes().count(), 0, "no node was keyed");
    let refusal =
        CheckCause::InternalFault(Box::new(KeyFault::UnknownEffectiveId(unknown.clone())));
    assert_eq!(
        refusal.code(),
        fsl_foundation::diagnostic::Code::RuntimeInvariant
    );
    assert_eq!(refusal.cause(), Some("established-invariant-broken"));
}

/// TC-796 step 4 (FR-303-AC-4), at the S3 lowering: when lowering keys a
/// model declaration `d2` to node `n` while the correspondence already
/// holds `(n, d1)`, keying refuses `runtime_invariant`/
/// `established-invariant-broken` in category internal failure, naming
/// `n`, `d1` and `d2`; `n` still resolves to `d1`. The first entry is
/// seeded straight into the lowering's correspondence: no admitted input
/// keys two declarations to one node.
#[trace("TC-796", "FR-303-AC-4")]
#[test]
fn keying_a_second_declaration_onto_a_recorded_node_refuses() {
    let acme = admitted("1.0.0");
    let models = std::slice::from_ref(&acme.model);
    let location = generated_location();
    let (d1, d2) = (key("Invoice"), key("Order"));
    let scope = model_scope("M", &acme.view);
    let (n, _, _) = lower_in_scope(&scope, models, Default::default(), |lowering| {
        lowering.model_node(&d2, &location)
    });
    let n = n.expect("`Order` keys");
    let ((keyed, resolved), _, _) =
        lower_in_scope(&scope, models, Default::default(), |lowering| {
            assert_eq!(
                filament_checked::construct::record_correspondence(
                    &mut lowering.correspondence,
                    n.clone(),
                    d1.clone()
                ),
                Ok(())
            );
            let keyed = lowering.model_node(&d2, &location);
            (keyed, lowering.correspondence.resolve(&n).cloned())
        });
    let Err(SemanticCheckRefusal { ref cause, .. }) = keyed else {
        panic!("expected an internal fault, got {keyed:?}");
    };
    let CheckCause::InternalFault(fault) = cause.as_ref() else {
        panic!("expected an internal fault, got {keyed:?}");
    };
    assert_eq!(
        fault.as_ref(),
        &KeyFault::CorrespondenceConflict(Box::new(
            filament_checked::model::correspondence::CorrespondenceConflict::NodeRebound {
                node: n,
                recorded: d1.clone(),
                offered: d2,
            }
        ))
    );
    let cause = CheckCause::InternalFault(fault.clone());
    assert_eq!(
        cause.code(),
        fsl_foundation::diagnostic::Code::RuntimeInvariant
    );
    assert_eq!(cause.cause(), Some("established-invariant-broken"));
    assert_eq!(
        fsl_foundation::diagnostic::category_of(
            &filament_semantic_value::catalog::CatalogCode::new(
                cause.code().as_str(),
                "established-invariant-broken",
            )
        ),
        Some(filament_semantic_value::catalog::Category::InternalFailure)
    );
    assert_eq!(resolved, Some(d1));
}

/// TC-417 step 8, TC-418 step 6, TC-419 step 4 (FR-094-CON-1): the
/// record-kind, clause-kind and unit-domain matches have no `_` arm.
#[trace("FR-094-CON-1", "TC-417", "TC-418", "TC-419")]
#[test]
fn the_model_matches_have_no_catch_all_arm() {
    let source = include_str!("../model.rs");
    let key_source = include_str!("../../../../../fsl-semantics-model/src/model/key.rs");
    fn body_of<'a>(source: &'a str, signature: &str) -> &'a str {
        let start = source.find(signature).expect("the function exists");
        let end = source[start..]
            .find("\n}\n")
            .or_else(|| source[start..].find("\n    }\n"))
            .map(|offset| start + offset)
            .expect("the function ends");
        &source[start..end]
    }
    for (source, signature) in [
        (key_source, "fn record_form("),
        (source, "fn clause_spelling("),
        (source, "fn quantity_type("),
    ] {
        assert!(
            !body_of(source, signature).contains("_ =>"),
            "{signature} has a catch-all arm"
        );
    }
}

// ---------------------------------------------------------------------
// TC-418: clause functions.
// ---------------------------------------------------------------------

/// FR-094-AC-16: all declared clause kinds lower to their exact wire text.
#[trace("FR-094-AC-16")]
#[test]
fn declared_clause_kind_spellings_are_closed_and_exact() {
    assert_eq!(
        super::clause_spelling(DeclaredClauseKind::Invariant),
        "invariant"
    );
    assert_eq!(
        super::clause_spelling(DeclaredClauseKind::Precondition),
        "precondition"
    );
    assert_eq!(super::clause_spelling(DeclaredClauseKind::Body), "body");
    assert_eq!(super::clause_spelling(DeclaredClauseKind::Reward), "reward");
}

/// FR-094: a check selects one package for each domain package identity. A
/// selection is the identity alone (FR-321), so two aliases that admit the
/// same `acme/orders` package share one selection and check, while a
/// different package admitted under that identity refuses as a broken
/// invariant instead of resolving declarations against whichever admitted
/// view comes first.
#[trace("FR-094-AC-5", "TC-418")]
#[test]
fn two_admitted_versions_of_one_model_identity_refuse() {
    let first = admitted("1.0.0");
    let mut aliased = dispatch(&first, "Order/size");
    aliased.models.push(admitted("1.0.0").model.clone());
    aliased
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("two aliases of one package share its selection");

    let mut extended = acme();
    extended.records.push(object("Extra", &[]));
    let second = admitted_package("2.0.0", extended);
    let mut declarations = dispatch(&first, "Order/size");
    declarations.models.push(second.model.clone());
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("two packages of one identity refuse");
    assert!(
        matches!(
            refusals[0].cause.as_ref(),
            CheckCause::InternalFault(fault)
                if **fault == KeyFault::DuplicateModelSelection("acme/orders".to_owned())
        ),
        "{refusals:?}"
    );
}

/// The clause function `graph` keys for `member`'s `clause`, by owner node
/// and `clause` binding.
fn clause_function<'g>(
    graph: &'g SemanticGraph,
    member: &str,
    clause: &str,
) -> Vec<&'g SemanticNode> {
    graph
        .nodes()
        .filter(|node| {
            let preimage = preimage(node);
            node.node_tag() == NodeTag::Function
                && preimage["owner"]["node"] == json!(format!("ix://acme/orders/{member}"))
                && preimage["body"]["members"]
                    .as_array()
                    .and_then(|members| members.last())
                    .is_some_and(|last| {
                        last["name"] == "clause" && last["value"]["value"] == clause
                    })
        })
        .collect()
}

/// TC-418 steps 1, 3 and 5 (FR-094-AC-5): `Order.size`'s precondition and
/// body are clause functions owned by the operation member's model node, and
/// renaming the synthesized labels leaves every key unchanged.
#[trace("FR-094-AC-5", "FR-094-CON-2", "TC-418")]
#[test]
fn clause_functions_key_under_their_operation_members_model_owner() {
    let acme = admitted("1.0.0");
    let size = check_declarations(dispatch(&acme, "Order/size"));
    let graph = size.semantic_graph();
    let precondition = clause_function(graph, "Order/size", "precondition");
    let body = clause_function(graph, "Order/size", "body");
    assert_eq!(precondition.len(), 1);
    assert_eq!(body.len(), 1);
    assert_ne!(precondition[0].key(), body[0].key());
    let c1 = preimage(precondition[0]);
    assert_eq!(
        c1["owner"],
        json!({"kind": "model", "identity": "acme/orders", "node": "ix://acme/orders/Order/size"})
    );
    assert!(c1["declaration"].is_null());

    let count = check_declarations(dispatch(&acme, "Order/count"));
    assert_eq!(
        clause_function(count.semantic_graph(), "Order/count", "precondition").len(),
        1
    );

    let mut relabelled = dispatch(&acme, "Order/size");
    for (index, function) in relabelled.functions.iter_mut().enumerate() {
        function.name = format!("renamed_{index}");
    }
    let relabelled = check_declarations(relabelled);
    let keys = |graph: &SemanticGraph| graph.nodes().map(SemanticNode::key).collect::<Vec<_>>();
    assert_eq!(keys(relabelled.semantic_graph()), keys(graph));
}

/// TC-418 step 4 (FR-094-AC-5): `Sub.size`'s authored and effective
/// preconditions are one node each in both dispatch operations, under its own
/// owner; `Order.size`'s authored precondition stays one node.
#[trace("FR-094-AC-5", "TC-418")]
#[test]
fn a_redefining_candidates_clauses_key_once_under_its_own_owner() {
    let acme = admitted("1.0.0");
    for root in ["Order/size", "Sub/size"] {
        let checked = check_declarations(dispatch(&acme, root));
        let graph = checked.semantic_graph();
        let sub = clause_function(graph, "Sub/size", "precondition");
        assert_eq!(sub.len(), 2, "the authored and the effective precondition");
        assert_ne!(sub[0].key(), sub[1].key());
        for node in &sub {
            assert_eq!(
                preimage(node)["owner"]["node"],
                json!("ix://acme/orders/Sub/size")
            );
        }
        if root == "Order/size" {
            assert_eq!(
                clause_function(graph, "Order/size", "precondition").len(),
                1
            );
        }
    }
}

// ---------------------------------------------------------------------
// TC-419: quantity type nodes.
// ---------------------------------------------------------------------

mod quantities {
    use super::*;
    mod bounded;
    use crate::value::nominal_payload::NominalPayload;
    use crate::value::semantic_node::{NodeOwner, OwnerSelection, OwnerSubject};
    use crate::value::unit::{admit_unit_graph, DimensionPreimage, UnitPreimage};
    use filament_semantic_value::quantity::UnitTable;

    fn owner() -> NodeOwner {
        NodeOwner::Source(OwnerSubject::new("agent-ix", "example-model", "fixture"))
    }

    fn dimension(name: &str) -> DimensionPreimage {
        DimensionPreimage::new(
            owner(),
            vec!["Example".to_owned(), name.to_owned()],
            Vec::new(),
            bounds(),
            storage(),
        )
        .expect("a base dimension")
    }

    fn unit(name: &str, dimension: &str) -> UnitPreimage {
        UnitPreimage::new(
            owner(),
            vec!["Example".to_owned(), name.to_owned()],
            node_key(dimension),
            None,
            (
                &exact()
                    .of_integer(&Integer::from(1_i64))
                    .expect("within the fixture limits"),
                &exact()
                    .of_integer(&Integer::from(0_i64))
                    .expect("within the fixture limits"),
            ),
            bounds(),
            storage(),
        )
        .expect("a root unit")
    }

    // Four nominal nodes, by name; each is admitted under its structural key.
    const LENGTH: &str = "dimension-length";
    const TIME: &str = "dimension-time";
    const METRE: &str = "unit-metre";
    const SECOND: &str = "unit-second";

    fn node_key(name: &str) -> NodeKey {
        match name {
            LENGTH => dimension("Length").key(bounds(), storage()),
            TIME => dimension("Time").key(bounds(), storage()),
            METRE => unit("metre", LENGTH).key(bounds(), storage()),
            SECOND => unit("second", TIME).key(bounds(), storage()),
            other => panic!("unknown nominal node {other}"),
        }
        .expect("a nominal preimage keys")
    }

    /// The `dimension-length`, `dimension-time`, `unit-metre` and
    /// `unit-second` nodes, admitted under the keys their preimages give.
    fn units() -> UnitTable {
        UnitTable::declared(&unit_graph(), bounds(), storage()).expect("within the fixture limits")
    }

    /// The admitted graph [`units`] reads.
    fn unit_graph() -> filament_semantic_value::unit::UnitGraph {
        admit_unit_graph(
            [
                (dimension("Length"), node_key(LENGTH)),
                (dimension("Time"), node_key(TIME)),
            ],
            [
                (unit("metre", LENGTH), node_key(METRE)),
                (unit("second", TIME), node_key(SECOND)),
            ],
            &OwnerSelection::new([owner()]),
            bounds(),
            storage(),
        )
        .expect("the unit nodes admit")
    }

    /// Synthetic normalized-contract provenance: public model intake refuses a
    /// unit payload (FR-056-AC-25). This fixture covers the defensive Variant
    /// record arm through production normalization and lowering, without
    /// claiming that intake admits that source form.
    #[trace("FR-094-AC-15", "TC-419")]
    #[test]
    fn a_normalized_variant_payload_alone_roots_its_unit() {
        use crate::model::domain_package::{EnumRecord, VariantRecord};

        let mut package = acme();
        package.records.extend([
            DomainPackageRecord::Enum(EnumRecord {
                key: key("UnusedChoice"),
                name: "UnusedChoice".to_owned(),
                members: vec!["Measured".to_owned()],
            }),
            DomainPackageRecord::Variant(VariantRecord {
                key: key("variant/UnusedChoice-Measured"),
                owner: key("UnusedChoice"),
                case: "Measured".to_owned(),
                payload_type: Some(ValueTypeRef::Unit("metre".to_owned())),
                position: 0,
            }),
        ]);
        assert_normalized_model_unit_root(package);
    }

    /// Synthetic normalized-contract provenance: public Map intake currently
    /// refuses in its original-provenance pass. Exercise its collector arm
    /// through real normalization without claiming public Map admission.
    #[trace("FR-094-AC-15", "TC-419")]
    #[test]
    fn a_normalized_map_value_alone_roots_its_unit() {
        use crate::model::domain_package::MapTypeRecord;

        let mut package = acme();
        package
            .records
            .push(DomainPackageRecord::MapType(MapTypeRecord {
                key: key("UnusedMap"),
                keys: ValueTypeRef::Native(crate::model::domain_package::NativeValueType::String),
                values: ValueTypeRef::Unit("metre".to_owned()),
                lower: 0,
                upper: None,
            }));
        assert_normalized_model_unit_root(package);
    }

    fn assert_normalized_model_unit_root(package: DomainPackage) {
        let admitted = admitted_package("1.0.0", package);
        let (_, graph) = lower(&[admitted.model], units(), |lowering| {
            lowering
                .model_type_unit_nodes(&BTreeMap::from([(
                    "metre".to_owned(),
                    UnitId::Declared(node_key(METRE)),
                )]))
                .expect("the normalized record's unit root lowers");
        });
        let unit = graph
            .node(node_key(METRE))
            .expect("the model record roots metre");
        let dimension = graph.node(node_key(LENGTH)).expect("its dimension closure");
        assert_eq!(unit.semantic_form(), "unit");
        assert_eq!(dimension.semantic_form(), "dimension");
        assert_eq!(unit.semantic_type(), Some(dimension.key()));
        let NominalPayload::Unit(payload) = unit.nominal_payload().expect("nominal unit facts")
        else {
            panic!("a unit retains its nominal payload");
        };
        assert_eq!(payload.dimension(), &dimension.key());
        assert_eq!(payload.target(), None);
        assert_eq!(
            unit.owner(),
            Some(&crate::check::node_key::Owner::Source(
                crate::check::SourceOwner::from(&fixture_source())
            ))
        );
        assert_eq!(
            graph
                .nodes()
                .map(SemanticNode::key)
                .collect::<BTreeSet<_>>(),
            BTreeSet::from([node_key(METRE), node_key(LENGTH)]),
            "only the unit and its complete nominal closure are emitted"
        );
        assert!(
            graph.node(node_key(SECOND)).is_none(),
            "the unused unit stays absent"
        );
        assert!(
            graph.node(node_key(TIME)).is_none(),
            "its dimension stays absent"
        );
    }

    fn quantity(hex: &str) -> ValueType {
        ValueType::Quantity(UnitId::Declared(node_key(hex)))
    }

    /// TC-419 steps 1-2 (FR-094-AC-6): a declared unit's quantity is typed
    /// by the unit's nominal node, with no `compound_unit` node; the result
    /// type of `a * a`, formed while `check` types the body, is one
    /// compound unit node.
    ///
    /// `a / t`, `a / a` and `a * a / a` do not check as a function body:
    /// no guard proves a quantity divisor nonzero (`facts`'s
    /// `NodeKind::Quantity(Divide)` refuses `unproved-nonzero`), so their
    /// result types are keyed from the units `result_unit` forms for them,
    /// the same forming `check` does while typing.
    #[trace("FR-094-AC-6", "TC-419")]
    #[test]
    fn quantity_types_key_to_the_unit_node_or_a_compound_unit_node() {
        let package = |body: Expression| PackageDeclarations {
            types: TypeEnvironment::default().with_units(units()),
            aliases: vec![
                ("Length".to_owned(), quantity(METRE)),
                ("Time".to_owned(), quantity(SECOND)),
            ],
            functions: vec![function(
                "q",
                &[("a", named("Length")), ("t", named("Time"))],
                builtin(BuiltinType::Boolean),
                body,
            )],
            ..PackageDeclarations::new(
                fixture_source(),
                "fixture",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        };
        let plain = check_declarations(package(Expression::boolean(true)));
        let graph = plain.semantic_graph();
        assert_eq!(
            parameter(graph, "a", 0).semantic_type(),
            Some(node_key(METRE))
        );
        assert!(graph
            .nodes()
            .all(|node| node.semantic_form() != "compound_unit"));
        // The type node is the unit's nominal node, typed by its dimension's
        // nominal node, which the graph holds too.
        let metre = graph.node(node_key(METRE)).expect("the metre unit node");
        assert_eq!(
            (metre.node_tag(), metre.semantic_form()),
            (NodeTag::ScalarType, "unit")
        );
        assert!(
            matches!(metre.nominal_payload(), Some(NominalPayload::Unit(unit)) if unit.target().is_none())
        );
        assert_eq!(metre.semantic_type(), Some(node_key(LENGTH)));
        let length = graph
            .node(node_key(LENGTH))
            .expect("the Length dimension node");
        assert_eq!(length.semantic_form(), "dimension");
        assert!(matches!(
            length.nominal_payload(),
            Some(NominalPayload::Dimension(dimension)) if dimension.is_base()
        ));
        assert!(graph.node(node_key(SECOND)).is_some() && graph.node(node_key(TIME)).is_some());

        let square = Expression::binary(BinaryOperator::Multiply, name("a"), name("a"));
        let squared = check_declarations(package(Expression::binary(
            BinaryOperator::Equal,
            square.clone(),
            square,
        )));
        let graph = squared.semantic_graph();
        let product = applications(graph, "filament.op.quantity.mul");
        assert_eq!(product.len(), 1);
        let u1 = product[0].semantic_type().expect("a typed product");
        assert_eq!(
            graph.node(u1.clone()).unwrap().semantic_form(),
            "compound_unit"
        );
        assert_ne!(u1, node_key(METRE));

        use filament_semantic_value::quantity::{result_unit, UnitOperation};
        let table = units();
        let unit = |hex: &str| {
            table
                .get(UnitId::Declared(node_key(hex)))
                .expect("an admitted unit")
                .checked_copy(bounds(), storage())
                .expect("within the fixture limits")
        };
        let (metre, second) = (unit(METRE), unit(SECOND));
        let form = |operation, left: &QuantityUnit, right: &QuantityUnit| {
            result_unit(operation, left, right, bounds(), storage())
                .expect("within the fixture limits")
                .expect("the unit forms")
        };
        let per_second = form(UnitOperation::Divide, &metre, &second);
        let ratio = form(UnitOperation::Divide, &metre, &metre);
        let square = form(UnitOperation::Multiply, &metre, &metre);
        let back = form(UnitOperation::Divide, &square, &metre);
        let inverse = form(UnitOperation::Divide, &ratio, &metre);
        let mut formed = table
            .checked_copy(bounds(), storage())
            .expect("within the fixture limits");
        for unit in [&per_second, &ratio, &back, &square, &inverse] {
            formed
                .insert(
                    unit.checked_copy(bounds(), storage())
                        .expect("within the fixture limits"),
                    bounds(),
                    storage(),
                )
                .expect("within the fixture limits")
                .expect("a compound unit has an id");
        }
        let (keys, graph) = lower(&[], formed, |lowering| {
            [&per_second, &ratio, &back, &square, &inverse].map(|unit| {
                lowering
                    .type_node(
                        &ValueType::Quantity(
                            unit.id(exact().canonical_limits(), bounds(), storage())
                                .expect("within the fixture limits")
                                .expect("a compound unit has an id"),
                        ),
                        &generated_location(),
                    )
                    .expect("a held compound unit keys")
            })
        });
        assert_eq!(keys.iter().collect::<BTreeSet<_>>().len(), 5);
        // metre^2 and metre^-1 differ by exponent operand, not only ordinal.
        assert_ne!(keys[3], keys[4]);
        let u2 = preimage(graph.node(keys[0].clone()).unwrap());
        assert_eq!(
            u2["body"]["members"][0]["members"][0]["value"]["target"]["digest"],
            json!(key_text(&node_key(METRE)))
        );
        assert_ne!(keys[2], node_key(METRE));
    }

    /// FR-093-AC-60 (TC-483): a derived dimension with no terms lowers to a
    /// `dimension` node whose payload is derived, beside a base dimension
    /// whose payload is base, and a derived dimension with a term stays
    /// derived.
    #[trace("FR-092-AC-25", "FR-093-AC-60", "TC-483")]
    #[test]
    fn an_empty_derived_dimension_lowers_to_a_derived_dimension_node() {
        let derived = |terms: Vec<(NodeKey, Integer)>| {
            DimensionPreimage::new_derived(
                owner(),
                vec!["Example".to_owned(), "Derived".to_owned()],
                terms,
                bounds(),
                storage(),
            )
            .expect("a derived dimension")
        };
        let empty = derived(Vec::new());
        let empty_key = empty.key(bounds(), storage()).expect("the dimension keys");
        let squared = DimensionPreimage::new_derived(
            owner(),
            vec!["Example".to_owned(), "Squared".to_owned()],
            vec![(node_key(LENGTH), Integer::from(2_i64))],
            bounds(),
            storage(),
        )
        .expect("a derived dimension");
        let squared_key = squared
            .key(bounds(), storage())
            .expect("the dimension keys");
        let unit_of = |name: &str, dimension: &DimensionPreimage| {
            let preimage = UnitPreimage::new(
                owner(),
                vec!["Example".to_owned(), name.to_owned()],
                dimension
                    .key(bounds(), storage())
                    .expect("the dimension keys"),
                None,
                (
                    &exact()
                        .of_integer(&Integer::from(1_i64))
                        .expect("within the fixture limits"),
                    &exact()
                        .of_integer(&Integer::from(0_i64))
                        .expect("within the fixture limits"),
                ),
                bounds(),
                storage(),
            )
            .expect("a root unit");
            let key = preimage.key(bounds(), storage()).expect("the unit keys");
            (preimage, key)
        };
        let (one, one_key) = unit_of("one", &empty);
        let (area, area_key) = unit_of("area", &squared);
        let graph = admit_unit_graph(
            [
                (dimension("Length"), node_key(LENGTH)),
                (empty, empty_key.clone()),
                (squared, squared_key.clone()),
            ],
            [
                (unit("metre", LENGTH), node_key(METRE)),
                (one, one_key.clone()),
                (area, area_key.clone()),
            ],
            &OwnerSelection::new([owner()]),
            bounds(),
            storage(),
        )
        .expect("the unit nodes admit");
        let checked = check_declarations(PackageDeclarations {
            types: TypeEnvironment::default().with_units(
                UnitTable::declared(&graph, bounds(), storage())
                    .expect("within the fixture limits"),
            ),
            aliases: vec![
                ("Length".to_owned(), quantity(METRE)),
                (
                    "One".to_owned(),
                    ValueType::Quantity(UnitId::Declared(one_key)),
                ),
                (
                    "Area".to_owned(),
                    ValueType::Quantity(UnitId::Declared(area_key)),
                ),
            ],
            functions: vec![function(
                "q",
                &[
                    ("a", named("Length")),
                    ("b", named("One")),
                    ("c", named("Area")),
                ],
                builtin(BuiltinType::Boolean),
                Expression::boolean(true),
            )],
            ..PackageDeclarations::new(
                fixture_source(),
                "fixture",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        });
        let lowered = checked.semantic_graph();
        let payload = |key: &NodeKey| match lowered
            .node(key.clone())
            .expect("the dimension node is lowered")
            .nominal_payload()
        {
            Some(NominalPayload::Dimension(dimension)) => {
                (dimension.is_base(), dimension.terms().len())
            }
            other => panic!("a dimension payload, not {other:?}"),
        };
        assert_eq!(payload(&node_key(LENGTH)), (true, 0));
        assert_eq!(payload(&empty_key), (false, 0));
        assert_eq!(payload(&squared_key), (false, 1));
    }

    /// FR-093-AC-58 (TC-1336; FSpec TC-187 QP-01): `a ^ 2` lowers to one
    /// binary `filament.op.quantity.pow` node over `[ref(a), ref(N)]`, `N` the
    /// `Integer` literal `2`, typed by the one compound-unit node `a * a` is
    /// typed by, with no law, mode, member or leaves.
    #[trace("FR-093-AC-58", "TC-1336", "FSpec-TC-187")]
    #[test]
    fn an_integer_power_lowers_to_one_binary_pow_node_typed_like_the_product() {
        let checked = check_declarations(PackageDeclarations {
            types: TypeEnvironment::default().with_units(units()),
            aliases: vec![("Length".to_owned(), quantity(METRE))],
            functions: vec![function(
                "q",
                &[("a", named("Length"))],
                builtin(BuiltinType::Boolean),
                Expression::binary(
                    BinaryOperator::Equal,
                    Expression::power(
                        name("a"),
                        fsl_forms::IntegerLiteral::parse("2").expect("a literal"),
                    ),
                    Expression::binary(BinaryOperator::Multiply, name("a"), name("a")),
                ),
            )],
            ..PackageDeclarations::new(
                fixture_source(),
                "fixture",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        });
        let graph = checked.semantic_graph();
        let power = applications(graph, "filament.op.quantity.pow");
        assert_eq!(power.len(), 1);
        let product = applications(graph, "filament.op.quantity.mul");
        assert_eq!(product.len(), 1);
        assert_eq!(power[0].semantic_type(), product[0].semantic_type());
        assert_eq!(
            graph
                .node(power[0].semantic_type().expect("a typed power"))
                .expect("the result unit node")
                .semantic_form(),
            "compound_unit"
        );
        let body = preimage(power[0]);
        assert_eq!(body["body"]["operator"], "binary");
        let operation = &body["body"]["operation"];
        assert_eq!(operation["member"], Json::Null);
        assert_eq!(operation["mode"], Json::Null);
        assert_eq!(operation["laws"], json!([]));
        assert_eq!(operation["leaves"], json!([]));
        let arguments = body["body"]["arguments"].as_array().expect("arguments");
        assert_eq!(arguments.len(), 2, "{body}");
        // `[ref(a), ref(N)]`: the parameter, then the `Integer` literal `2`.
        let digest = |argument: &Json| argument["target"]["digest"].to_string();
        assert!(digest(&arguments[0]).contains("parameter"), "{body}");
        let exponent = digest(&arguments[1]);
        assert!(
            exponent.contains("\\\"literal\\\"") && exponent.contains("\\\"2\\\""),
            "{exponent}"
        );
    }

    /// FR-093 `ConvertScalar` quantity row (FR-093-AC-3): converting a
    /// metre quantity to kilometres is `filament.op.quantity.convert`, with
    /// member `type_argument` of the kilometre unit's node and mode
    /// `rounding` = `exact`.
    #[trace("FR-093-AC-3", "TC-415")]
    #[test]
    fn a_quantity_conversion_is_exact() {
        let kilometre = UnitPreimage::new(
            owner(),
            vec!["Example".to_owned(), "kilometre".to_owned()],
            node_key(LENGTH),
            Some(node_key(METRE)),
            (
                &exact()
                    .of_integer(&Integer::from(1000_i64))
                    .expect("within the fixture limits"),
                &exact()
                    .of_integer(&Integer::from(0_i64))
                    .expect("within the fixture limits"),
            ),
            bounds(),
            storage(),
        )
        .expect("a derived unit");
        let km = kilometre.key(bounds(), storage()).expect("the unit keys");
        let graph = admit_unit_graph(
            [
                (dimension("Length"), node_key(LENGTH)),
                (dimension("Time"), node_key(TIME)),
            ],
            [
                (unit("metre", LENGTH), node_key(METRE)),
                (unit("second", TIME), node_key(SECOND)),
                (kilometre, km.clone()),
            ],
            &OwnerSelection::new([owner()]),
            bounds(),
            storage(),
        )
        .expect("metre, second and kilometre admit");
        let km_type = ValueType::Quantity(UnitId::Declared(km.clone()));
        let checked = check_declarations(PackageDeclarations {
            types: TypeEnvironment::default().with_units(
                UnitTable::declared(&graph, bounds(), storage())
                    .expect("within the fixture limits"),
            ),
            aliases: vec![
                ("Length".to_owned(), quantity(METRE)),
                ("Km".to_owned(), km_type),
            ],
            functions: vec![function(
                "to_km",
                &[("a", named("Length"))],
                named("Km"),
                Expression::convert(named("Km"), name("a")),
            )],
            ..PackageDeclarations::new(
                fixture_source(),
                "fixture",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        });
        let convert = applications(checked.semantic_graph(), "filament.op.quantity.convert");
        assert_eq!(convert.len(), 1);
        let convert = preimage(convert[0]);
        assert_eq!(convert["body"]["operator"], "convert");
        let operation = &convert["body"]["operation"];
        assert_eq!(
            operation["member"],
            json!({"kind": "type_argument", "declaration": node_ref(&crate::check::node_key::NodeRef::Admitted(km.clone()))})
        );
        assert_eq!(
            operation["mode"],
            json!({"kind": "rounding", "value": "exact"})
        );
        assert_eq!(operation["laws"], json!([]));
        assert_eq!(operation["leaves"], json!([]));
    }

    /// FR-497-AC-3 (TC-1287): the conversion operation carries the target
    /// carrier's rounding mode and names the carried type as its result.
    #[trace("FR-497-AC-3", "TC-1287")]
    #[test]
    fn a_carried_quantity_conversion_uses_the_target_rounding_mode() {
        use filament_exact::{CarriedQuantityType, QuantityCarrier, RoundingMode};

        let carried = crate::check::test_exact::carried_quantity_of(CarriedQuantityType::new(
            UnitId::Declared(node_key(METRE)),
            QuantityCarrier::Integer {
                domain: exact()
                    .interval(Integer::from(-2_i64), Integer::from(2_i64))
                    .expect("ordered bounds"),
                rounding: RoundingMode::NearestEven,
            },
        ));
        let checked = check_declarations(PackageDeclarations {
            types: TypeEnvironment::default().with_units(units()),
            aliases: vec![
                ("Length".to_owned(), quantity(METRE)),
                ("CarriedLength".to_owned(), copied(&carried)),
            ],
            functions: vec![function(
                "to_carried",
                &[("a", named("Length"))],
                named("CarriedLength"),
                Expression::convert(named("CarriedLength"), name("a")),
            )],
            ..PackageDeclarations::new(
                fixture_source(),
                "fixture",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        });
        let convert = applications(checked.semantic_graph(), "filament.op.quantity.convert");
        assert_eq!(convert.len(), 1);
        let convert = preimage(convert[0]);
        let operation = &convert["body"]["operation"];
        assert_eq!(
            operation["mode"],
            json!({"kind": "rounding", "value": "nearest-even"})
        );
        let target = operation["member"]["declaration"]["digest"]
            .as_str()
            .expect("a type-argument target key");
        let target_node = checked
            .semantic_graph()
            .nodes()
            .find(|node| key_text(&node.key()) == target)
            .expect("the target carried type node");
        assert_eq!(target_node.semantic_form(), "carried_quantity");
    }

    /// FR-497-AC-3 (TC-1287, `CQ-W09`/`CQ-W10`): a conversion into an exact
    /// `Decimal[..]` carrier lowers to one `quantity.convert` whose
    /// `result_type` is the carried node and whose mode is `exact`; the same
    /// conversion into a `nearest-even` carrier carries `nearest-even`. Each
    /// conversion's mode is its result node's `rounding` binding.
    #[trace("FR-497-AC-3", "TC-1287")]
    #[test]
    fn a_decimal_carried_conversion_carries_its_result_node_rounding() {
        use filament_exact::{CarriedQuantityType, DecimalType, QuantityCarrier, RoundingMode};

        let carried = |rounding| {
            crate::check::test_exact::carried_quantity_of(CarriedQuantityType::new(
                UnitId::Declared(node_key(METRE)),
                QuantityCarrier::Decimal(
                    DecimalType::from_bounds(
                        Integer::from(-100_i64),
                        Integer::from(100_i64),
                        2,
                        2,
                        rounding,
                        bounds(),
                        storage(),
                    )
                    .expect("within the fixture limits")
                    .expect("ordered bounds"),
                ),
            ))
        };
        for (rounding, spelling) in [
            (RoundingMode::Exact, "exact"),
            (RoundingMode::NearestEven, "nearest-even"),
        ] {
            let checked = check_declarations(PackageDeclarations {
                types: TypeEnvironment::default().with_units(units()),
                aliases: vec![
                    ("Length".to_owned(), quantity(METRE)),
                    ("DecimalLength".to_owned(), carried(rounding)),
                ],
                functions: vec![function(
                    "to_decimal",
                    &[("a", named("Length"))],
                    named("DecimalLength"),
                    Expression::convert(named("DecimalLength"), name("a")),
                )],
                ..PackageDeclarations::new(
                    fixture_source(),
                    "fixture",
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
            });
            let convert = applications(checked.semantic_graph(), "filament.op.quantity.convert");
            assert_eq!(convert.len(), 1, "{spelling}: one conversion node");
            let convert = preimage(convert[0]);
            let operation = &convert["body"]["operation"];
            assert_eq!(
                operation["mode"],
                json!({"kind": "rounding", "value": spelling}),
                "{spelling}: the mode is the carrier's rounding"
            );
            assert_eq!(
                convert["body"]["result_type"], convert["semantic_type"],
                "{spelling}: the result type is the node's type"
            );
            assert_eq!(
                operation["member"]["declaration"], convert["body"]["result_type"],
                "{spelling}: the type argument names the result type"
            );
            let target = convert["body"]["result_type"]["digest"]
                .as_str()
                .expect("a result type key");
            let target_node = checked
                .semantic_graph()
                .nodes()
                .find(|node| key_text(&node.key()) == target)
                .expect("the result carried type node");
            assert_eq!(target_node.semantic_form(), "carried_quantity");
            let target_preimage = preimage(target_node);
            let rounding_binding = &target_preimage["body"]["members"][2];
            assert_eq!(rounding_binding["name"], "rounding");
            assert!(
                rounding_binding
                    .to_string()
                    .contains(&format!("\"{spelling}\"")),
                "{spelling}: the result node's rounding is the operation mode: {rounding_binding}"
            );
        }
    }

    /// FR-497-AC-1 (TC-1287): the carried type's node identity retains its
    /// unit, carrier and rounding; structurally equal forms share a node.
    #[trace("FR-497-AC-1", "FR-505-AC-7", "TC-1287", "TC-1300")]
    #[test]
    fn carried_quantity_types_lower_with_their_complete_carrier_identity() {
        use filament_exact::{CarriedQuantityType, DecimalType, QuantityCarrier, RoundingMode};

        let unit = UnitId::Declared(node_key(METRE));
        let integer_carrier = QuantityCarrier::Integer {
            domain: exact()
                .interval(Integer::from(-2_i64), Integer::from(2_i64))
                .expect("ordered bounds"),
            rounding: RoundingMode::Exact,
        };
        let exact_integer = crate::check::test_exact::carried_quantity_of(
            CarriedQuantityType::new(unit.clone(), integer_carrier),
        );
        let same = copied(&exact_integer);
        let rounded = crate::check::test_exact::carried_quantity_of(CarriedQuantityType::new(
            unit,
            QuantityCarrier::Integer {
                domain: exact()
                    .interval(Integer::from(-2_i64), Integer::from(2_i64))
                    .expect("ordered bounds"),
                rounding: RoundingMode::NearestEven,
            },
        ));
        let decimal = crate::check::test_exact::carried_quantity_of(CarriedQuantityType::new(
            UnitId::Declared(node_key(METRE)),
            QuantityCarrier::Decimal(
                DecimalType::from_bounds(
                    Integer::from(-100_i64),
                    Integer::from(100_i64),
                    2,
                    2,
                    RoundingMode::Exact,
                    bounds(),
                    storage(),
                )
                .expect("within the fixture limits")
                .expect("ordered bounds"),
            ),
        ));
        let rational_domain = filament_exact::RationalDomain::construct(
            exact()
                .interval(Integer::from(-3_i64), Integer::from(7_i64))
                .expect("ordered bounds"),
            exact()
                .interval(Integer::one(), Integer::from(12_i64))
                .expect("ordered bounds"),
            bounds(),
            storage(),
        )
        .expect("valid rational bounds");
        let rational = crate::check::test_exact::carried_quantity_of(CarriedQuantityType::new(
            UnitId::Declared(node_key(METRE)),
            QuantityCarrier::Rational(
                rational_domain
                    .checked_copy(bounds(), storage())
                    .expect("within the fixture limits"),
            ),
        ));
        let same_rational =
            crate::check::test_exact::carried_quantity_of(CarriedQuantityType::new(
                UnitId::Declared(node_key(METRE)),
                QuantityCarrier::Rational(rational_domain),
            ));
        let (keys, graph) = lower(&[], units(), |lowering| {
            [
                &exact_integer,
                &same,
                &rounded,
                &decimal,
                &rational,
                &same_rational,
            ]
            .map(|value_type| {
                lowering
                    .type_node(value_type, &generated_location())
                    .expect("the carried quantity type lowers")
            })
        });
        assert_eq!(keys[0], keys[1]);
        assert_ne!(keys[0], keys[2]);
        assert_ne!(keys[0], keys[3]);
        assert_eq!(keys[4], keys[5], "equal Rational carriers share one node");
        assert!(graph
            .nodes()
            .any(|node| node.semantic_form() == "rational_range"));
        for key in [&keys[0], &keys[2], &keys[3], &keys[4]] {
            let node = graph.node((*key).clone()).expect("the carried type node");
            assert_eq!(node.node_tag(), NodeTag::ScalarType);
            assert_eq!(node.semantic_form(), "carried_quantity");
            let node_preimage = preimage(node);
            let members = node_preimage["body"]["members"]
                .as_array()
                .expect("the carried node body bindings");
            let names: Vec<_> = members
                .iter()
                .map(|member| member["name"].as_str().expect("a binding name"))
                .collect();
            assert_eq!(names, ["unit", "carrier", "rounding"]);
        }
    }

    /// FR-497-AC-1 (TC-1287): a `Rational[..]` carrier lowers to a carried
    /// type over the `rational_range` node of its bounds with the exact mode;
    /// equal bounds share a node and each differing bound makes another. The
    /// FR-505-AC-7 unit binding and its refusals are proved by the intake
    /// and assembly tests tagged with it.
    #[trace("FR-497-AC-1", "TC-1287")]
    #[test]
    fn a_rational_carrier_lowers_over_its_rational_range_with_exact_mode() {
        use filament_exact::{CarriedQuantityType, QuantityCarrier, RationalDomain};

        let interval = |low: i64, high: i64| {
            exact()
                .interval(Integer::from(low), Integer::from(high))
                .expect("ordered bounds")
        };
        let carried = |numerator: (i64, i64), denominator: (i64, i64)| {
            crate::check::test_exact::carried_quantity_of(CarriedQuantityType::new(
                UnitId::Declared(node_key(METRE)),
                QuantityCarrier::Rational(
                    RationalDomain::construct(
                        interval(numerator.0, numerator.1),
                        interval(denominator.0, denominator.1),
                        bounds(),
                        storage(),
                    )
                    .expect("a positive denominator"),
                ),
            ))
        };
        let base = carried((-3, 7), (1, 12));
        let same = carried((-3, 7), (1, 12));
        let other_numerator = carried((-3, 6), (1, 12));
        let other_denominator = carried((-3, 7), (1, 11));
        let (keys, graph) = lower(&[], units(), |lowering| {
            [&base, &same, &other_numerator, &other_denominator].map(|value_type| {
                lowering
                    .type_node(value_type, &generated_location())
                    .expect("the rational carried quantity type lowers")
            })
        });
        assert_eq!(keys[0], keys[1]);
        assert_ne!(keys[0], keys[2]);
        assert_ne!(keys[0], keys[3]);
        assert_ne!(keys[2], keys[3]);
        let node = graph.node(keys[0].clone()).expect("the carried type node");
        assert_eq!(node.semantic_form(), "carried_quantity");
        let node_preimage = preimage(node);
        let members = node_preimage["body"]["members"]
            .as_array()
            .expect("the carried node body bindings");
        let names: Vec<_> = members
            .iter()
            .map(|member| member["name"].as_str().expect("a binding name"))
            .collect();
        assert_eq!(names, ["unit", "carrier", "rounding"]);
        let rational_range: Vec<_> = graph
            .nodes()
            .filter(|node| node.semantic_form() == "rational_range")
            .collect();
        assert_eq!(
            rational_range.len(),
            3,
            "one range node per distinct bound set"
        );
        assert!(
            members[2].to_string().contains("exact"),
            "a rational carrier's rounding is exact: {}",
            members[2]
        );
    }

    /// FR-497-AC-3 (TC-1287): converting to a `Rational[..]` carrier carries
    /// the exact mode, since a rational carrier names none.
    #[trace("FR-497-AC-3", "TC-1287")]
    #[test]
    fn a_rational_carried_conversion_uses_exact_rounding() {
        use filament_exact::{CarriedQuantityType, QuantityCarrier, RationalDomain};

        let carried = crate::check::test_exact::carried_quantity_of(CarriedQuantityType::new(
            UnitId::Declared(node_key(METRE)),
            QuantityCarrier::Rational(
                RationalDomain::construct(
                    exact()
                        .interval(Integer::from(-3_i64), Integer::from(7_i64))
                        .expect("ordered bounds"),
                    exact()
                        .interval(Integer::from(1_i64), Integer::from(12_i64))
                        .expect("ordered bounds"),
                    bounds(),
                    storage(),
                )
                .expect("a positive denominator"),
            ),
        ));
        let checked = check_declarations(PackageDeclarations {
            types: TypeEnvironment::default().with_units(units()),
            aliases: vec![
                ("Length".to_owned(), quantity(METRE)),
                ("RationalLength".to_owned(), carried),
            ],
            functions: vec![function(
                "to_rational",
                &[("a", named("Length"))],
                named("RationalLength"),
                Expression::convert(named("RationalLength"), name("a")),
            )],
            ..PackageDeclarations::new(
                fixture_source(),
                "fixture",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        });
        let convert = applications(checked.semantic_graph(), "filament.op.quantity.convert");
        assert_eq!(convert.len(), 1);
        let convert = preimage(convert[0]);
        assert_eq!(
            convert["body"]["operation"]["mode"],
            json!({"kind": "rounding", "value": "exact"})
        );
    }

    /// TC-419 step 3 (FR-094-AC-7): a compound `UnitId` the unit scope does
    /// not hold is an internal fault naming it, with no key.
    #[trace("FR-094-AC-7", "TC-419")]
    #[test]
    fn an_unheld_compound_unit_is_an_internal_fault() {
        let unheld = UnitId::from_compound_terms(
            vec![(
                super::super::super::test_support::fixture_key("unheld"),
                Integer::from(2_i64),
            )],
            bounds(),
            storage(),
        )
        .expect("within the fixture limits");
        let (result, graph) = lower(&[], units(), |lowering| {
            lowering.type_node(&ValueType::Quantity(unheld.clone()), &generated_location())
        });
        assert!(matches!(result, Err(SemanticCheckRefusal { cause, .. })
            if matches!(cause.as_ref(), CheckCause::InternalFault(fault) if **fault == KeyFault::UnheldUnit(unheld))));
        assert_eq!(graph.nodes().count(), 0);
    }

    /// FR-094-AC-7: a table built from the graph's units through the public
    /// `UnitTable::insert`, not `UnitTable::declared`, holds the declared
    /// `metre` unit but no admitted node to build it from. Keying a `metre`
    /// quantity is an internal fault naming the unit's key, with no key and
    /// no node.
    #[trace("FR-094-AC-7", "TC-419")]
    #[test]
    fn a_declared_unit_with_no_admitted_node_is_an_internal_fault() {
        let mut table = UnitTable::default();
        let declared = units();
        for id in declared.ids() {
            table
                .insert(
                    declared
                        .get(id)
                        .expect("a declared unit")
                        .checked_copy(bounds(), storage())
                        .expect("within the fixture limits"),
                    bounds(),
                    storage(),
                )
                .expect("within the fixture limits")
                .expect("a declared unit's id is its key");
        }
        assert!(table.get(UnitId::Declared(node_key(METRE))).is_some());
        let (result, graph) = lower(&[], table, |lowering| {
            lowering.type_node(&quantity(METRE), &generated_location())
        });
        assert!(matches!(result, Err(SemanticCheckRefusal { cause, .. })
            if matches!(cause.as_ref(), CheckCause::InternalFault(fault) if **fault == KeyFault::UnheldNominal(node_key(METRE)))));
        assert_eq!(graph.nodes().count(), 0);
    }

    /// FR-359-AC-3: a record value type is a `model`/`record_value_type`
    /// node and an event type a `model`/`event_type` node, each keyed by its
    /// `ModelOwner` alone, so one declaration identity keys the two forms
    /// differently and equal declarations key equally.
    #[trace("FR-359-AC-3", "TC-998")]
    #[test]
    fn a_record_and_an_event_type_are_model_nodes_keyed_by_their_owner() {
        use crate::model::domain_package::{EventTypeRecord, RecordValueTypeRecord};
        let key = DeclarationKey {
            package: "acme/orders".to_owned(),
            node: "ix://acme/orders/Money".to_owned(),
        };
        let record = DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
            key: key.clone(),
            identity_fields: Vec::new(),
            supertypes: Vec::new(),
        });
        let event = DomainPackageRecord::EventType(EventTypeRecord {
            key: key.clone(),
            identity_fields: Vec::new(),
            occurrence_field: None,
            supertypes: vec![DeclarationKey {
                package: "acme/orders".to_owned(),
                node: "ix://acme/orders/Base".to_owned(),
            }],
        });
        assert_eq!(record_form(&record), Some(("model", "record_value_type")));
        assert_eq!(record_form(&event), Some(("model", "event_type")));
        let keyed = |record: &DomainPackageRecord, form| {
            model_declaration_key(
                &record.key().package,
                "model",
                form,
                &record.key().node,
                bounds(),
                storage(),
            )
            .unwrap()
        };
        let record_key = keyed(&record, "record_value_type");
        let event_key = keyed(&event, "event_type");
        assert_ne!(record_key, event_key);
        assert_eq!(keyed(&event, "event_type"), event_key);
    }
}

/// FSpec FR-322-AC-25: lowering keys a state machine as a `model` node of
/// semantic form `state_machine`, so a state clause or operation anchor on it
/// has its node instead of an unnamed-record-kind fault.
#[trace("FSpec-FR-322-AC-25")]
#[test]
fn state_machine_declaration_keys_as_a_state_machine_model_node() {
    let package = DomainPackage::new(
        DomainPackageRef {
            identity: PACKAGE.to_owned(),
        },
        vec![
            DomainPackageRecord::StateMachine(StateMachineRecord {
                key: key("Lifecycle"),
                supertypes: Vec::new(),
                states: ["Draft", "Placed"]
                    .map(|name| StateMachineStateRecord {
                        key: key(&format!("Lifecycle/{name}")),
                        name: name.to_owned(),
                    })
                    .to_vec(),
                transitions: vec![StateMachineTransitionRecord {
                    key: key("Lifecycle/transition0"),
                    from: key("Lifecycle/Draft"),
                    to: key("Lifecycle/Placed"),
                    trigger: key("Lifecycle/place"),
                    guard: None,
                    emits: Vec::new(),
                    path: "/types/0/transitions/0".to_owned(),
                    origin: json!({}),
                }],
            }),
            query("Lifecycle/place", "Lifecycle", None),
        ],
    );
    let NormalizeOutcome::Completed(view) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        bounds(),
        storage(),
    ) else {
        panic!("the state machine normalizes");
    };
    let model = AdmittedModel::new(&package, &view, bounds(), storage())
        .expect("the view is the package's own");
    let models = std::slice::from_ref(&model);
    let location = generated_location();
    let (node, graph) = lower(models, Default::default(), |lowering| {
        lowering.model_node(&key("Lifecycle"), &location)
    });
    let node = node.expect("a state machine has a model node");
    let node = graph.node(node).expect("the node is in the graph");
    assert_eq!(node.node_tag(), NodeTag::Model);
    assert_eq!(node.semantic_form(), "state_machine");
}

/// FR-056 "K2 canonical native String, UUID and Timestamp payloads": the
/// three natives a record or event field may carry are distinct scalar type
/// nodes, so a composite holding one keys instead of refusing the whole
/// check as `ill_typed`/`type-mismatch`.
#[test]
fn native_string_uuid_and_timestamp_key_as_distinct_scalar_nodes() {
    let location = generated_location();
    let ((string, uuid, timestamp), graph) = lower(&[], Default::default(), |lowering| {
        (
            lowering.type_node(&ValueType::String, &location),
            lowering.type_node(&ValueType::Uuid, &location),
            lowering.type_node(&ValueType::Timestamp, &location),
        )
    });
    let forms: Vec<_> = [string, uuid, timestamp]
        .into_iter()
        .map(|result| {
            let node = graph
                .node(result.expect("a native scalar keys"))
                .expect("the node is in the graph");
            (node.node_tag(), node.semantic_form())
        })
        .collect();
    assert_eq!(
        forms,
        [
            (NodeTag::ScalarType, "string"),
            (NodeTag::ScalarType, "uuid"),
            (NodeTag::ScalarType, "timestamp"),
        ]
    );
}

/// The node tag and form `name` keys to in a package holding `records`.
fn keyed_form(records: Vec<DomainPackageRecord>, name: &str) -> (NodeTag, String) {
    let package = DomainPackage::new(
        DomainPackageRef {
            identity: PACKAGE.to_owned(),
        },
        records,
    );
    let NormalizeOutcome::Completed(view) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        bounds(),
        storage(),
    ) else {
        panic!("the package normalizes");
    };
    let model = AdmittedModel::new(&package, &view, bounds(), storage())
        .expect("the view is the package's own");
    let location = generated_location();
    let scope = model_scope("M", &view);
    let (node, graph, _) = lower_in_scope(
        &scope,
        std::slice::from_ref(&model),
        Default::default(),
        |lowering| lowering.model_node(&key(name), &location),
    );
    let node = graph
        .node(node.expect("the declaration has a model node"))
        .expect("the node is in the graph");
    (node.node_tag(), node.semantic_form().to_owned())
}

/// FSpec FR-322-AC-25: lowering keys a persistence interface as a `model`
/// node, so an anchor on one has its node instead of an unnamed-record-kind
/// fault.
#[trace("FSpec-FR-322-AC-25")]
#[test]
fn persistence_interface_declaration_keys_as_a_model_node() {
    let form = keyed_form(
        vec![
            object("Order", &[]),
            DomainPackageRecord::PersistenceInterface(PersistenceInterfaceRecord {
                key: key("Store"),
                persists: vec![key("Order")],
            }),
            query("Store/save", "Store", None),
        ],
        "Store",
    );
    assert_eq!(form, (NodeTag::Model, "persistence_interface".to_owned()));
}

/// FSpec FR-340: lowering keys a record value type as a `model` node, so a
/// frame field entry on one has its owner node instead of an
/// unnamed-record-kind fault.
#[test]
fn record_value_type_declaration_keys_as_a_model_node() {
    let form = keyed_form(
        vec![DomainPackageRecord::RecordValueType(
            RecordValueTypeRecord {
                key: key("Money"),
                identity_fields: Vec::new(),
                supertypes: Vec::new(),
            },
        )],
        "Money",
    );
    assert_eq!(form, (NodeTag::Model, "record_value_type".to_owned()));
}

/// Synthetic normalized-contract provenance: public model intake admits only
/// `Clock` and value types as union payloads, so an alias or collection
/// payload reaches the classifier only from a hand-built record. A payload is
/// a Clock place only when its alias-resolved type is `Clock`; a collection
/// over `Clock` has no data position and no model-union payload form, so it is
/// never read as a Clock.
#[trace("TC-1331", "FR-531-AC-47")]
#[test]
fn a_union_payload_is_a_clock_only_when_its_resolved_type_is_clock() {
    use crate::model::domain_package::{AliasTypeRecord, MapTypeRecord, SequenceTypeRecord};

    let records: BTreeMap<DeclarationKey, DomainPackageRecord> = BTreeMap::from([
        (
            key("Stopwatch"),
            DomainPackageRecord::AliasType(AliasTypeRecord {
                key: key("Stopwatch"),
                target: ValueTypeRef::Clock,
            }),
        ),
        (
            key("Ticks"),
            DomainPackageRecord::SequenceType(SequenceTypeRecord {
                key: key("Ticks"),
                items: ValueTypeRef::Clock,
            }),
        ),
        (
            key("TickMap"),
            DomainPackageRecord::MapType(MapTypeRecord {
                key: key("TickMap"),
                keys: ValueTypeRef::Native(crate::model::domain_package::NativeValueType::String),
                values: ValueTypeRef::Clock,
                lower: 0,
                upper: None,
            }),
        ),
    ]);
    let package = |name: &str| Some(ValueTypeRef::Package(key(name)));
    let one = [int(0, 9)];
    macro_rules! form {
        ($payload:expr, $positions:expr) => {
            union_payload_form($payload.as_ref(), $positions, &records)
        };
    }
    assert_eq!(
        form!(None::<ValueTypeRef>, &[]),
        Some(UnionPayloadForm::None)
    );
    assert_eq!(
        form!(Some(ValueTypeRef::Clock), &[]),
        Some(UnionPayloadForm::Clock)
    );
    assert_eq!(
        form!(package("Stopwatch"), &[]),
        Some(UnionPayloadForm::Clock)
    );
    assert_eq!(
        form!(package("Ticks"), &[]),
        None,
        "a sequence over Clock is not a Clock"
    );
    assert_eq!(
        form!(package("TickMap"), &[]),
        None,
        "a map over Clock is not a Clock"
    );
    assert_eq!(
        form!(
            Some(ValueTypeRef::Native(
                crate::model::domain_package::NativeValueType::String
            )),
            &one
        ),
        Some(UnionPayloadForm::Data(&one[0]))
    );
    assert_eq!(
        form!(None::<ValueTypeRef>, &one),
        None,
        "a data position needs a payload"
    );
    assert_eq!(
        form!(Some(ValueTypeRef::Clock), &[int(0, 1), int(0, 2)]),
        None,
        "several data positions have no payload form"
    );
}
