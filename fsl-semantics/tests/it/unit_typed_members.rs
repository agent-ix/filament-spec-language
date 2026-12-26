// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230 "Unit-typed members": `Quantity<u>` is a type in every position
//! that takes a type, each typed by the unit's own nominal node.

use filament_checked::key::DeclarationKey;
use filament_exact::{IllTypedCause, NodeKey, ValueType};
use filament_semantic_value::checking::CheckMode;
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::{
    AggregateTerm, AssemblyCause, BindingValue, BodyTerm, CheckCause, GroupMember, LeafTerm,
    MemberTerm, SemanticNode, TupleMember,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::model_operations::{
    admit_and_assemble_with_body, config_unit, config_unit_with_profiles,
    config_version_document_with_operations, empty_frame, operation, operation_parameter,
    parse_and_build,
};

/// A structural node key for a fixture, distinct per `tag`.
fn fixture_key(tag: u8) -> filament_exact::NodeKey {
    crate::kernel::node_key(
        "fixture",
        vec![filament_exact::PathSegment::Text(format!("node{tag}"))],
        0,
    )
    .expect("a valid fixture key")
}

const UNITS: &str = "dimension Time;\nunit s : Time = rational(1, 1);\n\
                     unit ms : Time = rational(1, 1000) * s;\n";

/// `ConfigVersion` with the operation `measure(d: ms): ms`, its parameter
/// and result typed `ix://filament/unit/ms`.
fn document() -> Vec<u8> {
    config_version_document_with_operations(vec![operation(
        "measure",
        json!([operation_parameter("measure", "d", "ix://filament/unit/ms")]),
        Some("ix://filament/unit/ms"),
        empty_frame(),
    )])
}

/// The node a leaf references, when it references one.
fn leaf_target(leaf: &LeafTerm, found: &mut Vec<NodeKey>) {
    if let LeafTerm::Reference { target } = leaf {
        found.extend(target.admitted().cloned());
    }
}

/// The referenced node of each reference leaf under `term`, in order.
fn targets(term: &MemberTerm) -> Vec<NodeKey> {
    let mut found = Vec::new();
    let group = |group: &fsl_semantics::check::GroupTerm, found: &mut Vec<NodeKey>| {
        for member in &group.members {
            match member {
                GroupMember::Leaf(leaf) => leaf_target(leaf, found),
                GroupMember::Binding(binding) => leaf_target(&binding.value, found),
            }
        }
    };
    match term {
        MemberTerm::Leaf(leaf) => leaf_target(leaf, &mut found),
        MemberTerm::Group(inner) => group(inner, &mut found),
        MemberTerm::Binding(binding) => match &binding.value {
            BindingValue::Leaf(leaf) => leaf_target(leaf, &mut found),
            BindingValue::Group(inner) => group(inner, &mut found),
            BindingValue::Tuple(tuple) => {
                for member in &tuple.members {
                    match member {
                        TupleMember::Leaf(leaf) => leaf_target(leaf, &mut found),
                        TupleMember::Group(inner) => group(inner, &mut found),
                    }
                }
            }
            _ => {}
        },
    }
    found
}

/// The members of a node whose body is an aggregate.
fn members(node: &SemanticNode) -> &[MemberTerm] {
    let BodyTerm::Aggregate(AggregateTerm { members, .. }) = node.body() else {
        panic!("an aggregate body: {:?}", node.body());
    };
    members
}

/// The referenced nodes of an `Option` or `Set` node's body.
fn body_targets(node: &SemanticNode) -> Vec<NodeKey> {
    match node.body() {
        BodyTerm::Leaf(leaf) => {
            let mut found = Vec::new();
            leaf_target(leaf, &mut found);
            found
        }
        BodyTerm::Aggregate(AggregateTerm { members, .. }) => {
            members.iter().flat_map(targets).collect()
        }
        other => panic!("a leaf or aggregate body: {other:?}"),
    }
}

/// Part of FR-230-AC-15 (TC-685 step 17): with dimension `Time`, root `s` and `ms`
/// of scale `1/1000`, a record field, a tuple element, a union payload, an
/// `Option` and a `Set` of `Quantity<ms>`, a function parameter and result,
/// a predicate parameter of the alias `Span = Quantity<ms>`, and an
/// operation parameter and result typed `ix://filament/unit/ms` each check.
/// Every position is typed by the one nominal unit node of `ms`; the alias
/// has no node, the tuple element and union payload reference the unit node
/// itself, and `Option`'s composite node holds the unit node. `f(3 s)`
/// refuses `ill_typed`/`type-mismatch` at `3 s`, and `record R { d: Quantity<Time> }`
/// `missing_declaration`/`missing-name`. Not covered: the AC's
/// `Map<Text, Quantity<ms>>`, which source cannot write (STD-493 item 12).
#[trace("TC-685", "FSpec-TC-187", "FSpec-FR-142-AC-14")]
#[test]
fn quantity_types_check_in_every_position_over_the_one_unit_node() {
    let body = format!(
        "{UNITS}record Window {{ d: Quantity<ms>; n: Integer; o: Option<Quantity<ms>>; \
             marks: Set<Quantity<ms>>; }}\n\
         type Span = Quantity<ms>;\n\
         tuple Pair(Quantity<ms>, Integer);\n\
         union Bound {{ Within(Quantity<ms>), Open }}\n\
         function f using v(d: Quantity<ms>): Quantity<ms> pure {{ d }}\n\
         predicate p using v(d: Span): Boolean {{ d = 3 ms }}\n"
    );
    let document = document();
    let graph = admit_and_assemble_with_body(&document, &body)
        .expect("every position assembles")
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("every position checks");
    let semantic = graph.semantic_graph();
    let named = |name: &str| {
        semantic.nodes().find(|node| {
            node.declaration()
                .is_some_and(|path| path.len() == 1 && path[0].as_str() == name)
        })
    };
    let unit = named("ms").expect("the nominal unit node of ms").key();
    assert!(named("Span").is_none(), "an alias has no node");
    let window = named("Window").expect("the Window record");
    let fields = members(window);
    assert_eq!(
        targets(&fields[0]),
        std::slice::from_ref(&unit),
        "d is typed by ms"
    );
    let option = targets(&fields[2]);
    let [option] = option.as_slice() else {
        panic!("o is typed by one composite: {option:?}");
    };
    let option = semantic.node(option.clone()).expect("the Option node");
    assert_eq!(option.semantic_form(), "option");
    assert_eq!(body_targets(option), std::slice::from_ref(&unit));
    let set = targets(&fields[3]);
    let [set] = set.as_slice() else {
        panic!("marks is typed by one composite: {set:?}");
    };
    let set = semantic.node(set.clone()).expect("the Set node");
    assert_eq!(body_targets(set), std::slice::from_ref(&unit));
    for (name, position) in [("Pair", 0), ("Bound", 0)] {
        let node = named(name).expect("the composite");
        assert_eq!(
            targets(&members(node)[position]),
            std::slice::from_ref(&unit),
            "{name}"
        );
    }
    for function in ["f", "p"] {
        let node = named(function).expect("the function");
        let parameters = node.function_parameters().expect("a function node");
        let parameter = semantic
            .node(parameters[0].clone())
            .expect("the parameter node");
        assert_eq!(
            parameter.semantic_type(),
            Some(unit.clone()),
            "{function}'s parameter is typed by ms"
        );
    }

    // The operation's parameter and result read as `Quantity<ms>`.
    let (unit_text, packages) = config_unit(&document);
    let built = parse_and_build(&unit_text);
    let views = crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the package admits");
    let owner = views[0].view.type_identities()[&DeclarationKey {
        package: "example/config-version".to_owned(),
        node: "ix://example/config-version/ConfigVersion".to_owned(),
    }]
        .clone();
    let measure = graph
        .scope()
        .operations()
        .declared_by(owner)
        .iter()
        .find(|operation| operation.name() == "measure")
        .expect("measure is declared");
    let [(_, parameter)] = measure.parameters() else {
        panic!("one parameter");
    };
    // The operation's parameter and result are the one type `f`'s
    // parameter is, `Quantity` of the `ms` unit node (above).
    let f = graph
        .checked()
        .functions()
        .callable("f")
        .expect("f is callable");
    assert_eq!(
        parameter,
        &f.parameters()[0].1,
        "measure's parameter is Quantity<ms>"
    );
    assert!(matches!(parameter, ValueType::Quantity(_)), "{parameter:?}");
    assert_eq!(measure.result(), Some(parameter));

    // A quantity of another unit of the same dimension does not stand for
    // `Quantity<ms>`: refused at the argument `3 s`.
    let mismatched = format!(
        "{UNITS}function f using v(d: Quantity<ms>): Quantity<ms> pure {{ d }}\n\
         function g using v(): Quantity<ms> pure {{ f(3 s) }}\n"
    );
    let declarations = admit_and_assemble_with_body(&document, &mismatched).expect("assembles");
    let regions = declarations.regions();
    let (text, _) = config_unit_with_profiles(&document, "", &mismatched);
    let refusals = declarations
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("3 s is not a Quantity<ms>");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    assert!(matches!(
        refusal.cause.as_ref(),
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    ));
    let region = regions.refusal_region(refusal).expect("a region");
    assert_eq!(&text[region.start() as usize..region.end() as usize], "3 s");

    // `Time` is a dimension, not a unit.
    let refusal = admit_and_assemble_with_body(
        &document,
        &format!("{UNITS}record R {{ d: Quantity<Time>; }}\n"),
    )
    .expect_err("Quantity<Time> names no unit");
    let [error] = refusal.errors() else {
        panic!("one error: {:?}", refusal.errors());
    };
    assert_eq!(
        error.cause,
        AssemblyCause::UnresolvedUnitName {
            name: "Time".to_owned(),
            packages: Vec::new(),
        }
    );
    assert_eq!(error.cause.code(), Code::MissingDeclaration);
    assert_eq!(
        error.cause.catalog_code().to_string(),
        "missing_declaration/missing-name"
    );
}

/// `ix://example/config-version/<name>`.
fn node(name: &str) -> String {
    format!("ix://example/config-version/{name}")
}

/// A `constraints[]` entry `keyword` `value` on `applies`, owned by `owner`.
fn bound(owner: &str, keyword: &str, value: &str, applies: &str) -> Value {
    let identity = format!("{}/{keyword}", node(owner));
    json!({
        "identity": identity.clone(), "keyword": keyword,
        "operands": {"value": value}, "appliesTo": applies,
        "diagnosticCode": format!("bound.{keyword}"),
        "origin": {"generated": {"generatorIdentity": identity.clone(),
            "generatorVersion": "1.0.0", "inputIdentities": [identity]}},
    })
}

/// [`document`] with an alias `D` of `ms` carrying `on_alias`, the
/// `ConfigVersion` constraints `on_type`, and the optional fields `a: ms`,
/// `d: D`, `ds: Sequence<D>` (multiplicity `[0, 2]`) and `t: s`.
fn bounded_document(on_alias: Vec<Value>, on_type: Vec<Value>) -> Vec<u8> {
    use crate::model_operations::{wire_field, wire_type};
    let mut document: Value = serde_json::from_slice(&document()).expect("JSON");
    let types = document["types"].as_array_mut().expect("types");
    let mut alias = wire_type(
        &node("D"),
        "unused",
        json!({"target": "ix://filament/unit/ms", "constraints": on_alias}),
    );
    alias["kind"] = json!("alias");
    let owner = types
        .iter_mut()
        .find(|definition| definition["identity"] == node("ConfigVersion"))
        .expect("ConfigVersion");
    owner["constraints"] = json!(on_type);
    let fields = owner["fields"].as_array_mut().expect("fields");
    let member = |name: &str, type_ref: &str| {
        wire_field(
            &node(&format!("ConfigVersion/{name}")),
            name,
            type_ref,
            "optional",
            0,
        )
    };
    fields.push(member("a", "ix://filament/unit/ms"));
    fields.push(member("d", &node("D")));
    let mut ds = member("ds", &node("D"));
    ds["presence"] = json!("required");
    ds["multiplicity"] = json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
    fields.push(ds);
    fields.push(member("t", "ix://filament/unit/s"));
    types.push(alias);
    serde_json::to_vec(&document).expect("JSON")
}

/// Resolving a model alias as a source type preserves the exact nominal
/// target and the model's separate alias-bound authority. Its endpoints
/// remain inclusive and its bounds do not leak to a raw unit-typed member.
#[trace("TC-1312", "FR-517-AC-19")]
#[test]
fn source_model_alias_names_preserve_nominal_units_and_member_bounds() {
    use filament_exact::{Integer, Quantity, Value};
    use fsl_semantics::model::state::StateModel;

    let document = bounded_document(
        vec![
            bound("D", "min", "2", &node("D")),
            bound("D", "max", "5", &node("D")),
        ],
        Vec::new(),
    );
    let graph = admit_and_assemble_with_body(
        &document,
        &format!("{UNITS}function keep using v(d: Config::D): Config::D pure {{ d }}\n"),
    )
    .expect("the admitted model alias resolves in both type positions")
    .check(
        CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    )
    .expect("the function checks with the alias's admitted target");
    let semantic = graph.semantic_graph();
    let named = |name: &str| {
        semantic.nodes().find(|node| {
            node.declaration()
                .is_some_and(|path| path.len() == 1 && path[0].as_str() == name)
        })
    };
    let unit = named("ms").expect("the original ms node").key();
    let function = named("keep").expect("the source function");
    let parameter = semantic
        .node(function.function_parameters().expect("parameters")[0].clone())
        .expect("the parameter node");
    assert_eq!(parameter.semantic_type(), Some(unit.clone()));
    let body = semantic
        .node(function.function_body().expect("the function body"))
        .expect("the checked body node");
    assert_eq!(body.semantic_type(), Some(unit.clone()));

    let (_, packages) = config_unit(&document);
    let model = StateModel::new(
        graph.checked().model_selections(),
        crate::kernel::environment_copy(graph.scope().types()),
        &packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("the same selected model");
    let bounds = model.member_bounds();
    let on_d: Vec<_> = bounds
        .iter()
        .filter(|bound| bound.member.node == node("ConfigVersion/d"))
        .collect();
    assert_eq!(on_d.len(), 2);
    let unit = filament_exact::UnitId::Declared(unit);
    let quantity = |magnitude: i64| {
        Value::Quantity(Quantity::new(
            crate::kernel::rational(Integer::from(magnitude), Integer::from(1_i64)).unwrap(),
            unit.clone(),
        ))
    };
    for (keyword, endpoint, outside) in [("min", 2, 1), ("max", 5, 6)] {
        let retained = on_d
            .iter()
            .find(|bound| bound.keyword() == keyword)
            .expect("each original alias constraint");
        assert_eq!(retained.constraint.node, node(&format!("D/{keyword}")));
        assert_eq!(
            crate::kernel::built(
                retained.canonical_bound(&crate::kernel::bounds(), &crate::kernel::storage())
            ),
            endpoint.to_string()
        );
        assert!(crate::kernel::built(retained.admits(
            &quantity(endpoint),
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )));
        assert!(!crate::kernel::built(retained.admits(
            &quantity(outside),
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )));
    }
    assert!(
        bounds
            .iter()
            .all(|bound| bound.member.node != node("ConfigVersion/a")),
        "a raw ms member does not inherit D's min/max"
    );
}

/// Part of FR-230-AC-26 (TC-685) and FSpec FR-154-AC-29, the intake and
/// run-time halves of "Unit bounds": a `min` `"5"` on the alias `D` of `ms`
/// and a `max` `"3"` on `ms` itself (on `ConfigVersion`) are admitted; the
/// `ms` bound bounds `a`, `d` and `ds`, the `D` bound only `d` and `ds`,
/// and neither bounds `t: s`. A sequence of `D` is checked at each element:
/// `[6 ms, 2 ms]` violates the `min` at element 1, the `max` at element 0;
/// `3 ms` satisfies the `max` `3` and `4 ms` violates it.
/// `operands.value` `"1/0"`, `"0.5"`, `"2/4"` and `""`, a keyword
/// `minLength` on `D`, and a `min` `"5"` after a `max` `"3"` on `D` each
/// refuse `invalid_model_binding`/`malformed-declaration` at the
/// constraint. Not covered: the bounded quantity type and its static
/// literal refusal (FSpec FR-154-AC-31, which needs filament-exact's bounded
/// quantity value type, IR-1051), and the initial-state and successor
/// checks end to end, which wait on FR-106's Quantity snapshot form and on
/// EN-1 writing a quantity field.
#[trace("TC-685", "FR-230-AC-26")]
#[test]
fn unit_bounds_bound_the_members_of_their_unit_or_alias() {
    use fsl_semantics::model::intake::UnitIntakeCause;
    use fsl_semantics::model::observation::PathStep;
    use fsl_semantics::model::refusal::{MemberPath, ModelRefusalCause};
    use fsl_semantics::model::state::StateModel;

    let admitted = bounded_document(
        vec![bound("D", "min", "5", &node("D"))],
        vec![bound("ConfigVersion", "max", "3", "ix://filament/unit/ms")],
    );
    let (unit_text, packages) = config_unit(&admitted);
    let built = parse_and_build(&unit_text);
    crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .unwrap_or_else(|refusal| panic!("the bounds admit: {refusal:?}"));
    let graph = admit_and_assemble_with_body(&admitted, UNITS)
        .expect("assembles")
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("checks");
    let model = StateModel::new(
        graph.checked().model_selections(),
        crate::kernel::environment_copy(graph.scope().types()),
        &packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("model views");
    let bounds = model.member_bounds();
    let mut read: Vec<(String, String, &str, String)> = bounds
        .iter()
        .map(|member| {
            (
                member
                    .member
                    .node
                    .rsplit('/')
                    .next()
                    .expect("a name")
                    .to_owned(),
                member.constraint.node.clone(),
                member.keyword(),
                crate::kernel::built(
                    member.canonical_bound(&crate::kernel::bounds(), &crate::kernel::storage()),
                ),
            )
        })
        .collect();
    read.sort();
    let on_ms = node("ConfigVersion/max");
    let on_d = node("D/min");
    let expected: Vec<(String, String, &str, String)> = vec![
        ("a".to_owned(), on_ms.clone(), "max", "3".to_owned()),
        // `measure`'s parameter `d` and its result, typed `ms`.
        ("d".to_owned(), on_ms.clone(), "max", "3".to_owned()),
        ("d".to_owned(), on_ms.clone(), "max", "3".to_owned()),
        ("d".to_owned(), on_d.clone(), "min", "5".to_owned()),
        ("ds".to_owned(), on_ms.clone(), "max", "3".to_owned()),
        ("ds".to_owned(), on_d.clone(), "min", "5".to_owned()),
        ("measure".to_owned(), on_ms.clone(), "max", "3".to_owned()),
    ];
    assert_eq!(read, expected);

    let ms = filament_exact::UnitId::Declared(fixture_key(9));
    let quantity = |magnitude: i64| {
        filament_exact::Value::Quantity(filament_exact::Quantity::new(
            crate::kernel::rational(
                filament_exact::Integer::from(magnitude),
                filament_exact::Integer::from(1_i64),
            )
            .expect("a rational"),
            ms.clone(),
        ))
    };
    let sequence = filament_exact::form_collection(
        &filament_exact::CollectionType::new(
            filament_exact::CollectionKind::Sequence,
            ValueType::Quantity(ms.clone()),
            None,
        ),
        vec![quantity(6), quantity(2)],
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .completed()
    .expect("a sequence");
    let at = |constraint: &str| {
        bounds
            .iter()
            .find(|member| {
                member.constraint.node == constraint && member.member.node.ends_with("/ds")
            })
            .expect("a ds bound")
            .violation(
                &sequence,
                graph.scope().types(),
                &crate::kernel::bounds(),
                &crate::kernel::storage(),
            )
            .expect("the roomy test limits stop nothing")
    };
    assert_eq!(at(&on_d), Some(vec![PathStep::Index(1)]));
    assert_eq!(at(&on_ms), Some(vec![PathStep::Index(0)]));
    let on_a = bounds
        .iter()
        .find(|member| member.member.node.ends_with("/a"))
        .expect("a's bound");
    assert_eq!(
        crate::kernel::built(on_a.violation(
            &quantity(3),
            graph.scope().types(),
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )),
        None,
        "equality satisfies"
    );
    assert_eq!(
        crate::kernel::built(on_a.violation(
            &quantity(4),
            graph.scope().types(),
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )),
        Some(vec![])
    );

    let malformed = |on_alias: Vec<Value>| {
        let document = bounded_document(on_alias, vec![]);
        let (unit_text, packages) = config_unit(&document);
        let built = parse_and_build(&unit_text);
        crate::kernel::admit_unit(
            &built.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
        )
        .expect_err("the constraint refuses")
    };
    for value in ["1/0", "0.5", "2/4", ""] {
        let refusal = format!(
            "{:?}",
            malformed(vec![bound("D", "min", value, &node("D"))])
        );
        assert!(
            refusal.contains("InvalidModelBinding")
                && refusal.contains("constraints")
                && refusal.contains("operands"),
            "{value:?}: {refusal}"
        );
    }
    let refusal = malformed(vec![bound("D", "minLength", "3", &node("D"))]);
    let UnitIntakeCause::Refused(refusals) = &refusal.cause else {
        panic!("the validator refuses the constraint: {refusal:?}");
    };
    assert_eq!(refusals.len(), 1, "{refusal:?}");
    let malformed_record = &refusals[0];
    assert_eq!(malformed_record.code, Code::InvalidModelBinding);
    assert_eq!(malformed_record.cause.as_str(), "malformed-declaration");
    let ModelRefusalCause::IntakeMalformedDeclaration {
        node: actual_node,
        member,
        ..
    } = &malformed_record.cause
    else {
        panic!("the original declaration refusal is retained: {malformed_record:?}");
    };
    assert_eq!(actual_node, &node("D/minLength"));
    assert_eq!(
        member,
        &MemberPath::type_definition()
            .name("constraints")
            .index(0)
            .name("keyword")
    );
    let refusal = format!(
        "{:?}",
        malformed(vec![
            bound("D", "max", "3", &node("D")),
            bound("D", "min", "5", &node("D")),
        ])
    );
    assert!(
        refusal.contains("InvalidModelBinding")
            && refusal.contains("constraints[1]")
            && refusal.contains("operands"),
        "{refusal}"
    );
}

/// Part of FR-230-AC-26 (TC-685) and FSpec FR-154-AC-29, SR-1681001 CR
/// FND-001, FND-003, FND-004 and SR-1681002 GA FND-002, FND-003: a `max`
/// `"3"` on `ms` bounds a quantity a record holds (`ConfigVersion.sp: Span
/// { d: ms }`, at the path `d`), and a `Span { d: 4 ms }` violates it at
/// `d`; a `min` `"5"` on `ms` on `ConfigVersion` and a `max` `"3"` on `ms`
/// on another object type `Other` refuse `malformed-declaration` at the
/// later constraint; with the alias `E` of the alias `D` of `ms`, a bound on
/// `D` bounds the members typed `D` and `E`, and one on `E` only those
/// typed `E`; an alias whose chain ends at a record type refuses
/// `malformed-declaration` at its `target`.
#[trace("TC-685")]
#[test]
fn unit_bounds_reach_records_aliases_of_aliases_and_every_node() {
    use crate::model_operations::{wire_field, wire_type};
    use fsl_semantics::model::observation::PathStep;
    use fsl_semantics::model::state::StateModel;

    let document = |edit: &dyn Fn(&mut Vec<Value>)| {
        let mut document: Value = serde_json::from_slice(&document()).expect("JSON");
        let types = document["types"].as_array_mut().expect("types");
        edit(types);
        let records = types
            .iter()
            .any(|definition| definition["kind"]["name"] == "value_record");
        if records {
            document["constructs"]
                .as_array_mut()
                .expect("constructs")
                .push(crate::model_operations::wire_construct(
                    "value_record",
                    fsl_semantics::model::intake::meaning::RECORD_VALUE_TYPE,
                    json!({}),
                ));
        }
        serde_json::to_vec(&document).expect("JSON")
    };
    let owner = |types: &mut Vec<Value>| -> usize {
        types
            .iter()
            .position(|definition| definition["identity"] == node("ConfigVersion"))
            .expect("ConfigVersion")
    };
    let optional = |name: &str, type_ref: &str| {
        wire_field(
            &node(&format!("ConfigVersion/{name}")),
            name,
            type_ref,
            "optional",
            0,
        )
    };
    let alias = |name: &str, target: &str, constraints: Vec<Value>| {
        let mut alias = wire_type(
            &node(name),
            "unused",
            json!({"target": target, "constraints": constraints}),
        );
        alias["kind"] = json!("alias");
        alias
    };
    let admitted = |document: &[u8]| {
        let (unit_text, packages) = config_unit(document);
        let built = parse_and_build(&unit_text);
        crate::kernel::admit_unit(
            &built.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
        )
        .map(|_| packages)
        .map_err(|refusal| format!("{refusal:?}"))
    };
    let bounds_of = |document: &[u8]| {
        let packages = admitted(document).unwrap_or_else(|refusal| panic!("admits: {refusal}"));
        let graph = admit_and_assemble_with_body(document, UNITS)
            .expect("assembles")
            .check(
                CheckMode::Linked,
                filament_semantic_value::checking::CheckingLimits::default(),
                &crate::reward_evaluator::ZeroRewardEvaluator,
            )
            .expect("checks");
        let model = StateModel::new(
            graph.checked().model_selections(),
            crate::kernel::environment_copy(graph.scope().types()),
            &packages,
            ModelNormalizationLimits::default(),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("model views");
        (graph, model.member_bounds())
    };

    // A quantity a record holds.
    let in_record = document(&|types: &mut Vec<Value>| {
        let span = node("Span");
        let d = wire_field(
            &format!("{span}/d"),
            "d",
            "ix://filament/unit/ms",
            "required",
            1,
        );
        types.push(wire_type(&span, "value_record", json!({"fields": [d]})));
        let at = owner(types);
        types[at]["constraints"] =
            json!([bound("ConfigVersion", "max", "3", "ix://filament/unit/ms")]);
        types[at]["fields"]
            .as_array_mut()
            .expect("fields")
            .push(optional("sp", &span));
    });
    let (graph, bounds) = bounds_of(&in_record);
    let [on_sp] = &bounds
        .iter()
        .filter(|bound| bound.member.node.ends_with("/sp"))
        .collect::<Vec<_>>()[..]
    else {
        panic!("one bound on sp: {bounds:?}");
    };
    assert_eq!(on_sp.path, ["d".to_owned()]);
    let config = graph
        .scope()
        .types()
        .object_types()
        .map(|declaration| declaration.key())
        .find(|key| graph.scope().types().attribute(key.clone(), "sp").is_some())
        .expect("ConfigVersion");
    let sp = graph
        .scope()
        .types()
        .attribute(config, "sp")
        .expect("sp")
        .field()
        .value_type();
    let span = match &sp {
        ValueType::Composite(span) => span.clone(),
        ValueType::Option(inner) => match inner.payload() {
            ValueType::Composite(span) => span.clone(),
            other => panic!("sp is a record: {other:?}"),
        },
        ValueType::Collection(collection) => match collection.element() {
            ValueType::Composite(span) => span.clone(),
            other => panic!("sp is a record: {other:?}"),
        },
        other => panic!("sp is a record: {other:?}"),
    };
    let ms = filament_exact::UnitId::Declared(fixture_key(9));
    let quantity = |magnitude: i64| {
        filament_exact::Value::Quantity(filament_exact::Quantity::new(
            crate::kernel::rational(
                filament_exact::Integer::from(magnitude),
                filament_exact::Integer::from(1_i64),
            )
            .expect("a rational"),
            ms.clone(),
        ))
    };
    let held = |magnitude: i64| {
        filament_exact::from_admitted_slots(
            span.clone(),
            vec![filament_exact::FieldValue::Present(quantity(magnitude))].into_boxed_slice(),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .completed()
        .expect("a record")
    };
    let types = graph.scope().types();
    assert_eq!(
        crate::kernel::built(on_sp.violation(
            &held(4),
            types,
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )),
        Some(vec![PathStep::Field("d".to_owned())])
    );
    assert_eq!(
        crate::kernel::built(on_sp.violation(
            &held(3),
            types,
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )),
        None
    );

    // A crossed pair on two nodes.
    let crossed = document(&|types: &mut Vec<Value>| {
        let at = owner(types);
        types[at]["constraints"] =
            json!([bound("ConfigVersion", "min", "5", "ix://filament/unit/ms")]);
        types.push(wire_type(
            &node("Other"),
            "object_type",
            json!({"supertypes": [], "fields": [], "operations": [], "relationships": [],
                "constraints": [bound("Other", "max", "3", "ix://filament/unit/ms")]}),
        ));
    });
    let refusal = admitted(&crossed).expect_err("a crossed pair refuses");
    assert!(
        refusal.contains("InvalidModelBinding")
            && refusal.contains("operands")
            && refusal.contains(&node("Other")),
        "{refusal}"
    );

    // An alias of an alias.
    let chained = |on_d: Vec<Value>, on_e: Vec<Value>| {
        document(&move |types: &mut Vec<Value>| {
            types.push(alias("D", "ix://filament/unit/ms", on_d.clone()));
            types.push(alias("E", &node("D"), on_e.clone()));
            let at = owner(types);
            let fields = types[at]["fields"].as_array_mut().expect("fields");
            fields.push(optional("d", &node("D")));
            fields.push(optional("e", &node("E")));
        })
    };
    let members = |document: Vec<u8>| {
        let (_, bounds) = bounds_of(&document);
        let mut members: Vec<String> = bounds
            .iter()
            .map(|bound| {
                bound
                    .member
                    .node
                    .rsplit('/')
                    .next()
                    .expect("a name")
                    .to_owned()
            })
            .collect();
        members.sort();
        members
    };
    assert_eq!(
        members(chained(vec![bound("D", "max", "3", &node("D"))], vec![])),
        ["d", "e"]
    );
    assert_eq!(
        members(chained(vec![], vec![bound("E", "max", "3", &node("E"))])),
        ["e"]
    );
    let dangling = document(&|types: &mut Vec<Value>| {
        let span = node("Span");
        types.push(wire_type(&span, "value_record", json!({"fields": []})));
        types.push(alias("D", &span, vec![]));
    });
    let refusal = admitted(&dangling).expect_err("an alias of a record refuses");
    assert!(
        refusal.contains("InvalidModelBinding") && refusal.contains("target"),
        "{refusal}"
    );
}

/// The member bounds of [`document`] after `edit` over its type nodes, a
/// value record construct added.
fn bounds_after(
    edit: impl FnOnce(&mut Vec<Value>),
) -> (
    fsl_semantics::check::SourceCheckedGraph,
    Vec<fsl_semantics::model::state::MemberBound>,
) {
    use fsl_semantics::model::state::StateModel;

    let mut document: Value = serde_json::from_slice(&document()).expect("JSON");
    edit(document["types"].as_array_mut().expect("types"));
    // A document declares a construct only when a type is of it.
    let records = document["types"]
        .as_array()
        .expect("types")
        .iter()
        .any(|declared| declared["kind"]["name"] == "value_record");
    if records {
        document["constructs"]
            .as_array_mut()
            .expect("constructs")
            .push(crate::model_operations::wire_construct(
                "value_record",
                fsl_semantics::model::intake::meaning::RECORD_VALUE_TYPE,
                json!({}),
            ));
    }
    let document = serde_json::to_vec(&document).expect("JSON");
    let graph = admit_and_assemble_with_body(&document, UNITS)
        .expect("assembles")
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("checks");
    let (_, packages) = config_unit(&document);
    let model = StateModel::new(
        graph.checked().model_selections(),
        crate::kernel::environment_copy(graph.scope().types()),
        &packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("model views");
    let bounds = model.member_bounds();
    (graph, bounds)
}

/// Appends `fields` to the type node `ConfigVersion`.
fn config_fields(types: &mut [Value], fields: Vec<Value>) {
    types
        .iter_mut()
        .find(|definition| definition["identity"] == node("ConfigVersion"))
        .expect("ConfigVersion")["fields"]
        .as_array_mut()
        .expect("fields")
        .extend(fields);
}

fn optional_field(owner: &str, name: &str, type_ref: &str) -> Value {
    crate::model_operations::wire_field(
        &node(&format!("{owner}/{name}")),
        name,
        type_ref,
        "optional",
        0,
    )
}

/// The `(member, constraint)` names of `bounds` on the members of
/// `ConfigVersion`.
fn config_bounds(bounds: &[fsl_semantics::model::state::MemberBound]) -> Vec<(String, String)> {
    let mut read: Vec<(String, String)> = bounds
        .iter()
        .filter_map(|bound| {
            let member = bound.member.node.strip_prefix(&node("ConfigVersion/"))?;
            Some((member.to_owned(), bound.constraint.node.clone()))
        })
        .collect();
    read.sort();
    read
}

/// FR-106-AC-88 (TC-465): a unit bound carried by a type node that is no
/// object type bounds the members of its unit, and one whose `appliesTo`
/// names an alias bounds that alias's members wherever it is carried.
#[trace("TC-465", "FR-106-AC-88")]
#[test]
fn a_unit_bound_is_read_from_whichever_type_node_carries_it() {
    use crate::model_operations::wire_type;
    let ms = "ix://filament/unit/ms";

    let (_, bounds) = bounds_after(|types| {
        types.push(wire_type(
            &node("Carrier"),
            "value_record",
            json!({"fields": [], "constraints": [bound("Carrier", "max", "3", ms)]}),
        ));
        config_fields(types, vec![optional_field("ConfigVersion", "a", ms)]);
    });
    assert_eq!(
        config_bounds(&bounds),
        ["a", "measure", "measure/d"].map(|member| (member.to_owned(), node("Carrier/max")))
    );

    let (_, bounds) = bounds_after(|types| {
        let mut alias = wire_type(
            &node("D"),
            "unused",
            json!({"target": ms, "constraints": []}),
        );
        alias["kind"] = json!("alias");
        types.push(alias);
        types.push(wire_type(
            &node("Carrier"),
            "value_record",
            json!({"fields": [], "constraints": [bound("Carrier", "max", "3", &node("D"))]}),
        ));
        config_fields(
            types,
            vec![
                optional_field("ConfigVersion", "a", ms),
                optional_field("ConfigVersion", "d", &node("D")),
            ],
        );
    });
    assert_eq!(
        config_bounds(&bounds),
        [("d".to_owned(), node("Carrier/max"))]
    );

    let (_, bounds) = bounds_after(|types| {
        types.push(wire_type(
            &node("Count"),
            "value_type",
            json!({"scalar": "integer", "constraints": [bound("Count", "max", "3", ms)]}),
        ));
        config_fields(types, vec![optional_field("ConfigVersion", "a", ms)]);
    });
    assert_eq!(
        config_bounds(&bounds),
        ["a", "measure", "measure/d"].map(|member| (member.to_owned(), node("Count/max")))
    );
}

/// FR-106-AC-89 (TC-465): a bound reaches a quantity a record inherits from
/// the record it specializes and each value of a map.
#[trace("TC-465", "FR-106-AC-89")]
#[test]
fn a_unit_bound_reaches_inherited_record_fields_and_map_values() {
    use crate::model_operations::{wire_field, wire_type};
    use fsl_semantics::model::observation::PathStep;
    let ms = "ix://filament/unit/ms";

    let (graph, bounds) = bounds_after(|types| {
        let d = wire_field(&node("Base/d"), "d", ms, "required", 1);
        types.push(wire_type(
            &node("Base"),
            "value_record",
            json!({"fields": [d], "constraints": [bound("Base", "max", "3", ms)]}),
        ));
        types.push(wire_type(
            &node("Span"),
            "value_record",
            json!({"supertypes": [node("Base")], "fields": []}),
        ));
        let mut delays = wire_type(
            &node("Delays"),
            "unused",
            json!({"keys": "ix://filament/native/Text", "values": ms, "bound": {"lower": 0}}),
        );
        delays["kind"] = json!("map");
        types.push(delays);
        config_fields(
            types,
            vec![
                optional_field("ConfigVersion", "sp", &node("Span")),
                optional_field("ConfigVersion", "m", &node("Delays")),
            ],
        );
    });
    let paths: Vec<(String, Vec<String>)> = {
        let mut paths: Vec<_> = bounds
            .iter()
            .filter_map(|bound| {
                let member = bound.member.node.strip_prefix(&node("ConfigVersion/"))?;
                Some((member.to_owned(), bound.path.clone()))
            })
            .collect();
        paths.sort();
        paths
    };
    assert_eq!(
        paths,
        [
            ("m".to_owned(), Vec::new()),
            ("measure".to_owned(), Vec::new()),
            ("measure/d".to_owned(), Vec::new()),
            ("sp".to_owned(), vec!["d".to_owned()]),
        ]
    );

    let on_map = bounds
        .iter()
        .find(|bound| bound.member.node == node("ConfigVersion/m"))
        .expect("the bound on m");
    let unit = filament_exact::UnitId::Declared(fixture_key(9));
    let quantity = |magnitude: i64| {
        filament_exact::Value::Quantity(filament_exact::Quantity::new(
            crate::kernel::rational(
                filament_exact::Integer::from(magnitude),
                filament_exact::Integer::from(1_i64),
            )
            .expect("a rational"),
            unit.clone(),
        ))
    };
    let map = |second: i64| {
        crate::kernel::built(filament_exact::from_admitted_map(
            filament_exact::MapType::new(
                ValueType::String,
                ValueType::Quantity(unit.clone()),
                None,
            )
            .expect("a scalar key"),
            vec![
                (
                    crate::kernel::built(filament_exact::Value::string(
                        "a",
                        &crate::kernel::bounds(),
                        &crate::kernel::storage(),
                    )),
                    quantity(1),
                ),
                (
                    crate::kernel::built(filament_exact::Value::string(
                        "b",
                        &crate::kernel::bounds(),
                        &crate::kernel::storage(),
                    )),
                    quantity(second),
                ),
            ],
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        ))
    };
    let types = graph.scope().types();
    assert_eq!(
        crate::kernel::built(on_map.violation(
            &map(4),
            types,
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )),
        Some(vec![PathStep::Index(1)])
    );
    assert_eq!(
        crate::kernel::built(on_map.violation(
            &map(3),
            types,
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )),
        None
    );
}

/// The check of `functions` over a model whose alias `D` of `ms` is bounded
/// `max` `3` (named `Config::D` in source): the refusal and the source text
/// at its region, or `None` when the unit checks.
fn check_against_alias_bound(
    functions: &str,
) -> Option<(fsl_semantics::check::SemanticCheckRefusal, String)> {
    let document = bounded_document(vec![bound("D", "max", "3", &node("D"))], Vec::new());
    check_over(&document, functions)
}

/// [`check_against_alias_bound`] over any `document`.
fn check_over(
    document: &[u8],
    functions: &str,
) -> Option<(fsl_semantics::check::SemanticCheckRefusal, String)> {
    let body = format!("{UNITS}{functions}\n");
    let declarations = admit_and_assemble_with_body(document, &body).expect("assembles");
    let regions = declarations.regions();
    let (text, _) = config_unit_with_profiles(document, "", &body);
    let refusals = match declarations.check(
        CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    ) {
        Ok(_) => return None,
        Err(refusals) => refusals,
    };
    let [refusal] = refusals.as_slice() else {
        panic!("{functions}: one refusal: {refusals:?}");
    };
    let region = regions.refusal_region(refusal).expect("a region");
    let at = text[region.start() as usize..region.end() as usize].to_owned();
    Some((
        refusals
            .into_iter()
            .next()
            .expect("the sole unit-bound refusal"),
        at,
    ))
}

/// FSpec FR-154-AC-31 at one source position: each `accepted` function
/// checks; each `refused` one refuses `ill_typed`/`type-mismatch` at the
/// outermost constant (`4 ms`, `2 ms + 2 ms`, `2 ms * 2`) naming the alias
/// `D`, its constraint `D/max`, `max` and `3`.
fn assert_alias_bound_at(accepted: &[String], refused: &[String]) {
    for function in accepted {
        assert!(
            check_against_alias_bound(function).is_none(),
            "{function}: within the bound checks"
        );
    }
    for (function, constant) in refused.iter().zip(["4 ms", "2 ms + 2 ms", "2 ms * 2"]) {
        let (refusal, at) = check_against_alias_bound(function)
            .unwrap_or_else(|| panic!("{function}: a constant beyond the bound refuses"));
        assert!(
            matches!(refusal.cause.as_ref(), CheckCause::UnitBound {
            member, constraint, keyword: "max", bound, expected }
            if member.package == "example/config-version" && member.node == node("D")
                && constraint.package == "example/config-version" && constraint.node == node("D/max")
                && bound == "3" && expected == "Quantity<ms>[*, 3 ms]"),
            "{function}"
        );
        assert_eq!(refusal.cause.code(), Code::IllTyped, "{function}");
        assert_eq!(
            at, constant,
            "{function}: the refusal lands at the constant"
        );
    }
}

/// FSpec FR-154-AC-31, the `let` position: with `D` an alias of `ms` under
/// `max` `3`, `let x: Config::D = 3 ms` and `4 ms - 2 ms` check; `4 ms`,
/// `2 ms + 2 ms` and `2 ms * 2` refuse at the constant.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_constant_beyond_an_alias_bound_is_refused_in_a_source_let() {
    let function = |written: &str| {
        format!("function f using v(): Config::D pure {{ let x: Config::D = {written} in x }}")
    };
    assert_alias_bound_at(
        &[function("3 ms"), function("4 ms - 2 ms")],
        &[
            function("4 ms"),
            function("2 ms + 2 ms"),
            function("2 ms * 2"),
        ],
    );
}

/// FSpec FR-154-AC-31, the argument position: an argument to the source
/// parameter `q: Config::D`.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_constant_beyond_an_alias_bound_is_refused_as_a_source_argument() {
    let function = |written: &str| {
        format!(
            "function g using v(q: Config::D): Config::D pure {{ q }}\n\
             function f using v(): Config::D pure {{ g({written}) }}"
        )
    };
    assert_alias_bound_at(
        &[function("3 ms"), function("4 ms - 2 ms")],
        &[
            function("4 ms"),
            function("2 ms + 2 ms"),
            function("2 ms * 2"),
        ],
    );
}

/// FSpec FR-154-AC-31, the result position: a function typed `Config::D`
/// whose body is the constant.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_constant_beyond_an_alias_bound_is_refused_as_a_source_result() {
    let function = |written: &str| format!("function f using v(): Config::D pure {{ {written} }}");
    assert_alias_bound_at(
        &[function("3 ms"), function("4 ms - 2 ms")],
        &[
            function("4 ms"),
            function("2 ms + 2 ms"),
            function("2 ms * 2"),
        ],
    );
}

/// FSpec FR-154-AC-31's alias `Level` (here `D`) of `ms` under `min` `0` and
/// `max` `10`, whose operation `measure` modifies `d`, now a required field.
fn level_document(constraints: &[(&str, &str)]) -> Vec<u8> {
    let bounds = constraints
        .iter()
        .map(|(keyword, value)| bound("D", keyword, value, &node("D")))
        .collect();
    level_document_over(bounded_document(bounds, Vec::new()))
}

/// [`level_document`] over an already bounded `document`: `d` and `a` required,
/// a required `o` of `Option<D>`, and `measure` modifying `d`, `ds`, `o` and `a`.
fn level_document_over(document: Vec<u8>) -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(&document).expect("JSON");
    let owner = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|definition| definition["identity"] == node("ConfigVersion"))
        .expect("ConfigVersion");
    owner["operations"][0]["frame"]["modifies"] = json!([
        node("ConfigVersion/d"),
        node("ConfigVersion/ds"),
        node("ConfigVersion/o"),
        node("ConfigVersion/a")
    ]);
    let fields = owner["fields"].as_array_mut().expect("fields");
    for field in fields.iter_mut() {
        if field["name"] == "d" || field["name"] == "a" {
            field["presence"] = json!("required");
            field["multiplicity"]["lower"] = json!(1);
        }
    }
    let mut option = optional_field("ConfigVersion", "o", &node("OptD"));
    option["presence"] = json!("required");
    option["multiplicity"]["lower"] = json!(1);
    fields.push(option);
    let mut option_type =
        crate::model_operations::wire_type(&node("OptD"), "unused", json!({"inner": node("D")}));
    option_type["kind"] = json!("option");
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(option_type);
    serde_json::to_vec(&document).expect("JSON")
}

/// [`level_document`] where `ConfigVersion.d` is a plain `ms` and a second
/// type `Other` has the `D`-typed `d`; `measure` modifies only `Other.d`.
fn other_owner_document() -> Vec<u8> {
    let mut document: Value =
        serde_json::from_slice(&level_document(&[("min", "0"), ("max", "10")])).expect("JSON");
    let types = document["types"].as_array_mut().expect("types");
    let owner = types
        .iter_mut()
        .find(|definition| definition["identity"] == node("ConfigVersion"))
        .expect("ConfigVersion");
    owner["operations"][0]["frame"]["modifies"] = json!([node("Other/d")]);
    for field in owner["fields"].as_array_mut().expect("fields") {
        if field["name"] == "d" {
            field["typeRef"] = json!("ix://filament/unit/ms");
        }
    }
    let mut other_d = optional_field("Other", "d", &node("D"));
    other_d["presence"] = json!("required");
    other_d["multiplicity"]["lower"] = json!(1);
    types.push(crate::model_operations::wire_type(
        &node("Other"),
        "object_type",
        json!({"supertypes": [], "fields": [other_d], "operations": [], "relationships": []}),
    ));
    serde_json::to_vec(&document).expect("JSON")
}

/// Each of `functions` refused at the text `at` under `document`, naming the
/// alias `D` and the bound its `keyword` `value`.
fn assert_refused_at(document: &[u8], functions: &[(String, &str)], keyword: &str, value: &str) {
    for (function, at) in functions {
        let (refusal, found) = check_over(document, function)
            .unwrap_or_else(|| panic!("{function}: a constant beyond the bound refuses"));
        assert_eq!(refusal.cause.code(), Code::IllTyped, "{function}");
        assert_eq!(refusal.cause.cause(), Some("type-mismatch"), "{function}");
        let named = format!("{:?}", refusal.cause);
        for expected in [
            node("D").as_str(),
            &node(&format!("D/{keyword}")),
            &format!("keyword: \"{keyword}\""),
            &format!("bound: \"{value}\""),
        ] {
            assert!(named.contains(expected), "{function}: {expected}: {named}");
        }
        assert_eq!(&found, at, "{function}: the refusal site");
    }
}

/// The three source positions that take a value typed `ty`: a `let`, an
/// argument and a function result, each written `value`.
fn positions(ty: &str, value: &str) -> [String; 3] {
    [
        format!("function f using v(): {ty} pure {{ let x: {ty} = {value} in x }}"),
        format!(
            "function g using v(q: {ty}): {ty} pure {{ q }}\n\
             function f using v(): {ty} pure {{ g({value}) }}"
        ),
        format!("function f using v(): {ty} pure {{ {value} }}"),
    ]
}

/// FSpec FR-154-AC-31: `Sequence<Level>` and `Option<Level>` hold `Level`
/// elements and payloads, so `sequence[5 ms, 11 ms]` refuses at `11 ms` and
/// `Some(11 ms)` at the payload, at each of the three source positions;
/// `sequence[5 ms, 10 ms]` and `Some(10 ms)` check.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_constant_beyond_an_alias_bound_is_refused_inside_a_sequence_or_option() {
    let document = level_document(&[("min", "0"), ("max", "10")]);
    for (ty, within, beyond, at) in [
        (
            "Sequence<Config::D>[0, 4]",
            "sequence[5 ms, 10 ms]",
            "sequence[5 ms, 11 ms]",
            "11 ms",
        ),
        ("Option<Config::D>", "Some(10 ms)", "Some(11 ms)", "11 ms"),
    ] {
        for function in positions(ty, within) {
            assert!(check_over(&document, &function).is_none(), "{function}");
        }
        let refused: Vec<_> = positions(ty, beyond).map(|f| (f, at)).into();
        assert_refused_at(&document, &refused, "max", "10");
    }
}

/// FSpec FR-154-AC-31: `0 ms`, `5 ms` and `10 ms` check at a `Level`
/// position; `-1 ms` refuses at the negation `-1 ms`, not at `1 ms`;
/// `4 ms + 7 ms` at the sum and `2 ms - 3 ms` at the subtraction.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_negation_sum_or_difference_beyond_an_alias_bound_is_refused_at_its_outermost_expression() {
    let document = level_document(&[("min", "0"), ("max", "10")]);
    for within in ["0 ms", "5 ms", "10 ms"] {
        for function in positions("Config::D", within) {
            assert!(check_over(&document, &function).is_none(), "{function}");
        }
    }
    for (beyond, keyword, value) in [
        ("-1 ms", "min", "0"),
        ("4 ms + 7 ms", "max", "10"),
        ("2 ms - 3 ms", "min", "0"),
        ("11 ms", "max", "10"),
    ] {
        let refused: Vec<_> = positions("Config::D", beyond).map(|f| (f, beyond)).into();
        assert_refused_at(&document, &refused, keyword, value);
    }
}

/// FSpec FR-154-AC-31: the refusal names the expected type
/// `Quantity<ms>[0 ms, 10 ms]`.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn the_refusal_of_a_constant_beyond_an_alias_bound_names_the_expected_type() {
    let document = level_document(&[("min", "0"), ("max", "10")]);
    for function in positions("Config::D", "11 ms") {
        let (refusal, _) = check_over(&document, &function).expect("refuses");
        let named = format!("{:?}", refusal.cause);
        assert!(
            named.contains("expected: \"Quantity<ms>[0 ms, 10 ms]\""),
            "{function}: {named}"
        );
    }
}

/// FSpec FR-154-AC-31: with only `min` `0`, `-1 ms` refuses and `1000000 ms`
/// checks; with only `max` `10`, `-1000000 ms` checks and `11 ms` refuses.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn an_alias_with_one_bound_leaves_the_other_end_open() {
    let min_only = level_document(&[("min", "0")]);
    let max_only = level_document(&[("max", "10")]);
    let let_of = |written: &str| positions("Config::D", written)[0].clone();
    assert!(check_over(&min_only, &let_of("1000000 ms")).is_none());
    assert!(check_over(&max_only, &let_of("-1000000 ms")).is_none());
    assert_refused_at(&min_only, &[(let_of("-1 ms"), "-1 ms")], "min", "0");
    assert_refused_at(&max_only, &[(let_of("11 ms"), "11 ms")], "max", "10");
}

/// FSpec FR-154-AC-31: a postcondition assignment `self.d = 11 ms` to the
/// `Level` field `d` refuses at `11 ms`, as does `-1 ms` at the negation and
/// `4 ms + 7 ms` at the sum; `0 ms`, `5 ms` and `10 ms` check; `self.d =
/// 11 ms` where `d` is not modified is a comparison and is not refused.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_constant_beyond_an_alias_bound_is_refused_in_a_postcondition_assignment() {
    let document = level_document(&[("min", "0"), ("max", "10")]);
    let post = |written: &str| {
        format!("post P using v on Config::ConfigVersion::measure {{ self.d = {written} }}")
    };
    for within in ["0 ms", "5 ms", "10 ms"] {
        let held = check_over(&document, &post(within));
        assert!(held.is_none(), "{within}: {held:?}");
    }
    for (beyond, keyword, value) in [
        ("11 ms", "max", "10"),
        ("-1 ms", "min", "0"),
        ("4 ms + 7 ms", "max", "10"),
    ] {
        assert_refused_at(&document, &[(post(beyond), beyond)], keyword, value);
    }
    let comparison = |written: &str| {
        format!("invariant I using v on Config::ConfigVersion at current {{ self.d = {written} }}")
    };
    assert!(check_over(&document, &comparison("11 ms")).is_none());
}

/// FSpec FR-154-AC-31: a bound on an alias gives its type to members of that
/// alias and of its aliases: with `E` an alias of `D` (itself an alias of
/// `ms` under `max` `3`), `4 ms` at an `E` position refuses naming `D`'s
/// constraint, and `3 ms` checks; a bound on `E` too applies as well.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_constant_beyond_a_parent_alias_bound_is_refused_at_a_child_alias_position() {
    let mut document: Value = serde_json::from_slice(&bounded_document(
        vec![bound("D", "max", "3", &node("D"))],
        Vec::new(),
    ))
    .expect("JSON");
    let types = document["types"].as_array_mut().expect("types");
    let mut child = crate::model_operations::wire_type(
        &node("E"),
        "unused",
        json!({"target": node("D"), "constraints": []}),
    );
    child["kind"] = json!("alias");
    types.push(child);
    let document = serde_json::to_vec(&document).expect("JSON");
    for function in positions("Config::E", "3 ms") {
        assert!(check_over(&document, &function).is_none(), "{function}");
    }
    let refused: Vec<_> = positions("Config::E", "4 ms").map(|f| (f, "4 ms")).into();
    assert_refused_at(&document, &refused, "max", "3");
}

/// FSpec FR-154-AC-31: a postcondition conjunct `self.d = 11 ms` is the
/// assignment of the field its operation modifies, owner and name: `measure`
/// modifies `Other.d`, bounded, so `ConfigVersion`'s own unbounded `d` takes
/// `11 ms`.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_postcondition_assignment_binds_the_modified_field_of_its_own_owner() {
    let document = other_owner_document();
    let post = "post P using v on Config::ConfigVersion::measure { self.d = 11 ms }";
    let held = check_over(&document, post);
    assert!(held.is_none(), "{held:?}");
}

/// FSpec FR-154-AC-31: `self.d = 11 ms` is a comparison, not refused, where
/// the operation's frame does not modify `d`, under `or`, `not` and
/// `implies`, and as `self.d < 11 ms`; the same text as a conjunct of a
/// frame that modifies `d` refuses.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_comparison_of_a_bounded_field_is_not_a_postcondition_assignment() {
    let document = level_document(&[("min", "0"), ("max", "10")]);
    let mut unmodified: Value = serde_json::from_slice(&document).expect("JSON");
    let owner = unmodified["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|definition| definition["identity"] == node("ConfigVersion"))
        .expect("ConfigVersion");
    owner["operations"][0]["frame"]["modifies"] = json!([]);
    let unmodified = serde_json::to_vec(&unmodified).expect("JSON");
    let post =
        |body: &str| format!("post P using v on Config::ConfigVersion::measure {{ {body} }}");
    let held = check_over(&unmodified, &post("self.d = 11 ms"));
    assert!(held.is_none(), "frame without d: {held:?}");
    for body in [
        "self.d = 11 ms or self.d = 5 ms",
        "not (self.d = 11 ms)",
        "true implies self.d = 11 ms",
        "self.d < 11 ms",
    ] {
        let held = check_over(&document, &post(body));
        assert!(held.is_none(), "{body}: {held:?}");
    }
    assert_refused_at(
        &document,
        &[(post("self.d = 11 ms and true"), "11 ms")],
        "max",
        "10",
    );
}

/// FSpec FR-154-AC-31: a postcondition assignment of `sequence[5 ms, 11 ms]`
/// to the `Sequence<Level>` field `ds` refuses at `11 ms`, and of
/// `Some(11 ms)` to the `Option<Level>` field `o` at the payload; `5 ms`
/// elements check; the plain `ms` field `a` takes `11 ms`.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_postcondition_assignment_checks_collection_option_and_plain_fields() {
    let document = level_document(&[("min", "0"), ("max", "10")]);
    let post =
        |body: &str| format!("post P using v on Config::ConfigVersion::measure {{ {body} }}");
    for ok in [
        "self.ds = sequence[5 ms, 10 ms]",
        "self.o = Some(10 ms)",
        "self.a = 11 ms",
    ] {
        let held = check_over(&document, &post(ok));
        assert!(held.is_none(), "{ok}: {held:?}");
    }
    assert_refused_at(
        &document,
        &[
            (post("self.ds = sequence[5 ms, 11 ms]"), "11 ms"),
            (post("self.o = Some(11 ms)"), "11 ms"),
        ],
        "max",
        "10",
    );
}

/// FSpec FR-154-AC-31: `5 s` at a `Level` position refuses as FR-142 refuses
/// a unit mismatch, not as a bound.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_constant_of_another_unit_at_an_alias_position_is_a_unit_mismatch() {
    let document = level_document(&[("min", "0"), ("max", "10")]);
    for function in positions("Config::D", "5 s") {
        let (refusal, _) = check_over(&document, &function)
            .unwrap_or_else(|| panic!("{function}: a unit mismatch refuses"));
        assert_eq!(refusal.cause.code(), Code::IllTyped, "{function}");
        assert_eq!(refusal.cause.cause(), Some("type-mismatch"), "{function}");
        assert!(
            !matches!(*refusal.cause, CheckCause::UnitBound { .. }),
            "{function}: refused as a unit mismatch, not as a bound"
        );
    }
}

/// FSpec FR-154-AC-31: a plain `Quantity<ms>` value at a `Level` position is
/// admitted by the checker, as is a `Level` value at a position of the alias
/// `F` of `ms` under `max` `20` (a wider bounded type); a `Level` value reads
/// as `Quantity<ms>`: `self.d + 1 ms` and `convert<Quantity<s>>(self.d)`
/// check.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_bounded_value_and_a_plain_quantity_flow_to_each_other_position() {
    let mut document: Value =
        serde_json::from_slice(&level_document(&[("min", "0"), ("max", "10")])).expect("JSON");
    let mut wider = crate::model_operations::wire_type(
        &node("F"),
        "unused",
        json!({"target": "ix://filament/unit/ms",
            "constraints": [bound("F", "max", "20", &node("F"))]}),
    );
    wider["kind"] = json!("alias");
    document["types"].as_array_mut().expect("types").push(wider);
    let document = serde_json::to_vec(&document).expect("JSON");
    for function in [
        "function f using v(p: Quantity<ms>): Config::D pure { p }",
        "function g using v(q: Config::D): Config::D pure { q }\n\
         function f using v(p: Quantity<ms>): Config::D pure { g(p) }",
        "function f using v(p: Config::D): Config::F pure { p }",
        "function f using v(p: Config::D): Quantity<ms> pure { p + 1 ms }",
        "function f using v(p: Config::D): Quantity<s> pure { convert<Quantity<s>>(p) }",
        "invariant I using v on Config::ConfigVersion at current { self.d + 1 ms > 0 ms }",
        "invariant I using v on Config::ConfigVersion at current \
         { convert<Quantity<s>>(self.d) > 0 s }",
    ] {
        let held = check_over(&document, function);
        assert!(held.is_none(), "{function}: {held:?}");
    }
}

/// FSpec FR-154-AC-31: `min` `5` on `Level` with `max` `3` on `ms` is a
/// conjunction no magnitude satisfies, so every literal at a `Level` position
/// refuses.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn an_unsatisfiable_alias_bound_refuses_every_literal() {
    let document = bounded_document(
        vec![bound("D", "min", "5", &node("D"))],
        vec![bound("ConfigVersion", "max", "3", "ix://filament/unit/ms")],
    );
    for written in ["0 ms", "3 ms", "5 ms", "10 ms"] {
        for function in positions("Config::D", written) {
            let (refusal, at) =
                check_over(&document, &function).unwrap_or_else(|| panic!("{function}: refuses"));
            assert_eq!(refusal.cause.code(), Code::IllTyped, "{function}");
            assert_eq!(at, written, "{function}");
        }
    }
}

/// FSpec FR-154-AC-31: an alias `E` of `D` under `min` `1`, `D` under `max`
/// `3`: at an `E` position `0 ms` refuses naming `E`'s `min`, `4 ms` `D`'s
/// `max`, `2 ms` checks, and the expected type is `Quantity<ms>[1 ms, 3 ms]`.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_child_alias_position_holds_its_own_and_its_parents_bounds() {
    let mut document: Value = serde_json::from_slice(&bounded_document(
        vec![bound("D", "max", "3", &node("D"))],
        Vec::new(),
    ))
    .expect("JSON");
    let mut child = crate::model_operations::wire_type(
        &node("E"),
        "unused",
        json!({"target": node("D"), "constraints": [bound("E", "min", "1", &node("E"))]}),
    );
    child["kind"] = json!("alias");
    document["types"].as_array_mut().expect("types").push(child);
    let document = serde_json::to_vec(&document).expect("JSON");
    for function in positions("Config::E", "2 ms") {
        assert!(check_over(&document, &function).is_none(), "{function}");
    }
    for (written, owner, keyword, value) in [("0 ms", "E", "min", "1"), ("4 ms", "D", "max", "3")] {
        for function in positions("Config::E", written) {
            let (refusal, at) = check_over(&document, &function).expect("refuses");
            let named = format!("{:?}", refusal.cause);
            assert_eq!(at, written, "{function}");
            for expected in [
                format!("ix://example/config-version/{owner}/{keyword}"),
                format!("keyword: \"{keyword}\""),
                format!("bound: \"{value}\""),
                "expected: \"Quantity<ms>[1 ms, 3 ms]\"".to_owned(),
            ] {
                assert!(named.contains(&expected), "{function}: {expected}: {named}");
            }
        }
    }
}

/// FSpec FR-154-AC-31: a map literal checks values against the expected map
/// value type and refuses a value outside that alias's bound at the literal.
#[trace("TC-234", "FSpec-FR-144-AC-35", "FSpec-FR-154-AC-31")]
#[test]
fn a_map_literal_checks_alias_bounds_on_its_values() {
    let valid = "function f using v(): Config::D pure { let m: Map<Integer, Config::D> = map[1 -> 2 ms] in 1 ms }";
    assert!(
        check_against_alias_bound(valid).is_none(),
        "an in-bound map value checks"
    );

    let invalid = "function f using v(): Config::D pure { let m: Map<Integer, Config::D> = map[1 -> 4 ms] in 1 ms }";
    let (refusal, at) = check_against_alias_bound(invalid).expect("out-of-bound value refuses");
    assert_eq!(at, "4 ms");
    assert_eq!(refusal.cause.code(), Code::IllTyped);
    let named = format!("{:?}", refusal.cause);
    for expected in [
        "ix://example/config-version/D/max",
        "keyword: \"max\"",
        "bound: \"3\"",
        "expected: \"Quantity<ms>[*, 3 ms]\"",
    ] {
        assert!(named.contains(expected), "{expected}: {named}");
    }
}

/// FSpec FR-144-AC-35: a duplicate map literal key refuses at the repeated key.
#[trace("TC-189", "FSpec-FR-144-AC-35")]
#[test]
fn a_map_literal_duplicate_key_refuses_at_the_second_key() {
    let function = "function f using v(): Map<Integer, Integer> pure { map[1 -> 2, 1 -> 3] }";
    let (refusal, at) = check_against_alias_bound(function)
        .expect("the repeated key refuses before a map value is built");
    assert_eq!(refusal.cause.code(), Code::IllTyped);
    assert_eq!(refusal.cause.cause(), Some("duplicate-member"));
    assert_eq!(at, "1", "the refusal is located at the repeated key");
}

/// FSpec FR-154-AC-31 item 9, a call argument to a model operation parameter
/// (`A/set`) from a function body: the source has no call of a model operation
/// there (a refinement step row is the form that applies one, covered by the
/// step-row argument test), so `measure(2 ms)`, `Config::measure(2 ms)` and
/// `Config.measure(2 ms)`, with `measure` taking the bounded `D`, each refuse
/// at the check: an unresolved name for the first two, `ill_typed` for the
/// method form. Becomes live when the form is added (QSL-3668).
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn a_call_of_a_model_operation_from_a_function_is_refused_by_the_source_today() {
    let mut document: Value = serde_json::from_slice(&bounded_document(
        vec![bound("D", "max", "3", &node("D"))],
        Vec::new(),
    ))
    .expect("JSON");
    let owner = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|definition| definition["identity"] == node("ConfigVersion"))
        .expect("ConfigVersion");
    owner["operations"][0]["params"][0]["typeRef"] = json!(node("D"));
    let document = serde_json::to_vec(&document).expect("JSON");
    for written in [
        "measure(2 ms)",
        "Config::measure(2 ms)",
        "Config.measure(2 ms)",
    ] {
        let function = format!("function f using v(): Config::D pure {{ {written} }}");
        let (refusal, _) = check_over(&document, &function)
            .unwrap_or_else(|| panic!("{function}: a model operation call refuses"));
        match (written, refusal.cause.as_ref()) {
            ("measure(2 ms)", CheckCause::MissingName(_))
            | ("Config::measure(2 ms)", CheckCause::MissingQualifiedName(_)) => {}
            ("Config.measure(2 ms)", cause @ CheckCause::StateModel(_)) => {
                assert_eq!(cause.code(), Code::IllTyped, "{function}");
            }
            (_, cause) => panic!("{function}: unexpected cause {cause:?}"),
        }
    }
}

/// FSpec FR-154-AC-31: the diagnostic spelling of a bounded quantity is
/// FR-088's, each bound a quantity literal and `*` an absent one. A unit with
/// no declared key spells as the empty text with bare magnitudes; no source
/// form reaches that case and FR-088 does not define it, so it is pinned only
/// as the one function's output.
#[trace("TC-234", "FSpec-FR-154-AC-31")]
#[test]
fn the_bounded_quantity_spelling_covers_a_keyed_and_an_unkeyed_unit() {
    use fsl_semantics::model::spelling::bounded_quantity_spelling;
    let (zero, ten) = (
        crate::kernel::whole(0_i64.into()),
        crate::kernel::whole(10_i64.into()),
    );
    assert_eq!(
        crate::kernel::built(bounded_quantity_spelling(
            "ms",
            Some(&zero),
            Some(&ten),
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )),
        "Quantity<ms>[0 ms, 10 ms]"
    );
    assert_eq!(
        crate::kernel::built(bounded_quantity_spelling(
            "ms",
            None,
            Some(&ten),
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )),
        "Quantity<ms>[*, 10 ms]"
    );
    assert_eq!(
        crate::kernel::built(bounded_quantity_spelling(
            "",
            Some(&zero),
            None,
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )),
        "Quantity<>[0, *]"
    );
}
