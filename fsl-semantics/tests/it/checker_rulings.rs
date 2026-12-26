// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker rulings on recursion-group keying (FR-092-AC-31), navigation and
//! reachability over every relationship-end multiplicity (FR-363-AC-4,
//! FR-363-AC-7, FR-365-AC-3), population forms in a state clause
//! (FR-391-AC-10), a `Clock` function parameter (FR-230-AC-64), rational
//! range proofs (FR-700) and set folds (FR-701).

use std::collections::BTreeSet;

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::node::{NodeKind, Visit};
use filament_exact::{CardinalityBound, CollectionKind, NodeKey, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    ApplicationTerm, Binding, BindingValue, BodyTerm, LeafTerm, LiteralValue, MemberTerm, NodeRef,
    NodeTag, Owner, SemanticCheckRefusal, SemanticGraph,
};
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, Multiplicity, RelationshipDirection, RelationshipEnd,
    RelationshipRecord,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use ix_trace_rs::trace;

use crate::relationship_navigation::{
    check_invariant, key, mult, navigations, object, object_type,
};

use crate::named_population::fixture as population_fixture;

/// Check `body` after a header selecting the value profile as `v` and, when
/// `temporal`, the temporal layer as `t`; no model is selected.
fn check_source(
    temporal: bool,
    body: &str,
) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    let temporal = if temporal {
        "profile t = \"filament.temporal.complete/v1\";\n"
    } else {
        ""
    };
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n{temporal}{body}\n"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "checker-rulings"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = crate::kernel::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        fsl_semantics::model::intake::SelectedModels::default(),
        Vec::new(),
    )
    .expect("the unit assembles");
    declarations.check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    )
}

/// `result` is exactly one refusal with `code` and `cause`.
fn assert_one_refusal(
    result: Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>>,
    what: &str,
    code: Code,
    cause: &str,
) {
    let Err(refusals) = result else {
        panic!("{what} is refused");
    };
    assert_eq!(refusals.len(), 1, "{what}: {refusals:?}");
    assert_eq!(refusals[0].cause.code(), code, "{what}: {refusals:?}");
    assert_eq!(
        refusals[0].cause.cause(),
        Some(cause),
        "{what}: {refusals:?}"
    );
}

fn checks(
    result: Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>>,
    what: &str,
) -> SourceCheckedGraph {
    result.unwrap_or_else(|refusals| panic!("{what} checks: {refusals:?}"))
}

/// FSpec FR-144-AC-36 to AC-40: reject a same-spelled collection binding and
/// literal when both interpretations type-check, while retaining each unique
/// interpretation.
#[trace(
    "FSpec-TC-1320",
    "FSpec-FR-144-AC-36",
    "FSpec-FR-144-AC-37",
    "FSpec-FR-144-AC-38",
    "FSpec-FR-144-AC-39",
    "FSpec-FR-144-AC-40"
)]
#[test]
fn collection_literal_and_index_spelling_collisions_use_type_ambiguity() {
    for function in [
        "function set_collision using v(set: Sequence<Set<Integer>>[1,1]): Set<Integer> pure { set[0] }",
        "function bag_collision using v(bag: Sequence<Bag<Integer>>[1,1]): Bag<Integer> pure { bag[0] }",
        "function ordered_set_collision using v(orderedSet: Sequence<OrderedSet<Integer>>[1,1]): OrderedSet<Integer> pure { orderedSet[0] }",
    ] {
        assert_one_refusal(
            check_source(false, function),
            function,
            Code::IllTyped,
            "ambiguous-literal",
        );
    }

    checks(
        check_source(
            false,
            "function single_index using v(set: Sequence<Integer>[1,1]): Integer pure { set[0] }",
        ),
        "the unique index interpretation",
    );
    checks(
        check_source(
            false,
            "function variable_index using v(set: Sequence<Integer>[1,1], i: Integer[0,0]): Integer pure { set[i] }",
        ),
        "a nonliteral selector with a unique index interpretation",
    );
    checks(
        check_source(
            false,
            "function literal_element_type_failure using v(set: Sequence<Set<Boolean>>[1,1], i: Integer[0,0]): Set<Boolean> pure { set[i] }",
        ),
        "the index interpretation when a selected literal element fails its expected type",
    );
    for function in [
        "function set_literal using v(): Set<Integer> pure { set[1] }",
        "function bag_literal using v(): Bag<Integer> pure { bag[1] }",
        "function ordered_set_literal using v(): OrderedSet<Integer> pure { orderedSet[1] }",
    ] {
        checks(check_source(false, function), function);
    }
}

// ----- FR-092-AC-31: recursion groups are always keyed -----

const TWO_GROUPS: &str = "\
    function a using v(n: Int[0, 100]): Integer pure decreases(n) { if n > 0 then b(n - 1) else 0 }\n\
    function b using v(n: Int[0, 100]): Integer pure decreases(n) { if n > 0 then a(n - 1) else 0 }\n\
    function c using v(n: Int[0, 100]): Integer pure decreases(n) { if n > 0 then d(n - 1) else 0 }\n\
    function d using v(n: Int[0, 100]): Integer pure decreases(n) { if n > 0 then c(n - 1) else 0 }";

/// FR-092-AC-31: two recursion groups with equal bodies check, each keyed
/// apart by declaration identity, and nothing is refused
/// `unknown_required_feature`.
#[trace("TC-1900", "FR-092-AC-31")]
#[test]
fn recursion_group_nodes_are_keyed_apart() {
    let graph = checks(check_source(false, TWO_GROUPS), "two recursion groups");
    let grouped: Vec<_> = graph
        .semantic_graph()
        .nodes()
        .filter_map(|node| {
            node.recursion()
                .map(|group| (node.key(), group.anchor().clone()))
        })
        .collect();
    let groups: BTreeSet<_> = grouped.iter().map(|(_, anchor)| anchor.clone()).collect();
    assert_eq!(groups.len(), 2, "two recursion groups: {grouped:?}");
    let keys: BTreeSet<_> = grouped.iter().map(|(key, _)| key.clone()).collect();
    assert_eq!(
        keys.len(),
        grouped.len(),
        "every grouped node has its own id"
    );
    let functions: BTreeSet<_> = graph
        .semantic_graph()
        .nodes()
        .filter(|node| node.semantic_form() == "recursive_function")
        .filter_map(|node| node.declaration().map(|path| (path.to_vec(), node.key())))
        .collect();
    assert_eq!(
        functions.len(),
        4,
        "four recursive function nodes: {functions:?}"
    );
}

// ----- FR-363-AC-4, FR-363-AC-7, FR-365-AC-3: every end multiplicity -----

fn rel(
    id: &str,
    source: (&str, Option<&str>, Option<Multiplicity>),
    target: (&str, Option<&str>, Option<Multiplicity>),
) -> DomainPackageRecord {
    let end = |(object, role, multiplicity): (&str, Option<&str>, Option<Multiplicity>)| {
        RelationshipEnd {
            type_identity: key(object),
            role: role.map(str::to_owned),
            multiplicity,
        }
    };
    DomainPackageRecord::Relationship(RelationshipRecord::test_support(
        key(&format!("relationship/{}", id.replace('/', "-"))),
        None,
        end(source),
        end(target),
        RelationshipDirection::SourceToTarget,
        false,
    ))
}

fn ordered(lower: u64, upper: Option<u64>, unique: bool) -> Option<Multiplicity> {
    Some(Multiplicity {
        ordered: true,
        unique,
        ..mult(lower, upper)
    })
}

fn non_unique(lower: u64, upper: Option<u64>) -> Option<Multiplicity> {
    Some(Multiplicity {
        unique: false,
        ..mult(lower, upper)
    })
}

/// `Order` with one relationship per destination multiplicity of
/// FR-363-AC-7, `notes` with none, and `Order`-to-`Order` ends for
/// `reaches`.
fn multiplicity_package() -> DomainPackage {
    let one = Some(mult(0, Some(1)));
    let records = vec![
        object_type("Order", &[]),
        object_type("Person", &[]),
        object_type("Step", &[]),
        object_type("Note", &[]),
        rel(
            "Order/watchers",
            ("Order", Some("watchers"), one),
            ("Person", None, Some(mult(0, None))),
        ),
        rel(
            "Order/crowd",
            ("Order", Some("crowd"), one),
            ("Person", None, non_unique(0, None)),
        ),
        rel(
            "Order/steps",
            ("Order", Some("steps"), one),
            ("Step", None, ordered(0, Some(3), true)),
        ),
        rel(
            "Order/queue",
            ("Order", Some("queue"), one),
            ("Step", None, ordered(0, Some(3), false)),
        ),
        rel(
            "Order/ranks",
            ("Order", Some("ranks"), one),
            ("Step", None, ordered(0, None, true)),
        ),
        rel(
            "Order/first",
            ("Order", Some("first"), one),
            ("Step", None, ordered(0, Some(1), true)),
        ),
        rel(
            "Order/notes",
            ("Order", Some("notes"), one),
            ("Note", None, None),
        ),
        rel(
            "Order/later",
            ("Order", Some("later"), one),
            ("Order", None, Some(mult(0, None))),
        ),
        rel(
            "Order/ranked",
            ("Order", Some("ranked"), one),
            ("Order", None, ordered(0, Some(3), true)),
        ),
        rel(
            "Order/bare",
            ("Order", Some("bare"), one),
            ("Order", None, None),
        ),
    ];
    DomainPackage::new(DomainPackageRef::fixture("bundle.orders"), records)
}

fn relationship_key(id: &str) -> DeclarationKey {
    key(&format!("relationship/{}", id.replace('/', "-")))
}

fn collection(kind: CollectionKind, element: ValueType, bound: Option<(u64, u64)>) -> ValueType {
    crate::kernel::collection_type(
        kind,
        element,
        bound.map(|(lower, upper)| CardinalityBound::new(lower, upper).expect("a bound")),
    )
}

/// The collection type a navigation case expects, built from the checked graph.
type ExpectedType = Box<dyn Fn(&SourceCheckedGraph) -> ValueType>;

/// FR-363-AC-7: unbounded and ordered destination ends navigate to the
/// collection types the destination multiplicity gives; none refuses.
#[trace("TC-1901", "FR-363-AC-7")]
#[test]
fn unbounded_and_ordered_ends_navigate_to_their_collection_types() {
    let cases: [(&str, &str, ExpectedType); 6] = [
        (
            "watchers",
            "size(self.watchers) >= 0",
            Box::new(|g| {
                collection(
                    CollectionKind::Set,
                    ValueType::Reference(object(g, "Person")),
                    None,
                )
            }),
        ),
        (
            "crowd",
            "size(self.crowd) >= 0",
            Box::new(|g| {
                collection(
                    CollectionKind::Bag,
                    ValueType::Reference(object(g, "Person")),
                    None,
                )
            }),
        ),
        (
            "steps",
            "size(self.steps) >= 0",
            Box::new(|g| {
                collection(
                    CollectionKind::OrderedSet,
                    ValueType::Reference(object(g, "Step")),
                    Some((0, 3)),
                )
            }),
        ),
        (
            "queue",
            "size(self.queue) >= 0",
            Box::new(|g| {
                collection(
                    CollectionKind::Sequence,
                    ValueType::Reference(object(g, "Step")),
                    Some((0, 3)),
                )
            }),
        ),
        (
            "ranks",
            "size(self.ranks) >= 0",
            Box::new(|g| {
                collection(
                    CollectionKind::OrderedSet,
                    ValueType::Reference(object(g, "Step")),
                    None,
                )
            }),
        ),
        (
            "first",
            "present(self.first)",
            Box::new(|g| crate::kernel::option_type(ValueType::Reference(object(g, "Step")))),
        ),
    ];
    for (role, body, expected) in cases {
        let graph = checks(check_invariant(multiplicity_package(), "Order", body), body);
        let id = format!("Order/{role}");
        assert_eq!(
            navigations(&graph),
            vec![(expected(&graph), relationship_key(&id), role.to_owned())],
            "{body}"
        );
    }
}

/// FR-363-AC-4: an end that declares no multiplicity refuses navigation as a
/// typed semantic refusal, `ill_typed`/`operator-ineligible`, never
/// `unsupported_construct`.
#[trace("TC-1901", "FR-363-AC-4")]
#[test]
fn a_multiplicity_less_end_refuses_as_operator_ineligible() {
    assert_one_refusal(
        check_invariant(multiplicity_package(), "Order", "size(self.notes) >= 0"),
        "size(self.notes) >= 0",
        Code::IllTyped,
        "operator-ineligible",
    );
}

/// FR-365-AC-3: `reaches` over an unbounded, an ordered and a
/// multiplicity-less end of the receiver's own type checks as `Boolean`.
#[trace("TC-1903", "FR-365-AC-3")]
#[test]
fn reaches_admits_every_destination_multiplicity() {
    for end in ["later", "ranked", "bare"] {
        let body = format!("not reaches(self, self, {end})");
        checks(
            check_invariant(multiplicity_package(), "Order", &body),
            &body,
        );
    }
}

// ----- FR-391-AC-10: population forms and seq in a state clause -----

/// FR-391-AC-10: a state clause body may use `seq` and the population forms,
/// and each lowers: checking (which lowers) refuses none of them.
#[trace("TC-1904", "FR-391-AC-10", "FR-139-AC-2")]
#[test]
fn population_forms_and_seq_in_a_state_clause_check_and_lower() {
    for clause in [
        "invariant S using v on M::Counter at current { size(seq(i in 0 .. 2: i)) = 3 }",
        "invariant C using v on M::Counter at current { count(o in M::counters where o.v = 2) <= 3 }",
        "invariant E using v on M::Counter at current { exists(o in M::counters where o.v = 2) or true }",
        "invariant O using v on M::Counter at current { only(o in M::counters where o.v = 2: o.v) = 2 }",
    ] {
        let declarations = format!("bound B on M::counters [3]\n{clause}");
        if let Err(refusals) = population_fixture::check(false, &declarations) {
            panic!("{clause} checks and lowers: {refusals:?}");
        }
    }
}

/// FR-998-AC-1: a population `only` lowers to one catalogued
/// `filament.op.collection.only` application, through
/// `filament.op.collection.filter` when `where` is written.
#[trace("TC-2822", "FR-998-AC-1", "FSpec-TC-1921", "FSpec-FR-322-AC-455")]
#[test]
fn a_population_only_lowers_to_collection_only() {
    fn application_at<'g>(
        graph: &'g SemanticGraph,
        reference: &NodeRef,
        identity: &str,
    ) -> &'g ApplicationTerm {
        let key = reference.admitted().expect("lowered reference is admitted");
        let node = graph.node(key.clone()).expect("reference names a node");
        let BodyTerm::Application(application) = node.body() else {
            panic!("{identity} reference names an application: {node:?}");
        };
        assert_eq!(application.operation.identity(), identity);
        application
    }

    fn assert_counter_population(graph: &SemanticGraph, application: &ApplicationTerm) {
        let [MemberTerm::Leaf(LeafTerm::Reference { target })] = application.arguments.as_slice()
        else {
            panic!("all_instances has one population reference");
        };
        let key = target.admitted().expect("population reference is resolved");
        let population = graph
            .node(key.clone())
            .expect("population reference is admitted");
        assert_eq!(population.node_tag(), NodeTag::Relation);
        assert_eq!(population.semantic_form(), "population");
        let Some(Owner::Model(owner)) = population.owner() else {
            panic!("the population is owned by the selected model");
        };
        assert_eq!(owner.identity(), population_fixture::PACKAGE);
        assert_eq!(owner.node(), population_fixture::ident("counters"));
    }

    fn assert_parameter_name(graph: &SemanticGraph, target: &NodeRef, expected: &str) -> NodeKey {
        let key = target
            .admitted()
            .expect("parameter reference is resolved")
            .clone();
        let parameter = graph.node(key.clone()).expect("parameter node is admitted");
        assert_eq!(parameter.node_tag(), NodeTag::Value);
        assert_eq!(parameter.semantic_form(), "parameter");
        let BodyTerm::Aggregate(aggregate) = parameter.body() else {
            panic!("parameter has a name and level binding");
        };
        let Some(MemberTerm::Binding(name)) = aggregate.members.first() else {
            panic!("parameter starts with a name binding");
        };
        assert_eq!(name.name, "name");
        let BindingValue::Leaf(LeafTerm::Literal {
            value: LiteralValue::Text(name),
            ..
        }) = &name.value
        else {
            panic!("parameter name is a text literal");
        };
        assert_eq!(name, expected);
        key
    }

    fn assert_projection_reads_binder(
        graph: &SemanticGraph,
        projection: &ApplicationTerm,
        expected: &str,
    ) -> NodeKey {
        let [MemberTerm::Leaf(LeafTerm::Reference { target })] = projection.arguments.as_slice()
        else {
            panic!("record.project reads one record value");
        };
        let dereference = application_at(graph, target, "filament.op.model.deref");
        let [MemberTerm::Leaf(LeafTerm::Reference { target })] = dereference.arguments.as_slice()
        else {
            panic!("model.deref reads one reference value");
        };
        assert_parameter_name(graph, target, expected)
    }

    for (domain, filtered) in [("M::counters where o.v = 2", true), ("M::counters", false)] {
        let declarations = format!(
            "bound B on M::counters [3]\ninvariant O using v on M::Counter at current \
             {{ only(o in {domain}: o.v) = 2 }}"
        );
        let checked = population_fixture::check(false, &declarations)
            .unwrap_or_else(|refusals| panic!("{domain}: {refusals:?}"));
        let graph = checked.graph.semantic_graph();
        let identities: Vec<String> = checked
            .graph
            .semantic_graph()
            .nodes()
            .filter_map(|node| match node.body() {
                fsl_semantics::check::BodyTerm::Application(term) => {
                    Some(term.operation.identity().to_owned())
                }
                _ => None,
            })
            .collect();
        let count = |identity: &str| identities.iter().filter(|held| *held == identity).count();
        assert_eq!(
            count("filament.op.collection.only"),
            1,
            "{domain}: {identities:?}"
        );
        assert_eq!(
            count("filament.op.collection.filter"),
            usize::from(filtered),
            "{domain}: {identities:?}"
        );
        assert_eq!(
            count("filament.op.model.all_instances"),
            1,
            "{domain}: {identities:?}"
        );
        let only_nodes: Vec<_> = graph
            .nodes()
            .filter_map(|node| match node.body() {
                BodyTerm::Application(application)
                    if application.operation.identity() == "filament.op.collection.only" =>
                {
                    Some(application)
                }
                _ => None,
            })
            .collect();
        let [only] = only_nodes.as_slice() else {
            panic!("one collection.only node: {domain}: {identities:?}");
        };
        let result_type = only
            .result_type
            .admitted()
            .expect("the only result type is resolved");
        assert_eq!(
            only.operation.member(),
            Some(&fsl_semantics::value::Member::TypeArgument {
                declaration: result_type.clone(),
                alias: None,
            }),
            "the member names the selected value type"
        );
        let [MemberTerm::Leaf(LeafTerm::Reference { target: source }), MemberTerm::Binding(Binding {
            name,
            value: BindingValue::Leaf(LeafTerm::Reference { target: value }),
            ..
        })] = only.arguments.as_slice()
        else {
            panic!("only has a collection source and one value binder: {domain}");
        };
        assert_eq!(name, "o");
        let source_identity = if filtered {
            "filament.op.collection.filter"
        } else {
            "filament.op.model.all_instances"
        };
        let source_application = application_at(graph, source, source_identity);
        let filter_binder = if filtered {
            let [MemberTerm::Leaf(LeafTerm::Reference { target: population }), MemberTerm::Binding(Binding {
                name: filter_binder,
                value: BindingValue::Leaf(LeafTerm::Reference { target: predicate }),
                ..
            })] = source_application.arguments.as_slice()
            else {
                panic!("filter has a population source and a condition binder");
            };
            assert_eq!(filter_binder, "o");
            let all_instances =
                application_at(graph, population, "filament.op.model.all_instances");
            assert_counter_population(graph, all_instances);

            let predicate = application_at(graph, predicate, "filament.op.integer.eq");
            let [MemberTerm::Leaf(LeafTerm::Reference { target: selected }), MemberTerm::Leaf(LeafTerm::Reference { target: conversion })] =
                predicate.arguments.as_slice()
            else {
                panic!("filter predicate shape: {predicate:#?}");
            };
            let conversion = application_at(graph, conversion, "filament.op.numeric.narrow");
            let [MemberTerm::Leaf(LeafTerm::Reference { target: literal })] =
                conversion.arguments.as_slice()
            else {
                panic!("numeric.narrow converts one literal");
            };
            let literal = graph
                .node(literal.admitted().unwrap().clone())
                .expect("integer literal node is admitted");
            let BodyTerm::Leaf(LeafTerm::Literal {
                value: LiteralValue::Integer(expected),
                ..
            }) = literal.body()
            else {
                panic!("filter predicate narrows an integer literal");
            };
            assert_eq!(crate::kernel::integer_text(expected), "2");
            let selected = application_at(graph, selected, "filament.op.record.project");
            let Some(fsl_semantics::value::Member::Field { name, .. }) =
                selected.operation.member()
            else {
                panic!("filter predicate projects a model field");
            };
            assert_eq!(name.as_str(), "v");
            Some(assert_projection_reads_binder(graph, selected, "o"))
        } else {
            assert_counter_population(graph, source_application);
            None
        };
        let value_application = application_at(graph, value, "filament.op.record.project");
        let Some(fsl_semantics::value::Member::Field { name, .. }) =
            value_application.operation.member()
        else {
            panic!("the selected expression projects a model field");
        };
        assert_eq!(name.as_str(), "v");
        let value_binder = assert_projection_reads_binder(graph, value_application, "o");
        if let Some(filter_binder) = filter_binder {
            assert_eq!(
                value_binder, filter_binder,
                "filter and selected value use the only binder"
            );
        }
        assert_eq!(
            value_application.result_type, only.result_type,
            "the result type names the type of the selected expression"
        );
    }
}

// ----- FR-230-AC-64: a Clock parameter of a function -----

const CLOCK_FUNCTIONS: &str = "dimension Time;\nunit ms : Time = rational(1, 1);\n\
    function f using v(c: Clock): Boolean pure { true }\n\
    predicate near using v(c: Clock, b: Quantity<ms>): Boolean { c <= b }";

/// FR-230-AC-64: under the temporal layer a `Clock` parameter makes a
/// clock-reading declaration and nothing is refused `not-yet-implemented`.
#[trace("TC-1905", "FR-230-AC-64")]
#[test]
fn a_clock_parameter_checks_under_the_temporal_layer() {
    checks(
        check_source(true, CLOCK_FUNCTIONS),
        "Clock parameters under the temporal layer",
    );
}

/// FR-230-AC-64: without the temporal layer each `Clock` parameter refuses
/// from the facet gate, `unsupported_construct`/`declaration-form`.
#[trace("TC-1905", "FR-230-AC-64")]
#[test]
fn a_clock_parameter_without_the_temporal_layer_is_gated() {
    let Err(refusals) = check_source(false, CLOCK_FUNCTIONS) else {
        panic!("the facet gate refuses each Clock parameter");
    };
    assert!(!refusals.is_empty());
    for refusal in &refusals {
        assert_eq!(
            refusal.cause.code(),
            Code::UnsupportedConstruct,
            "{refusal:?}"
        );
        assert_eq!(
            refusal.cause.cause(),
            Some("declaration-form"),
            "{refusal:?}"
        );
    }
}

// ----- FR-700: rational ranges by the FR-146 interval rule -----

const R9: &str = "Rational[1, 9; 1, 9]";

/// FR-700-AC-1 and AC-3: positive products and sums are admitted into the
/// exact normalized intervals.
#[trace("TC-1906", "FR-700-AC-1", "FR-700-AC-3")]
#[trace("FSpec-TC-1403", "FSpec-FR-146-AC-19")]
#[test]
fn rational_products_and_sums_meet_their_normalized_intervals() {
    for body in [
        format!("function f using v(a: {R9}, b: {R9}): Rational[1, 81; 1, 81] pure {{ a * b }}"),
        format!("function f using v(a: {R9}): Rational[1, 81; 1, 81] pure {{ a * a }}"),
        format!("function g using v(a: {R9}, b: {R9}): Rational[1, 162; 1, 81] pure {{ a + b }}"),
    ] {
        checks(check_source(false, &body), &body);
    }
}

/// FR-700-AC-2 and AC-3: a result type narrower than the normalized
/// intervals refuses `undefined_expression`/`unproved-range`.
#[trace("TC-1906", "FR-700-AC-2", "FR-700-AC-3")]
#[trace("FSpec-TC-1403", "FSpec-FR-146-AC-19")]
#[test]
fn narrower_rational_results_refuse_unproved_range() {
    for body in [
        format!("function f using v(a: {R9}, b: {R9}): Rational[1, 80; 1, 81] pure {{ a * b }}"),
        format!("function f using v(a: {R9}, b: {R9}): Rational[1, 81; 1, 80] pure {{ a * b }}"),
        format!("function g using v(a: {R9}, b: {R9}): Rational[1, 161; 1, 81] pure {{ a + b }}"),
    ] {
        assert_one_refusal(
            check_source(false, &body),
            &body,
            Code::UndefinedExpression,
            "unproved-range",
        );
    }
}

// ----- FR-701: set and bag fold step catalog -----

const FOLD_TYPES: &str = "type I = Integer;\ntype B = Boolean;\ntype R = Rational[0, 4; 1, 2];\n\
    function add using v(a: I, b: I): I pure { a + b }";

/// FR-701-AC-1 and AC-2: catalog steps over a set check, whatever the
/// element type; subtraction over a sequence checks.
#[trace("TC-1907", "FR-701-AC-1", "FR-701-AC-2")]
#[test]
fn catalog_steps_over_a_set_check() {
    for function in [
        "function p using v(s: Set<Int[0, 9]>[0, 5]): I pure { fold<I>(acc, x in s: acc + convert<I>(x), identity: 0) }",
        "function q using v(s: Set<Int[0, 9]>[0, 5]): I pure { fold<I>(acc, x in s: convert<I>(x) * acc, identity: 1) }",
        "function r using v(t: Set<Boolean>[0, 2]): B pure { fold<B>(acc, x in t: acc and x, identity: true) }",
        "function w using v(q: Sequence<Int[0, 9]>[0, 5]): I pure { fold<I>(acc, x in q: acc - convert<I>(x), identity: 0) }",
    ] {
        let body = format!("{FOLD_TYPES}\n{function}");
        checks(check_source(false, &body), function);
    }
}

/// FR-701-AC-2: a set step outside the catalog refuses
/// `ill_typed`/`operator-ineligible`.
#[trace("TC-1907", "FR-701-AC-2")]
#[test]
fn set_steps_outside_the_catalog_refuse() {
    for function in [
        "function p using v(s: Set<Int[0, 9]>[0, 5]): I pure { fold<I>(acc, x in s: acc - convert<I>(x), identity: 0) }",
        "function q using v(s: Set<Int[0, 9]>[0, 5]): I pure { fold<I>(acc, x in s: add(acc, convert<I>(x)), identity: 0) }",
        "function r using v(r: Set<Rational[0, 1; 1, 2]>[0, 2]): R pure { fold<R>(acc, x in r: acc + x, identity: rational(0, 1)) }",
    ] {
        let body = format!("{FOLD_TYPES}\n{function}");
        assert_one_refusal(
            check_source(false, &body),
            function,
            Code::IllTyped,
            "operator-ineligible",
        );
    }
}

/// FR-701-AC-2: a user-defined `min` call cannot be shadowed by the set-fold
/// catalog's intrinsic min operation.
#[trace("TC-1907", "FR-701-AC-2")]
#[test]
fn user_min_is_not_hidden_by_set_fold_catalog() {
    let declarations = format!(
        "{FOLD_TYPES}\ntype BI = Int[0, 9];\n\
         function min using v(a: BI, b: BI): BI pure {{ if a < 5 then a else b }}"
    );
    let function = "function g using v(s: Set<Int[0, 9]>[0, 3]): BI pure { fold<BI>(acc, x in s: min(acc, x), identity: 9) }";
    let body = format!("{declarations}\n{function}");

    assert_one_refusal(
        check_source(false, &body),
        function,
        Code::AmbiguousDeclaration,
        "ambiguous-name",
    );
}

/// FR-701-AC-3: min/max over ordered bounded values is catalogued for sets and bags.
#[trace("TC-1907", "FR-701-AC-3")]
#[test]
fn bounded_min_max_folds_and_reductions_check() {
    let declarations = format!("{FOLD_TYPES}\ntype BI = Int[0, 9];");
    for function in [
        "function imin using v(i: Set<Int[0, 9]>[0, 3]): BI pure { fold<BI>(acc, x in i: min(acc, x), identity: 9) }",
        "function imax using v(i: Set<Int[0, 9]>[0, 3]): BI pure { fold<BI>(acc, x in i: max(acc, x), identity: 0) }",
        "function rmin using v(r: Bag<Rational[0, 4; 1, 2]>[0, 3]): R pure { fold<R>(acc, x in r: min(acc, x), identity: rational(4, 1)) }",
        "function rmax using v(r: Bag<Rational[0, 4; 1, 2]>[0, 3]): R pure { fold<R>(acc, x in r: max(acc, x), identity: rational(0, 1)) }",
        "function rrmin using v(r: Bag<Rational[0, 4; 1, 2]>[1, 3]): R pure { reduce<R>(acc, x in r: min(acc, x)) }",
        "function rrmax using v(r: Bag<Rational[0, 4; 1, 2]>[1, 3]): R pure { reduce<R>(acc, x in r: max(acc, x)) }",
        "function irmin using v(i: Set<Int[0, 9]>[1, 3]): BI pure { reduce<BI>(acc, x in i: min(acc, x)) }",
        "function irmax using v(i: Set<Int[0, 9]>[1, 3]): BI pure { reduce<BI>(acc, x in i: max(acc, x)) }",
    ] {
        let body = format!("{declarations}\n{function}");
        checks(check_source(false, &body), function);
    }
}

/// FR-701-AC-3: min and max accept same-typed element expressions and
/// contextual numeric literals as the non-accumulator operand.
#[trace("TC-1907", "FR-701-AC-3")]
#[test]
fn min_max_fold_accepts_typed_elements_and_literals() {
    let declarations = format!("{FOLD_TYPES}\ntype BI = Int[0, 9];\nrecord Row {{ amount: BI; }}");
    for function in [
        "function min_field using v(s: Set<Row>[0, 3]): BI pure { fold<BI>(acc, x in s: min(acc, x.amount), identity: 9) }",
        "function max_field using v(s: Bag<Row>[0, 3]): BI pure { fold<BI>(acc, x in s: max(x.amount, acc), identity: 0) }",
        "function min_literal using v(s: Set<BI>[0, 3]): BI pure { fold<BI>(acc, x in s: min(acc, 5), identity: 9) }",
        "function max_literal using v(s: Bag<BI>[0, 3]): BI pure { fold<BI>(acc, x in s: max(acc, 5), identity: 0) }",
    ] {
        let body = format!("{declarations}\n{function}");
        checks(check_source(false, &body), function);
    }
}

/// FR-701-AC-3: min/max reject unordered accumulators and mismatched values.
#[trace("TC-1907", "FR-701-AC-3")]
#[test]
fn min_max_refuse_unordered_or_mismatched_types() {
    let function = "function p using v(s: Set<Boolean>[0, 2]): B pure { fold<B>(acc, x in s: min(acc, x), identity: true) }";
    let body = format!("{FOLD_TYPES}\n{function}");
    assert_one_refusal(
        check_source(false, &body),
        function,
        Code::IllTyped,
        "operator-ineligible",
    );

    let function = "function pmax using v(s: Set<Boolean>[0, 2]): B pure { fold<B>(acc, x in s: max(acc, x), identity: true) }";
    let body = format!("{FOLD_TYPES}\n{function}");
    assert_one_refusal(
        check_source(false, &body),
        function,
        Code::IllTyped,
        "operator-ineligible",
    );

    let function = "function q using v(s: Bag<Int[0, 9]>[0, 3]): R pure { fold<R>(acc, x in s: min(acc, x), identity: rational(0, 1)) }";
    let body = format!("{FOLD_TYPES}\n{function}");
    assert_one_refusal(
        check_source(false, &body),
        function,
        Code::IllTyped,
        "type-mismatch",
    );

    let function = "function r using v(s: Bag<Rational[0, 4; 1, 2]>[0, 3]): R pure { fold<R>(acc, x in s: min(acc, x), identity: 0) }";
    let body = format!("{FOLD_TYPES}\n{function}");
    assert_one_refusal(
        check_source(false, &body),
        function,
        Code::IllTyped,
        "type-mismatch",
    );
}

/// FR-488-AC-29 (TC-3082): `seq` and the population forms of a state clause
/// refuse a binder in the reserved slot form at the binder identifier.
#[trace("TC-3082", "FR-488-AC-29")]
#[test]
fn a_state_clause_binder_in_the_reserved_slot_form_is_refused_at_the_identifier() {
    for clause in [
        "invariant S using v on M::Counter at current { size(seq(op_sa in 0 .. 2: op_sa)) = 3 }",
        "invariant C using v on M::Counter at current { count(op_sa in M::counters where op_sa.v = 2) <= 3 }",
        "invariant E using v on M::Counter at current { exists(op_sa in M::counters where op_sa.v = 2) or true }",
    ] {
        let declarations = format!("bound B on M::counters [3]\n{clause}");
        let (code, cause, at) = population_fixture::refused(false, &declarations);
        assert_eq!(
            (code.as_str(), cause.as_str(), at.as_str()),
            (Code::AmbiguousDeclaration.as_str(), "ambiguous-name", "op_sa"),
            "{clause}"
        );
    }
}

// ----- FR-016-AC-11: a quantifier binder over a function parameter -----

/// FR-016-AC-11 (TC-3083 step 12): bare `x` in the predicate reads the
/// quantifier binder, not the same-named function parameter, while a name
/// that is already an active binder, or a repeated parameter, is refused.
#[trace("TC-3083", "FR-016-AC-11")]
#[test]
fn a_quantifier_binder_shadows_the_same_named_function_parameter() {
    let graph = checks(
        check_source(
            false,
            "function f using v(x: Integer, s: Sequence<Integer>[0,3]): Boolean pure { forall(x in s: x = 0) }",
        ),
        "a binder named like a parameter",
    );
    let identity = graph.function_identity("f").expect("f is declared");
    let body = graph
        .checked()
        .functions()
        .function_by_identity(&identity)
        .expect("f has a checked body")
        .body();
    let NodeKind::Query {
        visit: Visit::Forall,
        slot,
        source,
        body: predicate,
        ..
    } = body.kind()
    else {
        panic!("a universal quantifier: {:?}", body.kind());
    };
    // Slot 0 is the parameter `x`, slot 1 the parameter `s`.
    assert_eq!(*slot, 2, "the binder has its own slot");
    assert!(matches!(body.at(*source).kind(), NodeKind::Local(1)));
    let operands = body.at(*predicate).children();
    assert!(
        matches!(operands[0].kind(), NodeKind::Local(2)),
        "bare x reads the binder: {:?}",
        operands[0].kind()
    );

    for (what, function) in [
        (
            "a nested quantifier binder over an active binder",
            "function f using v(x: Integer, s: Sequence<Integer>[0,3]): Boolean pure { forall(x in s: forall(x in s: x = 0)) }",
        ),
        (
            "a let over an active binder",
            "function f using v(x: Integer, s: Sequence<Integer>[0,3]): Boolean pure { forall(x in s: let x = 1 in x = 1) }",
        ),
        (
            "a repeated parameter name",
            "function f using v(x: Integer, x: Integer): Boolean pure { x = 0 }",
        ),
    ] {
        assert_one_refusal(
            check_source(false, function),
            what,
            Code::AmbiguousDeclaration,
            "ambiguous-name",
        );
    }
}
