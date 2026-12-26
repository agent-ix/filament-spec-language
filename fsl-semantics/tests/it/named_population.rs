// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-391 (TC-1076): a state clause or a `holds` atom names a domain-package
//! population `M::P`, as the operand of `allInstances` or `lookup` or as the
//! domain of a quantifier or population form; the S3 half. The S6a
//! evaluation, the footprint and the emission refusal are in `fsl-eval`'s
//! `named_population`.

use filament_checked::model::observation::Observation;
use filament_checked::node::{NodeKind, Visit};
use filament_checked::CheckedNode;
use filament_exact::{CardinalityBound, CollectionKind, ValueType};
use filament_semantic_value::bound::DomainKey;
use fsl_foundation::bound::DomainKind;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{BodyTerm, LeafTerm, LiteralValue, NodeTag};
use fsl_semantics::family::ClaimExtent;
use ix_trace_rs::trace;

#[path = "../support/named_population.rs"]
pub(crate) mod fixture;

use fixture::{checked, key, refused};

const ROOM: &str = "pre Room using v on M::Counter::bump { \
                    forall(o in allInstances<M::Counter>(M::counters) : o.v < 2) }";
const CAP: &str = "invariant Cap using v on M::Counter at current { \
                   forall(o in allInstances<M::Counter>(M::counters) : o.v < 4) }";
const BOUND: &str = "bound B on M::counters [3]";

/// Every node of `root`, the root first.
fn nodes(root: CheckedNode<'_>) -> Vec<CheckedNode<'_>> {
    let mut found = Vec::new();
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        pending.extend(node.children());
        found.push(node);
    }
    found
}

/// The `allInstances` node of the clause `name` whose operand is a named
/// population, and that operand.
fn named_query<'g>(
    graph: &'g SourceCheckedGraph,
    name: &str,
) -> (CheckedNode<'g>, CheckedNode<'g>) {
    let clause = graph.checked().state_clause(name).expect("the clause");
    nodes(clause.body().root())
        .into_iter()
        .find_map(|node| match node.kind() {
            NodeKind::AllInstances { population }
                if matches!(
                    node.at(*population).kind(),
                    NodeKind::NamedPopulation { .. }
                ) =>
            {
                Some((node, node.at(*population)))
            }
            _ => None,
        })
        .expect("an allInstances over a named population")
}

/// The `Counter` reference type: the one member type of `counters`, as the
/// clause `name`'s named operand carries it.
fn counter(graph: &SourceCheckedGraph, name: &str) -> ValueType {
    let (_, operand) = named_query(graph, name);
    let NodeKind::NamedPopulation { members, .. } = operand.kind() else {
        unreachable!("a named population");
    };
    let [member] = &members[..] else {
        panic!("one member type: {members:?}");
    };
    ValueType::Reference(member.clone())
}

fn set_of(element: ValueType, maximum: Option<u64>) -> ValueType {
    crate::kernel::collection_type(
        CollectionKind::Set,
        element,
        maximum.map(|maximum| CardinalityBound::new(0, maximum).expect("a bound")),
    )
}

/// Every observation the clause `name`'s reads take.
fn observations(graph: &SourceCheckedGraph, name: &str) -> Vec<Observation> {
    graph
        .checked()
        .state_clause(name)
        .expect("the clause")
        .reads()
        .map(|(_, observation)| observation)
        .collect()
}

/// The unbounded domains of the claim record of the node `identity` at
/// `claim`.
fn domains(
    graph: &SourceCheckedGraph,
    identity: filament_exact::NodeKey,
    claim: &filament_exact::Origin,
) -> Vec<(DomainKey, DomainKind)> {
    let node = identity;
    let (_, record) = graph
        .requirements()
        .iter()
        .find(|(key, _)| *key.node() == node && key.origin() == claim)
        .expect("the clause's claim record");
    match record.requirements().extent() {
        ClaimExtent::Unbounded(domains) => domains
            .iter()
            .map(|(key, kind)| (key.clone(), kind))
            .collect(),
        ClaimExtent::Bounded => Vec::new(),
    }
}

/// The population domains of the state clause `name`'s claim record.
fn clause_domains(graph: &SourceCheckedGraph, name: &str) -> Vec<DomainKey> {
    let clause = graph.checked().state_clause(name).expect("the clause");
    domains(graph, clause.identity().clone(), clause.claim())
        .into_iter()
        .filter(|(_, kind)| *kind == DomainKind::Population)
        .map(|(key, _)| key)
        .collect()
}

/// The record key of the population `name` of `M`.
fn population(graph: &SourceCheckedGraph, name: &str) -> DomainKey {
    graph
        .population_domain(
            &crate::kernel::identifier("M").expect("an identifier"),
            &crate::kernel::identifier(name).expect("an identifier"),
        )
        .expect("keyed")
        .expect("the population resolves")
}

/// TC-1076 rows 1 and 2 (FR-391-AC-1): `Room` checks as a `Precondition`,
/// the operand typed `Population<Counter>`, the result `Set<Reference<Counter>>`
/// and every read at `pre`; `Cap` reads at `current`.
#[trace("TC-1076", "FR-391-AC-1", "FSpec-TC-198", "FSpec-FR-153-AC-12")]
#[test]
fn a_precondition_and_an_invariant_name_a_population_as_an_operand() {
    let graph = checked(false, &format!("{ROOM}\n{CAP}")).graph;
    let room = graph.checked().state_clause("Room").expect("Room");
    assert_eq!(
        room.kind(),
        filament_semantic_value::temporal::StateClauseKind::Precondition
    );
    let (query, operand) = named_query(&graph, "Room");
    assert_eq!(operand.value_type(), &ValueType::Population(None));
    let NodeKind::NamedPopulation { population, .. } = operand.kind() else {
        unreachable!("a named population");
    };
    assert_eq!(population, &key("counters"));
    assert_eq!(query.value_type(), &set_of(counter(&graph, "Room"), None));
    let reads = observations(&graph, "Room");
    assert!(!reads.is_empty());
    assert!(
        reads.iter().all(|read| *read == Observation::Pre),
        "{reads:?}"
    );
    let reads = observations(&graph, "Cap");
    assert!(!reads.is_empty());
    assert!(
        reads.iter().all(|read| *read == Observation::Current),
        "{reads:?}"
    );
}

/// TC-1076 row 3 (FR-391-AC-2): `M::nothing` as the operand refuses
/// `missing_declaration`/`missing-name`; an alias `M` that is also an enum
/// name refuses `ambiguous_declaration`/`ambiguous-name` at the name.
#[trace("TC-1076", "FR-391-AC-2", "FSpec-TC-198", "FSpec-FR-153-AC-13")]
#[test]
fn an_unknown_population_or_an_alias_that_is_also_an_enum_refuses() {
    let (code, cause, at) = refused(
        false,
        "pre Room using v on M::Counter::bump { \
         forall(o in allInstances<M::Counter>(M::nothing) : o.v < 2) }",
    );
    assert_eq!(
        (code.as_str(), cause.as_str()),
        ("missing_declaration", "missing-name")
    );
    assert_eq!(at, "nothing");
    // The domain of a population form, located at its second segment too
    // (SR-12229 FND-008), in a state clause and in a function body.
    for (declaration, segment) in [
        (
            "invariant N using v on M::Counter at current { count(o in M::nothing where true) = 0 }",
            "nothing",
        ),
        (
            "function F using v(): Boolean pure { count(o in M::counters where true) = 0 }",
            "counters",
        ),
    ] {
        let (code, cause, at) = refused(false, declaration);
        assert_eq!(
            (code.as_str(), cause.as_str()),
            ("missing_declaration", "missing-name"),
            "{declaration}"
        );
        assert_eq!(at, segment, "{declaration}");
    }
    let (code, cause, at) = refused(false, &format!("enum M {{ a, b }}\n{ROOM}"));
    assert_eq!(
        (code.as_str(), cause.as_str()),
        ("ambiguous_declaration", "ambiguous-name")
    );
    assert_eq!(at, "M::counters");
}

/// TC-1076 row 4 (FR-391-AC-3): a population is no value: compared, bound
/// by `let`, measured by `size` or returned as the body it refuses
/// `ill_typed`/`operator-ineligible` at the name; `M::Counter` names a type,
/// so as a value it refuses `missing_declaration`/`missing-name`.
#[trace("TC-1076", "FR-391-AC-3", "FSpec-TC-198", "FSpec-FR-153-AC-13")]
#[test]
fn a_population_as_a_value_refuses_as_operator_ineligible() {
    let clause = |body: &str| format!("invariant V using v on M::Counter at current {{ {body} }}");
    for body in [
        "M::counters = M::counters",
        "let q = M::counters in size(allInstances<M::Counter>(q)) = 0",
        "size(M::counters) = 0",
        "M::counters",
    ] {
        let (code, cause, at) = refused(false, &clause(body));
        assert_eq!(
            (code.as_str(), cause.as_str()),
            ("ill_typed", "operator-ineligible"),
            "{body}"
        );
        assert_eq!(at, "M::counters", "{body}");
    }
    let (code, cause, at) = refused(false, &clause("M::Counter = M::Counter"));
    assert_eq!(
        (code.as_str(), cause.as_str()),
        ("missing_declaration", "missing-name")
    );
    assert_eq!(at, "Counter");
}

/// TC-1076 rows 5 and 6 (FR-391-AC-4): with `bound B on M::counters [3]` the
/// operand is `Population<Counter>[3]`, the result `Set<Reference<Counter>>[0,3]`
/// and `counters` a bounded domain; with `archive` a clause on `M::Counter`
/// is ambiguous at its `on` whichever population it names; a clause on
/// `M::Widget` naming `M::counters` records `widgets` and `counters`.
#[trace("TC-1076", "FR-391-AC-4", "FSpec-TC-198", "FSpec-FR-153-AC-12")]
#[test]
fn a_bound_names_a_bounded_domain_and_a_named_population_is_a_domain() {
    let unbounded = checked(false, ROOM).graph;
    assert_eq!(
        clause_domains(&unbounded, "Room"),
        [population(&unbounded, "counters")]
    );
    let graph = checked(false, &format!("{BOUND}\n{ROOM}")).graph;
    let (query, operand) = named_query(&graph, "Room");
    assert_eq!(operand.value_type(), &ValueType::Population(Some(3)));
    assert_eq!(
        query.value_type(),
        &set_of(counter(&graph, "Room"), Some(3))
    );
    assert!(
        clause_domains(&graph, "Room").is_empty(),
        "the bounded counters is no unbounded domain"
    );
    let room = graph.checked().state_clause("Room").expect("Room");
    let [bound] = room.population_bounds() else {
        panic!("one bound: {:?}", room.population_bounds());
    };
    assert_eq!((bound.label.as_str(), bound.maximum), ("B", 3));

    for name in ["M::counters", "M::archive"] {
        let declaration = format!(
            "pre Room using v on M::Counter::bump {{ \
             forall(o in allInstances<M::Counter>({name}) : o.v < 2) }}"
        );
        let (code, cause, at) = refused(true, &declaration);
        assert_eq!(
            (code.as_str(), cause.as_str()),
            ("ambiguous_declaration", "ambiguous-name"),
            "{name}"
        );
        assert_eq!(at, "M::Counter", "{name}");
    }

    let graph = checked(
        false,
        "pre Grow using v on M::Widget::grow { \
         forall(o in allInstances<M::Counter>(M::counters) : true) }",
    )
    .graph;
    let mut found = clause_domains(&graph, "Grow");
    found.sort();
    let mut expected = vec![
        population(&graph, "widgets"),
        population(&graph, "counters"),
    ];
    expected.sort();
    assert_eq!(found, expected);
}

/// TC-1076 row 8, S3 half (FR-391-AC-6): with `archive`, two preconditions
/// that differ only in the population they name check to two different
/// terms, each carrying its own population's declaration key.
#[trace("TC-1076", "FR-391-AC-6")]
#[test]
fn two_populations_of_one_type_check_to_two_terms() {
    let graph = checked(
        true,
        "pre A using v on M::Widget::grow { \
         forall(o in allInstances<M::Counter>(M::counters) : true) }\n\
         pre B using v on M::Widget::grow { \
         forall(o in allInstances<M::Counter>(M::archive) : true) }",
    )
    .graph;
    let key_of = |name: &str| {
        let (_, operand) = named_query(&graph, name);
        let NodeKind::NamedPopulation { population, .. } = operand.kind() else {
            unreachable!("a named population");
        };
        population.clone()
    };
    assert_eq!(key_of("A"), key("counters"));
    assert_eq!(key_of("B"), key("archive"));
    let identity = |name: &str| {
        graph
            .checked()
            .state_clause(name)
            .expect("the clause")
            .identity()
    };
    assert_ne!(identity("A"), identity("B"));
}

/// The type of the first `count` query of the clause `name`.
fn count_type(graph: &SourceCheckedGraph, name: &str) -> ValueType {
    let clause = graph.checked().state_clause(name).expect("the clause");
    let value_type = nodes(clause.body().root())
        .into_iter()
        .find(|node| {
            matches!(
                node.kind(),
                NodeKind::Query {
                    visit: Visit::Count,
                    ..
                }
            )
        })
        .expect("a count")
        .value_type();
    crate::type_copy(value_type)
}

/// TC-1076 row 9, S3 half (FR-391-AC-7): a population as the domain of a
/// quantifier in a postcondition (read at `post`) and a precondition (read
/// at `pre`), and of `count` in an invariant (typed `Int[0,3]` with the
/// bound, unbounded without it); a temporal `holds` atom ranging over
/// `M::counters` checks with `counters` a domain of its record.
#[trace("TC-1076", "FR-391-AC-7")]
#[test]
fn a_population_is_the_domain_of_a_quantifier_a_count_and_a_holds_atom() {
    const P: &str = "post P using v on M::Counter::bump { forall(o in M::counters : o.v < 2) }";
    const Q: &str = "pre Q using v on M::Counter::bump { exists(o in M::counters : o.v = 2) }";
    const COUNT: &str = "invariant Cap using v on M::Counter at current { \
                         count(o in M::counters where o.v = 0) < 4 }";
    const C: &str = "temporal C using t over (w: M::Watch) clock \"model-steps\" on origin { \
                     eventually holds(forall(x in M::counters : x.v < 2)) }";
    let graph = checked(false, &format!("{BOUND}\n{P}\n{Q}\n{COUNT}")).graph;
    assert_eq!(
        graph.checked().state_clause("P").expect("P").kind(),
        filament_semantic_value::temporal::StateClauseKind::Postcondition
    );
    for (name, observation) in [
        ("P", Observation::Post),
        ("Q", Observation::Pre),
        ("Cap", Observation::Current),
    ] {
        let (query, operand) = named_query(&graph, name);
        assert_eq!(
            operand.value_type(),
            &ValueType::Population(Some(3)),
            "{name}"
        );
        assert_eq!(
            query.value_type(),
            &set_of(counter(&graph, name), Some(3)),
            "{name}"
        );
        let reads = observations(&graph, name);
        assert!(
            reads.contains(&observation) && reads.iter().all(|read| *read == observation),
            "{name}: {reads:?}"
        );
    }
    assert_eq!(
        count_type(&graph, "Cap"),
        ValueType::Int(crate::kernel::interval(0_i64.into(), 3_i64.into()).expect("an interval"))
    );
    let unbounded = checked(false, COUNT).graph;
    assert_eq!(count_type(&unbounded, "Cap"), ValueType::Integer);

    let graph = checked(false, C).graph;
    let [clause] = graph.checked().temporal_clauses() else {
        panic!("one temporal clause");
    };
    let found = domains(&graph, clause.identity().clone(), clause.claim());
    let counters = population(&graph, "counters");
    assert!(
        found
            .iter()
            .any(|(key, kind)| *key == counters && *kind == DomainKind::Population),
        "{found:?}"
    );
}

/// TC-1904 (FR-391-AC-10): a bounded named population and a `where` filter
/// give `sum` the interval `[0, 6]` for a summand in `Int[0, 2]`.
#[trace("TC-1904", "FR-391-AC-10")]
#[test]
fn a_bounded_population_sum_with_where_has_a_proved_range() {
    const SUM: &str = "invariant Sum using v on M::Counter at current { \
                       sum(o in M::counters where o.v = 2: o.v) >= 0 }";
    let graph = checked(false, &format!("{BOUND}\n{SUM}")).graph;
    let clause = graph.checked().state_clause("Sum").expect("Sum");
    let sum = nodes(clause.body().root())
        .into_iter()
        .find(|node| {
            matches!(
                node.kind(),
                NodeKind::Query {
                    visit: Visit::Sum,
                    ..
                }
            )
        })
        .expect("a sum query");
    assert_eq!(
        sum.value_type(),
        &ValueType::Int(crate::kernel::interval(0_i64.into(), 6_i64.into()).expect("an interval"))
    );
}

/// TC-1076 row 10, FR-391-AC-8's function-body case: `M::counters` in a
/// function body names no population, `missing_declaration`/`missing-name`
/// at `counters`. The type-level invariant case has no fixture here (a
/// domain-package clause record). `seq` in an invariant now checks
/// (FR-391-AC-10, `checker_rulings`).
#[trace("TC-1076", "FR-391-AC-8", "FSpec-TC-198", "FSpec-FR-153-AC-13")]
#[test]
fn a_function_body_names_no_population() {
    let (code, cause, at) = refused(
        false,
        "function F using v(): Boolean pure { size(M::counters) = 0 }",
    );
    assert_eq!(
        (code.as_str(), cause.as_str()),
        ("missing_declaration", "missing-name")
    );
    assert_eq!(at, "counters");
}

/// FSpec FR-149-AC-21 (`count`): `count(..)` is an `Integer`, so against an
/// `Int[0, 2]` operand, on either side, it is `ill_typed`/`type-mismatch`
/// without a `convert`.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-21")]
#[test]
fn a_count_against_an_int_operand_is_a_type_mismatch() {
    for comparison in [
        "o.v = count(p in M::counters where true)",
        "count(p in M::counters where true) = o.v",
    ] {
        let declaration = format!(
            "invariant N using v on M::Counter at current {{ \
             forall(o in allInstances<M::Counter>(M::counters) : {comparison}) }}"
        );
        let (code, cause, _) = refused(false, &declaration);
        assert_eq!(
            (code.as_str(), cause.as_str()),
            ("ill_typed", "type-mismatch"),
            "{comparison}"
        );
    }
}

/// The profile selection the protocol `W` needs; it precedes the model.
const PROTOCOL_PROFILE: &str = "profile p = \"filament.protocol.finite-global/v1\";";

/// The protocol `W` over the `Counter` unit, with `extra` in its run.
fn population_protocol(extra: &str) -> String {
    format!(
        "record Ack {{ ok: Boolean; }}\n\
         protocol W using p over (c: M::Counter) on origin {{\n\
         capture n: Integer = size(allInstances<M::Counter>(M::counters));\n\
         capture o: Option<M::Counter> = lookup<M::Counter>(M::counters, c) absent empty;\n\
         role R on M::Counter;\nrole S on M::Counter;\n\
         channel ch from R to S carries Ack ordering unordered delivery exactly-once-premise \
         capacity 2 overflow reject;\n\
         run sequence Main {{\n\
         send Go via ch as (go: Ack) {{ count(x in M::counters where x.v = 0) >= 1 }};\n\
         receive Got via ch of Go as (got: Ack) {{ true }};\n{extra} }}\n\
         finish Done as (d: Boolean) {{ forall(x in M::counters : x.v < 3) }};\n}}"
    )
}

/// FR-391-AC-11 (TC-2832): a protocol capture, a `send` constraint and a
/// `finish` constraint name `M::counters`; a `choice` guard, which bars model
/// state, refuses the read `operator-ineligible`.
#[trace("TC-2832", "FR-391-AC-11", "FR-883-AC-1", "FR-883-AC-2")]
#[test]
fn a_protocol_slot_that_reads_model_state_names_a_population() {
    fixture::check_with_profiles(false, PROTOCOL_PROFILE, &population_protocol(""))
        .unwrap_or_else(|refusals| panic!("the protocol checks: {refusals:?}"));
    let refusals = fixture::check_with_profiles(
        false,
        PROTOCOL_PROFILE,
        &population_protocol(
            "choice Pick by S visible () { \
             case yes when { count(x in M::counters where true) = 0 } sequence Yes { } \
             case no when { true } sequence No { } }",
        ),
    )
    .err()
    .expect("a choice guard that reads model state is refused");
    let [refusal] = &refusals[..] else {
        panic!("one refusal: {refusals:?}");
    };
    let (code, cause, at) = (&refusal.code, &refusal.cause, &refusal.at);
    assert_eq!(
        (code.as_str(), cause.as_str()),
        ("ill_typed", "operator-ineligible")
    );
    assert!(at.contains("M::counters"), "{at}");
}

/// FR-1000-AC-2 (TC-2834): a reference literal types `Reference<M::Counter>`,
/// refuses its unknown type, its non-object type and its empty key, and a
/// barred-slot occurrence stays pending at S3 rather than refusing.
#[trace("TC-2834", "FR-1000-AC-2", "FSpec-TC-965", "FSpec-FR-480-AC-2")]
#[test]
fn a_reference_literal_checks_and_stays_pending_in_a_barred_slot() {
    let protocol = |literal: &str| {
        format!(
            concat!(
                "record Pick {{ target: Reference<M::Counter>; }}\n",
                "protocol L using p over (c: M::Counter) on origin {{\n",
                "role R on M::Counter;\nrole S on M::Counter;\n",
                "channel ch from R to S carries Pick ordering unordered delivery ",
                "exactly-once-premise capacity 2 overflow reject;\n",
                "run sequence Main {{\n",
                "send Go via ch as (go: Pick) {{ go.target = {literal} }};\n",
                "receive Got via ch of Go as (got: Pick) {{ true }};\n",
                "}}\n",
                "finish Done as (d: Boolean) {{ true }};\n",
                "}}"
            ),
            literal = literal
        )
    };
    let check_protocol = |literal: &str| {
        fixture::check_with_profiles(
            false,
            "profile p = \"filament.protocol.finite-global/v1\";",
            &protocol(literal),
        )
    };
    match check_protocol("M::Counter#\"a\"") {
        Ok(_) => {}
        Err(refusals) => panic!("a well-typed reference literal checks: {refusals:?}"),
    }
    for (literal, expected, at) in [
        (
            "M::Nothing#\"a\"",
            ("missing_declaration", "missing-name"),
            "M::Nothing#\"a\"",
        ),
        ("M::Level#\"a\"", ("ill_typed", "type-mismatch"), "M::Level"),
        (
            "M::Counter#\"\"",
            ("invalid_package", "invalid-value"),
            "\"\"",
        ),
    ] {
        let refusals = match check_protocol(literal) {
            Err(refusals) => refusals,
            Ok(_) => panic!("{literal}: expected a refusal"),
        };
        let [refusal] = &refusals[..] else {
            panic!("{literal}: expected one refusal, got {refusals:?}");
        };
        assert_eq!(
            (refusal.code.as_str(), refusal.cause.as_str()),
            expected,
            "{literal}"
        );
        assert_eq!(refusal.at, at, "{literal}");
    }
}

/// FR-1000-AC-3 (TC-2834): S4 lowers aliases of one typed reference literal
/// to the same reference-valued literal term.
#[trace("TC-2834", "FR-1000-AC-3")]
#[test]
fn reference_literal_aliases_share_one_lowered_value_term() {
    let checked = fixture::checked(
        false,
        "model N = \"test/counter\";\n\
         function same_m using v(): Reference<M::Counter> pure { M::Counter#\"a\" }\n\
         function same_n using v(): Reference<N::Counter> pure { N::Counter#\"a\" }",
    );
    let matching: Vec<_> = checked
        .graph
        .semantic_graph()
        .nodes()
        .filter(|node| {
            matches!(
                node.body(),
                BodyTerm::Leaf(LeafTerm::Literal {
                    value: LiteralValue::Reference(value),
                    ..
                }) if value == "61"
            )
        })
        .collect();
    assert_eq!(matching.len(), 1, "one interned literal term");
    assert_eq!(matching[0].node_tag(), NodeTag::Value);
    assert_eq!(matching[0].semantic_form(), "literal");
}
