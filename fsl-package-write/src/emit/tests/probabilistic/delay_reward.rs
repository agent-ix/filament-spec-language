// SPDX-License-Identifier: AGPL-3.0-or-later
mod input_preparation;
mod timed_owner;

use super::*;
pub(in crate::emit::tests) fn delay_package(delay: &str) -> (Vec<u8>, CheckedPackage) {
    let document = super::timed_source::package_units_document();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         model Config = {:?};\n\
         dimension Time;\nunit ms : Time = rational(1, 1);\n\
         time Config dense unit ms;\n\
         {delay}\n",
        config_version_unit::PACKAGE_IDENTITY,
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the delay checks: {refusals:?}"));
    (document, CheckedPackage::link(graph))
}

const DELAYS: [(&str, &str); 4] = [
    ("uniform", "uniform"),
    ("uniform_interval", "uniform[1 ms, 4 ms]"),
    ("exponential", "exponential(rational(1, 2))"),
    ("discrete", "discrete { 1 ms: 90, 3 ms: 10 }"),
];

/// TC-2062 (FR-740-AC-3), FSpec FR-640-AC-2: each family of a checked delay
/// is emitted as one `probabilistic`/`delay_distribution` node with its
/// family, parameters and one `declaration` occurrence at the declaration's
/// label span; the strict reader admits the package and the typed read gives
/// the declaring type, the operation and the family.
#[trace("TC-2062", "FR-740-AC-3")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-2")]
#[test]
pub(super) fn delay_round_trips() {
    let (bounds, storage) = crate::emit::tests::execution();
    for (family, written) in DELAYS {
        let (document, package) =
            delay_package(&format!("delay ConfigVersion::attemptUpdate ~ {written};"));
        let [checked] = package.checked().probabilistic_model().delays() else {
            panic!("one checked delay");
        };
        let (wire, read) = emit_and_read(&package, &document);
        let (admitted, source_map) = admitted_of(read);
        let [node] = super::owners::node_where(&wire, "probabilistic", "delay_distribution")[..]
        else {
            panic!("{family}: one delay_distribution node");
        };
        assert_eq!(
            node["occurrences"],
            json!([{"role": "declaration", "ordinal": 0}])
        );
        let body = node["body"].to_string();
        assert!(body.contains("attemptUpdate"), "{body}");
        assert!(body.contains(&format!("\"{family}\"")), "{body}");
        // FR-640-AC-2's values: each time is a quantity in the node of the unit
        // `ms`, each weight and the rate an exact rational.
        let expected: &[(&str, &str)] = match family {
            "uniform" => &[],
            "uniform_interval" => &[("quantity", "1"), ("quantity", "4")],
            "exponential" => &[("rational", "1/2")],
            _ => &[
                ("quantity", "1"),
                ("rational", "90"),
                ("quantity", "3"),
                ("rational", "10"),
            ],
        };
        let mut found = Vec::new();
        parameter_literals(&node["body"]["members"][3]["value"], &mut found);
        let kinds: Vec<(&str, &str)> = found
            .iter()
            .map(|(kind, value, _)| (kind.as_str(), value.as_str()))
            .collect();
        assert_eq!(kinds, expected, "{family}");
        let unit = package.checker_record().time_sources()[0].unit_node.clone();
        let unit = serde_json::to_value(crate::wire_id::structural_id(&unit))
            .expect("the unit has a wire id");
        for (kind, _, type_id) in &found {
            if kind == "quantity" {
                assert_eq!(*type_id, unit, "{family}: a time is typed by the unit ms");
            }
        }
        let id: CheckedNodeId = serde_json::from_value(node["node_id"].clone()).expect("an id");
        let region = package
            .checker_record()
            .region(&fsl_semantics::check::declaration_location(
                checked.declared(),
            ))
            .expect("the declaration has a region");
        assert_eq!(
            declaration_region(&source_map, &id),
            (region.start(), region.end())
        );
        let bare = crate::BarePackage::new(&admitted);
        let read = bare
            .probabilistic(&bounds, &storage)
            .expect("the nodes read");
        let [delay] = &read.delays[..] else {
            panic!("{family}: one delay read");
        };
        assert_eq!(delay.operation, checked.operation().name());
    }
}

/// Each literal term under `term`, in order, as its kind, its value and its
/// type.
pub(super) fn parameter_literals(term: &Value, found: &mut Vec<(String, String, Value)>) {
    if let Some(kind) = term.get("value_kind") {
        found.push((
            kind.as_str().expect("a kind").to_owned(),
            term["value"].as_str().expect("a spelled value").to_owned(),
            term["type"].clone(),
        ));
    }
    for member in term
        .get("members")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        parameter_literals(member, found);
    }
    if let Some(value) = term.get("value").filter(|value| value.is_object()) {
        parameter_literals(value, found);
    }
}

/// FSL FR-740: each delay family reads back as S3's record, with the times
/// and weights exact and the discrete delays in declared order.
#[trace("TC-2062", "FR-740-AC-3")]
#[test]
pub(super) fn a_delay_reads_back_as_the_s3_record() {
    for (_, written) in DELAYS {
        let (document, package) =
            delay_package(&format!("delay ConfigVersion::attemptUpdate ~ {written};"));
        let unit = package.checker_record().time_sources()[0].unit_node.clone();
        let units = BTreeMap::from([("ms".to_owned(), filament_exact::UnitId::Declared(unit))]);
        assert_reads_back_equal(&package, &document, &units);
    }
}

/// FSpec FR-640-AC-3: a changed delay parameter changes the node identity.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
pub(super) fn changing_a_delay_parameter_changes_the_node_identity() {
    let delay_id = |written: &str| {
        let (document, package) =
            delay_package(&format!("delay ConfigVersion::attemptUpdate ~ {written};"));
        let (wire, _) = emit_and_read(&package, &document);
        let [node] = super::owners::node_where(&wire, "probabilistic", "delay_distribution")[..]
        else {
            panic!("one delay_distribution node");
        };
        node["node_id"].clone()
    };
    let base = delay_id("discrete { 3 ms: 1, 1 ms: 9 }");
    assert_ne!(base, delay_id("discrete { 3 ms: 1, 1 ms: 8 }"));
    assert_ne!(base, delay_id("discrete { 3 ms: 1, 2 ms: 9 }"));
    assert_ne!(
        delay_id("exponential(rational(1, 2))"),
        delay_id("exponential(2)")
    );
}

/// FSL FR-740, FR-253: a read-back delay that breaks FR-253 (`uniform_interval`
/// with the lower end above the upper, a negative or repeated `discrete` delay,
/// a rate or weight that is not positive) is refused by the join, as S3 would
/// have refused the declaration.
#[trace("TC-708", "FR-253-AC-3")]
#[test]
pub(super) fn a_package_delay_that_breaks_fr_253_is_refused_on_read_back() {
    use fsl_semantics::check::{DelayFault, PackageDelayFamily, PackageProbabilisticRefusal};
    let rational = |numerator: i64, denominator: i64| {
        let (b, s) = crate::emit::tests::execution();
        filament_exact::Rational::from_parts(&numerator.into(), &denominator.into(), &b, &s)
            .expect("a rational")
    };
    let (document, package) =
        delay_package("delay ConfigVersion::attemptUpdate ~ uniform[1 ms, 4 ms];");
    let unit = package.checker_record().time_sources()[0].unit_node.clone();
    let units = BTreeMap::from([("ms".to_owned(), filament_exact::UnitId::Declared(unit))]);
    for (family, fault) in [
        (
            PackageDelayFamily::UniformInterval {
                lower: rational(4, 1),
                upper: rational(1, 1),
            },
            DelayFault::UniformRange,
        ),
        (
            PackageDelayFamily::UniformInterval {
                lower: rational(-1, 1),
                upper: rational(1, 1),
            },
            DelayFault::UniformRange,
        ),
        (
            PackageDelayFamily::Exponential {
                rate: rational(0, 1),
            },
            DelayFault::NonPositiveRate,
        ),
        (
            PackageDelayFamily::Discrete(vec![(rational(-1, 1), rational(1, 1))]),
            DelayFault::NegativeDelay,
        ),
        (
            PackageDelayFamily::Discrete(vec![
                (rational(1, 1), rational(1, 1)),
                (rational(1, 1), rational(2, 1)),
            ]),
            DelayFault::RepeatedDelay,
        ),
        (
            PackageDelayFamily::Discrete(vec![(rational(1, 1), rational(0, 1))]),
            DelayFault::NonPositiveWeight,
        ),
    ] {
        let shown = format!("{family:?}");
        let refusal = try_read_back(&package, &document, &units, |nodes| {
            nodes.delays[0].family = family;
        })
        .expect_err("the delay is refused");
        assert_eq!(
            refusal,
            PackageProbabilisticRefusal::InvalidDelay {
                operation: "attemptUpdate".to_owned(),
                fault,
            },
            "{shown}"
        );
    }
}

/// FR-230: a timed model over a domain package that declares two object types
/// has no single timed root, so S3 refuses the time source at its span before
/// any delay is checked.
#[trace("TC-685", "FR-230-AC-38")]
#[test]
pub(super) fn a_delay_beside_a_second_object_type_is_refused_at_the_time_source() {
    use super::abstraction::fixture;
    let document = crate::emit::tests::wire_bytes(&fixture::lineage_document())
        .expect("the fixture serializes");
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         model M = {package:?};\n\
         dimension Time;\nunit ms : Time = rational(1, 1);\n\
         time M dense unit ms;\n\
         delay Base::op ~ uniform;\n",
        package = fixture::PACKAGE,
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        );
    let Err(refusals) = graph else {
        panic!("a timed model over two object types checks");
    };
    let [refusal] = &refusals[..] else {
        panic!("one refusal: {refusals:?}");
    };
    let fsl_semantics::check::CheckCause::Temporal(cause) = &*refusal.cause else {
        panic!("a temporal cause: {refusal:?}");
    };
    let fsl_semantics::check::TemporalCause::AmbiguousTimedModel { span, .. } = &**cause else {
        panic!("an ambiguous timed model: {cause:?}");
    };
    assert!(span.start < span.end, "the refusal carries its span");
}

/// FR-640 Reader rule 5 as `delay_node` joins it: the unit of a delay's
/// times is the dense source of the timed root whose model is the delay's
/// declaring node, and no other node has one.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-2")]
#[test]
pub(super) fn the_delay_unit_is_that_of_the_dense_source_of_the_declaring_nodes_root() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (_, package) = delay_package("delay ConfigVersion::attemptUpdate ~ uniform;");
    let (_, (nodes, _)) = emit_checked_with_typed_graph(&package);
    let [delay] = package.checked().probabilistic_model().delays() else {
        panic!("one checked delay");
    };
    let declaring = crate::wire_id::structural_id(
        &fsl_semantics::model::key::object_type_node_key(
            delay.operation().declaring_key().unwrap(),
            &bounds,
            &storage,
        )
        .expect("the declaring type has a node key"),
    );
    let (mut nodes, mut source_map) = (nodes, Vec::new());
    let mut written =
        super::super::super::node_index::WrittenGraph::new(&mut nodes, &mut source_map);
    let mut dense = super::super::super::probabilistic::DenseUnits::default();
    let unit = dense
        .of_model(&mut written, &declaring, &bounds, &storage)
        .expect("the root of the declaring node has a dense source")
        .expect("the root has a unit");
    let source = package.checker_record().time_sources()[0].unit_node.clone();
    assert_eq!(
        unit,
        crate::wire_id::structural_id(&source),
        "the unit is the source's"
    );
    assert_eq!(
        dense.of_model(&mut written, &unit, &bounds, &storage),
        Ok(None),
        "a node that roots no timed model has no unit"
    );
}

/// The abstraction fixture's unit with the random parameter `attemptUpdate(n)`
/// over `{ 3: 1, 1: 3 }` and `declarations` after it.
pub(super) fn reward_over_parameter(declarations: &str) -> (Vec<u8>, CheckedPackage) {
    use super::abstraction::fixture;
    let document =
        crate::emit::tests::wire_bytes(&fixture::document()).expect("the fixture serializes");
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {package:?};\n\
         random ConfigVersion::attemptUpdate(n) ~ {{ 3: 1, 1: 3 }};\n\
         {declarations}\n",
        package = fixture::PACKAGE,
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    (document, CheckedPackage::link(graph))
}

/// The value of the body binding `name` of the aggregate `term`.
pub(super) fn bound<'t>(term: &'t Value, name: &str) -> &'t Value {
    term["members"]
        .as_array()
        .and_then(|members| members.iter().find(|member| member["name"] == name))
        .map(|member| &member["value"])
        .unwrap_or_else(|| panic!("binding `{name}` in {term}"))
}

/// The node of `wire` with `id`.
pub(super) fn node_by_id<'w>(wire: &'w Value, id: &Value) -> &'w Value {
    super::nodes(wire)
        .iter()
        .find(|node| &node["node_id"] == id)
        .unwrap_or_else(|| panic!("a node with id {id}"))
}

/// TC-2062 (FR-740-AC-1, FR-185-AC-7), FSpec FR-640-AC-1: `reward cost on
/// ConfigVersion::attemptUpdate = n + 1` is emitted as a `reward` node whose
/// bindings are `declaring`, `operation`, `name`, `value_type` and
/// `expression`, in that order, and whose `expression` is a clause function
/// owned by the operation member with the operation's parameter `n`, the
/// random one included, and the clause kind `reward` (FSpec FR-322).
#[trace("TC-2062", "FR-740-AC-1")]
#[trace("TC-2062", "FR-185-AC-7")]
#[trace("FSpec-TC-1563", "FSpec-FR-322-AC-471")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-1")]
#[test]
pub(super) fn a_reward_is_emitted_with_its_clause_function() {
    let (document, package) =
        reward_over_parameter("reward cost on ConfigVersion::attemptUpdate = n + 1;");
    let (wire, read) = emit_and_read(&package, &document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let [reward] = super::owners::node_where(&wire, "probabilistic", "reward")[..] else {
        panic!("one reward node");
    };
    let names: Vec<&str> = reward["body"]["members"]
        .as_array()
        .expect("the body is an aggregate")
        .iter()
        .map(|member| member["name"].as_str().expect("a binding"))
        .collect();
    assert_eq!(
        names,
        ["declaring", "operation", "name", "value_type", "expression"]
    );
    let body = &reward["body"];
    assert_eq!(bound(body, "operation")["value"], "attemptUpdate");
    assert_eq!(bound(body, "name")["value"], "cost");
    let declaring = &bound(body, "declaring")["target"];
    assert_eq!(node_by_id(&wire, declaring)["semantic_form"], "object_type");

    let function = node_by_id(&wire, &bound(body, "expression")["target"]);
    assert_eq!(function["node_tag"], "function");
    assert_eq!(function["owner"]["kind"], "model");
    assert_eq!(
        function["semantic_type"],
        bound(body, "value_type")["target"],
        "the function is typed by the reward's value type"
    );
    assert_eq!(bound(&function["body"], "clause")["value"], "reward");
    let parameters = bound(&function["body"], "parameters")["members"]
        .as_array()
        .expect("the parameters are an aggregate");
    let read: Vec<(&Value, &Value)> = parameters
        .iter()
        .map(|parameter| {
            let parameter = node_by_id(&wire, &parameter["target"]);
            (
                &bound(&parameter["body"], "name")["value"],
                &bound(&parameter["body"], "level")["value"],
            )
        })
        .collect();
    assert_eq!(
        read,
        [(&json!("n"), &json!("0")), (&json!("m"), &json!("1"))],
        "every parameter of the operation in declared order"
    );
    assert_eq!(
        reward["occurrences"],
        json!([{"role": "declaration", "ordinal": 0}])
    );
}

/// TC-2062 (FR-740-AC-1), FSpec FR-640-AC-1: the typed read of the emitted
/// package gives the reward `cost` of `attemptUpdate` with its value type, its
/// function, and the declaration's region.
#[trace("TC-2062", "FR-740-AC-1")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-1")]
#[test]
pub(super) fn reward_round_trips() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (document, package) =
        reward_over_parameter("reward cost on ConfigVersion::attemptUpdate = n + 1;");
    let [checked] = package.checked().probabilistic_model().rewards() else {
        panic!("one checked reward");
    };
    let (wire, read) = emit_and_read(&package, &document);
    let (admitted, source_map) = admitted_of(read);
    let declaring = crate::wire_id::structural_id(
        &fsl_semantics::model::key::object_type_node_key(
            checked.operation().declaring_key().unwrap(),
            &bounds,
            &storage,
        )
        .expect("the declaring type has a node key"),
    );
    let reads = admitted.rewards(&declaring, checked.operation().name());
    let [read] = &reads[..] else {
        panic!("one reward read: {reads:?}");
    };
    assert_eq!(read.name, checked.name());
    let [reward] = super::owners::node_where(&wire, "probabilistic", "reward")[..] else {
        panic!("one reward node");
    };
    assert_eq!(
        serde_json::to_value(read.function).unwrap(),
        bound(&reward["body"], "expression")["target"]
    );
    let function = node_by_id(&wire, &serde_json::to_value(read.function).unwrap());
    assert_eq!(
        serde_json::to_value(read.value_type).unwrap(),
        function["semantic_type"]
    );
    let region = package
        .checker_record()
        .region(&fsl_semantics::check::declaration_location(
            checked.declared(),
        ))
        .expect("the declaration has a region");
    assert_eq!(
        declaration_region(&source_map, read.node),
        (region.start(), region.end())
    );
}

/// FSL FR-740: a reward reads back from the emitted package as S3's record:
/// the same operation, name and parameters, with the function node S3 lowered
/// the expression to and the reward's value type node.
#[trace("TC-2062", "FR-740-AC-1")]
#[test]
pub(super) fn a_reward_reads_back_as_the_s3_record() {
    let (document, package) =
        reward_over_parameter("reward cost on ConfigVersion::attemptUpdate = n + 1;");
    let checked = package.checked().probabilistic_model();
    let read = read_back(&package, &document, &BTreeMap::new());
    let [expected] = checked.rewards() else {
        panic!("one checked reward");
    };
    let [found] = read.read_rewards() else {
        panic!("one reward read back");
    };
    assert_eq!(found.name(), expected.name());
    assert_eq!(
        operation_content(found.operation()),
        operation_content(expected.operation())
    );
    assert_eq!(found.parameters(), expected.parameters());
    assert_eq!(Some(found.function()), expected.function());
    let function = package
        .checker_record()
        .semantic_graph()
        .node(found.function().clone())
        .expect("the function node is in the graph");
    assert_eq!(
        function.semantic_type().as_ref(),
        Some(found.value_type()),
        "the value type is the function's type node"
    );
}

/// FSpec FR-640 Reader rule 4, FSL FR-740: a package whose rewards repeat a
/// name on one operation, or name an operation the object type does not
/// declare, is refused on read-back.
#[test]
pub(super) fn a_package_reward_that_breaks_the_reader_rules_is_refused_on_read_back() {
    use fsl_semantics::check::PackageProbabilisticRefusal as Refusal;
    let (document, package) =
        reward_over_parameter("reward cost on ConfigVersion::attemptUpdate = n + 1;");
    let refused = |edit: fn(&mut fsl_semantics::check::PackageProbabilistic)| {
        try_read_back(&package, &document, &BTreeMap::new(), edit)
            .expect_err("the edited rewards are refused")
    };
    assert_eq!(
        refused(|nodes| {
            let again = nodes.rewards[0].clone();
            nodes.rewards.push(again);
        }),
        Refusal::DuplicateReward {
            operation: "attemptUpdate".into(),
            reward: "cost".into(),
        }
    );
    assert_eq!(
        refused(|nodes| nodes.rewards[0].operation = "missing".into()),
        Refusal::UnknownOperation("missing".into())
    );
}

/// FSpec FR-640-AC-3: writing the rewards in another order emits the same
/// nodes in the same order, and changing the expression changes the reward's
/// identity. The function's own key holds no content (it ranks equal paths by
/// lowering order), so the function's id is not asserted to change.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
pub(super) fn reward_order_changes_no_node_and_the_expression_changes_the_identity() {
    let nodes_of = |declarations: &str| {
        let (document, package) = reward_over_parameter(declarations);
        let (wire, read) = emit_and_read(&package, &document);
        assert!(matches!(read, Read::Verified { .. }), "{read:?}");
        super::nodes(&wire)
            .iter()
            .filter(|node| {
                node["node_tag"] == "probabilistic"
                    || (node["node_tag"] == "function" && node["owner"]["kind"] == "model")
            })
            .cloned()
            .map(|mut node| {
                node["resolved_id"] = resolved_id(&wire, &node["node_id"], 8);
                node
            })
            .collect::<Vec<Value>>()
    };
    let first = "reward cost on ConfigVersion::attemptUpdate = n + 1;";
    let second = "reward load on ConfigVersion::attemptUpdate = n;";
    let forward = nodes_of(&format!("{first}\n{second}"));
    let reverse = nodes_of(&format!("{second}\n{first}"));
    assert_eq!(
        forward.len(),
        5,
        "random parameter, two rewards, two functions"
    );
    let strip = |nodes: &[Value]| -> Vec<Value> {
        nodes
            .iter()
            .map(|node| {
                let mut node = node.clone();
                node["occurrences"] = Value::Null;
                node
            })
            .collect()
    };
    let ids = |nodes: &[Value]| -> Vec<Value> {
        nodes.iter().map(|node| node["node_id"].clone()).collect()
    };
    assert_eq!(ids(&forward), ids(&reverse), "same nodes, same order");
    for (forward, reverse) in strip(&forward).iter().zip(strip(&reverse)) {
        assert_eq!(forward["node_id"], reverse["node_id"]);
        assert_eq!(forward["body"], reverse["body"], "{}", forward["node_id"]);
        assert_eq!(forward["owner"], reverse["owner"]);
    }

    let identity = |declaration: &str| {
        let nodes = nodes_of(declaration);
        let [reward] = nodes
            .iter()
            .filter(|node| node["semantic_form"] == "reward")
            .collect::<Vec<_>>()[..]
        else {
            panic!("one reward");
        };
        reward["resolved_id"].clone()
    };
    let base = identity(first);
    assert_ne!(
        base,
        identity("reward cost on ConfigVersion::attemptUpdate = n + 2;"),
        "another expression is another reward"
    );
    assert_eq!(
        base,
        identity(first),
        "an unchanged declaration keeps its identity"
    );
}

/// `id` with each index segment `{"node": i}` of its path replaced by the
/// resolved id of the node at position `i` of `wire`'s graph, `depth` levels
/// deep: an index names a position, so two ids are the same identity only when
/// their resolved forms are (FSpec FR-322 "Operand index segments").
pub(in crate::emit::tests) fn resolved_id(wire: &Value, id: &Value, depth: usize) -> Value {
    let mut id = id.clone();
    if depth == 0 {
        return id;
    }
    let nodes = super::nodes(wire);
    if let Some(path) = id["path"].as_array_mut() {
        for segment in path {
            if let Some(at) = segment["node"].as_u64() {
                let target = &nodes[usize::try_from(at).expect("a small index")]["node_id"];
                *segment = resolved_id(wire, target, depth - 1);
            }
        }
    }
    id
}

/// The emitted `probabilistic` nodes and model-owned functions of the
/// ConfigVersion unit with `declarations` (claims use the profile `ev`), as
/// wire JSON with occurrences removed.
pub(super) fn probabilistic_nodes_of(declarations: &[&str]) -> Vec<Value> {
    let package = claims_package(declarations);
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let (wire, read) = emit_and_read(&package, document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    super::nodes(&wire)
        .iter()
        .filter(|node| {
            node["node_tag"] == "probabilistic"
                || node["node_tag"] == "claim"
                || (node["node_tag"] == "function" && node["owner"]["kind"] == "model")
        })
        .cloned()
        .map(|mut node| {
            node["occurrences"] = Value::Null;
            node["resolved_id"] = resolved_id(&wire, &node["node_id"], 8);
            node
        })
        .collect()
}

/// FSL FR-740 Behavior, FSpec FR-640-AC-3: writing the rewards in any order
/// relative to a workload and a claim, as well as to each other, emits the
/// same nodes, ids and bodies in the same order; changing one reward's
/// expression changes that reward's identity and no other node's.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
pub(super) fn rewards_keep_their_nodes_whatever_unrelated_declarations_surround_them() {
    let cost = "reward cost on ConfigVersion::attemptUpdate = 1;";
    let load = "reward load on ConfigVersion::attemptUpdate = 7;";
    let workload = "workload Steady on Config { weight ConfigVersion::attemptUpdate = 1; }";
    let stable = claim("Stable", "0.5");
    let base = probabilistic_nodes_of(&[cost, load, workload, &stable]);
    assert_eq!(
        base.iter()
            .filter(|node| node["node_tag"] == "probabilistic")
            .count(),
        3,
        "two rewards and a workload"
    );
    for order in [
        [&stable[..], workload, load, cost],
        [load, &stable, cost, workload],
        [workload, load, &stable, cost],
    ] {
        assert_eq!(
            probabilistic_nodes_of(&order),
            base,
            "the declaration order {order:?} changes no node"
        );
    }
    let changed = probabilistic_nodes_of(&[
        "reward cost on ConfigVersion::attemptUpdate = 2;",
        load,
        workload,
        &stable,
    ]);
    let mut differing: Vec<&str> = base
        .iter()
        .filter(|node| !changed.contains(node))
        .map(|node| node["semantic_form"].as_str().unwrap_or_default())
        .collect();
    differing.sort_unstable();
    assert_eq!(base.len(), changed.len());
    assert_eq!(
        differing,
        ["pure_function", "reward"],
        "only the changed reward and the function that computes it differ"
    );
}

/// A unit with source-declared objects and `declarations`, no model package.
pub(super) fn source_object_reward(declarations: &str) -> CheckedPackage {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile P = \"filament.model.complete/v1\";\n\
         object O {{ n: Integer; operation step(x: Integer) modifies self.n; }}\n\
         {declarations}\n"
    );
    let packages = crate::emit::tests::model_input(std::iter::empty::<&[u8]>())
        .expect("the package input is empty");
    let graph = assemble_with_models(source.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("S3 accepts the reward: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// TC-2062 (FR-740-AC-1), FSpec FR-322: a reward on a source-declared object
/// is emitted as a `reward` node whose clause function is a `SourceOwner`
/// declaration `[O, step, reward, cost]` at ordinal 0. The test does not read the
/// package back: emission follows spec W76 and the strict reader (contract-ir
/// dd390f51) is behind it, refusing a source-declared `declaring` loudly
/// (QSL-2592).
#[trace("TC-2062", "FR-740-AC-1")]
#[test]
pub(super) fn a_reward_on_a_source_object_is_emitted() {
    let package = source_object_reward("reward cost on O::step = x;");
    let emission = emit_checked(&package).expect("the reward emits");
    let wire = wire(&emission);
    assert_eq!(
        super::owners::node_where(&wire, "probabilistic", "reward").len(),
        1
    );
}

/// The S4 refusal of the unit `source` over the domain `documents`.
pub(super) fn refusal_of(
    source: &str,
    documents: &[&[u8]],
) -> (
    EmitRefusal,
    fsl_foundation::source::provenance::RawSourceRef,
) {
    let packages = crate::emit::tests::model_input(documents.iter().copied())
        .expect("the package input is valid");
    let graph = assemble_with_models(source.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("S3 accepts the unit: {refusals:?}"));
    let unit = graph.source().clone();
    (
        emit_checked(&CheckedPackage::link(graph)).expect_err("emission refuses"),
        unit,
    )
}

/// TC-2062 (FR-185-AC-12): the S4 refusal of a random parameter is located at
/// the declaration (its label span in the unit's text) and names the
/// declaration in words, with no debug rendering of a span or source
/// reference.
#[trace("TC-2062", "FR-185-AC-12")]
#[test]
pub(super) fn probabilistic_refusals_have_locus() {
    use super::abstraction::fixture as abstraction;
    use fsl_semantics::check::ProbabilisticFeature;
    let head = "language \"ix:native\" edition \"1-draft\";\n";
    // A random parameter over a `String`, which has no support literal kind,
    // is the refusal a random parameter still gets.
    let mut string_model = abstraction::document();
    string_model["types"]
        .as_array_mut()
        .expect("the types")
        .iter_mut()
        .find(|declaration| declaration["identity"] == abstraction::id("ConfigVersion"))
        .map(|declaration| {
            declaration["operations"][0]["params"][0]["typeRef"] =
                json!("ix://filament/native/String");
        })
        .expect("the first parameter of attemptUpdate");
    let string_document = crate::emit::tests::wire_bytes(&string_model).expect("serializes");
    let cases: [(String, Vec<u8>, ProbabilisticFeature, &str); 1] = [(
        format!(
            "{head}profile v = \"filament.model.complete/v1\";\nmodel M = {:?};\n\
                 random ConfigVersion::attemptUpdate(n) ~ {{ \"a\": 1, \"b\": 1 }};\n",
            abstraction::PACKAGE
        ),
        string_document,
        ProbabilisticFeature::RandomParameter,
        "attemptUpdate(n)",
    )];
    for (source, document, expected, name) in cases {
        let documents: Vec<&[u8]> = if document.is_empty() {
            Vec::new()
        } else {
            vec![document.as_slice()]
        };
        let (refusal, unit) = refusal_of(&source, &documents);
        let EmitRefusal::ProbabilisticModelNotEmitted {
            declaration,
            feature,
            region,
            ..
        } = &refusal
        else {
            panic!("{name}: {refusal:?}");
        };
        assert_eq!((*feature, declaration.as_str()), (expected, name));
        assert_eq!(
            region.source(),
            &unit,
            "{name}: the region is in the unit's source"
        );
        let label = source
            .get(region.start() as usize..region.end() as usize)
            .unwrap_or_else(|| panic!("{name}: the region lies in the unit: {refusal:?}"));
        let word = name.split('(').next().unwrap_or(name);
        assert!(label.contains(word), "{name}: the region is `{label}`");
        let message = refusal.to_string();
        assert!(message.contains(word), "{message}");
        assert!(!message.contains("Span {"), "{message}");
        assert!(!message.contains("RawSourceRef"), "{message}");
    }
}

/// FSpec FR-322 "Claim declaration names": the `claim_names` rows are in the
/// package's node order, which resolves operand IDs, so a package with
/// several state clauses and a claim carries its rows in the order the
/// strict reader checks them.
#[trace("TC-621", "FR-186-AC-5")]
#[test]
pub(super) fn claim_names_rows_follow_the_graphs_node_order() {
    let package = claims_package(&[&claim("Stable", "0.5")]);
    let wire = wire(&emit_checked(&package).expect("the package emits"));
    let nodes: Vec<&Value> = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("the graph has nodes")
        .iter()
        .map(|node| &node["node_id"])
        .collect();
    let at: Vec<usize> = wire["claim_names"]
        .as_array()
        .expect("claim_names rows")
        .iter()
        .map(|row| {
            nodes
                .iter()
                .position(|id| **id == row["declaration"])
                .expect("a row names a graph node")
        })
        .collect();
    assert!(at.len() > 1, "several claim-bearing nodes: {at:?}");
    assert!(at.windows(2).all(|pair| pair[0] <= pair[1]), "{at:?}");
}

/// FSpec FR-322, TC-1563: a reward on a source-declared object is a clause
/// function whose owner is the source object's declaration `[O, step, reward,
/// cost]` at ordinal 0, with the clause kind `reward`. The strict reader does not
/// yet admit a source-declared `declaring` for a reward (QSL-2592), so the
/// admission and the rule-4 rename refusal of FR-640-AC-7's source half are not
/// asserted here.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-7")]
#[test]
pub(super) fn a_source_declared_reward_is_a_source_owned_declaration_at_ordinal_zero() {
    let package = source_object_reward("reward cost on O::step = x;");
    let emission = emit_checked(&package).expect("the reward emits");
    let wire = wire(&emission);
    let [reward] = super::owners::node_where(&wire, "probabilistic", "reward")[..] else {
        panic!("one reward node");
    };
    let function = node_by_id(&wire, &bound(&reward["body"], "expression")["target"]);
    assert_eq!(bound(&function["body"], "clause")["value"], "reward");
    assert_eq!(
        function["declaration"]["qualified_name"],
        json!(["O", "step", "reward", "cost"])
    );
    assert_eq!(function["node_id"]["ordinal"], 0);
    assert_eq!(
        node_by_id(&wire, &bound(&reward["body"], "declaring")["target"])["semantic_form"],
        "object_type"
    );
}

/// FSpec FR-640-AC-7, FR-322-AC-471: the strict reader admits the clause kind
/// `reward` for a reward's function. The refusals of any other kind or owner
/// are asserted, with code and locus, by
/// `operation_bodies::a_reward_function_with_another_clause_kind_or_owner_is_refused`.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-7")]
#[trace("FSpec-TC-1563", "FSpec-FR-322-AC-471")]
#[test]
pub(super) fn the_reader_admits_the_reward_clause_kind() {
    let (document, package) =
        reward_over_parameter("reward cost on ConfigVersion::attemptUpdate = n + 1;");
    let (_, read) = emit_and_read(&package, &document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
}

/// `probabilistic name` over the workload `Steady` with `confidence` and
/// `body`.
pub(super) fn claim_stated(name: &str, confidence: &str, body: &str) -> String {
    format!("probabilistic {name} using ev on Config under Steady on origin {confidence} {body}")
}

pub(super) fn read_bounded_claim(
    body: &str,
    profiles: Option<&[filament_checked::model::temporal::TemporalProfile]>,
) -> (Read, Emission, OccurrenceKey) {
    let statement = claim_stated("Bounded", "", body);
    let package = claims_package(&[STEADY, &statement]);
    let claim = package.checked().probabilistic_model().claims()[0]
        .occurrence()
        .unwrap()
        .clone();
    let emission = emit_checked(&package).unwrap();
    let mut document = wire(&emission);
    if let Some(profiles) = profiles {
        let mut selections: Vec<CheckedSelection> =
            serde_json::from_value(document["lock"]["profile_selections"].take()).unwrap();
        selections.retain(|row| row.role != CheckedSelectionRole::TemporalProfile);
        selections.extend(profiles.iter().map(|profile| CheckedSelection {
            role: CheckedSelectionRole::TemporalProfile,
            definition: profile_definition(*profile),
        }));
        document["lock"]["profile_selections"] = serde_json::to_value(selections).unwrap();
    }
    let bytes = wire_bytes(&document).unwrap();
    let mut evidence = read_evidence(&emission);
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .unwrap();
    let read = read_v2(&bytes, library(), V2ReadLimits::fixture(), &evidence);
    (read, emission, claim)
}

pub(super) fn projected_bounded_claim(
    body: &str,
    profiles: Option<&[filament_checked::model::temporal::TemporalProfile]>,
) -> Result<
    fsl_semantics::source::PackageProbabilityClaimForm,
    Box<fsl_package_read::ProbabilityReadFailure>,
> {
    let (read, emission, claim) = read_bounded_claim(body, profiles);
    let (admitted, _) = admitted_of(read);
    let (bounds, storage) = crate::emit::tests::execution();
    let identities =
        crate::emit::identity_rows::identity_rows(
            &emission,
            &admitted,
            &bounds,
            &storage,
        ).unwrap();
    let bare = crate::BarePackage::new(&admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: None,
            },
            &bounds,
            &storage,
        )
        .unwrap();
    {
        let (bounds, storage) = crate::emit::tests::execution();
        let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
            &bounds,
            &storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        let timed_keys = fsl_package_base::wire_id::WireGraph::try_of_admitted_package_native(
            bare.package(),
            &mut preparation,
        )
        .expect("the original graph prepares");
        let timed_nodes = fsl_package_read::TimedModelNodes::from_admitted_funded(
            bare.package(),
            &mut preparation,
        )
        .expect("the original timed projection prepares");
        bare.probability_claim_form(&claim, &timed_nodes, &timed_keys, &mut preparation)
            .map_err(Box::new)
    }
}

#[trace("FR-940-AC-39", "FR-940-AC-58")]
#[trace("FR-531-AC-74")]
#[test]
pub(super) fn bounded_probability_projection_uses_its_profile_and_leaves_other_forms_pending() {
    use filament_checked::model::temporal::TemporalProfile::{
        EventPositionFalseExtension, InfiniteTrace,
    };
    for (formula, horizon) in [
        ("holds(true)", 0),
        ("eventually[0,2] holds(true)", 2),
        ("always[0,3] holds(true)", 3),
        ("eventually[0,100] always[0,10] holds(true)", 110),
    ] {
        let body = format!("{{ probability >= 0.5 [ {formula} ] }}");
        let form = projected_bounded_claim(&body, None).unwrap();
        assert_eq!(
            form.profile.identity(),
            "filament.temporal.event-position.false-extension/v1"
        );
        assert!(
            matches!(form.form, fsl_semantics::check::PackageProbabilityClaimBody::Formula { horizon: actual, .. } if actual == horizon)
        );
        let projected =
            projected_bounded_claim(&body, Some(&[EventPositionFalseExtension, InfiniteTrace]))
                .unwrap();
        assert_eq!(
            projected.profile.identity(),
            EventPositionFalseExtension.identity()
        );
        assert!(
            matches!(projected.form, fsl_semantics::check::PackageProbabilityClaimBody::Formula { horizon: actual, .. } if actual == horizon)
        );
        for profiles in [&[][..], &[InfiniteTrace][..]] {
            let (read, _, _) = read_bounded_claim(&body, Some(profiles));
            assert!(
                matches!(
                    read,
                    Read::Refused(crate::V2ReadRefusal::Envelope { refusal, .. })
                    if refusal.cause == Some(filament_contract_model::CheckedPackageRefusalCause::OperationLawUnselected)
                ),
                "the claim profile must be selected: {profiles:?}"
            );
        }
    }
    assert!(matches!(
        projected_bounded_claim(
            "{ probability >= 0.5 [ holds(true) until[0,2] holds(false) ] }",
            None
        )
        .map_err(|error| *error),
        Err(fsl_package_read::ProbabilityReadFailure::Form(
            crate::BareClauseRefusal::Pending {
                fact: "probabilistic-bounded-formula",
                ..
            }
        ))
    ));
}

#[trace("FR-940-AC-39")]
#[trace("FR-531-AC-75")]
#[test]
pub(super) fn a_measure_event_reads_its_profile_and_preserves_missing_or_ambiguous_profiles() {
    use filament_checked::model::probabilistic::{Event, ProbForm};
    use filament_checked::model::temporal::TemporalProfile::{
        EventPositionFalseExtension, InfiniteTrace, Timed,
    };
    use fsl_semantics::check::PackageProbabilityClaimBody;
    let body = "{ probability >= 0.5 [ steps from holds(true) until holds(false) within 2 <= 1 ] }";
    let projected = projected_bounded_claim(body, None).unwrap();
    assert_eq!(
        projected.profile.identity(),
        EventPositionFalseExtension.identity()
    );
    assert!(
        matches!(projected.form, PackageProbabilityClaimBody::Projected { form, .. }
        if matches!(*form, ProbForm::Probability { event: Event::Compare { .. }, .. }))
    );
    let with_unrelated_profile =
        projected_bounded_claim(body, Some(&[EventPositionFalseExtension, InfiniteTrace])).unwrap();
    assert_eq!(
        with_unrelated_profile.profile.identity(),
        EventPositionFalseExtension.identity()
    );
    assert!(
        matches!(with_unrelated_profile.form, PackageProbabilityClaimBody::Projected { form, .. }
        if matches!(*form, ProbForm::Probability { event: Event::Compare { .. }, .. }))
    );
    let with_another_bounded_profile =
        projected_bounded_claim(body, Some(&[EventPositionFalseExtension, Timed])).unwrap();
    assert_eq!(
        with_another_bounded_profile.profile.identity(),
        EventPositionFalseExtension.identity()
    );
    for profiles in [&[][..], &[InfiniteTrace][..]] {
        let (read, _, _) = read_bounded_claim(body, Some(profiles));
        assert!(
            matches!(
                read,
                Read::Refused(crate::V2ReadRefusal::Envelope { refusal, .. })
                if refusal.cause == Some(filament_contract_model::CheckedPackageRefusalCause::OperationLawUnselected)
            ),
            "the claim profile must be selected: {profiles:?}"
        );
    }
}

#[trace("FR-940-AC-39", "FR-531-AC-79")]
#[test]
pub(super) fn a_long_run_claim_retains_its_selected_event_position_profile() {
    use filament_checked::model::temporal::TemporalProfile::{
        EventPositionFalseExtension, InfiniteTrace, Timed,
    };
    use filament_contract_model::{CheckedPackageRefusalCause, CheckedPackageRefusalCode};
    use fsl_foundation::diagnostic::Locus;
    let body = "{ long_run_fraction holds(true) >= 0.5 }";
    let claim = projected_bounded_claim(body, None).unwrap();
    assert_eq!(
        claim.profile.identity(),
        EventPositionFalseExtension.identity()
    );
    let pointer = "/semantic_graph/nodes/1/body/temporal_profile";
    for profiles in [&[][..], &[Timed][..]] {
        let (read, emission, _) = read_bounded_claim(body, Some(profiles));
        let emitted = wire(&emission);
        assert_eq!(
            claim_named(&emitted, "Bounded")["body"]["temporal_profile"],
            serde_json::to_value(profile_definition(EventPositionFalseExtension)).unwrap(),
            "the claim retains its source-selected profile"
        );
        let Read::Refused(crate::V2ReadRefusal::Envelope { refusal, locus }) = read else {
            panic!("the strict reader must refuse the unselected claim profile: {read:?}");
        };
        assert_eq!(refusal.code, CheckedPackageRefusalCode::InvalidPackage);
        assert_eq!(
            refusal.cause,
            Some(CheckedPackageRefusalCause::OperationLawUnselected)
        );
        assert_eq!(
            refusal
                .loci
                .first()
                .and_then(|location| location.path.as_ref())
                .map(|path| path.as_str()),
            Some(pointer)
        );
        assert!(matches!(
            locus.as_deref(),
            Some(Locus::Artifact { pointer: actual, .. }) if actual.as_str() == pointer
        ));
    }
    // Both lock selections admit the claim's profile; the claim reads its own
    // retained selection, not a lock-wide choice (FR-531-AC-79).
    let both =
        projected_bounded_claim(body, Some(&[EventPositionFalseExtension, InfiniteTrace])).unwrap();
    assert_eq!(
        both.profile.identity(),
        EventPositionFalseExtension.identity()
    );
}

/// [`claims_package`] with both `ev` and `inf` declared, so each claim
/// states its own `using`.
pub(super) fn mixed_profile_package(declarations: &[&str]) -> CheckedPackage {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\n\
         profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n",
    );
    let unit = format!("{unit}{}\n", declarations.join("\n"));
    check_linked_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles"),
    )
    .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"))
}

/// Source declares `Claim using inf` and `Other using ev`; the package route
/// returns each claim's own selection in either lock order and either
/// declaration order (FR-531-AC-79, FSpec-FR-640-AC-16, FSpec-FR-322-AC-661),
/// not a lock-wide choice.
#[trace("FR-531-AC-79")]
#[trace("FSpec-FR-640-AC-16", "FSpec-FR-322-AC-661")]
#[test]
pub(super) fn mixed_long_run_profiles_read_each_claims_own_selection() {
    use filament_checked::model::temporal::TemporalProfile::{
        EventPositionFalseExtension, InfiniteTrace,
    };
    let claim = "probabilistic Claim using inf on Config under Steady on origin \
                 { long_run_fraction holds(true) >= 0.5 }";
    let other = "probabilistic Other using ev on Config under Steady on origin \
                 { long_run_fraction holds(true) >= 0.5 }";
    for declarations in [[STEADY, claim, other], [STEADY, other, claim]] {
        for reversed in [false, true] {
            let package = mixed_profile_package(&declarations);
            let emission = emit_checked(&package).unwrap();
            let mut document = wire(&emission);
            if reversed {
                document["lock"]["profile_selections"]
                    .as_array_mut()
                    .unwrap()
                    .reverse();
            }
            let bytes = wire_bytes(&document).unwrap();
            let mut evidence = read_evidence(&emission);
            let domain = config_version_unit::DOMAIN_PACKAGE.as_bytes();
            evidence
                .insert_domain_package_document(package_identity(domain), domain)
                .unwrap();
            let read = read_v2(&bytes, library(), V2ReadLimits::fixture(), &evidence);
            let (admitted, _) = admitted_of(read);
            let (bounds, storage) = crate::emit::tests::execution();
            let identities =
                crate::emit::identity_rows::identity_rows(
                    &emission,
                    &admitted,
                    &bounds,
                    &storage,
                )
                    .unwrap();
            let bare = crate::BarePackage::new(&admitted)
                .with_supply(
                    crate::BareSupply {
                        identities: &identities,
                        equality: None,
                    },
                    &bounds,
                    &storage,
                )
                .unwrap();
            let claims = package.checked().probabilistic_model().claims();
            assert_eq!(claims.len(), 2);
            for claim in claims {
                let occurrence = claim.occurrence().unwrap();
                let expected = if claim.name() == "Claim" {
                    InfiniteTrace
                } else {
                    EventPositionFalseExtension
                };
                let form = {
                    let (bounds, storage) = crate::emit::tests::execution();
                    let mut preparation =
                        fsl_package_read::input_preparation::InputPreparation::new(
                            &bounds,
                            &storage,
                            filament_contract_model::NativeJoinLocus {
                                source: filament_contract_model::NativeJoinLocusSource::Package,
                                form: "timed-model-input",
                            },
                        );
                    let timed_keys =
                        fsl_package_base::wire_id::WireGraph::try_of_admitted_package_native(
                            bare.package(),
                            &mut preparation,
                        )
                        .expect("the original graph prepares");
                    let timed_nodes = fsl_package_read::TimedModelNodes::from_admitted_funded(
                        bare.package(),
                        &mut preparation,
                    )
                    .expect("the original timed projection prepares");
                    bare.probability_claim_form(
                        occurrence,
                        &timed_nodes,
                        &timed_keys,
                        &mut preparation,
                    )
                }
                .unwrap_or_else(|refusal| {
                    panic!("{} reversed={reversed}: {refusal:?}", claim.name())
                });
                assert_eq!(form.profile.identity(), expected.identity());
            }
        }
    }
}

/// The path of the claim `name` after its `form` binding, each text segment
/// as written and each operand as `<node>`.
pub(super) fn statement_spelling(wire: &Value, name: &str) -> Vec<String> {
    let path = claim_named(wire, name)["node_id"]["path"]
        .as_array()
        .expect("a path")
        .clone();
    let at = path
        .iter()
        .position(|segment| segment == "form")
        .expect("the path names the form");
    path[at..]
        .iter()
        .map(|segment| {
            segment
                .as_str()
                .map_or_else(|| "<node>".to_owned(), str::to_owned)
        })
        .collect()
}

/// `wire` of `package` with the claim body's binding `name` replaced by
/// `edit`, read by the strict reader.
pub(super) fn read_with_body_edit(package: &CheckedPackage, edit: &dyn Fn(&mut Value)) -> Read {
    read_document_with_body_edit(
        package,
        config_version_unit::DOMAIN_PACKAGE.as_bytes(),
        edit,
    )
}

/// [`read_with_body_edit`] over the domain package `document`.
pub(super) fn read_document_with_body_edit(
    package: &CheckedPackage,
    document: &[u8],
    edit: &dyn Fn(&mut Value),
) -> Read {
    let emission = emit_checked(package).expect("the package emits");
    let mut wire = wire(&emission);
    let claim = wire["semantic_graph"]["nodes"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["semantic_form"] == "probabilistic_claim")
        .expect("a claim node");
    edit(&mut claim["body"]);
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .expect("a fresh evidence key");
    read_v2(&jcs(&wire), library(), V2ReadLimits::fixture(), &evidence)
}

/// TC-1288 (FR-498-AC-5, FR-498-AC-7), FSpec FR-640-AC-9: a claim's body
/// holds the nine bindings, and its path spells `form`, `over`, `activation`
/// and `confidence` after the nodes it reads, each exact value as its
/// `value_kind` and canonical text, the type of an integer or rational left
/// out.
#[trace("TC-1288", "FR-498-AC-5")]
#[trace("TC-1288", "FR-498-AC-7")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-10")]
#[test]
pub(super) fn a_claim_states_its_form_over_activation_and_confidence_in_body_and_path() {
    let wire = emit_wire(&claims_package(&[
        STEADY,
        &claim_stated(
            "S",
            "with alpha 0.01, beta 0.02, indifference 0.03",
            "{ probability >= 0.5 [ steps from holds(true) until holds(true) within 10 >= 3 ] }",
        ),
    ]));
    let claim = claim_named(&wire, "S");
    let names: Vec<&str> = claim["body"]["members"]
        .as_array()
        .unwrap()
        .iter()
        .map(|member| member["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        names,
        [
            "subject",
            "scheduler",
            "reward",
            "distributions",
            "delays",
            "form",
            "over",
            "activation",
            "confidence"
        ]
    );
    let spelled = statement_spelling(&wire, "S");
    let expected: Vec<&str> = "form kind probability event kind compare measure kind steps \
        from <node> until <node> within integer 10 bound direction at_least value integer 3 \
        bound direction at_least value rational 1/2 over activation kind origin confidence \
        alpha rational 1/100 beta rational 1/50 indifference rational 3/100"
        .split(' ')
        .collect();
    assert_eq!(spelled, expected);
}

/// TC-1288 (FR-498-AC-7), FSpec FR-640-AC-3: a claim's identity moves with
/// each thing it states and with nothing about how it is written: another
/// threshold, confidence, bound direction or activation is another claim,
/// while `0.5` and `0.50` and the order of the confidence items change no
/// segment of the path.
#[trace("TC-1288", "FR-498-AC-7")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
pub(super) fn a_claim_path_moves_with_what_it_states_and_not_with_how_it_is_written() {
    let spelling_of = |confidence: &str, body: &str| {
        let wire = emit_wire(&claims_package(&[
            STEADY,
            &claim_stated("C", confidence, body),
        ]));
        resolved_id(&wire, &claim_named(&wire, "C")["node_id"], 8)
    };
    let confidence = "with alpha 0.01, beta 0.01, indifference 0.01";
    let base = spelling_of(
        confidence,
        "{ probability >= 0.5 [ always[0,2] holds(true) ] }",
    );
    assert_eq!(
        base,
        spelling_of(
            confidence,
            "{ probability >= 0.50 [ always[0,2] holds(true) ] }"
        )
    );
    assert_eq!(
        base,
        spelling_of(
            "with indifference 0.01, beta 0.01, alpha 0.01",
            "{ probability >= 0.5 [ always[0,2] holds(true) ] }"
        )
    );
    for (other_confidence, other) in [
        (
            confidence,
            "{ probability >= 0.25 [ always[0,2] holds(true) ] }",
        ),
        (
            confidence,
            "{ probability <= 0.5 [ always[0,2] holds(true) ] }",
        ),
        (
            confidence,
            "{ probability >= 0.5 [ always[0,3] holds(true) ] }",
        ),
        (
            confidence,
            "{ probability >= 0.5 [ always[1,2] holds(true) ] }",
        ),
        (
            confidence,
            "{ probability >= 0.5 [ eventually[0,2] holds(true) ] }",
        ),
        (
            "with alpha 0.02, beta 0.01, indifference 0.01",
            "{ probability >= 0.5 [ always[0,2] holds(true) ] }",
        ),
    ] {
        assert_ne!(base, spelling_of(other_confidence, other), "{other}");
    }
}

/// TC-1288 (FR-498-AC-7), FSpec FR-640-AC-9: an `on each` claim states
/// `activation` as `kind each`, its trigger parameter and its guard, a guard
/// left out the Boolean `true` node, and a claim over another activation is
/// another claim.
#[trace("TC-1288", "FR-498-AC-7")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-10")]
#[test]
pub(super) fn an_on_each_claim_states_its_trigger_and_guard() {
    let wire = emit_wire(&claims_package(&[
        &claim_each("E", "0.5"),
        &claim("O", "0.5"),
    ]));
    let each = statement_spelling(&wire, "E");
    let at = each
        .iter()
        .position(|segment| segment == "activation")
        .unwrap();
    assert_eq!(
        &each[at..at + 7],
        [
            "activation",
            "kind",
            "each",
            "trigger",
            "<node>",
            "guard",
            "<node>"
        ]
    );
    let activation = binding(&claim_named(&wire, "E")["body"], "activation");
    let nodes = super::nodes(&wire);
    let node_at = |term: &Value| {
        let id = &term["target"];
        nodes
            .iter()
            .find(|node| node["node_id"] == *id)
            .unwrap_or_else(|| panic!("a node with the id {id}"))
    };
    assert!(activation.is_object(), "{activation}");
    let trigger = node_at(binding(activation, "trigger"));
    assert_eq!(trigger["semantic_form"], "parameter");
    let guard = node_at(binding(activation, "guard"));
    assert_eq!(guard["node_tag"], "value");
    assert_eq!(guard["semantic_form"], "literal");
    assert_ne!(
        resolved_id(&wire, &claim_named(&wire, "E")["node_id"], 8),
        resolved_id(&wire, &claim_named(&wire, "O")["node_id"], 8)
    );
}

/// FSpec FR-640 Reader rule 7 over bindings 6 to 9: the strict reader refuses
/// a claim whose probability is out of range, whose exact value has another
/// type than its position names, whose `over` is no parameter and whose
/// confidence is incomplete, each at its exact code, cause and pointer.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-11")]
#[test]
pub(super) fn the_reader_refuses_a_claim_statement_that_breaks_rule_7() {
    let package = claims_package(&[
        STEADY,
        &claim_stated(
            "S",
            "with alpha 0.01, beta 0.01, indifference 0.01",
            "{ probability >= 0.5 [ steps from holds(true) until holds(true) within 10 >= 3 ] }",
        ),
    ]);
    let verified = read_with_body_edit(&package, &|_| {});
    assert!(matches!(verified, Read::Verified { .. }), "{verified:?}");
    let text_edit = |from: &'static str, to: &'static str| {
        move |body: &mut Value| {
            let text = body.to_string().replacen(from, to, 1);
            *body = serde_json::from_str(&text).unwrap();
        }
    };
    let summary = |edit: &dyn Fn(&mut Value)| refusal_summary(read_with_body_edit(&package, edit));
    let expected =
        |code: &str, cause: &str, path: &str| (code.to_owned(), cause.to_owned(), path.to_owned());
    // 7.4: a probability outside (0, 1).
    assert_eq!(
        summary(&text_edit("\"1/2\"", "\"3/2\"")),
        expected(
            "InvalidPackage",
            "Some(InvalidValue)",
            "/semantic_graph/nodes/1/body/members/5/value/members/2/value/members/1/value"
        ),
        "a probability above one"
    );
    // 7.4: a confidence alpha outside (0, 1). A value of another kind or
    // type than its position is refused by FR-322's scalar-literal check
    // before rule 7, so rule 7.3 is reached only by a quantity (see the timed
    // statement test).
    assert_eq!(
        summary(&text_edit("\"1/100\"", "\"3/2\"")),
        expected(
            "InvalidPackage",
            "Some(InvalidValue)",
            "/semantic_graph/nodes/1/body/members/8/value/members/0/value"
        ),
        "an alpha above one"
    );
    // 7.5: an `over` that names no parameter.
    assert_eq!(
        summary(&|body| {
            let subject = body["members"][0]["value"].clone();
            body["members"][6]["value"] = subject;
        }),
        expected(
            "InvalidModelBinding",
            "Some(MalformedDeclaration)",
            "/semantic_graph/nodes/1/body/members/6/value/target"
        ),
        "an over that is not a parameter"
    );
    // 9: an unfinished confidence.
    assert_eq!(
        summary(&|body| {
            let members = body["members"].as_array_mut().unwrap();
            members.last_mut().unwrap()["value"]["members"]
                .as_array_mut()
                .unwrap()
                .pop();
        }),
        expected(
            "InvalidPackage",
            "Some(InvalidValue)",
            "/semantic_graph/nodes/1/body/members/8/value"
        ),
        "an unfinished confidence"
    );
    // An unknown form kind.
    assert_eq!(
        summary(&text_edit("\"probability\"", "\"certainty\"")),
        expected(
            "InvalidPackage",
            "Some(InvalidValue)",
            "/semantic_graph/nodes/1/body/members/5/value/members/0/value"
        ),
        "an unknown form"
    );
}

/// The code, cause and first locus pointer of a refused read.
pub(super) fn refusal_summary(read: Read) -> (String, String, String) {
    let refusal = super::operation_bodies::refusal_of(read);
    (
        format!("{:?}", refusal.code),
        format!("{:?}", refusal.cause),
        refusal
            .loci
            .first()
            .and_then(|locus| locus.path.as_ref())
            .map(|path| path.as_str().to_owned())
            .unwrap_or_default(),
    )
}

/// The ConfigVersion unit over a time source with `declarations` appended,
/// unchecked: the timed claims of FSpec FR-640 rule 7.3, under the model's
/// `time` declaration `time_clause`.
pub(super) fn timed_claims_source_in(
    time_clause: &str,
    declarations: &[&str],
) -> (Vec<u8>, Vec<u8>) {
    let document = super::timed_source::package_units_document();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         profile tm = \"filament.temporal.timed/v1\";\n\
         model Config = {:?};\n\
         dimension Time;\nunit ms : Time = rational(1, 1);\n\
         {time_clause}\n\
         {STEADY}\n{}\n",
        config_version_unit::PACKAGE_IDENTITY,
        declarations.join("\n"),
    );
    (document, unit.into_bytes())
}

pub(super) fn timed_claims_check(
    declarations: &[&str],
) -> (
    Vec<u8>,
    Result<CheckedPackage, Vec<fsl_semantics::check::SemanticCheckRefusal>>,
) {
    timed_claims_check_in("time Config dense unit ms;", declarations)
}

/// [`timed_claims_check`] over the model's `time` declaration `time_clause`.
pub(super) fn timed_claims_check_in(
    time_clause: &str,
    declarations: &[&str],
) -> (
    Vec<u8>,
    Result<CheckedPackage, Vec<fsl_semantics::check::SemanticCheckRefusal>>,
) {
    let (document, unit) = timed_claims_source_in(time_clause, declarations);
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let checked =
        check_linked_prepared(assemble_with_models(&unit, &packages).expect("the unit assembles"));
    (document, checked)
}

/// FSpec FR-640 rule 7.3 and FR-640-AC-10: over a timed subject the elapsed
/// and expected-elapsed forms and every window state a time quantity at the
/// model's unit node, and a quantity reward's bound is a quantity at the
/// reward's own unit node.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-10")]
#[test]
pub(super) fn a_timed_claim_states_time_quantities_at_the_model_unit() {
    let claims = [
        "probabilistic E using tm on Config under Steady on origin \
         { expected elapsed until holds(true) <= 3 ms }",
        "probabilistic L using tm on Config under Steady on origin \
         { probability >= 0.5 [ elapsed from holds(true) until holds(true) within 5 ms >= 1 ms ] }",
        "probabilistic W using tm on Config under Steady on origin \
         { probability >= 0.5 [ steps from holds(true) until holds(true) within 5 ms >= 1 ] }",
    ];
    let (document, checked) = timed_claims_check(&claims);
    let package = checked.unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let (wire, read) = emit_and_read(&package, &document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let spelled = |name: &str| statement_spelling(&wire, name).join(" ");
    assert_eq!(
        spelled("E"),
        "form kind expected_elapsed until <node> bound direction at_most value quantity <node> 3 over activation kind origin confidence"
    );
    assert_eq!(
        spelled("L"),
        "form kind probability event kind compare measure kind elapsed from <node> until <node> within quantity <node> 5 bound direction at_least value quantity <node> 1 bound direction at_least value rational 1/2 over activation kind origin confidence"
    );
    assert_eq!(
        spelled("W"),
        "form kind probability event kind compare measure kind steps from <node> until <node> within quantity <node> 5 bound direction at_least value integer 1 bound direction at_least value rational 1/2 over activation kind origin confidence"
    );
}

/// FSpec FR-640 rule 7.3: a step horizon over a timed subject has no
/// spelling, so lowering refuses it at the claim and emits no package the
/// strict reader would refuse.
#[test]
pub(super) fn a_step_horizon_over_a_timed_subject_is_refused_at_the_claim() {
    let (_, checked) =
        timed_claims_check(
            &["probabilistic W using tm on Config under Steady on origin \
         { probability >= 0.5 [ steps from holds(true) until holds(true) within 5 >= 1 ] }"],
        );
    match checked {
        Ok(_) => panic!("a step horizon over a timed subject checks"),
        Err(refusals) => {
            let [refusal] = refusals.as_slice() else {
                panic!("one refusal, got {refusals:?}");
            };
            let text = format!("{refusal:?}");
            assert!(text.contains("TimeTypeMismatch"), "{text}");
            assert!(!text.contains("InternalFault"), "{text}");
        }
    }
}

/// FSpec FR-640-AC-10: a quantity reward's bound is a quantity at the
/// reward's unit node, and `P95`'s path ends as the spec spells it.
#[trace("TC-1288", "FR-498-AC-7")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-10")]
#[test]
pub(super) fn a_quantity_reward_bound_is_spelled_at_the_reward_unit() {
    let (document, checked) = timed_claims_check(&[
        "reward duration on ConfigVersion::attemptUpdate = 2 ms;",
        "probabilistic P95 using tm on Config under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(true) until holds(true) within 10 ms) <= 5 ms }",
    ]);
    let package = checked.unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let (wire, read) = emit_and_read(&package, &document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    assert_eq!(
        statement_spelling(&wire, "P95").join(" "),
        "form kind quantile level rational 19/20 measure kind accumulate from <node> until <node> within quantity <node> 10 bound direction at_most value quantity <node> 5 over activation kind origin confidence alpha rational 1/100 beta rational 1/100 indifference rational 1/100"
    );
    let id_for = |bound: &str| {
        let (document, checked) = timed_claims_check(&[
            "reward duration on ConfigVersion::attemptUpdate = 2 ms;",
            &format!(
                "probabilistic P95 using tm on Config under Steady on origin \
                 with alpha 0.01, beta 0.01, indifference 0.01 \
                 {{ quantile 0.95 of (accumulate duration from holds(true) until holds(true) within 10 ms) <= {bound} }}"
            ),
        ]);
        let package = checked.unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
        let (wire, _) = emit_and_read(&package, &document);
        resolved_id(&wire, &claim_named(&wire, "P95")["node_id"], 8)
    };
    assert_ne!(id_for("5 ms"), id_for("6 ms"));
}

/// TC-1288 (the delay part of FR-498-AC-6), FR-186: a long-run fraction
/// weighted by `delay` writes `weighting` kind `delay`, binds an empty
/// `reward` even when a reward is named `delay`, and holds the model's one
/// `delay_distribution` node in `delays`; changing that delay's weight
/// changes the claim's identity.
#[trace("TC-1288", "FR-498-AC-6")]
#[test]
pub(super) fn weighting_by_delay_is_the_delay_weighting_even_when_a_reward_is_named_delay() {
    let emitted = |weight: u32| {
        let delay = format!(
            "delay ConfigVersion::attemptUpdate ~ discrete {{ 1 ms: 90, 3 ms: {weight} }};"
        );
        let (document, checked) = timed_claims_check(&[
            "reward delay on ConfigVersion::attemptUpdate = 1;",
            &delay,
            "probabilistic D using tm on Config under Steady on origin \
             { long_run_fraction holds(true) weighted by delay >= 0.5 }",
        ]);
        let package = checked.unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
        let (wire, read) = emit_and_read(&package, &document);
        assert!(matches!(read, Read::Verified { .. }), "{read:?}");
        wire
    };
    let wire = emitted(10);
    let claim = claim_named(&wire, "D");
    let spelled = statement_spelling(&wire, "D").join(" ");
    assert!(
        spelled.starts_with("form kind long_run_fraction predicate <node> weighting kind delay"),
        "{spelled}"
    );
    assert!(targets(binding(&claim["body"], "reward")).is_empty());
    assert_eq!(
        targets(binding(&claim["body"], "delays")),
        node_ids(&wire, "probabilistic", "delay_distribution")
    );
    let heavier = emitted(20);
    assert_ne!(
        resolved_id(&wire, &claim["node_id"], 8),
        resolved_id(&heavier, &claim_named(&heavier, "D")["node_id"], 8)
    );
}

/// FSpec FR-640-AC-3 and FSL FR-498 reordering: a claim under a workload of
/// two weight lines keeps its identity whichever order the lines are written
/// in.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
pub(super) fn a_claim_keeps_its_identity_whichever_order_its_workload_weights_are_written() {
    let claim_id = |weights: &str| {
        let (document, package) = lineage_package_with_profiles(
            "profile ev = \"filament.temporal.event-position.false-extension/v1\";",
            &format!(
                "workload Mixed on M {{ {weights} }}\n\
             probabilistic C using ev on M under Mixed on origin \
             {{ probability >= 0.5 [ always[0,2] holds(true) ] }}"
            ),
        );
        let (wire, read) = emit_and_read(&package, &document);
        assert!(matches!(read, Read::Verified { .. }), "{read:?}");
        resolved_id(&wire, &claim_named(&wire, "C")["node_id"], 8)
    };
    assert_eq!(
        claim_id("weight Base::op = 1; weight Leaf::step = 3;"),
        claim_id("weight Leaf::step = 3; weight Base::op = 1;")
    );
}

/// TC-1288 (FR-498-AC-7), FSpec FR-322 path order: changing only the
/// interval of a lone claim's event moves its `node_id`, whether the interval
/// is another upper end, another lower end or an open end, and rewriting the
/// same interval with other spacing moves nothing.
#[trace("TC-1288", "FR-498-AC-7")]
#[test]
pub(super) fn a_lone_claim_path_moves_with_the_interval_of_its_event() {
    let id_of = |event: &str| {
        let wire = emit_wire(&claims_package(&[
            STEADY,
            &claim_stated(
                "A",
                "with alpha 0.01, beta 0.01, indifference 0.01",
                &format!("{{ probability >= 0.5 [ {event} ] }}"),
            ),
        ]));
        resolved_id(&wire, &claim_named(&wire, "A")["node_id"], 8)
    };
    let base = id_of("always[0,2] holds(true)");
    assert_eq!(base, id_of("always[ 0 , 2 ] holds(true)"));
    for other in [
        "always[0,3] holds(true)",
        "always[1,2] holds(true)",
        "eventually[0,2] holds(true)",
    ] {
        assert_ne!(base, id_of(other), "{other}");
    }
}

/// FSpec FR-640-AC-3 and FSL FR-498 reordering: two claims whose events
/// differ only in an interval keep their identities whichever order they are
/// declared in.
#[trace("TC-1288", "FR-498-AC-1")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
pub(super) fn claims_that_differ_only_in_an_interval_keep_their_identities_when_reordered() {
    let confidence = "with alpha 0.01, beta 0.01, indifference 0.01";
    let narrow = claim_stated(
        "A",
        confidence,
        "{ probability >= 0.5 [ always[0,2] holds(true) ] }",
    );
    let wide = claim_stated(
        "B",
        confidence,
        "{ probability >= 0.5 [ always[0,3] holds(true) ] }",
    );
    let ids_of = |declarations: &[&str]| {
        let wire = emit_wire(&claims_package(declarations));
        ["A", "B"].map(|name| resolved_id(&wire, &claim_named(&wire, name)["node_id"], 8))
    };
    let forward = ids_of(&[STEADY, &narrow, &wide]);
    let reversed = ids_of(&[STEADY, &wide, &narrow]);
    assert_eq!(forward, reversed);
    assert_ne!(forward[0], forward[1]);
}

/// FSpec FR-640-AC-11, rule 7.3: a quantity typed at a node that is not the
/// model's unit node is refused at the quantity's type, over a timed subject.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-11")]
#[test]
pub(super) fn the_reader_refuses_a_quantity_typed_at_the_wrong_unit() {
    let (document, checked) =
        timed_claims_check(
            &["probabilistic E using tm on Config under Steady on origin \
         { expected elapsed until holds(true) <= 3 ms }"],
        );
    let package = checked.unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let verified = read_document_with_body_edit(&package, &document, &|_| {});
    assert!(matches!(verified, Read::Verified { .. }), "{verified:?}");
    fn retype(term: &mut Value, unit: &Value) {
        match term {
            Value::Object(object) => {
                if object
                    .get("value_kind")
                    .is_some_and(|kind| kind == "quantity")
                {
                    object.insert("type".to_owned(), unit.clone());
                }
                for value in object.values_mut() {
                    retype(value, unit);
                }
            }
            Value::Array(items) => items.iter_mut().for_each(|item| retype(item, unit)),
            _ => {}
        }
    }
    let refused = refusal_summary(read_document_with_body_edit(&package, &document, &|body| {
        let subject = body["members"][0]["value"]["target"].clone();
        retype(body, &subject);
    }));
    assert_eq!(
        refused,
        (
            "IllTyped".to_owned(),
            "Some(OperatorIneligible)".to_owned(),
            "/semantic_graph/nodes/2/body/members/5/value/members/2/value/members/1/value/type"
                .to_owned()
        )
    );
}

/// FSpec FR-640-AC-11, rule 7.3, over FSL FR-233-AC-3's tick model: a window
/// of `5 ms` over `time ... tick ... period 1 ms unit ms` is the quantity 5 at
/// the unit node of `ms`, and the strict reader admits it.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-11")]
#[test]
pub(super) fn a_time_window_over_a_tick_model_is_a_quantity_at_the_model_unit() {
    let (document, checked) = timed_claims_check_in(
        "time Config tick ConfigVersion::attemptUpdate period 1 ms unit ms;",
        &["probabilistic W using tm on Config under Steady on origin \
           { probability >= 0.5 [ steps from holds(true) until holds(true) within 5 ms >= 1 ] }"],
    );
    let package = checked.unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let (wire, read) = emit_and_read(&package, &document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    assert_eq!(
        statement_spelling(&wire, "W").join(" "),
        "form kind probability event kind compare measure kind steps from <node> until <node> within quantity <node> 5 bound direction at_least value integer 1 bound direction at_least value rational 1/2 over activation kind origin confidence"
    );
}

/// TC-3012 (FR-740-AC-6): FSL's reader rebuilds the random parameter and the
/// workload declared on a source object from the emitted package: the
/// parameter with probabilities `1/4` and `3/4`, the workload equal to S3's.
/// The join runs over S3's own source packages; the production route, fsl-eval
/// `PackageModelInput::source_object_probabilistic_model`, rebuilds them from
/// the package's source-object rows (`source_object_probabilistic` in fsl-eval's
/// `it` target).
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
pub(super) fn a_source_random_parameter_and_workload_are_read_back_equal() {
    let (bounds, storage) = crate::emit::tests::execution();
    use fsl_semantics::model::observation::ModelSelections;
    let package = source_object_reward(
        "random O::step(x) ~ { 1: 1, 3: 3 };\nworkload W on O { weight O::step = 1; }",
    );
    let emission = emit_checked(&package).expect("the package emits");
    let evidence = read_evidence(&emission);
    let (admitted, _) = admitted_of(read_with(&emission, &evidence));
    let rows = crate::emit::identity_rows::identity_rows(
        &emission,
        &admitted,
        &bounds,
        &storage,
    )
        .expect("the identity rows join the package");
    let bare = crate::BarePackage::new(&admitted)
        .with_supply(
            crate::BareSupply {
                identities: &rows,
                equality: None,
            },
            &bounds,
            &storage,
        )
        .expect("the bytes view admits its supply");
    let sources = package.checker_record().source_packages();
    let mut selections = crate::AnalysisView::model_selections(&bare);
    selections.extend(sources.iter().map(|source| source.model_selection.clone()));
    let packages = crate::emit::tests::model_input(std::iter::empty::<&[u8]>())
        .expect("the package input is empty");
    let model = fsl_semantics::model::state::StateModel::new(
        ModelSelections::new(&selections, sources),
        package
            .checker_record()
            .scope()
            .types()
            .checked_copy(&bounds, &storage)
            .expect("a type environment copy"),
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("the source package re-admits");
    let operations = model
        .operation_table(&BTreeMap::new(), &bounds, &storage)
        .expect("the operations type");
    let nodes = bare
        .probabilistic(&bounds, &storage)
        .expect("the nodes read");
    let read = fsl_semantics::check::package_probabilistic_model(
        &model,
        &operations,
        &nodes,
        Vec::new(),
        &bounds,
        &storage,
    )
    .map(|(model, _)| model)
    .unwrap_or_else(|refusal| panic!("the records rebuild: {refusal}"));
    let [random] = read.random_parameters() else {
        panic!("one random parameter read");
    };
    let probabilities: Vec<String> = random
        .support()
        .iter()
        .map(|support| spelling(support.probability()))
        .collect();
    assert_eq!(probabilities, ["1/4", "3/4"]);
    let (checked, read) = (package.checked().probabilistic_model(), &read);
    let [read_workload] = read.workloads() else {
        panic!("one workload read");
    };
    let [checked_workload] = checked.workloads() else {
        panic!("one checked workload");
    };
    assert_eq!(read_workload.name(), checked_workload.name());
    let content = |workload: &filament_checked::model::task::Workload| -> Vec<(String, String)> {
        workload
            .operations()
            .iter()
            .map(|(operation, weight)| (operation.name().to_owned(), spelling(weight)))
            .collect()
    };
    assert_eq!(content(read_workload), content(checked_workload));
    assert_eq!(read_workload.model_key(), checked_workload.model_key());
}

pub(super) fn spelling(value: &filament_exact::Rational) -> String {
    format!(
        "{}/{}",
        integer_text(value.numerator()),
        integer_text(value.denominator())
    )
}

/// FSpec FR-322 "Expression occurrence ordinals": a reward function is an owner
/// the checked graph keeps apart from the declared functions, so no use of its
/// body is located in a declared function. A scalar application it shares with
/// a declared function must not refuse the package: the declared function's
/// record names the ordinal its own visit takes.
#[trace("FSpec-FR-825-AC-11", "FR-740-AC-1")]
#[test]
pub(super) fn a_reward_body_sharing_an_application_with_a_function_still_emits() {
    let package = reward_package(
        "function total using v(): Integer pure { 1 + 2 }\n\
         reward cost on ConfigVersion::attemptUpdate = 1 + 2;",
    );
    let (_, read) = emit_and_read(&package, config_version_unit::DOMAIN_PACKAGE.as_bytes());
    let Read::Verified { .. } = read else {
        panic!("the strict reader admits the package: {read:?}");
    };
}

/// FSpec "Expression occurrence ordinals": a use in a model operation
/// clause (no function owner, so no walk reaches it) of an application a
/// function also uses follows the walk's visits: the function's record names
/// ordinal 0, the node's region at that ordinal is the function's use, and the
/// clause's use takes the ordinal after. The checker already numbers the
/// function's use first here, so this pins the invariant the renumbering keeps
/// (it also holds without it); `a_reward_body_sharing_...` is the case that
/// needs the renumbering.
#[trace("FSpec-FR-825-AC-11")]
#[test]
pub(super) fn a_clause_use_of_a_shared_application_follows_the_functions_visit() {
    let package = reward_package(
        "pre Early using v on Config::ConfigVersion::attemptUpdate { 1 + 2 > 0 }\n\
         function total using v(): Integer pure { 1 + 2 }",
    );
    let emission = emit_checked(&package).expect("the package emits");
    let mut evidence = read_evidence(&emission);
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .expect("a fresh evidence key");
    let (admitted, source_map) = admitted_of(read_with(&emission, &evidence));
    let records: Vec<_> = admitted
        .requirement_items()
        .iter()
        .filter_map(crate::emit::value_validity_requirements::value_record)
        .collect();
    let owned: Vec<_> = records
        .iter()
        .filter(|record| {
            admitted.resolved_graph().nodes.iter().any(|node| {
                node.node_id == record.owner && node.semantic_form.as_ref() == "pure_function"
            })
        })
        .collect();
    assert!(!owned.is_empty(), "the function's `1 + 2` has a record");
    let application = &owned[0].application;
    let uses = admitted
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == *application)
        .expect("the application is written")
        .occurrences
        .iter()
        .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Expression)
        .count();
    assert!(uses >= 2, "the clause and the function both use `1 + 2`");
    let region = |node: &CheckedNodeId, role, ordinal: u64| {
        source_map
            .iter()
            .find(|entry| entry.node_id == *node && entry.role == role && entry.ordinal == ordinal)
            .map(|entry| entry.regions[0].clone())
            .expect("a source-map entry")
    };
    let own = admitted
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == owned[0].node)
        .expect("the record is written")
        .occurrences[0]
        .ordinal;
    assert_eq!(
        region(
            application,
            CheckedOccurrenceRole::Expression,
            owned[0].occurrence
        ),
        region(&owned[0].node, CheckedOccurrenceRole::Generated, own),
        "the function's record names the function's own use"
    );
    assert_eq!(
        owned[0].occurrence, 0,
        "the walk reaches the function first"
    );
}

/// The canonical decimal text of an exact integer.
fn integer_text(value: &filament_exact::Integer) -> String {
    let (bounds, storage) = crate::emit::tests::execution();
    value
        .to_decimal_text(&bounds, &storage)
        .expect("decimal text")
        .as_str()
        .to_owned()
}
