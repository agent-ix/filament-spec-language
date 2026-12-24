// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1076 row 8 (FR-391-AC-6): a state clause that names a domain population
//! `M::P` emits FSpec FR-322's population reference, one `relation`/
//! `population` node per declared population read, as operand 0 of the
//! `all_instances` application, and IR's v2 reader admits the package.

use super::population_bound;
use super::population_bound::document;
use super::reachability::{applications, lower_over, lower_package, node_of, Lowered};
use super::*;

/// The `acme/orders` document of TC-1054 with a second population `archive`
/// of `Order`, so a clause on `Person` (covered only by `people`) can name
/// either population of `Order`.
fn two_populations() -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(&document()).unwrap();
    let mut archive = document["populations"][0].clone();
    archive["identity"] = json!("ix://acme/orders/archive");
    archive["displayName"] = json!("ix://acme/orders/archive");
    archive["origin"]["generated"]["generatorIdentity"] = json!("ix://acme/orders/archive");
    archive["origin"]["generated"]["inputIdentities"] = json!(["ix://acme/orders/archive"]);
    document["populations"]
        .as_array_mut()
        .unwrap()
        .push(archive);
    crate::emit::tests::wire_bytes(&document).unwrap()
}

fn clause(name: &str, population: &str) -> String {
    format!(
        "invariant {name} using v on M::Person at current {{ \
         forall(o in allInstances<M::Order>(M::{population}) : true) }}\n"
    )
}

const READS: [(&str, &str); 3] = [("A", "orders"), ("B", "archive"), ("C", "orders")];

fn lower_reads(extra: &str) -> Lowered {
    let clauses: String = READS
        .iter()
        .map(|(name, population)| clause(name, population))
        .collect();
    lower_over(two_populations(), &format!("{extra}{clauses}"))
}

/// The `relation`/`population` nodes of `wire`, by the declaration they own.
fn population_references(wire: &Value) -> Vec<(String, &Value)> {
    let mut found: Vec<(String, &Value)> = nodes(wire)
        .iter()
        .filter(|node| node["node_tag"] == "relation" && node["semantic_form"] == "population")
        .map(|node| (node["owner"]["node"].as_str().unwrap().to_owned(), node))
        .collect();
    found.sort_by(|left, right| left.0.cmp(&right.0));
    found
}

/// The population node each `all_instances` application references as
/// operand 0, in the node order of the wire.
fn operand_zero(wire: &Value) -> Vec<Value> {
    applications(wire, "filament.op.model.all_instances")
        .iter()
        .map(|application| application["body"]["arguments"][0].clone())
        .collect()
}

/// FR-391-AC-6: `A` and `B` reference two nodes, one per declared
/// population, `C` the same node as `A`; each node is the FR-322 shape and
/// the full reader admits the package.
#[trace("TC-1076", "FR-391-AC-6")]
#[test]
fn a_named_population_is_one_reference_node_per_declared_population() {
    let lowered = lower_reads("");
    let references = population_references(&lowered.wire);
    let owners: Vec<&str> = references.iter().map(|(owner, _)| owner.as_str()).collect();
    assert_eq!(
        owners,
        ["ix://acme/orders/archive", "ix://acme/orders/orders"]
    );
    for (_, node) in &references {
        assert_eq!(node["owner"]["kind"], "model");
        assert_eq!(node["owner"]["identity"], "acme/orders");
        assert_eq!(node["semantic_type"], node["node_id"], "self-typed");
        assert_eq!(node["body"], json!({"term": "aggregate", "members": []}));
        assert_eq!(node["dependencies"], json!([]));
        assert!(node["declaration"].is_null());
    }
    assert_ne!(references[0].1["node_id"], references[1].1["node_id"]);

    // Operand 0 of each application is a `reference` to its population's
    // node, and the application lists the node as a dependency.
    let operands = operand_zero(&lowered.wire);
    assert_eq!(operands.len(), 2, "A and C are one application");
    for operand in &operands {
        assert_eq!(operand["term"], "reference");
        let target = node_of(&lowered.wire, &operand["target"]);
        assert_eq!(target["semantic_form"], "population");
    }
    let targets: Vec<&Value> = operands.iter().map(|operand| &operand["target"]).collect();
    let orders = &references[1].1["node_id"];
    assert!(targets.contains(&orders), "A and C reference `orders`");
    assert!(targets.contains(&&references[0].1["node_id"]));
    for application in applications(&lowered.wire, "filament.op.model.all_instances") {
        assert!(application["dependencies"]
            .as_array()
            .unwrap()
            .contains(&application["body"]["arguments"][0]["target"]));
    }

    assert!(lowered.verified, "IR's v2 reader admits the package");
    assert!(lowered.ir.is_ok(), "{:?}", lowered.ir.err());
}

/// FR-391-AC-6: the authored maximum enters through the application's
/// `result_type`, never the population reference, so a bound on `orders`
/// leaves its node key unchanged.
#[trace("TC-1076", "FR-391-AC-6")]
#[test]
fn a_population_bound_leaves_the_reference_node_unchanged() {
    let unbounded = lower_reads("");
    let bounded = lower_reads("bound OrdersBound on M::orders [3]\n");
    assert_eq!(
        population_references(&unbounded.wire)
            .iter()
            .map(|(_, node)| node["node_id"].clone())
            .collect::<Vec<_>>(),
        population_references(&bounded.wire)
            .iter()
            .map(|(_, node)| node["node_id"].clone())
            .collect::<Vec<_>>(),
    );
    let orders = population_references(&unbounded.wire)[1].1["node_id"].clone();
    let result_type = |lowered: &Lowered| {
        let found: Vec<Value> = applications(&lowered.wire, "filament.op.model.all_instances")
            .into_iter()
            .filter(|application| application["body"]["arguments"][0]["target"] == orders)
            .map(|application| application["body"]["result_type"].clone())
            .collect();
        let [one] = found.as_slice() else {
            panic!("one application reads `orders`");
        };
        one.clone()
    };
    assert_ne!(
        result_type(&unbounded),
        result_type(&bounded),
        "the maximum enters through the result type"
    );
    assert!(
        bounded.verified,
        "IR's v2 reader admits the bounded package"
    );
}

/// A `Rush` population overlaps an `Order` constraint anchor without being
/// the anchor population. Adding it expands the constraint census, while the
/// evaluator's body-read bound links remain unchanged.
#[trace("FSpec-FR-322-AC-682", "FSpec-FR-322-AC-683")]
#[test]
fn a_constraint_census_adds_anchor_only_populations_without_evaluator_bounds() {
    let base = population_bound::document();
    let mut extended: Value = serde_json::from_slice(&base).unwrap();
    let mut rushes = extended["populations"][0].clone();
    rushes["identity"] = json!("ix://acme/orders/rushes");
    rushes["displayName"] = json!("ix://acme/orders/rushes");
    rushes["members"] = json!(["ix://acme/orders/Rush"]);
    rushes["origin"]["generated"]["generatorIdentity"] = json!("ix://acme/orders/rushes");
    rushes["origin"]["generated"]["inputIdentities"] = json!(["ix://acme/orders/rushes"]);
    extended["populations"].as_array_mut().unwrap().push(rushes);
    let extended = crate::emit::tests::wire_bytes(&extended).unwrap();

    let constraint = "constraint PopulationLinks using v on M::Order at current { \
                      forall(o in allInstances<M::Person>(M::people) : true) }\n";
    let baseline = lower_over(
        base,
        &format!(
            "bound OrdersBound on M::orders [3]\nbound PeopleBound on M::people [2]\n{constraint}"
        ),
    );
    let lowered = lower_over(
        extended,
        &format!(
            "bound OrdersBound on M::orders [3]\nbound PeopleBound on M::people [2]\n\
             bound RushesBound on M::rushes [4]\n{constraint}"
        ),
    );
    assert!(baseline.ir.is_ok(), "{:?}", baseline.ir.err());
    assert!(baseline.verified, "baseline reader admitted the package");
    assert!(lowered.ir.is_ok(), "{:?}", lowered.ir.err());
    assert!(lowered.verified, "updated reader admitted the package");

    let bounds = |wire: &Value| {
        let [row] = wire["checked_term_data"]["clause_population_bounds"]
            .as_array()
            .unwrap()
            .as_slice()
        else {
            panic!("one state-constraint evaluator-bound row");
        };
        row["bounds"]
            .as_array()
            .unwrap()
            .iter()
            .map(|bound| {
                let population_node = nodes(wire)
                    .iter()
                    .find(|node| node["node_id"] == bound["bound"])
                    .expect("the bound node is emitted");
                let maximum = population_node["body"]["members"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|member| member["name"] == "max")
                    .expect("bounded population has a max member")["value"]["value"]
                    .clone();
                (bound["model"].clone(), bound["population"].clone(), maximum)
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        bounds(&baseline.wire),
        bounds(&lowered.wire),
        "adding an anchor-only census population must not widen evaluator bounds"
    );
    assert_eq!(
        bounds(&lowered.wire),
        vec![(
            json!("acme/orders"),
            json!("ix://acme/orders/people"),
            json!("2")
        )]
    );

    let [census_row] = baseline.wire["checked_term_data"]["clause_population_domains"]
        .as_array()
        .unwrap()
        .as_slice()
    else {
        panic!("one baseline state-constraint census row");
    };
    let orders = census_row["domains"]
        .as_array()
        .unwrap()
        .iter()
        .find(|domain| domain["population"] == "ix://acme/orders/orders")
        .expect("the context population is in the census");
    assert_eq!(orders["maximum"], "3");

    let [census_row] = lowered.wire["checked_term_data"]["clause_population_domains"]
        .as_array()
        .unwrap()
        .as_slice()
    else {
        panic!("one extended state-constraint census row");
    };
    let rush = census_row["domains"]
        .as_array()
        .unwrap()
        .iter()
        .find(|domain| domain["population"] == "ix://acme/orders/rushes")
        .expect("the anchor-overlapping Rush population is in the census");
    assert_eq!(rush["maximum"], "4");
}

/// A state constraint emits its context bound only when its condition reads
/// that population, both when the context is its member type and when the
/// population member type is a supertype of the context.
#[trace("FSpec-FR-322-AC-683")]
#[test]
fn a_constraint_context_bound_is_projected_only_when_the_condition_reads_it() {
    let document = population_bound::document();
    for (context, context_label) in [("Order", "own"), ("Rush", "supertype")] {
        for (reads_orders, expected_bound_count) in [(false, 0), (true, 1)] {
            let body = if reads_orders {
                "forall(o in allInstances<M::Order>(M::orders) : true)"
            } else {
                "forall(p in allInstances<M::Person>(M::people) : true)"
            };
            let source = format!(
                "bound OrdersBound on M::orders [3]\n\
                 constraint ContextBound using v on M::{context} at current {{ {body} }}\n"
            );
            let lowered = lower_over(document.clone(), &source);
            assert!(
                lowered.ir.is_ok(),
                "{context_label} context, reads_orders={reads_orders}: {:?}",
                lowered.ir.err()
            );
            assert!(
                lowered.verified,
                "{context_label} context, reads_orders={reads_orders}: strict reader admits"
            );

            let [row] = lowered.wire["checked_term_data"]["clause_population_bounds"]
                .as_array()
                .unwrap()
                .as_slice()
            else {
                panic!("one state-constraint bound row");
            };
            let bounds = row["bounds"].as_array().unwrap();
            assert_eq!(bounds.len(), expected_bound_count);
            if reads_orders {
                assert_eq!(bounds[0]["population"], "ix://acme/orders/orders");
            }

            let [census] = lowered.wire["checked_term_data"]["clause_population_domains"]
                .as_array()
                .unwrap()
                .as_slice()
            else {
                panic!("one state-constraint census row");
            };
            let context_population = census["domains"]
                .as_array()
                .unwrap()
                .iter()
                .find(|domain| domain["population"] == "ix://acme/orders/orders")
                .expect("the context population remains in the census");
            assert_eq!(context_population["maximum"], "3");
        }
    }
}

/// A state clause body and its operation frame can name the same population;
/// the retained evaluator-bound row keeps one entry, as it did before census
/// domains were selected separately.
#[trace("FR-391-AC-6", "FSpec-FR-322-AC-682")]
#[test]
fn an_operation_clause_body_and_frame_share_one_population_bound() {
    let document =
        crate::emit::tests::wire_bytes(&super::receiver_frames::fixture::document(&["noop"], &[]))
            .unwrap();
    let lowered = lower_package(
        document,
        ("test/orders", "1.0.0"),
        "",
        "bound CountersBound on M::counters [3]\n\
         pre ReadsCounters using v on M::Counter::noop { \
         forall(c in allInstances<M::Counter>(M::counters) : true) }\n",
    );
    assert!(lowered.verified, "the strict reader admits the package");
    assert!(lowered.ir.is_ok(), "{:?}", lowered.ir.err());

    let [row] = lowered.wire["checked_term_data"]["clause_population_bounds"]
        .as_array()
        .unwrap()
        .as_slice()
    else {
        panic!("one operation-clause evaluator-bound row");
    };
    let bounds = row["bounds"].as_array().unwrap();
    assert_eq!(bounds.len(), 1, "body and frame share one population");
    assert_eq!(bounds[0]["population"], "ix://test/orders/counters");
}

#[path = "../../../../fsl-semantics/tests/support/named_population.rs"]
#[allow(
    clippy::duplicate_mod,
    reason = "the fsl-eval and fsl-semantics tests load the same fixture"
)]
mod counter;

const GROW_A: &str = "pre A using v on M::Widget::grow { \
                      forall(o in allInstances<M::Counter>(M::counters) : true) }\n";
const GROW_B: &str = "pre B using v on M::Widget::grow { \
                      forall(o in allInstances<M::Counter>(M::archive) : true) }\n";
const GROW_C: &str = "pre C using v on M::Widget::grow { \
                      forall(o in allInstances<M::Counter>(M::counters) : true) }\n";

/// The `test/counter` unit `declarations` emitted, with the `counters` and
/// `archive` documents the reader needs, and the full I2 read of it.
fn counter_unit(archive: bool, declarations: &str) -> (Emission, Read) {
    let mut owner = None;
    let checked = counter::check_with_checker(archive, "", declarations, |unit, evaluator| {
        let mut budget = crate::UseEmissionBudget::new(ceiling(), &filament_exact::Cancel::new());
        let graph = budget
            .check_source(
                unit,
                CheckMode::Linked,
                CheckingLimits::default(),
                evaluator,
                false,
            )
            .map_err(|refusal| match refusal {
                fsl_semantics::check::SourcePreparedCheckRefusal::Check(refusals) => refusals,
                fsl_semantics::check::SourcePreparedCheckRefusal::Source(refusal) => {
                    panic!("the fixture source preparation is admitted: {refusal:?}")
                }
            })?;
        owner = Some(budget);
        Ok(graph)
    })
    .unwrap_or_else(|refusals| panic!("{declarations}: {refusals:?}"));
    let package = crate::link_prepared(
        checked.graph,
        owner.expect("the check kept its source-use owner"),
    )
    .expect("the original source owner links");
    let emission = emit_checked(&package).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let mut evidence = read_evidence(&emission);
    for (identity, document) in checked.packages.iter() {
        evidence
            .insert_domain_package_document(identity.clone(), document.to_json_bytes())
            .expect("a fresh evidence key");
    }
    let read = read_with(&emission, &evidence);
    (emission, read)
}

fn reference_owners(emission: &Emission) -> Vec<String> {
    population_references(&wire(emission))
        .into_iter()
        .map(|(owner, _)| owner)
        .collect()
}

/// FR-391-AC-6: the AC's own unit, `A`, `B` and `C`, is admitted by the full reader and holds one
/// reference per declared population read.
#[trace("TC-1076", "FR-391-AC-6")]
#[test]
fn the_ac_6_unit_is_admitted_by_the_full_reader() {
    let (emission, read) = counter_unit(true, &format!("{GROW_A}{GROW_B}{GROW_C}"));
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    assert_eq!(
        reference_owners(&emission),
        [counter::ident("archive"), counter::ident("counters")]
    );
}

/// FR-391-AC-6: a `lookup` and an `allInstances` over one population share
/// its one node, a population domain and a `holds` atom emit it too, and the
/// reader admits each package.
#[trace("TC-1076", "FR-391-AC-6")]
#[test]
fn lookup_domain_and_holds_forms_share_one_admitted_node() {
    let units = [
        "pre Found using m on M::Counter::bump { \
         lookup<M::Counter>(M::counters, self) absent refused = self }\n\
         pre Room using v on M::Counter::bump { \
         forall(o in allInstances<M::Counter>(M::counters) : o.v < 2) }\n",
        "post P using v on M::Counter::bump { forall(o in M::counters : o.v < 2) }\n",
        "temporal C using t over (w: M::Watch) clock \"model-steps\" on origin { \
         eventually holds(forall(x in M::counters : x.v < 2)) }\n",
    ];
    for unit in units {
        let (emission, read) = counter_unit(false, unit);
        assert!(matches!(read, Read::Verified { .. }), "{unit}: {read:?}");
        assert_eq!(
            reference_owners(&emission),
            [counter::ident("counters")],
            "{unit}"
        );
    }
}

#[trace("FR-391-AC-6", "FSpec-FR-322-AC-51")]
#[test]
fn a_model_owned_population_still_cannot_carry_a_source_declaration() {
    use filament_contract_model::{
        CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2ReadResult,
    };
    let lowered = lower_reads("");
    assert!(
        lowered.ir.is_ok(),
        "the genuine model population package admits"
    );
    let emission = emit_checked(&lowered.package).expect("the original package emits");
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document("acme/orders", two_populations())
        .unwrap();
    let mut raw: Value = serde_json::from_slice(emission.package().bytes()).unwrap();
    let read = CheckedPackageV2::read(
        emission.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
    );
    assert!(
        matches!(&read, CheckedPackageV2ReadResult::Admitted(_)),
        "original strict admission: {read:?}"
    );
    drop(read);
    let population = raw["semantic_graph"]["nodes"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["node_tag"] == "relation" && node["semantic_form"] == "population")
        .unwrap();
    assert_eq!(population["owner"]["kind"], "model");
    assert!(population.get("declaration").is_none());
    population["declaration"] = json!({"qualified_name":["orders"]});
    let bytes = filament_canonical::to_vec(
        &raw,
        fsl_package_base::internal::canonical_limits(ceiling()),
    )
    .unwrap();
    assert!(
        matches!(
            CheckedPackageV2::read(&bytes, CheckedPackageReadLimits::bounded(), &evidence),
            CheckedPackageV2ReadResult::Refused(_)
        ),
        "only the original source-owned population permits declaration"
    );
}
