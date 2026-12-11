// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-336 (TC-846): a temporal clause's requirement record is computed from
//! checked types alone, so a clause over a population with no declared
//! maximum keeps that population's domain, over TC-458's `ConfigVersion`
//! fixture package (`crate::model_operations`).

use filament_checked::model::capability::Capability;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::{Identifier, NodeKey, PathSegment};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::bound::DomainKind;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    check_clauses, claim_requirements, fsl_population, ClauseCheck, TemporalTraceFamily,
};
use fsl_semantics::family::{ClaimExtent, FamilyContract};
use ix_trace_rs::trace;
use serde_json::json;

/// A structural fixture node key named `name`.
fn fixture_node(name: &str) -> NodeKey {
    NodeKey::new("fixture", vec![PathSegment::Text(name.to_owned())], 0)
        .expect("a fixture node key is well formed")
}

use crate::model_operations::{
    add_sub_type, admit_and_assemble, admit_and_assemble_with_profiles, archive_population,
    attempt_update_modifies_version_number, config_version_document,
    config_version_document_with_population,
};

const INFINITE: &str = "filament.temporal.infinite-trace/v1";

/// ADR-018 §6's `ReachesTwo` under `fair weak each`, with `declarations`
/// (e.g. a `bound`) written before it.
fn reaches_two(declarations: &str) -> (Vec<u8>, ClauseCheck) {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        serde_json::json!([]),
    );
    let clause = "temporal ReachesTwo using t over (c: Config::ConfigVersion) \
         clock \"model-steps\" on origin \
         { fair weak each Config::ConfigVersion::attemptUpdate; \
         always eventually holds(c.versionNumber = 2) }";
    let package = admit_and_assemble_with_profiles(
        &document,
        &format!("profile t = \"{INFINITE}\";\n"),
        &format!("{declarations}\n{clause}"),
    )
    .unwrap_or_else(|refusal| panic!("the unit assembles: {refusal:?}"));
    let mut checked = check_clauses(&package);
    match checked.pop() {
        Some(Ok(checked)) if checked.0.name() == "ReachesTwo" => (document, checked),
        other => panic!("one checked ReachesTwo, not {other:?}"),
    }
}

/// The unit's package checked with no temporal clause: the graph that keys
/// the `config_history` population.
fn graph(document: &[u8]) -> SourceCheckedGraph {
    admit_and_assemble(document)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the unit checks")
}

fn identifier(text: &str) -> Identifier {
    Identifier::new(text).expect("an identifier")
}

/// FR-336-AC-1: `ReachesTwo` over `config_history`, declared with no
/// maximum, records (`temporal-satisfaction`, `Unbounded`) with the
/// population's domain beside the formula's. The record is a function of
/// the checked clause and its nodes alone: a request's universe is no
/// input to it.
#[trace("TC-846", "FR-336-AC-1")]
#[test]
fn an_unbounded_population_stays_in_the_requirement_record() {
    let (document, clause) = reaches_two("");
    let graph = graph(&document);
    let population = graph
        .population_domain(&identifier("Config"), &identifier("config_history"))
        .expect("keyed")
        .expect("config_history resolves");
    let [claim] = TemporalTraceFamily::requirements(&clause)
        .try_into()
        .expect("one claim");
    let [domain] = claim.populations() else {
        panic!("config_history has no maximum: {:?}", claim.populations());
    };
    assert_eq!(
        graph.population_key(fsl_population(domain)).as_ref(),
        Ok(&population)
    );

    let (clause_node, over) = (fixture_node("clause"), fixture_node("over"));
    let record = claim_requirements(
        &claim,
        None,
        clause_node.clone(),
        std::slice::from_ref(&over),
        std::slice::from_ref(&population),
        &[],
    )
    .expect("keyed");
    assert_eq!(record.kind(), Capability::TemporalSatisfaction);
    let ClaimExtent::Unbounded(domains) = record.extent() else {
        panic!("unbounded: {:?}", record.extent());
    };
    assert_eq!(domains.kind(&population), Some(DomainKind::Population));
    assert_eq!(
        domains.kind(&DomainKey::Node {
            node: clause_node.clone(),
            path: Vec::new()
        }),
        Some(DomainKind::InfiniteTrace)
    );
    // A population domain is keyed by the caller; none is invented.
    assert!(claim_requirements(&claim, None, clause_node, &[over], &[], &[]).is_err());
}

/// FR-380: an authored `bound` makes the population finite, so the record
/// holds no population domain and needs no key for one.
#[trace("TC-846")]
#[test]
fn a_bounded_population_joins_no_domain() {
    let (_, clause) = reaches_two("bound Cap on Config::config_history [3]");
    let [claim] = TemporalTraceFamily::requirements(&clause)
        .try_into()
        .expect("one claim");
    assert!(claim.populations().is_empty());
    let record = claim_requirements(
        &claim,
        None,
        fixture_node("clause"),
        &[fixture_node("over")],
        &[],
        &[],
    )
    .expect("keyed");
    let ClaimExtent::Unbounded(domains) = record.extent() else {
        panic!("the formula is infinite-trace: {:?}", record.extent());
    };
    assert_eq!(domains.len(), 1);
}

/// A second population covering the `over` type does not refuse the clause:
/// the checked clause ranges over both unbounded populations, and its
/// requirement record carries one population domain for each beside the
/// formula's (FR-125 Instancing admits several populations).
#[trace("TC-846")]
#[test]
fn two_populations_of_the_over_type_are_both_domains_of_the_clause() {
    let document = config_version_document_with_population(
        attempt_update_modifies_version_number(),
        archive_population(),
    );
    let clause = "temporal ReachesTwo using t over (c: Config::ConfigVersion) \
         clock \"model-steps\" on origin { always eventually holds(c.versionNumber = 2) }";
    let package = admit_and_assemble_with_profiles(
        &document,
        &format!("profile t = \"{INFINITE}\";\n"),
        clause,
    )
    .unwrap_or_else(|refusal| panic!("the unit assembles: {refusal:?}"));
    let checked = match check_clauses(&package).pop() {
        Some(Ok(checked)) => checked,
        other => panic!("the clause is admitted: {other:?}"),
    };
    let [claim] = TemporalTraceFamily::requirements(&checked)
        .try_into()
        .expect("one claim");
    let graph = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the unit checks");
    let keys: Vec<DomainKey> = ["config_history", "archive"]
        .iter()
        .map(|name| {
            graph
                .population_domain(&identifier("Config"), &identifier(name))
                .expect("keyed")
                .expect("the population resolves")
        })
        .collect();
    assert_eq!(claim.populations().len(), 2);
    // The production record the checker keys for the clause names each
    // population as its own domain.
    let [production] = graph
        .requirements()
        .values()
        .filter(|record| record.requirements().kind() == Capability::TemporalSatisfaction)
        .collect::<Vec<_>>()
        .try_into()
        .unwrap_or_else(|records: Vec<_>| panic!("one clause record: {}", records.len()));
    let ClaimExtent::Unbounded(produced) = production.requirements().extent() else {
        panic!("unbounded: {:?}", production.requirements().extent());
    };
    for key in &keys {
        assert_eq!(produced.kind(key), Some(DomainKind::Population));
    }
    assert_ne!(keys[0], keys[1]);
    let record = claim_requirements(
        &claim,
        None,
        fixture_node("clause"),
        &[fixture_node("over")],
        &keys,
        &[],
    )
    .expect("keyed");
    let ClaimExtent::Unbounded(domains) = record.extent() else {
        panic!("unbounded: {:?}", record.extent());
    };
    for key in &keys {
        assert_eq!(domains.kind(key), Some(DomainKind::Population));
    }
    assert!(claim_requirements(
        &claim,
        None,
        fixture_node("clause"),
        &[fixture_node("over")],
        &keys[..1],
        &[],
    )
    .is_err());
}

/// FR-336-AC-7: a subtype population overlaps the `over` type for temporal
/// requirement records, while an unrelated population contributes no domain.
#[trace("TC-846", "FR-336-AC-7")]
#[test]
fn subtype_populations_overlap_temporal_domains_but_unrelated_ones_do_not() {
    let mut archive = archive_population();
    archive["members"] = json!(["ix://example/config-version/Sub"]);
    let document =
        config_version_document_with_population(attempt_update_modifies_version_number(), archive);
    let document = add_sub_type(document, &["ix://example/config-version/config_history"]);
    let mut envelope: serde_json::Value =
        serde_json::from_slice(&document).expect("the model fixture is valid JSON");
    let unrelated = "ix://example/config-version/Unrelated";
    envelope["types"]
        .as_array_mut()
        .expect("types is an array")
        .push(json!({
            "identity": unrelated,
            "displayName": unrelated,
            "kind": {"module": "example/config-version", "name": "object_type"},
            "roles": [],
            "origin": {"generated": {
                "generatorIdentity": unrelated,
                "generatorVersion": "1.0.0",
                "inputIdentities": [unrelated]
            }},
            "constraints": [],
            "extensions": [],
            "unknownPolicy": "reject",
            "supertypes": [],
            "fields": [],
            "operations": []
        }));
    let unrelated_population = "ix://example/config-version/unrelated_history";
    envelope["populations"]
        .as_array_mut()
        .expect("populations is an array")
        .push(json!({
            "identity": unrelated_population,
            "displayName": unrelated_population,
            "kind": {"module": "example/config-version", "name": "population"},
            "members": [unrelated],
            "extent": "closed",
            "origin": {"generated": {
                "generatorIdentity": unrelated_population,
                "generatorVersion": "1.0.0",
                "inputIdentities": [unrelated_population]
            }}
        }));
    let document = serde_json::to_vec(&envelope).expect("the model fixture serializes");
    let clause = "temporal ReachesTwo using t over (c: Config::ConfigVersion) \
         clock \"model-steps\" on origin { always eventually holds(c.versionNumber = 2) }";
    let package = admit_and_assemble_with_profiles(
        &document,
        &format!("profile t = \"{INFINITE}\";\n"),
        clause,
    )
    .unwrap_or_else(|refusal| panic!("the unit assembles: {refusal:?}"));
    let checked = match check_clauses(&package).pop() {
        Some(Ok(checked)) => checked,
        other => panic!("the clause is admitted: {other:?}"),
    };
    let [claim] = TemporalTraceFamily::requirements(&checked)
        .try_into()
        .expect("one claim");
    let graph = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the unit checks");
    let keys: Vec<DomainKey> = ["archive", "config_history"]
        .iter()
        .map(|name| {
            graph
                .population_domain(&identifier("Config"), &identifier(name))
                .expect("keyed")
                .expect("the population resolves")
        })
        .collect();
    let actual: Vec<DomainKey> = claim
        .populations()
        .iter()
        .map(|domain| {
            graph
                .population_key(fsl_population(domain))
                .expect("population key")
        })
        .collect();
    assert_eq!(
        actual, keys,
        "both matching populations appear in declaration order"
    );
    assert_eq!(
        claim.populations().len(),
        2,
        "each matching population appears once"
    );

    let [record] = graph
        .requirements()
        .values()
        .filter(|record| record.requirements().kind() == Capability::TemporalSatisfaction)
        .collect::<Vec<_>>()
        .try_into()
        .unwrap_or_else(|records: Vec<_>| panic!("one clause record: {}", records.len()));
    let ClaimExtent::Unbounded(domains) = record.requirements().extent() else {
        panic!("unbounded: {:?}", record.requirements().extent());
    };
    assert_eq!(
        domains.len(),
        3,
        "two populations and the infinite-trace domain"
    );
    for key in &keys {
        assert_eq!(domains.kind(key), Some(DomainKind::Population));
    }
    let unrelated_key = graph
        .population_domain(&identifier("Config"), &identifier("unrelated_history"))
        .expect("keyed")
        .expect("unrelated population resolves");
    assert_eq!(domains.kind(&unrelated_key), None);
}
