// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 guard tests for the EN-5 producer/checker split (QSL-3501): for
//! each derived member the checker must re-derive itself, a certificate the
//! analyzer wrote is changed in that one member, consistently in every row
//! and key, and the in-process check entry must reject it with the named
//! rule. The expected rules come from the checker contract (FR-201's rules,
//! `ProbabilityDocumentError`'s "Targets or optimization differ from the
//! independently checked claim"), not from a run. They pass on today's
//! entries and must stay green when the producer derives these members with
//! its own code.

use crate::long_run_certificate::availability_with_claims;
use crate::prob_world::{self, World};
use crate::probability_forgery_support::{
    accepted, change_every_key, check, product_key, proof, rational,
};
use fsl_replay::{
    ExactProbabilityCertificateCheck, ProbabilityCertificateLocus, ProbabilityCertificatePart,
    ProbabilityCertificateRejection, ProbabilityCertificateRule, ProbabilityDocumentError,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

/// A `>= c` quantile, a bounded reachability over the bound message `m`
/// under a workload and under every scheduler, an `on each` reachability and
/// a fair bounded reachability, over the `link` model: two sends at most,
/// `send_a` lost with 1/10 and `send_b` with 1/5.
const LINK: &str = "probabilistic Strict using ev on M over (m: M::Msg) under every scheduler on origin { quantile 0.95 of (steps from holds(true) until holds(m.delivered) within 4) >= 2 }\n\
     probabilistic Over using ev on M over (m: M::Msg) under Even on origin { probability >= 0.97 [ eventually[0,2] holds(m.delivered) ] }\n\
     probabilistic Every using ev on M over (m: M::Msg) under every scheduler on origin { probability >= 0.95 [ eventually[0,2] holds(m.delivered) ] }\n\
     probabilistic Each using inf on M under Even on each (k: M::Msg) when (not k.delivered) { probability >= rational(9,10) [ eventually holds(k.delivered) ] }\n\
     probabilistic BoundedFair using ev on M over (m: M::Msg) under every scheduler fair weak Msg::send_a fair strong each Msg::send_b on origin { probability >= 0.95 [ eventually[0,2] holds(m.delivered) ] }\n";

fn link() -> World {
    World::new(&prob_world::link(LINK))
}

fn objective_mismatch(world: &World, name: &str, document: &Value) {
    assert!(
        matches!(
            check(world, name, document),
            Err(ProbabilityDocumentError::ObjectiveMismatch)
        ),
        "{name}"
    );
}

fn rejected_at(world: &World, name: &str, document: &Value) -> ProbabilityCertificateRejection {
    match check(world, name, document) {
        Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) => rejection,
        other => panic!("{name}: a rejection, not {other:?}"),
    }
}

/// The row of `rows` whose value is `value`.
fn row_with<'a>(rows: &'a mut [Value], value: &Value) -> &'a mut Value {
    rows.iter_mut()
        .find(|row| &row["value"] == value)
        .unwrap_or_else(|| panic!("a row of value {value}"))
}

/// The objective of a `>= c` quantile is strict (FR-1043: the claim holds
/// when the mass of `M < c` stays below the level, so the comparison is
/// `lt`). A document whose strictness is flipped, whose threshold `c` or
/// whose level is changed states another objective and is refused.
#[trace("FR-1051-AC-25")]
#[test]
fn a_flipped_strictness_or_a_changed_threshold_of_the_objective_is_refused() {
    let world = link();
    let document = proof(&world, "Strict");
    assert!(accepted(&check(&world, "Strict", &document)));
    let measure = &document["objective"]["measure"];
    assert_eq!(measure["comparison"], "lt", "{measure}");
    assert_eq!(measure["threshold"], rational(2, 1), "{measure}");
    assert_eq!(measure["level"], rational(19, 20), "{measure}");
    for (member, value) in [
        ("comparison", json!("ge")),
        ("comparison", json!("le")),
        ("threshold", rational(3, 1)),
        ("threshold", rational(1, 1)),
        ("level", rational(9, 10)),
    ] {
        let mut changed = document.clone();
        changed["objective"]["measure"][member] = value;
        objective_mismatch(&world, "Strict", &changed);
    }
}

/// The optimization a reachability claim over every scheduler checks is the
/// minimum for a `>=` bound (FR-201); a document stating the maximum is
/// refused, and so is a workload claim's document stating a scheduler
/// optimization.
#[trace("FR-1051-AC-25")]
#[test]
fn a_changed_optimization_of_the_objective_is_refused() {
    let world = link();
    for (name, stated, other) in [
        ("Every", "minimum", "maximum"),
        ("Over", "workload", "minimum"),
    ] {
        let document = proof(&world, name);
        assert_eq!(document["objective"]["optimization"], stated, "{name}");
        let mut changed = document.clone();
        changed["objective"]["optimization"] = json!(other);
        objective_mismatch(&world, name, &changed);
    }
}

/// Every scheduler can send `b` twice: the minimum delivery mass from the
/// start is `1 - (1/5)^2 = 24/25`, after one loss `4/5`, so the start needs
/// rank 2 and the state after one loss rank 1. The start's rank lowered by
/// one makes no progress over its successor and is rejected `RankBroken` at
/// the start.
#[trace("FR-1051-AC-25")]
#[test]
fn a_rank_lowered_by_one_is_rejected_at_its_state() {
    let world = link();
    let document = proof(&world, "Every");
    let start = document["values"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["value"] == rational(24, 25))
        .expect("the start has value 24/25")["state"]
        .clone();
    let rank = |document: &Value| {
        document["ranking"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["state"] == start)
            .expect("the start is ranked")["rank"]
            .clone()
    };
    assert_eq!(rank(&document), json!(2));
    let mut changed = document.clone();
    for row in changed["ranking"].as_array_mut().unwrap() {
        if row["state"] == start {
            row["rank"] = json!(1);
        }
    }
    let rejection = rejected_at(&world, "Every", &changed);
    assert_eq!(rejection.rule, ProbabilityCertificateRule::RankBroken);
    assert_eq!(
        rejection.at,
        ProbabilityCertificateLocus::ProductState(product_key(&start))
    );
}

/// The `on each` instance `m` starts undelivered, so it activates at once;
/// under `Even` a send is lost with `1/2 * 1/10 + 1/2 * 1/5 = 3/20`, so the
/// numerator at the start is `1 - (3/20)^2 = 391/400` over a denominator
/// of 1. A numerator of `99/100` still meets the threshold `9/10` but not
/// the start's equation, and is rejected `InequalityFails` at the start's
/// numerator.
#[trace("FR-1051-AC-25")]
#[test]
fn an_on_each_value_changed_is_rejected_at_its_part() {
    let world = link();
    let document = proof(&world, "Each");
    assert_eq!(document["conditional"]["mode"], "ratio");
    let mut changed = document.clone();
    let row = row_with(
        changed["conditional"]["numerator"]["values"]
            .as_array_mut()
            .unwrap(),
        &rational(391, 400),
    );
    let start = row["state"].clone();
    row["value"] = rational(99, 100);
    let rejection = rejected_at(&world, "Each", &changed);
    assert_eq!(rejection.rule, ProbabilityCertificateRule::InequalityFails);
    let ProbabilityCertificateLocus::ProductPart { key, part } = rejection.at else {
        panic!("the locus names the part: {:?}", rejection.at);
    };
    assert_eq!(part, ProbabilityCertificatePart::Numerator);
    assert_eq!(key, product_key(&start));
}

/// FR-196: each product key names the claim's `over` binding, `m`. A
/// document naming `n` in every key, targets included, is consistent with
/// itself but names targets the checker's own binding does not reach.
#[trace("FR-1051-AC-25")]
#[test]
fn a_binding_reference_changed_in_every_key_is_refused() {
    let world = link();
    let document = proof(&world, "Over");
    let mut changed = document.clone();
    change_every_key(&mut changed, &|key| {
        assert_eq!(key[1]["identity"], "m", "{key}");
        key[1]["identity"] = json!("n");
    });
    assert_ne!(changed, document);
    objective_mismatch(&world, "Over", &changed);
}

/// The formula monitor's state key names its context: the claim's
/// activation and the instance each parameter is bound to, `m`. A document
/// whose every monitor key binds the parameter to `n` is refused as the
/// binding reference is.
#[trace("FR-1051-AC-25")]
#[test]
fn a_monitor_context_key_changed_in_every_key_is_refused() {
    fn rebind(value: &mut Value, count: &std::cell::Cell<usize>) {
        match value {
            Value::Array(items) if items.len() == 2 && items[0] == "instance" => {
                assert_eq!(items[1], "m");
                items[1] = json!("n");
                count.set(count.get() + 1);
            }
            Value::Array(items) => items.iter_mut().for_each(|item| rebind(item, count)),
            Value::Object(members) => members
                .values_mut()
                .for_each(|member| rebind(member, count)),
            _ => {}
        }
    }
    let world = link();
    let document = proof(&world, "Over");
    let mut changed = document.clone();
    let count = std::cell::Cell::new(0);
    change_every_key(&mut changed, &|key| {
        assert_eq!(key[5][0], "formula", "{key}");
        rebind(&mut key[5], &count);
    });
    assert!(count.get() > 0, "the monitor keys name the instance");
    objective_mismatch(&world, "Over", &changed);
}

/// A fairness record dropped or altered (another kind, another target) states
/// a fairness set the claim does not have, and is refused.
fn fairness_records_are_rederived(world: &World, name: &str, profile: &str) {
    let document = proof(world, name);
    assert_eq!(
        document["objective"]["profile"],
        format!("filament.probability-objective/{profile}"),
        "{name}"
    );
    assert!(accepted(&check(world, name, &document)), "{name}");
    let records = document["objective"]["fairness"].as_array().unwrap().len();
    assert!(records > 0, "{name}");
    for record in 0..records {
        let mut dropped = document.clone();
        dropped["objective"]["fairness"]
            .as_array_mut()
            .unwrap()
            .remove(record);
        objective_mismatch(world, name, &dropped);
        let mut kind = document.clone();
        let fairness = &mut kind["objective"]["fairness"][record]["fairness_kind"];
        *fairness = json!(if fairness == "strong" {
            "weak"
        } else {
            "strong"
        });
        objective_mismatch(world, name, &kind);
        let mut target = document.clone();
        target["objective"]["fairness"][record]["target"]["name"] = json!("absent_operation");
        objective_mismatch(world, name, &target);
    }
}

/// `bounded-fair-eventual/v1`: two records, weak `send_a` and strong each
/// `send_b`.
#[trace("FR-1051-AC-25")]
#[test]
fn a_bounded_fair_record_dropped_or_altered_is_refused() {
    fairness_records_are_rederived(&link(), "BoundedFair", "bounded-fair-eventual/v1");
}

/// `cyclic-mdp-fair-eventual/v1`: strong fairness to `go` from the waiting
/// state.
#[trace("FR-1051-AC-25")]
#[test]
fn a_cyclic_mdp_fair_record_dropped_or_altered_is_refused() {
    let world = World::new(&prob_world::fair_bounds_w(
        "probabilistic Fair using inf on M over (w: M::W) under every scheduler fair strong W::go on origin { probability >= rational(1,2) [ eventually holds(w.g) ] }",
    ));
    fairness_records_are_rederived(&world, "Fair", "cyclic-mdp-fair-eventual/v1");
}

/// `dtmc-long-run/v1` under every scheduler: strong fairness to `flip`.
#[trace("FR-1051-AC-25")]
#[test]
fn a_long_run_fair_record_dropped_or_altered_is_refused() {
    let world = World::new(&prob_world::process(
        "probabilistic Fair using inf on M over (p: M::Proc) under every scheduler fair strong Proc::flip on origin { long_run_fraction holds(p.done) >= rational(99,100) }\n",
    ));
    fairness_records_are_rederived(&world, "Fair", "dtmc-long-run/v1");
}

/// `dtmc-weighted-long-run/v1` carries no fairness set (FR-199: a fairness
/// set belongs to `every scheduler` and the unweighted form), under a
/// workload or every scheduler: a document of each that carries one record
/// is refused as outside the profile.
#[trace("FR-1051-AC-25")]
#[test]
fn a_fairness_record_added_to_a_weighted_long_run_document_is_refused() {
    let fair = World::new(&prob_world::process(
        "probabilistic Fair using inf on M over (p: M::Proc) under every scheduler fair strong Proc::flip on origin { long_run_fraction holds(p.done) >= rational(99,100) }\n",
    ));
    let record = proof(&fair, "Fair")["objective"]["fairness"][0].clone();
    let workload = availability_with_claims(
        "probabilistic Weighted using inf on M over (s: M::Server) under Steady on origin { long_run_fraction holds(s.phase = 0) weighted by cost >= rational(600,601) }\n".to_owned(),
        "reward cost on Server::tick = 1;\nreward cost on Server::repair = 3;\n",
    );
    let every = World::new(&prob_world::avail2(
        "reward cost on Server::tick = 1;\n\
         reward cost on Server::repair_fast = 1;\n\
         reward cost on Server::repair_slow = 3;\n\
         probabilistic Weighted using inf on M over (s: M::Server) under every scheduler on origin { long_run_fraction holds(s.up) weighted by cost >= rational(1000,1003) }\n",
    ));
    for world in [&workload, &every] {
        let document = proof(world, "Weighted");
        assert_eq!(
            document["objective"]["profile"],
            "filament.probability-objective/dtmc-weighted-long-run/v1"
        );
        assert_eq!(document["objective"]["fairness"], json!([]));
        let mut changed = document.clone();
        changed["objective"]["fairness"] = json!([record.clone()]);
        assert!(matches!(
            check(world, "Weighted", &changed),
            Err(ProbabilityDocumentError::Unsupported)
        ));
    }
}
