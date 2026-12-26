// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: hyper match, intervals, alignment and per-trace fairness
//! settle over the admitted package with no source, to the document the
//! source route gives.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, package_selection, request_over, Run, Workspace, HANDOFF,
};
use crate::hyper_world::{
    ident, non_interference, opaque, request_files_over_starts, Vault, STARTS,
};

mod interval_stops;

/// Settle `claim` of `declaration` over `vault` from the source and from the
/// admitted package alone, and assert the one document and verdict.
fn parity(name: &str, vault: Vault, declaration: &str, claim: &str, expected: &str, exit: i32) {
    vault_parity(name, vault, false, declaration, claim, expected, exit);
}

fn vault_parity(
    name: &str,
    vault: Vault,
    reset: bool,
    declaration: &str,
    claim: &str,
    expected: &str,
    exit: i32,
) -> (Workspace, Vec<u8>, Value) {
    let files = request_files_over_starts(vault, reset, &STARTS, declaration);
    file_parity(name, files, claim, expected, exit)
}

fn file_parity(
    name: &str,
    files: (String, Vec<u8>, Vec<Vec<u8>>),
    claim: &str,
    expected: &str,
    exit: i32,
) -> (Workspace, Vec<u8>, Value) {
    let (ws, bytes, source, package) = analyze_pair(name, files, claim);
    assert_eq!(source.exit, exit, "{name}: {}", source.document());
    assert_eq!(label(&source.item(0)), expected, "{}", source.document());
    assert_eq!(package.exit, source.exit, "{name}: {}", package.document());
    assert_eq!(
        label(&package.item(0)),
        expected,
        "the package settles the clause: {}",
        package.document()
    );
    for member in ["record", "certificate", "counterexample", "replay"] {
        assert_eq!(
            package.item(0)[member],
            source.item(0)[member],
            "{member}: {}",
            package.document()
        );
    }
    (ws, bytes, package.item(0))
}

fn analyze_pair(
    name: &str,
    (unit, model, snapshots): (String, Vec<u8>, Vec<Vec<u8>>),
    claim: &str,
) -> (Workspace, Vec<u8>, Run, Run) {
    let ws = Workspace::new(name);
    let source_path = request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [{"claim": claim}]}),
    );
    let source = analyze(&source_path);
    let request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("request bytes"))
            .expect("request JSON");
    let (members, bytes) = package_selection(&ws, &request["request"]);
    ws.write("program.fsl", b"not a native unit");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove retained sources");
    let package = analyze(
        &ws.write(
            "package-analyze.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    (ws, bytes, source, package)
}

/// FR-940-AC-16, AC-17: a `match` row that compares the operations of the two
/// traces is carried by the package, so the package route settles a refuted
/// claim to the source route's counterexample and replay with no source.
#[trace("FR-940-AC-16", "FR-940-AC-17")]
#[test]
fn a_match_row_refutes_over_the_package_as_over_the_source() {
    parity(
        "package-hyper-match-refuted",
        Vault::Secure,
        &non_interference("match { a.step.op = b.step.op }"),
        "NonInterference",
        "refuted",
        10,
    );
}

/// FR-940-AC-16, AC-17: a `match` row over a holding claim proves over the
/// package to the source route's certified record.
#[trace("FR-940-AC-16", "FR-940-AC-17")]
#[test]
fn a_match_row_proves_over_the_package_as_over_the_source() {
    parity(
        "package-hyper-match-proved",
        Vault::Secure,
        "hyper Matched using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V match { a.step.op = b.step.op } \
         { always holds(v.l @ a = v.l @ a) }",
        "Matched",
        "proved",
        0,
    );
}

/// An event-position interval over an admitted pair of traces carries the
/// same two closed counterexample traces and reproduces on both routes.
#[trace("FR-173-AC-6", "FR-940-AC-17")]
#[test]
fn package_hyper_interval_replays_a_violated_match() {
    let (_, _, item) = vault_parity(
        "package-hyper-interval-match",
        Vault::Secure,
        false,
        "hyper Within using ep over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V match { a.step.op = b.step.op } \
         { always[0,2] holds(v.l @ a = v.l @ b) }",
        "Within",
        "refuted",
        10,
    );
    assert_eq!(
        item["counterexample"]["traces"].as_array().unwrap().len(),
        2
    );
    assert_eq!(item["replay"]["reproduced"], true);
}

/// Each execution has positions 0 and 1. At position 1 the predicate is
/// true. Past position 1 its reads are false under the selected profile.
#[trace("FR-173-AC-6", "FR-940-AC-17")]
#[test]
fn package_hyper_interval_keeps_closed_trace_boundaries_and_nesting() {
    let vault = Vault::Custom(
        "pre Fresh using v on V::Vault::step { self.l = 0 }\n\
         post Step using v on V::Vault::step { self.l = 1 }\n\
         terminal Halt using v on V any;\n",
    );
    for (name, body, expected, exit) in [
        ("at-end", "always[1,1] holds(v.l @ a = 1)", "proved", 0),
        (
            "upper-past-end",
            "always[1,2] holds(v.l @ a = 1)",
            "refuted",
            10,
        ),
        (
            "both-past-end",
            "eventually[2,3] holds(v.l @ a = 1)",
            "refuted",
            10,
        ),
        (
            "empty-past",
            "not once[1,1] holds(v.l @ a = 0)",
            "proved",
            0,
        ),
        (
            "nested",
            "always[0,1] eventually[0,1] holds(v.l @ a = 1)",
            "proved",
            0,
        ),
        (
            "binary",
            "holds(v.l @ a = 0) until[1,1] holds(v.l @ a = 1)",
            "proved",
            0,
        ),
    ] {
        let declaration = format!(
            "hyper Within using ep over behaviours (v: V::Vault) \
             forall trace a of V {{ {body} }}"
        );
        let (_, _, item) = vault_parity(
            &format!("package-hyper-interval-{name}"),
            vault,
            false,
            &declaration,
            "Within",
            expected,
            exit,
        );
        if expected == "refuted" {
            let trace = &item["counterexample"]["traces"][0];
            assert_eq!(
                trace["steps"].as_array().unwrap().len(),
                1,
                "{name}: {item}"
            );
            assert_eq!(item["replay"]["reproduced"], true, "{name}: {item}");
        }
    }
}

/// The guard selects a longer trace a and a shorter b. The interval's atom
/// reads only a, so b ending before position 2 must not make it false.
#[trace("FR-173-AC-6", "FR-940-AC-17")]
#[test]
fn package_hyper_interval_reads_only_the_atoms_own_components() {
    parity(
        "package-hyper-interval-components",
        Vault::Custom(
            "pre Go using v on V::Vault::step { self.h = 1 or self.l = 0 }\n\
             post Step using v on V::Vault::step { self.l = 1 }\n\
             terminal Halt using v on V any;\n",
        ),
        "hyper Within using ep over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V \
         { holds(v.h @ a = 1 and v.h @ b = 0) implies always[2,2] holds(v.l @ a = 1) }",
        "Within",
        "proved",
        0,
    );
}

/// An interval does not turn an existential-before-universal prefix into an
/// admitted form. Both routes keep the typed HP-4 refusal.
#[trace("FR-173-AC-5", "FR-940-AC-17")]
#[test]
fn package_hyper_interval_keeps_the_hp4_disposition() {
    let files = request_files_over_starts(
        Vault::Secure,
        false,
        &STARTS,
        "hyper Within using ep over behaviours (v: V::Vault) \
         exists trace b of V forall trace a of V \
         { always[0,2] holds(v.l @ a = v.l @ b) }",
    );
    let (_, _, source, package) = analyze_pair("package-hyper-interval-hp4", files, "Within");
    for run in [source, package] {
        let item = run.item(0);
        assert_eq!(run.exit, 21, "{}", run.document());
        assert_eq!(label(&item), "unsupported", "{item}");
        assert_eq!(
            item["record"]["diagnostic"]["cause"],
            "unsupported-requested-capability"
        );
        assert_eq!(
            item["record"]["diagnostic"]["code"],
            "unsupported_projection"
        );
        assert!(item["counterexample"].is_null());
    }
}

/// FR-940-AC-16, AC-17: an `align skip` list is carried by the package, so a
/// projection-aligned claim settles over the package as over the source.
#[trace("FR-940-AC-16", "FR-940-AC-17")]
#[test]
fn an_align_skip_list_settles_over_the_package_as_over_the_source() {
    parity(
        "package-hyper-align-skip-refuted",
        Vault::Busy,
        "hyper Aligned using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V align skip { V::Vault::mix } \
         { always holds(v.l @ a = v.l @ b) }",
        "Aligned",
        "refuted",
        10,
    );
}

/// Reset is continuously enabled. Fairness on b still lets a take step(1)
/// forever. On a, it forces a return to zero.
#[trace("FR-940-AC-82")]
#[test]
fn package_hyper_fairness_constrains_only_its_own_universal_trace() {
    let reset = "fair weak V::Vault::reset;";
    for (name, a, b, expected, exit) in [
        ("on-a", reset, "", "proved", 0),
        ("on-b", "", reset, "refuted", 10),
        (
            "whole",
            "fair strong whole V::Vault::step;",
            "",
            "refuted",
            10,
        ),
        ("each", "fair strong each V::Vault::step;", "", "proved", 0),
    ] {
        let declaration = format!(
            "hyper Returns using inf over behaviours (v: V::Vault) \
             forall trace a of V {a} forall trace b of V {b} \
             {{ always eventually holds(v.l @ a = 0) }}"
        );
        vault_parity(
            &format!("package-fair-{name}"),
            Vault::Secure,
            true,
            &declaration,
            "Returns",
            expected,
            exit,
        );
    }
}

fn assert_reset_loop(entry: &Value, trace: &Value) {
    let at = entry.as_str().unwrap().parse::<usize>().unwrap();
    let steps = trace["steps"].as_array().expect("model steps");
    assert!(
        steps[at..]
            .iter()
            .any(|step| step["transition"]["operation"] == "ix://test/vault/Vault/reset"),
        "{trace}"
    );
}

#[trace("FR-940-AC-84")]
#[test]
fn package_hyper_argument_matching_replays_the_fair_leaky_vault() {
    let (_, _, item) = vault_parity(
        "package-argument-fair-opaque",
        Vault::Leaky,
        true,
        "hyper Opaque using inf over behaviours (v: V::Vault) \
         forall trace a of V fair weak V::Vault::reset; exists trace b of V \
         match { a.step.Vault::step.i = b.step.Vault::step.i } \
         { holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }",
        "Opaque",
        "refuted",
        10,
    );
    let lasso = &item["counterexample"];
    assert_eq!(lasso["kind"], "witness-exhausted");
    assert_eq!(item["replay"]["reproduced"], true);
    let trace = &lasso["traces"][0];
    assert_reset_loop(&lasso["loop_entry"], trace);
    assert!(trace["steps"].as_array().unwrap().iter().any(|step| {
        step["transition"]["operation"] == "ix://test/vault/Vault/step"
            && step["transition"]["arguments"].as_array().unwrap().len() == 1
    }));
}

/// The universal guard admits reset (absent i) and step(0). If the
/// existential match carries that guard, step(1) has no partner.
#[trace("FR-940-AC-84")]
#[test]
fn package_hyper_argument_matching_keeps_repeated_universal_reads_in_scope() {
    vault_parity(
        "package-argument-mixed",
        Vault::Secure,
        true,
        &opaque(
            " and (if present(a.step.Vault::step.i) then value(a.step.Vault::step.i) else 0) = 0",
        ),
        "Opaque",
        "proved",
        0,
    );
}

/// Both inputs have type Bit. The postcondition observes only j.
#[trace("FR-940-AC-84")]
#[test]
fn package_hyper_argument_matching_uses_the_named_data_index() {
    for (parameter, expected, exit) in [("j", "proved", 0), ("i", "refuted", 10)] {
        let declaration = non_interference(&format!(
            "match {{ a.step.Vault::step.{parameter} = b.step.Vault::step.{parameter} }}"
        ));
        let (unit, model, snapshots) = request_files_over_starts(
            Vault::Custom("post Step using v on V::Vault::step { self.l = j }\n"),
            false,
            &STARTS,
            &declaration,
        );
        let mut model: Value = serde_json::from_slice(&model).unwrap();
        let parameters = model["types"][1]["operations"][0]["params"]
            .as_array_mut()
            .unwrap();
        let mut j = parameters[0].clone();
        let key = ident("Vault/step/j");
        j["name"] = json!("j");
        j["identity"] = json!(key);
        j["origin"]["generated"]["generatorIdentity"] = json!(key);
        j["origin"]["generated"]["inputIdentities"] = json!([key]);
        parameters.push(j);
        let (_, _, item) = file_parity(
            &format!("package-argument-{parameter}"),
            (unit, model.to_string().into_bytes(), snapshots),
            "NonInterference",
            expected,
            exit,
        );
        if parameter == "i" {
            let traces = item["counterexample"]["traces"].as_array().unwrap();
            assert_eq!(traces.len(), 2);
            let left = traces[0]["steps"].as_array().unwrap();
            let right = traces[1]["steps"].as_array().unwrap();
            assert_eq!(left.len(), right.len());
            assert!(left.iter().zip(right).any(|(a, b)| {
                let a = &a["transition"]["arguments"];
                let b = &b["transition"]["arguments"];
                a[0] == b[0] && a[1] != b[1]
            }));
            assert_eq!(item["replay"]["reproduced"], true);
        }
    }
}

/// Step exposes the secret independently of the argument, so matching the
/// operation alone forces different outputs on the two different secrets.
/// The exhausted universal lasso must still take reset on its loop.
#[trace("FR-940-AC-82")]
#[test]
fn package_hyper_fairness_preserves_the_universal_lasso_of_forall_exists() {
    let (_, _, item) = vault_parity(
        "package-fair-opaque",
        Vault::Custom(
            "post Step using v on V::Vault::step { self.l = self.h }\n\
             post Reset using v on V::Vault::reset { self.l = 0 }\n",
        ),
        true,
        "hyper Opaque using inf over behaviours (v: V::Vault) \
         forall trace a of V fair weak V::Vault::reset; exists trace b of V \
         match { a.step.op = b.step.op } \
         { holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }",
        "Opaque",
        "refuted",
        10,
    );
    let lasso = &item["counterexample"];
    assert_eq!(lasso["kind"], "witness-exhausted");
    assert_eq!(item["replay"]["reproduced"], true);
    assert_reset_loop(&lasso["loop_entry"], &lasso["traces"][0]);
}

/// HP-5 without an object parameter admits the fair reset loop.
#[trace("FR-940-AC-82")]
#[test]
fn package_hyper_fairness_preserves_an_object_free_existential_witness() {
    let (_, _, item) = vault_parity(
        "package-fair-witness",
        Vault::Secure,
        true,
        "hyper Possible using inf over behaviours exists trace b of V \
         fair weak V::Vault::reset; { always holds(true) }",
        "Possible",
        "proved",
        0,
    );
    let evidence = &item["record"]["evidence"][0];
    assert_eq!(evidence["arm"], "witness");
    let paths = evidence["paths"]
        .as_array()
        .expect("witness per initial state");
    assert_eq!(paths.len(), STARTS.len());
    for path in paths {
        assert_reset_loop(&path["loop_entry"], &path["path"]);
    }
}

/// Send the actual unconstrained counterexample to replay with a strict-read
/// checked owner. Only the claim's own fairness changes.
#[trace("FR-940-AC-82")]
#[test]
fn package_hyper_fairness_refuses_an_unfair_replayed_loop() {
    use crate::hyper_world::World;
    use filament_exact::Cancel;
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_package::{AnalysisView, BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows};
    use fsl_replay::{
        HyperOutcome, ModelCheckLimits, ModelTraceObservation, ModelTraceRefusal, ReplayRefusal,
    };
    use fsl_replay_base::test_support::fixture_origin;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let clause = |fairness: &str| {
        format!(
            "hyper Returns using inf over behaviours (v: V::Vault) \
         forall trace a of V {fairness} {{ always eventually holds(v.l @ a = 0) }}"
        )
    };
    let free = World::new(Vault::Secure, true, &STARTS, &clause(""));
    let cancel = Cancel::new();
    let HyperOutcome::Violated { counterexample, .. } = free
        .run(ModelCheckLimits::default(), &cancel)
        .expect("the unconstrained run")
    else {
        panic!("step(1) forever violates the clause");
    };
    assert!(matches!(
        free.replay(&counterexample),
        Ok(ref settled) if matches!(settled.observation(), ModelTraceObservation::Reproduced { .. })
    ));
    let (ws, bytes, _) = vault_parity(
        "package-fair-replay",
        Vault::Secure,
        true,
        &clause("fair weak V::Vault::reset;"),
        "Returns",
        "proved",
        0,
    );
    let mut simulation = free.subject().simulation;
    let root = crate::route::TestRoot::with_cancel(&cancel);
    let mut exec = root.exec();
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let admitted = fsl_package::admit_checked_package(&bytes, simulation.packages, limits)
        .expect("package admits");
    let witness_bounds =
        filament_exact::Bounds::new(limits.value_limits(), filament_exact::Cancel::new());
    let witness_storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, limits.storage);
    let identities = ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).expect("identity rows"),
        &admitted,
        &witness_bounds,
        &witness_storage,
    )
    .expect("identity join");
    let equality = std::fs::read(ws.path(&format!("{HANDOFF}/equality.json")))
        .ok()
        .map(|bytes| {
            ReadEqualityRows::read(&bytes, &admitted, root.bounds(), exec.builder())
                .expect("equality join")
        });
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: equality.as_ref(),
            },
            &witness_bounds,
            &witness_storage,
        )
        .expect("supply joins");
    let row = bare.claim_name("Returns").expect("named claim");
    let mut request = free.replay_request(&cancel);
    request.subject.claim = filament_semantic_value::provenance::OccurrenceKey::new(
        bare.node_key(&row.declaration, root.bounds(), exec.builder())
            .expect("bounded claim key")
            .expect("claim key"),
        fixture_origin("claim", row.occurrence.ordinal),
    );
    let input = PackageModelInput::of_bounded(
        &bare,
        simulation.packages,
        ModelNormalizationLimits::default(),
        root.bounds(),
        exec.builder(),
    )
    .expect("package model");
    simulation.input = input.input();
    request.subject.subjects =
        vec![fsl_replay::checked_subject(&simulation, vec![]).expect("checked package owner")];
    match fsl_replay::replay_hyper_trace_tuple(&request, &counterexample, &mut exec) {
        Err(ReplayRefusal::ModelTrace(refusal)) => assert_eq!(
            *refusal,
            ModelTraceRefusal::HyperUnfair {
                variable: "a".to_owned()
            }
        ),
        other => panic!("unfair loop must refuse: {other:?}"),
    }
}
