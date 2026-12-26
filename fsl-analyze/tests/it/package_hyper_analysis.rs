// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: universal infinite-trace analysis from package facts alone.

use fsl_package::{AnalysisView, BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows};
use fsl_replay_base::test_support::{fixture_bounds, fixture_origin, fixture_storage, prelude::*};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, counter_request, counter_request_with, label, package_selection, request_members, Run,
    Workspace, HANDOFF,
};

fn universal_parity(bound: u64, expected: &str) {
    let ws = Workspace::new(&format!("package-universal-{expected}"));
    let tight = if expected == "proved" {
        format!("\nhyper Tight using t0 over behaviours (c: M::Counter) forall trace a of M forall trace b of M {{ always holds(c.value @ a <= {0} and c.value @ b <= {0}) }}", bound - 1)
    } else {
        String::new()
    };
    let unit = format!("hyper Equal using t0 over behaviours (c: M::Counter) forall trace a of M forall trace b of M {{ always holds(c.value @ a <= {bound} and c.value @ b <= {bound}) }}{tight}");
    let items = json!([{"claim": "Equal"}]);
    let source = analyze(&counter_request(&ws, &unit, items.clone()));
    assert_eq!(label(&source.item(0)), expected, "{}", source.document());
    if expected == "proved" {
        // `Tight` is the violated neighbour: the analysis refutes it.
        let violated = analyze(&counter_request(&ws, &unit, json!([{"claim": "Tight"}])));
        assert_eq!(
            label(&violated.item(0)),
            "refuted",
            "{}",
            violated.document()
        );
    }
    let (members, bytes) = package_selection(&ws, &request_members(Some(items)));
    let model = std::fs::read(ws.path("model.json")).expect("domain fixture");
    let models =
        fsl_model_intake::package_input([model.as_slice()], fixture_bounds(), fixture_storage())
            .expect("domain admits");
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let admitted =
        fsl_package::admit_checked_package(&bytes, &models, limits).expect("package admits");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = limits.execution_resources(witness_bounds.cancel());
    let identities = ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).expect("identity rows"),
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("identities admit");
    let equality = std::fs::read(ws.path(&format!("{HANDOFF}/equality.json")))
        .ok()
        .map(|bytes| {
            ReadEqualityRows::read(&bytes, &admitted, witness_bounds, &witness_storage)
                .expect("equality admits")
        });
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: equality.as_ref(),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("supply joins");
    let selected = bare.claim_name("Equal").expect("named hyper claim");
    let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
        bare.node_key(&selected.declaration, fixture_bounds(), fixture_storage())
            .expect("the fixture node key fits")
            .expect("structural claim key"),
        fixture_origin("claim", u64::from(selected.occurrence.ordinal)),
    );
    let form = bare
        .hyper_clause_form(&occurrence, fixture_bounds(), fixture_storage())
        .expect("existing universal package form is readable");
    let (rebuilt, rebuilt_facts) = fsl_semantics::source::package_hyper_clause(
        form,
        bare.world(fixture_bounds(), fixture_storage())
            .expect("package world")
            .types(),
        1_000_000,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("existing source-free constructor accepts Equal");
    assert_eq!(
        rebuilt.form(),
        Some(filament_checked::model::hyper::HyperForm::Universal)
    );
    let tight = (expected == "proved").then(|| {
        let selected = bare.claim_name("Tight").expect("named tight claim");
        let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
            bare.node_key(&selected.declaration, fixture_bounds(), fixture_storage())
                .expect("the fixture node key fits")
                .expect("structural claim key"),
            fixture_origin("claim", u64::from(selected.occurrence.ordinal)),
        );
        let form = bare
            .hyper_clause_form(&occurrence, fixture_bounds(), fixture_storage())
            .expect("the tight claim's form is readable");
        fsl_semantics::source::package_hyper_clause(
            form,
            bare.world(fixture_bounds(), fixture_storage())
                .expect("package world")
                .types(),
            1_000_000,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the source-free constructor accepts Tight")
    });
    check_universal_atoms_and_certificate(
        &ws,
        &bare,
        &models,
        witness_bounds,
        &witness_storage,
        (&rebuilt, &rebuilt_facts),
        expected == "proved",
        tight.as_ref().map(|(clause, _)| clause),
    );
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
    let document: Value = package.document();
    assert_eq!(package.exit, source.exit, "{document}");
    assert_eq!(package.item(0)["record"]["result"], expected, "{document}");
    for member in ["record", "certificate", "counterexample", "replay"] {
        assert_eq!(
            package.item(0)[member],
            source.item(0)[member],
            "{member}: {document}"
        );
    }
    if expected == "proved" {
        assert_eq!(
            package.item(0)["certificate"]["accepted"],
            true,
            "{document}"
        );
    } else {
        assert_eq!(package.item(0)["replay"]["reproduced"], true, "{document}");
    }
    // Both routes add the model subject's deadlock-freedom item, which the
    // Counter's undeclared terminal state at 3 refutes.
    assert_eq!(package.exit, 10, "{document}");
    assert_eq!(
        package.item(1)["request"]["temporal"]["item_kind"],
        "deadlock-freedom",
        "{document}"
    );
    assert_eq!(package.item(1)["record"]["result"], "refuted", "{document}");
    for member in ["request", "record", "counterexample", "replay"] {
        assert_eq!(
            package.item(1)[member],
            source.item(1)[member],
            "{member}: {document}"
        );
    }
}

/// The source route's run of `items` over the Counter unit with `body`, and
/// the package route's run of them after the sources are removed.
fn on_both_routes(name: &str, body: &str, items: Value) -> (Run, Run) {
    let ws = Workspace::new(name);
    let source = analyze(&counter_request(&ws, body, items.clone()));
    let package = from_handoff(&ws, &request_members(Some(items)));
    (source, package)
}

fn from_handoff(ws: &Workspace, request: &Value) -> Run {
    let (members, _) = package_selection(ws, request);
    std::fs::remove_file(ws.path("program.fsl")).expect("remove authored source");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove retained sources");
    analyze(
        &ws.write(
            "package-analyze.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    )
}

/// FR-940-AC-72: the package hyper evaluator admits and replays the same
/// reference-literal counterexample as checked-source analysis.
#[trace("FR-487-AC-13", "FR-940-AC-72")]
#[test]
fn a_package_hyper_reference_literal_matches_source_and_replays() {
    let ws = Workspace::new("package-hyper-reference-literal-parity");
    let items = json!([{"claim": "NamesA"}]);
    let body = "hyper NamesA using t0 over behaviours (c: M::Counter) \
        forall trace a of M forall trace b of M \
        { always holds(c = M::Counter#\"a\") }";
    let request = counter_request(&ws, body, items.clone());
    ws.write(
        "start.json",
        &crate::analyze_cli_support::counter_snapshot(&[("a", 0), ("b", 1)]),
    );
    let source = analyze(&request);
    let (members, _) = package_selection(&ws, &request_members(Some(items)));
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
    for run in [&source, &package] {
        let item = run.item(0);
        assert_eq!(run.exit, 10, "{}", run.document());
        assert_eq!(item["record"]["result"], "refuted", "{}", run.document());
        assert_eq!(item["replay"]["reproduced"], true, "{}", run.document());
    }
    for member in ["record", "counterexample", "replay"] {
        assert_eq!(
            source.item(0)[member],
            package.item(0)[member],
            "{}",
            package.document()
        );
    }
}

/// A universe member absent initially needs an explicit trace component;
/// an unindexed literal refuses on both routes before it can yield evidence.
#[trace("FR-1000-AC-10", "FR-487-AC-13", "FR-940-AC-72")]
#[test]
fn an_unindexed_created_hyper_reference_is_refused_on_both_routes() {
    let ws = Workspace::new("package-hyper-unindexed-created-reference");
    let body = "hyper NamesW using t0 over behaviours (c: M::Counter) \
        forall trace a of M forall trace b of M \
        { always holds(c = M::Counter#\"w\") }";
    let mut members = request_members(Some(json!([{"claim": "NamesW"}])));
    members["documents"] = json!([{"file": "start.json"}, {"file": "wide.json"}]);
    members["subject"] = json!({
        "initial_states": [{"authority": "test", "identity": "start"}],
        "universes": [{"authority": "test", "identity": "wide"}],
        "proof_bounds": []
    });
    let request = counter_request_with(&ws, body, members.clone());
    ws.write(
        "start.json",
        &crate::analyze_cli_support::counter_snapshot(&[("v", 0)]),
    );
    let mut wide: Value = serde_json::from_slice(&crate::analyze_cli_support::counter_snapshot(&[
        ("v", 0),
        ("w", 0),
    ]))
    .expect("the universe snapshot is JSON");
    wide["identity"]["identity"] = json!("wide");
    ws.write("wide.json", wide.to_string().as_bytes());
    let source = analyze(&request);
    let (members, _) = package_selection(&ws, &members);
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
    for run in [&source, &package] {
        let document = run.document();
        let text = document.to_string();
        assert_eq!(run.exit, 20, "{text}");
        assert!(
            text.contains("ill_typed") && text.contains("operator-ineligible"),
            "{text}"
        );
        let items = document["items"].as_array().expect("an outcome has items");
        if let Some(item) = items.first() {
            assert!(
                item.get("counterexample").is_none() && item.get("replay").is_none(),
                "{text}"
            );
        } else {
            assert_eq!(document["category"], "refusal", "{text}");
        }
    }
}

/// FR-940 package admission refuses a stale object literal before evaluating
/// the hyper body or observing a trace tuple.
#[trace("FR-487-AC-13", "FR-940-AC-72")]
#[test]
fn a_package_hyper_reference_literal_outside_the_population_is_refused_before_observation() {
    let ws = Workspace::new("package-hyper-reference-literal-stale-binding");
    let items = json!([{"claim": "NamesMissing"}]);
    let body = "hyper NamesMissing using t0 over behaviours (c: M::Counter) \
        forall trace a of M forall trace b of M \
        { always holds(c = M::Counter#\"ghost\") }";
    let _request = counter_request(&ws, body, items.clone());
    let (members, _) = package_selection(&ws, &request_members(Some(items)));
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
    let document = package.document();
    let item = package.item(0);
    assert_eq!(package.exit, 20, "{document}");
    assert_eq!(item["record"]["result"], "declined", "{document}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "missing_declaration",
        "{document}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "missing-name",
        "{document}"
    );
    assert!(item.get("counterexample").is_none(), "{document}");
    assert!(item.get("replay").is_none(), "{document}");
}

/// A subject whose model declares `terminal any` has no deadlock-freedom item
/// on either route.
#[test]
fn a_hyper_subject_that_intends_every_terminal_state_adds_no_deadlock_item() {
    let body = "terminal Halt using v on M any;\n\
        hyper Equal using t0 over behaviours (c: M::Counter) \
        forall trace a of M forall trace b of M \
        { always holds(c.value @ a <= 3 and c.value @ b <= 3) }";
    let (source, package) = on_both_routes(
        "package-hyper-terminal-any",
        body,
        json!([{"claim": "Equal"}]),
    );
    for run in [source, package] {
        let document = run.document();
        assert_eq!(
            document["items"].as_array().map(Vec::len),
            Some(1),
            "{document}"
        );
        assert_eq!(run.item(0)["record"]["result"], "proved", "{document}");
        assert_eq!(run.exit, 0, "{document}");
    }
}

#[trace("FR-232-AC-1")]
#[test]
fn a_named_time_lock_item_keeps_the_hyper_subjects_distinct_deadlock_item() {
    use crate::analyze_cli_support::{counter_snapshot, request_over};
    use crate::counter::{document, unit_text_with_profiles, CONTRACT, PACKAGE};

    let body = "dimension Time; unit ms : Time = rational(1, 1);\n\
        time M dense unit ms;\n\
        hyper Equal using t0 over behaviours (c: M::Counter) \
        forall trace a of M forall trace b of M \
        { always holds(c.value @ a <= 3 and c.value @ b <= 3) }";
    let ws = Workspace::new("package-hyper-time-lock-sibling");
    let unit = unit_text_with_profiles(
        PACKAGE,
        "profile t = \"filament.temporal.complete/v1\";\n",
        &format!("{CONTRACT}{body}"),
    );
    let source_path = request_over(
        &ws,
        &unit,
        &document(false),
        &[counter_snapshot(&[("a", 0)])],
        json!({"items": [
            {"claim": "Equal"},
            {"claim": PACKAGE, "temporal": {"item_kind": "time-lock-freedom"}}
        ]}),
    );
    let source = analyze(&source_path);
    let request: Value =
        serde_json::from_slice(&std::fs::read(source_path).expect("source request"))
            .expect("source request JSON");
    let package = from_handoff(&ws, &request["request"]);
    for (run, count, hyper_result) in [(source, 4, "proved"), (package, 3, "unsupported")] {
        let document = run.document();
        let items = document["items"].as_array().expect("settled items");
        assert_eq!(items.len(), count, "{document}");
        let [hyper, time_lock, deadlock, ..] = items.as_slice() else {
            unreachable!("the request settled at least three items");
        };
        assert_eq!(hyper["claim_name"], "Equal", "{document}");
        assert_eq!(
            hyper["request"]["temporal"]["item_kind"], "formula",
            "{document}"
        );
        assert_eq!(label(hyper), hyper_result, "{document}");
        if hyper_result == "unsupported" {
            assert_eq!(
                hyper["record"]["diagnostic"]["code"], "unsupported_projection",
                "{document}"
            );
        }
        assert_eq!(label(time_lock), "proved", "{document}");
        assert_eq!(
            time_lock["record"]["certification"], "certified",
            "{document}"
        );
        assert_eq!(
            time_lock["request"]["claim"], deadlock["request"]["claim"],
            "{document}"
        );
        assert_eq!(
            time_lock["request"]["temporal"]["item_kind"], "time-lock-freedom",
            "{document}"
        );
        assert_eq!(
            deadlock["request"]["temporal"]["item_kind"], "deadlock-freedom",
            "{document}"
        );
    }
}

/// FSpec FR-396-AC-12: a single-existential clause with no object parameter
/// has one instance, so a proved item's `evidence` is an array of that one
/// `witness` arm, whose instance binds no key, on both routes.
#[trace("TC-3127", "FSpec-FR-396-AC-12")]
#[test]
fn a_proved_single_existential_claim_with_no_parameter_writes_a_one_arm_array() {
    let body = "hyper CanStay using t0 over behaviours \
        exists trace b of M { always holds(true) }";
    let (source, package) = on_both_routes(
        "package-hyper-single-existential-no-parameter",
        body,
        json!([{"claim": "CanStay"}]),
    );
    for run in [source, package] {
        let item = run.item(0);
        assert_eq!(item["record"]["result"], "proved", "{}", run.document());
        let arms = item["record"]["evidence"].as_array();
        assert_eq!(arms.map(Vec::len), Some(1), "{}", run.document());
        assert_eq!(
            item["record"]["evidence"][0]["arm"],
            "witness",
            "{}",
            run.document()
        );
        assert!(
            item["record"]["evidence"][0]["instance"]["key"].is_null(),
            "{}",
            run.document()
        );
    }
}

/// FR-940-AC-17 and FR-181-AC-10: a package-selected HP-5 claim with an
/// object parameter is unsupported, while the source route retains its result.
#[trace("TC-3219", "FR-940-AC-17", "FR-181-AC-10")]
#[test]
fn a_single_existential_package_hyper_claim_with_object_parameter_is_unsupported() {
    let body = "hyper CanReachThree using t0 over behaviours (c: M::Counter) \
        exists trace b of M { eventually holds(c.value @ b = 3) }";
    let (source, package) = on_both_routes(
        "package-hyper-single-existential",
        body,
        json!([{"claim": "CanReachThree"}]),
    );
    let right = package.document();
    assert_eq!(source.exit, 10, "{}", source.document());
    assert_eq!(
        source.item(0)["record"]["result"],
        "proved",
        "{}",
        source.document()
    );
    assert_eq!(package.exit, 21, "{right}");
    assert_eq!(
        package.item(0)["record"]["result"],
        "unsupported",
        "{right}"
    );
    assert_eq!(
        package.item(0)["record"]["diagnostic"]["code"],
        "unsupported_construct",
        "{right}"
    );
    assert_eq!(
        package.item(0)["record"]["diagnostic"]["cause"],
        "not-yet-implemented",
        "{right}"
    );
    assert!(package.item(0)["axes"]["truth"].is_null(), "{right}");
    assert!(!right.to_string().contains("\"instance\""), "{right}");
}

// Both evaluator ports read every pair of reachable Counter values. Equal
// verdicts alone would miss evaluator-family and slot-root charging defects.
fn check_universal_atoms_and_certificate<'a>(
    ws: &Workspace,
    bare: &'a BarePackage<'a>,
    packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    (clause, _facts): (
        &filament_checked::model::hyper::CheckedHyperClause,
        &fsl_semantics::source::HyperClauseFacts,
    ),
    holds: bool,
    tight: Option<&filament_checked::model::hyper::CheckedHyperClause>,
) {
    use filament_exact::{Cancel, ValueType};
    use fsl_analyze::model_check::{check_hyper, HyperCheckRequest};
    use fsl_eval::hyper::{CheckedHyperLetters, CheckedStepMatch, HyperLetters, ParameterBinding};
    use fsl_eval::model_subject::ModelSubject;
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PackageModelInput,
    };
    use fsl_eval::simulation::{StateKeySet, TransitionSystem};
    use fsl_replay::{
        check_package_hyper_closure, HyperOutcome, ModelCheckLimits, PackageHyperClosureRequest,
        ProductClosure, ProductClosureCheck,
    };
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::observation::ObservationLimits;

    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF))
        .expect("source oracle compiles before source deletion");
    let source = compiled.checked();
    let source_clause = &source.checked().hyper_clauses()[0];
    let evaluator_clause = clause;
    let source_evaluator_clause = source_clause;
    let snapshot = std::fs::read(ws.path("start.json")).expect("snapshot");
    let snapshots = [(
        fsl_semantics::model::observation::document_reference(&snapshot)
            .expect("snapshot identity"),
        snapshot,
    )]
    .into_iter()
    .collect();
    let selected = fsl_analyze::analyze::document::SubjectSelection::default_over(&snapshots);
    let binding = selected.binding(packages, &snapshots);
    let input = PackageModelInput::of_bounded(
        bare,
        packages,
        ModelNormalizationLimits::default(),
        bounds,
        storage,
    )
    .expect("source-free input");
    let simulation = ModelSimulationRequest {
        input: input.input(),
        packages,
        snapshots: &snapshots,
        initial: binding.initial,
        universes: binding.universes,
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let package_system = ModelSystem::new(simulation.clone(), &mut exec).expect("package system");
    let mut source_simulation = simulation.clone();
    source_simulation.input = ModelCheckInput::source(source);
    let source_system = ModelSystem::new(source_simulation, &mut exec).expect("source system");
    let package_letters = CheckedHyperLetters::for_evaluator(
        bare,
        evaluator_clause,
        vec![&package_system, &package_system],
        &exec,
    )
    .expect("package letters");
    let source_letters = CheckedHyperLetters::new(
        source,
        source_evaluator_clause,
        vec![&source_system, &source_system],
        &exec,
    )
    .expect("source letters");
    let parameter = &clause.parameters()[0];
    let object = parameter.object();
    let owner = object
        .checked_owner_effective_type(exec.bounds(), exec.builder())
        .expect("the parameter owner fits");
    let reference = ValueType::Reference(
        filament_exact::EffectiveId::construct(
            owner.as_ref(),
            object.original().clone(),
            exec.bounds(),
            exec.builder(),
        )
        .expect("the parameter identity fits"),
    );
    let instance = package_system
        .instances(&reference, exec.bounds(), exec.builder())
        .expect("instances")
        .into_iter()
        .next()
        .expect("one Counter");
    let instance = [ParameterBinding {
        parameter: parameter.name().to_owned(),
        instance,
    }];
    let initial = package_system
        .try_initial(&mut exec)
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .next()
        .expect("initial state");
    let initial_key = package_system
        .state_key(&initial, Default::default(), &exec)
        .expect("initial key")
        .1;
    let mut seen = StateKeySet::default();
    seen.insert(initial_key);
    let mut states = vec![initial];
    let mut cursor = 0;
    while let Some(state) = states.get(cursor).cloned() {
        for (_, next) in package_system
            .relation_successors(&state, &mut exec)
            .expect("reachable Counter successors")
            .successors
        {
            if seen.insert(
                package_system
                    .state_key(&next, Default::default(), &exec)
                    .expect("state key")
                    .1,
            ) {
                assert!(states.len() < 4, "the bounded Counter has only four states");
                states.push(next);
            }
        }
        cursor += 1;
    }
    assert_eq!(states.len(), 4, "all four Counter values are exercised");
    let mut evaluated = 0;
    for left in &states {
        for right in &states {
            for (index, formula) in clause.formula().nodes().iter().enumerate() {
                if !matches!(
                    formula,
                    filament_checked::model::temporal::FormulaNode::Holds
                ) {
                    continue;
                }
                let evaluator_atom =
                    filament_checked::model::temporal::FormulaNodeId::from_arena_index(index);
                let expected = source_letters
                    .atom(evaluator_atom, &instance, &[left, right], &mut exec)
                    .expect("source atom");
                let actual = package_letters
                    .atom(evaluator_atom, &instance, &[left, right], &mut exec)
                    .expect("package atom");
                assert_eq!(actual, expected);
                evaluated += 1;
            }
        }
    }
    assert!(evaluated >= 16);
    if !holds {
        return;
    }
    let subjects = [ModelSubject {
        simulation,
        proof_bounds: Vec::new(),
    }];
    let original = PackageHyperClosureRequest {
        subject: fsl_replay::CheckedProductSubject {
            subjects: subjects
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(
                        &subject.simulation,
                        subject
                            .proof_bounds
                            .iter()
                            .map(FixtureCheckedCopy::fixture_copy)
                            .collect(),
                    )
                    .expect("native package subject")
                })
                .collect(),
            claim: clause.occurrence().expect("occurrence").clone(),
            position_limit: 10_000,
        },
    };
    let matcher = CheckedStepMatch::for_evaluator(bare, evaluator_clause);
    let outcome = check_hyper(
        HyperCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            clause,
            evaluator_clause: evaluator_clause,
            subjects: subjects
                .iter()
                .map(|subject| ModelSubject {
                    simulation: subject.simulation.clone(),
                    proof_bounds: subject
                        .proof_bounds
                        .iter()
                        .map(FixtureCheckedCopy::fixture_copy)
                        .collect(),
                })
                .collect(),
            letters: &package_letters,
            matcher: &matcher,
            limits: ModelCheckLimits::default(),
            max_depth: None,
            reductions: fsl_route::reductions::Reductions::default(),
            retained: None,
        },
        &mut exec,
    )
    .expect("package product runs");
    let certificates = match outcome {
        HyperOutcome::Holds { certificates, .. }
        | HyperOutcome::HoldsReduced { certificates, .. } => certificates,
        outcome => panic!("holding universal product: {outcome:?}"),
    };
    assert!(!certificates.is_empty());
    for certificate in certificates {
        assert!(matches!(
            check_package_hyper_closure(
                &original,
                &certificate,
                &ModelCheckLimits::default(),
                &mut exec
            )
            .expect("independent check"),
            ProductClosureCheck::Accepted
        ));
        let mut tampered = certificate.clone();
        let ProductClosure::Product(states) = &mut tampered.closure else {
            panic!("product closure");
        };
        assert!(!states.is_empty());
        states.remove(0);
        assert!(
            matches!(
                check_package_hyper_closure(
                    &original,
                    &tampered,
                    &ModelCheckLimits::default(),
                    &mut exec
                ),
                Ok(ProductClosureCheck::Rejected(_))
            ),
            "removing a retained product state cannot prove the claim"
        );
        if let Some(tight) = tight {
            // FR-1051-AC-16, route R-40: `Equal` (every value at most 3) holds
            // and `Tight` (every value at most 2) is violated, since the
            // counter reaches 3. The certificate of `Equal`, whose product
            // never reaches the acceptance set, is offered for `Tight`: the
            // product the checker rebuilds for `Tight` leaves the certificate's
            // closure (its states are at most 3, the automaton of `Tight`
            // moves to acceptance at value 3), so the check rejects it
            // `SuccessorMissing`.
            let forged_request = PackageHyperClosureRequest {
                subject: fsl_replay::CheckedProductSubject {
                    subjects: subjects
                        .iter()
                        .map(|subject| {
                            fsl_replay::checked_subject(
                                &subject.simulation,
                                subject
                                    .proof_bounds
                                    .iter()
                                    .map(FixtureCheckedCopy::fixture_copy)
                                    .collect(),
                            )
                            .expect("native package subject")
                        })
                        .collect(),
                    claim: tight.occurrence().expect("occurrence").clone(),
                    position_limit: 10_000,
                },
            };
            let checked = check_package_hyper_closure(
                &forged_request,
                &certificate,
                &ModelCheckLimits::default(),
                &mut exec,
            );
            assert!(
                matches!(
                    &checked,
                    Ok(ProductClosureCheck::Rejected(rejection))
                        if rejection.rule == fsl_replay::CertificateRule::SuccessorMissing
                ),
                "{checked:?}"
            );
            // The position: the product state of the value pair (3, 3), whose
            // `Tight` automaton still holds its `eventually` obligation (node 3)
            // pending, which the `Equal` closure never reaches under `Tight`.
            let Ok(ProductClosureCheck::Rejected(rejection)) = &checked else {
                unreachable!("asserted above");
            };
            let fsl_replay::CertificateLocus::HyperProductState(key) = &rejection.at else {
                panic!("{rejection:?}");
            };
            let key = String::from_utf8_lossy(key.as_bytes()).into_owned();
            assert_eq!(
                key.matches(r#"{"type":"integer","value":"3"}"#).count(),
                2,
                "both values are 3: {key}"
            );
            assert!(
                key.contains(r#"[\"property-state/v1\",[\"3\"],[],[],[]]"#),
                "the automaton is pending its violation: {key}"
            );
        }
    }
}

#[trace("FR-940-AC-17", "FR-940-AC-18", "FR-176-AC-1")]
#[trace("FR-1051-AC-16")]
#[test]
fn universal_package_proof_matches_source_without_source() {
    universal_parity(3, "proved");
}

#[trace("FR-940-AC-17", "FR-940-AC-18", "FR-176-AC-2")]
#[test]
fn universal_package_refutation_replays_without_source() {
    universal_parity(2, "refuted");
}

fn secure_det_package_with_source_owner(
    declaration: &str,
) -> (fsl_package::CheckedPackage, Vec<u8>, String) {
    let model = crate::hyper_world::document(false, false);
    let source =
        crate::hyper_world::unit_text(None, crate::hyper_world::Vault::Secure, false, declaration);
    let declarations = crate::hyper_world::declarations(&[model.as_slice()], &source);
    let root = crate::route::TestRoot::new();
    let context = root.exec();
    let mut owner = fsl_package::UseEmissionBudget::for_execution(
        fsl_package::EmitLimits::fixture(),
        context.bounds(),
        context.builder(),
    );
    let graph = owner
        .check_source_with_execution(
            declarations,
            filament_semantic_value::checking::CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
            context.bounds(),
            context.builder(),
            false,
        )
        .unwrap_or_else(|failure| match failure {
            fsl_semantics::check::ContextSourcePreparedCheckRefusal::Check(refusals) => {
                panic!("the secure-det unit checks: {refusals:?}")
            }
            fsl_semantics::check::ContextSourcePreparedCheckRefusal::Source(refusal) => {
                panic!("the secure-det source capture is admitted: {refusal:?}")
            }
            fsl_semantics::check::ContextSourcePreparedCheckRefusal::Stopped(stop) => {
                std::panic::panic_any(stop)
            }
        });
    let package =
        fsl_package::link_prepared(graph, owner).unwrap_or_else(|refusal| match refusal {
            fsl_package::EmitRefusal::Stopped(stop) => std::panic::panic_any(*stop),
            refusal => panic!("the secure-det source owner links: {refusal:?}"),
        });
    assert_eq!(package.checked().step_relations().len(), 1, "one relation");
    (package, model, source)
}

/// Preserve the genuine secure-det producer's selected regions and inputs.
#[trace("FR-531-AC-66")]
#[test]
fn secure_det_emission_keeps_original_consuming_source_regions() {
    let declaration = crate::relation_claims_support::DETERMINISTIC;
    let (package, model, source) = secure_det_package_with_source_owner(declaration);
    let emission = fsl_package::original_source_operation(&package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest::new(
                fsl_package::EmitLimits::fixture(),
            ))
        })
        .expect("the secure-det package emits through its original source owner");
    let wire: Value = serde_json::from_slice(emission.package().bytes()).expect("emission JSON");
    let rows = wire["checked_term_data"]["use_locations"]
        .as_array()
        .expect("secure-det consuming locations");
    assert!(
        !rows.is_empty(),
        "the relation and postcondition consume expressions"
    );
    for row in rows {
        let region = &row["region"];
        assert_eq!(
            region["source"],
            json!({"authority":"agent-ix", "identity":"hyper"})
        );
        let start = usize::try_from(region["start"].as_u64().expect("region start")).unwrap();
        let end = usize::try_from(region["end"].as_u64().expect("region end")).unwrap();
        assert!(start < end && source.get(start..end).is_some());
        assert!(
            wire["source_map"].as_array().unwrap().iter().any(|entry| {
                entry["node_id"] == row["application"]
                    && entry["ordinal"] == row["occurrence"]["ordinal"]
                    && entry["role"] == row["occurrence"]["role"]
                    && entry["regions"].as_array().unwrap().contains(region)
            }),
            "the selected region is retained from this application's source-map occurrence"
        );
    }
    if let Some(directory) = std::env::var_os("FSL_IR_FIXTURE_DIRECTORY") {
        let directory = std::path::PathBuf::from(directory).join("hp1-secure-det");
        std::fs::create_dir_all(&directory).expect("fixture directory");
        std::fs::write(directory.join("package.json"), emission.package().bytes())
            .expect("write genuine secure-det emission");
        std::fs::write(directory.join("model.json"), model).expect("write original vault model");
        std::fs::write(directory.join("hyper.native"), source)
            .expect("write original secure-det unit");
    }
}

/// Prepare genuine inputs for the separately run production-driver smoke
/// check. The driver must create the handoff itself from these originals.
#[trace("FR-940-AC-24", "FR-631-AC-1")]
#[test]
fn prepare_hp1_production_cli_fixture() {
    let ws = Workspace::new("hp1-production-cli-inputs");
    let (unit, model, snapshots) = crate::hyper_world::request_files_over_starts(
        crate::hyper_world::Vault::Secure,
        false,
        &crate::hyper_world::STARTS,
        crate::relation_claims_support::DETERMINISTIC,
    );
    let path = crate::analyze_cli_support::request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [{"claim": "Det", "kind": "temporal-satisfaction", "backend": "en-1"}]}),
    );
    assert_eq!(
        snapshots.len(),
        2,
        "the CLI command block copies both initial snapshots"
    );
    let source = analyze(&path);
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(source.item(0)["record"]["result"], "proved");
    assert_eq!(source.item(0)["record"]["certification"], "certified");
    assert_eq!(source.item(0)["certificate"]["accepted"], true);
    let source_request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("source request"))
            .expect("request JSON");
    ws.write("analyze-source.json", source_request.to_string().as_bytes());
    let request = &source_request["request"];
    ws.write(
        "compile.json",
        json!({"format": "native-compile/1", "request": {
            "models": request["models"], "program": request["program"],
            "handoff": {"directory": "handoff", "package_name": "analyze-unit",
                "native_join": {"storage": 1_u64 << 24}}
        }})
        .to_string()
        .as_bytes(),
    );
    let mut package = source_request;
    package["request"]
        .as_object_mut()
        .expect("request members")
        .remove("program");
    package["request"]["package"] = json!({"directory": "handoff"});
    ws.write("analyze-package.json", package.to_string().as_bytes());
    assert!(
        !ws.path(HANDOFF).exists(),
        "only the production CLI creates this acceptance handoff"
    );
    println!("HP1_FIXTURE={}", ws.path(".").display());
}
