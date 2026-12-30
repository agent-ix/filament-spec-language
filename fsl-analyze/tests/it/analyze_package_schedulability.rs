// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-850 "Equality with the source route", FR-940 (QSL-2785): a
//! `schedulability` item of a `native-analyze/1` request that selects a v2
//! checked package settles over the package's own task-set rows exactly as
//! the item of the request over the source settles, with the source deleted,
//! and never settles `unsupported` for a fact the source route reads.

use std::cell::RefCell;

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, label, package_selection, request_over, Workspace};

#[derive(Default)]
struct CandidateCapture {
    backend: RefCell<Option<String>>,
    candidates: RefCell<Vec<String>>,
    claim: RefCell<Option<String>>,
}

impl fsl_analyze::analyze::document::Negotiate for CandidateCapture {
    fn negotiate(
        &mut self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        *self.backend.borrow_mut() = item
            .backend
            .as_ref()
            .map(|backend| backend.as_str().to_owned());
        *self.claim.borrow_mut() = Some(format!("{:?}", item.claim));
        let ids = match candidates {
            fsl_route::CandidateOutcome::Candidates(set) => set
                .candidates()
                .iter()
                .map(|candidate| candidate.id().as_str().to_owned())
                .collect(),
            fsl_route::CandidateOutcome::UnknownBackend(backend) => {
                vec![format!("unknown:{}", backend.as_str())]
            }
        };
        *self.candidates.borrow_mut() = ids;
        fsl_analyze::analyze::document::Negotiate::negotiate(
            &mut crate::analyze_cli_support::Fr290,
            item,
            candidates,
            _bounds,
            _storage,
            _cancel,
        )
    }
}

/// ADR-026 section 12's task sets: `Full` fits an EDF test exactly at
/// utilization 1, `Over` is utilized at 11/10, `Ctl` is a fixed-priority set.
const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile t = \"filament.temporal.complete/v1\";\n\
    dimension Time;\nunit ms : Time = rational(1, 1);\n\
    taskset Full {\n\
    task a periodic 10 ms deadline 10 ms wcet 5 ms priority 1 lo;\n\
    task b periodic 20 ms deadline 20 ms wcet 10 ms priority 2 lo;\n}\n\
    taskset Over {\n\
    task a periodic 10 ms deadline 10 ms wcet 6 ms priority 1 lo;\n\
    task b periodic 20 ms deadline 20 ms wcet 10 ms priority 2 lo;\n}\n\
    taskset Ctl {\n\
    task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
    task b periodic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
    task c periodic 12 ms deadline 12 ms wcet 5 ms priority 3 lo;\n}\n\
    taskset Mc {\n\
    task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
    task b periodic 6 ms deadline 6 ms wcet 1 ms priority 2 hi wcet_hi 3 ms;\n}\n\
    schedulable FullEdf on Full under edf;\n\
    schedulable CtlFp on Ctl under fixed_priority;\n\
    schedulable OverEdf on Over under edf;\n\
    schedulable McAmc on Mc under amc;\n\
    response AResponse5 on Full.a <= 5 ms under fixed_priority;\n\
    response AResponse4 on Full.a <= 4 ms under fixed_priority;\n";

/// The source route's document and exit, and the package route's over the
/// package compiled from the same request with the source deleted.
fn both(name: &str, items: &Value) -> (Value, i32, Value, i32) {
    let ws = Workspace::new(name);
    let members = json!({"models": [], "items": items});
    let path = request_over(&ws, SOURCE, &crate::counter::document(false), &[], members);
    let source = analyze(&path);
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the request")).expect("request JSON");
    let (selected, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("remove the source");
    let document = json!({"format": "native-analyze/1", "request": selected});
    let package = analyze(&ws.write("analyze-package.json", document.to_string().as_bytes()));
    (
        source.document(),
        source.exit,
        package.document(),
        package.exit,
    )
}

/// The package route's whole document and exit equal the source route's.
fn assert_parity(name: &str, claim: &str) -> Value {
    let (source, source_exit, package, package_exit) = both(name, &json!([{"claim": claim}]));
    assert_eq!(package, source, "{package}");
    assert_eq!(package_exit, source_exit, "{package}");
    package["items"][0].clone()
}

/// FR-247-AC-1: an EDF task set that fits proves with a certified closed form.
#[trace("TC-1593")]
#[test]
fn a_package_edf_task_set_that_fits_equals_the_source() {
    let item = assert_parity("package-sched-edf-fits", "FullEdf");
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["record"]["basis"]["analysis"], "edf", "{item}");
    assert_eq!(item["record"]["certification"], "certified", "{item}");
}

/// FR-247-AC-2: an over-utilized EDF task set refutes with the exact
/// utilization 11/10.
#[trace("TC-1593")]
#[test]
fn a_package_edf_overload_refutes_as_the_source_does() {
    let item = assert_parity("package-sched-edf-over", "OverEdf");
    assert_eq!(label(&item), "refuted", "{item}");
    let miss = &item["counterexample"]["counterexample"];
    assert_eq!(miss["type"], "schedulability-miss", "{miss}");
    assert_eq!(miss["miss"]["utilization"]["numerator"], "11", "{miss}");
    assert_eq!(miss["miss"]["utilization"]["denominator"], "10", "{miss}");
}

/// FR-633-AC-2: a fixed-priority response that meets its bound proves.
#[trace("TC-1593")]
#[test]
fn a_package_fixed_priority_response_that_meets_its_bound_equals_the_source() {
    let item = assert_parity("package-sched-fp-meets", "AResponse5");
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(
        item["record"]["basis"]["analysis"], "fixed-priority",
        "{item}"
    );
}

/// FR-633-AC-2: a response of 5 against a bound of 4 refutes with the task,
/// job, iterates, response and bound of the source route's miss.
#[trace("TC-1593")]
#[test]
fn a_package_fixed_priority_response_miss_refutes_as_the_source_does() {
    let item = assert_parity("package-sched-fp-miss", "AResponse4");
    assert_eq!(label(&item), "refuted", "{item}");
    let miss = &item["counterexample"]["counterexample"]["miss"];
    assert_eq!(miss["task"], "a", "{miss}");
    assert_eq!(miss["response"]["numerator"], "5", "{miss}");
    assert_eq!(miss["bound"]["numerator"], "4", "{miss}");
    assert!(
        miss["job"].is_string() && miss["iterates"].is_array(),
        "{miss}"
    );
}

/// FR-633-AC-1: a fixed-priority schedulable claim and an AMC claim settle
/// beside the others, in the request's order.
#[trace("TC-1593")]
#[test]
fn package_schedulability_items_keep_the_requests_order() {
    let items = json!([{"claim": "OverEdf"}, {"claim": "CtlFp"}, {"claim": "McAmc"},
        {"claim": "AResponse4"}]);
    let (source, source_exit, package, package_exit) = both("package-sched-mixed", &items);
    assert_eq!(package, source, "{package}");
    assert_eq!(package_exit, source_exit);
}

/// FR-246-AC-4: a named backend outside the claim's requirement candidates
/// stays excluded on the package route, as it is on the source route.
#[trace("TC-2961", "FR-246-AC-4", "FR-075-AC-23")]
#[trace("TC-3009", "FR-246-AC-5", "FR-075-AC-23")]
#[test]
fn a_package_schedulability_claim_rejects_a_backend_outside_its_requirements() {
    let items = json!([{"claim": "FullEdf", "backend": "en-6"}]);
    let (source, source_exit, package, package_exit) =
        both("package-sched-requirement-candidates", &items);

    assert_eq!(package, source, "{package}");
    assert_eq!(package_exit, source_exit);
    let item = &package["items"][0];
    assert_eq!(label(item), "unsupported", "{item}");
    assert_eq!(
        item["request"]["candidates"]["backends"],
        json!([]),
        "{item}"
    );
}

/// FR-246-AC-5, FR-075-AC-23: the package's admitted release relation
/// reaches candidate resolution, admitting EN-6 for a named task-product
/// request; a response claim remains unbacked. The closed interval-demand
/// search has no accepted certificate and retains the same incomplete
/// outcome on the source and package routes (FR-249-AC-19).
#[trace("TC-3009", "FR-246-AC-5")]
#[trace("TC-3009", "FR-075-AC-23")]
#[trace("FR-249-AC-19")]
#[test]
fn package_release_backing_admits_task_product_candidates() {
    let declarations = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        profile t = \"filament.temporal.complete/v1\";\n\
        model M = \"test/counter\";\n\
        dimension Time;\n\
        unit ms : Time = rational(1, 1);\n\
        time M dense unit ms;\n\
        taskset Pair {\n\
        task a periodic 4 ms deadline 3 ms wcet 1 ms priority 1 lo;\n\
        }\n\
        schedulable PairFp on Pair under fixed_priority;\n\
        response PairAResponse on Pair.a <= 3 ms under fixed_priority;\n\
        release Pair.a on M::Counter::inc;\n";
    let ws = Workspace::new("package-sched-release-backed-marker");
    let path = request_over(
        &ws,
        declarations,
        &crate::counter::document(false),
        &[],
        json!({"items": [{"claim": "PairFp"}, {"claim": "PairAResponse"}]}),
    );
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("request JSON");
    let mut source_request = request.clone();
    source_request["request"]["items"] = json!([{"claim": "PairFp", "backend": "en-6"}]);
    source_request["request"]
        .as_object_mut()
        .expect("source request members")
        .remove("invocation");
    let source = analyze(&ws.write(
        "analyze-release-source.json",
        source_request.to_string().as_bytes(),
    ));
    let source_document = source.document();
    let (_, bytes) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("remove the source");
    let package: Value = serde_json::from_slice(&bytes).expect("checked package JSON");
    let rows = package["schedulability_claims"]
        .as_array()
        .expect("schedulability claim rows");
    let names = package["claim_names"].as_array().expect("claim names");
    let mut relations = rows
        .iter()
        .map(|row| {
            let name = names
                .iter()
                .find(|name| {
                    name["declaration"] == row["declaration"]
                        && name["occurrence"]["ordinal"] == row["occurrence"]
                })
                .expect("the package names the schedulability claim");
            (
                name["name"].as_str().expect("claim name"),
                row["task_set"].as_str().expect("task set"),
                row["release_bindings"]
                    .as_array()
                    .expect("release bindings")
                    .len(),
            )
        })
        .collect::<Vec<_>>();
    relations.sort_unstable_by_key(|(name, _, _)| *name);
    assert_eq!(
        relations,
        [("PairAResponse", "Pair", 0), ("PairFp", "Pair", 1)]
    );

    let model_bytes = crate::counter::document(false);
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        [model_bytes.as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the counter model package is admitted");
    let mut evidence = filament_contract_model::CheckedPackageEvidence::new();
    for feature in package["lock"]["required_features"]
        .as_array()
        .expect("required package features")
    {
        evidence.support_feature(feature.as_str().expect("feature name"));
    }
    for (identity, domain) in packages.iter() {
        evidence
            .insert_domain_package_document(
                identity.clone(),
                domain.to_json_bytes().into_boxed_slice(),
            )
            .expect("one evidence package per identity");
    }
    let checked = match filament_contract_model::read_checked_package_bounded(
        &bytes,
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
        fixture.bounds(),
        fixture.storage(),
    ) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("the emitted package is admitted: {other:?}"),
    };
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 24);
    let bounds = fixture.bounds();
    let identity_bytes = std::fs::read(ws.path("handoff/identities.json")).expect("identity rows");
    let identity_rows =
        fsl_package::ReadIdentityRows::read(&identity_bytes, &checked, bounds, &storage)
            .expect("the package identity rows are admitted");
    let equality_bytes = std::fs::read(ws.path("handoff/equality.json")).expect("equality rows");
    let equality_rows =
        fsl_package::ReadEqualityRows::read(&equality_bytes, &checked, fixture.bounds(), &storage)
            .expect("the package equality rows are admitted");
    let bare = fsl_package::BarePackage::new(&checked)
        .with_canonical_bytes(&bytes)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identity_rows,
                equality: Some(&equality_rows),
            },
            bounds,
            &storage,
        )
        .expect("the package supply joins");
    let admitted_claims =
        fsl_package::schedulability_roots(bare.package(), fixture.bounds(), &storage)
            .expect("the schedulability roots fit the fixture bounds")
            .expect("the admitted package has schedulability roots");
    let release_claim = admitted_claims
        .iter()
        .find(|claim| {
            claim.claim().kind() == filament_contract_model::CheckedSchedulabilityKind::Schedulable
        })
        .expect("the package admits the schedulable claim");
    assert_eq!(release_claim.claim().task_set(), "Pair");
    let release_bindings = release_claim.claim().release_bindings().collect::<Vec<_>>();
    assert_eq!(release_bindings.len(), 1);
    assert_eq!(release_bindings[0].task_name(), "a");
    assert_eq!(
        release_bindings[0].selected_model_identity(),
        "test/counter"
    );
    assert_eq!(release_bindings[0].operation_member(), "inc");
    let operation_declarer = checked
        .graph()
        .nodes()
        .find(|node| {
            matches!(
                node.owner(),
                Some(filament_contract_model::CheckedNodeOwner::Model { identity, node })
                    if identity.as_ref() == "test/counter"
                        && node.as_ref() == "ix://test/counter/Counter"
            )
        })
        .expect("the checked model graph carries Counter's structural identity")
        .node_id()
        .into_owned();
    assert_eq!(
        release_bindings[0].operation_declaring_identity(),
        &operation_declarer
    );
    let response_claim = admitted_claims
        .iter()
        .find(|claim| {
            claim.claim().kind() == filament_contract_model::CheckedSchedulabilityKind::Response
        })
        .expect("the package admits the response claim");
    assert_eq!(response_claim.claim().task_set(), "Pair");
    assert_eq!(response_claim.claim().release_bindings().len(), 0);
    let snapshots = fsl_semantics::model::observation::DocumentProvision::new();
    let binding = fsl_analyze::analyze::SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &packages,
        snapshots: &snapshots,
        initial: Vec::new(),
        universes: Vec::new(),
    };
    let engines = fsl_analyze::analyze::Engines::fsl().expect("linked manifests");
    let selections = vec![fsl_analyze::analyze::document::ItemSelection {
        claim: Some("PairFp".to_owned()),
        backend: Some("en-6".to_owned()),
        ..fsl_analyze::analyze::document::ItemSelection::default()
    }];
    let mut capture = CandidateCapture::default();
    // The callback captures the package route's candidate output before the
    // item proceeds to package task-product execution.
    let result = fsl_analyze::analyze::document::settle_package_run(
        fsl_analyze::analyze::document::PackageRun {
            package: &bare,
            package_bytes: &bytes,
            supply: fsl_replay::HandoffSupply {
                dependencies: &[],
                identities: &identity_bytes,
                equality: Some(&equality_bytes),
                definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(),
            },
            subject: fsl_analyze::analyze::document::SubjectSelection::default(),
            binding,
            items: Some(&selections),
            engines: &engines,
            limits: fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            ),
            certification: Default::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: None,
            source_observation: None,
        },
        &mut capture,
        fixture.bounds().cancel(),
    );
    let settled = match &result {
        Ok(run) => format!("settled exit={} items={:?}", run.exit_code, run.items),
        Err(error) => format!("refused {error:?}"),
    };
    assert_eq!(
        *capture.candidates.borrow(),
        ["en-6"],
        "release_bindings={release_bindings:?}; package_run={settled}; captured claim {:?}, backend {:?}",
        capture.claim.borrow(),
        capture.backend.borrow()
    );
    let run = result.expect("the release-backed package item is admitted");
    assert_eq!(source.exit, 22, "{source_document}");
    assert_eq!(run.exit_code, 22, "{settled}");
    assert_eq!(source_document["diagnostics"], json!([]));
    assert_eq!(
        source_document["items"].as_array().expect("source items"),
        &run.items,
        "complete source and package items retain the same limits and outcome"
    );
    let [item] = run.items.as_slice() else {
        panic!("one named task-product item: {settled}");
    };
    assert_eq!(item["category"], "incomplete", "{item}");
    // Omitted BCET gives interval demand 0..1, outside the fixed-work gate.
    // FR-249's closed-search rule requires this result without an accepted
    // certificate; it makes no assertion about source-release reachability.
    assert_eq!(
        item["record"],
        json!({
            "backend": "en-6",
            "cause": {"kind": "bounded-search-incomplete", "reason": "certificate-unchecked"},
            "result": "incomplete",
            "settled_by": "result"
        }),
        "{item}"
    );
    assert!(item.get("certificate").is_none(), "{item}");
    assert!(item.get("task_search").is_none(), "{item}");
    assert!(item["record"].get("task_search").is_none(), "{item}");
}

/// FR-850-AC-3 (negative): package bytes missing the claim rows or nodes
/// refuse the request `invalid_package`, with no internal failure.
#[trace("TC-1593", "FR-850-AC-3")]
#[test]
fn malformed_package_rows_refuse_a_schedulability_item_typed() {
    let ws = Workspace::new("package-sched-malformed");
    let members = json!({"models": [], "items": [{"claim": "FullEdf"}]});
    let path = request_over(&ws, SOURCE, &crate::counter::document(false), &[], members);
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the request")).expect("request JSON");
    let (selected, package) = package_selection(&ws, &request["request"]);
    let good: Value = serde_json::from_slice(&package).expect("package JSON");
    let mut no_rows = good.clone();
    no_rows["schedulability_claims"] = json!([{"declaration": "x"}]);
    let mut no_nodes = good;
    no_nodes["nodes"] = json!([]);
    for (name, bytes) in [
        ("empty", b"{}".to_vec()),
        ("bad-claim-row", no_rows.to_string().into_bytes()),
        ("no-nodes", no_nodes.to_string().into_bytes()),
    ] {
        ws.write("handoff/checked-package.json", &bytes);
        let document = json!({"format": "native-analyze/1", "request": selected});
        let run = analyze(&ws.write("analyze-bad.json", document.to_string().as_bytes()));
        let document = run.document();
        assert_eq!(
            document["diagnostics"][0]["code"], "invalid_package",
            "{name}: {document}"
        );
        assert_eq!(document["items"], json!([]), "{name}");
        assert_eq!(run.exit, 20, "{name}");
    }
}

/// The package orders a task set's rows by task name, not by declaration:
/// a set declared out of name order, with jitter and blocking, settles with
/// the source route's whole document for every closed-form analysis.
#[trace("TC-1593")]
#[test]
fn a_package_task_set_declared_out_of_name_order_equals_the_source() {
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile t = \"filament.temporal.complete/v1\";\n\
        dimension Time;\nunit ms : Time = rational(1, 1);\n\
        taskset Rev {\n\
        task z periodic 12 ms deadline 12 ms wcet 5 ms priority 1 jitter 1 ms blocking 1 ms lo;\n\
        task m sporadic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
        task a periodic 4 ms deadline 4 ms wcet 1 ms priority 3 lo;\n}\n\
        taskset Plain {\n\
        task z periodic 12 ms deadline 12 ms wcet 5 ms priority 1 lo;\n\
        task m periodic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
        task a periodic 4 ms deadline 4 ms wcet 1 ms priority 3 lo;\n}\n\
        schedulable RevFp on Rev under fixed_priority;\n\
        response RevZ on Rev.z <= 3 ms under fixed_priority;\n\
        schedulable PlainEdf on Plain under edf;\n";
    let ws = Workspace::new("package-sched-order");
    let members = json!({"models": [], "items": [{"claim": "RevFp"}, {"claim": "RevZ"},
        {"claim": "PlainEdf"}]});
    let path = request_over(&ws, source, &crate::counter::document(false), &[], members);
    let sourced = analyze(&path);
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the request")).expect("request JSON");
    let (selected, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("remove the source");
    let document = json!({"format": "native-analyze/1", "request": selected});
    let package = analyze(&ws.write("analyze-package.json", document.to_string().as_bytes()));
    assert_eq!(
        package.document(),
        sourced.document(),
        "{}",
        package.document()
    );
    assert_eq!(package.exit, sourced.exit);
}

/// FR-255-AC-24 (TC-721), FR-247: `schedule.max_demand_points` passed by the
/// caller bounds the QPA walk of a schedulability item on the source route
/// and the package route alike, and the item settles `incomplete` naming the
/// limit, the caller's value and the setting.
#[trace("TC-721", "FR-255-AC-24")]
#[test]
fn caller_schedule_max_demand_points_bounds_both_routes() {
    use fsl_foundation::Setting;

    let period = 1_048_580_u64;
    let long_period = period * period + 1;
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         dimension Time;\nunit ms : Time = rational(1, 1);\n\
         taskset Many {{\n\
         task a periodic {period} ms deadline {period} ms wcet {} ms priority 1 lo;\n\
         task b periodic {long_period} ms deadline {long_period} ms wcet {period} ms priority 2 lo;\n\
         }}\n\
         schedulable ManyEdf on Many under edf;\n",
        period - 1
    );
    let ws = Workspace::new("caller-schedule-demand-points");
    let path = request_over(
        &ws,
        &unit,
        &crate::counter::document(false),
        &[],
        json!({"models": [], "items": [{"claim": "ManyEdf"}]}),
    );
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the request")).expect("request JSON");
    let (selected, _) = package_selection(&ws, &request["request"]);
    let package = ws.write(
        "analyze-package.json",
        json!({"format": "native-analyze/1", "request": selected})
            .to_string()
            .as_bytes(),
    );
    let mut runs = vec![(
        "source",
        crate::analyze_cli_support::analyze_under(&path, &[(Setting::ScheduleMaxDemandPoints, 3)]),
    )];
    std::fs::remove_file(ws.path("program.fsl")).expect("remove the source");
    runs.push((
        "package",
        crate::analyze_cli_support::analyze_under(
            &package,
            &[(Setting::ScheduleMaxDemandPoints, 3)],
        ),
    ));
    for (route, run) in runs {
        let item = run.item(0);
        assert_eq!(run.exit, 22, "{route}: {}", run.document());
        assert_eq!(label(&item), "incomplete", "{route}: {item}");
        let cause = &item["record"]["cause"];
        assert_eq!(cause["limit"], "max_demand_points", "{route}: {item}");
        assert_eq!(cause["value"], 3, "{route}: {item}");
        assert_eq!(
            cause["setting"], "schedule.max_demand_points",
            "{route}: {item}"
        );
    }
    for operand in [
        "schedule.max_demand_points=0",
        "schedule.max_demand_points=1.5",
    ] {
        let refusal = fsl_foundation::setting::parse_operands([operand]).unwrap_err();
        assert_eq!(
            refusal.cause,
            fsl_foundation::UsageCause::NotAnInteger,
            "{operand}"
        );
    }
    let mut replay = fsl_command::command::CommandLimits::replay();
    assert!(replay.set(Setting::ScheduleMaxDemandPoints, 3).is_err());
}

/// FR-248-AC-6: one source holding the schedulable `Pair3` (`PairOk`) and the
/// missing `Pair4` (`PairFp`) settles each claim over its own task set on the
/// source route and the package route alike: `PairOk` is proved `certified`,
/// `PairFp` is refuted, and the two documents are equal.
#[trace("FR-248-AC-6")]
#[test]
fn two_claims_over_two_task_sets_each_settle_over_their_own_on_both_routes() {
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile t = \"filament.temporal.complete/v1\";\n\
        dimension Time;\nunit ms : Time = rational(1, 1);\n\
        taskset Pair3 {\n\
        task a periodic 5 ms deadline 5 ms wcet 2 ms priority 1 lo;\n\
        task b periodic 7 ms deadline 7 ms wcet 3 ms priority 2 lo;\n}\n\
        taskset Pair4 {\n\
        task a periodic 5 ms deadline 5 ms wcet 2 ms priority 1 lo;\n\
        task b periodic 7 ms deadline 7 ms wcet 4 ms priority 2 lo;\n}\n\
        schedulable PairOk on Pair3 under fixed_priority;\n\
        schedulable PairFp on Pair4 under fixed_priority;\n";
    let ws = Workspace::new("package-sched-two-claims");
    let members = json!({"models": [], "items": [{"claim": "PairOk"}, {"claim": "PairFp"}]});
    let path = request_over(&ws, source, &crate::counter::document(false), &[], members);
    let sourced = analyze(&path);
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the request")).expect("request JSON");
    let (selected, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("remove the source");
    let document = json!({"format": "native-analyze/1", "request": selected});
    let package = analyze(&ws.write("analyze-package.json", document.to_string().as_bytes()));
    for run in [&sourced, &package] {
        let document = run.document();
        assert_eq!(label(&document["items"][0]), "proved", "{document}");
        assert_eq!(
            document["items"][0]["record"]["certification"], "certified",
            "{document}"
        );
        assert_eq!(label(&document["items"][1]), "refuted", "{document}");
    }
    assert_eq!(
        package.document(),
        sourced.document(),
        "{}",
        package.document()
    );
    assert_eq!(package.exit, sourced.exit);
}
