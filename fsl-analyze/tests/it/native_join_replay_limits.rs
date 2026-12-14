// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255-AC-66 (with AC-57 and AC-58): the caller's `i2.work_units` and
//! `i2.native_join_storage` limits reach the package-reading routes of an
//! analyze run that settles a counterexample, and the replay checker itself.
//!
//! Public entry: `fsl_command::command::analyze_with_limits` with caller
//! `CommandLimits::analyze()` (through `analyze_cli_support::analyze_under`),
//! over the Counter package route (a compiled handoff) and the source route
//! (a package the run emits and re-reads).

use std::path::Path;

use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{
    analyze_items, AnalyzeLimits, ClauseExplorationLimits, ClauseSubject, DeadlineSupply, Engine,
    Engines,
};
use fsl_foundation::{RequestIndex, Setting, SettingLimits};
use fsl_replay::{InconclusiveCause, ModelTraceSettlement};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze_under, bounded, clause, counter_request, output_admission_for_limits,
    package_selection, request_members, Workspace,
};

const SETTINGS: [Setting; 2] = [Setting::I2WorkUnits, Setting::I2NativeJoinStorage];

/// The Counter claims: a refuted temporal clause (a lasso replayed through
/// `replay_model_trace_from_package`), a refuted `invariant` (the model
/// counterexample route) and a refuted state-graph claim (the graph evidence
/// replay of `replay_model_graph_from_package`).
const CLAIMS: [(&str, &str); 3] = [
    ("AtMostTwo", "temporal clause (model trace replay)"),
    ("AtMostTwoInv", "invariant (model counterexample replay)"),
    ("NeverHolds", "state-graph claim (graph evidence replay)"),
];

fn body() -> String {
    format!(
        "{}{}{}",
        bounded(),
        clause("AtMostTwo", "", "always holds(c.value <= 2)"),
        "invariant AtMostTwoInv using v on M::Counter at current { self.value <= 2 }\n\
         possible NeverHolds using v over (c: M::Counter) { false }\n"
    )
}

/// The smallest bound in `0..=ceiling` for which `succeeds` holds.
fn smallest_sufficient(ceiling: u64, succeeds: impl Fn(u64) -> bool) -> u64 {
    assert!(succeeds(ceiling), "the ceiling suffices");
    let (mut low, mut high) = (0_u64, ceiling);
    if succeeds(0) {
        return 0;
    }
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if succeeds(middle) {
            high = middle;
        } else {
            low = middle;
        }
    }
    high
}

/// Whether the item settled `refuted` with its counterexample replayed.
fn replayed(document: &Value, index: usize) -> bool {
    document["items"][index]["record"]["result"] == "refuted"
        && document["items"][index]["replay"]["reproduced"] == true
}

/// The request over the Counter package `claim` selects, from the compiled
/// handoff (the package route: no source is read).
fn package_request(ws: &Workspace, claim: &str) -> std::path::PathBuf {
    let items = json!([{"claim": claim}]);
    let _ = counter_request(ws, &body(), items.clone());
    let (members, _) = package_selection(ws, &request_members(Some(items)));
    ws.write(
        &format!("analyze-package-{claim}.json"),
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    )
}

fn document_under(request: &Path, setting: Setting, bound: u64) -> Value {
    analyze_under(request, &[(setting, bound)]).document()
}

/// FR-255-AC-66, FR-255-AC-58: through the public analyze entry on the
/// package route, each caller setting is the bound of the native-join budget
/// of each package counterexample route. At the measured need the
/// counterexample replays and reproduces; one below it the budget denies the
/// item as `incomplete` `limit-reached` with `stage_limit_exceeded`, naming
/// the exhausted resource of that setting.
///
/// The denial owner at the bound one short is the model-check engine (`en-1`)
/// that reads the package before any replay runs; the item shows no replay.
#[trace("FR-255-AC-66")]
#[test]
fn the_callers_i2_limits_bound_each_package_counterexample_route() {
    for (claim, route) in CLAIMS {
        let ws = Workspace::new(&format!("nj-package-{claim}"));
        let request = package_request(&ws, claim);
        for (setting, exhausted) in [
            (Setting::I2WorkUnits, "exhausted_work"),
            (Setting::I2NativeJoinStorage, "exhausted_storage"),
        ] {
            let need = smallest_sufficient(1 << 20, |bound| {
                replayed(&document_under(&request, setting, bound), 0)
            });
            assert!(need > 0, "{claim} {}: charged", setting.name());
            let short = document_under(&request, setting, need - 1);
            let record = &short["items"][0]["record"];
            assert_eq!(
                record["result"],
                "incomplete",
                "{route} {}: {short}",
                setting.name()
            );
            assert_eq!(record["cause"]["kind"], "limit-reached", "{route}: {short}");
            assert_eq!(
                record["diagnostic"]["code"],
                "stage_limit_exceeded",
                "{route} {}: {short}",
                setting.name()
            );
            assert_eq!(
                record["diagnostic"]["cause"],
                exhausted,
                "{route} {}: {short}",
                setting.name()
            );
            assert_eq!(
                record["backend"], "en-1",
                "the engine owns the denial: {short}"
            );
            assert!(
                short["items"][0]["replay"].is_null(),
                "{route}: no replay ran: {short}"
            );
        }
    }
}

/// FR-255-AC-66, observed: on the source route `i2.work_units` bounds the
/// package the run emits and re-reads: at the measured need the run replays
/// all three counterexamples; one below it package admission (stage S4) is
/// denied before any item runs. `i2.native_join_storage` is charged by none
/// of the source route's package reads (the Counter package takes none), so a
/// zero storage bound passes the same run.
#[trace("FR-255-AC-66")]
#[test]
fn the_source_route_bounds_the_emitted_package_by_work_units_and_charges_no_storage() {
    let ws = Workspace::new("nj-source-route");
    let items = json!([{"claim": "AtMostTwo"}, {"claim": "AtMostTwoInv"}, {"claim": "NeverHolds"}]);
    let request = counter_request(&ws, &body(), items);
    let all_replayed = |document: &Value| (0..3).all(|index| replayed(document, index));
    let need = smallest_sufficient(1 << 20, |bound| {
        all_replayed(&document_under(&request, Setting::I2WorkUnits, bound))
    });
    let short = document_under(&request, Setting::I2WorkUnits, need - 1);
    assert_eq!(short["last_stage"], "S4", "{short}");
    assert_eq!(
        short["diagnostics"][0]["code"], "resource_exhausted",
        "{short}"
    );
    assert_eq!(short["items"], json!([]), "no item ran: {short}");
    let free = document_under(&request, Setting::I2NativeJoinStorage, 0);
    assert!(
        all_replayed(&free),
        "storage is charged by no source-route read: {free}"
    );
}

/// The Counter world's refuted clause and its counterexample (the package of
/// `crate::clause_item::world()`, emitted by the run).
fn counterexample(world: &crate::model_world::World) -> Box<fsl_replay::TemporalCounterexample> {
    let subject = crate::clause_item::subject(world, ClauseExplorationLimits::default());
    let mut engines = Engines::default();
    engines
        .with(Engine::model_check().expect("EN-1's own manifest is admitted"))
        .expect("one engine");
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output = output_admission_for_limits(&limits);
    let mut records = analyze_items(
        &engines,
        vec![subject.item(RequestIndex::new(0))],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output,
    )
    .expect("the output allowance admits the request");
    records
        .remove(0)
        .model_check
        .as_ref()
        .and_then(|model| model.counterexample.clone())
        .expect("the run refutes the clause")
}

/// The replay of `cx` with `setting` bounded at `bound` in the run's limits.
fn replay_under(
    world: &crate::model_world::World,
    cx: &fsl_replay::TemporalCounterexample,
    setting: Setting,
    bound: u64,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    assert!(limits.read.set_bound(setting, bound), "{}", setting.name());
    let node = &world.package.checked().temporal_clauses()[0];
    let key = OccurrenceKey::new(node.identity().clone(), node.claim().clone());
    let subject = ClauseSubject::new(
        &fsl_analyze::analyze::RunInput::source(&world.package),
        world.binding(&["c"]),
        limits,
        &world.extra.provision,
        &key,
        ClauseExplorationLimits::default(),
    )
    .expect("the package holds the clause");
    let mut output =
        output_admission_for_limits(&AnalyzeLimits::published(DeadlineSupply::Unbounded));
    subject.replay_counterexample(cx, &Cancel::new(), &mut output)
}

fn reproduces(
    result: &Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>,
) -> bool {
    matches!(
        result,
        Ok(replay) if matches!(replay.settlement, ModelTraceSettlement::Reproduced { .. })
    )
}

/// FR-255-AC-66, FR-255-AC-58: the replay checker itself (the model trace
/// replay of a clause's counterexample over the emitted package) is bounded
/// by the run's `i2.work_units`: it reproduces at the measured need, and one
/// below it the native budget refuses the replay, which settles
/// `inconclusive` `replay_refused` naming `i2.work_units`, the configured
/// bound and a larger attempted count.
#[trace("FR-255-AC-66", "FR-255-AC-58")]
#[test]
fn the_callers_i2_work_units_bound_the_model_trace_replay() {
    let world = crate::clause_item::world();
    let cx = counterexample(&world);
    let setting = Setting::I2WorkUnits;
    let need = smallest_sufficient(1 << 22, |bound| {
        reproduces(&replay_under(&world, &cx, setting, bound))
    });
    assert!(need > 0);
    let refusal = replay_under(&world, &cx, setting, need - 1).expect_err("one short");
    let InconclusiveCause::ReplayRefusedAtLimit { code, limit } = InconclusiveCause::from(&refusal)
    else {
        panic!("a limit refusal names its limit: {refusal:?}");
    };
    assert_eq!(code, fsl_foundation::Code::StageLimitExceeded);
    assert_eq!(limit.setting(), setting);
    assert_eq!(limit.configured_bound(), need - 1);
    assert!(
        limit.actual() > u128::from(need - 1),
        "attempted {}",
        limit.actual()
    );
}

/// FR-255-AC-66, observed: the model trace replay of the Counter clause's
/// counterexample charges no native-join storage, so `i2.native_join_storage`
/// at zero still reproduces it. The storage setting reaches the package
/// reads of the model-check engine on the package route (see
/// `the_callers_i2_limits_bound_each_package_counterexample_route`) but no
/// replay re-read of this fixture.
#[test]
fn the_model_trace_replay_charges_no_native_join_storage() {
    let world = crate::clause_item::world();
    let cx = counterexample(&world);
    assert!(reproduces(&replay_under(
        &world,
        &cx,
        Setting::I2NativeJoinStorage,
        0
    )));
}
