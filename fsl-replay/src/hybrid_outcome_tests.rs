// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solver results observed through the outcome document and package facade.
use crate::hybrid::*;
use crate::hybrid_replay::*;
use crate::outcome::OutcomeItem;
use crate::proof_result::bound_dimension::BoundDimension;
use crate::proof_result::solver_basis::{
    ClaimHorizon, NegativeHorizon, SolverCoverage, SolverHorizon, SolverMethod, SolverOutcome,
    SolverStop,
};
use crate::proof_result::*;
use filament_exact::{Cancel, CancelCause, Rational, StorageBudget, StorageClass};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::{RequestIndex, SourceIdentity};
use fsl_replay_base::proof_result::TerminalRecord;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_rational, fixture_storage, FixtureContext,
};
use fsl_semantics::check::{CheckedHybridClaim, PackageDeclarations, SourceCheckedGraph};
use ix_trace_rs::trace;
use serde_json::json;
use std::collections::BTreeSet;

fn horizon(seconds: u64) -> SolverHorizon {
    SolverHorizon::new(
        fixture_rational(seconds, 1),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("non-negative")
}

fn result(method: SolverMethod, outcome: SolverOutcome) -> SolverResult {
    SolverResult {
        method,
        outcome,
        coverage: SolverCoverage::Bounded {
            horizon: horizon(10),
            jumps: 3,
            exhaustive: BTreeSet::from([BoundDimension::Time]),
        },
    }
}

fn claim() -> ClaimHorizon {
    ClaimHorizon::ModelTime(Some(horizon(10)))
}

fn item(result: &SolverResult) -> serde_json::Value {
    let mut record = TerminalRecord::from_value(
        RequestIndex::new(0),
        result
            .terminal_value(&claim(), &HybridCheck::replay(&unreached_bounds().0))
            .expect("bounded solver settlement"),
    );
    serde_json::to_value(OutcomeItem::from_terminal(&mut record)).expect("serializes")
}

const NO_INITIAL_STATE_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n\
         dimension Time;\n\
         unit s : Time = rational(1, 1);\n\
         hybrid Braking using p {\n\
           initial { mode Moving when { v = 30 }; }\n\
           mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }\n\
             flow { v' = -a; a' = 0; t' = 1; }\n\
             transition to Stopped when { v = 0 } reset { v = 0 };\n\
           mode Stopped invariant { v = 0 }\n\
             flow { v' = 0; a' = 0; t' = 1; }\n\
         }\n\
         temporal SlowEnough using p over (h: Braking) clock \"model-time\"\
           on origin { always [0, 10] holds(h.v < 30) }\n";

/// FR-447's `Braking` and `SlowEnough`, with the declared initial set
/// empty because the `Moving` condition is outside its invariant.
fn no_initial_state_fixture() -> (SourceCheckedGraph, CheckedHybridClaim) {
    let parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser_context,
        SourceIdentity::new("agent-ix", "qsl-1035"),
        "program.native",
        NO_INITIAL_STATE_SOURCE.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        fsl_semantics::model::intake::SelectedModels::default(),
        Vec::new(),
        &fsl_replay_spine::route::test_bounds(),
        &StorageBudget::new(
            StorageClass::Builder,
            fsl_replay_spine::route::DEFAULT_BUILDER_BYTES,
        ),
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let claim = match graph.hybrid_claims() {
        [claim] => claim
            .checked_copy(fixture_bounds(), fixture_storage())
            .expect("fixture claim"),
        _ => panic!("one checked hybrid claim"),
    };
    (graph, claim)
}

/// Replay and check bounds no settlement in this module reaches.
fn unreached_bounds() -> (HybridReplayBounds, HybridCheckBounds) {
    let limits = HybridCheckLimits {
        max_boxes: u64::MAX,
        max_constraints: u64::MAX,
        max_witnesses: u64::MAX,
        max_coefficient_bits: u64::MAX,
    };
    (
        HybridReplayBounds::new(u64::MAX, Cancel::new()),
        HybridCheckBounds::new(limits, Cancel::new()),
    )
}

fn resolved_package_value(
    package: &[u8],
) -> Result<serde_json::Value, fsl_package_base::wire_id::WireGraphError> {
    let native = fsl_replay_base::result::identity_admission::IdentityAdmission::new(
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("fixture identity admission");
    fsl_package_base::wire_id::resolved_package_value(
        package,
        &native,
        Default::default(),
        fixture_bounds().cancel(),
    )
}

fn process_item(package: &[u8], budget: SolverBudget) -> HybridProcessItem {
    let wire = resolved_package_value(package).expect("the package's document-held identities");
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic graph nodes");
    let claim = nodes
        .iter()
        .find(|node| {
            node["semantic_form"] == "temporal_clause"
                && node["occurrences"].as_array().is_some_and(|occurrences| {
                    occurrences
                        .iter()
                        .any(|occurrence| occurrence["role"] == "claim")
                })
        })
        .expect("emitted hybrid claim");
    let occurrence = claim["occurrences"]
        .as_array()
        .expect("claim occurrences")
        .iter()
        .find(|occurrence| occurrence["role"] == "claim")
        .expect("claim occurrence");
    HybridProcessItem::new(
        RequestIndex::new(0),
        json!({"node": claim["node_id"], "occurrence": occurrence}),
        json!({"classification": "bounded", "bounds": []}),
        json!({"type": "set", "backends": ["hybrid-fixture"]}),
        budget,
    )
}

fn process_stage() -> HybridProcessStage {
    HybridProcessStage {
        manifest: vec![
            json!({"backend": "hybrid-fixture", "tool": {"name": "fixture", "version": "1"},
            "advertises": [{"kind": "temporal-satisfaction", "mode": "bounded"}]}),
        ],
        dependencies: Vec::new(),
    }
}

fn process_package_context() -> HybridProcessPackageContext {
    let mut context = HybridProcessPackageContext::new();
    context.support_feature("filament.value.complete/v1");
    context
}

/// FSpec FR-193's verdict map, FR-250's table: a sound `Unsat` settles
/// `proved`, `uncertified`, with its horizon and jump bound.
#[trace("TC-705", "FR-250-AC-2")]
#[test]
fn a_sound_unsat_settles_proved_uncertified_with_horizon_and_jumps() {
    let sound = result(SolverMethod::DeltaComplete, SolverOutcome::Unsat);
    assert!(matches!(
        sound.terminal_value(&claim(), &HybridCheck::replay(&unreached_bounds().0)).expect("bounded solver settlement"),
        TerminalValue::Proved {
            basis: ProofBasis::BoundedSolver {
                method: SolverMethod::DeltaComplete,
                horizon: actual,
                jumps: 3,
                exhaustive,
            },
            certification: Certification::Uncertified,
        } if actual == horizon(10) && exhaustive == BTreeSet::from([BoundDimension::Time])
    ));
    assert_eq!(
        item(&sound),
        json!({
            "record": {"settled_by": "result"},
            "accounting": {"request_index": 0, "settled_by": "result"},
            "request_index": 0,
            "result": "proved",
            "cause": null,
            "basis": {
                "type": "bounded-solver",
                "method": "delta-complete",
                "horizon": {"numerator": "10", "denominator": "1"},
                "jumps": 3,
                "exhaustive": ["time"],
            },
            "certification": "uncertified",
            "category": "success",
        })
    );
    assert_eq!(
        sound
            .basis(&claim(), &HybridCheck::replay(&unreached_bounds().0))
            .expect("bounded solver settlement"),
        SettlementBasis::ClosedScope
    );
    let enclosure = result(
        SolverMethod::FlowpipeOutwardRounded,
        SolverOutcome::EnclosureDisjoint,
    );
    assert!(matches!(
        enclosure
            .terminal_value(&claim(), &HybridCheck::replay(&unreached_bounds().0))
            .expect("bounded solver settlement"),
        TerminalValue::Proved {
            certification: Certification::Uncertified,
            ..
        }
    ));
}

/// Every other result is `inconclusive`, `solver-inconclusive`.
#[trace("TC-705", "FR-250-AC-2")]
#[test]
fn an_unsound_or_undecided_result_settles_inconclusive() {
    let unsound = [
        result(SolverMethod::DeltaComplete, SolverOutcome::DeltaSat(None)),
        result(
            SolverMethod::FlowpipeUnrounded,
            SolverOutcome::EnclosureDisjoint,
        ),
        result(
            SolverMethod::FlowpipeOutwardRounded,
            SolverOutcome::EnclosureMeetsUnsafe(None),
        ),
        result(SolverMethod::DeltaComplete, SolverOutcome::Unknown(None)),
        result(SolverMethod::FlowpipeOutwardRounded, SolverOutcome::Unsat),
    ];
    for result in &unsound {
        assert_eq!(
            result
                .basis(&claim(), &HybridCheck::replay(&unreached_bounds().0))
                .expect("bounded solver settlement"),
            SettlementBasis::Unsettled
        );
        assert!(
            matches!(
                result
                    .terminal_value(&claim(), &HybridCheck::replay(&unreached_bounds().0))
                    .expect("bounded solver settlement"),
                TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive {
                    trace: None,
                    replay: None
                })
            ),
            "{result:?}"
        );
    }
    assert_eq!(
        item(&unsound[0]),
        json!({
            "record": {"settled_by": "result"},
            "accounting": {"request_index": 0, "settled_by": "result"},
            "request_index": 0,
            "result": "inconclusive",
            "cause": {"kind": "solver-inconclusive"},
            "category": "inconclusive",
        })
    );
}

/// A solver stopped by its time budget settles `incomplete`,
/// `timed-out`, carrying no seconds; one stopped by its step budget
/// settles `incomplete`, `limit-reached` naming `max_solver_steps`.
#[trace("TC-705", "FR-250-AC-2", "FR-250-AC-3")]
#[test]
fn a_stopped_solver_settles_incomplete_by_the_budget_that_stopped_it() {
    let timed = result(
        SolverMethod::DeltaComplete,
        SolverOutcome::Stopped(SolverStop::Time),
    );
    assert_eq!(
        timed
            .basis(&claim(), &HybridCheck::replay(&unreached_bounds().0))
            .expect("bounded solver settlement"),
        SettlementBasis::Unavailable
    );
    assert_eq!(
        item(&timed),
        json!({
            "record": {"settled_by": "result"},
            "accounting": {"request_index": 0, "settled_by": "result"},
            "request_index": 0,
            "result": "incomplete",
            "cause": {"kind": "timed-out"},
            "category": "incomplete",
        })
    );
    let mut frontend_deadline = TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(fsl_foundation::stop_record::StopRecord {
                cause: fsl_foundation::stop_record::StopCause::Deadline,
                setting: None,
                bound: None,
                needed: None,
                location: None,
                call_stack: Vec::new(),
                position: None,
                steps: None,
            }),
        }),
    );
    let frontend_deadline =
        serde_json::to_value(OutcomeItem::from_terminal(&mut frontend_deadline))
            .expect("the frontend deadline record serializes");
    assert_eq!(frontend_deadline["cause"]["kind"], "cancelled");
    assert_eq!(frontend_deadline["cause"]["source"], "deadline");
    assert_ne!(item(&timed)["cause"], frontend_deadline["cause"]);
    let stepped = result(
        SolverMethod::DeltaComplete,
        SolverOutcome::Stopped(SolverStop::Steps(1000)),
    );
    assert_eq!(
        stepped
            .basis(&claim(), &HybridCheck::replay(&unreached_bounds().0))
            .expect("bounded solver settlement"),
        SettlementBasis::Unavailable
    );
    assert_eq!(
        item(&stepped),
        json!({
            "record": {"settled_by": "result"},
            "accounting": {"request_index": 0, "settled_by": "result"},
            "request_index": 0,
            "result": "incomplete",
            "cause": {
                "kind": "limit-reached",
                "limit": "max_solver_steps",
                "value": 1000,
                "setting": "hybrid.max_solver_steps",
            },
            "category": "incomplete",
        })
    );
}

/// FR-250's table over every method and outcome, written out cell by
/// cell: only a delta-complete `Unsat` and an outward-rounded
/// `EnclosureDisjoint` prove, a stop is incomplete (a time stop `timed-out`, a step stop
/// `limit-reached`), the rest are
/// inconclusive, and none is `refuted` or `certified`.
#[trace("TC-705", "FR-250-AC-2")]
#[test]
fn every_method_and_outcome_settles_as_the_table_states() {
    use SolverMethod::{DeltaComplete as D, FlowpipeOutwardRounded as O, FlowpipeUnrounded as U};
    use SolverOutcome::{EnclosureDisjoint, Unsat};
    let delta_sat = || SolverOutcome::DeltaSat(None);
    let meets_unsafe = || SolverOutcome::EnclosureMeetsUnsafe(None);
    let unknown = || SolverOutcome::Unknown(None);
    #[derive(Clone, Copy)]
    enum ExpectedSettlement {
        Proved,
        Inconclusive,
        TimedOut,
        StepsReached,
    }
    use ExpectedSettlement::{Inconclusive, Proved, StepsReached, TimedOut};
    let time = || SolverOutcome::Stopped(SolverStop::Time);
    let steps = || SolverOutcome::Stopped(SolverStop::Steps(1));
    let table = [
        (D, Unsat, Proved),
        (D, delta_sat(), Inconclusive),
        (D, EnclosureDisjoint, Inconclusive),
        (D, meets_unsafe(), Inconclusive),
        (D, unknown(), Inconclusive),
        (D, time(), TimedOut),
        (D, steps(), StepsReached),
        (O, Unsat, Inconclusive),
        (O, delta_sat(), Inconclusive),
        (O, EnclosureDisjoint, Proved),
        (O, meets_unsafe(), Inconclusive),
        (O, unknown(), Inconclusive),
        (O, time(), TimedOut),
        (O, steps(), StepsReached),
        (U, Unsat, Inconclusive),
        (U, delta_sat(), Inconclusive),
        (U, EnclosureDisjoint, Inconclusive),
        (U, meets_unsafe(), Inconclusive),
        (U, unknown(), Inconclusive),
        (U, time(), TimedOut),
        (U, steps(), StepsReached),
    ];
    for (method, outcome, expect) in table {
        let settled = result(method, outcome);
        let outcome = &settled.outcome;
        let (value, basis) = (
            settled
                .terminal_value(&claim(), &HybridCheck::replay(&unreached_bounds().0))
                .expect("bounded solver settlement"),
            settled
                .basis(&claim(), &HybridCheck::replay(&unreached_bounds().0))
                .expect("bounded solver settlement"),
        );
        match expect {
            Proved => {
                assert!(
                    matches!(
                        value,
                        TerminalValue::Proved {
                            basis: ProofBasis::BoundedSolver {
                                method: actual_method,
                                horizon: actual_horizon,
                                jumps: 3,
                                exhaustive,
                            },
                            certification: Certification::Uncertified,
                        } if actual_method == method && actual_horizon == horizon(10)
                            && exhaustive == BTreeSet::from([BoundDimension::Time])
                    ),
                    "{method:?} {outcome:?}"
                );
                assert_eq!(basis, SettlementBasis::ClosedScope);
            }
            Inconclusive => {
                assert!(
                    matches!(
                        value,
                        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive {
                            trace: None,
                            replay: None
                        })
                    ),
                    "{method:?} {outcome:?}"
                );
                assert_eq!(basis, SettlementBasis::Unsettled);
            }
            TimedOut => {
                assert!(
                    matches!(value, TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if stop.cause == fsl_foundation::stop_record::StopCause::Deadline),
                    "{method:?} {outcome:?}"
                );
                assert_eq!(basis, SettlementBasis::Unavailable);
            }
            StepsReached => {
                assert!(
                    matches!(
                        value,
                        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if stop.setting == Some(ModelCheckLimit::SolverSteps.setting()) && stop.bound == Some(1)
                    ),
                    "{method:?} {outcome:?}"
                );
                assert_eq!(basis, SettlementBasis::Unavailable);
            }
        }
    }
}

#[test]
fn a_horizon_is_exact_non_negative_and_wires_its_components_as_strings() {
    let negative = fixture_rational(-1_i64, 1);
    assert_eq!(
        SolverHorizon::new(negative, fixture_bounds(), fixture_storage()),
        Err(NegativeHorizon::Negative)
    );
    let half = fixture_rational(u64::MAX, 2);
    assert_eq!(
        serde_json::to_value(
            SolverHorizon::new(half, fixture_bounds(), fixture_storage()).expect("non-negative")
        )
        .expect("wire"),
        json!({"numerator": "18446744073709551615", "denominator": "2"})
    );
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

#[trace("TC-705", "FR-250-AC-3")]
#[test]
fn max_solver_time_rounds_up_to_whole_seconds_and_unset_members_take_the_supplied_bounds() {
    let seconds = |time: Rational| {
        SolverBudget::from_request(Some(&time), None)
            .expect("admitted")
            .time_seconds()
    };
    assert_eq!(seconds(ratio(3, 2)), Some(2));
    assert_eq!(seconds(ratio(2, 1)), Some(2));
    assert_eq!(seconds(ratio(1, 5)), Some(1));

    let unset = SolverBudget::from_request(None, None).expect("admitted");
    assert_eq!(unset.resolved(60, 1_000_000), (60, 1_000_000));
    let set = SolverBudget::from_request(Some(&ratio(3, 2)), Some(1000)).expect("admitted");
    assert_eq!(set.resolved(7, 9), (2, 1000));
}

#[trace("TC-705", "FR-250-AC-3")]
#[test]
fn the_request_writer_writes_whole_seconds_and_omits_unset_members() {
    let rounded = SolverBudget::from_request(Some(&ratio(3, 2)), None).expect("admitted");
    assert_eq!(
        rounded.hybrid_member(),
        Some(json!({"limits": {"max_solver_time": 2}}))
    );
    let both = SolverBudget::from_request(Some(&ratio(1, 5)), Some(1000)).expect("admitted");
    assert_eq!(
        both.hybrid_member(),
        Some(json!({"limits": {"max_solver_time": 1, "max_solver_steps": 1000}}))
    );
    assert_eq!(
        serde_json::to_vec(&both.hybrid_member().expect("the process request member"))
            .expect("serializes the process request member"),
        br#"{"limits":{"max_solver_steps":1000,"max_solver_time":1}}"#
    );
    let unset = SolverBudget::from_request(None, None).expect("admitted");
    assert_eq!(unset.hybrid_member(), None);
    assert_eq!(
        SolverBudget::read_hybrid(&both.hybrid_member().expect("set")),
        Ok(both)
    );
}

#[trace("TC-705", "FR-250-AC-3")]
#[test]
fn process_requests_distinguish_genuine_clauses_with_identical_slot_ids() {
    let source = format!(
        "{}\ntemporal Two using p over (h: Braking) clock \"model-time\" on origin {{ always [0, 10] holds(h.v < 29) }}",
        NO_INITIAL_STATE_SOURCE.replace("temporal SlowEnough", "temporal One"),
    );
    let package = crate::compile_package(
        crate::CompileRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("test", "hybrid-claim-identity"),
                package_name: "fixture".into(),
                path: "hybrid.native",
                bytes: source.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &crate::spine::DependencyInput::default(),
            crate::StageLimits::default(),
            crate::ReplayLimits::default(),
        ),
        &FixtureContext::new().exec(),
    )
    .unwrap();
    let raw: serde_json::Value = serde_json::from_slice(package.package().bytes()).unwrap();
    let resolved = resolved_package_value(package.package().bytes()).unwrap();
    let raw_nodes = raw["semantic_graph"]["nodes"].as_array().unwrap();
    let graph = fsl_package_base::wire_id::WireGraph::read_package_bytes_bounded(
        package.package().bytes(),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let positions: Vec<_> = raw_nodes
        .iter()
        .enumerate()
        .filter_map(|(position, node)| {
            (node["semantic_form"] == "temporal_clause"
                && node["occurrences"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|row| row["role"] == "claim"))
            .then_some(position)
        })
        .collect();
    assert_eq!(positions.len(), 2);
    assert_ne!(positions[0], positions[1]);
    assert_eq!(
        raw_nodes[positions[0]]["node_id"],
        raw_nodes[positions[1]]["node_id"]
    );
    let context = process_package_context();
    for position in positions.into_iter().rev() {
        let occurrence = raw_nodes[position]["occurrences"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["role"] == "claim")
            .unwrap();
        assert_eq!(occurrence["ordinal"], 0);
        let item = |node: serde_json::Value| {
            HybridProcessItem::new(
                RequestIndex::new(0),
                json!({"node": node, "occurrence": occurrence}),
                json!({"classification": "bounded", "bounds": []}),
                json!({"type": "set", "backends": ["hybrid-fixture"]}),
                SolverBudget::from_request(None, None).unwrap(),
            )
        };
        let request = HybridProcessRequest::compose(
            package.package().bytes(),
            &context,
            20_000,
            &[item(
                resolved["semantic_graph"]["nodes"][position]["node_id"].clone(),
            )],
            &process_stage(),
        )
        .unwrap();
        let admitted = HybridProcessRequest::read(request.bytes(), &context).unwrap();
        assert_eq!(
            graph.index_of(&admitted.items()[0].claim().node),
            Some(position as u64)
        );
        let mut ambiguous: serde_json::Value = serde_json::from_slice(request.bytes()).unwrap();
        ambiguous["request"]["items"][0]["claim"]["node"] = raw_nodes[position]["node_id"].clone();
        assert!(
            matches!(
                HybridProcessRequest::read(&serde_json::to_vec(&ambiguous).unwrap(), &context),
                Err(HybridProcessRequestRefusal::ClaimMismatch)
            ),
            "a raw slot identity cannot select either genuine clause without its holder"
        );
    }
}

/// The process request carries the same budget member and the exact
/// emitted v2 package bytes; reading it admits the package and binds the
/// item to the checked hybrid claim.
#[trace("TC-705", "FR-250-AC-3")]
#[test]
fn process_request_composes_and_reads_v2_package_bytes_with_hybrid_limits() {
    let (graph, _) = no_initial_state_fixture();
    let package = fsl_package::CheckedPackage::link(graph);
    let emission = fsl_package::emit(
        &package,
        &fsl_package::EmitRequest::new(fsl_package_base::EmitLimits::fixture()),
    )
    .expect("the package emits");
    let package_bytes = emission.package().bytes();
    let budget =
        SolverBudget::from_request(Some(&ratio(3, 2)), Some(1000)).expect("the budget is admitted");
    let item = process_item(package_bytes, budget);
    let context = process_package_context();
    let request =
        HybridProcessRequest::compose(package_bytes, &context, 20_000, &[item], &process_stage())
            .expect("the process request composes");
    let wire: serde_json::Value =
        serde_json::from_slice(request.bytes()).expect("the request is JSON");
    use base64::Engine as _;
    let carried_package = base64::engine::general_purpose::URL_SAFE_NO_PAD
        .decode(
            wire["request"]["package"]
                .as_str()
                .expect("package base64url"),
        )
        .expect("the package decodes");
    assert_eq!(carried_package, package_bytes);
    assert_eq!(
        wire["request"]["items"][0]["hybrid"]["limits"],
        json!({"max_solver_time": 2, "max_solver_steps": 1000})
    );
    let admitted = HybridProcessRequest::read(request.bytes(), &context)
        .expect("the process request reads against its package");
    assert_eq!(admitted.hybrids().claims.len(), 1);
    assert_eq!(admitted.items()[0].budget(), budget);

    let mut wrong_occurrence = wire.clone();
    wrong_occurrence["request"]["items"][0]["claim"]["occurrence"]["role"] = json!("trigger");
    let wrong_occurrence =
        serde_json::to_vec(&wrong_occurrence).expect("wrong occurrence serializes");
    assert!(matches!(
        HybridProcessRequest::read(&wrong_occurrence, &context),
        Err(HybridProcessRequestRefusal::ClaimMismatch)
    ));

    let mut malformed = wire.clone();
    malformed["request"]["items"][0]["hybrid"]["limits"]["max_solver_time"] = json!(1.5);
    let malformed = serde_json::to_vec(&malformed).expect("malformed request serializes");
    assert!(matches!(
        HybridProcessRequest::read(&malformed, &context),
        Err(HybridProcessRequestRefusal::Budget(
            BudgetRefusal::NotAWholeNumber("max_solver_time")
        ))
    ));
}

#[trace("TC-705", "FR-250-AC-3")]
#[test]
fn a_malformed_budget_is_refused_before_any_solver_consumes_it() {
    let refused = |hybrid: serde_json::Value| SolverBudget::read_hybrid(&hybrid);
    assert_eq!(
        refused(json!({"limits": {"max_solver_time": 1.5}})),
        Err(BudgetRefusal::NotAWholeNumber("max_solver_time"))
    );
    assert_eq!(
        refused(json!({"limits": {"max_solver_time": 0}})),
        Err(BudgetRefusal::NotPositive("max_solver_time"))
    );
    assert_eq!(
        refused(json!({"limits": {"max_solver_steps": 0}})),
        Err(BudgetRefusal::NotPositive("max_solver_steps"))
    );
    assert_eq!(
        refused(json!({"limits": {"max_solver_depth": 3}})),
        Err(BudgetRefusal::UnknownMember("max_solver_depth".to_owned()))
    );
    assert_eq!(
        refused(json!({})),
        Err(BudgetRefusal::EmptyOrMalformed("hybrid"))
    );
    assert_eq!(
        refused(json!({"limits": {}})),
        Err(BudgetRefusal::EmptyOrMalformed("hybrid.limits"))
    );
    let zero = fixture_rational(0_i64, 1);
    assert_eq!(
        SolverBudget::from_request(Some(&zero), None),
        Err(BudgetRefusal::NotPositive("max_solver_time"))
    );
    assert_eq!(
        SolverBudget::from_request(None, Some(0)),
        Err(BudgetRefusal::NotPositive("max_solver_steps"))
    );
}

#[trace("TC-705", "FR-250-AC-3")]
#[test]
fn requests_differing_only_in_max_solver_time_have_equal_key_bytes() {
    let key = |time: i64, steps: Option<u64>| {
        SolverBudget::from_request(Some(&ratio(time, 1)), steps)
            .expect("admitted")
            .key_bytes()
    };
    assert_eq!(key(1, Some(1000)), key(30, Some(1000)));
    assert_eq!(key(1, None), key(30, None));
    assert_ne!(key(1, Some(1000)), key(1, Some(2000)));
    assert!(!String::from_utf8(key(30, Some(1000)))
        .expect("utf-8")
        .contains("max_solver_time"));

    let timed = result(
        SolverMethod::DeltaComplete,
        SolverOutcome::Stopped(SolverStop::Time),
    );
    let mut record = TerminalRecord::from_value(
        RequestIndex::new(0),
        timed
            .terminal_value(&claim(), &HybridCheck::replay(&unreached_bounds().0))
            .expect("bounded solver settlement"),
    );
    let wire = serde_json::to_value(OutcomeItem::from_terminal(&mut record))
        .expect("the timed-out record serializes");
    assert_eq!(wire["cause"]["kind"], "timed-out");
    assert!(!wire.to_string().contains("max_solver_time"));
}

/// A provider's empty-initial result is inconclusive through both the
/// in-process result path and the process provider's plugin-result reader.
#[trace("TC-705", "FR-250-AC-5")]
#[test]
fn no_initial_state_is_inconclusive_for_in_process_and_plugin_results() {
    let (graph, claim) = no_initial_state_fixture();
    let fixture = SolverResult {
        method: SolverMethod::DeltaComplete,
        outcome: SolverOutcome::NoInitialState,
        coverage: SolverCoverage::Inductive,
    };
    let (replay, check) = unreached_bounds();
    let settlement = fixture
        .settle(
            &graph,
            &claim,
            HybridBounds {
                replay: &replay,
                check: &check,
            },
        )
        .expect("the no-initial-state result requires no replay");
    assert!(matches!(
        settlement.value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
    ));
    assert!(settlement.counterexample().is_none());
    let (observed, _, _) = settlement.into_observations();
    let mut record = TerminalRecord::from_value(RequestIndex::new(0), observed);
    let in_process = serde_json::to_value(OutcomeItem::from_terminal(&mut record))
        .expect("the in-process result serializes");
    assert_eq!(in_process["result"], "inconclusive");
    assert_eq!(in_process["cause"]["kind"], "no-initial-state");
    assert!(in_process.get("counterexamples").is_none());

    let package = fsl_package::CheckedPackage::link(graph);
    let emission = fsl_package::emit(
        &package,
        &fsl_package::EmitRequest::new(fsl_package_base::EmitLimits::fixture()),
    )
    .expect("the v2 provider package emits");
    let package_bytes = emission.package().bytes();
    let unset = SolverBudget::from_request(None, None).expect("unset budget is valid");
    let item = process_item(package_bytes, unset);
    let context = process_package_context();
    let request =
        HybridProcessRequest::compose(package_bytes, &context, 20_000, &[item], &process_stage())
            .expect("the process request composes");
    let admitted = HybridProcessRequest::read(request.bytes(), &context)
        .expect("the process request admits its v2 package");
    let request_wire: serde_json::Value =
        serde_json::from_slice(request.bytes()).expect("the process request is JSON");
    assert!(request_wire["request"]["items"][0].get("hybrid").is_none());
    assert_eq!(
        admitted.items()[0].budget().resolved(60, 1_000_000),
        (60, 1_000_000)
    );
    let mut process = admitted
        .read_no_initial_state_result::<std::convert::Infallible>(&json!({
            "request_index": 0,
            "backend": "hybrid-fixture",
            "kind": "temporal-satisfaction",
            "result": "inconclusive",
            "cause": {"type": "no-initial-state"},
        }))
        .expect("the process result reads against the admitted hybrid claim");
    assert!(matches!(
        admitted.read_no_initial_state_result::<std::convert::Infallible>(&json!({
            "request_index": 1,
            "backend": "hybrid-fixture",
            "kind": "temporal-satisfaction",
            "result": "inconclusive",
            "cause": {"type": "no-initial-state"},
        })),
        Err(HybridProcessRequestRefusal::ResultMismatch)
    ));
    let process = serde_json::to_value(OutcomeItem::from_terminal(&mut process))
        .expect("the process result serializes");
    assert_eq!(process["result"], "inconclusive");
    assert_eq!(process["cause"]["kind"], "no-initial-state");
    assert!(process.get("counterexamples").is_none());

    assert_eq!(admitted.hybrids().models.len(), 1);
    assert_eq!(admitted.hybrids().claims.len(), 1);
}

#[trace("TC-705")]
#[test]
fn budget_members_are_positive_counts_up_to_two_to_the_53_minus_one() {
    let max = (1_u64 << 53) - 1;
    let read = |value: serde_json::Value| {
        SolverBudget::read_hybrid(&json!({"limits": {"max_solver_steps": value}}))
    };
    let admitted = read(json!(max)).expect("admitted");
    assert_eq!(
        admitted.hybrid_member(),
        Some(json!({"limits": {"max_solver_steps": max}}))
    );
    assert_eq!(
        read(json!(max + 1)),
        Err(BudgetRefusal::OutOfDomain("max_solver_steps"))
    );
    assert_eq!(
        read(json!(-3)),
        Err(BudgetRefusal::NotPositive("max_solver_steps"))
    );
    assert_eq!(
        read(serde_json::from_str("100000000000000000000").expect("json")),
        Err(BudgetRefusal::OutOfDomain("max_solver_steps"))
    );
    for float in ["2.0", "1e2"] {
        assert_eq!(
            read(serde_json::from_str(float).expect("json")),
            Err(BudgetRefusal::NotAWholeNumber("max_solver_steps")),
            "{float}"
        );
    }
    assert_eq!(
        read(serde_json::from_str("1e20").expect("json")),
        Err(BudgetRefusal::OutOfDomain("max_solver_steps"))
    );
    assert_eq!(
        read(json!(1.5)),
        Err(BudgetRefusal::NotAWholeNumber("max_solver_steps"))
    );
    assert_eq!(SolverBudget::from_request(None, Some(max)), Ok(admitted));
    assert_eq!(
        SolverBudget::from_request(None, Some(max + 1)),
        Err(BudgetRefusal::OutOfDomain("max_solver_steps"))
    );
    let seconds = |n: u64| fixture_rational(n, 1);
    assert!(SolverBudget::from_request(Some(&seconds(max)), None).is_ok());
    assert_eq!(
        SolverBudget::from_request(Some(&seconds(max + 1)), None),
        Err(BudgetRefusal::OutOfDomain("max_solver_time"))
    );
    // 2^53 - 1 plus a fraction rounds up past the maximum.
    let fraction = fixture_rational(2 * max + 1, 2_i64);
    assert_eq!(
        SolverBudget::from_request(Some(&fraction), None),
        Err(BudgetRefusal::OutOfDomain("max_solver_time"))
    );
}
