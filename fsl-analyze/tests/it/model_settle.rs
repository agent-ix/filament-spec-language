// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-127 and FR-128 over the Counter subject (`crate::counter`): an EN-1
//! outcome settles as one terminal record, and a deadlock-freedom
//! counterexample settles `refuted` only after `replay_model_trace`
//! recompiles the unit, re-admits the subject from the byte provision and
//! reproduces it.
//!
//! Not covered: a counterexample of an authored clause (no recompiled
//! package holds a temporal clause node until FR-337, so its replay
//! refuses), the `ReplaySource::ModelTrace` arm (the envelope carries a witness source
//! the model-trace replay does not read). A `Holds` outcome's settlement
//! through the closure checker is `crate::closure_certificate`'s.

use crate::model_settle_support::{
    allocation_refusal, assert_allocation_outcome, case, counterexample, deadlock_freedom_clause,
    envelope_at, kernel_case, replay, request, trace_subject, Case,
};
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
use fsl_analyze::model_check::{
    check_model, FingerprintBits, FingerprintOptions, FingerprintSeed, ModelCheckRequest,
};
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::Setting;
use fsl_replay::{
    replay_model_trace, settle_model_check, CounterexampleKind, DisagreementCause, Execution,
    IncompleteCause, InconclusiveCause, ModelCheckItem, ModelCheckLimit, ModelCheckLimits,
    ModelCheckOutcome, ModelTraceObservation, ModelTraceRefusal, ModelTraceReplayResult,
    ModelTraceSettlement, ModelTraceValue, ReachedLimit, ReplayLimits, ReplayRefusal, ResultLabel,
    RunStats, SettlementBasis, TemporalCounterexample, TerminalValue, Truth, UndecidedCause,
    UndefinedLocus, EXPLICIT_STATE,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;

use crate::counter::{subject, CONTRACT};
use crate::route::TestRoot;

#[path = "model_settle/replay_contracts.rs"]
mod replay_contracts;

#[trace("FR-1051-AC-42", "FR-1051-AC-43", "FR-128-AC-1")]
#[test]
fn model_reconstruction_binds_subject_settings_and_native_identity_on_both_routes() {
    let case = case(CONTRACT, &[0]);
    let payload = counterexample(&case);
    let handoff =
        crate::model_settle_support::handoff_package(case.checked(), &case.documents.packages);
    let reader_bound = u64::try_from(handoff.bytes.len() / 2).expect("fixture bytes fit u64");
    assert!(reader_bound > 0);
    let bare = handoff.bare();
    let cancel = Cancel::new();
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut owner = crate::analyze_cli_support::output_admission_for_limits(&limits);
    let mut original = case.request();
    original.subject.limits.normalization.declaration_records = 1_000_000_007;
    original.subject.limits.observation.document_bytes = 8_000_011;
    let root = TestRoot::with_cancel(&cancel);
    let input_ctx = root.exec();
    let input = fsl_eval::simulation::model::PackageModelInput::of_bounded(
        &bare,
        &case.documents.packages,
        original.subject.limits.normalization,
        input_ctx.bounds(),
        input_ctx.builder(),
    )
    .unwrap();
    for packaged in [false, true] {
        for variant in [
            "genuine",
            "identity-conflict",
            "normalization-conflict",
            "observation-conflict",
            "identity-denial",
            "observation-denial",
            "envelope-byte-denial",
            "package-reader-denial",
        ] {
            let mut request = case.request();
            request.subject.limits = original.subject.limits;
            if packaged {
                request.subject.package = fsl_replay::SubjectPackage::Package(&input);
            }
            if variant == "observation-denial" {
                request.subject.limits.observation.document_bytes = 0;
            }
            let mut method = ModelCheckLimits::default();
            method.identity.input_bytes = if variant == "identity-denial" {
                0
            } else {
                1_000_003
            };
            let source = case.replay_data();
            let mut data = fsl_replay::TraceReplayData {
                route: if packaged {
                    fsl_replay::TraceReplayRoute::Package {
                        bytes: &handoff.bytes,
                        supply: handoff.supply(),
                    }
                } else {
                    source.route
                },
                ..source
            };
            match variant {
                "envelope-byte-denial" => data.limits.input_bytes = 0,
                "package-reader-denial" => data.limits.input_bytes = reader_bound,
                "identity-conflict" => {
                    data.stage_limits
                        .insert(Setting::IdentityInputBytes.name().to_owned(), 1_000_019);
                }
                "normalization-conflict" => {
                    data.stage_limits.insert(
                        Setting::ModelDeclarationRecords.name().to_owned(),
                        1_000_000_009,
                    );
                }
                "observation-conflict" => {
                    data.stage_limits
                        .insert(Setting::ObservationInputBytes.name().to_owned(), 8_000_013);
                }
                _ => {}
            }
            let result = data.model(
                fsl_replay::ModelTraceReplaySelection {
                    selected: &request,
                    identity: method.identity,
                    clocks: &fsl_replay::SettlementClockSelection::RetainedNative,
                    reading: None,
                },
                &payload,
                false,
                &mut owner,
                &mut TestRoot::with_cancel(&cancel).exec(),
            );
            match variant {
                "genuine" => assert!(matches!(result.unwrap().settlement(), ModelTraceObservation::Reproduced { value: ModelTraceValue::Truth(false), .. }), "package={packaged}"),
                "identity-conflict" | "normalization-conflict" | "observation-conflict" => assert!(matches!(result, Err(ReplayRefusal::Request(fsl_replay::ReplayRequestRefusal::AdmissionMismatch))), "{variant}, package={packaged}: {result:?}"),
                "identity-denial" => {
                    let error = result.expect_err("the original identity bound stops the independent replay");
                    assert_eq!(error.code(), Code::StageLimitExceeded, "package={packaged}: {error:?}");
                    let InconclusiveCause::ReplayRefusedAtLimit { limit, .. } = InconclusiveCause::from(&error) else { panic!("the native identity bound remains typed: {error:?}"); };
                    assert_eq!(limit.setting(), Setting::IdentityInputBytes);
                    assert_eq!(limit.configured_bound(), 0);
                    if packaged {
                        assert!(matches!(error, ReplayRefusal::ModelTrace(ref native) if matches!(native.as_ref(), ModelTraceRefusal::Encoding(_))), "byte-only replay reaches its native state-key bound, not a source compiler: {error:?}");
                    }
                }
                "package-reader-denial" => {
                    let error = result.expect_err("the original replay reader ceiling stops retention");
                    assert_eq!(error.code(), Code::StageLimitExceeded);
                    assert_eq!(error.cause(), Some("input-bytes-exceeded"), "package={packaged}: {error:?}");
                    assert!(matches!(error, ReplayRefusal::PackageWireRead(
                        filament_canonical::ReadError::Limit(native)
                    ) if native.kind == filament_canonical::LimitKind::InputBytes
                        && native.bound == reader_bound && native.required > reader_bound), "package={packaged}: {error:?}");
                }
                "envelope-byte-denial" => {
                    let error = result.expect_err("the earlier envelope limit wins before package reading");
                    assert!(matches!(error, ReplayRefusal::Request(
                        fsl_replay::ReplayRequestRefusal::BoundExceeded(native)
                    ) if native.bound == 0 && native.actual > 0), "package={packaged}: {error:?}");
                }
                _ => assert!(matches!(result, Err(ReplayRefusal::Admission(_))), "the original observation denial remains native, package={packaged}: {result:?}"),
            }
        }
    }
}

#[test]
#[trace("FR-1046-AC-7")]
fn a_model_replay_acquisition_allocation_keeps_the_actual_item_resource_evidence() {
    use fsl_analyze::analyze::{analyze_items, split_records, Engines};
    let case = case(&crate::derived_request_support::counter_body(""), &[0]);
    let mut item = case.model_item();
    assert!(
        matches!(&case.outcome, ModelCheckOutcome::Violated { counterexample, .. } if !counterexample.prefix.is_empty())
    );
    item.replay = Err(allocation_refusal(7331));
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = {
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![crate::derived_request_support::derived_deadlock(item)],
            &Cancel::new(),
            &TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let root = TestRoot::new();
    let (mut records, found) = split_records(records, case.checked(), &root.exec());
    assert!(found.is_empty());
    assert_allocation_outcome(&mut records, 7331, &mut output_admission);
}

/// Verifies part of FR-128-AC-2: FR-126-AC-3's deadlock counterexample, in
/// the derived item's envelope, reproduces, the item's value `false`;
/// truncated to end at value 2, where `inc` is enabled, it settles
/// `inconclusive` by `Verdicts`. Replaying one envelope twice gives equal
/// results (FR-128-AC-4's last clause).
#[trace("TC-523")]
#[test]
fn a_deadlock_counterexample_reproduces_and_a_truncated_one_disagrees() {
    let case = case(CONTRACT, &[0]);
    let payload = counterexample(&case);
    let replayed = replay(
        &case,
        payload.fixture_copy(),
        &filament_exact::Cancel::new(),
    )
    .expect("replays");
    assert!(matches!(
        replayed.settlement(),
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: None
        }
    ));
    let repeated = replay(
        &case,
        payload.fixture_copy(),
        &filament_exact::Cancel::new(),
    )
    .expect("replays");
    assert!(matches!(
        repeated.settlement(),
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: None
        }
    ));
    assert_eq!(repeated.hints(), replayed.hints());
    assert_eq!(repeated.terminals(), replayed.terminals());

    let mut truncated = payload;
    truncated.prefix.pop();
    let ModelTraceObservation::Inconclusive(cause) =
        replay(&case, truncated, &filament_exact::Cancel::new())
            .expect("replays")
            .into_observations()
            .0
    else {
        panic!("a truncated deadlock disagrees");
    };
    assert!(
        matches!(cause, DisagreementCause::Verdicts { .. }),
        "{cause:?}"
    );
    assert_eq!(
        cause.replayed().map(|verdict| verdict.category()),
        Some(Category::Success)
    );
}

fn refusal(
    result: Result<ModelTraceReplayResult, ReplayRefusal>,
) -> (ModelTraceRefusal, Code, &'static str) {
    match result {
        Err(ReplayRefusal::ModelTrace(refusal)) => {
            let code = refusal.code();
            let cause = refusal.cause();
            (*refusal, code, cause)
        }
        other => panic!("expected a model-trace refusal, got {other:?}"),
    }
}

/// Verifies the prefix refusals of FR-128-AC-3, not its lasso,
/// fairness-set, interval, stutter or `observed` refusals: a post-state
/// state key altered refuses
/// `stale_dependency`/`content-mismatch` naming the step and the state key; a
/// step appended past the terminal state is not enabled and refuses
/// `invalid_runtime_input`/`invalid-value` naming the step; an
/// `initial_state` of 1 over a one-snapshot subject refuses
/// `invalid-value`; and a source edit refuses by FR-098's stale-package rule
/// (FR-128-AC-4's second clause).
#[trace("TC-523")]
#[test]
fn a_counterexample_the_model_does_not_take_refuses_with_no_result() {
    let case = case(CONTRACT, &[0]);
    let payload = counterexample(&case);

    let mut altered = payload.fixture_copy();
    let system = fsl_eval::simulation::model::ModelSystem::new(
        case.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the model admits");
    let (bytes, _) = system
        .state_key(
            &system
                .initial_states(&TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &TestRoot::new().exec(),
        )
        .expect("encodes");
    let recorded = fsl_eval::simulation::StateKey::from_canonical_bytes(bytes);
    altered.prefix[1].post_state = recorded.clone();
    let (cause, code, tag) = refusal(replay(&case, altered, &filament_exact::Cancel::new()));
    assert_eq!(
        cause,
        ModelTraceRefusal::PostState {
            step: 1,
            recorded: recorded.clone(),
            reached: vec![payload.prefix[1].post_state.clone()]
        }
    );
    assert_eq!((code, tag), (Code::StaleDependency, "content-mismatch"));

    let mut extended = payload.fixture_copy();
    let last = extended.prefix[2]
        .copy_within(fixture_bounds(), fixture_storage())
        .expect("fixture step fits");
    extended.prefix.push(
        last.copy_within(fixture_bounds(), fixture_storage())
            .expect("fixture step fits"),
    );
    let (cause, code, tag) = refusal(replay(&case, extended, &filament_exact::Cancel::new()));
    assert_eq!(
        cause,
        ModelTraceRefusal::NotEnabled {
            step: 3,
            transition: Box::new(last.transition),
        }
    );
    assert_eq!((code, tag), (Code::InvalidRuntimeInput, "invalid-value"));

    let mut outside = payload.fixture_copy();
    outside.initial_state = 1;
    let (cause, code, _) = refusal(replay(&case, outside, &filament_exact::Cancel::new()));
    assert_eq!(
        cause,
        ModelTraceRefusal::InitialState { index: 1, count: 1 }
    );
    assert_eq!(code, Code::InvalidRuntimeInput);
}

/// FR-128 "resolve the clause by its `clause_node` and `occurrence_key`",
/// for the derived deadlock-freedom item: its payload reproduces only under
/// the item's own identity ([`deadlock_freedom_clause`]). The same deadlock payload under an authored clause's
/// identity, or under the item's node with another occurrence, refuses
/// `stale_dependency`/`content-mismatch` naming both identities; a `Formula`
/// payload under the item's identity refuses the same way; and a `Formula`
/// payload under an authored identity names a clause no recompiled package
/// holds (FR-337). Verifies FR-128-AC-4's `clause_node` clause for the
/// derived item only, not its lasso over ADR-018 §6's subject.
#[trace("TC-523")]
#[test]
fn a_counterexample_resolves_its_item_by_clause_node_and_occurrence_key() {
    let case = case(CONTRACT, &[0]);
    let payload = counterexample(&case);
    let (node, occurrence) = deadlock_freedom_clause();
    let replay_at = |payload: TemporalCounterexample, node, occurrence| {
        crate::model_intake_support::replay_model_trace(
            request(
                &case.checked,
                &[],
                &case.documents.document,
                case.documents.snapshot_bytes(),
                &case.unit,
            ),
            &trace_subject(&case),
            &envelope_at(payload, node, occurrence),
            None,
            ReplayLimits::default(),
            &filament_exact::Cancel::new(),
        )
    };
    assert!(matches!(
        replay_at(payload.fixture_copy(), node.clone(), occurrence.clone())
            .expect("replays")
            .into_observations()
            .0,
        ModelTraceObservation::Reproduced { .. }
    ));

    let authored = crate::fixture_ids::node_key([7]);
    let authored_key = OccurrenceKey::new(
        authored.clone(),
        fsl_replay_base::test_support::fixture_origin("temporal", 0),
    );
    let (cause, code, tag) = refusal(replay_at(
        payload.fixture_copy(),
        authored.clone(),
        authored_key.clone(),
    ));
    assert_eq!(
        cause,
        ModelTraceRefusal::UnknownTemporalClause {
            clause_node: authored.clone()
        }
    );
    assert_eq!((code, tag), (Code::StaleDependency, "content-mismatch"));

    let other_key = OccurrenceKey::new(
        node.clone(),
        fsl_replay_base::test_support::fixture_origin("deadlock-freedom", 1),
    );
    let (cause, _, _) = refusal(replay_at(payload.fixture_copy(), node.clone(), other_key));
    assert!(
        matches!(cause, ModelTraceRefusal::ItemIdentity { .. }),
        "{cause:?}"
    );

    let mut formula = payload;
    formula.kind = CounterexampleKind::Formula;
    let (cause, code, tag) = refusal(replay_at(formula.fixture_copy(), node.clone(), occurrence));
    assert!(
        matches!(cause, ModelTraceRefusal::UnknownTemporalClause { .. }),
        "{cause:?}"
    );
    assert_eq!((code, tag), (Code::StaleDependency, "content-mismatch"));
    let (cause, code, tag) = refusal(replay_at(formula, authored.clone(), authored_key));
    assert_eq!(
        cause,
        ModelTraceRefusal::UnknownTemporalClause {
            clause_node: authored
        }
    );
    assert_eq!((code, tag), (Code::StaleDependency, "content-mismatch"));
}

/// The Kernel-checked division the guard and terminal fixtures call.
const DIVIDE: &str = "function q using v(x: Integer): Integer pure { 6 mod x }\n";

const GUARDED: &str = "pre CanInc using v on M::Counter::inc { q(2 - self.value) >= 0 }\n\
                       post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n";

/// The deadlock-freedom item's analogue of FR-128-AC-5 (ADR-018 UE-6),
/// which is not that criterion (FR-128-AC-5 is tested in lasso_replay).
/// The
/// counterexample of an undefined precondition guard replays to
/// `reproduced-with-evaluated-witness` with the undefined value at position
/// 2; with `where` moved to position 1, with its locus naming another
/// clause, or truncated to end at value 1, it settles `inconclusive`.
#[trace("TC-539")]
#[test]
fn an_undefined_guard_counterexample_reproduces_only_where_it_is_undefined() {
    let case = kernel_case(GUARDED, DIVIDE, &[0]);
    let payload = counterexample(&case);
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &payload.kind else {
        panic!("an undefined guard: {payload:?}");
    };
    assert_eq!(evaluation.site.position, 2);
    assert_eq!(
        evaluation.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    let replayed = replay(
        &case,
        payload.fixture_copy(),
        &filament_exact::Cancel::new(),
    )
    .expect("replays");
    let ModelTraceObservation::Reproduced {
        value,
        trace_position,
    } = replayed.settlement()
    else {
        panic!("the original undefined guard reproduces");
    };
    assert_eq!(
        value,
        &ModelTraceValue::Undefined(
            evaluation
                .copy_within(fixture_bounds(), fixture_storage())
                .expect("fixture reading fits")
        )
    );
    assert_eq!(*trace_position, Some(2));
    let disagrees = |payload: TemporalCounterexample| {
        matches!(
            replay(&case, payload, &filament_exact::Cancel::new())
                .expect("replays")
                .settlement(),
            ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts { .. })
        )
    };
    let mut moved = payload.fixture_copy();
    let mut other = payload.fixture_copy();
    if let CounterexampleKind::UndefinedEvaluation(evaluation) = &mut moved.kind {
        evaluation.site.position = 1;
    }
    if let CounterexampleKind::UndefinedEvaluation(evaluation) = &mut other.kind {
        evaluation.site.locus = UndefinedLocus::Contract("Inc".to_owned());
    }
    let mut truncated = payload.fixture_copy();
    truncated.prefix.pop();
    assert!(disagrees(moved), "where at position 1");
    assert!(disagrees(other), "another locus");
    assert!(disagrees(truncated), "truncated to value 1");
}

fn settle(
    case: &Case,
    outcome: ModelCheckOutcome,
    output_admission: &mut OutputAdmission,
) -> fsl_replay::ModelCheckRecord {
    settle_model_check(
        outcome,
        fsl_replay::ModelSettlementRequest {
            certificate: &case.request(),
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Ok(case.replay_data()),
        },
        output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds")
}

/// FR-127's map for the outcomes that need no replay or certificate check:
/// `BoundReached{2}`
/// settles `inconclusive`, `unsettled`, execution `completed`, truth
/// `pending`, depth 2; `UndecidedSuccessor`, `NoInitialState` and `NoInstance` settle
/// `inconclusive` with their causes; `Stopped` at `max_states` 2 settles
/// `failed`, `resource-incomplete`, `unavailable`,
/// `Incomplete(LimitReached{MaxStates, 2})` naming `max_states`; a
/// cancelled run keeps its source. Every record states method
/// `explicit-state` and the three limits used.
#[trace("TC-522", "FR-127-AC-1")]
#[test]
fn each_outcome_settles_its_row_of_the_map() {
    let case = case(CONTRACT, &[0]);
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let mut settle = |outcome: ModelCheckOutcome| settle(&case, outcome, &mut output_admission);
    let stats = RunStats::default();
    let bound = settle(ModelCheckOutcome::BoundReached { depth: 2, stats });
    assert!(matches!(
        bound.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 2 })
    ));
    assert_eq!(
        (
            bound.label(),
            bound.basis(),
            bound.execution(),
            bound.truth(),
            bound.depth()
        ),
        (
            ResultLabel::Inconclusive,
            SettlementBasis::Unsettled,
            Execution::Completed,
            Truth::Pending,
            Some(2)
        )
    );
    assert_eq!(bound.value().category(), Category::Inconclusive);

    for (cause, expected) in [
        (
            UndecidedCause::UndecidedSuccessor,
            InconclusiveCause::UndecidedSuccessor,
        ),
        (
            UndecidedCause::NoInitialState,
            InconclusiveCause::NoInitialState,
        ),
        (UndecidedCause::NoInstance, InconclusiveCause::NoInstance),
    ] {
        let record = settle(ModelCheckOutcome::Undecided { cause, stats });
        assert!(matches!(
            (record.value().native_value(), expected),
            (
                TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor),
                InconclusiveCause::UndecidedSuccessor
            ) | (
                TerminalValue::Inconclusive(InconclusiveCause::NoInitialState),
                InconclusiveCause::NoInitialState
            ) | (
                TerminalValue::Inconclusive(InconclusiveCause::NoInstance),
                InconclusiveCause::NoInstance
            )
        ));
        assert_eq!(record.label(), ResultLabel::Inconclusive);
        assert_eq!(record.basis(), SettlementBasis::Unsettled);
    }

    let reached = ReachedLimit {
        limit: ModelCheckLimit::MaxStates,
        value: 2,
    };
    let stopped = settle(ModelCheckOutcome::Stopped {
        cause: IncompleteCause::ResourceExhausted,
        limit: Some(reached),
        stats,
    });
    let limit_reached = IncompleteCause::LimitReached {
        limit: ModelCheckLimit::MaxStates,
        value: 2,
        required: None,
    };
    assert!(matches!(
        stopped.value().incomplete_cause(),
        Some(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::MaxStates,
            value: 2,
            required: None
        })
    ));
    assert_eq!(limit_reached.as_str(), "limit-reached");
    assert_eq!(
        ModelCheckLimit::MaxStates.setting(),
        "model_check.max_states"
    );
    assert_eq!(
        (
            stopped.label(),
            stopped.basis(),
            stopped.execution(),
            stopped.truth()
        ),
        (
            ResultLabel::Failed,
            SettlementBasis::Unavailable,
            Execution::ResourceIncomplete,
            Truth::Unavailable
        )
    );
    assert_eq!(stopped.limit_reached(), Some(reached));
    assert_eq!(stopped.value().category(), Category::Incomplete);

    for source in [CancelCause::Requested, CancelCause::Deadline] {
        let cancelled = settle(ModelCheckOutcome::Stopped {
            cause: IncompleteCause::Cancelled { source },
            limit: None,
            stats,
        });
        assert!(
            matches!(cancelled.value().incomplete_cause(), Some(IncompleteCause::Cancelled { source: actual }) if *actual == source)
        );
        assert_eq!(cancelled.execution(), Execution::ResourceIncomplete);
        assert_eq!(cancelled.limit_reached(), None);
    }

    let used = [
        (ModelCheckLimit::MaxStates, 10_000_000),
        (ModelCheckLimit::MaxTransitions, 100_000_000),
        (ModelCheckLimit::MaxAutomatonStates, 1_048_576),
    ];
    for record in [bound, stopped] {
        assert_eq!(record.method(), EXPLICIT_STATE);
        assert_eq!(record.limits(), used);
    }
}

/// FR-127-AC-16: a stop by the candidate bound settles `failed`, `resource-incomplete`, `unavailable`,
/// `Incomplete(LimitReached{limit, value, setting})`, category incomplete,
/// for `max_candidates` 1. The setting is the FR-255 expansion name, never a
/// bare `max_candidates`, and the settings operation accepts it to raise that
/// bound (the settings table registers no `expansion.*` row yet).
#[trace("TC-522", "FR-127-AC-16")]
#[test]
fn a_candidate_stop_settles_naming_its_setting() {
    use fsl_replay::CallerLimits;

    let case = case(CONTRACT, &[0]);
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    for (limit, value, name, setting, operand) in [(
        ModelCheckLimit::MaxCandidates,
        1,
        "max_candidates",
        "expansion.max_candidates",
        "expansion.max_candidates=2",
    )] {
        let reached = ReachedLimit { limit, value };
        let record = settle(
            &case,
            ModelCheckOutcome::Stopped {
                cause: IncompleteCause::ResourceExhausted,
                limit: Some(reached),
                stats: RunStats::default(),
            },
            &mut output_admission,
        );
        assert!(
            matches!(record.value().incomplete_cause(), Some(IncompleteCause::LimitReached { limit: actual_limit, value: actual_value, required: None }) if *actual_limit == limit && *actual_value == value)
        );
        assert_eq!(
            (
                record.label(),
                record.basis(),
                record.execution(),
                record.truth()
            ),
            (
                ResultLabel::Failed,
                SettlementBasis::Unavailable,
                Execution::ResourceIncomplete,
                Truth::Unavailable
            )
        );
        assert_eq!(record.value().category(), Category::Incomplete);
        assert_eq!(record.limit_reached(), Some(reached));
        assert_eq!(limit.as_str(), name);
        assert_eq!(limit.setting(), setting);
        assert!(setting != "max_candidates");
        assert!(!setting.eq(name), "no bare counter name: {setting}");
        CallerLimits::from_operands([operand]).expect("the settings operation accepts the name");
    }
}

/// Verifies the settlement half of FR-127-AC-5, not its obligation-identity
/// clause (the record carries no obligation identity): FR-126-AC-3's
/// deadlock-freedom violation
/// settles `refuted`, `decisive-counterexample`, `Refuted`, violation, only
/// through its replay, and the record carries the counterexample with `kind:
/// Deadlock`.
#[trace("TC-522", "FR-127-AC-1", "FR-1051-AC-42")]
#[test]
fn a_deadlock_violation_settles_refuted_through_its_replay() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = case(CONTRACT, &[0]);
    let record = settle_model_check(
        check_model(case.model_item().request, &mut TestRoot::new().exec())
            .expect("the original case request runs"),
        fsl_replay::ModelSettlementRequest {
            certificate: &case.request(),
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Ok(case.replay_data()),
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    assert_eq!(
        record.counterexample().as_deref(),
        Some(&counterexample(&case)),
        "the independently reproduced native evidence is retained"
    );
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(
        (record.label(), record.basis(), record.truth()),
        (
            ResultLabel::Refuted,
            SettlementBasis::DecisiveCounterexample,
            Truth::Violated
        )
    );
    assert_eq!(record.value().category(), Category::Violation);
    assert_eq!(
        record
            .into_counterexample()
            .map(|counterexample| counterexample.kind),
        Some(CounterexampleKind::Deadlock)
    );
}

/// FR-127-AC-10, and FR-127-AC-3's replay rows over a deadlock: a replay
/// that disagrees by `Verdicts` settles `inconclusive`, cause
/// `ReplayParity`, spelled `replay-parity`; a replay refused for a
/// post-state key settles `inconclusive`, `ReplayRefused` with the
/// refusal's code; a replay reproduced against another package than the
/// run's settles `ReplayRefused(stale_dependency)`; a replay that faults
/// settles `failed`, category failed.
#[trace("TC-522", "FR-127-AC-10")]
#[test]
fn a_disagreeing_or_refused_replay_never_settles_refuted() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = case(CONTRACT, &[0]);
    let violated = |payload: TemporalCounterexample| ModelCheckOutcome::Violated {
        counterexample: Box::new(payload),
        stats: RunStats::default(),
    };
    let mut truncated = counterexample(&case);
    truncated.prefix.pop();
    let parity = settle_model_check(
        violated(truncated),
        fsl_replay::ModelSettlementRequest {
            certificate: &case.request(),
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Ok(case.replay_data()),
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    let TerminalValue::Inconclusive(cause) = parity.value().native_value() else {
        panic!("expected inconclusive: {parity:?}");
    };
    assert!(
        matches!(
            cause,
            InconclusiveCause::ReplayParity(DisagreementCause::Verdicts { .. })
        ),
        "{cause:?}"
    );
    assert_eq!(cause.as_str(), "replay-parity");
    assert_eq!(parity.label(), ResultLabel::Inconclusive);

    let mut altered = counterexample(&case);
    let system = fsl_eval::simulation::model::ModelSystem::new(
        case.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the model admits");
    let (bytes, _) = system
        .state_key(
            &system
                .initial_states(&TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &TestRoot::new().exec(),
        )
        .expect("encodes");
    altered.prefix[0].post_state = fsl_eval::simulation::StateKey::from_canonical_bytes(bytes);
    let refused = settle_model_check(
        violated(altered),
        fsl_replay::ModelSettlementRequest {
            certificate: &case.request(),
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Ok(case.replay_data()),
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        refused.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency))
    ));

    let failed = settle_model_check(
        violated(counterexample(&case)),
        fsl_replay::ModelSettlementRequest {
            certificate: &case.request(),
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Err(ReplayRefusal::Fault(InternalFault::new(
                "test",
                "replay-faults",
            ))),
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        failed.value().native_value(),
        TerminalValue::Failed
    ));
    assert_eq!(failed.label(), ResultLabel::Failed);
    assert_eq!(failed.value().category(), Category::InternalFailure);
}

const TERMINAL_WHEN: &str = "terminal Done using v on M when { q(3 - self.value) = 0 };\n";

fn with_terminal(terminal: &str) -> String {
    format!("{CONTRACT}{terminal}")
}

/// FR-128-AC-6 (deadlock-freedom half) and FR-411-AC-3: under `terminal when
/// q(3 - c.value) = 0` (`q` divides 6 by its argument), the prefix to value 3 with `kind:
/// UndefinedEvaluation{where: position 3, cause: division-by-zero}` at the
/// terminal reproduces with `trace_position` 3, and the same prefix with
/// `kind: Deadlock` settles the same witness value and the item `refuted`.
#[trace("TC-539", "FR-128-AC-6", "FR-411-AC-3")]
#[test]
fn an_undefined_terminal_predicate_reproduces_and_a_deadlock_kind_settles_the_same_value() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = kernel_case(&with_terminal(TERMINAL_WHEN), DIVIDE, &[0]);
    let payload = counterexample(&case);
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &payload.kind else {
        panic!("an undefined terminal predicate: {payload:?}");
    };
    assert_eq!(evaluation.site.position, 3);
    assert_eq!(
        evaluation.site.locus,
        UndefinedLocus::Terminal(fsl_eval::simulation::model::TerminalModel::new(
            "test/counter",
            "M"
        ))
    );
    let witness = ModelTraceValue::Undefined(
        evaluation
            .copy_within(fixture_bounds(), fixture_storage())
            .expect("fixture reading fits"),
    );
    let replayed = replay(
        &case,
        payload.fixture_copy(),
        &filament_exact::Cancel::new(),
    )
    .expect("replays");
    let ModelTraceObservation::Reproduced {
        value,
        trace_position,
    } = replayed.settlement()
    else {
        panic!("the original undefined terminal reproduces");
    };
    assert_eq!(value, &witness);
    assert_eq!(*trace_position, Some(3));

    let mut deadlock = payload;
    deadlock.kind = CounterexampleKind::Deadlock;
    let ModelTraceObservation::Reproduced { value, .. } = replay(
        &case,
        deadlock.fixture_copy(),
        &filament_exact::Cancel::new(),
    )
    .expect("replays")
    .into_observations()
    .0
    else {
        panic!("the deadlock kind reproduces");
    };
    assert_eq!(value, witness);
    let record = settle_model_check(
        ModelCheckOutcome::Violated {
            counterexample: Box::new(deadlock),
            stats: RunStats::default(),
        },
        fsl_replay::ModelSettlementRequest {
            certificate: &case.request(),
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Ok(case.replay_data()),
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Refuted
    ));
}

/// FR-227: a race counterexample names a protocol subject's memory model; the
/// replay over a model subject refuses it, `RaceOverModel`.
/// It asserts no acceptance criterion; it backs a refusal no AC names.
#[test]
fn a_race_counterexample_over_a_model_subject_refuses_the_replay() {
    let case = case(CONTRACT, &[0]);
    let mut payload = counterexample(&case);
    payload.kind = CounterexampleKind::Race(fsl_replay::Race {
        location: fsl_eval::simulation::Location::AnyField {
            field: crate::litmus::key("v"),
        },
        earlier: 1,
        later: 1,
    });
    let (node, occurrence) = crate::model_settle_support::deadlock_freedom_clause();
    let result = crate::model_intake_support::replay_model_trace(
        request(
            &case.checked,
            &[],
            &case.documents.document,
            case.documents.snapshot_bytes(),
            &case.unit,
        ),
        &trace_subject(&case),
        &envelope_at(payload, node, occurrence),
        None,
        ReplayLimits::default(),
        &filament_exact::Cancel::new(),
    );
    let (refused, _, _) = refusal(result);
    assert_eq!(refused, ModelTraceRefusal::RaceOverModel);
}

/// FR-951-AC-2 and AC-3 over the one-counter subject from 0: EN-1 refutes
/// `invariant AtMostTwo` with a finite prefix to `value = 3` (kind
/// `formula`, empty loop, no `over` binding, no fairness), which replays by
/// the invariant rule to `Truth(false)` at its last position. Truncated to
/// end at `value = 2` it settles `inconclusive` by `Verdicts`; with a loop,
/// or with `kind` `deadlock`, it refuses `invalid_runtime_input`/
/// `invalid-value` before any step replays.
#[trace("TC-2661", "FR-951-AC-2", "FR-951-AC-3")]
#[test]
fn an_invariant_counterexample_replays_by_the_invariant_rule() {
    let body = format!(
        "{CONTRACT}invariant AtMostTwo using v on M::Counter at current {{ self.value <= 2 }}\n"
    );
    let case = case(&body, &[0]);
    let clause = case
        .checked
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "AtMostTwo")
        .expect("the invariant is checked");
    let outcome = check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: subject(&case.checked, &case.documents, case.initial.clone(), &["c"]),
            item: ModelCheckItem::Invariant {
                clause: fsl_replay::InvariantClause::of(clause),
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("checked");
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    let payload = *counterexample;
    assert_eq!(payload.kind, CounterexampleKind::Formula);
    assert_eq!(payload.prefix.len(), 3, "0 -> 1 -> 2 -> 3");
    assert!(payload.lasso.is_none());
    assert!(payload.over_binding.is_none());
    assert!(payload.fairness.is_empty());
    let node = clause.identity();
    let occurrence = OccurrenceKey::new(node.clone(), clause.claim().clone());
    let run = |payload: TemporalCounterexample| {
        crate::model_intake_support::replay_model_trace(
            request(
                &case.checked,
                &[],
                &case.documents.document,
                case.documents.snapshot_bytes(),
                &case.unit,
            ),
            &trace_subject(&case),
            &envelope_at(payload, node.clone(), occurrence.clone()),
            None,
            ReplayLimits::default(),
            &filament_exact::Cancel::new(),
        )
    };
    let reproduced = run(payload.fixture_copy()).expect("the counterexample replays");
    assert!(matches!(
        reproduced.settlement(),
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: Some(3)
        }
    ));

    let mut truncated = payload.fixture_copy();
    truncated.prefix.pop();
    let settlement = run(truncated).expect("replays").into_observations().0;
    assert!(
        matches!(
            settlement,
            ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts { .. })
        ),
        "{settlement:?}"
    );

    // FR-128-AC-11: the invariant alphabet has no closure step either, so a
    // listed one refuses at its `/transition/type` ahead of the shape
    // refusal a looped payload would otherwise get.
    let mut closure = payload.fixture_copy();
    closure.lasso = Some(fsl_replay::Lasso {
        entry: 0,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    closure.closure_stutters = vec![fsl_replay::ClosureStutter {
        site: fsl_replay::StepSite::Loop(0),
        post_state: closure.prefix[0].post_state.clone(),
        delay: None,
    }];
    match run(closure) {
        Err(ReplayRefusal::ModelTrace(refusal)) => assert_eq!(
            *refusal,
            ModelTraceRefusal::ClosureStutter {
                pointer: "/loop/0/transition/type".to_owned(),
                rule: fsl_replay::ClosureRule::Alphabet,
            }
        ),
        other => panic!("expected the alphabet refusal, got {other:?}"),
    }

    let mut looped = payload.fixture_copy();
    looped.lasso = Some(fsl_replay::Lasso {
        entry: 0,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    let mut deadlock = payload;
    deadlock.kind = CounterexampleKind::Deadlock;
    for shaped in [looped, deadlock] {
        match run(shaped) {
            Err(ReplayRefusal::ModelTrace(refusal)) => {
                assert_eq!(*refusal, ModelTraceRefusal::InvariantShape);
                assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
                assert_eq!(refusal.cause(), "invalid-value");
            }
            other => panic!("expected an invalid-value refusal, got {other:?}"),
        }
    }
}

/// FR-126-AC-33/34 (TC-3245): the invariant EN-1 route spills its frontier
/// and seen set without changing the exact counterexample reconstructed from
/// parent links in fingerprint mode.
#[trace("FR-126-AC-33", "FR-126-AC-34", "TC-3245")]
#[test]
fn invariant_en1_spill_preserves_fingerprinted_violation_replay() {
    let body = format!(
        "{CONTRACT}invariant AtMostZero using v on M::Counter at current {{ self.value <= 0 }}\n"
    );
    let case = case(&body, &[0]);
    let clause = case
        .checked
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "AtMostZero")
        .expect("the invariant is checked");
    let seed = FingerprintSeed::from_hex(&"ac".repeat(32)).expect("valid fingerprint seed");
    let run = |fingerprint, spill_memory_ceiling_bytes| {
        let outcome = check_model(
            ModelCheckRequest {
                fingerprint,
                spill_memory_ceiling_bytes,
                workers: 1,
                temporal_clock_selections: &[],
                subject: subject(&case.checked, &case.documents, case.initial.clone(), &["c"]),
                item: ModelCheckItem::Invariant {
                    clause: fsl_replay::InvariantClause::of(clause),
                },
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the invariant is decided");
        let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("the invariant refutes: {outcome:?}");
        };
        *counterexample
    };

    let exact = run(None, None);
    let exact_spill = run(None, Some(1024));
    let fingerprint = Some(FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed,
    });
    let fingerprinted = run(fingerprint, None);
    let fingerprinted_spill = run(fingerprint, Some(1024));
    for replay in [exact_spill, fingerprinted, fingerprinted_spill] {
        assert_eq!(replay.kind, exact.kind);
        assert_eq!(replay.prefix, exact.prefix);
        assert_eq!(replay.over_binding, exact.over_binding);
    }
}

#[test]
#[trace("FR-255-AC-40")]
fn a_one_byte_retention_allowance_stops_before_the_first_stored_state() {
    use fsl_analyze::analyze::{analyze_items, split_records, Engines};
    let case = case(&crate::derived_request_support::counter_body(""), &[0]);
    let run = |bound: Option<u64>| {
        let mut item = case.model_item();
        if let Some(bound) = bound {
            assert!(item.engines.set(Setting::AnalysisRetainedBytes, bound));
        }
        let records = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &Engines::fsl().unwrap(),
                vec![crate::derived_request_support::derived_deadlock(item)],
                &Cancel::new(),
                &TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        };
        let root = TestRoot::new();
        let (mut records, found) = split_records(records, case.checked(), &root.exec());
        assert_eq!(records.len(), 1);
        (records.remove(0), found.len())
    };
    let (stopped, counterexamples) = run(Some(1));
    assert_eq!(counterexamples, 0);
    let printed = format!("{stopped:?}");
    assert!(
        printed.contains("AnalysisRetainedBytes") && printed.contains("value: 1"),
        "{printed}"
    );
    assert_eq!(printed, format!("{:?}", run(Some(1)).0));
    assert_eq!(
        ModelCheckLimit::AnalysisRetainedBytes.setting(),
        "analysis.retained_bytes"
    );
    assert_eq!(
        format!("{:?}", run(None)),
        format!("{:?}", run(Setting::AnalysisRetainedBytes.default_bound()))
    );
}

/// Automatic readmission forwards the live caller handle into its real replay;
/// cancellation at that boundary cannot publish the engine's candidate as refuted.
#[trace("FR-128-AC-20")]
#[test]
fn automatic_model_readmission_keeps_the_callers_original_cancellation() {
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let case = case(&crate::derived_request_support::counter_body(""), &[0]);
        let original = counterexample(&case);
        let fixture = if cause == CancelCause::Deadline {
            FixtureContext::new().with_deadline()
        } else {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            FixtureContext::new().with_cancel(cancel)
        };
        let record = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            settle_model_check(
                ModelCheckOutcome::Violated {
                    counterexample: Box::new(original),
                    stats: case.outcome.stats(),
                },
                fsl_replay::ModelSettlementRequest {
                    certificate: &case.request(),
                    limits: &ModelCheckLimits::default(),
                    clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                    reading: None,
                    replay: Ok(case.replay_data()),
                },
                &mut output_admission,
                &mut fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage()),
            )
            .expect("the declared analysis output allowance admits this request")
        };
        assert_eq!(fixture.bounds().cancel().cause(), Some(cause));
        assert!(
            matches!(record.value().incomplete_cause(), Some(IncompleteCause::Cancelled { source }) if *source == cause),
            "{cause:?}: {record:?}"
        );
        assert!(record.counterexample().is_none());
    }
}

/// FR-237-AC-15: the FR-364 document of a native undefined-guard refutation,
/// read as a wire and replayed over the checked item's own subject, settles as
/// the typed replay does; a post-state of one step replaced by another's is
/// refused at that step.
#[trace("FR-237-AC-15")]
#[test]
fn an_undefined_guard_wire_replays_over_the_native_subject() {
    let case = kernel_case(GUARDED, DIVIDE, &[0]);
    let payload = counterexample(&case);
    let (_, item) = crate::model_settle_support::deadlock_freedom_clause();
    let written = fsl_replay::temporal_wire(&payload, None, Some(&item)).expect("spelled");
    let operations = fsl_replay::OperationIdentities::from_identity_texts(
        payload
            .prefix
            .iter()
            .map(|step| step.transition.operation()),
    );
    let limits = fsl_replay::CallerLimits::default();
    let source = fsl_replay::CheckedItemSource {
        package: &case.checked,
        packages: &case.documents.packages,
        snapshots: &case.documents.snapshots,
        limits: &limits,
    };
    let read = fsl_replay::read_model_counterexample_wire(&written, &operations)
        .expect("the written document reads");
    assert!(read.undefined_claim().is_some());
    let native = fsl_replay::replay_model_wire(
        &source,
        &trace_subject(&case),
        &read,
        &item,
        &mut TestRoot::new().exec(),
    )
    .expect("the native subject replays the wire");
    let replayed = replay(&case, payload, &Cancel::new()).expect("replays");
    let (
        ModelTraceObservation::Reproduced {
            value: native_value,
            trace_position: native_position,
        },
        ModelTraceObservation::Reproduced {
            value: replayed_value,
            trace_position: replayed_position,
        },
    ) = (native.settlement(), replayed.settlement())
    else {
        panic!("both authentic undefined-guard replay routes must reproduce");
    };
    assert_eq!(native_value, replayed_value);
    assert_eq!(native_position, replayed_position);

    let mut tampered = written.clone();
    let first = tampered["prefix"][0]["post_state"].clone();
    tampered["prefix"][1]["post_state"] = first;
    let read = fsl_replay::read_model_counterexample_wire(&tampered, &operations)
        .expect("a well-shaped document reads");
    let refusal = fsl_replay::replay_model_wire(
        &source,
        &trace_subject(&case),
        &read,
        &item,
        &mut TestRoot::new().exec(),
    );
    let Err(refusal) = refusal else {
        panic!("expected the native-wire refusal");
    };
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(refusal.cause(), Some("invalid-value"));
    assert_eq!(refusal.pointer().as_deref(), Some("/prefix/1/post_state"));
    assert!(matches!(
        refusal,
        ReplayRefusal::ModelTrace(refusal)
            if matches!(&*refusal, ModelTraceRefusal::NativeWire { pointer } if pointer == "/prefix/1/post_state")
    ));
}

#[test]
#[trace("FR-255-AC-1", "FR-1051-AC-43")]
fn source_model_replay_retains_the_original_emission_output_denial() {
    let case = case(CONTRACT, &[0]);
    let payload = counterexample(&case);
    let mut certificate = case.request();
    certificate.subject.limits.emit = certificate.subject.limits.emit.with_output_bytes(10);
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output = crate::analyze_cli_support::output_admission_for_limits(&limits);
    let error = settle_model_check(
        ModelCheckOutcome::Violated {
            counterexample: Box::new(payload),
            stats: RunStats::default(),
        },
        fsl_replay::ModelSettlementRequest {
            certificate: &certificate,
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Ok(case.replay_data()),
        },
        &mut output,
        &mut TestRoot::new().exec(),
    )
    .expect_err("the original source emission denial stays typed");
    let Some(ReplayRefusal::Provision(original)) = error.replay_refusal() else {
        panic!("the native provision failure is preserved: {error:?}");
    };
    let fsl_package::ImportViewRefusal::RootEmission { refusal } = original.as_ref() else {
        panic!("the original root emission refused");
    };
    let limit = refusal.limit().expect("the emitter's actual output limit");
    assert_eq!(limit.setting(), Setting::EmitOutputBytes);
    assert_eq!(limit.configured_bound(), 10);
    assert_eq!(limit.actual(), 11);
}
