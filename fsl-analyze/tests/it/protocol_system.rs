// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-205, FR-206, FR-210, FR-211, FR-215 and FR-217 (TC-650, TC-651,
//! TC-655, TC-656, TC-660, TC-662): `ProtocolSystem<Sc>` over ADR-027 §7's
//! `Fill` and its variants, EN-1 over a protocol subject, and the replay and
//! settlement of its outcomes.

use crate::fill::CellStarts as _;
use crate::shared_world::ModelDocuments;
use std::borrow::Cow;
use std::collections::{BTreeSet, VecDeque};
use std::num::NonZeroUsize;

use filament_canonical::{Encode, Error, Sink, Writer};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::model_check::{check_protocol, ModelCheckRefusal, ProtocolCheckRequest};
use fsl_eval::model_subject::{CapacityBinding, ProtocolSubject};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelFinding, ModelSimState, ModelSystem, TerminalClass,
};
use fsl_eval::simulation::protocol::{
    capacity_value, explore_protocol, Access, BlockedThread, CapacityRefusal, Chosen,
    FootprintStep, GatedStep, MemoryBranch, MemoryModel, MemoryStep, ProtocolFairness,
    ProtocolRefusal, ProtocolState, ProtocolSystem, ProtocolThreadDisposition, ProtocolTransition,
    ReachRefusal, ReadChoice, RestKind, RestPoint, Sc, ScComponent, SendOutcome, SharedCell,
    StepKind, ThreadPath, UnboundCapacity, WaitCause, Written,
};
use fsl_eval::simulation::{
    ExplorationLimits, Footprint, Limit, Location, NotSimulated, Outcome, SubjectSystem,
    TransitionSystem,
};
use fsl_foundation::diagnostic::Code;
use fsl_package::{CheckedPackage, TemporalClockSelection};
use fsl_replay::{
    settle_protocol_check, CounterexampleKind, InconclusiveCause, ModelCheckItem, ModelCheckLimits,
    ModelCheckOutcome, ModelCheckRecord, ModelStep, ModelTraceObservation, ModelTraceRefusal,
    ModelTraceReplayResult, ModelTraceSubject, ProofBasis, ProtocolTraceSubject, ReplayLimits,
    ReplayRefusal, ResultLabel, TemporalCounterexample, TerminalValue, UndefinedLocus,
};
use fsl_replay_base::test_support::prelude::{FixtureCheckedCopy, FixtureContext};
use fsl_route::deadlock::ProtocolTemporalItem;
use fsl_route::request::ItemKind;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

use crate::derived_request_support::{derived_subjects, protocol_request};
use crate::fill::{
    attempt, compiled, contracts, document, fill_unit, instance, json_of, package, package_with,
    package_with_documents, package_without_protocol_profile_selection, projections, protocol,
    reachable, sc_system, subject, unit_text_with, universe, v, Reached, PACKAGE, PROTOCOL_PROFILE,
};
use crate::model_settle_support::{envelope_at, protocol_anchor, request};
pub(crate) use crate::protocol_role_support::touch;

mod global_settlement_contracts;
mod replay_boundary_cases;

/// The checked protocol `name` of `graph` with the facts the checker keeps
/// beside it.
fn protocol_of<'g>(
    graph: &'g fsl_semantics::check::SourceCheckedGraph,
    name: &str,
) -> (
    &'g filament_checked::model::protocol::CheckedProtocol,
    &'g fsl_semantics::source::ProtocolFacts,
) {
    graph
        .checked()
        .protocols()
        .iter()
        .zip(graph.protocol_facts())
        .find(|(protocol, _)| protocol.name() == name)
        .unwrap_or_else(|| panic!("the graph has a protocol named {name}"))
}

/// A replay that reads no atom: the deadlock-freedom item has none.

/// The root thread of instance 0.
fn root() -> ThreadPath {
    ThreadPath::root(0)
}

/// The branch thread `label` of `Main/Both`'s first instance.
fn branch(label: &str) -> ThreadPath {
    root().child("Main/Both", label, 0)
}

/// One case: the unit `body`, its documents, its initial snapshots, and its
/// checked package.
pub(crate) struct Case {
    body: String,
    documents: ModelDocuments,
    initial: Vec<DocumentRef>,
    pub(crate) checked: CheckedPackage,
    /// The subject's capacity binding (FSpec FR-785).
    capacities: Vec<CapacityBinding>,
}

impl Case {
    /// Original source transport for the independent protocol replay.
    pub(crate) fn replay_data(&self, protocol: &str) -> fsl_replay::TraceReplayData<'static> {
        let (node, occurrence) = protocol_anchor(&self.checked, protocol);
        crate::model_settle_support::source_trace_data(
            &self.checked,
            unit_text_with(PROTOCOL_PROFILE, &self.body).as_bytes(),
            node,
            occurrence,
            &[],
        )
    }
    /// This case with the capacity binding `capacities`.
    pub(crate) fn bound(mut self, capacities: &[(&str, u64)]) -> Self {
        self.capacities = capacities
            .iter()
            .map(|(name, value)| CapacityBinding {
                name: (*name).to_owned(),
                value: *value,
            })
            .collect();
        self
    }

    /// `body` from one initial snapshot per value of `c.v` in `values`.
    pub(crate) fn new(body: &str, values: &[i64]) -> Self {
        let mut documents = crate::fill::documents();
        let initial = values
            .iter()
            .enumerate()
            .map(|(index, value)| documents.start(&format!("s{index}"), &[("c", *value)]))
            .collect();
        Self {
            body: body.to_owned(),
            documents,
            initial,
            checked: package_with(PROTOCOL_PROFILE, body),
            capacities: Vec::new(),
        }
    }

    /// A Kernel remainder function called by the protocol's Linked clauses.
    pub(crate) fn with_kernel_remainder(body: &str, values: &[i64]) -> Self {
        let body = format!("function q using v(x: Integer): Integer pure {{ 6 mod x }}\n{body}");
        let mut documents = crate::fill::documents();
        let initial = values
            .iter()
            .enumerate()
            .map(|(index, value)| documents.start(&format!("s{index}"), &[("c", *value)]))
            .collect();
        let checked = crate::fill::package_with_mode(
            PROTOCOL_PROFILE,
            &body,
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        Self {
            body,
            documents,
            initial,
            checked,
            capacities: Vec::new(),
        }
    }

    /// Build a runtime-only protocol case without selecting its wire profile.
    pub(crate) fn new_without_protocol_profile_selection(body: &str, values: &[i64]) -> Self {
        let mut documents = crate::fill::documents();
        let initial = values
            .iter()
            .enumerate()
            .map(|(index, value)| documents.start(&format!("s{index}"), &[("c", *value)]))
            .collect();
        Self {
            body: body.to_owned(),
            documents,
            initial,
            checked: package_without_protocol_profile_selection(body),
            capacities: Vec::new(),
        }
    }

    /// The protocol subject of `protocol` with `k` bound to `c`.
    pub(crate) fn subject(&self, protocol: &str) -> ProtocolSubject<'_> {
        let mut subject = subject(
            &self.checked,
            &self.documents,
            self.initial.clone(),
            protocol,
            "c",
        );
        subject.capacities.clone_from(&self.capacities);
        subject
    }

    /// EN-1's deadlock-freedom outcome over `protocol`.
    pub(crate) fn deadlock(&self, protocol: &str) -> ModelCheckOutcome<ProtocolTransition> {
        self.deadlock_with_workers(protocol, 1)
    }

    /// EN-1's deadlock-freedom outcome over `protocol` with the requested
    /// worker count.
    pub(crate) fn deadlock_with_workers(
        &self,
        protocol: &str,
        workers: usize,
    ) -> ModelCheckOutcome<ProtocolTransition> {
        check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers,
                temporal_clock_selections: &[],
                subject: self.subject(protocol),
                item: ModelCheckItem::DeadlockFreedom,
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the protocol subject checks")
    }

    /// FR-217's replay of `payload` against this case's unit and documents.
    pub(crate) fn replay(
        &self,
        protocol: &str,
        payload: TemporalCounterexample<ProtocolTransition>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        self.replay_with_clock_selections(protocol, payload, &[])
    }

    /// Replays a counterexample whose protocol uses an explicit clock.
    pub(crate) fn replay_with_clock_selections(
        &self,
        protocol: &str,
        payload: TemporalCounterexample<ProtocolTransition>,
        selections: &[TemporalClockSelection],
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let (_, occurrence) = protocol_anchor(&self.checked, protocol);
        self.replay_at_occurrence(protocol, payload, selections, occurrence)
    }

    /// Replays a counterexample under the derived item's own occurrence,
    /// such as a repeat's loop-proof anchor.
    pub(crate) fn replay_at_occurrence(
        &self,
        protocol: &str,
        payload: TemporalCounterexample<ProtocolTransition>,
        selections: &[TemporalClockSelection],
        occurrence: OccurrenceKey,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let unit = unit_text_with(PROTOCOL_PROFILE, &self.body).into_bytes();
        let (node, _) = protocol_anchor(&self.checked, protocol);
        crate::model_intake_support::replay_protocol_trace_with_temporal_selections(
            request(
                &self.checked,
                selections,
                &document(),
                self.documents.snapshots.iter(),
                &unit,
            ),
            &ProtocolTraceSubject {
                model: ModelTraceSubject {
                    timed: None,
                    initial: self.initial.clone(),
                    universes: universe(&["c"]),
                    expansion: ExpansionLimits {
                        max_candidates: 1_000_000,
                    },
                    stutter_closure: false,
                },
                protocol: protocol.to_owned(),
                over: instance("c"),
                roles: self.subject(protocol).roles,
                capacities: self.capacities.clone(),
                memory: self.subject(protocol).memory,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
            },
            &envelope_at(payload, node, occurrence),
            None,
            selections,
            ReplayLimits::default(),
        )
    }

    /// FR-127's record of `outcome` over `protocol`, its counterexample
    /// replayed by FR-217.
    pub(crate) fn settle(
        &self,
        protocol: &str,
        outcome: ModelCheckOutcome<ProtocolTransition>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> ModelCheckRecord<ProtocolTransition> {
        settle_protocol_check(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: &fsl_analyze::model_check::protocol_certificate_request(
                    self.subject(protocol),
                    &crate::route::TestRoot::new().exec(),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("certificate request stays within route bounds")
                .expect("the protocol item names its package"),
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                replay: Ok(self.replay_data(protocol)),
            },
            output_owner,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds")
    }
}

fn assert_source_provision_refusal(
    refusal: fsl_package::ImportViewRefusal,
    expected_variant: &'static str,
) {
    use fsl_foundation::budget::OutputAdmission;
    use fsl_replay::{Operation, OutcomeDocument, OutcomeItem, OutcomeStage, RequestIndex};
    let expected = br#"{"artifacts":[],"category":"internal-failure","diagnostics":[],"format":"filament-outcome/1","items":[{"accounting":{"request_index":0,"settled_by":"result"},"category":"internal-failure","cause":null,"record":{"settled_by":"result"},"request_index":0,"result":"failed"}],"last_stage":"S6c","operation":"analyze","result":null}"#;

    let body = fill_unit("self.v <= 1", "")
        + &crate::protocol_counted_steps::claim("eventually[0,2] holds(k.v >= 2)");
    let case = crate::protocol_counted_steps::Case::new(&body);
    let letters = crate::protocol_counted_steps::CellV(|value| value >= 2);
    let outcome = case.check("Fill", &letters);
    assert!(
        matches!(&outcome, ModelCheckOutcome::Holds { .. }),
        "the fixture's clause is a protocol Holds proof: {outcome:?}"
    );
    let mut certificate = fsl_analyze::model_check::protocol_certificate_request(
        case.subject("Fill"),
        &crate::route::TestRoot::new().exec(),
        &case.temporal_clock_selections,
        ModelCheckItem::Clause {
            clause: case.clause(),
            letters: &letters,
        },
        None,
        None,
        None,
        None,
    )
    .expect("certificate request stays within route bounds")
    .expect("the protocol item names its package");
    certificate.package_provision = Err(refusal);
    match certificate.package_provision.as_ref() {
        Err(fsl_package::ImportViewRefusal::RootEmission { refusal }) => {
            assert_eq!(expected_variant, "root-emission");
            assert!(matches!(
                refusal.as_ref(),
                fsl_package_base::EmitRefusal::NothingToEmit { .. }
            ));
        }
        Err(fsl_package::ImportViewRefusal::Emission { package, refusal }) => {
            assert_eq!(expected_variant, "dependency-emission");
            assert_eq!(package.as_str(), "Dependency");
            assert!(refusal.is_none());
        }
        Err(fsl_package::ImportViewRefusal::UnheldDependency { identity }) => {
            assert_eq!(expected_variant, "unheld-dependency");
            assert_eq!(identity.as_str(), "Missing");
        }
        _ => panic!("expected a retained typed provision refusal"),
    }

    let limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner: OutputAdmission =
        crate::analyze_cli_support::output_admission_for_limits(&limits);
    let record = settle_protocol_check(
        outcome,
        fsl_replay::ProtocolSettlementRequest {
            limits: &ModelCheckLimits::default(),
            certificate: &certificate,
            clocks: fsl_replay::SettlementClockSelection::Configured(
                case.temporal_clock_selections.clone(),
            ),
            replay: Err(ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        },
        &mut output_owner,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the missing-provision refusal settles");
    assert!(matches!(record.value(), TerminalValue::Failed));
    let mut terminal = fsl_replay::model_terminal(
        record,
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-1"),
    )
    .expect("failed records encode");
    let item = OutcomeItem::from_terminal(&mut terminal);
    let document =
        OutcomeDocument::settled(Operation::Analyze, Some(OutcomeStage::S6c), vec![item]);
    assert_eq!(
        document.category(),
        filament_semantic_value::catalog::Category::InternalFailure
    );
    assert_eq!(document.last_stage(), Some(OutcomeStage::S6c));
    assert_eq!(
        fsl_command::outcome_format::outcome_document_bytes(&document).expect("canonical outcome"),
        expected
    );
}

/// A root emission refusal stays at the old missing-provision boundary.
#[trace("TC-650", "FR-226-AC-13", "FR-1051-AC-4")]
#[test]
fn root_emission_refusal_preserves_s6c_document_bytes() {
    assert_source_provision_refusal(
        fsl_package::ImportViewRefusal::RootEmission {
            refusal: Box::new(fsl_package_base::EmitRefusal::NothingToEmit {
                omitted: Vec::new(),
            }),
        },
        "root-emission",
    );
}

/// A dependency emission refusal stays at the old missing-provision boundary.
#[trace("TC-650", "FR-226-AC-13", "FR-1051-AC-4")]
#[test]
fn dependency_emission_refusal_preserves_s6c_document_bytes() {
    assert_source_provision_refusal(
        fsl_package::ImportViewRefusal::Emission {
            package: fsl_semantics::library::LibraryName::new("Dependency")
                .expect("valid library name"),
            refusal: None,
        },
        "dependency-emission",
    );
}

/// An unheld dependency refusal stays at the old missing-provision boundary.
#[trace("TC-650", "FR-226-AC-13", "FR-1051-AC-4")]
#[test]
fn unheld_dependency_refusal_preserves_s6c_document_bytes() {
    assert_source_provision_refusal(
        fsl_package::ImportViewRefusal::UnheldDependency {
            identity: fsl_semantics::library::LibraryName::new("Missing")
                .expect("valid library name"),
        },
        "unheld-dependency",
    );
}

/// A typed provision refusal is carried on a non-Clause item but not
/// consulted, preserving main's Proved outcome bytes.
#[trace("TC-656", "FR-211-AC-2")]
#[test]
fn non_clause_provision_errors_preserve_main_baseline() {
    use fsl_foundation::budget::OutputAdmission;
    use fsl_replay::{
        Operation, OutcomeDocument, OutcomeItem, OutcomeStage, RequestIndex, ResultLabel,
    };
    const PROVED_BYTES: &[u8] = br#"{"artifacts":[],"category":"success","diagnostics":[],"format":"filament-outcome/1","items":[{"accounting":{"request_index":0,"settled_by":"result"},"basis":{"type":"exhaustive"},"category":"success","cause":null,"certification":"certified","record":{"settled_by":"result"},"request_index":0,"result":"proved"}],"last_stage":"S6c","operation":"analyze","result":null}"#;

    let body = fill_unit("self.v = 0", "terminal when { k.v = 1 };");
    let case = Case::new(&body, &[0]);
    let make_request = || {
        fsl_analyze::model_check::protocol_certificate_request(
            case.subject("Fill"),
            &crate::route::TestRoot::new().exec(),
            &[],
            ModelCheckItem::DeadlockFreedom,
            None,
            None,
            None,
            None,
        )
        .expect("certificate request stays within route bounds")
        .expect("the protocol item names its package")
    };
    let settle = |outcome, request: &fsl_replay::ProtocolCertificateRequest<'_>| {
        let limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_owner: OutputAdmission =
            crate::analyze_cli_support::output_admission_for_limits(&limits);
        let record = settle_protocol_check(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: request,
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                replay: Err(ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "test",
                        "proof-replay-not-demanded",
                    ),
                )),
            },
            &mut output_owner,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds");
        let label = record.label();
        let mut terminal = fsl_replay::model_terminal(
            record,
            RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-1"),
        )
        .expect("the record encodes");
        let item = OutcomeItem::from_terminal(&mut terminal);
        let document =
            OutcomeDocument::settled(Operation::Analyze, Some(OutcomeStage::S6c), vec![item]);
        let bytes = fsl_command::outcome_format::outcome_document_bytes(&document)
            .expect("canonical outcome");
        (label, document.category(), document.last_stage(), bytes)
    };

    let baseline_outcome = case.deadlock("Fill");
    assert!(matches!(&baseline_outcome, ModelCheckOutcome::Holds { .. }));
    let mut baseline_request = make_request();
    baseline_request.package_provision = Ok(None);
    let baseline = settle(baseline_outcome, &baseline_request);
    assert_eq!(baseline.0, ResultLabel::Proved);
    assert_eq!(
        baseline.1,
        filament_semantic_value::catalog::Category::Success
    );
    assert_eq!(baseline.2, Some(OutcomeStage::S6c));
    assert_eq!(baseline.3, PROVED_BYTES);

    let refusals = [
        fsl_package::ImportViewRefusal::RootEmission {
            refusal: Box::new(fsl_package_base::EmitRefusal::NothingToEmit {
                omitted: Vec::new(),
            }),
        },
        fsl_package::ImportViewRefusal::Emission {
            package: fsl_semantics::library::LibraryName::new("Dependency")
                .expect("valid library name"),
            refusal: None,
        },
        fsl_package::ImportViewRefusal::UnheldDependency {
            identity: fsl_semantics::library::LibraryName::new("Missing")
                .expect("valid library name"),
        },
    ];

    for refusal in refusals {
        let outcome = case.deadlock("Fill");
        assert!(matches!(&outcome, ModelCheckOutcome::Holds { .. }));
        let mut request = make_request();
        request.package_provision = Err(refusal);
        let actual = settle(outcome, &request);
        assert_eq!(actual.0, ResultLabel::Proved);
        assert_eq!(
            actual.1,
            filament_semantic_value::catalog::Category::Success
        );
        assert_eq!(actual.2, Some(OutcomeStage::S6c));
        assert_eq!(actual.3, PROVED_BYTES);
    }
}

/// The counterexample of a `Violated` outcome.
pub(crate) fn violated(
    outcome: &ModelCheckOutcome<ProtocolTransition>,
) -> TemporalCounterexample<ProtocolTransition> {
    match outcome {
        ModelCheckOutcome::Violated { counterexample, .. } => {
            counterexample.as_ref().fixture_copy()
        }
        other => panic!("expected a violation, got {other:?}"),
    }
}

fn assert_protocol_outcome_fields(
    actual: &ModelCheckOutcome<ProtocolTransition>,
    expected: &ModelCheckOutcome<ProtocolTransition>,
) {
    match (actual, expected) {
        (
            ModelCheckOutcome::Violated {
                counterexample: actual,
                stats: actual_stats,
            },
            ModelCheckOutcome::Violated {
                counterexample: expected,
                stats: expected_stats,
            },
        ) => {
            assert_eq!(actual_stats, expected_stats);
            assert_eq!(actual.initial_state, expected.initial_state);
            assert_eq!(actual.prefix, expected.prefix);
            assert_eq!(actual.over_binding, expected.over_binding);
            assert_eq!(actual.fairness, expected.fairness);
            assert_eq!(actual.kind, expected.kind);
            assert_eq!(actual.lasso, expected.lasso);
            assert_eq!(actual.blocked, expected.blocked);
            assert_eq!(actual.refinement, expected.refinement);
            assert_eq!(actual.final_delay, expected.final_delay);
            assert_eq!(actual.closure_stutters, expected.closure_stutters);
        }
        (actual, expected) => {
            panic!("both fixture outcomes must be violations: {actual:?}, {expected:?}")
        }
    }
}

/// Each step's kind and node, in order.
fn steps(prefix: &[ModelStep<ProtocolTransition>]) -> Vec<(StepKind, String)> {
    prefix
        .iter()
        .map(|step| {
            (
                step.transition.kind(),
                step.transition.node().unwrap_or_default().to_owned(),
            )
        })
        .collect()
}

/// The kind, node and target of each of `reached[at]`'s steps.
fn shape(reached: &[Reached], at: usize) -> Vec<(StepKind, String, usize)> {
    reached[at]
        .steps
        .iter()
        .map(|(transition, next)| {
            (
                transition.kind(),
                transition.node().unwrap_or_default().to_owned(),
                *next,
            )
        })
        .collect()
}

/// ADR-027 §7's deadlock's blocked threads (FR-211-AC-2), in ascending JCS
/// bytes of their paths: the root at `join Both` waiting for `right`, and
/// `right` at `B` with `TwoPre` false.
fn fill_blocked() -> Vec<BlockedThread> {
    vec![
        BlockedThread {
            path: root(),
            rest_point: RestPoint {
                kind: RestKind::Join,
                node: Some("Main/Both".to_owned()),
            },
            cause: WaitCause::JoinWaiting {
                threads: vec![branch("right")],
            },
        },
        BlockedThread {
            path: branch("right"),
            rest_point: RestPoint {
                kind: RestKind::Node,
                node: Some("Main/Both/right/B".to_owned()),
            },
            cause: WaitCause::Precondition {
                clause: "TwoPre".to_owned(),
            },
        },
    ]
}

/// FR-101's exploration of `system`: its state and transition counts.
fn explored(system: &ProtocolSystem<'_, Sc>) -> (usize, usize) {
    let exploration = explore_protocol(
        system,
        1 << 20,
        ExplorationLimits::default(),
        || false,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("explores");
    let Outcome::Exhaustive(stats) = exploration.outcome else {
        panic!("{:?}", exploration.outcome);
    };
    (stats.states, stats.transitions)
}

/// FR-206-AC-1 (TC-651): over `Fill` with `TwoPre: self.v = 0` the reachable
/// states are exactly ADR-027 §7's s0 to s6 with its table's steps: seven
/// states and six transitions, and no thread rests inside a `sequence`.
#[trace("TC-651", "FR-206-AC-1")]
#[test]
fn fill_reaches_exactly_the_seven_states_of_its_table() {
    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let subject = case.subject("Fill");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert_eq!(reached.len(), 7);
    let step = |kind, node: &str, to| (kind, node.to_owned(), to);
    let (a, b) = ("Main/Both/left/A", "Main/Both/right/B");
    assert_eq!(
        shape(&reached, 0),
        vec![step(StepKind::Fork, "Main/Both", 1)]
    );
    assert_eq!(
        shape(&reached, 1),
        vec![step(StepKind::Attempt, a, 2), step(StepKind::Attempt, b, 3)]
    );
    assert_eq!(shape(&reached, 2), Vec::new());
    assert_eq!(shape(&reached, 3), vec![step(StepKind::Attempt, a, 4)]);
    assert_eq!(
        shape(&reached, 4),
        vec![step(StepKind::Join, "Main/Both", 5)]
    );
    assert_eq!(shape(&reached, 5), vec![step(StepKind::Finish, "Done", 6)]);
    assert_eq!(shape(&reached, 6), Vec::new());
    let values: Vec<i64> = reached
        .iter()
        .map(|state| v(state.state.model(), "c"))
        .collect();
    assert_eq!(values, [0, 0, 1, 2, 3, 3, 3]);
    let rests: BTreeSet<Option<String>> = reached
        .iter()
        .flat_map(|state| system.threads(&state.state).expect("threads"))
        .map(|thread| thread.rest_point.node)
        .collect();
    let allowed: BTreeSet<Option<String>> =
        [None, Some("Main/Both"), Some(a), Some(b), Some("Done")]
            .into_iter()
            .map(|node| node.map(str::to_owned))
            .collect();
    assert_eq!(rests, allowed);
    assert_eq!(explored(&system), (7, 6));
}

/// FR-215-AC-1 (TC-660): FR-101's engine reaches seven states and six
/// transitions; at s1 `successors` gives `attempt(A)` then `attempt(B)`, in
/// ascending JCS bytes of their identities, each of which serializes with
/// `"type":"protocol-transition"`, its step kind, thread path, node,
/// operation and argument vector.
#[trace("TC-660", "FR-215-AC-1")]
#[test]
fn an_attempt_identity_serializes_its_step_thread_node_operation_and_arguments() {
    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let subject = case.subject("Fill");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let expansion = system
        .successors(&reached[1].state, &mut crate::route::TestRoot::new().exec())
        .expect("s1 expands");
    let identities: Vec<Vec<u8>> = expansion
        .successors
        .iter()
        .map(|(transition, _)| system.transition_key(transition).expect("an identity"))
        .collect();
    assert_eq!(identities.len(), 2);
    assert!(identities[0] < identities[1]);
    let first = json_of(&identities[0]);
    assert_eq!(first["type"], "protocol-transition");
    assert_eq!(first["step"], "attempt");
    assert_eq!(first["node"], "Main/Both/left/A");
    assert_eq!(
        first["thread"],
        json!({"instance": "0", "type": "thread-path",
            "steps": [{"node": "Main/Both", "branch": "left", "ordinal": "0"}]})
    );
    assert!(first["operation"]
        .as_str()
        .is_some_and(|operation| operation.contains("ix://test/fill/Cell/inc")));
    assert_eq!(first["arguments"], json!([]));
    assert_eq!(json_of(&identities[1])["node"], "Main/Both/right/B");
    assert_eq!(explored(&system), (7, 6));
}

/// The `control` entries of `state`'s key, asserting they are sorted by
/// their keys' JCS bytes.
fn control(system: &ProtocolSystem<'_, Sc>, state: &ProtocolState<Sc>) -> Vec<Json> {
    let (bytes, _) = system
        .state_key(state, &crate::route::TestRoot::new().exec())
        .expect("a key");
    let entries = json_of(&bytes)["control"]["entries"]
        .as_array()
        .expect("entries")
        .clone();
    let keys: Vec<String> = entries
        .iter()
        .map(|entry| serde_json::to_string(&entry["key"]).expect("a key"))
        .collect();
    let mut sorted = keys.clone();
    sorted.sort();
    assert_eq!(keys, sorted, "control is sorted by JCS bytes");
    entries
}

/// The `thread-state` of `path` among `entries`.
fn thread_state(entries: &[Json], path: &ThreadPath) -> Json {
    let steps: Vec<Json> = path
        .steps
        .iter()
        .map(|step| {
            json!({"node": step.node(), "branch": step.branch(),
                "ordinal": step.ordinal().to_string()})
        })
        .collect();
    let wanted = json!({"instance": "0", "steps": steps, "type": "thread-path"});
    entries
        .iter()
        .find(|entry| entry["key"] == wanted)
        .map(|entry| entry["value"].clone())
        .unwrap_or_else(|| panic!("{path:?} is in control"))
}

/// The steps a behaviour has taken, each as its kind and node.
type Taken = Vec<(StepKind, String)>;

/// Walk every behaviour from `at`, asserting that each state's binder
/// environments hold exactly what `expected` gives for the steps taken to
/// reach it: each entry as its binder node's last segment and the thread
/// whose environment holds it.
fn environments_follow(
    system: &ProtocolSystem<'_, Sc>,
    reached: &[Reached],
    at: usize,
    taken: &mut Taken,
    expected: &dyn Fn(&Taken) -> BTreeSet<(String, ThreadPath)>,
) {
    let held: BTreeSet<(String, ThreadPath)> = system
        .binders(&reached[at].state)
        .expect("binders")
        .into_iter()
        .map(|(node, thread)| {
            let last = node.rsplit('/').next().unwrap_or_default().to_owned();
            (last, thread)
        })
        .collect();
    assert_eq!(held, expected(taken), "after {taken:?}");
    for (transition, next) in &reached[at].steps {
        taken.push((
            transition.kind(),
            transition.node().unwrap_or_default().to_owned(),
        ));
        environments_follow(system, reached, *next, taken, expected);
        taken.pop();
    }
}

/// Whether `taken` holds a step of `kind` at a node whose last segment is
/// `node`.
fn took(taken: &Taken, kind: StepKind, node: &str) -> bool {
    taken
        .iter()
        .any(|(step, at)| *step == kind && at.rsplit('/').next() == Some(node))
}

/// FR-205-AC-2/9 (TC-650): `Fill`'s initial key holds the root at `fork
/// Both`, empty `observations`, `queues` and `bounds`, and `roles` binding
/// `w`; after `fork(Both)` its `control` holds the root at `join Both` and
/// both branches at their attempts, running; its maps are sorted and it
/// serializes twice equal. No state of `Fill` holds a binder. In a variant
/// whose node after the join reads `a`, `a` is held from `attempt(A)` to
/// that node's step, under `left` until the join and under the root after
/// it, and in no state after the node's step; so it is when `left` takes a
/// second attempt after `A`; and a binder of a branch of an all-joined
/// `parallel` inside `left` is held by that branch through its join, by
/// `left` through `Both`'s join, and by the root until its reader steps.
#[trace("TC-650", "FR-205-AC-2", "FR-205-AC-9")]
#[test]
fn a_binder_is_held_by_each_environment_that_reaches_its_reader() {
    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let subject = case.subject("Fill");
    let system = sc_system(&subject);
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle");
    assert_eq!(initial.len(), 1);
    let (bytes, _) = system
        .state_key(&initial[0], &crate::route::TestRoot::new().exec())
        .expect("a key");
    let (again, _) = system
        .state_key(&initial[0], &crate::route::TestRoot::new().exec())
        .expect("a key");
    assert_eq!(bytes, again);
    let key = json_of(&bytes);
    let empty = json!({"entries": [], "type": "map"});
    for member in ["observations", "queues", "bounds", "memory"] {
        assert_eq!(key[member], empty, "{member}");
    }
    assert_eq!(
        key["roles"]["entries"],
        json!([{"key": {"instance": "0", "role": "w", "type": "role"},
            "value": {"type": "model-binding", "selection": PACKAGE}}])
    );
    assert_eq!(
        thread_state(&control(&system, &initial[0]), &root())["rest"],
        json!({"kind": "fork", "node": "Main/Both", "type": "rest"})
    );
    let forked = &system
        .successors(&initial[0], &mut crate::route::TestRoot::new().exec())
        .expect("expands")
        .successors[0]
        .1;
    let after = control(&system, forked);
    assert_eq!(thread_state(&after, &root())["rest"]["kind"], "join");
    for (label, node) in [("left", "Main/Both/left/A"), ("right", "Main/Both/right/B")] {
        let thread = thread_state(&after, &branch(label));
        assert_eq!(thread["rest"]["node"], node);
        assert_eq!(thread["disposition"], "running");
    }
    for state in reachable(&system) {
        assert!(system.binders(&state.state).expect("binders").is_empty());
    }

    // Variants: `A` is `flag`, whose Boolean result binds `a`, and `C` after
    // the join reads it. `left` holds `a` until the join, then the root
    // holds it until `C`'s step.
    let reader = attempt("C", "touch", "TouchPre", "cc", "a or not a");
    let lefts = [
        attempt("A", "flag", "FlagPre, FlagPost", "a", "true"),
        format!(
            "sequence L {{ {} {} }}",
            attempt("A", "flag", "FlagPre, FlagPost", "a", "true"),
            attempt("A2", "touch", "TouchPre", "a2", "true"),
        ),
    ];
    for left in &lefts {
        let run = format!(
            "sequence Main {{ parallel Both {{ branch left {left} branch right {} }} \
             join all [left, right]; {reader} }}",
            attempt("B", "touch", "TouchPre", "b", "true"),
        );
        let variant = Case::new(
            &(contracts("true") + &protocol("Read", "", &run, "d")),
            &[0],
        );
        let subject = variant.subject("Read");
        let system = sc_system(&subject);
        let reached = reachable(&system);
        let expected = |taken: &Taken| {
            let holder =
                if !took(taken, StepKind::Attempt, "A") || took(taken, StepKind::Attempt, "C") {
                    None
                } else if took(taken, StepKind::Join, "Both") {
                    Some(root())
                } else {
                    Some(branch("left"))
                };
            holder
                .map(|thread| ("A".to_owned(), thread))
                .into_iter()
                .collect()
        };
        environments_follow(&system, &reached, 0, &mut Vec::new(), &expected);
        assert!(reached.iter().any(|state| {
            state
                .steps
                .iter()
                .any(|(transition, _)| transition.node() == Some("Main/C"))
        }));
    }

    // A variant: `left` forks `R`, whose branch `x` binds `b`, read after
    // `Both`'s join. `x` keeps `b` through `join(R)`, `left` through
    // `join(Both)`, and the root until the reading node's step.
    let run = format!(
        "sequence Main {{ parallel Both {{ branch left sequence L {{ parallel R {{ branch x {} branch y {} }} \
         join all [x, y]; {} }} branch right {} }} join all [left, right]; {} }}",
        attempt("X", "flag", "FlagPre, FlagPost", "b", "true"),
        attempt("Y", "touch", "TouchPre", "y", "true"),
        attempt("L2", "touch", "TouchPre", "l2", "true"),
        attempt("B", "touch", "TouchPre", "bb", "true"),
        attempt("C", "touch", "TouchPre", "cc", "b or not b"),
    );
    let variant = Case::new(
        &(contracts("true") + &protocol("Read", "", &run, "d")),
        &[0],
    );
    let subject = variant.subject("Read");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let x = branch("left").child("Main/Both/left/L/R", "x", 0);
    let expected = |taken: &Taken| {
        let holder = if !took(taken, StepKind::Attempt, "X") || took(taken, StepKind::Attempt, "C")
        {
            None
        } else if took(taken, StepKind::Join, "Both") {
            Some(root())
        } else if took(taken, StepKind::Join, "R") {
            Some(branch("left"))
        } else {
            Some(x.clone())
        };
        holder
            .map(|thread| ("X".to_owned(), thread))
            .into_iter()
            .collect()
    };
    environments_follow(&system, &reached, 0, &mut Vec::new(), &expected);
    assert!(reached
        .iter()
        .any(|state| !system.binders(&state.state).expect("binders").is_empty()));
}

/// FR-205-AC-9: whole-model aliases select their own identities without
/// caller role bindings, including when a protocol action belongs to `N`.
#[trace("TC-650", "FR-205-AC-9", "FSpec-FR-425-AC-13")]
#[test]
fn whole_model_alias_roles_write_their_typed_selection_identity() {
    let run = "sequence Main { \
        attempt A by w on M::Cell::touch contracts [TouchPre] as (a: Boolean) { true }; \
        attempt B by u on N::Cell::touch contracts [TouchPreN] as (b: Boolean) { true }; \
    }";
    let body = format!(
        "model N = \"test/second\";\n{}pre TouchPreN using v on N::Cell::touch {{ true }}\n\
         protocol Fill using pp over (k: M::Cell) on origin {{\n\
         role w on M; role u on N;\nrun {run}\nfinish Done as (d: Boolean) {{ d }};\n}}",
        contracts("self.v = 0"),
    );
    let first = document();
    let second = String::from_utf8(first.clone())
        .expect("the Fill model is UTF-8")
        .replace("test/fill", "test/second")
        .into_bytes();
    let checked = package_with_documents(PROTOCOL_PROFILE, &body, &[first.clone(), second.clone()]);
    let mut documents = crate::fill::documents();
    let fixture = FixtureContext::new();
    documents.packages = fsl_model_intake::package_input(
        [first.as_slice(), second.as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("both model aliases admit");
    let initial = vec![documents.start("s0", &[("c", 0)])];
    let case = Case {
        body,
        documents,
        initial,
        checked,
        capacities: Vec::new(),
    };
    let mut protocol_subject = case.subject("Fill");
    protocol_subject.roles.clear();
    let system = sc_system(&protocol_subject);
    let state = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the alias roles admit")
        .into_iter()
        .next()
        .expect("an initial state");
    let (bytes, _) = system
        .state_key(&state, &crate::route::TestRoot::new().exec())
        .expect("the state key encodes");
    let key = json_of(&bytes);
    let roles: std::collections::BTreeMap<_, _> = key["roles"]["entries"]
        .as_array()
        .expect("the role map")
        .iter()
        .map(|entry| {
            (
                entry["key"]["role"].as_str().expect("role name"),
                entry["value"].clone(),
            )
        })
        .collect();
    assert_eq!(
        roles["w"],
        json!({"type": "model-binding", "selection": "test/fill"})
    );
    assert_eq!(
        roles["u"],
        json!({"type": "model-binding", "selection": "test/second"})
    );

    let mut conflicting = case.subject("Fill");
    conflicting.roles = vec![fsl_eval::model_subject::RoleBinding {
        role: "w".to_owned(),
        model: "test/second".to_owned(),
    }];
    let model = ModelSystem::new(
        conflicting.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the model admits");
    let refusal = match ProtocolSystem::new(
        model,
        &conflicting,
        Sc,
        &mut crate::route::TestRoot::new().exec(),
    ) {
        Ok(_) => panic!("a conflicting binding cannot override alias M"),
        Err(refusal) => refusal,
    };
    assert_eq!(
        refusal,
        ProtocolRefusal::RoleMapping {
            role: "w".to_owned()
        }
    );
    assert_eq!(refusal.cause(), "wrong-role-mapping");
}

/// FR-205-AC-9: aliases that select the same model use the same typed
/// selection identity for their whole-model roles.
#[trace("TC-650", "FR-205-AC-9", "FSpec-FR-425-AC-13")]
#[test]
fn fr205_ac9_same_model_alias_roles_share_selection_identity() {
    let body = format!(
        "model N = \"test/fill\";\n{}protocol Fill using pp over (k: M::Cell) on origin {{\n\
         role w on M; role u on N; role v on M::Cell;\n\
         run sequence Main {{ \
         attempt A by w on M::Cell::touch contracts [TouchPre] as (a: Boolean) {{ true }}; \
         attempt B by u on N::Cell::touch contracts [TouchPre] as (b: Boolean) {{ true }}; \
         }}\nfinish Done as (d: Boolean) {{ d }};\n}}",
        contracts("self.v = 0"),
    );
    let first = document();
    let checked = package_with_documents(PROTOCOL_PROFILE, &body, &[first.clone()]);
    let mut documents = crate::fill::documents();
    let fixture = FixtureContext::new();
    documents.packages =
        fsl_model_intake::package_input([first.as_slice()], fixture.bounds(), fixture.storage())
            .expect("the model admits once and both aliases select it");
    let initial = vec![documents.start("s0", &[("c", 0)])];
    let case = Case {
        body,
        documents,
        initial,
        checked,
        capacities: Vec::new(),
    };
    let mut protocol_subject = case.subject("Fill");
    protocol_subject.roles = vec![fsl_eval::model_subject::RoleBinding {
        role: "v".to_owned(),
        model: "test/fill".to_owned(),
    }];
    let system = sc_system(&protocol_subject);
    let expected = json!({"type": "model-binding", "selection": "test/fill"});
    let mut queue = VecDeque::from(
        system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .expect("the same-model aliases admit"),
    );
    let mut seen = BTreeSet::new();
    let mut reached = 0;
    let mut active_role_states = 0;
    let mut terminal_role_states = 0;
    while let Some(state) = queue.pop_front() {
        let (bytes, _) = system
            .state_key(&state, &crate::route::TestRoot::new().exec())
            .expect("the key encodes");
        if !seen.insert(bytes.clone()) {
            continue;
        }
        reached += 1;
        let key = json_of(&bytes);
        let roles: std::collections::BTreeMap<_, _> = key["roles"]["entries"]
            .as_array()
            .expect("the role entries")
            .iter()
            .map(|entry| {
                (
                    entry["key"]["role"].as_str().expect("role name"),
                    entry["value"].clone(),
                )
            })
            .collect();
        assert_eq!(roles.get("w"), Some(&expected), "role w in state {key}");
        assert_eq!(roles.get("u"), Some(&expected), "role u in state {key}");
        if let Some(type_role) = roles.get("v") {
            active_role_states += 1;
            assert_eq!(type_role, &expected, "caller-bound role v in state {key}");
        } else {
            terminal_role_states += 1;
        }
        queue.extend(
            system
                .successors(&state, &mut crate::route::TestRoot::new().exec())
                .expect("the protocol expands")
                .successors
                .into_iter()
                .map(|(_, next)| next),
        );
    }
    assert!(reached >= 3, "both role-owned attempts were reached");
    assert!(
        active_role_states > 0,
        "the caller-bound role was encoded live"
    );
    assert!(
        terminal_role_states > 0,
        "terminal states retain whole-model aliases without a caller-bound role"
    );
}

/// Part of FR-205-AC-1 (TC-650): the `Fill` subject builds; naming an
/// absent protocol refuses `invalid_runtime_input`/`invalid-value`, leaving
/// `w` unbound refuses `invalid_runtime_input`/`wrong-role-mapping`, and
/// binding `k` outside the universe refuses `invalid-value`. Not covered:
/// Protocol obligation identity is checked in `race_freedom`.
#[trace("FR-205-AC-1")]
#[test]
fn a_protocol_subject_refuses_its_bindings() {
    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let build = |subject: &ProtocolSubject<'_>| {
        let model = ModelSystem::new(
            subject.model.simulation.clone(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("admits");
        ProtocolSystem::new(
            model,
            subject,
            Sc,
            &mut crate::route::TestRoot::new().exec(),
        )
        .map(|_| ())
    };
    assert_eq!(build(&case.subject("Fill")), Ok(()));
    let refusal = build(&case.subject("Absent")).expect_err("no such protocol");
    assert_eq!(
        (refusal.code(), refusal.cause()),
        (Code::InvalidRuntimeInput, "invalid-value")
    );
    let mut unbound = case.subject("Fill");
    unbound.roles.clear();
    let refusal = build(&unbound).expect_err("w is unbound");
    assert_eq!(
        refusal,
        ProtocolRefusal::RoleMapping {
            role: "w".to_owned()
        }
    );
    assert_eq!(
        (refusal.code(), refusal.cause()),
        (Code::InvalidRuntimeInput, "wrong-role-mapping")
    );
    let mut outside = case.subject("Fill");
    outside.over = instance("d");
    let refusal = build(&outside).expect_err("d is outside the universe");
    assert!(matches!(refusal, ProtocolRefusal::OverBinding { .. }));
    assert_eq!(refusal.cause(), "invalid-value");
}

/// FR-205-AC-18 (TC-650): an object binding outside the universe of the
/// supplied initial state is refused. With the same universe but no initial
/// states, the binding is retained and the item settles as NoInitialState.
#[trace("TC-650", "FR-205-AC-18")]
#[test]
fn an_empty_initial_set_does_not_refuse_an_outside_over_binding() {
    let with_initial = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let mut subject = with_initial.subject("Fill");
    subject.model.simulation.universes = universe(&["c", "d"]);
    subject.over = instance("c");
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the model admits");
    assert!(ProtocolSystem::new(
        model,
        &subject,
        Sc,
        &mut crate::route::TestRoot::new().exec()
    )
    .is_ok());

    let mut outside = with_initial.subject("Fill");
    outside.model.simulation.universes = universe(&["c", "d"]);
    outside.over = instance("d");
    let model = ModelSystem::new(
        outside.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the model admits");
    let refusal = match ProtocolSystem::new(
        model,
        &outside,
        Sc,
        &mut crate::route::TestRoot::new().exec(),
    ) {
        Ok(_) => panic!("d has no initial object"),
        Err(refusal) => refusal,
    };
    assert_eq!(refusal.cause(), "invalid-value");

    let empty_initial = Case::new(&fill_unit("self.v = 0", ""), &[]);
    let empty_subject = || {
        let mut subject = empty_initial.subject("Fill");
        subject.model.simulation.universes = universe(&["c", "d"]);
        subject.over = instance("d");
        subject
    };
    let empty = empty_subject();
    let model = ModelSystem::new(
        empty.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the model admits");
    let system =
        match ProtocolSystem::new(model, &empty, Sc, &mut crate::route::TestRoot::new().exec()) {
            Ok(system) => system,
            Err(refusal) => panic!("an empty initial set has no binding to reject: {refusal:?}"),
        };
    assert!(system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle")
        .is_empty());

    let outcome = check_protocol(
        fsl_analyze::model_check::ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: empty,
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the empty protocol subject checks");
    assert!(matches!(
        outcome,
        ModelCheckOutcome::Undecided {
            cause: fsl_replay::UndecidedCause::NoInitialState,
            stats,
        } if stats.product_states == 0
    ));
    let request = fsl_analyze::model_check::protocol_certificate_request(
        empty_subject(),
        &crate::route::TestRoot::new().exec(),
        &[],
        ModelCheckItem::DeadlockFreedom,
        None,
        None,
        None,
        None,
    )
    .expect("certificate request stays within route bounds")
    .expect("the deadlock-freedom item has a protocol request");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = settle_protocol_check(
        outcome,
        fsl_replay::ProtocolSettlementRequest {
            limits: &ModelCheckLimits::default(),
            certificate: &request,
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            replay: Err(ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "no-initial-state-has-no-replay",
                ),
            )),
        },
        &mut output_owner,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the empty protocol settles without native construction failure");
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
    ));
}

/// EN-1 identifies the second distinct protocol root before settling it.
#[test]
#[trace("TC-521", "TC-3245", "FR-126-AC-26", "FR-126-AC-34")]
fn protocol_refuses_at_max_states_before_settling_the_crossing_initial_state() {
    use fsl_replay::{IncompleteCause, ModelCheckLimit};

    for (starts, spill_memory_ceiling_bytes) in [
        ([0, 1, 2, 3], None),
        ([0, 1, 2, 3], Some(1024)),
        ([0, 0, 1, 2], None),
        ([0, 0, 1, 2], Some(1024)),
    ] {
        let case = Case::new(&fill_unit("self.v = 0", ""), &starts);
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_states = 1;
        let outcome = check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes,
                temporal_clock_selections: &[],
                subject: case.subject("Fill"),
                item: ModelCheckItem::DeadlockFreedom,
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits,
                ignore_memory_constraints: false,
                workers: 1,
            },
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the protocol subject checks");
        assert!(
            matches!(
                &outcome,
                ModelCheckOutcome::Stopped { stop, .. }
                    if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
                        && stop.bound == Some(1)
            ),
            "{outcome:?}"
        );
        assert_eq!(
            outcome.stats().constructed_protocol_initial_states,
            1,
            "{starts:?}, ceiling {spill_memory_ceiling_bytes:?}"
        );
    }
}

/// FR-126-AC-26: direct reachability refuses a zero-state budget before it
/// settles the first protocol root.
#[test]
#[trace("TC-521", "FR-126-AC-26")]
fn direct_reachability_refuses_before_settling_the_first_initial_state() {
    let case = Case::new(&fill_unit("self.v <= 1", ""), &[0]);
    let subject = case.subject("Fill");
    let system = sc_system(&subject);
    let root = crate::route::TestRoot::new();
    let refusal = system
        .reachable(NonZeroUsize::new(1).expect("one worker"), 0, &|| {
            root.exec()
        })
        .expect_err("a nonempty initial set exceeds a zero-state budget");

    assert_eq!(refusal, ReachRefusal::Limit(Limit::States(0)));
    assert_eq!(system.constructed_initial_count(), 0);
}

/// Part of FR-205-AC-4 (TC-650): two initial snapshots give two initial
/// protocol states, each with the root at `fork Both`. Not covered: an `on
/// each` protocol.
#[test]
fn each_initial_snapshot_gives_one_initial_protocol_state() {
    let case = Case::new(&fill_unit("self.v = 0", ""), &[0, 1]);
    let subject = case.subject("Fill");
    let system = sc_system(&subject);
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle");
    assert_eq!(initial.len(), 2);
    for state in &initial {
        let threads = system.threads(state).expect("threads");
        assert_eq!(threads.len(), 1);
        assert_eq!(
            threads[0].rest_point,
            RestPoint {
                kind: RestKind::Fork,
                node: Some("Main/Both".to_owned())
            }
        );
    }
}

/// A unit of the contracts and the protocol `P` with `run`.
fn one_protocol(two_pre: &str, run: &str) -> String {
    contracts(two_pre) + &protocol("P", "", run, "d")
}

/// The system of the protocol `P` with `run`, from `c.v = value`: its case.
fn p_case(run: &str, value: i64) -> Case {
    Case::new(&one_protocol("self.v = 0", run), &[value])
}

/// FR-206-AC-2 (TC-651): an attempt of `bump()` from `c.v = 0` gives three
/// steps, to 1, 2 and 3, each equal to the successor `ModelSystem` gives
/// the same application; an attempt whose `contracts` omit `TwoPre` is
/// enabled where only `TwoPre` is false; an attempt whose binder constraint
/// no record satisfies has no step, and its thread waits with cause
/// `constraint`.
#[trace("TC-651", "FR-206-AC-2")]
#[test]
fn an_attempt_is_the_model_application_over_its_selected_clauses() {
    let run = format!(
        "sequence Main {{ {} }}",
        attempt("X", "bump", "BumpPost", "x", "true")
    );
    let case = p_case(&run, 0);
    let subject = case.subject("P");
    let system = sc_system(&subject);
    let start = &system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle")[0];
    let stepped: BTreeSet<(String, i64)> = system
        .successors(start, &mut crate::route::TestRoot::new().exec())
        .expect("expands")
        .successors
        .iter()
        .map(|(transition, state)| {
            assert_eq!(transition.kind(), StepKind::Attempt);
            let application = transition.application().expect("an application");
            (format!("{application:?}"), v(state.model(), "c"))
        })
        .collect();
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admits");
    let direct: BTreeSet<(String, i64)> = model
        .successors(
            &model
                .try_initial(&mut crate::route::TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")[0],
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("expands")
        .successors
        .iter()
        .filter(|(transition, _)| transition.operation().contains("Cell/bump"))
        .map(|(transition, state)| (format!("{transition:?}"), v(state, "c")))
        .collect();
    assert_eq!(stepped, direct);
    let values: BTreeSet<i64> = stepped.iter().map(|(_, value)| *value).collect();
    assert_eq!(values, BTreeSet::from([1, 2, 3]));

    // `TwoPre` is false at `c.v = 1`: an attempt that omits it is enabled,
    // one that lists it is not.
    for (listed, enabled) in [("TwoPost", true), ("TwoPre, TwoPost", false)] {
        let run = format!(
            "sequence Main {{ {} }}",
            attempt("Y", "setTwo", listed, "y", "true")
        );
        let case = p_case(&run, 1);
        let subject = case.subject("P");
        let system = sc_system(&subject);
        let successors = system
            .successors(
                &system
                    .try_initial(&mut crate::route::TestRoot::new().exec())
                    .expect("initial states settle")[0],
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("expands")
            .successors;
        assert_eq!(!successors.is_empty(), enabled, "{listed}");
        if enabled {
            assert_eq!(v(successors[0].1.model(), "c"), 2);
        }
    }

    let run = format!(
        "sequence Main {{ {} }}",
        attempt("Z", "flag", "FlagPre, FlagPost", "z", "false")
    );
    let case = p_case(&run, 0);
    let subject = case.subject("P");
    let system = sc_system(&subject);
    let start = &system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle")[0];
    assert!(system
        .successors(start, &mut crate::route::TestRoot::new().exec())
        .expect("expands")
        .successors
        .is_empty());
    assert_eq!(
        system
            .blocked(start, &[], &mut crate::route::TestRoot::new().exec())
            .expect("blocked threads"),
        vec![BlockedThread {
            path: root(),
            rest_point: RestPoint {
                kind: RestKind::Node,
                node: Some("Main/Z".to_owned())
            },
            cause: WaitCause::Constraint,
        }]
    );
}

/// A free Boolean operation result can satisfy an attempt binder constraint
/// on both source and package routes; when no result can satisfy the
/// constraint, the blocked thread keeps cause `constraint`.
#[trace("TC-651", "FR-206-AC-2", "FSpec-FR-426-AC-5", "FSpec-FR-181-AC-7")]
#[test]
fn a_free_boolean_result_can_satisfy_an_attempt_constraint_on_both_routes() {
    for (constraint, expect_step) in [("answer", true), ("false", false)] {
        let run = format!(
            "sequence Main {{ {} }}",
            attempt("X", "flag", "FlagPre", "answer", constraint)
        );
        let case = p_case(&run, 0);
        crate::package_protocol_forms::with_routes(
            &case.checked,
            || case.subject("P"),
            "P",
            |source, package, _| {
                for (route, package_route) in [(source, false), (package, true)] {
                    let model = ModelSystem::new(
                        route.model.simulation.clone(),
                        &mut crate::route::TestRoot::new().exec(),
                    )
                    .expect("the subject admits");
                    let system = if package_route {
                        ProtocolSystem::new_package(
                            model,
                            route,
                            Sc,
                            &mut crate::route::TestRoot::new().exec(),
                        )
                    } else {
                        ProtocolSystem::new(
                            model,
                            route,
                            Sc,
                            &mut crate::route::TestRoot::new().exec(),
                        )
                    }
                    .expect("the route builds");
                    let start = &system
                        .try_initial(&mut crate::route::TestRoot::new().exec())
                        .expect("the initial state settles")[0];
                    let successors = system
                        .successors(start, &mut crate::route::TestRoot::new().exec())
                        .expect("the state expands");
                    let attempt_steps: Vec<_> = successors
                        .successors
                        .iter()
                        .filter(|(transition, _)| transition.kind() == StepKind::Attempt)
                        .collect();

                    assert_eq!(
                        !attempt_steps.is_empty(),
                        expect_step,
                        "constraint {constraint:?}, package_route={package_route}"
                    );
                    if expect_step {
                        assert!(attempt_steps.iter().all(|(transition, _)| matches!(
                            transition.binder_record(),
                            Some(filament_exact::Value::Boolean(true))
                        )));
                    } else {
                        assert_eq!(
                            system
                                .blocked(start, &[], &mut crate::route::TestRoot::new().exec())
                                .expect("blocked threads")[0]
                                .cause,
                            WaitCause::Constraint
                        );
                    }
                }
            },
        );
    }
}

/// The `parallel` `Both` of `branches` (label, body) with its `join`.
fn parallel(branches: &[(&str, String)], join: &str) -> String {
    let branches: String = branches
        .iter()
        .map(|(label, body)| format!("branch {label} {body} "))
        .collect();
    format!("sequence Main {{ parallel Both {{ {branches}}} {join}; }}")
}

/// The first state of `reached` with the root at `join Both` and the
/// branch threads' dispositions `wanted`.
fn at_join(
    system: &ProtocolSystem<'_, Sc>,
    reached: &[Reached],
    wanted: &[(&str, ProtocolThreadDisposition)],
) -> usize {
    reached
        .iter()
        .position(|state| {
            let threads = system.threads(&state.state).expect("threads");
            threads
                .iter()
                .any(|thread| thread.path == root() && thread.rest_point.kind == RestKind::Join)
                && wanted.iter().all(|(label, disposition)| {
                    threads.iter().any(|thread| {
                        thread.path == branch(label) && thread.disposition == *disposition
                    })
                })
        })
        .unwrap_or_else(|| panic!("a state at the join with {wanted:?}"))
}

/// The target of `reached[at]`'s `join(Both)` step, if it has one.
fn join_step(reached: &[Reached], at: usize) -> Option<usize> {
    reached[at]
        .steps
        .iter()
        .find(|(transition, _)| transition.kind() == StepKind::Join)
        .map(|(_, next)| *next)
}

/// Part of FR-206-AC-3 (TC-651): three branches of one always-enabled
/// attempt. `join any … outstanding cancel` is enabled after the first
/// completion and its step leaves no branch thread to step; `outstanding
/// continue` leaves the others running, each still taking its attempt;
/// `join quorum(2)` is enabled after two completions and not after one.
/// `join predicate(f)` is covered by
/// [`a_predicate_join_is_enabled_where_its_function_holds`].
#[trace("TC-651", "FR-206-AC-3")]
#[test]
fn a_join_policy_decides_when_its_join_is_enabled() {
    use ProtocolThreadDisposition::{Completed, Running};
    let branches = [("a", touch("TA")), ("b", touch("TB")), ("c", touch("TC"))];
    let first = [("a", Completed), ("b", Running), ("c", Running)];
    for (outstanding, survive) in [("cancel", false), ("continue", true)] {
        let run = parallel(
            &branches,
            &format!("join any [a, b, c] outstanding {outstanding}"),
        );
        let case = p_case(&run, 0);
        let subject = case.subject("P");
        let system = sc_system(&subject);
        let reached = reachable(&system);
        let joined = join_step(&reached, at_join(&system, &reached, &first))
            .expect("the join is enabled after one completion");
        let running = system
            .threads(&reached[joined].state)
            .expect("threads")
            .into_iter()
            .filter(|thread| thread.disposition == Running && thread.path != root())
            .count();
        let attempts = reached[joined]
            .steps
            .iter()
            .filter(|(transition, _)| transition.kind() == StepKind::Attempt)
            .count();
        let expected = if survive { 2 } else { 0 };
        assert_eq!((running, attempts), (expected, expected), "{outstanding}");
    }
    let run = parallel(&branches, "join quorum(2) [a, b, c] outstanding continue");
    let case = p_case(&run, 0);
    let subject = case.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert_eq!(
        join_step(&reached, at_join(&system, &reached, &first)),
        None
    );
    let second = [("a", Completed), ("b", Completed), ("c", Running)];
    assert!(join_step(&reached, at_join(&system, &reached, &second)).is_some());
}

/// A unit of the contracts, `function` and the protocol `P` with `run`.
fn predicate_case(function: &str, run: &str) -> Case {
    Case::new(
        &(contracts("self.v = 0") + function + "\n" + &protocol("P", "", run, "d")),
        &[0],
    )
}

/// FR-206-AC-3 and FR-206-AC-11 (TC-651): `join predicate(f) outstanding
/// cancel` over three branches is enabled where `f`, true exactly when
/// branch `a` is `completed`, holds, and its step cancels every running
/// branch. Over `join predicate(f) [c, a]` with `f(x, y) = x and not y`,
/// `f` receives `a`'s disposition first and `c`'s second whichever order the
/// join lists them: enabled with `a` completed and `c` running, whatever `b`
/// is; not with only `c` completed; not with both.
#[trace("TC-651", "FR-206-AC-3", "FR-206-AC-11")]
#[test]
fn a_predicate_join_is_enabled_where_its_function_holds() {
    use ProtocolThreadDisposition::{Completed, Running};
    let branches = [("a", touch("TA")), ("b", touch("TB")), ("c", touch("TC"))];

    let only_a = "function f using v(a: Boolean, b: Boolean, c: Boolean): Boolean pure { a }";
    let run = parallel(&branches, "join predicate(f) [a, b, c] outstanding cancel");
    let case = predicate_case(only_a, &run);
    let subject = case.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let after_a = at_join(
        &system,
        &reached,
        &[("a", Completed), ("b", Running), ("c", Running)],
    );
    let joined = join_step(&reached, after_a).expect("enabled after `a` completes");
    // The step cancels `b` and `c`, which take no further step: only the
    // root is left.
    let threads = system.threads(&reached[joined].state).expect("threads");
    assert_eq!(
        threads
            .iter()
            .map(|thread| &thread.path)
            .collect::<Vec<_>>(),
        vec![&root()],
        "{threads:?}"
    );
    let without_a = at_join(
        &system,
        &reached,
        &[("a", Running), ("b", Completed), ("c", Completed)],
    );
    assert_eq!(join_step(&reached, without_a), None);

    let ahead = "function f using v(x: Boolean, y: Boolean): Boolean pure { x and not y }";
    for labels in ["[c, a]", "[a, c]"] {
        let run = parallel(
            &branches,
            &format!("join predicate(f) {labels} outstanding cancel"),
        );
        let case = predicate_case(ahead, &run);
        let subject = case.subject("P");
        let system = sc_system(&subject);
        let reached = reachable(&system);
        for (wanted, enabled) in [
            ([("a", Completed), ("b", Running), ("c", Running)], true),
            ([("a", Completed), ("b", Completed), ("c", Running)], true),
            ([("a", Running), ("b", Running), ("c", Completed)], false),
            ([("a", Completed), ("b", Running), ("c", Completed)], false),
        ] {
            let at = at_join(&system, &reached, &wanted);
            assert_eq!(
                join_step(&reached, at).is_some(),
                enabled,
                "{labels} {wanted:?}"
            );
        }
    }
}

/// FR-206 (TC-651), `join predicate(f)` argument order: `f` receives one
/// Boolean per distinct joined label in ascending UTF-8 byte order, not in
/// the order the branches are declared or the join lists them. With `b`
/// declared before `a` and `[b, b, a]` listed, `f(x, y) = x and not y` binds
/// `x` to `a` and `y` to `b`.
#[trace("TC-651", "FR-206-AC-11")]
#[test]
fn a_predicate_join_binds_labels_in_ascending_byte_order() {
    use ProtocolThreadDisposition::{Completed, Running};
    let branches = [("b", touch("TB")), ("a", touch("TA"))];
    let function = "function f using v(x: Boolean, y: Boolean): Boolean pure { x and not y }";
    let run = parallel(&branches, "join predicate(f) [b, b, a] outstanding cancel");
    let case = predicate_case(function, &run);
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("P"),
        "P",
        |source, package, _| {
            for (route, package_route) in [(source, false), (package, true)] {
                let model = ModelSystem::new(
                    route.model.simulation.clone(),
                    &mut crate::route::TestRoot::new().exec(),
                )
                .expect("the subject admits");
                let system = if package_route {
                    ProtocolSystem::new_package(
                        model,
                        route,
                        Sc,
                        &mut crate::route::TestRoot::new().exec(),
                    )
                } else {
                    ProtocolSystem::new(model, route, Sc, &mut crate::route::TestRoot::new().exec())
                }
                .expect("the original route builds")
                .with_cycle_keys(BTreeSet::new());
                let reached = reachable(&system);
                for (wanted, enabled) in [
                    ([("a", Completed), ("b", Running)], true),
                    ([("a", Running), ("b", Completed)], false),
                    ([("a", Completed), ("b", Completed)], false),
                ] {
                    let at = at_join(&system, &reached, &wanted);
                    let joined = join_step(&reached, at);
                    assert_eq!(joined.is_some(), enabled, "{wanted:?}");
                    if let Some(joined) = joined {
                        assert_eq!(
                            system.threads(&reached[joined].state).unwrap().len(),
                            1,
                            "the join cancels the other running branch"
                        );
                    }
                }
            }
        },
    );
}

/// FR-206 (TC-651): a `join predicate(f)` whose result is the undefined value
/// records `ProtocolExpressionUndetermined` at the join and the model check
/// ends an undefined-evaluation violation there, never reading it as
/// `false`; an evaluation a value bound stops stops the exploration with
/// `resource_exhausted`.
#[trace("TC-651")]
#[test]
fn an_undefined_or_exhausted_predicate_is_never_read_as_false() {
    use ProtocolThreadDisposition::Completed;
    let branches = [("a", touch("TA")), ("b", touch("TB"))];
    let run = parallel(&branches, "join predicate(f) [a] outstanding cancel");

    let undefined = "function f using v(x: Boolean): Boolean pure { x and q(1 - 1) >= 0 }";
    let case = Case::with_kernel_remainder(
        &(contracts("self.v = 0") + undefined + "\n" + &protocol("P", "", &run, "d")),
        &[0],
    );
    let subject = case.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let at = at_join(&system, &reached, &[("a", Completed)]);
    let findings = system
        .successors(
            &reached[at].state,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("expands")
        .findings;
    assert!(
        findings.iter().any(|finding| matches!(
            finding,
            ModelFinding::ProtocolExpressionUndetermined { node, .. } if node == "Main/Both"
        )),
        "{findings:?}"
    );
    let counterexample = violated(&case.deadlock("P"));
    let CounterexampleKind::UndefinedEvaluation(undefined) = &counterexample.kind else {
        panic!("{counterexample:?}");
    };
    assert_eq!(
        undefined.site.locus,
        UndefinedLocus::Protocol("Main/Both".to_owned())
    );

    let terms = vec!["1"; 200].join(" + ");
    let slow = format!("function f using v(x: Boolean): Boolean pure {{ x and {terms} > 0 }}");
    let case = predicate_case(&slow, &run);
    let subject = case.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let at = at_join(&system, &reached, &[("a", Completed)]);
    assert!(join_step(&reached, at).is_some());
    // The join's 200-term sum outgrows a 4-bit integer bound.
    let tight = case.subject("P");
    let root = crate::route::TestRoot::with_limits(
        filament_exact::ValueLimits {
            integer_bits: 4,
            ..crate::route::value_limits()
        },
        &filament_exact::Cancel::new(),
    );
    let mut exec = root.exec();
    let model = ModelSystem::new(tight.model.simulation.clone(), &mut exec)
        .expect("the same model builds under the value-bounded route");
    let system = ProtocolSystem::new(model, &tight, Sc, &mut exec)
        .expect("the same protocol builds under the value-bounded route");
    let Err(stop) = system.successors(&reached[at].state, &mut exec) else {
        panic!("the value bound stops the join's evaluation");
    };
    assert_eq!(stop.catalog_code().code(), "resource_exhausted");
}

/// FR-206-AC-6 (TC-651): `a` one attempt and `b` a sequence of two, joined
/// `any … outstanding continue`, then `finish`: while `b` runs, `finish` is
/// not enabled at the root; once `b` completes it is, and its step removes
/// the instance.
#[trace("TC-651", "FR-206-AC-6")]
#[test]
fn finish_waits_for_every_other_thread_of_its_instance() {
    let run = parallel(
        &[
            ("a", touch("TA")),
            (
                "b",
                format!("sequence Seq {{ {} {} }}", touch("TB"), touch("TC")),
            ),
        ],
        "join any [a, b] outstanding continue",
    );
    let case = p_case(&run, 0);
    let subject = case.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let at_finish = |state: &Reached| {
        system
            .threads(&state.state)
            .expect("threads")
            .iter()
            .any(|thread| {
                thread.path == root() && thread.rest_point.node.as_deref() == Some("Done")
            })
    };
    let b_running = |state: &Reached| {
        system
            .threads(&state.state)
            .expect("threads")
            .iter()
            .any(|thread| {
                thread.path == branch("b")
                    && thread.disposition == ProtocolThreadDisposition::Running
            })
    };
    let others_running = |state: &Reached| {
        system
            .threads(&state.state)
            .expect("threads")
            .iter()
            .any(|thread| {
                thread.path != root() && thread.disposition == ProtocolThreadDisposition::Running
            })
    };
    let finish = |state: &Reached| {
        state
            .steps
            .iter()
            .find(|(transition, _)| transition.kind() == StepKind::Finish)
            .map(|(transition, next)| {
                assert!(matches!(
                    transition.binder_record(),
                    Some(filament_exact::Value::Boolean(true))
                ));
                *next
            })
    };
    let mut waited = false;
    let mut finished = false;
    for state in reached.iter().filter(|state| at_finish(state)) {
        if b_running(state) {
            waited = true;
            assert_eq!(finish(state), None);
        } else if !others_running(state) {
            finished = true;
            let next = finish(state).expect("finish is enabled");
            assert!(!reached[next].state.has_live_instance());
        }
    }
    assert!(waited && finished);
}

/// `orders` as a set of owned projections.
fn orders(names: &[&[&str]]) -> BTreeSet<Vec<String>> {
    names
        .iter()
        .map(|order| order.iter().map(|name| (*name).to_owned()).collect())
        .collect()
}

/// The attempt-and-finish projections of the protocol `P` with `run`.
fn projected(run: &str) -> BTreeSet<Vec<String>> {
    let case = p_case(run, 0);
    let subject = case.subject("P");
    let system = sc_system(&subject);
    projections(&reachable(&system))
}

/// FR-210-AC-1 (TC-655): three branches of one attempt each give exactly
/// the six orders of the three attempts, whatever the branches' source
/// order.
#[trace("TC-655", "FR-210-AC-1")]
#[test]
fn three_independent_branches_give_every_order() {
    let forward = projected(&parallel(
        &[("a", touch("TA")), ("b", touch("TB")), ("c", touch("TC"))],
        "join all [a, b, c]",
    ));
    let mut every = Vec::new();
    for first in ["TA", "TB", "TC"] {
        for second in ["TA", "TB", "TC"] {
            for third in ["TA", "TB", "TC"] {
                if first != second && second != third && first != third {
                    every.push(vec![first, second, third, "Done"]);
                }
            }
        }
    }
    let every: Vec<&[&str]> = every.iter().map(Vec::as_slice).collect();
    assert_eq!(forward, orders(&every));
    let backward = projected(&parallel(
        &[("c", touch("TC")), ("b", touch("TB")), ("a", touch("TA"))],
        "join all [c, b, a]",
    ));
    assert_eq!(backward, forward);
}

/// FR-210-AC-2 (TC-655): `a` = `X` then `Y`, `b` = `Z`: the projections are
/// exactly `X Y Z`, `X Z Y` and `Z X Y`.
#[trace("TC-655", "FR-210-AC-2")]
#[test]
fn a_sequence_in_a_branch_keeps_its_order() {
    let run = parallel(
        &[
            (
                "a",
                format!("sequence Seq {{ {} {} }}", touch("X"), touch("Y")),
            ),
            ("b", touch("Z")),
        ],
        "join all [a, b]",
    );
    assert_eq!(
        projected(&run),
        orders(&[
            &["X", "Y", "Z", "Done"],
            &["X", "Z", "Y", "Done"],
            &["Z", "X", "Y", "Done"],
        ])
    );
}

/// FR-210-AC-4 (TC-655): FSpec FR-052's split shipments, `S1` = `pack1
/// ship1` and `S2` = `pack2 ship2` joined `all`, then `finish`: the six
/// interleavings that keep each branch's order, each followed by `finish`.
#[trace("TC-655", "FR-210-AC-4")]
#[test]
fn split_shipments_interleave_and_finish_after_both() {
    let run = parallel(
        &[
            (
                "s1",
                format!("sequence One {{ {} {} }}", touch("Pack1"), touch("Ship1")),
            ),
            (
                "s2",
                format!("sequence Two {{ {} {} }}", touch("Pack2"), touch("Ship2")),
            ),
        ],
        "join all [s1, s2]",
    );
    let (p1, s1, p2, s2, done) = ("Pack1", "Ship1", "Pack2", "Ship2", "Done");
    assert_eq!(
        projected(&run),
        orders(&[
            &[p1, s1, p2, s2, done],
            &[p1, p2, s1, s2, done],
            &[p1, p2, s2, s1, done],
            &[p2, p1, s1, s2, done],
            &[p2, p1, s2, s1, done],
            &[p2, s2, p1, s1, done],
        ])
    );
}

/// FR-211-AC-2 (TC-656) with FR-217's replay: over `Fill` with no
/// `terminal` member s6 is intended and s2 deadlocked; the deadlock-freedom
/// item settles `refuted` with the prefix `fork(Both)`, `attempt(A)` and
/// ADR-027 §7's blocked threads, once FR-217's replay reproduces it. With
/// `terminal when k.v = 1` s2 is intended and the item settles `proved`;
/// with `terminal any` the request carries no deadlock-freedom item.
#[trace("TC-656", "FR-211-AC-2")]
#[trace("TC-662", "FR-217-AC-1")]
#[test]
fn a_protocol_deadlock_names_its_blocked_threads_and_settles_refuted() {
    let protocol_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut protocol_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&protocol_output_limits);

    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let subject = case.subject("Fill");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let class = |at: usize| crate::fill::class_of(&system, &reached[at].state);
    assert_eq!(class(6), TerminalClass::Intended);
    assert_eq!(class(2), TerminalClass::Deadlocked);
    let outcome = case.deadlock("Fill");
    let counterexample = violated(&outcome);
    assert_eq!(counterexample.kind, CounterexampleKind::Deadlock);
    assert_eq!(
        steps(&counterexample.prefix),
        vec![
            (StepKind::Fork, "Main/Both".to_owned()),
            (StepKind::Attempt, "Main/Both/left/A".to_owned()),
        ]
    );
    assert_eq!(counterexample.blocked, fill_blocked());
    assert!(counterexample.fairness.is_empty());
    // The steps serialize as protocol transition identities.
    let identities: Vec<Json> = counterexample
        .prefix
        .iter()
        .map(|step| {
            json_of(
                &system
                    .transition_key(&step.transition)
                    .expect("an identity"),
            )
        })
        .collect();
    let described: Vec<(&str, &str)> = identities
        .iter()
        .map(|identity| {
            assert_eq!(identity["type"], "protocol-transition");
            (
                identity["step"].as_str().expect("a step kind"),
                identity["node"].as_str().expect("a node"),
            )
        })
        .collect();
    assert_eq!(
        described,
        [("fork", "Main/Both"), ("attempt", "Main/Both/left/A")]
    );
    let replayed = case
        .replay("Fill", counterexample.fixture_copy())
        .expect("the counterexample replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "reproduced-with-evaluated-witness: {replayed:?}"
    );
    let record = case.settle("Fill", outcome, &mut protocol_output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted, "{record:?}");
    assert_eq!(record.counterexample(), Some(&counterexample));

    let intended = Case::new(&fill_unit("self.v = 0", "terminal when { k.v = 1 };"), &[0]);
    let outcome = intended.deadlock("Fill");
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
    let record = intended.settle("Fill", outcome, &mut protocol_output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");

    let any = Case::new(&fill_unit("self.v = 0", "terminal any;"), &[0]);
    let (protocol, protocol_facts) = protocol_of(any.checked.checker_record(), "Fill");
    let occurrence = protocol_anchor(&any.checked, "Fill").1;
    let items = [ProtocolTemporalItem {
        occurrence: &occurrence,
        subject: &"Fill",
        protocol,
        facts: protocol_facts,
        models: &[],
        non_atomic_access: false,
    }];
    let written = protocol_request(&items);
    assert!(derived_subjects(&written, ItemKind::DeadlockFreedom).is_empty());
}

/// FR-433-AC-1 through `analyze_items`: the `Fill` deadlock-freedom item runs
/// as a derived item with FR-217's replay behind it, settles `refuted`, and
/// its one counterexample is written with the steps `fork(Both)` and
/// `attempt(A)` as protocol transition identities with post-state keys,
/// `kind: deadlock`, the blocked list of FR-429 and FR-433's `subject`.
#[trace("TC-387", "FSpec-FR-433-AC-1")]
#[test]
fn a_protocol_deadlock_is_spelled_with_its_blocked_list_through_analyze() {
    use crate::derived_request_support::items_of_kind;
    use fsl_analyze::analyze::ProtocolItem;
    use fsl_analyze::analyze::{analyze_items, derived_protocol_item, split_records, Engines};

    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let (protocol, protocol_facts) = protocol_of(case.checked.checker_record(), "Fill");
    let occurrence = protocol_anchor(&case.checked, "Fill").1;
    let models: Vec<_> = case
        .subject("Fill")
        .memory
        .parallels()
        .iter()
        .map(|resolved| (resolved.parallel.clone(), resolved.model))
        .collect();
    let subject = case.subject("Fill");
    let items = [ProtocolTemporalItem {
        occurrence: &occurrence,
        subject: &subject.protocol,
        protocol,
        facts: protocol_facts,
        models: &models,
        non_atomic_access: false,
    }];
    let written = protocol_request(&items);
    let [(derived, obligation)] = &items_of_kind(&written, ItemKind::DeadlockFreedom)[..] else {
        panic!("one deadlock-freedom item");
    };
    let item = ProtocolItem {
        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
        value: crate::route::value_limits(),
        request: ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: case.subject("Fill"),
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
        certificate: Some(fsl_analyze::model_check::protocol_certificate_request(
            case.subject("Fill"),
            &crate::route::TestRoot::new().exec(),
            &[],
            ModelCheckItem::DeadlockFreedom,
            None,
            None,
            None,
            None,
        )
        .expect("certificate request stays within route bounds")
        .expect("the protocol item names its package")),
        engines: Default::default(),
        replay: Some(Ok(case.replay_data("Fill"))),
    };
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    let records = analyze_items(
        &Engines::fsl().expect("the layer-A manifests register"),
        vec![derived_protocol_item(derived, obligation, item).expect("the run")],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    let (terminals, found) = split_records(
        records,
        &case.checked,
        &crate::route::TestRoot::new().exec(),
    );
    assert!(matches!(
        terminals[0].value().native_value(),
        TerminalValue::Refuted
    ));
    let [found] = found.as_slice() else {
        panic!("one counterexample: {found:?}");
    };
    let wire = found.wire.as_ref().expect("a deadlock is spelled");
    assert_eq!(wire["kind"], "deadlock");
    assert!(wire["trace_position"].is_null());
    assert!(wire["over_binding"].is_null());
    assert_eq!(wire["fairness"], json!([]));
    let described: Vec<(&str, &str)> = wire["prefix"]
        .as_array()
        .expect("steps")
        .iter()
        .map(|step| {
            assert!(step["post_state"]["key"].is_string());
            assert_eq!(step["transition"]["type"], "protocol-transition");
            (
                step["transition"]["step"].as_str().expect("a step kind"),
                step["transition"]["node"].as_str().expect("a node"),
            )
        })
        .collect();
    assert_eq!(
        described,
        [("fork", "Main/Both"), ("attempt", "Main/Both/left/A")]
    );
    let blocked = wire["blocked"].as_array().expect("the blocked list");
    assert_eq!(blocked.len(), fill_blocked().len());
    for thread in blocked {
        assert!(thread["thread"].is_object());
        assert!(thread["rest"].is_object());
        assert!(thread["cause"]["type"].is_string());
    }
    assert_eq!(wire["subject"]["protocol"], "Fill");
}

#[test]
#[trace("FR-1046-AC-7")]
fn a_protocol_replay_allocation_keeps_the_actual_item_resource_evidence() {
    use crate::derived_request_support::items_of_kind;
    use fsl_analyze::analyze::{
        analyze_items, derived_protocol_item, split_records, Engines, ProtocolItem,
    };
    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let (protocol, protocol_facts) = protocol_of(case.checked.checker_record(), "Fill");
    let occurrence = protocol_anchor(&case.checked, "Fill").1;
    let models: Vec<_> = case
        .subject("Fill")
        .memory
        .parallels()
        .iter()
        .map(|resolved| (resolved.parallel.clone(), resolved.model))
        .collect();
    let subject = case.subject("Fill");
    let items = [ProtocolTemporalItem {
        occurrence: &occurrence,
        subject: &subject.protocol,
        protocol,
        facts: protocol_facts,
        models: &models,
        non_atomic_access: false,
    }];
    let written = protocol_request(&items);
    let [(derived, obligation)] = &items_of_kind(&written, ItemKind::DeadlockFreedom)[..] else {
        panic!("one native item")
    };
    assert!(
        matches!(case.deadlock("Fill"), ModelCheckOutcome::Violated { counterexample, .. }
        if !counterexample.prefix.is_empty()),
        "actual native counterexample"
    );
    let item = ProtocolItem {
        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
        value: crate::route::value_limits(),
        request: ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: case.subject("Fill"),
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
        certificate: Some(fsl_analyze::model_check::protocol_certificate_request(
            case.subject("Fill"),
            &crate::route::TestRoot::new().exec(),
            &[],
            ModelCheckItem::DeadlockFreedom,
            None,
            None,
            None,
            None,
        )
        .expect("certificate request stays within route bounds")
        .expect("the protocol item names its package")),
        engines: Default::default(),
        replay: Some(Err(crate::model_settle_support::allocation_refusal(7332))),
    };
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    let records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![derived_protocol_item(derived, obligation, item).unwrap()],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    let (mut records, found) = split_records(
        records,
        &case.checked,
        &crate::route::TestRoot::new().exec(),
    );
    assert!(found.is_empty());
    crate::model_settle_support::assert_allocation_outcome(
        &mut records,
        7332,
        &mut output_admission,
    );
}

/// Part of FR-211-AC-5 (TC-656, ADR-027 PD-4): each channel wait cause is reported
/// for a thread blocked by exactly that condition, with the channel in its
/// qualified name, in the model checker's deadlock counterexample, and
/// replay recomputes it from the prefix. Every channel has `delivery
/// exactly-once-premise` unless stated. At capacity 1 under `block` a
/// second send waits with `FullQueue`, or `Constraint` when no payload
/// satisfies it although the queue is full. At capacity 2 a `fifo` receive
/// of `Q` behind `P` waits with `HeadBlocked`, and a receive of `P` whose
/// constraint fails with `Constraint`, `unordered` too. At capacity 1,
/// `loss head` displaces `P` and `loss new` loses `Q`, each reported
/// `Displaced`, and so is a `lose(ch, P)` under `at-most-once`; when the
/// last removal of `P`'s entries was a `receive`, the cause is
/// `EmptyQueue`. The root at `finish` while a branch still runs is
/// `FinishWaiting`, naming it. The `Pay` compensation fixture
/// (`CommitClosed`) is `protocol_compensation`'s, and the `tso` fence
/// `weak_memory`'s. Not covered: replicated roles (`NoRoleInstance`), which
/// this system refuses.
#[trace("TC-656", "FR-211-AC-5")]
#[test]
fn each_channel_wait_cause_names_its_condition() {
    let protocol_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut protocol_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&protocol_output_limits);

    let fifo = "ordering fifo by (m: Boolean) { true }";
    let channel = |ordering: &str, delivery: &str, capacity: u64, overflow: &str| {
        format!(
            "channel ch from w to w carries Boolean {ordering} delivery {delivery} \
             capacity {capacity} overflow {overflow};"
        )
    };
    let once = "exactly-once-premise";
    let sends = |q: &str, receive: &str| {
        format!(
            "sequence Main {{ send P via ch as (p: Boolean) {{ p }}; \
             send Q via ch as (q: Boolean) {{ {q} }}; {receive} }}"
        )
    };
    let receive = |name: &str, of: &str, constraint: &str| {
        let binder = name.to_lowercase();
        format!("receive {name} via ch of {of} as ({binder}: Boolean) {{ {constraint} }};")
    };
    let channel_name = || "P::ch".to_owned();
    let cases = [
        (
            channel(fifo, once, 1, "block"),
            sends("q", ""),
            "Q",
            WaitCause::FullQueue {
                channel: channel_name(),
            },
        ),
        (
            channel(fifo, once, 1, "block"),
            sends("false", ""),
            "Q",
            WaitCause::Constraint,
        ),
        (
            channel(fifo, once, 2, "block"),
            sends("q", &receive("RQ", "Q", "true")),
            "RQ",
            WaitCause::HeadBlocked {
                channel: channel_name(),
            },
        ),
        (
            channel(fifo, once, 2, "block"),
            sends("q", &receive("RP", "P", "false")),
            "RP",
            WaitCause::Constraint,
        ),
        (
            channel("ordering unordered", once, 2, "block"),
            sends("q", &receive("RP", "P", "false")),
            "RP",
            WaitCause::Constraint,
        ),
        (
            channel(fifo, once, 1, "loss head"),
            sends("q", &receive("RP", "P", "true")),
            "RP",
            WaitCause::Displaced {
                channel: channel_name(),
            },
        ),
        (
            channel(fifo, once, 1, "loss new"),
            sends("q", &receive("RQ", "Q", "true")),
            "RQ",
            WaitCause::Displaced {
                channel: channel_name(),
            },
        ),
        (
            channel(fifo, "at-most-once", 1, "block"),
            format!(
                "sequence Main {{ send P via ch as (p: Boolean) {{ p }}; {} }}",
                receive("RP", "P", "true")
            ),
            "RP",
            WaitCause::Displaced {
                channel: channel_name(),
            },
        ),
        (
            channel(fifo, once, 1, "loss head"),
            format!(
                "sequence Main {{ repeat Loop by w visible () max 2 while {{ true }} \
                 send P via ch as (p: Boolean) {{ p }}; exhausted sequence Out {{ }} {} {} }}",
                receive("R1", "Loop::P", "true"),
                receive("R2", "Loop::P", "true"),
            ),
            "R2",
            WaitCause::EmptyQueue {
                channel: channel_name(),
            },
        ),
    ];
    for (members, run, node, cause) in cases {
        let case = Case::new(
            &(contracts("self.v = 0") + &protocol("P", &members, &run, "d")),
            &[0],
        );
        let outcome = case.deadlock("P");
        let counterexample = violated(&outcome);
        let [blocked] = &counterexample.blocked[..] else {
            panic!("one waiting thread: {:?}", counterexample.blocked);
        };
        assert_eq!(blocked.cause, cause, "{members} {run}");
        assert!(
            blocked
                .rest_point
                .node
                .as_deref()
                .is_some_and(|at| at.rsplit('/').next() == Some(node)),
            "{blocked:?}"
        );
        let record = case.settle("P", outcome, &mut protocol_output_owner);
        assert_eq!(record.label(), ResultLabel::Refuted, "{run}: {record:?}");
    }

    // The root at `finish` while branch `b` waits at a false `check`.
    let run = format!(
        "parallel Both {{ branch a {} branch b check Never using v {{ false }}; }} \
         join any [a, b] outstanding continue;",
        touch("TA"),
    );
    let case = p_case(&run, 0);
    let outcome = case.deadlock("P");
    let counterexample = violated(&outcome);
    let finishing = counterexample
        .blocked
        .iter()
        .find(|thread| thread.path == root())
        .expect("the root waits");
    assert_eq!(
        finishing.cause,
        WaitCause::FinishWaiting {
            threads: vec![root().child("Both", "b", 0)]
        }
    );
    let record = case.settle("P", outcome, &mut protocol_output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted, "{record:?}");
}

/// FR-211-AC-3 (TC-656): over `Fill` with `TwoPre: self.v <= 1` the
/// deadlock-freedom item holds over ten states and settles `proved`, basis
/// `Exhaustive`; two temporal items over one protocol subject give one
/// deadlock-freedom item.
#[trace("TC-656", "FR-211-AC-3")]
#[test]
fn the_repaired_fill_is_deadlock_free_over_ten_states() {
    let protocol_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut protocol_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&protocol_output_limits);

    let case = Case::new(&fill_unit("self.v <= 1", ""), &[0]);
    let outcome = case.deadlock("Fill");
    let ModelCheckOutcome::Holds { stats, .. } = &outcome else {
        panic!("{outcome:?}");
    };
    assert_eq!(stats.product_states, 10);
    let record = case.settle("Fill", outcome, &mut protocol_output_owner);
    assert!(
        matches!(
            record.value(),
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                ..
            }
        ),
        "{record:?}"
    );
    let (protocol, protocol_facts) = protocol_of(case.checked.checker_record(), "Fill");
    let occurrence = protocol_anchor(&case.checked, "Fill").1;
    let fixture = FixtureContext::new();
    let other = OccurrenceKey::generated(
        crate::fixture_ids::node_key([9]),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("fixture occurrence key is bounded");
    let item = |occurrence| ProtocolTemporalItem {
        occurrence,
        subject: &"Fill",
        protocol,
        facts: protocol_facts,
        models: &[],
        non_atomic_access: false,
    };
    let written = protocol_request(&[item(&occurrence), item(&other)]);
    assert_eq!(
        derived_subjects(&written, ItemKind::DeadlockFreedom),
        ["Fill"]
    );
}

/// FR-215-AC-4 (TC-660): a protocol with an `event` node whose record type
/// has an unbounded `Integer` field returns `RequiresBound` naming that
/// binder and the field before any state is explored. EN-1 over the `Fill` deadlock-freedom item
/// returns `Violated` with `kind: Deadlock`, and over the repaired `Fill`
/// `Holds` over ten states; running each twice gives equal outcomes and
/// byte-equal counterexamples.
#[trace("TC-660", "FR-215-AC-4")]
#[test]
fn a_protocol_model_check_is_deterministic() {
    let run = format!(
        "sequence Main {{ event Tally by w as (tally: Count) {{ true }}; {} }}",
        touch("T")
    );
    let counted = Case::new(
        &format!(
            "record Count {{ n: Integer; }}\n{}",
            one_protocol("self.v = 0", &run)
        ),
        &[0],
    );
    let refusal = check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: counted.subject("P"),
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("the event binder is unbounded");
    let ModelCheckRefusal::RequiresBound(bound) = refusal else {
        panic!("{refusal:?}");
    };
    let named: Vec<_> = bound
        .domains
        .as_ref()
        .expect("generic unbounded domains")
        .iter()
        .map(|(key, _)| key.clone())
        .collect();
    assert_eq!(
        named,
        [DomainKey::Node {
            node: counted
                .checked
                .checked()
                .protocol_node_keys("P")
                .and_then(|keys| keys.binders().iter().find(|key| key.name() == "tally"))
                .expect("the protocol keys its tally binder")
                .node()
                .clone(),
            path: vec![0],
        }]
    );

    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let first = case.deadlock("Fill");
    assert_eq!(violated(&first).kind, CounterexampleKind::Deadlock);
    assert_protocol_outcome_fields(&first, &case.deadlock("Fill"));
    let repaired = Case::new(&fill_unit("self.v <= 1", ""), &[0]);
    let holds = repaired.deadlock("Fill");
    assert!(matches!(
        &holds,
        ModelCheckOutcome::Holds { stats, .. } if stats.product_states == 10
    ));
    crate::protocol_counted_steps::assert_protocol_holds_fields(&holds, &repaired.deadlock("Fill"));
}

/// FR-126-AC-20 exercises protocol safety with more than one worker.
#[trace("TC-1417", "FR-126-AC-20")]
#[test]
fn protocol_worker_modes_preserve_safety_results() {
    let safety = Case::new(&fill_unit("self.v <= 1", ""), &[0]);
    let mut expected_safety = None;
    for workers in [1, 2, 4, 64] {
        let outcome = safety.deadlock_with_workers("Fill", workers);
        if let Some(expected) = &expected_safety {
            crate::protocol_counted_steps::assert_protocol_holds_fields(&outcome, expected);
        } else {
            expected_safety = Some(outcome);
        }
    }
}

/// The unit with `declarations` before the protocol `P` whose run is an
/// `event` node with binder `e: ty`.
fn event_unit(declarations: &str, ty: &str) -> Case {
    let run = format!(
        "sequence Main {{ event E by w as (e: {ty}) {{ true }}; {} }}",
        touch("T")
    );
    Case::new(
        &format!("{declarations}\n{}", one_protocol("self.v = 0", &run)),
        &[0],
    )
}

/// FR-215-AC-5 (TC-660, ADR-027 TS-5, ST-2): an `event` binder of the
/// record `Msg` with an `Int[0, 1]` field, a native `enum` field and a
/// nested record field gives exactly eight `event` steps in domain order,
/// and building the system refuses nothing. A record `Wide` with an
/// unbounded field `t` returns `RequiresBound` naming the binder and the
/// field before any state is explored.
#[trace("TC-660", "FR-215-AC-5")]
#[test]
fn a_finite_field_record_binder_steps_in_domain_order() {
    let msg = event_unit(
        "enum Mode { slow, fast }\nrecord Inner { up: Boolean; }\n\
         record Msg { n: Int[0, 1]; m: Mode; i: Inner; }",
        "Msg",
    );
    let subject = msg.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let records: Vec<(String, String, bool)> = reached[0]
        .steps
        .iter()
        .filter(|(transition, _)| transition.kind() == StepKind::Event)
        .map(|(transition, _)| {
            let identity = json_of(&system.transition_key(transition).expect("an identity"));
            let fields = &identity["record"]["fields"];
            (
                fields[0]["value"]["value"].as_str().expect("n").to_owned(),
                fields[1]["value"]["member"].as_str().expect("m").to_owned(),
                fields[2]["value"]["fields"][0]["value"]["value"]
                    .as_bool()
                    .expect("i.up"),
            )
        })
        .collect();
    // FR-141: an unordered `enum`'s members are in case-name order.
    let expected: Vec<(String, String, bool)> = ["0", "1"]
        .into_iter()
        .flat_map(|n| {
            ["fast", "slow"].into_iter().flat_map(move |m| {
                [false, true]
                    .into_iter()
                    .map(move |up| (n.to_owned(), m.to_owned(), up))
            })
        })
        .collect();
    assert_eq!(records, expected);

    let wide = event_unit("record Wide { n: Int[0, 1]; t: Integer; }", "Wide");
    let refusal = check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: wide.subject("P"),
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("the event binder is unbounded");
    let ModelCheckRefusal::RequiresBound(bound) = refusal else {
        panic!("{refusal:?}");
    };
    let named: Vec<_> = bound
        .domains
        .as_ref()
        .expect("generic unbounded domains")
        .iter()
        .map(|(key, _)| key.clone())
        .collect();
    assert_eq!(
        named,
        [DomainKey::Node {
            node: wide
                .checked
                .checked()
                .protocol_node_keys("P")
                .and_then(|keys| keys.binders().iter().find(|key| key.name() == "e"))
                .expect("the protocol keys its e binder")
                .node()
                .clone(),
            path: vec![1],
        }]
    );
}

/// FSpec FR-785's clause `P`: channel `ch`, and `ch2` when `second`, each of
/// capacity `capacity` under `block`, two sends on each before any receive.
fn capacity_case(capacity: &str, second: bool) -> Case {
    let channel = |name: &str| {
        format!(
            "channel {name} from w to w carries Boolean ordering fifo by (m: Boolean) {{ true }} \
             delivery exactly-once-premise capacity {capacity} overflow block;\n"
        )
    };
    let sends = |via: &str, tag: &str| {
        format!(
            "send P{tag} via {via} as (p{tag}: Boolean) {{ true }}; \
             send Q{tag} via {via} as (q{tag}: Boolean) {{ true }}; "
        )
    };
    let receives = |via: &str, tag: &str| {
        format!(
            "receive RP{tag} via {via} of P{tag} as (rp{tag}: Boolean) {{ true }}; \
             receive RQ{tag} via {via} of Q{tag} as (rq{tag}: Boolean) {{ true }}; "
        )
    };
    let (members, run) = if second {
        (
            channel("ch") + &channel("ch2"),
            sends("ch", "") + &sends("ch2", "2") + &receives("ch", "") + &receives("ch2", "2"),
        )
    } else {
        (channel("ch"), sends("ch", "") + &receives("ch", ""))
    };
    Case::new(
        &(contracts("self.v = 0")
            + &protocol("P", &members, &format!("sequence Main {{ {run}}}"), "d")),
        &[0],
    )
}

/// Every reachable state key with the transition identity of each step out
/// of it, so two systems with equal edges step alike.
fn edges(system: &ProtocolSystem<'_, Sc>) -> BTreeSet<(Vec<u8>, Vec<u8>)> {
    let mut seen = BTreeSet::new();
    let mut edges = BTreeSet::new();
    let mut queue = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle");
    while let Some(state) = queue.pop() {
        let (key, _) = system
            .state_key(&state, &crate::route::TestRoot::new().exec())
            .expect("a key");
        if !seen.insert(key.clone()) {
            continue;
        }
        edges.insert((key.clone(), Vec::new()));
        for (transition, next) in system
            .successors(&state, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
        {
            let identity = system.transition_key(&transition).expect("an identity");
            edges.insert((key.clone(), identity));
            queue.push(next);
        }
    }
    edges
}

/// FSpec FR-785-AC-1 (TC-1911 step 1): a bound symbolic capacity steps as
/// the literal of its value. At 1 the second send waits, `full-queue` naming
/// `P::ch`; at 2 the run finishes; the reachable state keys and transition
/// identities equal those of the literal clause at each value, and a second channel naming the same
/// capacity takes the same value.
#[trace("FSpec-TC-1911", "FSpec-FR-785-AC-1", "FSpec-FR-170-AC-3")]
#[test]
fn a_bound_symbolic_capacity_steps_as_the_literal_of_its_value() {
    let at_one = capacity_case("symbolic(Bound)", false).bound(&[("Bound", 1)]);
    let counterexample = violated(&at_one.deadlock("P"));
    let [blocked] = &counterexample.blocked[..] else {
        panic!("one waiting thread: {:?}", counterexample.blocked);
    };
    assert_eq!(
        blocked.cause,
        WaitCause::FullQueue {
            channel: "P::ch".to_owned()
        }
    );
    let at_two = capacity_case("symbolic(Bound)", false).bound(&[("Bound", 2)]);
    assert!(matches!(
        at_two.deadlock("P"),
        ModelCheckOutcome::Holds { .. }
    ));
    for (value, second) in [(1, false), (2, false), (2, true)] {
        let symbolic = capacity_case("symbolic(Bound)", second).bound(&[("Bound", value)]);
        let literal = capacity_case(&value.to_string(), second);
        assert_eq!(
            edges(&sc_system(&symbolic.subject("P"))),
            edges(&sc_system(&literal.subject("P"))),
            "capacity {value}, second channel {second}"
        );
    }
    // The second channel queues two messages at 2: with it at 1 the run
    // would wait at its second send.
    let both = capacity_case("symbolic(Bound)", true).bound(&[("Bound", 2)]);
    assert!(matches!(
        both.deadlock("P"),
        ModelCheckOutcome::Holds { .. }
    ));
}

/// FSpec FR-785-AC-2 (TC-1911 step 2): an unbound symbolic capacity returns
/// requires-bound before any state is explored, naming the capacity and
/// each channel whose queue names it, never `unsupported`; two unbound
/// names are both named, and so is a name beside another unbounded root.
#[trace("FSpec-TC-1911", "FSpec-FR-785-AC-2", "FSpec-FR-171-AC-3")]
#[test]
fn an_unbound_symbolic_capacity_requires_a_bound() {
    let refusal = |case: &Case| {
        check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: case.subject("P"),
                item: ModelCheckItem::DeadlockFreedom,
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect_err("an unbound capacity is not explored")
    };
    let ModelCheckRefusal::UnboundCapacity(names) =
        refusal(&capacity_case("symbolic(Bound)", true))
    else {
        panic!("requires-bound");
    };
    assert_eq!(
        names,
        [UnboundCapacity {
            name: "Bound".to_owned(),
            channels: vec!["P::ch".to_owned(), "P::ch2".to_owned()],
        }]
    );
    let two = Case::new(
        &capacity_case("symbolic(Bound)", true).body.replacen(
            "symbolic(Bound)",
            "symbolic(Other)",
            1,
        ),
        &[0],
    );
    let ModelCheckRefusal::UnboundCapacity(names) = refusal(&two) else {
        panic!("requires-bound");
    };
    let named: Vec<_> = names.iter().map(|name| name.name.as_str()).collect();
    assert_eq!(named, ["Bound", "Other"]);
    // With another root unbounded too, one requires-bound names both.
    let unbounded_root = Case::new(
        &capacity_case("symbolic(Bound)", false)
            .body
            .replace("(d: Boolean) { d }", "(d: Integer) { d = 0 }"),
        &[0],
    );
    let ModelCheckRefusal::RequiresBound(bound) = refusal(&unbounded_root) else {
        panic!("requires-bound");
    };
    assert_eq!(
        bound.capacities,
        [UnboundCapacity {
            name: "Bound".to_owned(),
            channels: vec!["P::ch".to_owned()],
        }]
    );
    assert!(NotSimulated::UnboundCapacity(names)
        .catalog_code()
        .is_none());
}

/// FSpec FR-785-AC-3 (TC-1911 step 3): a binding defect refuses
/// `invalid_runtime_input` naming its entry before root classification, so
/// an unknown name refuses `unknown-member` even with `Bound` unbound; a
/// non-canonical value refuses `invalid-value`, a repeated name
/// `duplicate-member`, and 0 is admitted.
#[trace("FSpec-TC-1911", "FSpec-FR-785-AC-3")]
#[test]
fn a_capacity_binding_defect_refuses_before_root_classification() {
    let refused = |case: &Case| {
        let refusal = check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: case.subject("P"),
                item: ModelCheckItem::DeadlockFreedom,
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect_err("the binding refuses");
        let ModelCheckRefusal::Protocol(refusal) = refusal else {
            panic!("a binding refusal, not {refusal:?}");
        };
        refusal
    };
    let other = refused(&capacity_case("symbolic(Bound)", false).bound(&[("Other", 1)]));
    assert_eq!(
        other,
        ProtocolRefusal::Capacity(CapacityRefusal::UnknownName {
            name: "Other".to_owned()
        })
    );
    assert_eq!(
        (other.code(), other.cause()),
        (Code::InvalidRuntimeInput, "unknown-member")
    );
    let twice =
        refused(&capacity_case("symbolic(Bound)", false).bound(&[("Bound", 1), ("Bound", 2)]));
    assert_eq!(
        twice,
        ProtocolRefusal::Capacity(CapacityRefusal::Duplicate {
            name: "Bound".to_owned()
        })
    );
    assert_eq!(
        (twice.code(), twice.cause()),
        (Code::InvalidRuntimeInput, "duplicate-member")
    );
    for text in ["-1", "01", "1.0", "x", "", "18446744073709551616"] {
        let refusal = capacity_value("Bound", text).expect_err(text);
        assert_eq!(
            (refusal.code(), refusal.cause()),
            (Code::InvalidRuntimeInput, "invalid-value"),
            "{text}"
        );
    }
    assert_eq!(capacity_value("Bound", "0"), Ok(0));
    assert_eq!(capacity_value("Bound", "12"), Ok(12));
    // A bound value of 0 admits the subject, as a literal capacity 0 does:
    // the first send waits at a full queue.
    let zero = capacity_case("symbolic(Bound)", false).bound(&[("Bound", 0)]);
    let counterexample = violated(&zero.deadlock("P"));
    assert!(matches!(
        &counterexample.blocked[..],
        [blocked] if matches!(blocked.cause, WaitCause::FullQueue { .. })
    ));
}

/// The deadlock-freedom item of `case`'s clause `P` through `analyze`'s
/// item route (FR-281): its terminal records and spelled counterexamples.
fn analyzed(
    case: &Case,
) -> (
    Vec<fsl_replay::TerminalRecord>,
    Vec<fsl_analyze::analyze::ItemCounterexample>,
) {
    use crate::derived_request_support::items_of_kind;
    use fsl_analyze::analyze::ProtocolItem;
    use fsl_analyze::analyze::{analyze_items, derived_protocol_item, split_records, Engines};

    let (protocol, protocol_facts) = protocol_of(case.checked.checker_record(), "P");
    let occurrence = protocol_anchor(&case.checked, "P").1;
    let subject = case.subject("P");
    let items = [ProtocolTemporalItem {
        occurrence: &occurrence,
        subject: &subject.protocol,
        protocol,
        facts: protocol_facts,
        models: &[],
        non_atomic_access: false,
    }];
    let written = protocol_request(&items);
    let [(derived, obligation)] = &items_of_kind(&written, ItemKind::DeadlockFreedom)[..] else {
        panic!("one deadlock-freedom item");
    };
    let item = ProtocolItem {
        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
        value: crate::route::value_limits(),
        request: ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: case.subject("P"),
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
        certificate: Some(fsl_analyze::model_check::protocol_certificate_request(
            case.subject("P"),
            &crate::route::TestRoot::new().exec(),
            &[],
            ModelCheckItem::DeadlockFreedom,
            None,
            None,
            None,
            None,
        )
        .expect("certificate request stays within route bounds")
        .expect("the protocol item names its package")),
        engines: Default::default(),
        replay: Some(Ok(case.replay_data("P"))),
    };
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    let records = analyze_items(
        &Engines::fsl().expect("the layer-A manifests register"),
        vec![derived_protocol_item(derived, obligation, item).expect("the run")],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    split_records(
        records,
        &case.checked,
        &crate::route::TestRoot::new().exec(),
    )
}

/// FSpec FR-785-AC-3 on `analyze`'s item route: a refused capacity binding
/// settles with the request's own `invalid_runtime_input` diagnostic naming
/// its cause, never a broken invariant.
#[trace("FSpec-TC-1911", "FSpec-FR-785-AC-3")]
#[test]
fn a_refused_capacity_binding_is_invalid_input_on_the_item_route() {
    for (capacities, cause) in [
        (&[("Other", 1)][..], "unknown-member"),
        (&[("Bound", 1), ("Bound", 2)][..], "duplicate-member"),
    ] {
        let case = capacity_case("symbolic(Bound)", false).bound(capacities);
        let (terminals, found) = analyzed(&case);
        assert!(found.is_empty());
        let diagnostic = terminals[0].diagnostic().expect("a diagnostic");
        assert_eq!(
            (diagnostic.code(), diagnostic.cause()),
            ("invalid_runtime_input", cause)
        );
    }
}

/// FSpec FR-785-AC-5 (TC-1911 steps 4 and 5): deadlock freedom is refuted
/// at 1 and proved at 2. Through `analyze`, the counterexample at 1 carries
/// its subject's binding as `subject.capacities` `{"Bound": "1"}`, and a
/// clause with no symbolic capacity spells no `capacities`. It replays at
/// 1; settled at 2 its last state enables a step, so it is `inconclusive`,
/// `replay-parity`. A replay whose subject has no binding refuses
/// `missing-member`, and one that binds a capacity a clause without a
/// symbolic capacity does not name refuses `unknown-member`. FSL's
/// obligation identity reads the model subject only, roles included, so
/// FR-785-AC-4's identity clause is not claimed here.
#[trace("FSpec-TC-1911", "FSpec-FR-785-AC-5", "FSpec-FR-433-AC-5")]
#[test]
fn a_result_holds_at_the_bound_value_and_its_counterexample_replays_there() {
    let protocol_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut protocol_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&protocol_output_limits);

    let at_one = capacity_case("symbolic(Bound)", false).bound(&[("Bound", 1)]);
    let refuted = at_one.deadlock("P");

    let at_two = capacity_case("symbolic(Bound)", false).bound(&[("Bound", 2)]);
    let proved = at_two.settle("P", at_two.deadlock("P"), &mut protocol_output_owner);
    assert!(
        matches!(
            proved.value(),
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                ..
            }
        ),
        "{proved:?}"
    );
    let (terminals, found) = analyzed(&at_one);
    assert!(matches!(
        terminals[0].value().native_value(),
        TerminalValue::Refuted
    ));
    let [found] = found.as_slice() else {
        panic!("one counterexample: {found:?}");
    };
    let wire = found.wire.as_ref().expect("a deadlock is spelled");
    assert_eq!(wire["subject"]["capacities"], json!({"Bound": "1"}));
    let (_, literal_found) = analyzed(&capacity_case("1", false));
    let [literal_found] = literal_found.as_slice() else {
        panic!("one counterexample: {literal_found:?}");
    };
    assert!(literal_found.wire.as_ref().expect("spelled")["subject"]
        .get("capacities")
        .is_none());

    let payload = violated(&refuted);
    assert!(matches!(
        at_one
            .replay("P", payload.fixture_copy())
            .map(|result| result.into_observations().0),
        Ok(ModelTraceObservation::Reproduced { .. })
    ));
    let ModelCheckOutcome::Violated { stats, .. } = &refuted else {
        panic!("a violation");
    };
    let parity = at_two.settle(
        "P",
        ModelCheckOutcome::Violated {
            counterexample: Box::new(payload.fixture_copy()),
            stats: *stats,
        },
        &mut protocol_output_owner,
    );
    assert!(
        matches!(
            parity.value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
        ),
        "{parity:?}"
    );
    let unbound = capacity_case("symbolic(Bound)", false);
    let Err(ReplayRefusal::ModelTrace(refusal)) = unbound.replay("P", payload.fixture_copy())
    else {
        panic!("a replay with no binding refuses");
    };
    assert_eq!(
        (refusal.code(), refusal.cause()),
        (Code::InvalidRuntimeInput, "missing-member")
    );
    let literal = capacity_case("1", false).bound(&[("Bound", 1)]);
    let Err(ReplayRefusal::ModelTrace(refusal)) = literal.replay("P", payload) else {
        panic!("a binding the clause does not name refuses");
    };
    assert_eq!(
        (refusal.code(), refusal.cause()),
        (Code::InvalidRuntimeInput, "unknown-member")
    );
    assert_eq!(
        at_one
            .settle("P", refuted, &mut protocol_output_owner)
            .label(),
        ResultLabel::Refuted
    );
}

/// A memory model that implements `Sc`'s eight members on its own
/// (FR-215-AC-3).
#[derive(Clone, Copy, Debug)]
struct Interleaving;

/// Its component, which encodes as the empty `map`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Nothing;

impl Encode for Nothing {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("entries")?;
        writer.begin_array()?;
        writer.end_array()?;
        writer.name("type")?;
        writer.string("map")?;
        writer.end_object()
    }
}

impl MemoryModel for Interleaving {
    type Component = Nothing;

    fn write_component_into<S: Sink + ?Sized>(
        &self,
        component: &Nothing,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        component.encode_into(writer).map_err(|error| {
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::of(&error, identity),
            )
        })
    }

    fn initial(&self) -> Nothing {
        Nothing
    }

    fn observe<'s>(
        &self,
        _: &Nothing,
        _: &ThreadPath,
        model: &'s ModelSimState,
    ) -> Cow<'s, ModelSimState> {
        Cow::Owned(model.clone())
    }

    fn write(
        &self,
        _: &Nothing,
        _: &ThreadPath,
        _: &Access<'_>,
        _: Option<ReadChoice>,
        _: &ModelSimState,
        post: ModelSimState,
    ) -> Vec<Chosen<Nothing>> {
        Chosen::only(Written::Applied(Box::new(post), Nothing))
    }

    fn internal_steps(&self, _: &Nothing, _: &ModelSimState) -> Vec<MemoryStep<Nothing>> {
        Vec::new()
    }

    fn gate(&self, _: &Nothing, _: &ThreadPath, _: GatedStep) -> bool {
        true
    }

    fn split(
        &self,
        _: &Nothing,
        _: &ThreadPath,
        _: &[ThreadPath],
        _: MemoryModelName,
        _: &[SharedCell<'_>],
        _: &ModelSimState,
    ) -> Nothing {
        Nothing
    }

    fn merge(&self, _: &Nothing, _: &ThreadPath, _: &[ThreadPath]) -> Nothing {
        Nothing
    }

    fn atom_values<'s>(&self, _: &Nothing, model: &'s ModelSimState) -> Cow<'s, ModelSimState> {
        Cow::Owned(model.clone())
    }

    fn fairness(&self, _branches: &[MemoryBranch]) -> Vec<ProtocolFairness> {
        Vec::new()
    }

    fn footprint(
        &self,
        _: &Nothing,
        _: &ThreadPath,
        step: FootprintStep<'_>,
        _: &BTreeSet<Location>,
        _: &mut Footprint,
    ) -> bool {
        !matches!(step, FootprintStep::Memory { .. })
    }
}

/// The state keys of every state reachable in `system`; no step is a
/// memory model's internal step.
fn keys<M: MemoryModel>(system: &ProtocolSystem<'_, M>) -> BTreeSet<Vec<u8>> {
    let mut seen = BTreeSet::new();
    let mut queue: Vec<ProtocolState<M>> = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle");
    while let Some(state) = queue.pop() {
        let (key, _) = system
            .state_key(&state, &crate::route::TestRoot::new().exec())
            .expect("a key");
        if !seen.insert(key) {
            continue;
        }
        for (transition, next) in system
            .successors(&state, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
        {
            assert_ne!(transition.kind(), StepKind::Memory);
            queue.push(next);
        }
    }
    seen
}

/// FR-215-AC-3 (TC-660): `Sc`'s component is the empty member of every key,
/// it takes no internal step and opens every gate: the states of `Fill`
/// under `Sc` equal those under a model that implements `Sc`'s eight members
/// independently.
#[trace("TC-660", "FR-215-AC-3")]
#[test]
fn sc_is_the_identity_of_the_memory_seam() {
    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let subject = case.subject("Fill");
    let under_sc = sc_system(&subject);
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admits");
    let independent = ProtocolSystem::new(
        model,
        &subject,
        Interleaving,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the system builds");
    let sc_keys = keys(&under_sc);
    assert_eq!(sc_keys.len(), 7);
    assert_eq!(sc_keys, keys(&independent));
    for key in &sc_keys {
        assert_eq!(
            json_of(key)["memory"],
            json!({"entries": [], "type": "map"})
        );
    }
    for thread in [root(), branch("left")] {
        for step in [
            GatedStep::Fork,
            GatedStep::Join,
            GatedStep::Send,
            GatedStep::Receive,
            GatedStep::Attempt,
        ] {
            assert!(Sc.gate(&ScComponent, &thread, step));
        }
    }
}

/// FR-217-AC-2 (TC-662): the deadlock counterexample reproduces; changing
/// its second step's post-state key refuses `stale_dependency`/
/// `content-mismatch` naming the step, the recorded state key and the state key
/// the step reaches; replacing the second
/// step with `join(Both)` refuses `invalid_runtime_input`/`invalid-value`.
#[trace("TC-662", "FR-217-AC-2")]
#[test]
fn a_protocol_replay_refuses_a_stale_or_disabled_step() {
    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let counterexample = violated(&case.deadlock("Fill"));
    let replayed = case
        .replay("Fill", counterexample.fixture_copy())
        .expect("the counterexample replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
    let mut stale = counterexample.fixture_copy();
    let recorded = stale.prefix[0].post_state.clone();
    stale.prefix[1].post_state = recorded.clone();
    let Err(ReplayRefusal::ModelTrace(refusal)) = case.replay("Fill", stale) else {
        panic!("a stale state_key refuses");
    };
    assert_eq!(
        *refusal,
        ModelTraceRefusal::PostState {
            step: 1,
            recorded,
            reached: vec![counterexample.prefix[1].post_state.clone()]
        }
    );
    assert_eq!(
        (refusal.code(), refusal.cause()),
        (Code::StaleDependency, "content-mismatch")
    );
    let mut disabled = counterexample.fixture_copy();
    disabled.prefix[1].transition = ProtocolTransition::join(root(), "Main/Both");
    let Err(ReplayRefusal::ModelTrace(refusal)) = case.replay("Fill", disabled) else {
        panic!("a disabled step refuses");
    };
    assert_eq!(
        (refusal.code(), refusal.cause()),
        (Code::InvalidRuntimeInput, "invalid-value")
    );
}

/// FR-217-AC-5 and FR-217-AC-6 (TC-662, ADR-027 PX-1, PX-2): a deadlock
/// counterexample whose prefix holds sends over FR-206-AC-7's `overflow loss
/// head` channel carries each send's `send_record` on that step alone, and
/// neither its transition identities nor its state keys hold one; it
/// replays. Changing a recorded `outcome` refuses `stale_dependency`/
/// `content-mismatch`, naming the step and both records. Removing a send's
/// record, or adding one to the attempt, refuses `invalid_runtime_input`/
/// `invalid-value` before any step is replayed: so it does when an earlier
/// step's state key is also stale, which replaying that step would refuse.
#[trace("TC-662", "FR-217-AC-5", "FR-217-AC-6")]
#[test]
fn a_protocol_replay_checks_each_send_record() {
    let members = "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) { true } \
                   delivery exactly-once-premise capacity 2 overflow loss head;";
    let run = format!(
        "sequence Main {{ {} send P1 via ch as (p1: Boolean) {{ p1 }}; \
         send P2 via ch as (p2: Boolean) {{ not p2 }}; send N via ch as (n: Boolean) {{ n }}; \
         receive R1 via ch of P1 as (r1: Boolean) {{ true }}; }}",
        touch("T")
    );
    let case = Case::new(
        &(contracts("self.v = 0") + &protocol("P", members, &run, "d")),
        &[0],
    );
    let counterexample = violated(&case.deadlock("P"));
    let kinds: Vec<StepKind> = counterexample
        .prefix
        .iter()
        .map(|step| step.transition.kind())
        .collect();
    assert_eq!(
        kinds,
        [
            StepKind::Attempt,
            StepKind::Send,
            StepKind::Send,
            StepKind::Send
        ]
    );
    for step in &counterexample.prefix {
        assert_eq!(
            step.transition.send_record().is_some(),
            step.transition.kind() == StepKind::Send
        );
    }
    let displacing = counterexample.prefix[3]
        .transition
        .send_record()
        .expect("the third send's record")
        .clone();
    assert_eq!(
        (displacing.channel(), displacing.outcome()),
        ("P::ch", SendOutcome::Accepted)
    );
    let subject = case.subject("P");
    let system = sc_system(&subject);
    for state in reachable(&system) {
        let (key, _) = system
            .state_key(&state.state, &crate::route::TestRoot::new().exec())
            .expect("a key");
        assert!(!String::from_utf8_lossy(&key).contains("send-record"));
        for (transition, _) in &state.steps {
            let identity = system.transition_key(transition).expect("an identity");
            assert!(!String::from_utf8_lossy(&identity).contains("send-record"));
        }
    }
    let replayed = case
        .replay("P", counterexample.fixture_copy())
        .expect("the counterexample replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );

    let mut changed = counterexample.fixture_copy();
    let altered = displacing.clone().with_outcome(SendOutcome::Rejected);
    changed.prefix[3].transition = changed.prefix[3]
        .transition
        .clone()
        .carrying(Some(altered.clone()));
    let Err(ReplayRefusal::ModelTrace(refusal)) = case.replay("P", changed) else {
        panic!("a changed send record refuses");
    };
    assert_eq!(
        *refusal,
        ModelTraceRefusal::SendRecord {
            step: 3,
            recorded: Box::new(altered),
            replayed: Box::new(displacing.clone()),
        }
    );
    assert_eq!(
        (refusal.code(), refusal.cause()),
        (Code::StaleDependency, "content-mismatch")
    );

    let mut missing = counterexample.fixture_copy();
    missing.prefix[1].transition = missing.prefix[1].transition.clone().carrying(None);
    // The shape check runs before any step: with step 0's post-state key
    // also stale, a misplaced record on step 3 still refuses as a shape
    // defect, not as step 0's stale state key.
    let mut first = counterexample.fixture_copy();
    first.prefix[0].post_state = first.prefix[1].post_state.clone();
    first.prefix[3].transition = first.prefix[3].transition.clone().carrying(None);
    let mut extra = counterexample;
    extra.prefix[0].transition = extra.prefix[0]
        .transition
        .clone()
        .carrying(Some(displacing.clone()));
    for (step, shaped) in [(1, missing), (3, first), (0, extra)] {
        let Err(ReplayRefusal::ModelTrace(refusal)) = case.replay("P", shaped) else {
            panic!("a misplaced send record refuses");
        };
        assert_eq!(*refusal, ModelTraceRefusal::SendRecordShape { step });
        assert_eq!(
            (refusal.code(), refusal.cause()),
            (Code::InvalidRuntimeInput, "invalid-value")
        );
    }
}

/// FR-217-AC-3 (TC-662): a deadlock envelope whose blocked list drops
/// `right` settles `inconclusive`, `ReplayParity`, as does one whose prefix
/// runs on to s6, which holds no live instance.
#[trace("TC-662", "FR-217-AC-3")]
#[test]
fn a_protocol_replay_recomputes_the_blocked_threads() {
    let protocol_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut protocol_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&protocol_output_limits);

    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let outcome = case.deadlock("Fill");
    let ModelCheckOutcome::Violated {
        counterexample,
        stats,
    } = &outcome
    else {
        panic!("a violation");
    };
    let mut parity = |payload: TemporalCounterexample<ProtocolTransition>| {
        let record = case.settle(
            "Fill",
            ModelCheckOutcome::Violated {
                counterexample: Box::new(payload),
                stats: *stats,
            },
            &mut protocol_output_owner,
        );
        assert!(
            matches!(
                record.value(),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
            ),
            "{record:?}"
        );
    };
    let mut dropped = counterexample.as_ref().fixture_copy();
    dropped
        .blocked
        .retain(|thread| thread.path != branch("right"));
    parity(dropped);
    // s0 to s6 through `B` first, recorded with its state keys.
    let subject = case.subject("Fill");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let mut prefix = Vec::new();
    let mut at = 0;
    for wanted in [1, 3, 4, 5, 6] {
        let (transition, _) = reached[at]
            .steps
            .iter()
            .find(|(_, next)| *next == wanted)
            .expect("an edge");
        let (_, state_key) = system
            .state_key(
                &reached[wanted].state,
                &crate::route::TestRoot::new().exec(),
            )
            .expect("a key");
        prefix.push(ModelStep {
            transition: transition.clone(),
            post_state: state_key,
            delay: None,
        });
        at = wanted;
    }
    let mut finished = counterexample.as_ref().fixture_copy();
    finished.prefix = prefix;
    finished.blocked = Vec::new();
    parity(finished);
}

/// Part of FR-211-AC-1 (TC-656): `Fill` checks and compiles with no
/// `terminal` member, with `terminal when` a predicate over `k.v` and with
/// `terminal any`. A second `terminal` member refuses
/// `ambiguous_declaration`/`ambiguous-name`, and a `terminal when` predicate
/// that reads binder `a` refuses `missing_declaration`/`missing-name`, as
/// FR-104 refuses a non-state read in an invariant. Not covered: the three
/// packages' pairwise different identities.
#[test]
fn fill_checks_under_each_terminal_form() {
    for form in ["", "terminal when { k.v = 1 };", "terminal any;"] {
        let body = fill_unit("self.v = 0", form);
        package(&body);
    }
    let refusal = |members: &str| {
        let refusal = compiled(&fill_unit("self.v = 0", members))
            .err()
            .unwrap_or_else(|| panic!("{members} refuses"));
        (
            refusal.code(),
            refusal.cause().map(str::to_owned),
            refusal.to_string(),
        )
    };
    let (code, cause, message) = refusal("terminal any; terminal when { k.v = 1 };");
    assert_eq!(
        (code, cause.as_deref()),
        (Code::AmbiguousDeclaration, Some("ambiguous-name")),
        "{message}"
    );
    let (code, cause, message) = refusal("terminal when { a = a };");
    assert_eq!(
        (code, cause.as_deref()),
        (Code::MissingDeclaration, Some("missing-name")),
        "{message}"
    );
}

/// The protocol `P` with `run` over `contracts` whose `BumpPost` is
/// `post_body`, from `c.v = value`.
fn bump_case(post_body: &str, run: &str, value: i64) -> Case {
    let contracts = contracts("self.v = 0").replace(
        "post BumpPost using v on M::Cell::bump { self.v - pre(self.v) >= 1 }",
        &format!("post BumpPost using v on M::Cell::bump {{ {post_body} }}"),
    );
    Case::new(&(contracts + &protocol("P", "", run, "d")), &[value])
}

/// Part of FR-215-AC-2 (TC-660): for the attempt `bump()` of FR-206-AC-2
/// the successor model states and FR-120 transition identities
/// `ProtocolSystem` gives equal those `ModelSystem` gives. A postcondition
/// the evaluator finds undefined records `ContractUndetermined` and the
/// model check ends UE-6's undefined-evaluation counterexample at the
/// contract; an undefined binder constraint records
/// `ProtocolExpressionUndetermined` and ends one at the attempt's node (the
/// protocol locus of ADR-027 TS-4). Not covered: a postcondition the
/// evaluator refuses, neither undefined nor incomplete, which settles V-6
/// `UndecidedSuccessor`; no fixture of this suite yields such an
/// evaluation.
#[test]
fn an_undefined_contract_or_constraint_ends_an_undefined_evaluation() {
    let run = |constraint: &str| {
        format!(
            "sequence Main {{ {} }}",
            attempt("X", "bump", "BumpPost", "x", constraint)
        )
    };
    let decided = bump_case("self.v - pre(self.v) >= 1", &run("true"), 0);
    let subject = decided.subject("P");
    let system = sc_system(&subject);
    let stepped: BTreeSet<(String, i64)> = system
        .successors(
            &system
                .try_initial(&mut crate::route::TestRoot::new().exec())
                .expect("initial states settle")[0],
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("expands")
        .successors
        .iter()
        .map(|(transition, state)| {
            let application = transition.application().expect("an application");
            (format!("{application:?}"), v(state.model(), "c"))
        })
        .collect();
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admits");
    let direct: BTreeSet<(String, i64)> = model
        .successors(
            &model
                .try_initial(&mut crate::route::TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")[0],
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("expands")
        .successors
        .iter()
        .filter(|(transition, _)| transition.operation().contains("Cell/bump"))
        .map(|(transition, state)| (format!("{transition:?}"), v(state, "c")))
        .collect();
    assert_eq!(stepped, direct);
    assert!(!stepped.is_empty());

    let undefined_at = |case: &Case| {
        let counterexample = violated(&case.deadlock("P"));
        let CounterexampleKind::UndefinedEvaluation(undefined) = counterexample.kind else {
            panic!("{counterexample:?}");
        };
        undefined.site.locus
    };
    // The postcondition divides by zero at the post-state `c.v = 2`.
    let kernel_case = |post_body: &str, constraint: &str, value: i64| {
        let contracts = contracts("self.v = 0").replace(
            "post BumpPost using v on M::Cell::bump { self.v - pre(self.v) >= 1 }",
            &format!("post BumpPost using v on M::Cell::bump {{ {post_body} }}"),
        );
        Case::with_kernel_remainder(
            &(contracts + &protocol("P", "", &run(constraint), "d")),
            &[value],
        )
    };
    let post = kernel_case("q(2 - self.v) >= 0", "true", 0);
    let subject = post.subject("P");
    let system = sc_system(&subject);
    let findings = system
        .successors(
            &system
                .try_initial(&mut crate::route::TestRoot::new().exec())
                .expect("initial states settle")[0],
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("expands")
        .findings;
    assert!(
        findings
            .iter()
            .any(|finding| matches!(finding, ModelFinding::ContractUndetermined { .. })),
        "{findings:?}"
    );
    assert_eq!(
        undefined_at(&post),
        UndefinedLocus::Contract("BumpPost".to_owned())
    );

    // The constraint divides by zero at the pre-state `c.v = 2`.
    let constraint = kernel_case("self.v - pre(self.v) >= 1", "q(2 - k.v) >= 0", 2);
    let subject = constraint.subject("P");
    let system = sc_system(&subject);
    let findings = system
        .successors(
            &system
                .try_initial(&mut crate::route::TestRoot::new().exec())
                .expect("initial states settle")[0],
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("expands")
        .findings;
    assert!(
        findings.iter().any(|finding| matches!(
            finding,
            ModelFinding::ProtocolExpressionUndetermined { node, .. } if node == "Main/X"
        )),
        "{findings:?}"
    );
    assert_eq!(
        undefined_at(&constraint),
        UndefinedLocus::Protocol("Main/X".to_owned())
    );
}

/// Part of FR-206-AC-3 (TC-651): `outstanding cancel` cancels a running
/// branch together with every thread it forked. `b` forks the inner
/// `parallel Q`; once `a` completes, `join any [a, b]` cancels `b`, after
/// which neither of `Q`'s attempts is enabled and only the root is left.
#[test]
fn a_cancelled_branch_takes_the_threads_it_forked_with_it() {
    let inner = format!(
        "sequence Inner {{ parallel Q {{ branch c {} branch d {} }} join all [c, d]; }}",
        touch("TY"),
        touch("TZ")
    );
    let run = parallel(
        &[("a", touch("TX")), ("b", inner)],
        "join any [a, b] outstanding cancel",
    );
    let case = p_case(&run, 0);
    let subject = case.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let mut joined = 0;
    for state in &reached {
        for (transition, next) in &state.steps {
            if transition.kind() != StepKind::Join || transition.node() != Some("Main/Both") {
                continue;
            }
            joined += 1;
            let after = &reached[*next];
            let threads = system.threads(&after.state).expect("threads");
            assert_eq!(
                threads
                    .iter()
                    .map(|thread| &thread.path)
                    .collect::<Vec<_>>(),
                vec![&root()],
                "{threads:?}"
            );
            assert!(after.steps.iter().all(|(step, _)| {
                step.kind() != StepKind::Attempt
                    || !step
                        .node()
                        .is_some_and(|node| node.ends_with("/TY") || node.ends_with("/TZ"))
            }));
        }
    }
    // `a` completes before, between or after any of `b`'s inner steps.
    assert!(joined > 1, "{joined}");
}

/// FR-206-AC-9 (TC-651): `Outer`'s `join any [a] outstanding cancel` while
/// `a` has completed, `b` rests at `Inner`'s `join any [x, y] outstanding
/// continue` and `x` and `y` are running. The `join(Outer)` step cancels
/// `b`, `x` and `y` and settles `Inner`, so only the root is left, and in
/// no state after it is `X1`, `Y1` or `After` enabled.
#[trace("TC-651", "FR-206-AC-9")]
#[test]
fn an_outer_join_cancels_a_branch_resting_at_an_inner_join_and_its_running_branches() {
    use ProtocolThreadDisposition::{Completed, Running};
    let inner = format!(
        "sequence Seq {{ parallel Inner {{ branch x {} branch y {} }} \
         join any [x, y] outstanding continue; {} }}",
        touch("X1"),
        touch("Y1"),
        attempt("After", "touch", "TouchPre", "tail", "true")
    );
    let run = parallel(
        &[("a", touch("Fast")), ("b", inner)],
        "join any [a] outstanding cancel",
    );
    let case = p_case(&run, 0);
    let subject = case.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let b = branch("b");
    let mut cancelled_from_inner_join = 0;
    for state in &reached {
        let threads = system.threads(&state.state).expect("threads");
        let under_b_running = threads
            .iter()
            .filter(|thread| {
                thread.path != b && b.is_prefix_of(&thread.path) && thread.disposition == Running
            })
            .count();
        let at_inner_join = threads
            .iter()
            .any(|thread| thread.path == b && thread.rest_point.kind == RestKind::Join);
        let a_completed = threads
            .iter()
            .any(|thread| thread.path == branch("a") && thread.disposition == Completed);
        if !(a_completed && at_inner_join && under_b_running == 2) {
            continue;
        }
        let Some((_, next)) = state.steps.iter().find(|(transition, _)| {
            transition.kind() == StepKind::Join && transition.node() == Some("Main/Both")
        }) else {
            continue;
        };
        cancelled_from_inner_join += 1;
        let after_join = system.threads(&reached[*next].state).expect("threads");
        assert_eq!(
            after_join
                .iter()
                .map(|thread| &thread.path)
                .collect::<Vec<_>>(),
            vec![&root()],
            "{after_join:?}"
        );
        let mut pending = vec![*next];
        let mut seen = BTreeSet::new();
        while let Some(at) = pending.pop() {
            if !seen.insert(at) {
                continue;
            }
            let threads = system.threads(&reached[at].state).expect("threads");
            assert!(
                threads.iter().all(|thread| thread.path == root()),
                "only the root is left: {threads:?}"
            );
            for (step, after) in &reached[at].steps {
                assert!(
                    !step.node().is_some_and(|node| ["/X1", "/Y1", "/After"]
                        .iter()
                        .any(|ending| node.ends_with(ending))),
                    "{step:?}"
                );
                pending.push(*after);
            }
        }
    }
    assert!(cancelled_from_inner_join > 0);
}

/// FR-215's requires-bound pre-check over a replayed protocol subject: a
/// `finish` binder of the unbounded type `Integer` refuses the check
/// `RequiresBound`, and the replay of a counterexample over the same subject
/// refuses `invalid_runtime_input`/`invalid-value` with the typed
/// `RequiresBound`, not an internal fault.
#[test]
fn a_replay_over_an_unbounded_protocol_subject_refuses_requires_bound() {
    let unbounded = Case::new(
        &(contracts("self.v = 0")
            + &protocol("Fill", "", &crate::fill::fill_run(), "d = 0")
                .replace("(d: Boolean)", "(d: Integer)")),
        &[0],
    );
    let refusal = check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: unbounded.subject("Fill"),
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("the finish binder is unbounded");
    assert!(
        matches!(refusal, ModelCheckRefusal::RequiresBound(_)),
        "{refusal:?}"
    );
    let bounded = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let payload = violated(&bounded.deadlock("Fill"));
    let Err(ReplayRefusal::ModelTrace(refusal)) = unbounded.replay("Fill", payload) else {
        panic!("the replay refuses");
    };
    assert!(
        matches!(&*refusal, ModelTraceRefusal::NotSimulated(cause)
            if matches!(**cause, NotSimulated::RequiresBound(_))),
        "{refusal:?}"
    );
    assert_eq!(
        (refusal.code(), refusal.cause()),
        (Code::InvalidRuntimeInput, "invalid-value")
    );
}

/// FR-215-AC-6: through `analyze_items`, a protocol item with an unbounded
/// root beside an unbound symbolic capacity settles `unsupported` with the
/// `RequiresBound` of `check_protocol` kept in the payload, its domains and
/// capacities unchanged.
#[trace("TC-660", "FR-215-AC-6")]
#[test]
fn the_analyzer_record_keeps_the_typed_requires_bound_of_a_protocol_item() {
    use crate::derived_request_support::items_of_kind;
    use fsl_analyze::analyze::{
        analyze_items, derived_protocol_item, AnalysisSettlement, DispositionKind, Engines,
        Payload, ProtocolItem,
    };

    let case = Case::new(
        &capacity_case("symbolic(Bound)", false)
            .body
            .replace("(d: Boolean) { d }", "(d: Integer) { d = 0 }"),
        &[0],
    );
    let ModelCheckRefusal::RequiresBound(expected) = check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: case.subject("P"),
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("an unbound capacity and an unbounded root are not explored") else {
        panic!("requires-bound");
    };
    assert!(
        expected.domains.is_some(),
        "the Integer finish is unbounded"
    );
    assert_eq!(expected.capacities.len(), 1);

    let (protocol, protocol_facts) = protocol_of(case.checked.checker_record(), "P");
    let occurrence = protocol_anchor(&case.checked, "P").1;
    let subject = case.subject("P");
    let models: Vec<_> = subject
        .memory
        .parallels()
        .iter()
        .map(|resolved| (resolved.parallel.clone(), resolved.model))
        .collect();
    let items = [ProtocolTemporalItem {
        occurrence: &occurrence,
        subject: &subject.protocol,
        protocol,
        facts: protocol_facts,
        models: &models,
        non_atomic_access: false,
    }];
    let written = protocol_request(&items);
    let [(derived, obligation)] = &items_of_kind(&written, ItemKind::DeadlockFreedom)[..] else {
        panic!("one deadlock-freedom item");
    };
    let item = ProtocolItem {
        value: crate::route::value_limits(),
        request: ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: case.subject("P"),
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
        certificate: Some(fsl_analyze::model_check::protocol_certificate_request(
            case.subject("P"),
            &crate::route::TestRoot::new().exec(),
            &[],
            ModelCheckItem::DeadlockFreedom,
            None,
            None,
            None,
            None,
        )
        .expect("certificate request stays within route bounds")
        .expect("the protocol item names its package")),
        engines: Default::default(),
        replay: Some(Err(ReplayRefusal::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "test",
                "refused-item-replay-not-demanded",
            ),
        ))),
        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
    };
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    let records = analyze_items(
        &Engines::fsl().expect("the layer-A manifests register"),
        vec![derived_protocol_item(derived, obligation, item).expect("the run")],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    let AnalysisSettlement::Disposed(disposed) = &records[0].settlement else {
        panic!("expected a disposition");
    };
    assert_eq!(disposed.kind, DispositionKind::Unsupported);
    assert_eq!(
        disposed
            .diagnostic
            .as_ref()
            .map(|diagnostic| diagnostic.code.to_string()),
        Some("unsupported_projection/unbounded-extent".to_owned())
    );
    let Some(Payload::Unbounded {
        bound: Some(actual),
        ..
    }) = disposed
        .diagnostic
        .as_ref()
        .map(|diagnostic| &diagnostic.payload)
    else {
        panic!("the payload keeps the requires-bound: {disposed:?}");
    };
    assert_eq!(**actual, expected);
}
