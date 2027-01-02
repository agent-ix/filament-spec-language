// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-213 (TC-658): interval operators over a protocol subject measure
//! distance in counted steps (ADR-027 PB-2, PB-3).
//!
//! ADR-027 §7's repaired `Fill` (`TwoPre: self.v <= 1`) and §7.1's `Pay`
//! (`bal` is `Cell.v`, see `crate::protocol_compensation`) are read as
//! behaviours of `ProtocolSystem<Sc>`: the evaluator reads each position's
//! atom through the state and each step's `counts` flag, and EN-1 checks the
//! same claim forms on the product with the claim's counted monitor.

use crate::fill::CellStarts as _;
use crate::protocol_counted_support::tp3;
use crate::route::TestRoot;
use crate::shared_world::ModelDocuments;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::ProtocolItem;
use fsl_analyze::model_check::{
    check_model, check_protocol, check_protocol_with_cycle_reads, inject_spill_failure_once,
    FingerprintBits, FingerprintOptions, FingerprintSeed, ModelCheckRefusal, ModelCheckRequest,
    ProtocolCheckRequest,
};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters, ProtocolSubject};
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimState, ModelSystem};
use fsl_eval::simulation::protocol::{
    CycleReads, EffectReads, PositionAnchor, ProtocolState, ProtocolSystem, ProtocolTransition, Sc,
    StepKind,
};
use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
use fsl_eval::temporal::{
    evaluate_at, AtomReading, LetterStop, TemporalLetters, TemporalOutcome, TemporalPosition,
    TemporalTrace,
};
use fsl_package::CheckedPackage;
use fsl_replay::{
    check_protocol_closure, check_protocol_components, settle_protocol_check, CertificateLocus,
    CertificateRejection, CertificateRule, Certification, ClauseIdentity, ClosureCertificate,
    IncompleteCause, ModelCheckItem, ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome,
    ModelCheckRecord, ModelTraceSubject, ProductStateRef, ProofBasis, ProofCertificate,
    ProtocolTraceSubject, ReplayLimits, ReplayRefusal, ResultLabel, TemporalCertificateCheck,
    TemporalCounterexample, TerminalValue,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};

use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;

use crate::fill::{
    attempt, contracts, document, fill_unit, instance, model_subject, package, protocol, reachable,
    sc_system, subject, unit_text, universe, v, Reached,
};
use crate::model_settle_support::{envelope_at, request};
use crate::protocol_compensation::pay;

pub(crate) fn assert_protocol_holds_fields(
    actual: &ModelCheckOutcome<ProtocolTransition>,
    expected: &ModelCheckOutcome<ProtocolTransition>,
) {
    match (actual, expected) {
        (
            ModelCheckOutcome::Holds {
                certificate: ac,
                stats: ast,
            },
            ModelCheckOutcome::Holds {
                certificate: ec,
                stats: est,
            },
        ) => {
            assert_eq!(ac, ec);
            assert_eq!(ast, est);
        }
        (actual, expected) => panic!("both fixture outcomes must hold: {actual:?}, {expected:?}"),
    }
}

pub(crate) fn assert_protocol_certificate_fields(
    actual: TemporalCertificateCheck,
    expected: TemporalCertificateCheck,
) {
    match (actual, expected) {
        (
            TemporalCertificateCheck::Rejected(actual),
            TemporalCertificateCheck::Rejected(expected),
        ) => {
            assert_eq!(actual.rule, expected.rule);
            match (actual.at, expected.at) {
                (
                    CertificateLocus::ProductState(actual),
                    CertificateLocus::ProductState(expected),
                ) => assert_eq!(actual, expected),
                (actual, expected) => {
                    panic!("expected the complete product locus: {actual:?}, {expected:?}")
                }
            }
        }
        (
            TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop: actual }),
            TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop: expected }),
        ) => {
            assert_eq!(actual.setting, expected.setting);
            assert_eq!(actual.bound, expected.bound);
            assert_eq!(actual.needed, expected.needed);
        }
        (actual, expected) => panic!("checker metadata variants differ: {actual:?}, {expected:?}"),
    }
}

/// A claim over `k: M::Cell`, `on origin`, under event-position
/// false-extension.
pub(crate) fn claim(formula: &str) -> String {
    format!(
        "temporal Claim using tb over (k: M::Cell) clock \"model-steps\" on origin \
         {{ {formula} }}\n"
    )
}

/// `body` from one initial snapshot, `c.v = 0`, with its checked package.
pub(crate) struct Case {
    pub(crate) body: String,
    pub(crate) documents: ModelDocuments,
    pub(crate) initial: Vec<DocumentRef>,
    pub(crate) checked: CheckedPackage,
    pub(crate) temporal_clock_selections: Vec<fsl_package::TemporalClockSelection>,
}

impl Case {
    pub(crate) fn new(body: &str) -> Self {
        let mut documents = crate::fill::documents();
        let initial = vec![documents.start("s0", &[("c", 0)])];
        let checked = package(body);
        let temporal_clock_selections = crate::fill::tcb_01_event_position_selection(&checked);
        Self {
            body: body.to_owned(),
            documents,
            initial,
            checked,
            temporal_clock_selections,
        }
    }

    pub(crate) fn subject(&self, protocol: &str) -> ProtocolSubject<'_> {
        subject(
            &self.checked,
            &self.documents,
            self.initial.clone(),
            protocol,
            "c",
        )
    }

    pub(crate) fn clause(&self) -> &CheckedTemporalClause {
        self.checked.checked().temporal_clauses()[0].clause()
    }

    /// EN-1 over `protocol`'s claim, read through `letters`.
    pub(crate) fn check(
        &self,
        protocol: &str,
        letters: &dyn ModelLetters,
    ) -> ModelCheckOutcome<ProtocolTransition> {
        self.check_with_spill(protocol, letters, None)
    }

    pub(crate) fn check_checked(&self, protocol: &str) -> ModelCheckOutcome<ProtocolTransition> {
        let root = TestRoot::new();
        let mut exec = root.exec();
        let model = fsl_eval::simulation::model::ModelSystem::new(
            self.subject(protocol).model.simulation,
            &mut exec,
        )
        .expect("the protocol model is admitted");
        let letters = model
            .clause_letters(&self.checked.checked().temporal_clauses()[0], &exec)
            .expect("the protocol clause has a C4 reader");
        self.check(protocol, &letters)
    }

    fn check_with_spill(
        &self,
        protocol: &str,
        letters: &dyn ModelLetters,
        spill_memory_ceiling_bytes: Option<u64>,
    ) -> ModelCheckOutcome<ProtocolTransition> {
        let root = TestRoot::new();
        let mut exec = root.exec();
        let model = (self.clause().property_form()
            == Some(filament_semantic_value::fairness::PropertyForm::Liveness)
            && letters.prepared_clause().is_none())
        .then(|| {
            fsl_eval::simulation::model::ModelSystem::new(
                self.subject(protocol).model.simulation,
                &mut exec,
            )
            .expect("the protocol model is admitted")
        });
        let checked = model.as_ref().map(|model| {
            model
                .clause_letters(&self.checked.checked().temporal_clauses()[0], &exec)
                .expect("the protocol clause has a C4 reader")
        });
        let letters: &dyn ModelLetters = checked.as_ref().map_or(letters, |letters| letters);
        check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes,
                workers: 1,
                temporal_clock_selections: &self.temporal_clock_selections,
                subject: self.subject(protocol),
                item: ModelCheckItem::Clause {
                    clause: self.clause(),
                    letters,
                },
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut exec,
        )
        .expect("the protocol subject checks")
    }

    /// FR-127's label of `outcome`, its counterexample replayed by FR-217.
    pub(crate) fn label(
        &self,
        protocol: &str,
        letters: &dyn ModelLetters,
        outcome: ModelCheckOutcome<ProtocolTransition>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> ResultLabel {
        self.record(protocol, letters, outcome, output_owner)
            .label()
    }

    /// FR-127's record of `outcome`, its counterexample replayed by FR-217.
    pub(crate) fn record(
        &self,
        protocol: &str,
        letters: &dyn ModelLetters,
        outcome: ModelCheckOutcome<ProtocolTransition>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> ModelCheckRecord<ProtocolTransition> {
        let unit = unit_text(&self.body).into_bytes();
        let node = &self.checked.checked().temporal_clauses()[0];
        let clause_node = node.identity().clone();
        let occurrence = OccurrenceKey::new(clause_node.clone(), node.claim().clone());
        let replay = crate::model_settle_support::source_trace_data(
            &self.checked,
            &unit,
            clause_node,
            occurrence,
            &self.temporal_clock_selections,
        );
        settle_protocol_check(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: &protocol_request_with_provision(
                    self,
                    self.subject(protocol),
                    ModelCheckItem::Clause {
                        clause: self.clause(),
                        letters,
                    },
                    None,
                    None,
                    None,
                    None,
                ),
                clocks: fsl_replay::SettlementClockSelection::Configured(
                    self.temporal_clock_selections.clone(),
                ),
                replay: Ok(replay),
            },
            output_owner,
            &mut TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds")
    }
}

fn protocol_request_with_provision<'a>(
    case: &'a Case,
    subject: ProtocolSubject<'a>,
    item: ModelCheckItem<'a>,
    max_store_buffer: Option<u64>,
    max_messages: Option<u64>,
    max_live_instances: Option<u64>,
    claim: Option<&'a OccurrenceKey>,
) -> fsl_replay::ProtocolCertificateRequest<'a> {
    let root = TestRoot::new();
    let exec = root.exec();
    let request = fsl_analyze::model_check::protocol_certificate_request(
        subject,
        &exec,
        &case.temporal_clock_selections,
        item,
        max_store_buffer,
        max_messages,
        max_live_instances,
        claim,
    )
    .expect("the protocol certificate route remains bounded")
    .expect("the protocol item names its package");
    crate::model_intake_support::with_protocol_certificate_provision(
        request,
        &case.checked,
        &case.temporal_clock_selections,
    )
}

/// FR-126-AC-34 (TC-3245): the temporal-satisfaction EN-1 route preserves
/// exact and fingerprinted violation replay when both retained indexes spill.
#[trace("FR-126-AC-34", "TC-3245")]
#[test]
fn protocol_en1_spill_preserves_temporal_violation_replay() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let seed = FingerprintSeed::from_hex(&"ac".repeat(32)).expect("valid fingerprint seed");
    let mut run = |fingerprint, spill_memory_ceiling_bytes| {
        let case = repaired_fill("eventually[0,1] holds(k.v = 3)");
        let letters = CellV(|value| value == 3);
        let outcome = check_protocol(
            ProtocolCheckRequest {
                fingerprint,
                spill_memory_ceiling_bytes,
                workers: 1,
                temporal_clock_selections: &case.temporal_clock_selections,
                subject: case.subject("Fill"),
                item: ModelCheckItem::Clause {
                    clause: case.clause(),
                    letters: &letters,
                },
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut TestRoot::new().exec(),
        )
        .expect("protocol check");
        let stats = outcome.stats();
        assert!(
            matches!(outcome, ModelCheckOutcome::Violated { .. }),
            "the producer returns its temporal violation"
        );
        let record = case.record("Fill", &letters, outcome, &mut protocol_owner);
        let label = record.label();
        let counterexample = record
            .into_counterexample()
            .expect("settlement retains the original counterexample");
        (counterexample, stats, label)
    };

    let (exact_counterexample, exact_stats, exact_label) = run(None, None);
    let (spilled_counterexample, spilled_stats, exact_spilled_label) = run(None, Some(1024));
    assert_eq!(spilled_counterexample, exact_counterexample);
    assert_eq!(spilled_stats.product_states, exact_stats.product_states);
    assert_eq!(spilled_stats.product_edges, exact_stats.product_edges);
    assert_eq!(spilled_stats.depth, exact_stats.depth);
    assert_eq!(exact_spilled_label, exact_label);

    let fingerprint = Some(FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed,
    });
    let (fingerprinted_counterexample, fingerprinted_stats, fingerprinted_label) =
        run(fingerprint, None);
    let (
        spilled_fingerprinted_counterexample,
        spilled_fingerprinted_stats,
        fingerprinted_spilled_label,
    ) = run(fingerprint, Some(1024));
    assert_eq!(
        spilled_fingerprinted_counterexample,
        fingerprinted_counterexample
    );
    assert_eq!(
        spilled_fingerprinted_stats.product_states,
        fingerprinted_stats.product_states
    );
    assert_eq!(
        spilled_fingerprinted_stats.product_edges,
        fingerprinted_stats.product_edges
    );
    assert_eq!(fingerprinted_label, exact_label);
    assert_eq!(fingerprinted_spilled_label, exact_label);
}

/// FR-126-AC-35 (TC-3245): storage faults on the temporal EN-1 route retain
/// their typed store, operation and category.
#[trace("FR-126-AC-35", "TC-3245")]
#[test]
fn protocol_en1_spill_storage_failure_is_typed() {
    let case = repaired_fill("eventually[0,1] holds(k.v = 3)");
    let letters = CellV(|value| value == 3);
    inject_spill_failure_once("seen-set", "write");
    let refusal = check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: Some(1024),
            workers: 1,
            temporal_clock_selections: &case.temporal_clock_selections,
            subject: case.subject("Fill"),
            item: ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &mut TestRoot::new().exec(),
    )
    .expect_err("the injected spill failure refuses the EN-1 run");
    let ModelCheckRefusal::SpillStorage(error) = refusal else {
        panic!("typed spill failure: {refusal:?}");
    };
    assert_eq!(error.store, "seen-set");
    assert_eq!(error.operation, "write");
    assert_eq!(error.category, "other");
}

/// FR-126-AC-34 (TC-3245): a ceiling below the minimum retained working set
/// stops the EN-1 route with its configured value.
#[trace("FR-126-AC-34", "TC-3245")]
#[test]
fn protocol_en1_spill_stops_below_the_minimum_ceiling() {
    let case = repaired_fill("eventually[0,1] holds(k.v = 3)");
    let letters = CellV(|value| value == 3);
    let outcome = check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: Some(32),
            workers: 1,
            temporal_clock_selections: &case.temporal_clock_selections,
            subject: case.subject("Fill"),
            item: ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &mut TestRoot::new().exec(),
    )
    .expect("a low spill ceiling is a typed stopped outcome");
    assert!(matches!(
        outcome,
        ModelCheckOutcome::Stopped { stop, .. }
            if stop.setting == Some(fsl_replay::ModelCheckLimit::SpillMemoryBytes.setting())
            && stop.bound == Some(32)
    ));
}

#[trace("TC-3245", "FR-126-AC-33", "FR-126-AC-34")]
#[test]
fn spill_search_parity_for_a_counted_protocol_clause() {
    let case = repaired_fill("eventually[0,2] holds(k.v >= 2)");
    let letters = CellV(at_least_two);
    crate::model_settle_support::search::assert_protocol(
        || case.subject("Fill"),
        &case.temporal_clock_selections,
        ModelCheckItem::Clause {
            clause: case.clause(),
            letters: &letters,
        },
    );
}

/// Deadlock freedom uses the same exact and seeded searches at either ceiling.
#[trace(
    "FSpec-FR-331-AC-75",
    "FSpec-FR-331-AC-76",
    "FR-126-AC-33",
    "FR-126-AC-34",
    "TC-3245"
)]
#[test]
fn protocol_en1_deadlock_spill_preserves_certificate_and_seeded_attempts() {
    let case = repaired_fill("eventually[0,1] holds(k.v = 3)");
    crate::model_settle_support::search::assert_protocol(
        || case.subject("Fill"),
        &case.temporal_clock_selections,
        ModelCheckItem::DeadlockFreedom,
    );
}

impl Case {
    /// The `temporal-satisfaction` request item EN-1 runs over `protocol`'s
    /// claim; its replay is for a claim that holds, so it is never called.
    fn protocol_item<'a>(
        &'a self,
        protocol: &str,
        letters: &'a dyn ModelLetters,
    ) -> ProtocolItem<'a> {
        let root = TestRoot::new();
        let exec = root.exec();
        let item = || ModelCheckItem::Clause {
            clause: self.clause(),
            letters,
        };
        ProtocolItem {
            clocks: fsl_replay::SettlementClockSelection::Configured(
                self.temporal_clock_selections.clone(),
            ),
            request: ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &self.temporal_clock_selections,
                subject: self.subject(protocol),
                item: item(),
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            certificate: Some(
                fsl_analyze::model_check::protocol_certificate_request(
                    self.subject(protocol),
                    &exec,
                    &self.temporal_clock_selections,
                    item(),
                    None,
                    None,
                    None,
                    None,
                )
                .expect("the protocol certificate route remains bounded")
                .expect("the protocol item names its package"),
            ),
            engines: Default::default(),
            value: crate::route::value_limits(),
            replay: Some(Err(ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            ))),
        }
    }
}

impl Case {
    /// [`Self::protocol_item`] with the production replay of FR-217 behind
    /// it, so a refutation settles `refuted` through `analyze_items`.
    fn replaying_protocol_item<'a>(
        &'a self,
        protocol: &'a str,
        letters: &'a dyn ModelLetters,
    ) -> ProtocolItem<'a> {
        let mut item = self.protocol_item(protocol, letters);
        let unit = unit_text(&self.body).into_bytes();
        let node = &self.checked.checked().temporal_clauses()[0];
        let clause_node = node.identity().clone();
        let occurrence = OccurrenceKey::new(clause_node.clone(), node.claim().clone());
        item.replay = Some(Ok(crate::model_settle_support::source_trace_data(
            &self.checked,
            &unit,
            clause_node,
            occurrence,
            &self.temporal_clock_selections,
        )));
        item
    }
}

/// FR-281 over a protocol subject: the refuted `Fill` clause settles through
/// `analyze_items` with its one counterexample, the replayed protocol
/// `TemporalCounterexample`, written as FR-433 gives it: the model-check
/// members, the `subject` naming the protocol and its `over` reference, steps
/// carrying protocol transition identities, and `max_live_instances`.
#[trace("TC-770", "FR-286-AC-14")]
#[test]
fn a_refuted_protocol_clause_carries_its_spelled_counterexample() {
    use fsl_analyze::analyze::{analyze_items, protocol_item, split_records, Engines};
    use fsl_foundation::RequestIndex;
    use fsl_replay::TerminalValue;

    let case = repaired_fill("eventually[0,1] holds(k.v = 3)");
    let letters = CellV(|value| value == 3);
    let item = protocol_item(
        RequestIndex::new(0),
        case.replaying_protocol_item("Fill", &letters),
    )
    .expect("a clause run");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().expect("the linked engines register"),
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    let (terminals, found) = split_records(records, &case.checked, &TestRoot::new().exec());
    assert!(matches!(
        (terminals[0].value()).native_value(),
        TerminalValue::Refuted
    ));
    let [found] = found.as_slice() else {
        panic!("one counterexample: {found:?}");
    };
    let wire = found
        .wire
        .as_ref()
        .expect("a protocol counterexample is spelled");
    assert_eq!(wire["trace"], "model");
    assert_eq!(wire["kind"], "formula");
    assert_eq!(wire["subject"]["type"], "protocol-subject");
    assert_eq!(wire["subject"]["protocol"], "Fill");
    assert_eq!(wire["subject"]["over"]["type"], "reference");
    // `Fill` activates `on origin`, so no instance budget applies (FR-433).
    assert!(wire.get("max_live_instances").is_none());
    assert!(wire.get("blocked").is_none());
    let steps = wire["prefix"].as_array().expect("steps");
    assert!(!steps.is_empty());
    for step in steps {
        assert_eq!(step["transition"]["type"], "protocol-transition");
        assert!(step["post_state"]["key"].is_string());
    }
}

/// FSL FR-507 (TC-1302): a protocol clause item is a `temporal-trace` claim
/// (its clause is a `temporal_clause` node, FSpec FR-290), so
/// `temporal-satisfaction` applies and EN-1 settles it; read as a `protocol`
/// claim, `analyze` would refuse it `inapplicable-kind`.
#[test]
fn a_protocol_clause_item_is_settled_by_en1_not_refused() {
    use fsl_analyze::analyze::{analyze_items, protocol_item, Engines};
    use fsl_foundation::RequestIndex;

    let case = repaired_fill("eventually[0,2] holds(k.v >= 2)");
    let letters = CellV(at_least_two);
    let item = protocol_item(RequestIndex::new(0), case.protocol_item("Fill", &letters))
        .expect("a clause run");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &Engines::fsl().expect("the linked engines register"),
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    assert!(
        matches!(
            record.settlement,
            fsl_analyze::analyze::AnalysisSettlement::Terminal(_)
        ),
        "{:?}",
        record.settlement
    );
}

/// The claim's one atom, a predicate of the bound cell's `v`.
pub(crate) struct CellV(pub(crate) fn(i64) -> bool);

/// The checker reads the protocol claim from its package, so producer
/// letters that call every state safe cannot certify `v = 0` after Fill
/// changes it. The nonnegative invariant remains an honest control.
#[trace("FR-338-AC-1")]
#[test]
fn protocol_closure_rejects_the_producers_lying_letters() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let letters = CellV(|_| true);
    for (formula, expected) in [
        ("always[0,2] holds(k.v = 0)", false),
        ("always[0,2] holds(k.v >= 0)", true),
    ] {
        let case = repaired_fill(formula);
        let outcome = case.check("Fill", &letters);
        let ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Closure(certificate),
            ..
        } = &outcome
        else {
            panic!("the producer's letters write a closure: {outcome:?}");
        };
        let request = protocol_request_with_provision(
            &case,
            case.subject("Fill"),
            ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            None,
            None,
            None,
            None,
        );
        let checked = check_protocol_closure(
            &request,
            certificate,
            &ModelCheckLimits::default(),
            &mut TestRoot::new().exec(),
        )
        .expect("the package's own subject admits");
        if expected {
            assert!(matches!(checked, TemporalCertificateCheck::Accepted));
            assert_eq!(
                case.record("Fill", &letters, outcome, &mut protocol_owner)
                    .label(),
                ResultLabel::Proved
            );
        } else {
            assert!(
                matches!(
                    checked,
                    TemporalCertificateCheck::Rejected(CertificateRejection {
                        rule: CertificateRule::BadState,
                        ..
                    })
                ),
                "{checked:?}"
            );
            assert_ne!(
                case.record("Fill", &letters, outcome, &mut protocol_owner)
                    .label(),
                ResultLabel::Proved
            );
        }
    }
}

/// A producer's all-false readings cannot refute a true protocol clause;
/// the same genuine counted prefix does refute the authored false control.
#[trace("FR-1051-AC-16")]
#[test]
fn protocol_replay_reads_the_checked_clause_instead_of_the_producer_atoms() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let letters = CellV(|_| false);
    for (formula, refuted) in [
        ("eventually[0,2] holds(k.v >= 0)", false),
        ("eventually[0,2] holds(k.v >= 3)", true),
    ] {
        let case = repaired_fill(formula);
        let outcome = case.check("Fill", &letters);
        let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("the all-false producer writes a counterexample: {outcome:?}");
        };
        assert!(
            !counterexample.prefix.is_empty(),
            "the counted prefix executes real steps"
        );
        let item = case.replaying_protocol_item("Fill", &letters);
        let replayed = item
            .replay
            .expect("the original replay acquisition is available")
            .expect("the acquired replay data is valid")
            .protocol(
                item.certificate
                    .as_ref()
                    .expect("protocol item has its certificate request"),
                &item.request.limits,
                &item.clocks,
                &counterexample,
                &mut protocol_owner,
                &mut TestRoot::new().exec(),
            )
            .expect("the native protocol witness replays");
        if refuted {
            assert!(
                matches!(
                    replayed.settlement(),
                    fsl_replay::ModelTraceObservation::Reproduced {
                        value: fsl_replay::ModelTraceValue::Truth(false),
                        ..
                    }
                ),
                "{replayed:?}"
            );
        } else {
            assert!(
                matches!(
                    replayed.settlement(),
                    fsl_replay::ModelTraceObservation::Inconclusive(
                        fsl_replay::DisagreementCause::Verdicts { .. }
                    )
                ),
                "{replayed:?}"
            );
        }
    }
}

impl ModelLetters for CellV {
    crate::units::unguarded!();

    fn reads(
        &self,
        _atom: FormulaNodeId,
        _ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(if (self.0)(v(state, &instance.key)) {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }
}

/// One behaviour of a protocol system: its states and the steps between
/// them, read by the evaluator as a finite trace.
struct Behaviour {
    states: Vec<ModelSimState>,
    steps: Vec<ProtocolTransition>,
    holds: fn(i64) -> bool,
    /// Whether the letter reports the steps' own counts, or counts every
    /// step as a model subject does.
    by_kind: bool,
}

impl Behaviour {
    /// The behaviour of `system` from its initial state taking, at each
    /// state, the step `pick` chooses among those enabled there.
    fn follow(
        system: &ProtocolSystem<'_, Sc>,
        holds: fn(i64) -> bool,
        pick: impl Fn(&[(ProtocolTransition, usize)]) -> usize,
    ) -> Self {
        let reached = reachable(system);
        let atoms = |reached: &Reached| system.atom_state(&reached.state).into_owned();
        let mut at = 0;
        let mut states = vec![atoms(&reached[0])];
        let mut steps = Vec::new();
        while !reached[at].steps.is_empty() {
            let (transition, next) = &reached[at].steps[pick(&reached[at].steps)];
            steps.push(transition.clone());
            states.push(atoms(&reached[*next]));
            at = *next;
        }
        Self {
            states,
            steps,
            holds,
            by_kind: true,
        }
    }

    fn at(&self, clause: &CheckedTemporalClause, position: u64) -> TemporalOutcome {
        let len = u64::try_from(self.states.len()).expect("a small trace");
        evaluate_at(
            &clause,
            TemporalTrace::Finite { len },
            TemporalPosition::new(position),
            &mut self.letters(),
            &mut TestRoot::new().exec(),
        )
        .expect("the trace is readable")
    }

    fn letters(&self) -> Letters<'_> {
        Letters(self)
    }

    /// The positions after the first at which a counted step was taken.
    fn counted(&self) -> Vec<bool> {
        self.steps.iter().map(ProtocolTransition::counts).collect()
    }
}

struct Letters<'a>(&'a Behaviour);

impl TemporalLetters for Letters<'_> {
    fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
        false
    }

    fn atom(
        &mut self,
        _atom: FormulaNodeId,
        position: TemporalPosition,
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let index = usize::try_from(position.index()).expect("a small position");
        Ok(if (self.0.holds)(v(&self.0.states[index], "c")) {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }

    fn activation(
        &mut self,
        _position: TemporalPosition,
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        panic!("these claims have no `when` condition");
    }

    fn counts_step(&self, position: TemporalPosition) -> bool {
        let step = usize::try_from(position.index()).expect("a small position") - 1;
        !self.0.by_kind || self.0.steps[step].counts()
    }
}

fn violated(position: u64) -> TemporalOutcome {
    TemporalOutcome::Violated {
        at: TemporalPosition::new(position),
    }
}

/// The step whose node ends with `suffix`, else the first.
fn preferring(suffix: &'static str) -> impl Fn(&[(ProtocolTransition, usize)]) -> usize {
    move |steps| {
        steps
            .iter()
            .position(|(step, _)| step.node().is_some_and(|node| node.ends_with(suffix)))
            .unwrap_or(0)
    }
}

fn is_three(value: i64) -> bool {
    value == 3
}

fn at_least_two(value: i64) -> bool {
    value >= 2
}

fn is_zero(value: i64) -> bool {
    value == 0
}

fn repaired_fill(formula: &str) -> Case {
    Case::new(&(fill_unit("self.v <= 1", "") + &claim(formula)))
}

/// FR-213-AC-1 (TC-658): on the behaviour of the repaired `Fill` that takes
/// `B` before `A`, positions 1 (`fork`), 4 (`join`) and 5 (`finish`) carry
/// `protocol` anchors and positions 2 and 3 the anchors of `setTwo` and
/// `inc`; the counted steps are `attempt(B)` and `attempt(A)`, so
/// `eventually[0,2] holds(k.v = 3)` holds at position 0 and
/// `eventually[0,1] holds(k.v = 3)` does not. Read as a model subject reads
/// it, with every step counted, `k.v = 3` is three steps away and
/// `eventually[0,2]` fails.
#[trace("TC-658", "FR-213-AC-1")]
#[test]
fn counted_steps_decide_the_interval_over_the_repaired_fill() {
    let two = repaired_fill("eventually[0,2] holds(k.v = 3)");
    let subject = two.subject("Fill");
    let system = sc_system(&subject);
    let mut behaviour = Behaviour::follow(&system, is_three, preferring("/B"));
    let anchors: Vec<PositionAnchor<'_>> = behaviour.steps.iter().map(|s| s.anchor()).collect();
    assert_eq!(anchors.len(), 5, "{anchors:?}");
    for position in [0, 3, 4] {
        assert!(
            matches!(anchors[position], PositionAnchor::Protocol { .. }),
            "step {position}: {:?}",
            anchors[position]
        );
    }
    assert_eq!(
        [
            behaviour.steps[0].kind(),
            behaviour.steps[3].kind(),
            behaviour.steps[4].kind()
        ],
        [StepKind::Fork, StepKind::Join, StepKind::Finish]
    );
    for (position, operation) in [(1, "setTwo"), (2, "inc")] {
        assert!(
            matches!(anchors[position], PositionAnchor::Operation(name) if name.contains(operation)),
            "step {position}: {:?}",
            anchors[position]
        );
    }
    assert_eq!(behaviour.counted(), [false, true, true, false, false]);
    assert!(matches!(
        behaviour.at(two.clause(), 0),
        TemporalOutcome::Holds
    ));
    let one = repaired_fill("eventually[0,1] holds(k.v = 3)");
    match behaviour.at(one.clause(), 0) {
        TemporalOutcome::Violated { at } => assert_eq!(at.index(), 0),
        actual => panic!("expected violated outcome, got {actual:?}"),
    };
    behaviour.by_kind = false;
    match behaviour.at(two.clause(), 0) {
        TemporalOutcome::Violated { at } => assert_eq!(at.index(), 0),
        actual => panic!("expected violated outcome, got {actual:?}"),
    };
}

/// FR-213-AC-2 (TC-658): over §7.1's `Pay`, on the failure path
/// `eventually[0,2] holds(k.bal = 0)` holds at position 2 and fails at
/// position 1, whose distance to the refund is 3 with `cend` and `finish`
/// uncounted; on the success path it fails at every position from 1.
#[trace("TC-658", "FR-213-AC-2")]
#[test]
fn counted_steps_decide_the_interval_over_the_compensation_paths() {
    let case = Case::new(&(pay("true") + &claim("eventually[0,2] holds(k.v = 0)")));
    let subject = case.subject("Pay");
    let system = sc_system(&subject);
    let protocol = &system;
    let failing = |value: bool| {
        move |steps: &[(ProtocolTransition, usize)]| {
            let event = |step: &ProtocolTransition| {
                let key = protocol.transition_key(step).expect("an identity");
                let identity: serde_json::Value = serde_json::from_slice(&key).expect("JSON");
                step.kind() == StepKind::Event && identity["record"]["value"] == value
            };
            steps
                .iter()
                .position(|(step, _)| {
                    event(step) && step.node().is_some_and(|node| node.ends_with("Fail"))
                })
                .unwrap_or(0)
        }
    };
    let failure = Behaviour::follow(&system, is_zero, failing(true));
    assert_eq!(
        failure.steps.iter().map(|s| s.kind()).collect::<Vec<_>>(),
        [
            StepKind::Attempt,
            StepKind::Event,
            StepKind::Event,
            StepKind::CAttempt,
            StepKind::CEnd,
            StepKind::Finish
        ]
    );
    assert_eq!(
        failure.counted(),
        [true, true, true, true, false, false],
        "the refund is the fourth counted step"
    );
    assert!(matches!(
        failure.at(case.clause(), 2),
        TemporalOutcome::Holds
    ));
    match failure.at(case.clause(), 1) {
        TemporalOutcome::Violated { at } => assert_eq!(at.index(), 1),
        actual => panic!("expected violated outcome, got {actual:?}"),
    };
    let success = Behaviour::follow(&system, is_zero, failing(false));
    for position in 1..u64::try_from(success.states.len()).expect("a small trace") {
        match success.at(case.clause(), position) {
            TemporalOutcome::Violated { at } => assert_eq!(at.index(), position),
            actual => panic!("expected violated outcome, got {actual:?}"),
        };
    }
}

/// FR-213-AC-3 (TC-658): EN-1 reproduces AC-1. Over the repaired `Fill`,
/// `eventually[0,2] holds(k.v >= 2)` under event-position false-extension
/// settles `proved`, its closure certificate checked by the core (FR-338);
/// `eventually[0,1] holds(k.v = 3)` settles `refuted` with a prefix on which
/// no position at counted distance 0 or 1 from position 0 has `k.v = 3`, and
/// that prefix replays.
#[trace("TC-658", "FR-213-AC-3")]
#[test]
fn the_model_checker_counts_steps_over_the_repaired_fill() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let proved = repaired_fill("eventually[0,2] holds(k.v >= 2)");
    let letters = CellV(at_least_two);
    let outcome = proved.check("Fill", &letters);
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
    assert_eq!(
        proved.label("Fill", &letters, outcome, &mut protocol_owner),
        ResultLabel::Proved
    );

    let refuted = repaired_fill("eventually[0,1] holds(k.v = 3)");
    let letters = CellV(|value| value == 3);
    let outcome = refuted.check("Fill", &letters);
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("{outcome:?}");
    };
    let subject = refuted.subject("Fill");
    let system = sc_system(&subject);
    let mut state = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle")
        .remove(0);
    let (mut distance, mut values) = (0, vec![(0, v(&system.atom_state(&state), "c"))]);
    for step in &counterexample.prefix {
        let next = system
            .successors(&state, &mut TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| *transition == step.transition)
            .expect("the step is enabled")
            .1;
        distance += i64::from(step.transition.counts());
        values.push((distance, v(&system.atom_state(&next), "c")));
        state = next;
    }
    assert!(
        values
            .iter()
            .all(|(distance, value)| *distance > 1 || *value != 3),
        "{values:?}"
    );
    assert_eq!(values.last().map(|(distance, _)| *distance), Some(2));
    assert_eq!(
        refuted.label("Fill", &letters, outcome, &mut protocol_owner),
        ResultLabel::Refuted
    );
}

/// FR-213-AC-3 (TC-658), the model-subject half: over the `Fill` model
/// subject every step counts (ADR-018's reading), so
/// `eventually[0,1] holds(k.v = 3)` is refuted by the one step that leaves
/// the last position of its window, and `eventually[0,2] holds(k.v >= 2)` by
/// two steps (`touch` leaves `k.v` at 0), not by the protocol's counted steps.
#[trace("TC-658", "FR-213-AC-3")]
#[test]
fn a_model_subject_counts_every_step() {
    for (formula, holds, steps) in [
        (
            "eventually[0,1] holds(k.v = 3)",
            is_three as fn(i64) -> bool,
            1,
        ),
        ("eventually[0,2] holds(k.v >= 2)", at_least_two, 2),
    ] {
        let case = repaired_fill(formula);
        let letters = CellV(holds);
        let temporal_clock_selections = crate::fill::tcb_01_event_position_selection(&case.checked);
        let outcome = check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &temporal_clock_selections,
                subject: model_subject(
                    &case.checked,
                    &case.documents,
                    case.initial.clone(),
                    &["c"],
                ),
                item: ModelCheckItem::Clause {
                    clause: case.clause(),
                    letters: &letters,
                },
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the model subject checks");
        let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
            panic!("{formula}: {outcome:?}");
        };
        assert_eq!(counterexample.prefix.len(), steps, "{formula}");
    }
}

/// FR-213-AC-2 (TC-658), a vector that tells counted steps from positions:
/// on the failure path of `Pay`, `cend` and `finish` are uncounted and the
/// false extension's stutter is the first counted step past them, so
/// `always[0,1] holds(k.bal = 0)` is violated at position 4 (the refund's
/// post-state), though it holds there if every step counts. The spec's own
/// AC-2 vector gives the same verdicts either way (QSL-396).
#[trace("TC-658", "FR-213-AC-2")]
#[test]
fn an_uncounted_cend_and_finish_end_the_window_after_the_refund() {
    let case = Case::new(&(pay("true") + &claim("always[0,1] holds(k.v = 0)")));
    let subject = case.subject("Pay");
    let system = sc_system(&subject);
    let protocol = &system;
    let failed = |steps: &[(ProtocolTransition, usize)]| {
        steps
            .iter()
            .position(|(step, _)| {
                let key = protocol.transition_key(step).expect("an identity");
                let identity: serde_json::Value = serde_json::from_slice(&key).expect("JSON");
                step.kind() == StepKind::Event
                    && step.node().is_some_and(|node| node.ends_with("Fail"))
                    && identity["record"]["value"] == true
            })
            .unwrap_or(0)
    };
    let mut behaviour = Behaviour::follow(&system, is_zero, failed);
    match behaviour.at(case.clause(), 4) {
        TemporalOutcome::Violated { at } => assert_eq!(at.index(), 4),
        actual => panic!("expected violated outcome, got {actual:?}"),
    };
    behaviour.by_kind = false;
    assert!(matches!(
        behaviour.at(case.clause(), 4),
        TemporalOutcome::Holds
    ));
}

/// FR-338 distance-history forms (FR-213, TC-658): a past operator with an
/// interval measures its window backwards in counted steps. On the repaired
/// `Fill` taking `B` before `A`, `k.v` is 0, 0 (`fork`), 2 (`setTwo`), 3
/// (`inc`), 3 (`join`), 3 (`finish`): the one counted step back from `join`
/// and from `finish` is `setTwo`'s position, where `k.v` is 2, so
/// `always[0,5] (holds(k.v = 3) implies not once[1,1] holds(k.v = 3))` holds
/// at position 0. Counting every step, `join`'s one step back is `inc`'s
/// position, where `k.v = 3`, and the claim fails. EN-1 decides the claim on
/// the counted monitor over every interleaving, and refutes the claim with
/// `not` removed on a prefix that replays.
#[trace("TC-658")]
#[test]
fn a_past_window_is_measured_in_counted_steps() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let case = repaired_fill("always[0,5] (holds(k.v = 3) implies not once[1,1] holds(k.v = 3))");
    let subject = case.subject("Fill");
    let system = sc_system(&subject);
    let mut behaviour = Behaviour::follow(&system, is_three, preferring("/B"));
    assert_eq!(behaviour.counted(), [false, true, true, false, false]);
    assert!(matches!(
        behaviour.at(case.clause(), 0),
        TemporalOutcome::Holds
    ));
    behaviour.by_kind = false;
    assert!(matches!(
        behaviour.at(case.clause(), 0),
        TemporalOutcome::Violated { .. }
    ));

    let letters = CellV(is_three);
    let outcome = case.check("Fill", &letters);
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );

    let missed = repaired_fill("always[0,5] (holds(k.v = 3) implies once[1,1] holds(k.v = 3))");
    let outcome = missed.check("Fill", &letters);
    assert!(
        matches!(outcome, ModelCheckOutcome::Violated { .. }),
        "{outcome:?}"
    );
    assert_eq!(
        missed.label("Fill", &letters, outcome, &mut protocol_owner),
        ResultLabel::Refuted
    );
}

/// The claim `eventually[0,2] holds(k.v = 1)` over a protocol that sends
/// on a channel whose delivery is `unknown`, so `duplicate` then `lose`
/// returns to the state it left, and then runs `A`, which makes `k.v` 1. The
/// product state of the cycle coalesces and the monitor never rejects.
pub(crate) fn lossy_channel(members: &str) -> Case {
    lossy_claim(members, &claim("eventually[0,2] holds(k.v = 1)"))
}

/// [`lossy_channel`] with `clause` as its claim.
fn lossy_claim(members: &str, clause: &str) -> Case {
    let members = format!(
        "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) \
         {{ true }} delivery unknown capacity 2 overflow block; {members}"
    );
    let run = format!(
        "sequence Main {{ send S1 via ch as (s1: Boolean) {{ s1 }}; \
         {} }}",
        attempt("A", "inc", "IncPre, IncPost", "a", "true")
    );
    let unit = contracts("self.v <= 1") + &protocol("P", &members, &run, "d");
    Case::new(&(unit + clause))
}

/// ADR-027 PB-3 (FR-338): a cycle of uncounted steps keeps an interval that
/// needs a counted step open, so it is not met on that lasso, but the lasso
/// is a behaviour only when it is fair. With the default scheduler
/// constraints the thread at `A` can still move, `A` is enabled at every
/// state of the `duplicate`/`lose` cycle and never taken, so the cycle is
/// unfair, every fair behaviour takes `A`, and the claim holds: EN-1 settles
/// `proved`, the core's closure checker having run the same search.
#[trace("TC-658", "FR-338-AC-6")]
#[test]
fn an_uncounted_cycle_that_a_thread_can_leave_is_not_a_fair_behaviour() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let case = lossy_channel("");
    let letters = CellV(|value| value == 1);
    let outcome = case.check("P", &letters);
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{:?}",
        outcome.stats()
    );
    assert_eq!(
        case.label("P", &letters, outcome, &mut protocol_owner),
        ResultLabel::Proved
    );
}

/// ADR-027 PB-3 (FR-338): under `scheduling adversarial` the same cycle is a
/// fair behaviour, and it is the counterexample: the lasso whose stem is the
/// `send` and whose loop is `duplicate` then `lose`, the thread resting
/// before `A` throughout. The claim is refuted, and the lasso replays, read in
/// counted steps with a loop that has none.
#[trace("TC-658", "FR-338-AC-6")]
#[test]
fn an_uncounted_cycle_that_keeps_an_interval_open_refutes_it_under_adversarial_scheduling() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let case = lossy_channel("scheduling adversarial;");
    let letters = CellV(|value| value == 1);
    let outcome = case.check_checked("P");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("{:?}", outcome.stats());
    };
    let lasso = counterexample.lasso.as_ref().expect("a lasso");
    assert!(!lasso.terminal_stutter);
    assert!(counterexample.fairness.is_empty());
    let (stem, cycle) = counterexample.prefix.split_at(lasso.entry);
    assert_eq!(
        stem.iter()
            .map(|step| step.transition.kind())
            .collect::<Vec<_>>(),
        [StepKind::Send]
    );
    assert_eq!(
        cycle
            .iter()
            .map(|step| step.transition.kind())
            .collect::<Vec<_>>(),
        [StepKind::Duplicate, StepKind::Lose]
    );
    assert!(cycle.iter().all(|step| !step.transition.counts()));
    assert_eq!(
        case.label("P", &letters, outcome, &mut protocol_owner),
        ResultLabel::Refuted
    );
}

/// FR-205-AC-16: unread business-effect ordinals remain in concrete keys
/// but are omitted from the cycle quotient; a checked read keeps them.
#[trace("TC-650", "FR-205-AC-16")]
#[test]
fn unread_effect_ordinals_close_a_cycle_and_read_effect_ordinals_do_not() {
    let run = "sequence Main { repeat Loop by w visible () while { true } sequence Body { \
        attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) { true }; \
        effect Paid of Main::Loop::Body::Pay as (paid: M::Cell) { true }; \
    } }";
    let body = contracts("self.v = 0")
        + &protocol("Charge", "", run, "d")
        + &claim("always holds(k.v = 0)").replace("using tb over", "using t0 over");
    let case = Case::new(&body);
    let subject = case.subject("Charge");
    let system = sc_system(&subject);
    let effect = case
        .checked
        .checked()
        .protocol("Charge")
        .expect("the protocol checks")
        .controls()
        .controls()
        .iter()
        .find(|control| {
            control.kind() == filament_semantic_value::protocol::ProtocolNodeKind::Effect
        })
        .expect("the Paid effect node checks")
        .node();
    let mut state = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle")
        .into_iter()
        .next()
        .expect("an initial state");
    loop {
        let expansion = system
            .successors(&state, &mut TestRoot::new().exec())
            .expect("the protocol expands");
        if expansion.successors.iter().any(|(step, _)| {
            step.kind() == StepKind::Attempt
                && step.node().is_some_and(|node| node.ends_with("/Pay"))
        }) {
            break;
        }
        state = expansion
            .successors
            .into_iter()
            .next()
            .expect("the protocol reaches Pay")
            .1;
    }
    let mut effect_states = vec![state.clone()];
    let mut ordinals = Vec::new();
    let mut effect_edges = Vec::new();
    for _ in 0..2 {
        loop {
            let expansion = system
                .successors(&state, &mut TestRoot::new().exec())
                .expect("the protocol expands");
            let mut successors = expansion.successors;
            if let Some(index) = successors
                .iter()
                .position(|(step, _)| step.business_effect().is_some())
            {
                let (step, next) = successors.remove(index);
                let occurrence = step.business_effect().expect("effect identity");
                ordinals.push(occurrence.ordinal());
                effect_edges.push((state.clone(), step, next.clone()));
                state = next;
                break;
            }
            state = successors
                .into_iter()
                .next()
                .expect("the next loop step is enabled")
                .1;
        }
        loop {
            let expansion = system
                .successors(&state, &mut TestRoot::new().exec())
                .expect("the protocol expands");
            if expansion.successors.iter().any(|(step, _)| {
                step.kind() == StepKind::Attempt
                    && step.node().is_some_and(|node| node.ends_with("/Pay"))
            }) {
                effect_states.push(state.clone());
                break;
            }
            state = expansion
                .successors
                .into_iter()
                .next()
                .expect("the repeat returns to Pay")
                .1;
        }
    }
    assert_eq!(ordinals, [0, 1]);
    let concrete_keys: Vec<_> = effect_states
        .iter()
        .map(|state| {
            system
                .canonical_state_key(state, &TestRoot::new().exec())
                .expect("concrete key")
        })
        .collect();
    assert_ne!(concrete_keys[0], concrete_keys[1]);
    assert_ne!(concrete_keys[1], concrete_keys[2]);

    let unread = sc_system(&subject)
        .with_cycle_keys(std::collections::BTreeSet::new())
        .with_effect_identity_reads(std::collections::BTreeSet::new());
    let read = sc_system(&subject)
        .with_cycle_keys(std::collections::BTreeSet::new())
        .with_effect_identity_reads(std::collections::BTreeSet::from([effect]));
    assert_eq!(
        unread
            .loop_state_key(&effect_states[0], &TestRoot::new().exec())
            .expect("unread cycle key"),
        unread
            .loop_state_key(&effect_states[1], &TestRoot::new().exec())
            .expect("unread cycle key")
    );
    assert_eq!(
        unread
            .loop_state_key(&effect_states[1], &TestRoot::new().exec())
            .expect("unread cycle key"),
        unread
            .loop_state_key(&effect_states[2], &TestRoot::new().exec())
            .expect("unread cycle key")
    );
    assert_ne!(
        read.loop_state_key(&effect_states[0], &TestRoot::new().exec())
            .expect("read cycle key"),
        read.loop_state_key(&effect_states[1], &TestRoot::new().exec())
            .expect("read cycle key")
    );
    assert_ne!(
        read.loop_state_key(&effect_states[1], &TestRoot::new().exec())
            .expect("read cycle key"),
        read.loop_state_key(&effect_states[2], &TestRoot::new().exec())
            .expect("read cycle key")
    );
    let (_, first_effect, _) = &effect_edges[0];
    let (repeated_source, _, repeated_target) = &effect_edges[1];
    let lifted = unread
        .concrete_cycle_step(
            repeated_source,
            first_effect,
            repeated_target,
            &mut TestRoot::new().exec(),
        )
        .expect("the repeated effect edge lifts");
    let (lifted, _) = lifted.expect("the no-channel cycle helper returns a concrete edge");
    assert_eq!(
        lifted
            .business_effect()
            .expect("the concrete business effect")
            .ordinal(),
        1
    );
    assert_eq!(
        first_effect
            .business_effect()
            .expect("first effect")
            .ordinal(),
        0
    );
}

/// FR-205-AC-17, partial evidence: an item whose effect read set holds the
/// effect keeps the effect ordinals apart in the cycle key
/// ([`ProtocolSystem::with_cycle_reads`], the setter every production check
/// site uses), and an item that reads nothing still canonicalizes them. The
/// production check keys its visited states by the same read-aware identity, so
/// the closed side is asserted on the cycle keys here and the read side also
/// through `check_protocol_with_cycle_reads` as a never-proved guard (the
/// production closure itself is the next two tests). The read
/// set is supplied; deriving it from a clause and the `on each` capture of the
/// criterion's own claim are not covered here.
#[trace("TC-650", "FR-205-AC-17")]
#[test]
fn a_read_effect_keeps_its_ordinals_apart_in_the_cycle_key_and_an_unread_one_closes() {
    let run = "sequence Main { repeat Loop by w visible () while { true } sequence Body { \
        attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) { true }; \
        effect Paid of Main::Loop::Body::Pay as (paid: M::Cell) { true }; \
    } }";
    let body = contracts("self.v = 0")
        + &protocol("Charge", "", run, "d")
        + &claim("always holds(k.v = 0)").replace("using tb over", "using t0 over");
    let case = Case::new(&body);
    let letters = CellV(|value| value == 0);
    let subject = case.subject("Charge");
    let effect = case
        .checked
        .checked()
        .protocol("Charge")
        .expect("the protocol checks")
        .controls()
        .controls()
        .iter()
        .find(|control| {
            control.kind() == filament_semantic_value::protocol::ProtocolNodeKind::Effect
        })
        .expect("the Paid effect node checks")
        .node();

    // The states at `Pay` before the first, second and third effect.
    let walker = crate::fill::concrete_sc_system(&subject);
    let at_pay = |system: &ProtocolSystem<'_, Sc>, state: &ProtocolState<Sc>| {
        system
            .successors(state, &mut TestRoot::new().exec())
            .expect("the protocol expands")
            .successors
            .iter()
            .any(|(step, _)| {
                step.kind() == StepKind::Attempt
                    && step.node().is_some_and(|node| node.ends_with("/Pay"))
            })
    };
    let mut state = walker
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle")
        .into_iter()
        .next()
        .expect("an initial state");
    let mut pay_states = Vec::new();
    let mut effects = 0;
    while pay_states.len() < 3 {
        let expansion = walker
            .successors(&state, &mut TestRoot::new().exec())
            .expect("the protocol expands");
        if at_pay(&walker, &state) && pay_states.len() == effects {
            pay_states.push(state.clone());
        }
        let mut successors = expansion.successors;
        let index = successors
            .iter()
            .position(|(step, _)| step.business_effect().is_some())
            .inspect(|_| effects += 1)
            .unwrap_or(0);
        state = successors.remove(index).1;
    }
    let key = |reads: CycleReads, state: &ProtocolState<Sc>| {
        crate::fill::concrete_sc_system(&subject)
            .with_cycle_reads(reads)
            .loop_state_key(state, &TestRoot::new().exec())
            .expect("cycle key")
    };
    let read = || CycleReads {
        effect: EffectReads::Nodes(std::collections::BTreeSet::from([effect])),
        ..CycleReads::unread()
    };
    let all = || CycleReads {
        effect: EffectReads::All,
        ..CycleReads::unread()
    };

    // The item reads nothing: the ordinals are omitted and the keys coincide.
    assert_eq!(
        key(CycleReads::unread(), &pay_states[0]),
        key(CycleReads::unread(), &pay_states[1])
    );
    assert_eq!(
        key(CycleReads::unread(), &pay_states[1]),
        key(CycleReads::unread(), &pay_states[2])
    );
    // The item reads the effect, by node or because the set is unknown: the
    // ordinals stay and the three states have distinct keys.
    for reads in [read(), all()] {
        assert_ne!(
            key(reads.clone(), &pay_states[0]),
            key(reads.clone(), &pay_states[1])
        );
        assert_ne!(
            key(reads.clone(), &pay_states[1]),
            key(reads.clone(), &pay_states[2])
        );
        assert_ne!(
            key(reads.clone(), &pay_states[0]),
            key(reads.clone(), &pay_states[2])
        );
    }

    // Through the production consumer: a supplied read set is accepted and
    // never yields a proof.
    for reads in [read(), all()] {
        let request = ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &case.temporal_clock_selections,
            subject: case.subject("Charge"),
            item: ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            constraint: None,
            max_depth: Some(8),
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        };
        let outcome = check_protocol_with_cycle_reads(request, &reads, &mut TestRoot::new().exec())
            .expect("the protocol checks");
        assert!(
            matches!(outcome, ModelCheckOutcome::BoundReached { .. }),
            "a supplied read set is never proved over this unbounded repeat: {outcome:?}"
        );
    }
}

/// Offer `certificate` to the core checker as the proof of `case`'s claim.
fn closure_check(
    case: &Case,
    letters: &dyn ModelLetters,
    certificate: &ProofCertificate,
) -> TemporalCertificateCheck {
    let ProofCertificate::Closure(certificate) = certificate else {
        panic!("a safety clause holds with a closure: {certificate:?}");
    };
    closure_check_over(case, "P", letters, certificate)
}

/// [`closure_check`] over `protocol`, for a closure `certificate`.
pub(crate) fn closure_check_over(
    case: &Case,
    protocol: &str,
    letters: &dyn ModelLetters,
    certificate: &ClosureCertificate,
) -> TemporalCertificateCheck {
    closure_check_with(
        case,
        protocol,
        letters,
        certificate,
        &ModelCheckLimits::default(),
    )
}

/// [`closure_check_over`] under `limits`.
pub(crate) fn closure_check_with(
    case: &Case,
    protocol: &str,
    letters: &dyn ModelLetters,
    certificate: &ClosureCertificate,
    limits: &ModelCheckLimits,
) -> TemporalCertificateCheck {
    closure_check_bounded(
        case,
        protocol,
        letters,
        certificate,
        limits,
        (None, None, None),
    )
}

/// [`closure_check_with`] under the request bounds `(max_store_buffer,
/// max_messages, max_live_instances)`.
fn closure_check_bounded(
    case: &Case,
    protocol: &str,
    letters: &dyn ModelLetters,
    certificate: &ClosureCertificate,
    limits: &ModelCheckLimits,
    (max_store_buffer, max_messages, max_live_instances): (Option<u64>, Option<u64>, Option<u64>),
) -> TemporalCertificateCheck {
    let root = TestRoot::new();
    let exec = root.exec();
    let mut request = fsl_analyze::model_check::protocol_certificate_request(
        case.subject(protocol),
        &exec,
        &case.temporal_clock_selections,
        ModelCheckItem::Clause {
            clause: case.clause(),
            letters,
        },
        max_store_buffer,
        max_messages,
        max_live_instances,
        None,
    )
    .expect("the protocol certificate route remains bounded")
    .expect("the protocol item names its package");
    request.package_provision = Ok(Some(crate::model_intake_support::package_provision(
        &case.checked,
        &case.temporal_clock_selections,
    )));
    check_protocol_closure(&request, certificate, limits, &mut TestRoot::new().exec())
        .expect("the request is checked")
}

/// Whether `state` is a bounded monitor state that still owes its interval.
fn owes_interval(state: &ProductStateRef) -> bool {
    String::from_utf8_lossy(state.automaton_state.as_bytes()).contains("\"bounded\"")
}

/// FR-338 "Protocol non-progress acceptance": a closure that reaches the same
/// product states is no proof when the cycle of uncounted steps is a fair
/// behaviour. The certificate the default package's proof carries, offered
/// for the adversarial package's claim over the same states, is rejected
/// `WitnessFails` at the first product state of the cycle in product-state
/// order, not at an earlier state that owes the interval but is not on the
/// cycle; offered for the default package it is accepted, the thread at `A`
/// excluding the cycle.
///
/// FR-1051-AC-16, route R-36 (protocol closure): the claim
/// `eventually[0,2] holds(k.v = 1)` is false under `scheduling adversarial`.
///
/// Hand derivation: the `duplicate` and `lose` steps of the lossy channel
/// count no step of the interval, so under the adversarial scheduler the run
/// that sends and then only duplicates and loses forever is fair and never
/// reaches `v = 1` within two counted steps; EN-1 refutes the claim with
/// that lasso. The closure the default package proves its own claim with is
/// a self-consistent set of product states of the same system (the same
/// states and edges), forged for the adversarial claim: the check recomputes
/// the successors and finds that cycle a witness, rejecting it
/// `WitnessFails` at the first cycle state in product-state order, which the
/// final assertion computes from the refutation's own lasso.
#[trace("TC-658", "FR-338-AC-6")]
#[trace("FR-1051-AC-16")]
#[test]
fn a_closure_with_a_fair_uncounted_cycle_is_rejected_as_a_proof() {
    let fair = lossy_channel("");
    let letters = CellV(|value| value == 1);
    let ModelCheckOutcome::Holds { certificate, .. } = fair.check("P", &letters) else {
        panic!("the default scheduler excludes the cycle");
    };
    assert!(matches!(
        closure_check(&fair, &letters, &certificate),
        TemporalCertificateCheck::Accepted
    ));
    let adversarial = lossy_channel("scheduling adversarial;");
    let TemporalCertificateCheck::Rejected(CertificateRejection {
        rule: CertificateRule::WitnessFails,
        at: CertificateLocus::ProductState(at),
    }) = closure_check(&adversarial, &letters, &certificate)
    else {
        panic!("the fair cycle is a witness");
    };
    // The refutation's lasso names the cycle: its stem is the `send` and its
    // loop the `duplicate` and `lose` that return to the state after it.
    let ModelCheckOutcome::Violated { counterexample, .. } = adversarial.check("P", &letters)
    else {
        panic!("the adversarial scheduler admits the cycle");
    };
    let cycle: Vec<_> = counterexample
        .prefix
        .iter()
        .map(|step| step.post_state.clone())
        .collect();
    let ProofCertificate::Closure(certificate) = &certificate else {
        panic!("a safety clause holds with a closure: {certificate:?}");
    };
    let owing: Vec<&ProductStateRef> = certificate
        .states
        .iter()
        .filter(|s| owes_interval(s))
        .collect();
    // The initial product state owes the interval too, and is off the cycle.
    assert!(owing
        .iter()
        .any(|state| !cycle.contains(&state.model_state)));
    let expected = owing
        .iter()
        .filter(|state| cycle.contains(&state.model_state))
        .min()
        .copied()
        .expect("a state of the cycle");
    assert_eq!(&at, expected);
}

/// FR-1051-AC-16, route R-37 (protocol components): over the lossy channel
/// of the R-36 fixture, `eventually holds(k.v = 1)` under the infinite-trace
/// profile is a liveness claim, whose proof is a component certificate.
///
/// Hand derivation: the thread sends, and then the channel may `duplicate`
/// and `lose` forever, returning to the state after the send, while the
/// thread rests before `A`, the step that makes `k.v` 1. Under the default
/// scheduler the thread's constraint makes that cycle unfair (`A` is enabled
/// at every state of it and never taken), so every fair behaviour takes `A`
/// and the claim holds; the certificate numbers the cycle's component and
/// gives the reason that it is unfair. Under `scheduling adversarial` the
/// constraint is absent, the cycle is a fair accepting cycle and the claim
/// is false. The two units differ only in that fairness word, so the
/// product, its states and edges, is the same; the default unit's
/// certificate is a self-consistent set of components of that product,
/// offered for the adversarial unit. The check recomputes the fairness and
/// denies the reason of the cycle's component: `WitnessFails` at the first
/// state of that component. The analysis of the adversarial claim refutes it
/// and never settles it proved.
#[trace("FR-1051-AC-16")]
#[test]
fn a_component_certificate_with_a_fair_uncounted_cycle_is_rejected_as_a_proof() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let clause = claim("eventually holds(k.v = 1)").replace("using tb over", "using t0 over");
    let letters = CellV(|value| value == 1);
    let fair = lossy_claim("", &clause);
    let ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Component(certificate),
        ..
    } = fair.check("P", &letters)
    else {
        panic!("the default scheduler excludes the cycle");
    };
    let components = |case: &Case| {
        check_protocol_components(
            &protocol_request_with_provision(
                case,
                case.subject("P"),
                ModelCheckItem::Clause {
                    clause: case.clause(),
                    letters: &letters,
                },
                None,
                None,
                None,
                None,
            ),
            &certificate,
            &ModelCheckLimits::default(),
            &mut TestRoot::new().exec(),
        )
        .expect("the request is checked")
    };
    assert!(matches!(
        components(&fair),
        TemporalCertificateCheck::Accepted
    ));
    let adversarial = lossy_claim("scheduling adversarial;", &clause);
    let outcome = adversarial.check("P", &letters);
    assert!(
        matches!(outcome, ModelCheckOutcome::Violated { .. }),
        "{:?}",
        outcome.stats()
    );

    let TemporalCertificateCheck::Rejected(CertificateRejection {
        rule: CertificateRule::WitnessFails,
        at: CertificateLocus::ProductState(at),
    }) = components(&adversarial)
    else {
        panic!("the fair cycle is a witness");
    };
    // The refutation's lasso is the `send` then the `duplicate` and `lose`
    // loop: the loop's states are the post-state of the step before the loop
    // entry (the loop head) and the loop steps' post-states. The one
    // component of more than one state holds only states of that loop, and
    // the check denies its reason at its first listed state.
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        unreachable!("asserted above");
    };
    let entry = counterexample.lasso.as_ref().expect("a lasso").entry;
    let cycle: Vec<_> = counterexample.prefix[entry - 1..]
        .iter()
        .map(|step| step.post_state.clone())
        .collect();
    let looping: Vec<_> = certificate
        .components
        .iter()
        .filter(|component| component.states.len() > 1)
        .collect();
    assert_eq!(looping.len(), 1);
    assert!(looping[0]
        .states
        .iter()
        .all(|state| cycle.contains(&state.model_state)));
    assert_eq!(&at, &looping[0].states[0]);
    assert_eq!(
        adversarial.label("P", &letters, outcome, &mut protocol_owner),
        ResultLabel::Refuted
    );
}

/// FR-126-AC-34/FR-159: protocol TP-4's liveness product keeps its component
/// certificate when the product frontier and seen set use spill storage.
#[trace("TC-3245", "FR-126-AC-34", "FR-159-AC-3")]
#[test]
fn protocol_tp4_liveness_product_spill_preserves_certificate() {
    let clause = claim("eventually holds(k.v = 1)").replace("using tb over", "using t0 over");
    let case = lossy_claim("", &clause);
    let root = TestRoot::new();
    let mut eval = root.exec();
    let model = fsl_eval::simulation::model::ModelSystem::new(
        case.subject("P").model.simulation,
        &mut eval,
    )
    .expect("the protocol model is admitted");
    let letters = model
        .clause_letters(&case.checked.checked().temporal_clauses()[0], &eval)
        .expect("the protocol clause has a C4 reader");
    let exact = case.check("P", &letters);
    let spilled = case.check_with_spill("P", &letters, Some(1024));
    assert_protocol_holds_fields(&spilled, &exact);
    assert!(matches!(
        spilled,
        ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Component(_),
            ..
        }
    ));
}

#[test]
#[trace("TC-3244", "TC-3245", "FR-126-AC-26", "FR-126-AC-33", "FR-126-AC-34")]
fn protocol_tp4_duplicate_root_is_counted_once_more_without_resettling() {
    use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};

    let clause = claim("eventually holds(k.v = 1)").replace("using tb over", "using t0 over");
    let check = |duplicate, spill_memory_ceiling_bytes| {
        let mut case = lossy_claim("", &clause);
        if duplicate {
            case.initial
                .push(case.documents.start("duplicate", &[("c", 0)]));
        }
        let root = TestRoot::new();
        let mut eval = root.exec();
        let model = fsl_eval::simulation::model::ModelSystem::new(
            case.subject("P").model.simulation,
            &mut eval,
        )
        .expect("the protocol model is admitted");
        let letters = model
            .clause_letters(&case.checked.checked().temporal_clauses()[0], &eval)
            .expect("the protocol clause has a C4 reader");
        let outcome = check_protocol(
            ProtocolCheckRequest {
                fingerprint: Some(FingerprintOptions {
                    bits: FingerprintBits::Bits64,
                    seed: FingerprintSeed::from_hex(&"ac".repeat(32)).unwrap(),
                }),
                spill_memory_ceiling_bytes,
                workers: 1,
                temporal_clock_selections: &case.temporal_clock_selections,
                subject: case.subject("P"),
                item: ModelCheckItem::Clause {
                    clause: case.clause(),
                    letters: &letters,
                },
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the protocol product completes");
        let ModelCheckOutcome::FingerprintComplete {
            fingerprint_key_inputs,
            stats,
            ..
        } = outcome
        else {
            panic!("the fair product is clean");
        };
        assert_eq!(stats.constructed_protocol_initial_states, 1);
        (
            fingerprint_key_inputs,
            stats.product_states,
            stats.product_edges,
        )
    };
    // The negation of eventually has one initial property state on this letter.
    let (inputs, states, edges) = check(false, None);
    for ceiling in [None, Some(1024)] {
        assert_eq!(check(true, ceiling), (inputs + 1, states, edges));
    }
}

/// A protocol `P` over `k` whose `run` is `run`, with `members` before it
/// and the claim `eventually[0,2] holds(k.v = 1)`.
fn counted_case(members: &str, run: &str) -> Case {
    let unit = contracts("self.v <= 1") + &protocol("P", members, run, "d");
    Case::new(&(unit + &claim("eventually[0,2] holds(k.v = 1)")))
}

/// Settle `case`'s claim `proved` and have the core accept its certificate.
fn assert_proved_and_accepted(case: &Case) {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let letters = CellV(|value| value == 1);
    let outcome = case.check("P", &letters);
    let ModelCheckOutcome::Holds { certificate, .. } = &outcome else {
        panic!("{:?}", outcome.stats());
    };
    assert!(matches!(
        closure_check(case, &letters, certificate),
        TemporalCertificateCheck::Accepted
    ));
    assert_eq!(
        case.label("P", &letters, outcome, &mut protocol_owner),
        ResultLabel::Proved
    );
}

/// FR-338-AC-6, the paired oracle that "prevents rejecting every pending
/// clock indiscriminately": under `scheduling adversarial` a zero-counted
/// cycle reached after the debt is met is no non-progress, since the
/// monitor has accepted. `A` runs first, then a `send` whose `duplicate` and
/// `lose` cycle is fair and never ends.
#[trace("TC-658", "FR-338-AC-6")]
#[test]
fn an_uncounted_cycle_after_the_debt_is_met_is_not_a_refutation() {
    let members = "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) \
                   { true } delivery unknown capacity 2 overflow block; scheduling adversarial;";
    let run = format!(
        "sequence Main {{ {} send S1 via ch as (s1: Boolean) {{ s1 }}; }}",
        attempt("A", "inc", "IncPre, IncPost", "a", "true")
    );
    assert_proved_and_accepted(&counted_case(members, &run));
}

/// FR-338-AC-6, the other paired oracle: a cycle that takes a counted step
/// passes no non-progress check. A `repeat` of `touch` attempts never ends
/// and each pass counts, so after `A` met the debt the claim is proved under
/// `scheduling adversarial`; with `A` absent the same cycle exhausts the
/// interval in counted steps, and the refutation is the finite bad prefix of
/// that expiry, not a zero-progress lasso.
#[trace("TC-658", "FR-338-AC-6")]
#[test]
fn a_cycle_that_takes_a_counted_step_is_not_a_zero_progress_refutation() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let looping = format!(
        "repeat Loop by w visible () while {{ true }} {}",
        attempt("T", "touch", "TouchPre", "t", "true")
    );
    let met = format!(
        "sequence Main {{ {} {looping} }}",
        attempt("A", "inc", "IncPre, IncPost", "a", "true")
    );
    assert_proved_and_accepted(&counted_case("scheduling adversarial;", &met));

    let case = counted_case(
        "scheduling adversarial;",
        &format!("sequence Main {{ {looping} }}"),
    );
    let letters = CellV(|value| value == 1);
    let outcome = case.check("P", &letters);
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("{:?}", outcome.stats());
    };
    assert!(counterexample.lasso.is_none(), "{counterexample:?}");
    assert!(counterexample
        .prefix
        .iter()
        .all(|step| step.transition.counts()));
    assert_eq!(
        case.label("P", &letters, outcome, &mut protocol_owner),
        ResultLabel::Refuted
    );
}

/// ADR-027 PB-3: an operation, an event (an `activate` included), a `send`
/// and a `receive` count; every other step kind, `spawn`, `retire`, `fence`
/// and a memory step included, moves the position and not the distance.
#[trace("TC-658")]
#[test]
fn only_operations_events_sends_and_receives_count() {
    use StepKind::*;
    for kind in [Attempt, CAttempt, Event, Activate, Send, Receive] {
        assert!(kind.counts(), "{kind:?}");
    }
    for kind in [
        Duplicate, Lose, Fork, Join, Timeout, Finish, Memory, Fence, CEnd, Spawn, Retire,
    ] {
        assert!(!kind.counts(), "{kind:?}");
    }
}

/// FR-338 "Guarded `on each` activation": a protocol subject's steps do not
/// all count, so the bounded `on each` translation, whose `Idle` key
/// `[[],[],[],[]]` is no state there, is refused for it. A certificate that
/// carries the translation is never accepted: the checker refuses the item
/// before it reads one state.
#[trace("TC-525", "FR-338-AC-10")]
#[test]
fn a_protocol_subject_certificate_with_the_bounded_each_translation_is_refused() {
    let case = Case::new(
        &(fill_unit("self.v <= 1", "")
            + "temporal Claim using tb over (k: M::Cell) clock \"model-steps\" \
               on each (q: M::Cell) { always[0,1] holds(k.v >= 0) }\n"),
    );
    let letters = CellV(|_| true);
    let request = protocol_request_with_provision(
        &case,
        case.subject("Fill"),
        ModelCheckItem::Clause {
            clause: case.clause(),
            letters: &letters,
        },
        None,
        None,
        None,
        None,
    );
    let refused = check_protocol_closure(
        &request,
        &fsl_replay::ClosureCertificate { states: Vec::new() },
        &ModelCheckLimits::default(),
        &mut TestRoot::new().exec(),
    );
    assert!(
        matches!(
            refused,
            Err(fsl_replay::ClosureRefusal::Item(
                fsl_replay::ItemRefusal::Translation(_)
            ))
        ),
        "{refused:?}"
    );
}

/// FR-338-AC-31: a TP-3 clause over a protocol subject carries a certificate
/// the core accepts. `always (p implies eventually[0,5] p)` holds over the
/// repaired `Fill` with a non-empty closure certificate, and FR-127 settles it
/// `proved`, `Certified`; the empty certificate is no proof of it.
#[trace("TC-525", "FR-338-AC-31")]
#[test]
fn a_tp3_proof_over_a_protocol_subject_settles_certified() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let case = Case::new(
        &(fill_unit("self.v <= 1", "")
            + &tp3(
                "on origin",
                "always (holds(k.v <= 3) implies eventually[0,5] holds(k.v <= 3))",
            )),
    );
    let letters = CellV(|_| true);
    let outcome = case.check("Fill", &letters);
    let ModelCheckOutcome::Holds { certificate, .. } = &outcome else {
        panic!("{:?}", outcome.stats());
    };
    let ProofCertificate::Closure(certificate) = certificate else {
        panic!("a safety clause holds with a closure: {certificate:?}");
    };
    assert!(!certificate.states.is_empty(), "{certificate:?}");
    assert!(matches!(
        closure_check_over(&case, "Fill", &letters, certificate),
        TemporalCertificateCheck::Accepted
    ));
    match (case
        .record("Fill", &letters, outcome, &mut protocol_owner)
        .value())
    .native_value()
    {
        TerminalValue::Proved {
            basis: actual_basis,
            certification: actual_certification,
        } => {
            assert_eq!(actual_basis, &(ProofBasis::Exhaustive));
            assert_eq!(actual_certification, &(Certification::Certified));
        }
        actual => panic!("expected proved, got {actual:?}"),
    };
    let emptied = ClosureCertificate { states: Vec::new() };
    assert!(matches!(
        closure_check_over(&case, "Fill", &letters, &emptied),
        TemporalCertificateCheck::Rejected(CertificateRejection {
            rule: CertificateRule::InitialMissing,
            ..
        })
    ));
}

fn at_least_one(value: i64) -> bool {
    value >= 1
}

/// Letters whose atom `i` of the clause (in the clause's atom order) reads
/// `reads[i]` of the bound cell's `v`.
pub(crate) struct CellAtoms {
    atoms: Vec<FormulaNodeId>,
    reads: Vec<fn(i64) -> bool>,
}

impl CellAtoms {
    pub(crate) fn of(clause: &CheckedTemporalClause, reads: &[fn(i64) -> bool]) -> Self {
        let automaton = fsl_eval::automaton::translate(&clause, 256, filament_exact::Cancel::new())
            .expect("the clause translates");
        assert_eq!(automaton.atoms().len(), reads.len(), "one reading per atom");
        Self {
            atoms: automaton.atoms().to_vec(),
            reads: reads.to_vec(),
        }
    }

    fn truth(&self, atom: FormulaNodeId, value: i64) -> bool {
        let index = self
            .atoms
            .iter()
            .position(|known| *known == atom)
            .expect("the clause's own atom");
        (self.reads[index])(value)
    }
}

impl ModelLetters for CellAtoms {
    crate::units::unguarded!();

    fn reads(
        &self,
        _atom: FormulaNodeId,
        _ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(if self.truth(atom, v(state, &instance.key)) {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }
}

/// The JSON of the key `state` carries.
pub(crate) fn key_json(state: &ProductStateRef) -> serde_json::Value {
    serde_json::from_slice(state.automaton_state.as_bytes()).expect("engine JSON key")
}

/// The distances of every `distance-history` bucket the key carries, sorted.
fn bucket_distances(state: &ProductStateRef) -> Vec<u64> {
    let key = key_json(state);
    let mut distances = Vec::new();
    for branch in key[2][1].as_array().expect("safety branches") {
        for memory in branch[1].as_array().expect("a branch's past memory") {
            if memory[1] != "distance-history" {
                continue;
            }
            for bucket in memory[2].as_array().expect("buckets") {
                let distance = bucket[0].as_str().expect("a decimal distance");
                distances.push(distance.parse().expect("a small distance"));
            }
        }
    }
    distances.sort_unstable();
    distances
}

/// The entries of `certificate` whose model state is `state`'s, under the
/// cycle keys the checker writes.
fn entries_at(
    certificate: &ClosureCertificate,
    system: &ProtocolSystem<'_, Sc>,
    state: &ProtocolState<Sc>,
) -> Vec<ProductStateRef> {
    let (key, _) = system
        .state_key(state, &TestRoot::new().exec())
        .expect("encodes");
    let key = fsl_eval::simulation::StateKey::from_canonical_bytes(key);
    certificate
        .states
        .iter()
        .filter(|entry| entry.model_state == key)
        .cloned()
        .collect()
}

/// The initial state of `system` and the one `kind` step from `state`.
fn after(
    system: &ProtocolSystem<'_, Sc>,
    state: &ProtocolState<Sc>,
    kind: StepKind,
) -> ProtocolState<Sc> {
    system
        .successors(state, &mut TestRoot::new().exec())
        .expect("expansion")
        .successors
        .into_iter()
        .find(|(step, _)| step.kind() == kind)
        .unwrap_or_else(|| panic!("a {kind:?} step is enabled"))
        .1
}

/// The product states of `case`'s TP-3 clause over `protocol` that a
/// breadth-first walk of the protocol system reaches before the clause's
/// monitor rejects, each keyed under the clause's own context, and the
/// rejecting key `["safety",[]]`: a certificate that holds every state the
/// walk of a violated clause reached, which the checker rejects `BadState`.
fn walked_before_violation(
    case: &Case,
    protocol: &str,
    reads: &[fn(i64) -> bool],
) -> (ClosureCertificate, fsl_eval::automaton::AutomatonStateKey) {
    use fsl_eval::automaton::{
        translate_counted, Atom, ContextBinding, Letter, Monitor, SafetyStates, StateContext,
        SubjectKind,
    };
    let subject = case.subject(protocol);
    let system = sc_system(&subject).with_cycle_keys(std::collections::BTreeSet::new());
    let clause = case.clause();
    let identity = ClauseIdentity::resolve(
        fsl_package::provide_package,
        &case.checked,
        &case.documents.packages,
        clause,
        &case.temporal_clock_selections,
        (fixture_bounds(), fixture_storage()),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("the package declares the clause");
    let binding = vec![ContextBinding::instance(
        identity.over().expect("an over node"),
        "c",
    )];
    let evaluator_clause = clause;
    let context = StateContext::clause(&evaluator_clause, identity.occurrence().clone(), binding);
    let keys = SafetyStates::clause(&evaluator_clause, &context, SubjectKind::Protocol)
        .expect("translates");
    let evaluator_clause = clause;
    let mut monitor = Monitor::bad_prefix(
        translate_counted(&evaluator_clause, 256, filament_exact::Cancel::new())
            .expect("translates"),
        256,
    )
    .expect("a safety automaton");
    let uncounted = monitor.automaton().uncounted();
    let letter = |state: &ProtocolState<Sc>, counted: bool| {
        let model = system.atom_state(state).into_owned();
        let mut letter = Letter::default();
        for (index, read) in reads.iter().enumerate() {
            if read(v(&model, "c")) {
                letter = letter.with(Atom::new(index).expect("an atom"));
            }
        }
        match uncounted {
            Some(uncounted) if !counted => letter.with(uncounted),
            _ => letter,
        }
    };
    let model_key = |state: &ProtocolState<Sc>| {
        let (key, _) = system
            .state_key(state, &TestRoot::new().exec())
            .expect("encodes");
        fsl_eval::simulation::StateKey::from_canonical_bytes(key)
    };
    let rejecting = keys.key(&[]).expect("encodes");
    let start = monitor.initial().expect("initial state");
    let mut states = std::collections::BTreeSet::new();
    let mut seen = std::collections::BTreeSet::new();
    let mut queue = std::collections::VecDeque::new();
    let mut reach = |monitor: &mut Monitor<fsl_eval::automaton::PropertyAutomaton>,
                     state: ProtocolState<Sc>,
                     before: fsl_eval::automaton::StateId,
                     counted: bool,
                     queue: &mut std::collections::VecDeque<(
        ProtocolState<Sc>,
        fsl_eval::automaton::StateId,
    )>| {
        let next = monitor
            .step(before, letter(&state, counted))
            .expect("steps");
        if monitor.is_rejecting(next).expect("a known state") {
            return;
        }
        let configurations = monitor
            .configurations(next, keys.max_key_bytes())
            .expect("resolves");
        let at = ProductStateRef {
            model_state: model_key(&state),
            automaton_state: keys.key(&configurations).expect("encodes"),
        };
        if seen.insert(at.clone()) {
            states.insert(at);
            queue.push_back((state, next));
        }
    };
    for initial in system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle")
    {
        reach(&mut monitor, initial, start, true, &mut queue);
    }
    while let Some((state, at)) = queue.pop_front() {
        let successors = system
            .successors(&state, &mut TestRoot::new().exec())
            .expect("expansion")
            .successors;
        if successors.is_empty() {
            reach(&mut monitor, state, at, true, &mut queue);
            continue;
        }
        for (transition, next) in successors {
            reach(&mut monitor, next, at, transition.counts(), &mut queue);
        }
    }
    (
        ClosureCertificate {
            states: states.into_iter().collect(),
        },
        rejecting,
    )
}

/// The canonical protocol keys of every state `system` reaches, under the
/// cycle keys the checker writes.
fn reachable_keys(
    system: &ProtocolSystem<'_, Sc>,
) -> std::collections::BTreeSet<fsl_eval::simulation::StateKey> {
    let mut seen = std::collections::BTreeSet::new();
    let mut frontier = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle");
    while let Some(state) = frontier.pop() {
        let (key, _) = system
            .state_key(&state, &TestRoot::new().exec())
            .expect("encodes");
        if !seen.insert(fsl_eval::simulation::StateKey::from_canonical_bytes(key)) {
            continue;
        }
        frontier.extend(
            system
                .successors(&state, &mut TestRoot::new().exec())
                .expect("expansion")
                .successors
                .into_iter()
                .map(|(_, next)| next),
        );
    }
    seen
}

/// FR-338-AC-31 (bounds): a request whose `max_store_buffer`, `max_messages`
/// or `max_live_instances` differs from the run's is checked as FR-338-AC-21
/// and AC-22 state. The certificate of the repaired `Fill` TP-3 clause is
/// accepted under a request that carries the defaults explicitly (4, 4 and 3,
/// the run's own) and every model state it holds is a canonical cycle key of a
/// reached state. The repaired `Fill` on origin keeps one live instance, so a
/// smaller instance bound does not reject it; bounds that do change the
/// explored states are a follow-up.
#[trace("TC-525", "FR-338-AC-31")]
#[trace("TC-1230", "FR-338-AC-22")]
#[test]
fn a_tp3_certificate_is_checked_under_the_request_bounds() {
    let case = repaired_tp3(
        "on origin",
        "always (holds(k.v = 0) implies eventually[0,2] holds(k.v >= 2))",
    );
    let letters = CellAtoms::of(case.clause(), &[is_zero, at_least_two]);
    let outcome = case.check("Fill", &letters);
    let ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Closure(certificate),
        ..
    } = &outcome
    else {
        panic!("{:?}", outcome.stats());
    };
    let subject = case.subject("Fill");
    let system = sc_system(&subject).with_cycle_keys(std::collections::BTreeSet::new());
    let held: std::collections::BTreeSet<_> = certificate
        .states
        .iter()
        .map(|state| state.model_state.clone())
        .collect();
    assert_eq!(held, reachable_keys(&system));

    let limits = ModelCheckLimits::default();
    let check =
        |bounds| closure_check_bounded(&case, "Fill", &letters, certificate, &limits, bounds);
    assert!(matches!(
        check((None, None, None)),
        TemporalCertificateCheck::Accepted
    ));
    assert!(matches!(
        check((Some(4), Some(4), Some(3))),
        TemporalCertificateCheck::Accepted
    ));
}

fn repaired_tp3(activation: &str, formula: &str) -> Case {
    Case::new(&(fill_unit("self.v <= 1", "") + &tp3(activation, formula)))
}

/// FR-338-AC-31 (past): over the repaired `Fill`, whose counted steps are
/// `attempt(B)` and `attempt(A)` and whose `fork`, `join` and `finish` are
/// uncounted, `always (holds(k.v = 0) implies not once[1,2] holds(k.v >= 1))`
/// returns `Holds` with a certificate whose keys carry a `distance-history`
/// entry for `once[1,2]` in the past memory, accepted by `check_protocol_closure`,
/// so FR-127 settles `proved`, `Certified`. The key after `fork` is the key
/// before it (an uncounted step keeps every bucket distance), the bucket
/// distances the keys carry are `[]` before an attempt, `[0]` after one and
/// `[0, 1]` after two (a counted step raises each by one and adds a
/// distance-zero bucket), and the certificate with the key after an `attempt`
/// replaced by the key before it is rejected `SuccessorMissing` at the reached
/// state. `max_states` one below the closure's product states
/// stops `LimitReached{MaxStates, ..}`, settled `incomplete`.
#[trace("TC-525", "FR-338-AC-31")]
#[trace("TC-525", "FR-127-AC-1")]
#[test]
fn a_past_tp3_clause_over_the_repaired_fill_keys_distance_history() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let case = repaired_tp3(
        "on origin",
        "always (holds(k.v = 0) implies not once[1,2] holds(k.v >= 1))",
    );
    let letters = CellAtoms::of(case.clause(), &[is_zero, at_least_one]);
    let outcome = case.check("Fill", &letters);
    let ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Closure(certificate),
        ..
    } = &outcome
    else {
        panic!("{:?}", outcome.stats());
    };
    assert!(matches!(
        closure_check_over(&case, "Fill", &letters, certificate),
        TemporalCertificateCheck::Accepted
    ));

    assert!(certificate
        .states
        .iter()
        .any(
            |state| String::from_utf8_lossy(state.automaton_state.as_bytes())
                .contains("distance-history")
        ));

    let distances: std::collections::BTreeSet<Vec<u64>> =
        certificate.states.iter().map(bucket_distances).collect();
    for expected in [vec![], vec![0], vec![0, 1]] {
        assert!(
            distances.contains(&expected),
            "{expected:?} in {distances:?}"
        );
    }

    let subject = case.subject("Fill");
    let system = sc_system(&subject).with_cycle_keys(std::collections::BTreeSet::new());
    let origin = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle")
        .remove(0);
    let forked = after(&system, &origin, StepKind::Fork);
    let at_origin = entries_at(certificate, &system, &origin);
    let at_fork = entries_at(certificate, &system, &forked);
    assert_eq!((at_origin.len(), at_fork.len()), (1, 1));
    assert_eq!(at_origin[0].automaton_state, at_fork[0].automaton_state);

    let before_attempt = certificate
        .states
        .iter()
        .find(|state| bucket_distances(state).is_empty())
        .expect("a state before an attempt")
        .clone();
    let after_attempt = certificate
        .states
        .iter()
        .find(|state| bucket_distances(state) == [0])
        .expect("a state after one attempt")
        .clone();
    let mut replaced = certificate.clone();
    for state in &mut replaced.states {
        if *state == after_attempt {
            state.automaton_state = before_attempt.automaton_state.clone();
        }
    }
    assert_protocol_certificate_fields(
        closure_check_over(&case, "Fill", &letters, &replaced),
        TemporalCertificateCheck::Rejected(CertificateRejection {
            rule: CertificateRule::SuccessorMissing,
            at: CertificateLocus::ProductState(after_attempt),
        }),
    );

    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = certificate.states.len() - 1;
    let value = u64::try_from(certificate.states.len() - 1).expect("a small closure");
    assert_protocol_certificate_fields(
        closure_check_with(&case, "Fill", &letters, certificate, &limits),
        TemporalCertificateCheck::Stopped(IncompleteCause::Stopped {
            stop: Box::new(ModelCheckLimit::MaxStates.stop_record(value, None)),
        }),
    );
    match (case
        .record("Fill", &letters, outcome, &mut protocol_owner)
        .value())
    .native_value()
    {
        TerminalValue::Proved {
            basis: actual_basis,
            certification: actual_certification,
        } => {
            assert_eq!(actual_basis, &(ProofBasis::Exhaustive));
            assert_eq!(actual_certification, &(Certification::Certified));
        }
        actual => panic!("expected proved, got {actual:?}"),
    };
}

/// FR-338-AC-31 (future): over the repaired `Fill`, `always (holds(k.v = 0)
/// implies eventually[0,2] holds(k.v >= 2))` returns `Holds` whose key after
/// `fork` carries the `deadline` window `"2"` of its older activation, equal
/// to the initial key, accepted. The clause with `eventually[0,1] holds(k.v =
/// 3)` returns `Violated`, refuted through the production replay, and the
/// certificate a walk of it reached is rejected `BadState` under
/// `["safety",[]]`. The accepted certificate with every key's activation
/// replaced by `"each"` is rejected `ShapeMismatch`.
#[trace("TC-525", "FR-338-AC-31")]
#[test]
fn a_future_tp3_clause_over_the_repaired_fill_keeps_the_older_deadline() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let case = repaired_tp3(
        "on origin",
        "always (holds(k.v = 0) implies eventually[0,2] holds(k.v >= 2))",
    );
    let letters = CellAtoms::of(case.clause(), &[is_zero, at_least_two]);
    let outcome = case.check("Fill", &letters);
    let ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Closure(certificate),
        ..
    } = &outcome
    else {
        panic!("{:?}", outcome.stats());
    };
    assert!(matches!(
        closure_check_over(&case, "Fill", &letters, certificate),
        TemporalCertificateCheck::Accepted
    ));

    let subject = case.subject("Fill");
    let system = sc_system(&subject).with_cycle_keys(std::collections::BTreeSet::new());
    let origin = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle")
        .remove(0);
    let forked = after(&system, &origin, StepKind::Fork);
    let at_origin = entries_at(certificate, &system, &origin);
    let at_fork = entries_at(certificate, &system, &forked);
    assert_eq!((at_origin.len(), at_fork.len()), (1, 1));
    assert_eq!(at_origin[0].automaton_state, at_fork[0].automaton_state);
    assert!(
        String::from_utf8_lossy(at_fork[0].automaton_state.as_bytes())
            .contains("\"deadline\",\"2\""),
    );

    let mut each = certificate.clone();
    for state in &mut each.states {
        let mut key = key_json(state);
        key[1][2] = serde_json::json!("each");
        state.automaton_state = fsl_eval::automaton::AutomatonStateKey::imported(
            serde_json::to_vec(&key).expect("array-only key"),
        );
    }
    let least = each.states.iter().min().cloned().expect("a state");
    assert_protocol_certificate_fields(
        closure_check_over(&case, "Fill", &letters, &each),
        TemporalCertificateCheck::Rejected(CertificateRejection {
            rule: CertificateRule::ShapeMismatch,
            at: CertificateLocus::ProductState(least),
        }),
    );

    match (case
        .record("Fill", &letters, outcome, &mut protocol_owner)
        .value())
    .native_value()
    {
        TerminalValue::Proved {
            basis: actual_basis,
            certification: actual_certification,
        } => {
            assert_eq!(actual_basis, &(ProofBasis::Exhaustive));
            assert_eq!(actual_certification, &(Certification::Certified));
        }
        actual => panic!("expected proved, got {actual:?}"),
    };
    let short = repaired_tp3(
        "on origin",
        "always (holds(k.v = 0) implies eventually[0,1] holds(k.v = 3))",
    );
    let reads: [fn(i64) -> bool; 2] = [is_zero, is_three];
    let letters = CellAtoms::of(short.clause(), &reads);
    let outcome = short.check("Fill", &letters);
    assert!(
        matches!(outcome, ModelCheckOutcome::Violated { .. }),
        "{:?}",
        outcome.stats()
    );
    assert_eq!(
        short.label("Fill", &letters, outcome, &mut protocol_owner),
        ResultLabel::Refuted
    );
    let (walked, rejecting) = walked_before_violation(&short, "Fill", &reads);
    let TemporalCertificateCheck::Rejected(CertificateRejection {
        rule: CertificateRule::BadState,
        at: CertificateLocus::ProductState(at),
    }) = closure_check_over(&short, "Fill", &letters, &walked)
    else {
        panic!("the walked states end at a bad state");
    };
    assert_eq!(at.automaton_state, rejecting);
}

/// The closure checker runs its own zero-progress search (FR-338-AC-6): the
/// proof EN-1 writes when the thread at `A` can leave the uncounted cycle is
/// `Accepted` against its own claim, and the same certificate presented for
/// the `scheduling adversarial` claim, where that cycle is a fair behaviour
/// that keeps the interval open, is not accepted.
#[trace("TC-658", "FR-338-AC-6")]
#[test]
fn a_proof_that_relies_on_the_scheduler_is_not_accepted_for_the_adversarial_claim() {
    let letters = CellV(|value| value == 1);
    let check = |case: &Case, certificate: &_| {
        let request = protocol_request_with_provision(
            case,
            case.subject("P"),
            ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            None,
            None,
            None,
            None,
        );
        check_protocol_closure(
            &request,
            certificate,
            &ModelCheckLimits::default(),
            &mut TestRoot::new().exec(),
        )
        .expect("the package's own subject admits")
    };
    let fair = lossy_channel("");
    let outcome = fair.check("P", &letters);
    let ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Closure(certificate),
        ..
    } = &outcome
    else {
        panic!("the thread can leave the cycle, so the claim holds: {outcome:?}");
    };
    assert!(matches!(
        check(&fair, certificate),
        TemporalCertificateCheck::Accepted
    ));
    let adversarial = lossy_channel("scheduling adversarial;");
    assert!(!matches!(
        check(&adversarial, certificate),
        TemporalCertificateCheck::Accepted
    ));
}

/// FR-205-AC-16: EN-1 explores finitely many product states for an
/// unbounded `repeat` whose business-effect ordinals no clause reads, and
/// settles `Holds`. The product search keys its visited states by the
/// read-aware cycle identity, so the loop closes after one iteration. Before
/// that the concrete key held the effect ordinals and every loop step was a
/// new product state (709318 states, request r12013). `max_states` is capped
/// at 2000, far above any finite closure of this fixture.
#[trace("TC-650", "FR-205-AC-16")]
#[test]
fn an_unread_effect_loop_settles_holds_in_the_production_check() {
    let run = "sequence Main { repeat Loop by w visible () while { true } sequence Body { \
        attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) { true }; \
        effect Paid of Main::Loop::Body::Pay as (paid: M::Cell) { true }; \
    } }";
    let body = contracts("self.v = 0")
        + &protocol("Charge", "", run, "d")
        + &claim("always holds(k.v = 0)").replace("using tb over", "using t0 over");
    let case = Case::new(&body);
    let letters = CellV(|value| value == 0);
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 2000;
    let request = ProtocolCheckRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        workers: 1,
        temporal_clock_selections: &case.temporal_clock_selections,
        subject: case.subject("Charge"),
        item: ModelCheckItem::Clause {
            clause: case.clause(),
            letters: &letters,
        },
        constraint: None,
        max_depth: None,
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
        limits,
        ignore_memory_constraints: false,
    };
    let outcome = fsl_analyze::model_check::check_protocol(request, &mut TestRoot::new().exec())
        .expect("the protocol checks");
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "an unread effect loop closes and is proved: {outcome:?}"
    );
}

/// FR-205-AC-16 and AC-17, the opposite direction of
/// `an_unread_effect_loop_settles_holds_in_the_production_check`: the same
/// unbounded `repeat` over a read set that names the `Paid` effect keeps each
/// loop step's ordinal apart, so the search never closes the loop and never
/// proves the claim. The run is capped at the depth bound 8 : the `Paid`
/// ordinal grows with every iteration, so no two states on a path share a
/// visited key and the search ends `BoundReached`; with the effect unread the
/// same run closes after one iteration and settles `Holds`. The
/// read set is supplied, not derived from a clause.
#[trace("TC-650", "FR-205-AC-16", "FR-205-AC-17")]
#[test]
fn a_read_effect_loop_is_never_proved_in_the_production_check() {
    let run = "sequence Main { repeat Loop by w visible () while { true } sequence Body { \
        attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) { true }; \
        effect Paid of Main::Loop::Body::Pay as (paid: M::Cell) { true }; \
    } }";
    let body = contracts("self.v = 0")
        + &protocol("Charge", "", run, "d")
        + &claim("always holds(k.v = 0)").replace("using tb over", "using t0 over");
    let case = Case::new(&body);
    let letters = CellV(|value| value == 0);
    let effect = case
        .checked
        .checked()
        .protocol("Charge")
        .expect("the protocol checks")
        .controls()
        .controls()
        .iter()
        .find(|control| {
            control.kind() == filament_semantic_value::protocol::ProtocolNodeKind::Effect
        })
        .expect("the Paid effect node checks")
        .node();
    let check = |reads: CycleReads| {
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_states = 2000;
        let request = ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &case.temporal_clock_selections,
            subject: case.subject("Charge"),
            item: ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            constraint: None,
            max_depth: Some(8),
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits,
            ignore_memory_constraints: false,
        };
        check_protocol_with_cycle_reads(request, &reads, &mut TestRoot::new().exec())
            .expect("the protocol checks")
    };
    let read = CycleReads {
        effect: EffectReads::Nodes(std::collections::BTreeSet::from([effect])),
        ..CycleReads::unread()
    };
    let outcome = check(read);
    assert!(
        matches!(outcome, ModelCheckOutcome::BoundReached { .. }),
        "a read effect keeps its ordinals apart, so the loop does not close: {outcome:?}"
    );
    let outcome = check(CycleReads::unread());
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "an unread effect closes the loop and is proved: {outcome:?}"
    );
}

/// FR-205-AC-16 and FR-205 "preserve concrete occurrence keys for replay and
/// lasso output": the search's visited key forgets the unread `Paid` ordinal,
/// but a counterexample that passes through the effect carries the concrete
/// post-states, so the production replay accepts it. The protocol runs `Pay`
/// and `Paid` once and ends; `eventually holds(k.v = 3)` never holds on the
/// cell (`v` stays 0), so the claim is refuted at the terminal stutter after
/// the effect.
#[trace("TC-650", "FR-205-AC-16")]
#[test]
fn a_counterexample_through_an_unread_effect_replays_with_its_ordinals() {
    let mut protocol_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let run = "sequence Main { sequence Body { \
        attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) { true }; \
        effect Paid of Main::Body::Pay as (paid: M::Cell) { true }; \
    } }";
    let body = contracts("self.v = 0")
        + &protocol("Charge", "", run, "d")
        + &claim("eventually holds(k.v = 3)").replace("using tb over", "using t0 over");
    let case = Case::new(&body);
    let letters = CellV(|value| value == 3);
    let outcome = case.check("Charge", &letters);
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("the claim is refuted: {outcome:?}");
    };
    assert!(
        counterexample
            .prefix
            .iter()
            .any(|step| step.transition.business_effect().is_some()),
        "the counterexample passes through the Paid effect: {counterexample:?}"
    );
    assert_eq!(
        case.label("Charge", &letters, outcome, &mut protocol_owner),
        ResultLabel::Refuted
    );
}

/// `claim` over `k: M::Cell` that also captures the identity of the `Paid`
/// effect of `Charge` (FSpec FR-828), so the clause reads that effect.
fn effect_reading_claim() -> String {
    claim(
        "capture e: Option<filament::protocol::EffectOccurrence> = \
         filament::protocol::effect(Charge::Paid); always holds(k.v = 0)",
    )
}

/// FR-205-AC-17: a clause whose capture reads the identity of an effect
/// reports exactly that effect node as read, and the clause with no step read
/// reports none. The expected sets are derived by hand: the clause names one
/// node, the `Paid` effect, and no message or delivery.
#[trace("TC-650", "FR-205-AC-17")]
#[test]
fn a_clause_reports_the_effect_node_its_capture_reads() {
    let run = "sequence Main { repeat Loop by w visible () while { true } sequence Body { \
        attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) { true }; \
        effect Paid of Main::Loop::Body::Pay as (paid: M::Cell) { true }; \
    } }";
    let with = |claim: String| {
        let body = contracts("self.v = 0") + &protocol("Charge", "", run, "d") + &claim;
        Case::new(&body)
    };
    let reading = with(effect_reading_claim().replace("using tb over", "using t0 over"));
    let paid = reading
        .checked
        .checked()
        .protocol("Charge")
        .expect("the protocol checks")
        .controls()
        .controls()
        .iter()
        .find(|control| {
            control.kind() == filament_semantic_value::protocol::ProtocolNodeKind::Effect
        })
        .expect("the Paid effect node checks")
        .node();
    let reads = fsl_eval::simulation::protocol::clause_step_reads(
        &reading.checked.checked().temporal_clauses()[0],
    );
    assert_eq!(reads.effect, std::collections::BTreeSet::from([paid]));
    assert!(reads.message.is_empty() && reads.delivery.is_empty());
    let silent = with(claim("always holds(k.v = 0)").replace("using tb over", "using t0 over"));
    assert_eq!(
        fsl_eval::simulation::protocol::clause_step_reads(
            &silent.checked.checked().temporal_clauses()[0]
        ),
        fsl_eval::simulation::protocol::ClauseStepReads::default()
    );
}

/// The production check of `claim` over the unbounded `Charge` loop, with the
/// clause's own letters (the evaluator, the step reads and the position each
/// node is read at), to the depth bound 8.
fn production_check(
    claim: &str,
) -> ModelCheckOutcome<fsl_eval::simulation::protocol::ProtocolTransition> {
    let case = charge_case(&claim.replace("using tb over", "using t0 over"));
    let model = fsl_eval::simulation::model::ModelSystem::new(
        case.subject("Charge").model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let letters = model
        .clause_letters(
            &case.checked.checked().temporal_clauses()[0],
            &TestRoot::new().exec(),
        )
        .expect("the clause has letters");
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 2000;
    let request = ProtocolCheckRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        workers: 1,
        temporal_clock_selections: &case.temporal_clock_selections,
        subject: case.subject("Charge"),
        item: ModelCheckItem::Clause {
            clause: case.clause(),
            letters: &letters,
        },
        constraint: None,
        max_depth: Some(8),
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
        limits,
        ignore_memory_constraints: false,
    };
    fsl_analyze::model_check::check_protocol(request, &mut TestRoot::new().exec())
        .expect("the protocol checks")
}

/// FR-205-AC-16 and AC-17 through the production letters: the same unbounded
/// `repeat`, the clause evaluated by its own letters. A clause that reads the
/// `Paid` effect keeps each iteration's ordinal apart, so the run reaches the
/// depth bound 8 and is never proved; the same clause with no step read
/// closes the loop after one iteration and settles `Holds`.
#[trace("TC-650", "FR-205-AC-16", "FR-205-AC-17")]
#[test]
fn a_clause_that_reads_the_effect_is_never_proved_by_the_production_check() {
    let silent = production_check(&claim("always holds(k.v = 0)"));
    assert!(
        matches!(silent, ModelCheckOutcome::Holds { .. }),
        "an unread effect closes the loop: {silent:?}"
    );
    let capture = production_check(&effect_reading_claim());
    assert!(
        matches!(capture, ModelCheckOutcome::BoundReached { .. }),
        "a captured effect read keeps its ordinals apart: {capture:?}"
    );
    let holds = production_check(&claim(
        "always holds(present(filament::protocol::effect(Charge::Paid)) \
         or not present(filament::protocol::effect(Charge::Paid)))",
    ));
    assert!(
        matches!(holds, ModelCheckOutcome::BoundReached { .. }),
        "a `holds` atom that reads the effect keeps its ordinals apart: {holds:?}"
    );
}

/// FSpec FR-828 "Values at a position": the read is `some` exactly at the
/// `event` step of the node, so `never present(effect(Paid))` is violated
/// there and by no earlier step, and the `Paid` node's own `attempt` step
/// before it reads `none`.
#[trace("TC-650", "FSpec-FR-828-AC-3")]
#[test]
fn an_effect_read_is_present_at_the_event_step_and_nowhere_else() {
    let outcome = production_check(&claim(
        "always holds(not present(filament::protocol::effect(Charge::Paid)))",
    ));
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the read is present at the Paid event: {outcome:?}");
    };
    let steps: Vec<_> = counterexample
        .prefix
        .iter()
        .map(|step| step.transition.business_effect().is_some())
        .collect();
    assert_eq!(
        steps.last(),
        Some(&true),
        "the violation is at the event step: {counterexample:?}"
    );
    assert_eq!(
        steps.iter().filter(|effect| **effect).count(),
        1,
        "no earlier step reads the effect: {counterexample:?}"
    );
}

/// The `Charge` run of the effect-reading tests: an unbounded `repeat` over an
/// attempt and its `Paid` effect.
const CHARGE_RUN: &str = "sequence Main { repeat Loop by w visible () while { true } \
    sequence Body { \
    attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) { true }; \
    effect Paid of Main::Loop::Body::Pay as (paid: M::Cell) { true }; \
} }";

/// The `Charge` case with the temporal clause text `clause`.
fn charge_case(clause: &str) -> Case {
    Case::new(&(contracts("self.v = 0") + &protocol("Charge", "", CHARGE_RUN, "d") + clause))
}

/// FR-205-AC-17: every expression root of a clause reports the step reads it
/// holds. Each clause below reads the `Paid` effect in exactly one root (a
/// capture, a `holds` condition, an activation guard), so
/// the expected set is the one `Paid` node for each and a walk that drops that
/// root reports none. A window aggregate has no row: the checker refuses an
/// aggregate atom over a model or protocol subject (`AggregateModelSubject`),
/// so no clause that can read a protocol step carries one.
#[trace("TC-650", "FR-205-AC-17")]
#[test]
fn each_expression_root_of_a_clause_reports_the_step_reads_it_holds() {
    let read = "present(filament::protocol::effect(Charge::Paid))";
    let clauses = [
        (
            "capture",
            format!(
                "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin \
                 {{ capture e: Option<filament::protocol::EffectOccurrence> = \
                 filament::protocol::effect(Charge::Paid); always holds(k.v = 0) }}\n"
            ),
        ),
        (
            "holds condition",
            format!(
                "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" on origin \
                 {{ always holds({read}) }}\n"
            ),
        ),
        (
            "activation guard",
            format!(
                "temporal Claim using t0 over (k: M::Cell) clock \"model-steps\" \
                 on each (t: M::Cell) when ({read}) {{ always holds(k.v = 0) }}\n"
            ),
        ),
    ];
    for (root, clause) in clauses {
        let case = charge_case(&clause);
        let paid = case
            .checked
            .checked()
            .protocol("Charge")
            .expect("the protocol checks")
            .controls()
            .controls()
            .iter()
            .find(|control| {
                control.kind() == filament_semantic_value::protocol::ProtocolNodeKind::Effect
            })
            .expect("the Paid effect node checks")
            .node();
        let reads = fsl_eval::simulation::protocol::clause_step_reads(
            &case.checked.checked().temporal_clauses()[0],
        );
        assert_eq!(
            reads,
            fsl_eval::simulation::protocol::ClauseStepReads {
                protocols: std::collections::BTreeSet::from([case
                    .checked
                    .checked()
                    .protocols()
                    .iter()
                    .position(|protocol| protocol.name() == "Charge")
                    .expect("the Charge protocol has a declaration index")]),
                effect: std::collections::BTreeSet::from([paid]),
                ..Default::default()
            },
            "the {root} root reports its read"
        );
    }
}

/// FR-205-AC-16 and AC-17 through the independent closure checker: the
/// closure certificate of the clause that reads no step identity closes the
/// loop after one iteration, so the checker accepts it for that clause. The
/// same certificate offered for the clause that captures the `Paid`
/// identity is not accepted: the checker keeps that effect's ordinals in its
/// keys, as the search does, so the certificate's quotient states are not
/// closed. The checker built with no read line would accept both.
#[trace("TC-650", "FR-205-AC-16", "FR-205-AC-17")]
#[test]
fn the_closure_checker_keeps_a_read_effects_ordinals_apart() {
    let silent =
        charge_case(&claim("always holds(k.v = 0)").replace("using tb over", "using t0 over"));
    let reading = charge_case(&effect_reading_claim().replace("using tb over", "using t0 over"));
    let letters = CellV(|value| value == 0);
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 2000;
    let request = ProtocolCheckRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        workers: 1,
        temporal_clock_selections: &silent.temporal_clock_selections,
        subject: silent.subject("Charge"),
        item: ModelCheckItem::Clause {
            clause: silent.clause(),
            letters: &letters,
        },
        constraint: None,
        max_depth: None,
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
        limits,
        ignore_memory_constraints: false,
    };
    let ModelCheckOutcome::Holds { certificate, .. } =
        fsl_analyze::model_check::check_protocol(request, &mut TestRoot::new().exec())
            .expect("the protocol checks")
    else {
        panic!("an unread effect loop is proved");
    };
    let ProofCertificate::Closure(certificate) = &certificate else {
        panic!("a safety clause holds with a closure: {certificate:?}");
    };
    assert!(matches!(
        closure_check_over(&silent, "Charge", &letters, certificate),
        TemporalCertificateCheck::Accepted
    ));
    let checked = closure_check_over(&reading, "Charge", &letters, certificate);
    assert!(
        !matches!(checked, TemporalCertificateCheck::Accepted),
        "a clause that reads the effect does not accept the quotient closure: {checked:?}"
    );
}

const READ_TAUTOLOGY: &str = "always holds(present(filament::protocol::effect(Charge::Paid)) \
     or not present(filament::protocol::effect(Charge::Paid)))";

/// FSpec FR-828-AC-3 through the independent checker: a read
/// clause over a finite protocol settles `Holds` with a closure certificate,
/// and the checker, which builds its own letters, derives the protocol
/// position of each edge from the edge's transition and accepts it.
#[trace("TC-650", "FSpec-FR-828-AC-3")]
#[test]
fn the_closure_checker_certifies_a_read_clause_at_its_own_positions() {
    let run = "sequence Main { \
        attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) { true }; \
        effect Paid of Main::Pay as (paid: M::Cell) { true }; }";
    let body = contracts("self.v = 0")
        + &protocol("Charge", "", run, "d")
        + &claim(READ_TAUTOLOGY).replace("using tb over", "using t0 over");
    let case = Case::new(&body);
    let model = fsl_eval::simulation::model::ModelSystem::new(
        case.subject("Charge").model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let letters = model
        .clause_letters(
            &case.checked.checked().temporal_clauses()[0],
            &TestRoot::new().exec(),
        )
        .expect("the clause has letters");
    let outcome = case.check("Charge", &letters);
    let ModelCheckOutcome::Holds {
        certificate: fsl_replay::ProofCertificate::Closure(certificate),
        ..
    } = outcome
    else {
        panic!("the finite read clause is proved with a closure: {outcome:?}");
    };
    let request = protocol_request_with_provision(
        &case,
        case.subject("Charge"),
        ModelCheckItem::Clause {
            clause: case.clause(),
            letters: &letters,
        },
        None,
        None,
        None,
        None,
    );
    let checked = fsl_replay::check_protocol_closure(
        &request,
        &certificate,
        &ModelCheckLimits::default(),
        &mut TestRoot::new().exec(),
    );
    assert!(
        matches!(checked.as_ref(), Ok(TemporalCertificateCheck::Accepted)),
        "the checker reads the step identity at the edge's own position: {checked:?}"
    );
}

/// FR-205-AC-17 (`Charge3`) and FSpec FR-828-AC-3: `Charge` with a second effect
/// node declared after the `repeat`, whose clause reads `effect(Close's
/// Other)`. `Paid` stays outside the read set, so the loop closes after one
/// iteration and the production check settles `Holds` with a closure; `Close`
/// is never enabled, so the read is `none` at every position. The
/// independent checker derives its own position per edge and accepts the same
/// certificate; with no position it refuses at the first atom.
#[trace("TC-650", "FR-205-AC-17", "FSpec-FR-828-AC-3")]
#[test]
fn the_closure_checker_certifies_the_charge3_clause_that_reads_the_other_effect() {
    let run = "sequence Main { repeat Loop by w visible () while { true } sequence Body { \
        attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) { true }; \
        effect Paid of Main::Loop::Body::Pay as (paid: M::Cell) { true }; \
        } \
        attempt Close by w on M::Cell::touch contracts [TouchPre] as (c: Boolean) { true }; \
        effect Other of Main::Close as (other: M::Cell) { true }; }";
    let body = contracts("self.v = 0")
        + &protocol("Charge3", "", run, "d")
        + &claim("always holds(not present(filament::protocol::effect(Charge3::Other)))")
            .replace("using tb over", "using t0 over");
    let case = Case::new(&body);
    let model = fsl_eval::simulation::model::ModelSystem::new(
        case.subject("Charge3").model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let letters = model
        .clause_letters(
            &case.checked.checked().temporal_clauses()[0],
            &TestRoot::new().exec(),
        )
        .expect("the clause has letters");
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 2000;
    let request = ProtocolCheckRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        workers: 1,
        temporal_clock_selections: &case.temporal_clock_selections,
        subject: case.subject("Charge3"),
        item: ModelCheckItem::Clause {
            clause: case.clause(),
            letters: &letters,
        },
        constraint: None,
        max_depth: None,
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
        limits,
        ignore_memory_constraints: false,
    };
    let outcome = fsl_analyze::model_check::check_protocol(request, &mut TestRoot::new().exec())
        .expect("the protocol checks");
    let ModelCheckOutcome::Holds {
        certificate: fsl_replay::ProofCertificate::Closure(certificate),
        ..
    } = outcome
    else {
        panic!("the Charge3 read clause is proved with a closure: {outcome:?}");
    };
    let request = protocol_request_with_provision(
        &case,
        case.subject("Charge3"),
        ModelCheckItem::Clause {
            clause: case.clause(),
            letters: &letters,
        },
        None,
        None,
        None,
        None,
    );
    let checked = fsl_replay::check_protocol_closure(
        &request,
        &certificate,
        &ModelCheckLimits::default(),
        &mut TestRoot::new().exec(),
    );
    assert!(
        matches!(checked.as_ref(), Ok(TemporalCertificateCheck::Accepted)),
        "the checker certifies the Charge3 read clause: {checked:?}"
    );
}

/// FSpec FR-828-AC-8: a step read over an `activation on each` subject is
/// read per obligation instance by the safety engine (QSL-4251), so the run
/// is no longer refused as instance-scoped; the liveness refusal is
/// `step_identity_reads::a_liveness_step_read_over_an_on_each_protocol_is_refused`.
#[trace("TC-650", "FSpec-FR-828-AC-8")]
#[test]
fn a_step_read_over_an_on_each_subject_is_read_per_instance() {
    let unit = contracts("self.v = 0")
        + &protocol("Charge", "", CHARGE_RUN, "d")
            .replace("on origin {", "on each (x: M::Cell) when (true) {");
    let case =
        Case::new(&(unit + &claim(READ_TAUTOLOGY).replace("using tb over", "using t0 over")));
    let model = fsl_eval::simulation::model::ModelSystem::new(
        case.subject("Charge").model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let letters = model
        .clause_letters(
            &case.checked.checked().temporal_clauses()[0],
            &TestRoot::new().exec(),
        )
        .expect("the clause has letters");
    let request = ProtocolCheckRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        workers: 1,
        temporal_clock_selections: &case.temporal_clock_selections,
        subject: case.subject("Charge"),
        item: ModelCheckItem::Clause {
            clause: case.clause(),
            letters: &letters,
        },
        constraint: None,
        max_depth: Some(4),
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: Some(1),
        limits: ModelCheckLimits::default(),
        ignore_memory_constraints: false,
    };
    let outcome = fsl_analyze::model_check::check_protocol(request, &mut TestRoot::new().exec())
        .expect("a step read over an on-each subject is read per instance");
    // The read of a tautology over the `on each` `Charge` has no counterexample
    // and, with one live instance allowed, settles `instance-bound-reached`:
    // never `Violated`, never proved.
    assert!(
        matches!(
            outcome,
            ModelCheckOutcome::Undecided {
                cause: fsl_replay::UndecidedCause::InstanceBoundReached { bound, .. },
                ..
            } if bound.value == 1
        ),
        "{outcome:?}"
    );
}

/// FSpec FR-828-AC-3: a `send` step carries its message at the send node, and
/// a `receive` step its message and its delivery at the receive node, as two
/// different identities. A swap of the message and delivery fields, or a
/// dropped `send` arm, changes what these positions hold.
#[trace("TC-650", "FSpec-FR-828-AC-3")]
#[test]
fn a_send_carries_its_message_and_a_receive_its_message_and_delivery() {
    use filament_checked::node::StepIdentityField::{Delivery, Effect, Message};
    let members = "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) \
         { true } delivery unknown capacity 2 overflow block;";
    let run = "sequence Main { send S1 via ch as (s1: Boolean) { s1 }; \
         receive R1 via ch of S1 as (r1: Boolean) { true }; }";
    let unit = contracts("self.v <= 1") + &protocol("P", members, run, "d");
    let case = Case::new(&(unit + &claim("always[0,1] holds(k.v >= 0)")));
    let node_of = |kind| {
        case.checked
            .checked()
            .protocol("P")
            .expect("the protocol checks")
            .controls()
            .controls()
            .iter()
            .find(|control| control.kind() == kind)
            .expect("the node checks")
            .node()
            .index()
    };
    let send = node_of(filament_semantic_value::protocol::ProtocolNodeKind::Send);
    let receive = node_of(filament_semantic_value::protocol::ProtocolNodeKind::Receive);
    let subject = case.subject("P");
    let system = crate::fill::concrete_sc_system(&subject);
    let mut state = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle")
        .remove(0);
    let mut step = |kind| {
        let (transition, next) = system
            .successors(&state, &mut TestRoot::new().exec())
            .expect("expansion")
            .successors
            .into_iter()
            .find(|(step, _)| step.kind() == kind)
            .expect("the step is enabled");
        state = next;
        transition
    };
    let sent = step(StepKind::Send);
    let received = step(StepKind::Receive);
    let at_send = system.step_position(Some(&sent)).expect("a position");
    let at_receive = system.step_position(Some(&received)).expect("a position");
    let text = |position: &fsl_semantics::model::object_environment::StepPosition, field, node| {
        position
            .identity(field, node)
            .map(|bytes| String::from_utf8(bytes.to_vec()).expect("canonical JSON"))
    };
    assert!(text(&at_send, Message, send).is_some_and(|text| text.contains("message-occurrence")));
    assert_eq!(text(&at_send, Delivery, send), None);
    assert_eq!(text(&at_send, Message, receive), None);
    assert_eq!(text(&at_send, Effect, send), None);
    assert!(
        text(&at_receive, Message, receive).is_some_and(|text| text.contains("message-occurrence"))
    );
    let transition = fsl_eval::simulation::protocol::transition_json(&received).expect("receive");
    assert_eq!(transition["delivery"], "0");
    let read = at_receive
        .identity(Delivery, receive)
        .expect("delivery read");
    assert_eq!(
        crate::fill::json_of(read),
        serde_json::json!({
            "type": "delivery-identity",
            "message": transition["message"],
            "index": transition["delivery"]
        })
    );
    assert_eq!(text(&at_receive, Message, send), None);
    let initial = system.step_position(None).expect("a position");
    assert_eq!(text(&initial, Message, send), None);
}

/// Complete a closure certificate for `case`'s claim by asking the checker for
/// each missing product state, until it accepts or rejects for another
/// reason. The checker reads the clause with its own letters.
fn checker_completes(case: &Case, protocol: &str) -> TemporalCertificateCheck {
    let model = fsl_eval::simulation::model::ModelSystem::new(
        case.subject(protocol).model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let letters = model
        .clause_letters(
            &case.checked.checked().temporal_clauses()[0],
            &TestRoot::new().exec(),
        )
        .expect("the clause has letters");
    let mut certificate = ClosureCertificate { states: Vec::new() };
    for _ in 0..500 {
        let checked = closure_check_over(case, protocol, &letters, &certificate);
        match checked {
            TemporalCertificateCheck::Rejected(CertificateRejection {
                rule: CertificateRule::InitialMissing | CertificateRule::SuccessorMissing,
                at: CertificateLocus::ProductState(at),
            }) => certificate.states.push(at),
            other => return other,
        }
    }
    panic!("the certificate did not converge")
}

fn assert_bad_state(checked: &TemporalCertificateCheck, why: &str) {
    assert!(
        matches!(
            checked,
            TemporalCertificateCheck::Rejected(CertificateRejection {
                rule: CertificateRule::BadState,
                ..
            })
        ),
        "{why}: {checked:?}"
    );
}

/// FSpec FR-828-AC-3 (negative): over the plain `Charge` with one `Paid`
/// effect, the effect read is present at the `Paid` event, so `always
/// holds(not present(effect(Paid)))` is false and the checker rejects it
/// `BadState`; a checker that gave every edge the empty position would read
/// `none` throughout and accept.
#[trace("TC-650", "FSpec-FR-828-AC-3")]
#[test]
fn the_closure_checker_rejects_a_read_clause_false_at_the_effect_step() {
    let run = "sequence Main { \
        attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) { true }; \
        effect Paid of Main::Pay as (paid: M::Cell) { true }; }";
    let case = Case::new(
        &(contracts("self.v = 0")
            + &protocol("Charge", "", run, "d")
            + &claim("always holds(not present(filament::protocol::effect(Charge::Paid)))")
                .replace("using tb over", "using t0 over")),
    );
    assert_bad_state(
        &checker_completes(&case, "Charge"),
        "the effect is present at its own step",
    );
}

/// The `Race` run: a branch `Pay; Paid` beside a branch that takes `Inc`
/// behind `depth` nested `parallel` forks, so `Inc` is enabled only after
/// `depth` fork steps. The state after both is entered by two different
/// steps: the `Paid` event (which reads present, with `k.v = 1`) and the
/// `Inc` step (which reads none).
///
/// The checker orders the steps out of a state by their canonical bytes,
/// which puts an attempt, then an event, then a fork. The nested forks delay
/// the `Inc` route, so the checker reaches shared states first through `Inc`
/// (reading none) and meets `Paid` (reading present) at them later. How many
/// forks it takes depends on the search (the safety walk needs one, the
/// bounded walk three at the window the test uses), so the test covers both.
fn race_run(pay_first: bool, depth: usize) -> String {
    let touch =
        "attempt Pay by w on M::Cell::touch contracts [TouchPre] as (p: Boolean) { true }; ";
    let pay_branch = format!(
        "branch left sequence L {{ {touch} \
         effect Paid of Main::Both::left::L::Pay as (paid: M::Cell) {{ true }}; }}"
    );
    let mut inner = "attempt Inc by w on M::Cell::inc contracts [IncPre, IncPost] \
         as (a: Boolean) { true };"
        .to_owned();
    for level in 0..depth {
        inner = format!(
            "parallel D{level} {{ branch x sequence S{level} {{ {inner} }} \
             branch y attempt Idle{level} by w on M::Cell::touch contracts [TouchPre] \
             as (i{level}: Boolean) {{ true }}; }} join all [x, y];"
        );
    }
    let inc_branch = format!("branch right sequence R {{ {inner} }}");
    let (first, second) = if pay_first {
        (pay_branch, inc_branch)
    } else {
        (inc_branch, pay_branch)
    };
    format!("sequence Main {{ parallel Both {{ {first} {second} }} join all [left, right]; }}")
}

/// FSpec FR-828-AC-3 (soundness): a clause that reads a step identity is
/// read at every edge into a state, not only the first, so a violation at a
/// later edge into an already-reached state is rejected. The clause is false
/// only when the `Paid` event follows the `Inc` step (`k.v = 1`); the state
/// after both is also entered by the `Inc` step last, which reads none, and
/// the checker reaches it that way first. The unbounded `always` is held
/// against the safety walk's state dedup, and the two `always[0, N]` windows
/// against the bounded walk's per-state reading cache: each case was
/// accepted by the checker with the matching state-keyed reuse restored.
#[trace("TC-650", "FSpec-FR-828-AC-3")]
#[test]
fn the_closure_checker_reads_every_edge_into_a_state_for_a_read_clause() {
    let false_read = "not present(filament::protocol::effect(Race::Paid)) or k.v = 0";
    let mut missed = Vec::new();
    for pay_first in [true, false] {
        for (depth, window) in [(1, ""), (1, "[0,3]"), (3, "[0,6]")] {
            let formula = format!("always{window} holds({false_read})");
            let clause = claim(&formula);
            let clause = if window.is_empty() {
                clause.replace("using tb over", "using t0 over")
            } else {
                clause
            };
            let case = Case::new(
                &(contracts("self.v = 0")
                    + &protocol("Race", "", &race_run(pay_first, depth), "d")
                    + &clause),
            );
            let checked = checker_completes(&case, "Race");
            if !matches!(
                checked,
                TemporalCertificateCheck::Rejected(CertificateRejection {
                    rule: CertificateRule::BadState,
                    ..
                })
            ) {
                missed.push(format!("{formula} pay_first={pay_first}: {checked:?}"));
            }
        }
    }
    assert!(
        missed.is_empty(),
        "the checker accepted a false read clause: {missed:#?}"
    );
}

/// The `P` case of the send and receive tests: `S1` sends, `R1` receives it
/// over a channel with the `delivery` guarantee.
fn send_receive_case(formula: &str, delivery: &str) -> Case {
    let members = format!(
        "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) \
         {{ true }} delivery {delivery} capacity 2 overflow block;"
    );
    let run = "sequence Main { send S1 via ch as (s1: Boolean) { s1 }; \
         receive R1 via ch of S1 as (r1: Boolean) { true }; }";
    let unit = contracts("self.v <= 1") + &protocol("P", &members, run, "d");
    Case::new(&(unit + &claim(formula).replace("using tb over", "using t0 over")))
}

/// FSpec FR-828-AC-3 through the checker's own positions: a `send` step reads
/// its message at the send node, a `receive` step its message and its
/// delivery at the receive node, and no other step reads either. Each clause
/// below is false at exactly one of those reads, so the checker rejects it
/// `BadState`; the last holds because the reads are `none` at every other
/// step, and is accepted.
#[trace("TC-650", "FSpec-FR-828-AC-3")]
#[test]
fn the_closure_checker_reads_a_send_and_a_receive_at_their_own_steps() {
    for read in ["message(P::S1)", "message(P::R1)", "delivery(P::R1)"] {
        let case = send_receive_case(
            &format!("always holds(not present(filament::protocol::{read}))"),
            "exactly-once-premise",
        );
        assert_bad_state(
            &checker_completes(&case, "P"),
            &format!("{read} is present at its own step"),
        );
    }
    // A read at the wrong node is `none` at every step.
    let case = send_receive_case(
        "always holds(not present(filament::protocol::delivery(P::R1)) \
         or not present(filament::protocol::message(P::S1)))",
        "exactly-once-premise",
    );
    assert!(
        matches!(
            checker_completes(&case, "P"),
            TemporalCertificateCheck::Accepted
        ),
        "the send's message and the receive's delivery are never read at one step"
    );
}

/// FSpec FR-828-AC-3 (negative arm): a `duplicate` step reads `none`. The
/// channel delivers at least once, so a message can be duplicated after the
/// `Inc` step; the clause is false only at a step that reads the sent message
/// while `k.v = 1`. The `send` reads it at `k.v = 0`, so only a duplicate step
/// that wrongly carried the message makes the clause false, and the checker
/// accepts it.
#[trace("TC-650", "FSpec-FR-828-AC-3")]
#[test]
fn the_closure_checker_reads_none_at_a_duplicate_step() {
    let members = "channel ch from w to w carries Boolean ordering fifo by (m: Boolean) \
         { true } delivery at-least-once capacity 2 overflow block;";
    let run = "sequence Main { send S1 via ch as (s1: Boolean) { s1 }; \
         attempt Inc by w on M::Cell::inc contracts [IncPre, IncPost] \
         as (a: Boolean) { true }; \
         receive R1 via ch of S1 as (r1: Boolean) { true }; }";
    let unit = contracts("self.v <= 1") + &protocol("P", members, run, "d");
    let case = Case::new(
        &(unit
            + &claim("always holds(not present(filament::protocol::message(P::S1)) or k.v = 0)")
                .replace("using tb over", "using t0 over")),
    );
    assert!(
        matches!(
            checker_completes(&case, "P"),
            TemporalCertificateCheck::Accepted
        ),
        "only the send reads the message, at k.v = 0"
    );
}

/// A keyable capture reaches certificate checking; an empty proof is
/// rejected for its missing initial state rather than refused as a form.
#[trace("TC-650", "FR-338-AC-27")]
#[test]
fn the_closure_checker_admits_a_keyable_holds_capture() {
    let case = charge_case(
        &claim("capture n: Int[0, 3] = k.v; always holds(k.v >= n)")
            .replace("using tb over", "using t0 over"),
    );
    let checked = checker_refusal(&case, "Charge").expect("a bounded Int capture is supported");
    assert!(
        matches!(
            checked,
            TemporalCertificateCheck::Rejected(CertificateRejection {
                rule: CertificateRule::InitialMissing,
                ..
            })
        ),
        "{checked:?}"
    );
}

/// A step read over an `activation on each` subject is
/// refused by the checker, as by the search, with a typed refusal.
#[trace("TC-650")]
#[test]
fn the_closure_checker_refuses_a_step_read_over_an_on_each_subject() {
    let unit = contracts("self.v = 0")
        + &protocol("Charge", "", CHARGE_RUN, "d")
            .replace("on origin {", "on each (x: M::Cell) when (true) {");
    let case =
        Case::new(&(unit + &claim(READ_TAUTOLOGY).replace("using tb over", "using t0 over")));
    let refused = checker_refusal(&case, "Charge");
    let Err(fsl_replay::ClosureRefusal::StepReadInstanceScope { clause }) = refused else {
        panic!("the instance-scoped step read is refused: {refused:?}");
    };
    assert_eq!(clause, "Claim");
}

/// The checker's answer to an empty certificate for `case`'s claim.
fn checker_refusal(
    case: &Case,
    protocol: &str,
) -> Result<TemporalCertificateCheck, fsl_replay::ClosureRefusal> {
    checker_refusal_over(case, case.subject(protocol))
}

/// The checker's answer to an empty certificate for `case`'s claim over
/// `subject`, a route of one of the case's protocols.
fn checker_refusal_over(
    case: &Case,
    subject: ProtocolSubject<'_>,
) -> Result<TemporalCertificateCheck, fsl_replay::ClosureRefusal> {
    checker_refusal_with(case, subject, &ClosureCertificate { states: Vec::new() })
}

/// [`checker_refusal_over`] for the closure certificate `certificate`.
fn checker_refusal_with(
    case: &Case,
    subject: ProtocolSubject<'_>,
    certificate: &ClosureCertificate,
) -> Result<TemporalCertificateCheck, fsl_replay::ClosureRefusal> {
    let model = fsl_eval::simulation::model::ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let letters = model
        .clause_letters(
            &case.checked.checked().temporal_clauses()[0],
            &TestRoot::new().exec(),
        )
        .expect("the clause has letters");
    let claim = fsl_replay::node_occurrence(&case.checked.checked().temporal_clauses()[0]);
    check_protocol_closure(
        &protocol_request_with_provision(
            case,
            subject,
            ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            None,
            None,
            None,
            Some(&claim),
        ),
        certificate,
        &ModelCheckLimits::default(),
        &mut TestRoot::new().exec(),
    )
}

/// A step read over an `activation on each` protocol on the package route is
/// refused with the same typed refusal as on the source route: the checker
/// reads the activation from the admitted package's own clause, so the
/// package route does not explore and then fail with an internal fault.
#[trace("TC-650")]
#[test]
fn the_closure_checker_refuses_a_step_read_over_an_on_each_package_subject() {
    let unit = contracts("self.v = 0")
        + &protocol("Charge", "", CHARGE_RUN, "d")
            .replace("on origin {", "on each (x: M::Cell) when (true) {");
    let case =
        Case::new(&(unit + &claim(READ_TAUTOLOGY).replace("using tb over", "using t0 over")));
    let mut routes = 0;
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("Charge"),
        "Charge",
        |source, package, _| {
            for route in [source, package] {
                let refused = checker_refusal_over(
                    &case,
                    crate::package_protocol_forms::copied_subject(route),
                );
                let Err(fsl_replay::ClosureRefusal::StepReadInstanceScope { clause }) = refused
                else {
                    panic!("the instance-scoped step read is refused: {refused:?}");
                };
                assert_eq!(clause, "Claim");
                routes += 1;
            }
        },
    );
    assert_eq!(routes, 2);
}

/// `case`'s `Charge` clause through the production check, depth bound 8.
fn check_charge(
    case: &Case,
) -> Result<
    ModelCheckOutcome<fsl_eval::simulation::protocol::ProtocolTransition>,
    fsl_analyze::model_check::ModelCheckRefusal,
> {
    let model = fsl_eval::simulation::model::ModelSystem::new(
        case.subject("Charge").model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let letters = model
        .clause_letters(
            &case.checked.checked().temporal_clauses()[0],
            &TestRoot::new().exec(),
        )
        .expect("the clause has letters");
    check_charge_with(case, &letters)
}

/// `case`'s `Charge` clause through the production check with `letters`.
fn check_charge_with(
    case: &Case,
    letters: &dyn ModelLetters,
) -> Result<
    ModelCheckOutcome<fsl_eval::simulation::protocol::ProtocolTransition>,
    fsl_analyze::model_check::ModelCheckRefusal,
> {
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 2000;
    let request = ProtocolCheckRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        workers: 1,
        temporal_clock_selections: &case.temporal_clock_selections,
        subject: case.subject("Charge"),
        item: ModelCheckItem::Clause {
            clause: case.clause(),
            letters,
        },
        constraint: None,
        max_depth: Some(8),
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
        limits,
        ignore_memory_constraints: false,
    };
    fsl_analyze::model_check::check_protocol(request, &mut TestRoot::new().exec())
}

/// FSpec FR-828 "Identities and types" and FSL FR-894-AC-6 through the production
/// check: an identity read compares equal to itself and unequal to `none` exactly where the step carries it. Each
/// claim fails under the matching mutant of the equality route: a `!=` that
/// answers `=`, an equality that is always true, or one that is always false.
#[trace("FSpec-TC-2068")]
#[test]
fn identity_equality_decides_through_the_production_check() {
    let read = "filament::protocol::effect(Charge::Paid)";
    let violated = |formula: &str| {
        matches!(
            production_check(&claim(formula)),
            ModelCheckOutcome::Violated { .. }
        )
    };
    assert!(
        violated(&format!("always holds({read} = none)")),
        "the read is `some` at the Paid step, so `= none` fails there"
    );
    assert!(
        violated(&format!("always holds({read} != none)")),
        "the read is `none` at position 0, so `!= none` fails there"
    );
    assert!(
        !violated(&format!("always holds({read} = {read})")),
        "an identity equals itself at every position"
    );
    assert!(
        !violated(&format!("always holds(not ({read} != {read}))")),
        "an identity is never unequal to itself"
    );
}

/// FSpec FR-828-AC-6: a read of a protocol other than the checked subject's is
/// refused before the finite run can settle it as `Holds`, and names the read.
#[trace("FSpec-FR-828-AC-6")]
#[test]
fn a_read_of_another_protocol_is_refused_before_exploration() {
    let finite = "sequence Main { attempt Pay by w on M::Cell::touch contracts [TouchPre] \
        as (p: Boolean) { true }; effect Paid of Main::Pay as (paid: M::Cell) { true }; }";
    let unit = contracts("self.v = 0")
        + &protocol("Charge", "", finite, "d")
        + &protocol("Other", "", finite, "d")
        + &claim("always holds(not present(filament::protocol::effect(Other::Paid)))")
            .replace("using tb over", "using t0 over");
    let case = Case::new(&unit);
    let refusal = check_charge(&case).expect_err("the foreign effect read is invalid input");
    let diagnostic = refusal.to_string();
    assert!(
        diagnostic.contains("invalid_runtime_input/invalid-value"),
        "{diagnostic}"
    );
    assert!(
        diagnostic.contains("effect"),
        "the refusal names the effect read: {diagnostic}"
    );
}

#[trace("FSpec-FR-828-AC-6")]
#[test]
fn a_model_subject_step_read_is_refused_before_exploration() {
    let finite = "sequence Main { attempt Pay by w on M::Cell::touch contracts [TouchPre] \
        as (p: Boolean) { true }; effect Paid of Main::Pay as (paid: M::Cell) { true }; }";
    let unit = contracts("self.v = 0")
        + &protocol("Charge", "", finite, "d")
        + &claim("always holds(not present(filament::protocol::effect(Charge::Paid)))")
            .replace("using tb over", "using t0 over");
    let case = Case::new(&unit);
    let subject = case.subject("Charge").model;
    let system = ModelSystem::new(
        subject.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the model subject admits");
    let letters = system
        .clause_letters(
            &case.checked.checked().temporal_clauses()[0],
            &TestRoot::new().exec(),
        )
        .expect("the checked clause has model letters");
    let refusal = check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &case.temporal_clock_selections,
            subject,
            item: ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect_err("step reads have no position on a model subject");
    let diagnostic = refusal.to_string();
    assert!(
        diagnostic.contains("invalid_runtime_input/invalid-value"),
        "{diagnostic}"
    );
    assert!(
        diagnostic.contains("effect"),
        "the refusal names the effect read: {diagnostic}"
    );
}

/// FSL FR-894 "Visibility" (a statement with no criterion of its own, so the
/// tag is the requirement): the identity read at a position is
/// the incoming step's, so a claim that reads a step identity sees every
/// protocol step, and the same claim with no read keeps its bounded anchor
/// set. Fails if a step-reading claim leaves steps invisible to partial-order
/// reduction.
#[trace("FR-894")]
#[test]
fn a_step_reading_claim_sees_every_protocol_step() {
    let visible = |formula: &str| {
        let case = charge_case(&claim(formula).replace("using tb over", "using t0 over"));
        let model = fsl_eval::simulation::model::ModelSystem::new(
            case.subject("Charge").model.simulation.clone(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let letters = model
            .clause_letters(
                &case.checked.checked().temporal_clauses()[0],
                &TestRoot::new().exec(),
            )
            .expect("the clause has letters");
        fsl_analyze::model_check::every_protocol_step_is_visible_for_test(
            ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            &TestRoot::new().exec(),
        )
        .expect("the item prepares")
    };
    assert!(visible(READ_TAUTOLOGY));
    assert!(!visible("always[0,2] holds(k.v = 0)"));
}

/// Production letters of a source clause that reads no step identity, over an
/// `activation on each` protocol: the clause is not refused
/// `StepReadInstanceScope` (a source clause reports an empty `Source`, which
/// reads nothing), nor is a reading clause (read per instance, QSL-4251). Fails if the on-each refusal treats any non-`Unread`
/// report as a read.
#[trace("FSpec-FR-828-AC-8")]
#[test]
fn a_source_clause_with_no_read_over_an_on_each_protocol_is_not_refused() {
    let run = |formula: &str| {
        let unit = contracts("self.v = 0")
            + &protocol("Charge", "", CHARGE_RUN, "d")
                .replace("on origin {", "on each (x: M::Cell) when (true) {");
        let case = Case::new(&(unit + &claim(formula).replace("using tb over", "using t0 over")));
        let model = fsl_eval::simulation::model::ModelSystem::new(
            case.subject("Charge").model.simulation.clone(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let letters = model
            .clause_letters(
                &case.checked.checked().temporal_clauses()[0],
                &TestRoot::new().exec(),
            )
            .expect("the clause has letters");
        if !letters.step_reads().reads_any() {
            crate::package_protocol_forms::with_routes(
                &case.checked,
                || case.subject("Charge"),
                "Charge",
                |source, package, _| {
                    for route in [source, package] {
                        let checked = checker_refusal_over(
                            &case,
                            crate::package_protocol_forms::copied_subject(route),
                        );
                        assert!(
                            matches!(checked, Ok(TemporalCertificateCheck::Rejected(_))),
                            "the state-only clause admits before its empty proof is rejected: {checked:?}"
                        );
                    }
                },
            );
        }
        let request = ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &case.temporal_clock_selections,
            subject: case.subject("Charge"),
            item: ModelCheckItem::Clause {
                clause: case.clause(),
                letters: &letters,
            },
            constraint: None,
            max_depth: Some(4),
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: Some(1),
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        };
        fsl_analyze::model_check::check_protocol(request, &mut TestRoot::new().exec())
    };
    // FSpec FR-828-AC-8 (QSL-4251): a clause that reads a step identity is
    // read per obligation instance by the safety engine, so it is not refused
    // `StepReadInstanceScope` either; both clauses have no counterexample and settle
    // `instance-bound-reached` at the one live instance allowed.
    for formula in ["always holds(k.v = 0)", READ_TAUTOLOGY] {
        let outcome = run(formula).expect("a clause over an on-each protocol is not refused");
        assert!(
            matches!(
                outcome,
                ModelCheckOutcome::Undecided {
                    cause: fsl_replay::UndecidedCause::InstanceBoundReached { bound, .. },
                    ..
                } if bound.value == 1
            ),
            "{formula}: {outcome:?}"
        );
    }
}

/// Production letters wrapped to count how often the engine fixes a protocol
/// position (`at_step`), which it does, and turns the atom cache off, only
/// for a clause that reads a step identity.
struct PositionSpy<'a> {
    inner: &'a dyn ModelLetters,
    positions: std::cell::Cell<usize>,
}

impl ModelLetters for PositionSpy<'_> {
    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        self.inner.atom(atom, instance, state, ctx)
    }

    fn activation(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        self.inner.activation(instance, state, ctx)
    }

    fn step_reads(&self) -> fsl_eval::simulation::protocol::StepReads {
        self.inner.step_reads()
    }

    fn at_step(&self, position: Option<fsl_semantics::model::object_environment::StepPosition>) {
        self.positions.set(self.positions.get() + 1);
        self.inner.at_step(position);
    }

    fn activation_reads(&self, ctx: &fsl_eval::context::EvalContext<'_>) -> crate::units::Reads {
        self.inner.activation_reads(ctx)
    }

    fn reads(
        &self,
        atom: FormulaNodeId,
        ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> crate::units::Reads {
        self.inner.reads(atom, ctx)
    }
}

/// FR-205-AC-17 with production letters: the engine fixes a protocol position
/// (and so skips the atom-reading cache) only for a clause that reads a step
/// identity. Fails if a source clause with no read, whose letters report an
/// empty `Source`, is treated as reading.
#[trace("FR-205-AC-17")]
#[test]
fn only_a_clause_that_reads_a_step_has_a_position_fixed() {
    let positions = |formula: &str| {
        let case = charge_case(&claim(formula).replace("using tb over", "using t0 over"));
        let model = fsl_eval::simulation::model::ModelSystem::new(
            case.subject("Charge").model.simulation.clone(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let letters = model
            .clause_letters(
                &case.checked.checked().temporal_clauses()[0],
                &TestRoot::new().exec(),
            )
            .expect("the clause has letters");
        let spy = PositionSpy {
            inner: &letters,
            positions: std::cell::Cell::new(0),
        };
        check_charge_with(&case, &spy).expect("the protocol checks");
        spy.positions.get()
    };
    assert_eq!(positions("always holds(k.v = 0)"), 0);
    assert!(positions(READ_TAUTOLOGY) > 0);
}

/// QSL-4271: the closure checker bounds an `activation on each` protocol by
/// its live instances on the package route as on the source route (ADR-027
/// AE-4). Deadlock freedom reads no clause, so nothing refuses it as an
/// unscoped step read: over an `on each` protocol its closure is
/// `InstanceBoundReached` on both routes, never an acceptance. No owning AC:
/// this asserts the instance bound the package route now gets.
#[test]
fn the_closure_checker_bounds_an_on_each_protocol_on_both_routes() {
    let unit = contracts("self.v = 0")
        + &protocol("Charge", "", CHARGE_RUN, "d")
            .replace("on origin {", "on each (x: M::Cell) when (true) {");
    let case = Case::new(&unit);
    let mut seen = Vec::new();
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("Charge"),
        "Charge",
        |source, package, clocks| {
            let root = TestRoot::new();
            let exec = root.exec();
            for route in [source, package] {
                let request = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &exec,
                    if route.model.simulation.source_package().is_some() {
                        clocks
                    } else {
                        &[]
                    },
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("the protocol certificate route remains bounded")
                .expect("the protocol item names its package");
                let mut certificate = ClosureCertificate { states: Vec::new() };
                let settled = loop {
                    let checked = check_protocol_closure(
                        &request,
                        &certificate,
                        &ModelCheckLimits::default(),
                        &mut TestRoot::new().exec(),
                    )
                    .unwrap_or_else(|refusal| panic!("route {}: {refusal:?}", seen.len()));
                    match checked {
                        TemporalCertificateCheck::Rejected(CertificateRejection {
                            rule:
                                CertificateRule::InitialMissing | CertificateRule::SuccessorMissing,
                            at: CertificateLocus::ProductState(at),
                        }) => certificate.states.push(at),
                        other => break other,
                    }
                    assert!(certificate.states.len() < 500, "the certificate converges");
                };
                seen.push(format!("{settled:?}"));
            }
        },
    );
    assert_eq!(seen.len(), 2);
    assert!(
        seen[0].contains("InstanceBoundReached"),
        "the source route is bounded by its instances: {}",
        seen[0]
    );
    assert_eq!(
        seen[1], seen[0],
        "the package route is bounded the same way"
    );
}
