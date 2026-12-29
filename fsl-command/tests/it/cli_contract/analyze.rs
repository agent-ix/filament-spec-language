// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2472: `fsl analyze <request>` at the command surface the driver calls
//! (`analyze_with_providers` with no configured provider): proved, refuted,
//! incomplete and mixed items, whole-request refusals, cancellation, the
//! byte ceilings and provider limits, and odd input.
//!
//! The Counter domain package is the driver's `analyze-counter` fixture,
//! copied as `fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json`.

use filament_exact::{Cancel, StorageBudget, StorageClass};
use fsl_analyze::analyze::Engine;
use fsl_analyze::provider::{EngineSet, ProviderOptions};
use fsl_command::command::RunLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{analyze, analyze_under, Case, INVALID_UTF8};

mod induction;

const MODEL: &[u8] = include_bytes!("../../fixtures/cli-contract/counter.semantic-ir.json");

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile values = \"filament.value.complete/v1\";\n\
    profile paths = \"filament.temporal.infinite-trace/v1\";\n\
    model Queue = \"test/counter\";\n\
    pre SpaceAvailable using values on Queue::Counter::inc { self.value < 2 }\n\
    post AppendOne using values on Queue::Counter::inc { self.value - pre(self.value) = 1 }\n\
    temporal WithinCapacity using paths over (q: Queue::Counter) clock \"model-steps\" on origin {\n\
      always holds(q.value <= 2)\n\
    }\n\
    temporal NeverFull using paths over (q: Queue::Counter) clock \"model-steps\" on origin {\n\
      always holds(q.value < 2)\n\
    }\n";

fn start() -> Value {
    json!({"format": "filament.state.snapshot/v1",
        "identity": {"authority": "contracts", "identity": "queue-start"},
        "observation": "current", "model": {"identity": "test/counter"},
        "anchor": {"kind": "initialization", "name": "queue-start"},
        "populations": [{"population": "ix://test/counter/counters", "complete": true,
            "objects": [{"key": "queue-east", "type": "ix://test/counter/Counter",
                "fields": {"value": {"integer": "0"}}}]}]})
}

fn request(items: Value) -> Value {
    json!({"format": "native-analyze/1", "request": {
        "program": {"source": {"file": "workflow.fsl", "authority": "contracts",
            "identity": "queue-workflow", "document": "QueueWorkflow", "formal_revision": 1}},
        "models": [{"format": "semantic-ir/2.0.0", "source": {"file": "counter.json",
            "authority": "contracts", "identity": "counter-reference",
            "document": "CounterInput", "formal_revision": 1}}],
        "documents": [{"file": "start.json"}],
        "items": items}})
}

/// A case holding the workflow, its model and snapshot, and `request`.
fn counter(source: &[u8], request: &Value) -> (Case, std::path::PathBuf) {
    let case = Case::new();
    case.write("workflow.fsl", source);
    case.write("counter.json", MODEL);
    case.json("start.json", &start());
    let path = case.json("analyze.json", request);
    (case, path)
}

fn write_counter_handoff(case: &Case, package_name: &str) {
    use fsl_command::checked_handoff::{self, CheckedHandoffRequest, Corpus};
    use fsl_command::package_inputs::Request;

    checked_handoff::write(
        &CheckedHandoffRequest {
            emit: Request {
                source: case.path("workflow.fsl"),
                package_name: package_name.to_owned(),
                models: vec![case.path("counter.json")],
                libraries: Vec::new(),
                execution_points: None,
                temporal_selections: Vec::new(),
                out: None,
            },
            corpus: Corpus::None,
            bounds: filament_exact::Bounds::new(
                fsl_replay_base::limits::default_value_limits(),
                filament_exact::Cancel::new(),
            ),
            storage: StorageBudget::new(StorageClass::Builder, 1 << 24),
        },
        &case.path("handoff"),
    )
    .expect("the counter fixture has a checked handoff");
}

fn finite_probability_case() -> (Case, std::path::PathBuf) {
    const MODEL: &[u8] = include_bytes!(
        "../../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json"
    );
    const SNAPSHOT: &[u8] =
        include_bytes!("../../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");
    const SOURCE: &str =
        include_str!("../../../../tools/fsl-probability-check/tests/fixtures/link.native");
    let source = format!(
        "{}\nprobabilistic Delivered using ev on M over (m: M::Msg) under Even on origin \
         {{ probability >= rational(39,40) [ eventually[0,2] holds(m.delivered) ] }}\n",
        SOURCE.replace(
            "profile inf = \"filament.temporal.infinite-trace/v1\";",
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile ev = \"filament.temporal.event-position.false-extension/v1\";"
        )
    );
    let case = Case::new();
    case.write("workflow.fsl", source.as_bytes());
    case.write("link.json", MODEL);
    case.write("snapshot.json", SNAPSHOT);
    let request = json!({"format":"native-analyze/1", "request": {
        "program":{"source":{"file":"workflow.fsl","authority":"contracts",
            "identity":"probability-workflow","document":"ProbabilityWorkflow","formal_revision":1}},
        "models":[{"format":"semantic-ir/2.0.0","source":{"file":"link.json",
            "authority":"contracts","identity":"link-reference","document":"LinkInput","formal_revision":1}}],
        "documents":[{"file":"snapshot.json"}],
        "items":[{"claim":"Delivered","kind":"probabilistic-satisfaction",
            "probabilistic":{"evidence":"exact"}}]
    }});
    let path = case.json("analyze.json", &request);
    (case, path)
}

fn large_sparse_probability_case() -> (Case, std::path::PathBuf) {
    const MODEL: &[u8] = include_bytes!(
        "../../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json"
    );
    const SNAPSHOT: &[u8] =
        include_bytes!("../../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");
    const SOURCE: &str =
        include_str!("../../../../tools/fsl-probability-check/tests/fixtures/link.native");
    let model: Value = serde_json::from_slice(MODEL).expect("the link model is JSON");
    let mut snapshot: Value = serde_json::from_slice(SNAPSHOT).expect("the link snapshot is JSON");
    snapshot["populations"][0]["objects"][0]["fields"]["attempts"]["integer"] = json!("0");
    snapshot["populations"][0]["objects"][0]["fields"]["delivered"]["boolean"] = json!(false);
    let source = SOURCE
        .replace(
            "profile inf = \"filament.temporal.infinite-trace/v1\";",
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile ev = \"filament.temporal.event-position.false-extension/v1\";",
        )
        .replace(
            "self.attempts - pre(self.attempts) = 1 and self.delivered = (not lost)",
            "self.attempts = pre(self.attempts) and self.delivered = pre(self.delivered)",
        )
        .replace(
            "random Msg::send_a(lost) ~ { true: 1, false: 9 };",
            "random Msg::send_a(lost) ~ { false: 1 };",
        )
        .replace(
            "random Msg::send_b(lost) ~ { true: 1, false: 4 };",
            "random Msg::send_b(lost) ~ { false: 1 };",
        );
    let source = format!(
        "{source}\nprobabilistic SparseControl using ev on M over (m: M::Msg) under Even on origin \
         {{ probability >= rational(9, 10) [ always[0,10000] holds(not m.delivered) ] }}\n"
    );
    let case = Case::new();
    case.write("workflow.fsl", source.as_bytes());
    case.json("link.json", &model);
    case.json("snapshot.json", &snapshot);
    let request = json!({"format":"native-analyze/1", "request": {
        "program":{"source":{"file":"workflow.fsl","authority":"contracts",
            "identity":"sparse-workflow","document":"SparseWorkflow","formal_revision":1}},
        "models":[{"format":"semantic-ir/2.0.0","source":{"file":"link.json",
            "authority":"contracts","identity":"link-reference","document":"LinkInput","formal_revision":1}}],
        "documents":[{"file":"snapshot.json"}],
        "items":[{"claim":"SparseControl","kind":"probabilistic-satisfaction",
            "probabilistic":{"evidence":"exact"}}]
    }});
    let path = case.json("analyze.json", &request);
    (case, path)
}

fn deliver_scheduler_bounds_case() -> (Case, std::path::PathBuf) {
    const MODEL: &[u8] = include_bytes!(
        "../../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json"
    );
    const SNAPSHOT: &[u8] =
        include_bytes!("../../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");
    const SOURCE: &str =
        include_str!("../../../../tools/fsl-probability-check/tests/fixtures/link.native");
    let source = format!(
        "{}\n\
         probabilistic DeliverMin using ev on M over (m: M::Msg) under every scheduler on origin \
         {{ probability >= rational(24,25) [ eventually[0,2] holds(m.delivered) ] }}\n\
         probabilistic DeliverMax using ev on M over (m: M::Msg) under every scheduler on origin \
         {{ probability <= rational(99,100) [ eventually[0,2] holds(m.delivered) ] }}\n",
        SOURCE.replace(
            "profile inf = \"filament.temporal.infinite-trace/v1\";",
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile ev = \"filament.temporal.event-position.false-extension/v1\";"
        )
    );
    let case = Case::new();
    case.write("workflow.fsl", source.as_bytes());
    case.write("link.json", MODEL);
    case.write("snapshot.json", SNAPSHOT);
    let request = json!({"format":"native-analyze/1", "request": {
        "program":{"source":{"file":"workflow.fsl","authority":"contracts",
            "identity":"deliver-scheduler-bounds","document":"DeliverBounds","formal_revision":1}},
        "models":[{"format":"semantic-ir/2.0.0","source":{"file":"link.json",
            "authority":"contracts","identity":"link-reference","document":"LinkInput","formal_revision":1}}],
        "documents":[{"file":"snapshot.json"}],
        "items":[
            {"claim":"DeliverMin","kind":"probabilistic-satisfaction","probabilistic":{"evidence":"exact"}},
            {"claim":"DeliverMax","kind":"probabilistic-satisfaction","probabilistic":{"evidence":"exact"}}
        ]
    }});
    let path = case.json("analyze.json", &request);
    (case, path)
}

fn no_fault_probability_case(attempt_count: u64) -> (Case, std::path::PathBuf) {
    const MODEL: &[u8] = include_bytes!(
        "../../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json"
    );
    const SNAPSHOT: &[u8] =
        include_bytes!("../../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");
    const SOURCE: &str =
        include_str!("../../../../tools/fsl-probability-check/tests/fixtures/link.native");
    let model: Value = serde_json::from_slice(MODEL).expect("the link model is JSON");
    let mut snapshot: Value = serde_json::from_slice(SNAPSHOT).expect("the link snapshot is JSON");
    snapshot["populations"][0]["objects"][0]["fields"]["attempts"]["integer"] = json!("0");
    snapshot["populations"][0]["objects"][0]["fields"]["delivered"]["boolean"] = json!(false);
    let source = SOURCE
        .replace(
            "profile inf = \"filament.temporal.infinite-trace/v1\";",
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile ev = \"filament.temporal.event-position.false-extension/v1\";",
        )
        .replace(
            "self.attempts - pre(self.attempts) = 1 and self.delivered = (not lost)",
            "self.attempts = pre(self.attempts) and self.delivered = (pre(self.delivered) or lost)",
        )
        .replace(
            "random Msg::send_a(lost) ~ { true: 1, false: 9 };",
            "random Msg::send_a(lost) ~ { true: 1, false: 9999999 };",
        )
        .replace(
            "random Msg::send_b(lost) ~ { true: 1, false: 4 };",
            "random Msg::send_b(lost) ~ { true: 1, false: 9999999 };",
        );
    let source = format!(
        "{source}\nprobabilistic NoFault using ev on M over (m: M::Msg) under Even on origin \
         {{ probability >= rational(9999,10000) [ always[0,{attempt_count}] holds(not m.delivered) ] }}\n"
    );
    let case = Case::new();
    case.write("workflow.fsl", source.as_bytes());
    case.json("link.json", &model);
    case.json("snapshot.json", &snapshot);
    let request = json!({"format":"native-analyze/1", "request": {
        "program":{"source":{"file":"workflow.fsl","authority":"contracts",
            "identity":"no-fault-workflow","document":"NoFaultWorkflow","formal_revision":1}},
        "models":[{"format":"semantic-ir/2.0.0","source":{"file":"link.json",
            "authority":"contracts","identity":"link-reference","document":"LinkInput","formal_revision":1}}],
        "documents":[{"file":"snapshot.json"}],
        "items":[{"claim":"NoFault","kind":"probabilistic-satisfaction",
            "probabilistic":{"evidence":"exact"}}]
    }});
    let path = case.json("analyze.json", &request);
    (case, path)
}

fn results(document: &Value) -> Vec<String> {
    document["items"]
        .as_array()
        .unwrap_or_else(|| panic!("items: {document}"))
        .iter()
        .map(|item| item["record"]["result"].as_str().unwrap_or("?").to_owned())
        .collect()
}

fn initial_exact_value_is(item: &Value, numerator: &str, denominator: &str) -> bool {
    item["record"]["basis"]["type"] == "exact-value"
        && item["record"]["basis"]["entries"]
            .as_array()
            .is_some_and(|entries| {
                entries.iter().any(|entry| {
                    entry["initial"] == 0
                        && entry["value"]["type"] == "exact"
                        && entry["value"]["value"]
                            == json!({"numerator": numerator, "denominator": denominator})
                })
            })
}

fn decimal_power(base: u32, exponent: u64) -> String {
    let mut digits = String::from("1");
    for _ in 0..exponent {
        let mut carry = 0u64;
        let mut product = Vec::with_capacity(digits.len() + 8);
        for digit in digits.bytes().rev() {
            let value = u64::from(digit - b'0') * u64::from(base) + carry;
            product.push(b'0' + u8::try_from(value % 10).unwrap());
            carry = value / 10;
        }
        while carry != 0 {
            product.push(b'0' + u8::try_from(carry % 10).unwrap());
            carry /= 10;
        }
        product.reverse();
        digits = String::from_utf8(product).expect("decimal digits stay UTF-8");
    }
    digits
}

#[test]
#[trace("TC-2066", "FR-1049-AC-12", "FSpec-FR-406-AC-2")]
#[ignore = "make examples-check: requires the authoritative filament-examples corpus"]
fn rover_staged_vote_probability_missed_reports_not_markov() {
    let rover = crate::examples::examples_root().join("examples/rover");
    let outcome = analyze(&rover.join("requests/staged-vote-probability-missed.json"));
    let document = &outcome.document;
    assert_eq!(outcome.exit, 21, "{document}");
    assert_eq!(document["category"], "unsupported");
    assert_eq!(document["last_stage"], "S6c");
    assert_eq!(document.get("result"), Some(&Value::Null));
    assert_eq!(document["diagnostics"], json!([]));
    let [item] = document["items"]
        .as_array()
        .expect("analyze items")
        .as_slice()
    else {
        panic!("expected one unsupported item: {document}");
    };
    assert_eq!(item["category"], "unsupported");
    assert_eq!(item["record"]["result"], "unsupported");
    let cause = &item["record"]["cause"];
    assert_eq!(cause["kind"], "not-markov");
    assert_eq!(cause["post_state_count"], 8004);
    assert_eq!(cause["post_states"].as_array().unwrap().len(), 2);

    let mut expected: Value = serde_json::from_slice(
        &std::fs::read(rover.join("expected/staged-vote-probability-missed.json"))
            .expect("the authoritative rover outcome"),
    )
    .expect("the rover outcome is JSON");
    let expected_cause = &mut expected["items"][0]["record"]["cause"];
    let receiver_identity = &mut expected_cause["transition"]["receiver"]["identity"];
    // The example records the decoded receiver identity. FSpec FR-181
    // writes its UTF-8 bytes as lowercase hexadecimal on the command wire.
    assert_eq!(*receiver_identity, "r1");
    *receiver_identity = json!("7231");
    assert_eq!(cause, &*expected_cause);
    for member in ["certificate", "counterexample", "replay"] {
        assert!(item.get(member).is_none(), "{item}");
        assert!(item["record"].get(member).is_none(), "{item}");
    }
}

#[test]
#[trace("FR-620-AC-18", "FR-620-AC-19")]
fn admitted_analyze_executes_the_original_owner_and_lends_its_registry() {
    use fsl_command::command::{
        self, AnalyzePhase, AnalyzePhaseObservation, AnalyzeRouteStage, CommandLimits,
    };

    #[derive(Debug, Eq, PartialEq)]
    enum Event {
        Phase(AnalyzePhase),
        Route(usize, AnalyzeRouteStage),
    }

    let (_case, path) = counter(
        SOURCE.as_bytes(),
        &request(json!([
            {"claim": "WithinCapacity"}, {"claim": "NeverFull"}
        ])),
    );
    let ordinary = command::analyze_with_providers_and_limits(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
    )
    .expect("ordinary real analyze");
    let mut visits = 0;
    let events = std::cell::RefCell::new(Vec::new());
    let observe_phase = |event: AnalyzePhaseObservation| {
        events.borrow_mut().push(Event::Phase(event.phase));
    };
    let actual = command::with_analyze_execution_observing_phases(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
        &observe_phase,
        |execution| {
            visits += 1;
            let selection = execution.selection();
            assert_eq!(selection.requests().len(), 2);
            assert_eq!(
                selection
                    .providers()
                    .map(|provider| provider.id().as_str())
                    .collect::<Vec<_>>(),
                ["en-1", "en-1"]
            );
            assert!(selection
                .registry()
                .descriptors()
                .any(|descriptor| descriptor.id().as_str() == "en-1"));
            execution.execute_observing_routes_and_phases(
                &mut |receipt| {
                    assert_eq!(
                        receipt.backend.map(|backend| backend.as_str()),
                        Some("en-1")
                    );
                    events
                        .borrow_mut()
                        .push(Event::Route(receipt.request_index.get(), receipt.stage));
                },
                &observe_phase,
            )
        },
    )
    .expect("admit")
    .expect("execute");
    assert_eq!(visits, 1);
    let events = events.into_inner();
    assert!(events.windows(2).any(|pair| pair
        == [
            Event::Phase(AnalyzePhase::IndependentChecking),
            Event::Phase(AnalyzePhase::Evaluation),
        ]));
    let main_events: Vec<_> = events
        .into_iter()
        .filter(|event| !matches!(event, Event::Phase(AnalyzePhase::IndependentChecking)))
        .collect();
    assert_eq!(
        main_events,
        [
            Event::Phase(AnalyzePhase::Intake),
            Event::Phase(AnalyzePhase::Preparation),
            Event::Phase(AnalyzePhase::Preparation),
            Event::Route(0, AnalyzeRouteStage::Attempted),
            Event::Route(0, AnalyzeRouteStage::Admitted),
            Event::Route(0, AnalyzeRouteStage::NativeEntry),
            Event::Phase(AnalyzePhase::Evaluation),
            Event::Route(0, AnalyzeRouteStage::NativeReturned { refused: false }),
            Event::Phase(AnalyzePhase::Settlement),
            Event::Route(1, AnalyzeRouteStage::Attempted),
            Event::Route(1, AnalyzeRouteStage::Admitted),
            Event::Route(1, AnalyzeRouteStage::NativeEntry),
            Event::Phase(AnalyzePhase::Evaluation),
            Event::Route(1, AnalyzeRouteStage::NativeReturned { refused: false }),
            Event::Phase(AnalyzePhase::Settlement),
            Event::Phase(AnalyzePhase::Settlement),
            Event::Phase(AnalyzePhase::Settlement),
        ]
    );
    assert_eq!(actual.value.as_value(), ordinary.value.as_value());
    assert_eq!(actual.exit_code, ordinary.exit_code);
    assert_eq!(actual.sources().len(), ordinary.sources().len());
}

struct TimedOutput {
    file: std::fs::File,
    first_write: Option<std::time::Instant>,
}

impl std::io::Write for TimedOutput {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.first_write.get_or_insert_with(std::time::Instant::now);
        self.file.write(bytes)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.file.flush()
    }
}

fn profile_exact_request(
    path: &std::path::Path,
    row: &str,
    items: usize,
) -> fsl_command::command::RunResult {
    use fsl_analyze::exact_probabilistic::{
        product_construction_counts, reset_product_construction_counts,
    };
    use fsl_command::command::{
        self, AnalyzePhase, AnalyzePhaseObservation, AnalyzeRouteStage, CommandLimits,
    };

    reset_product_construction_counts();
    fsl_replay::ExactRowCounts::take();
    let phases = std::cell::RefCell::new(Vec::new());
    let mut routes = Vec::new();
    let mut linked_en5 = true;
    let started = std::time::Instant::now();
    let observe = |event: AnalyzePhaseObservation| {
        phases.borrow_mut().push(event);
    };
    let observed = command::with_analyze_execution_observing_phases(
        path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
        &observe,
        |execution| {
            execution.execute_observing_routes_and_phases(
                &mut |receipt| {
                    linked_en5 &= receipt
                        .backend
                        .is_some_and(|backend| backend.as_str() == "en-5");
                    routes.push(receipt.stage);
                },
                &observe,
            )
        },
    )
    .expect("admit exact probability analyze")
    .expect("execute exact probability analyze");
    let writer = std::time::Instant::now();
    let mut output = TimedOutput {
        file: tempfile::tempfile().expect("create result destination"),
        first_write: None,
    };
    let encoding = std::time::Instant::now();
    observed
        .value
        .write_to(&mut output)
        .expect("publish native result");
    let published = std::time::Instant::now();
    let wall = published.duration_since(started);
    let writer_elapsed = published.duration_since(writer);
    let serialized = output
        .first_write
        .expect("nonempty result")
        .duration_since(encoding);
    use std::io::{Read, Seek};
    output.file.rewind().expect("rewind result");
    let mut bytes = Vec::new();
    output
        .file
        .read_to_end(&mut bytes)
        .expect("read back result");
    assert_eq!(bytes, observed.value.to_bytes().expect("canonical result"));
    let phases = phases.into_inner();
    assert!(linked_en5, "the measured request must enter linked EN-5");
    let answers = phases
        .iter()
        .filter(|event| event.phase == AnalyzePhase::ExactThroughAnswer)
        .map(|event| event.elapsed.as_nanos())
        .collect::<Vec<_>>();
    assert_eq!(answers.len(), items);
    assert!(answers.iter().all(|elapsed| *elapsed > 0));
    let production = product_construction_counts();
    let checking = fsl_replay::ExactRowCounts::take();
    let elapsed = |phase| {
        phases
            .iter()
            .filter(|event| event.phase == phase)
            .map(|event| event.elapsed)
            .sum::<std::time::Duration>()
    };
    let product = elapsed(AnalyzePhase::ExactProductConstruction);
    let computation =
        elapsed(AnalyzePhase::SparseRepeatedMatrix) + elapsed(AnalyzePhase::ExactRationalSolve);
    let evidence = elapsed(AnalyzePhase::ExactEvidence);
    let verification = elapsed(AnalyzePhase::IndependentChecking);
    let fixed = elapsed(AnalyzePhase::Intake)
        + elapsed(AnalyzePhase::Preparation)
        + elapsed(AnalyzePhase::Settlement)
        + writer_elapsed;
    // The enclosing Evaluation and ThroughAnswer spans overlap these timers.
    // Report gaps separately. Never remove them from the complete request.
    let unattributed = wall
        .checked_sub(product + computation + evidence + verification + fixed)
        .expect("exclusive phase clocks must not overlap");
    eprintln!(
        "QSL-5088 row={row} P_ns={} C_ns={} E_ns={} V_ns={} F_measured_ns={} unattributed_ns={}",
        product.as_nanos(),
        computation.as_nanos(),
        evidence.as_nanos(),
        verification.as_nanos(),
        fixed.as_nanos(),
        unattributed.as_nanos()
    );
    eprintln!(
        "QSL-5088 row={row} item_answers_ns={answers:?} through_answer_ns={} serialization_ns={} writer_ns={} output_bytes={} end_to_end_ns={} routes={routes:?} producer={production:?} checker={checking:?}",
        answers.iter().sum::<u128>(), serialized.as_nanos(), writer_elapsed.as_nanos(), bytes.len(), wall.as_nanos()
    );
    assert_eq!(
        routes,
        [
            AnalyzeRouteStage::Attempted,
            AnalyzeRouteStage::Admitted,
            AnalyzeRouteStage::NativeEntry,
            AnalyzeRouteStage::NativeReturned { refused: false },
        ]
        .repeat(items)
    );
    assert_eq!(production.bounded_passes, items);
    assert_eq!(production.interval_retries, 0);
    assert!(production.prefix_rows > 0 && production.prefix_edges >= production.prefix_rows);
    assert_eq!(checking.checks, items);
    assert_eq!(checking.misses, 0);
    assert!(checking.checked > 0);
    assert_eq!(checking.written, checking.checked);
    if items == 1 {
        assert_eq!(checking.ordered_fallbacks, 0);
        assert_eq!(checking.ordinary, 0);
        assert!(checking.verified > 0);
    } else {
        // The two Deliver extrema have genuine nondeterministic choices.
        assert!(checking.ordinary > 0);
    }
    assert_eq!(
        phases
            .iter()
            .filter(|event| event.phase == AnalyzePhase::IndependentChecking)
            .count(),
        items,
    );
    for phase in [
        AnalyzePhase::Intake,
        AnalyzePhase::Preparation,
        AnalyzePhase::Settlement,
        AnalyzePhase::ExactProductConstruction,
        AnalyzePhase::SparseRepeatedMatrix,
        AnalyzePhase::ExactRationalSolve,
        AnalyzePhase::ExactEvidence,
        AnalyzePhase::IndependentChecking,
    ] {
        let elapsed = elapsed(phase);
        assert!(
            !elapsed.is_zero(),
            "{row} has no elapsed interval for {phase:?}: {phases:?}"
        );
        eprintln!(
            "QSL-5088 row={row} phase={phase:?} elapsed_ns={}",
            elapsed.as_nanos()
        );
    }
    observed
}

#[test]
#[trace("TC-638", "FR-203-AC-42")]
fn exact_probability_observer_reports_subphases_without_changing_the_outcome() {
    use fsl_command::command::{self, CommandLimits};

    let (_case, path) = finite_probability_case();
    let ordinary = command::analyze_with_providers_and_limits(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
    )
    .expect("ordinary exact probability analyze");
    assert_eq!(results(ordinary.value.as_value()), ["proved"]);
    let observed = profile_exact_request(&path, "DeliverEven", 1);
    assert_eq!(
        ordinary.exit_code, 0,
        "the exact probability fixture must settle proved"
    );
    assert!(initial_exact_value_is(
        &observed.value.as_value()["items"][0],
        "391",
        "400"
    ));
    assert_eq!(observed.value.as_value(), ordinary.value.as_value());
    assert_eq!(observed.exit_code, ordinary.exit_code);
}

#[test]
#[trace("FR-741-AC-11")]
fn exact_probability_route_is_required_and_versioned_per_item() {
    use fsl_analyze::exact_probabilistic::{
        product_construction_counts, reset_product_construction_counts,
    };
    use fsl_command::command::{self, CommandLimits};
    let (case, path) = finite_probability_case();
    let mut request: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let original = request["request"]["items"][0].clone();
    let select = |route: &str| {
        let mut item = original.clone();
        item["backend"] = json!("en-5");
        item["options"] = json!({"exact_probability_route": route});
        item
    };
    request["request"]["items"] = json!([
        original.clone(),
        select("product/v1"),
        select("stationary-survival/v2"),
        select("stationary-survival/v1")
    ]);
    let path = case.json("routes.json", &request);
    reset_product_construction_counts();
    let outcome = command::analyze_with_providers_and_limits(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
    )
    .expect("route selection is item-local");
    let result = outcome.value.as_value();
    assert_eq!(
        results(result),
        ["proved", "proved", "invalid-request", "unsupported"]
    );
    for index in [0, 1] {
        assert!(initial_exact_value_is(
            &result["items"][index],
            "391",
            "400"
        ));
    }
    for index in [2, 3] {
        assert_no_exact_publication(&result["items"][index]);
    }
    assert_eq!(product_construction_counts().bounded_passes, 2);
}

fn assert_no_exact_publication(item: &Value) {
    assert!(item.get("certificate").is_none());
    assert!(item["record"].get("certificate").is_none());
    assert!(item["record"]["basis"].get("entries").is_none());
}

fn run_stationary_case(path: &std::path::Path) -> fsl_command::command::RunResult {
    use fsl_command::command::{self, CommandLimits};
    command::analyze_with_providers_and_limits(
        path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
    )
    .expect("run the exact probability request")
}

#[test]
#[trace("FR-741-AC-17", "FR-741-AC-18")]
fn exact_probability_stationary_checks_only_guards_within_the_horizon() {
    for n in [0_u64, 1, 2] {
        let (case, path) = no_fault_probability_case(n);
        let source = std::fs::read_to_string(case.path("workflow.fsl")).unwrap();
        let changed = if n == 0 {
            source.replace(
                "send_b(lost) ~ { true: 1, false: 9999999 }",
                "send_b(lost) ~ { true: 2, false: 9999998 }",
            )
        } else {
            source.replace(
                "not self.delivered and self.attempts < 2",
                "self.attempts < 2",
            )
        };
        assert_ne!(changed, source);
        case.write("workflow.fsl", changed.as_bytes());
        let mut request: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let item = &mut request["request"]["items"][0];
        item["backend"] = json!("en-5");
        item["options"] = json!({"exact_probability_route":"stationary-survival/v1"});
        let outcome = run_stationary_case(&case.json("endpoint.json", &request));
        assert_eq!(
            results(outcome.value.as_value()),
            [if n < 2 { "computed" } else { "unsupported" }]
        );
        assert_no_exact_publication(&outcome.value.as_value()["items"][0]);
    }
}

#[test]
#[trace("FR-741-AC-14")]
fn exact_probability_stationary_rejects_a_changed_draw_distribution() {
    let (case, path) = no_fault_probability_case(10);
    let original = std::fs::read_to_string(case.path("workflow.fsl")).unwrap();
    let changed = original.replace(
        "random Msg::send_b(lost) ~ { true: 1, false: 9999999 };",
        "random Msg::send_b(lost) ~ { true: 2, false: 9999998 };",
    );
    assert_ne!(original, changed);
    case.write("workflow.fsl", changed.as_bytes());
    let mut request: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let item = &mut request["request"]["items"][0];
    item["backend"] = json!("en-5");
    item["options"] = json!({"exact_probability_route":"stationary-survival/v1"});
    let outcome = run_stationary_case(&case.json("unequal.json", &request));
    assert_eq!(results(outcome.value.as_value()), ["unsupported"]);
    assert_no_exact_publication(&outcome.value.as_value()["items"][0]);
}

#[test]
#[trace("FR-741-AC-13", "FR-741-AC-16")]
fn exact_probability_stationary_enforces_search_and_value_limits() {
    let (case, path) = no_fault_probability_case(10);
    let mut request: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    for limits in [
        json!({"max_transitions": 3}),
        json!({"max_rational_bits": 128}),
    ] {
        let item = &mut request["request"]["items"][0];
        item["backend"] = json!("en-5");
        item["options"] = json!({"exact_probability_route":"stationary-survival/v1"});
        item["probabilistic"]["limits"] = limits;
        let outcome = run_stationary_case(&case.json("limited.json", &request));
        let result = outcome.value.as_value();
        assert_eq!(results(result), ["incomplete"], "{result}");
        let item = &result["items"][0];
        assert!(item["record"].get("computed").is_none(), "{item}");
        assert_no_exact_publication(item);
    }
}

#[test]
#[trace("FR-741-AC-12", "FR-741-AC-20", "FSpec-FR-331-AC-106")]
fn exact_probability_stationary_public_route_reports_true_and_false() {
    for (horizon, holds) in [(0, true), (1, true), (10, true), (1000, true), (10, false)] {
        let (case, path) = no_fault_probability_case(horizon);
        if !holds {
            let source = std::fs::read_to_string(case.path("workflow.fsl")).unwrap();
            let changed = source.replace("rational(9999,10000)", "rational(1,1)");
            assert_ne!(changed, source);
            case.write("workflow.fsl", changed.as_bytes());
        }
        let mut request: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let item = &mut request["request"]["items"][0];
        item["backend"] = json!("en-5");
        item["options"] = json!({"exact_probability_route":"stationary-survival/v1"});
        let outcome = run_stationary_case(&case.json("stationary.json", &request));
        let result = outcome.value.as_value();
        assert_eq!(results(result), ["computed"], "{result}");
        let item = &result["items"][0];
        assert_eq!(
            item["category"],
            if holds { "success" } else { "violation" }
        );
        assert_eq!(
            result["aggregate"]["status"],
            if holds { "complete" } else { "incomplete" }
        );
        assert_eq!(item["axes"]["truth"], if holds { "true" } else { "false" });
        assert_eq!(item["axes"]["settlement"], "closed-scope");
        assert_eq!(
            item["record"]["computed"],
            json!({
                "verdict": if holds { "proved" } else { "refuted" },
                "value": {
                    "numerator": decimal_power(9_999_999, horizon),
                    "denominator": decimal_power(10_000_000, horizon),
                },
                "findings": [],
            })
        );
        assert!(item["record"].get("basis").is_none());
        assert!(item["record"].get("certification").is_none());
        assert_no_exact_publication(item);
        fsl_replay::read_outcome_document(&outcome.value.to_bytes().unwrap()).unwrap();
        if horizon == 0 {
            for (member, value) in [("verdict", json!("true")), ("proof", json!({}))] {
                let mut malformed = result.clone();
                malformed["items"][0]["record"]["computed"][member] = value;
                let bytes = serde_json::to_vec(&malformed).unwrap();
                assert!(
                    fsl_replay::read_outcome_document(&bytes).is_err(),
                    "{member}"
                );
            }
        }
    }
}

#[test]
#[trace("FR-741-AC-12", "FSpec-FR-412-AC-50", "FSpec-FR-520-AC-26")]
fn exact_probability_stationary_evidence_switches_are_independent() {
    let (case, path) = no_fault_probability_case(10);
    let mut request: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    request["request"]["items"][0]["backend"] = json!("en-5");
    let compact = Some("stationary-survival/v1");
    let options = |write: Option<&str>, check: Option<&str>| {
        let mut options = json!({"exact_probability_route": "stationary-survival/v1"});
        if let Some(write) = write {
            options["exact_probability_evidence"] = json!(write);
        }
        if let Some(check) = check {
            options["exact_probability_check"] = json!(check);
        }
        options
    };
    request["request"]["items"][0]["options"] = options(compact, None);
    let run = run_stationary_case(&case.json("write-only.json", &request));
    let item = &run.value.as_value()["items"][0];
    let written = &item["probability_evidence"]["written"];
    assert_eq!(item["record"]["result"], "computed", "{item}");
    assert!(
        item["probability_evidence"].get("checked").is_none(),
        "{item}"
    );
    assert_eq!(
        written["objective"]["profile"],
        "filament.probability-objective/stationary-survival/v1"
    );
    let certificate =
        String::from_utf8(fsl_foundation::canonical_json::encode(written).unwrap()).unwrap();
    let mut false_recurrence = written.clone();
    false_recurrence["objective"]["recurrence"]["squares"][0] =
        json!({"numerator":"1","denominator":"1"});
    let false_recurrence =
        String::from_utf8(fsl_foundation::canonical_json::encode(&false_recurrence).unwrap())
            .unwrap();

    for (supplied, required, expected, status) in [
        (
            Some(certificate.as_str()),
            false,
            "computed",
            Some("accepted"),
        ),
        (Some(certificate.as_str()), true, "proved", Some("accepted")),
        (None, true, "inconclusive", None),
        (
            Some(false_recurrence.as_str()),
            false,
            "computed",
            Some("rejected"),
        ),
        (
            Some(false_recurrence.as_str()),
            true,
            "inconclusive",
            Some("rejected"),
        ),
    ] {
        request["request"]["items"][0]["options"] = options(None, supplied);
        request["request"]["require_certified"] = json!(required);
        let run = run_stationary_case(&case.json("selected-check.json", &request));
        let item = &run.value.as_value()["items"][0];
        assert_eq!(item["record"]["result"], expected, "{item}");
        assert!(
            item["probability_evidence"].get("written").is_none(),
            "{item}"
        );
        assert_eq!(
            item["probability_evidence"]["checked"]["status"].as_str(),
            status,
            "{item}"
        );
        if required && status.is_none() {
            assert_eq!(
                item["record"]["cause"]["kind"], "proof-not-certified",
                "{item}"
            );
            assert_eq!(
                item["record"]["cause"]["basis"]["type"], "stationary-exact-value",
                "{item}"
            );
        }
        if required && status == Some("rejected") {
            assert_eq!(
                item["record"]["cause"]["kind"], "certificate-rejected",
                "{item}"
            );
        }
    }

    let source = std::fs::read_to_string(case.path("workflow.fsl")).unwrap();
    let changed = source.replace("rational(9999,10000)", "rational(1,1)");
    assert_ne!(source, changed);
    case.write("workflow.fsl", changed.as_bytes());
    request["request"]["require_certified"] = json!(false);
    for (format, profile) in [
        (
            compact,
            "filament.probability-objective/stationary-survival/v1",
        ),
        (
            Some("expanded"),
            "filament.probability-objective/reachability/v1",
        ),
    ] {
        request["request"]["require_certified"] = json!(false);
        request["request"]["items"][0]["options"] = options(format, None);
        let run = run_stationary_case(&case.json("write-refutation.json", &request));
        let item = &run.value.as_value()["items"][0];
        assert_eq!(item["record"]["result"], "computed", "{item}");
        assert!(
            item["probability_evidence"].get("checked").is_none(),
            "{item}"
        );
        let refutation = &item["probability_evidence"]["written"];
        assert_eq!(refutation["objective"]["profile"], profile, "{item}");
        let supplied =
            String::from_utf8(fsl_foundation::canonical_json::encode(refutation).unwrap()).unwrap();
        request["request"]["require_certified"] = json!(true);
        request["request"]["items"][0]["options"] = options(None, Some(&supplied));
        let run = run_stationary_case(&case.json("check-refutation.json", &request));
        let item = &run.value.as_value()["items"][0];
        assert_eq!(
            item["request"]["kind"], "probabilistic-satisfaction",
            "{item}"
        );
        assert_eq!(item["record"]["result"], "refuted", "{item}");
        assert_eq!(item["record"]["computed"]["verdict"], "refuted", "{item}");
        assert_eq!(
            item["probability_evidence"]["checked"]["status"], "accepted",
            "{item}"
        );
        assert!(
            item["probability_evidence"].get("written").is_none(),
            "{item}"
        );
        assert!(item.get("counterexample").is_none(), "{item}");
        assert!(item["record"].get("certification").is_none(), "{item}");
        fsl_replay::read_outcome_document(&run.value.to_bytes().unwrap()).unwrap();
    }
}

#[test]
#[trace(
    "FR-621-AC-34",
    "FR-621-AC-36",
    "FSpec-FR-412-AC-50",
    "FSpec-FR-520-AC-26"
)]
fn exact_probability_stationary_expanded_acceptance_stays_bound_to_original_session() {
    use fsl_command::command::{self, AnalyzeReadError, AnalyzeReadLimits, CommandLimits};

    let (case, path) = no_fault_probability_case(10);
    let mut request: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    request["request"]["items"][0]["backend"] = json!("en-5");
    request["request"]["items"][0]["options"] = json!({
        "exact_probability_route": "stationary-survival/v1",
        "exact_probability_evidence": "expanded",
    });
    let result = run_stationary_case(&case.json("write-expanded.json", &request));
    let item = &result.value.as_value()["items"][0];
    let document = &item["probability_evidence"]["written"];
    assert_eq!(item["record"]["result"], "computed", "{item}");
    assert!(
        item["probability_evidence"].get("checked").is_none(),
        "{item}"
    );
    assert_eq!(
        document["objective"]["profile"], "filament.probability-objective/reachability/v1",
        "{item}"
    );
    assert!(
        document["values"]
            .as_array()
            .is_some_and(|rows| rows.len() > 1),
        "{item}"
    );
    let supplied =
        String::from_utf8(fsl_foundation::canonical_json::encode(document).unwrap()).unwrap();
    request["request"]["require_certified"] = json!(true);
    request["request"]["items"][0]["options"] = json!({
        "exact_probability_route": "stationary-survival/v1",
        "exact_probability_check": supplied,
    });
    let path = case.json("check-expanded.json", &request);
    let limits = AnalyzeReadLimits {
        bytes: 8_388_608,
        items: 1,
        replay_cases: 0,
    };
    let bytes = command::with_analyze_execution(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
        |execution| {
            let (reader, compute) = execution.into_parts();
            let (result, facts) = compute.execute_with_facts().unwrap();
            let item = &result.value.as_value()["items"][0];
            assert_eq!(item["record"]["result"], "proved", "{item}");
            assert_eq!(
                item["probability_evidence"]["checked"]["status"], "accepted",
                "{item}"
            );
            assert!(
                item["probability_evidence"].get("written").is_none(),
                "{item}"
            );
            let certification = Some(fsl_replay::Certification::Certified);
            assert_eq!(facts.records[0].value().certification(), certification);
            let bytes = reader.encode(&result, limits).unwrap();
            let read = reader.read(&bytes, limits).unwrap();
            assert_eq!(
                read.facts().records[0].value().certification(),
                certification
            );
            let mut forged: Value = serde_json::from_slice(&bytes).unwrap();
            forged["outcome"]["items"][0]["probability_evidence"]["checked"]["status"] =
                json!("incomplete");
            assert!(matches!(
                reader.read(&serde_json::to_vec(&forged).unwrap(), limits),
                Err(AnalyzeReadError::Context("/items/stationary-owner"))
            ));
            bytes
        },
    )
    .unwrap();
    command::with_analyze_execution(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
        |execution| {
            let (reader, _compute) = execution.into_parts();
            assert!(matches!(
                reader.read(&bytes, limits),
                Err(AnalyzeReadError::Context("/items/stationary-owner"))
            ));
        },
    )
    .unwrap();
}

#[test]
#[trace("TC-638", "FR-203-AC-42")]
fn exact_probability_deliver_scheduler_extrema_match_the_field() {
    let (_case, path) = deliver_scheduler_bounds_case();
    let outcome = profile_exact_request(&path, "Deliver", 2);
    assert_eq!(results(outcome.value.as_value()), ["proved", "proved"]);
    assert!(initial_exact_value_is(
        &outcome.value.as_value()["items"][0],
        "24",
        "25"
    ));
    assert!(initial_exact_value_is(
        &outcome.value.as_value()["items"][1],
        "99",
        "100"
    ));
    assert_eq!(outcome.exit_code, 0);
}

#[test]
#[trace("TC-638", "FR-203-AC-42")]
#[ignore = "QSL-5088 large sparse profile is run explicitly, not on the default integration path"]
fn exact_probability_observer_reports_large_sparse_control() {
    let (_case, path) = large_sparse_probability_case();
    let observed = profile_exact_request(&path, "LargeSparse", 1);
    assert_eq!(results(observed.value.as_value()), ["proved"]);
    assert!(initial_exact_value_is(
        &observed.value.as_value()["items"][0],
        "1",
        "1"
    ));
    assert_eq!(observed.exit_code, 0);
}

#[test]
#[trace("TC-638", "FR-203-AC-42")]
#[ignore = "QSL-5088 NoFault size ladder is run explicitly, not on the default integration path"]
fn exact_probability_observer_profiles_nofault_size_ladder() {
    for attempt_count in [10, 100, 300, 1000] {
        let (_case, path) = no_fault_probability_case(attempt_count);
        let observed = profile_exact_request(&path, &format!("NoFault-{attempt_count}"), 1);
        assert_eq!(results(observed.value.as_value()), ["proved"]);
        let expected_numerator = decimal_power(9_999_999, attempt_count);
        let expected_denominator = decimal_power(10_000_000, attempt_count);
        assert!(initial_exact_value_is(
            &observed.value.as_value()["items"][0],
            &expected_numerator,
            &expected_denominator
        ));
        assert_eq!(observed.exit_code, 0);
    }
}

#[test]
#[trace("FR-620-AC-21")]
fn admitted_analyze_cancellation_before_native_work_reports_no_invocation() {
    use fsl_command::command::{self, CommandLimits};

    let (_case, path) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let cancel = Cancel::new();
    let mut invocations = 0;
    let result = command::with_analyze_execution(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &cancel,
        |execution| {
            assert_eq!(execution.selection().requests().len(), 1);
            cancel.cancel(filament_exact::CancelCause::Requested);
            execution.execute_observing_native(&mut |_| invocations += 1)
        },
    )
    .expect("admit before cancellation")
    .expect("settle original cancellation");
    assert_eq!(invocations, 0);
    assert_eq!(result.exit_code, 22);
    let record = &result.value.as_value()["items"][0]["record"];
    assert_eq!(record["result"], "incomplete");
    assert_eq!(
        record["cause"],
        json!({"kind": "cancelled", "source": "requested"})
    );
}

#[test]
#[trace("FR-620-AC-19")]
fn admitted_analyze_meaning_binds_content_and_preserves_logical_identity_across_paths() {
    use fsl_command::command::{self, CommandLimits};

    let input = request(json!([{"claim": "WithinCapacity"}]));
    let (case, path) = counter(SOURCE.as_bytes(), &input);
    let meaning = |path: &std::path::Path| {
        command::with_analyze_execution(
            path,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                (
                    execution
                        .package_identity(8_388_608)
                        .expect("nominal identity"),
                    execution
                        .canonical_request(8_388_608)
                        .expect("actual content meaning"),
                )
            },
        )
        .expect("admit without executing an engine")
    };
    let original = meaning(&path);
    case.write("copied.fsl", SOURCE.as_bytes());
    let mut copied = input.clone();
    copied["request"]["program"]["source"]["file"] = "copied.fsl".into();
    let copied_path = case.json("copy.json", &copied);
    assert_eq!(
        meaning(&copied_path),
        original,
        "physical paths are not logical identities"
    );
    case.write(
        "copied.fsl",
        SOURCE.replace("q.value <= 2", "q.value <= 1").as_bytes(),
    );
    assert_ne!(
        meaning(&copied_path).1,
        original.1,
        "changed content cannot reuse the old meaning"
    );
    copied["request"]["program"]["source"]["identity"] = "different-logical-source".into();
    let logical_path = case.json("logical.json", &copied);
    assert_ne!(meaning(&logical_path).1, original.1);
    let mut changed_options = input.clone();
    changed_options["request"]["items"][0]["temporal"] = json!({"limits":{"max_states":1}});
    let option_path = case.json("options.json", &changed_options);
    assert_ne!(
        meaning(&option_path).1,
        original.1,
        "effective engine limits belong to meaning"
    );
}

#[test]
#[trace("FR-621-AC-34", "FR-255-AC-71", "FSpec-FR-331-AC-75")]
fn spill_ceiling_selection_distinguishes_invariants_from_named_operations() {
    use fsl_command::command::{self, CommandLimits};
    use fsl_foundation::RequestIndex;
    let source = format!("{SOURCE}\ninvariant Capacity using values on Queue::Counter at current {{ self.value <= 2 }}\n");
    let mut input = request(json!([
        {"claim":"Capacity","kind":"operation-contract"},
        {"claim":"SpaceAvailable","kind":"operation-contract","backend":"en-1"},
        {"claim":"WithinCapacity"}
    ]));
    input["request"]["subject"] = json!({
        "initial_states":[{"authority":"contracts","identity":"queue-start"}],
        "universes":[{"authority":"contracts","identity":"queue-start"}]
    });
    let (_case, path) = counter(source.as_bytes(), &input);
    let mut caller = CommandLimits::analyze();
    let (setting, value) =
        fsl_foundation::setting::parse_operands(["model_check.spill_memory_ceiling_bytes=37"])
            .unwrap()[0];
    caller.set(setting, value).unwrap();
    command::with_analyze_execution(
        &path,
        RunLimits::default(),
        &caller,
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
        |execution| {
            let (reader, _) = execution.into_parts();
            let selection = reader.selection();
            assert!(selection.is_state_search(RequestIndex::new(0)));
            assert!(!selection.is_state_search(RequestIndex::new(1)));
            assert!(selection.is_state_search(RequestIndex::new(2)));
        },
    )
    .unwrap();
}

/// Preserve the genuine EN-1 stop and change only the meaning it claims.
/// A 37-byte ceiling stops at the minimum resident size before spill I/O.
#[test]
#[trace("FR-620-AC-19", "FR-621-AC-36", "FR-255-AC-49")]
fn spill_ceiling_preserves_fresh_evidence_when_persistence_is_unsupported() {
    use fsl_command::command::{self, AnalyzeReadError, AnalyzeReadLimits, CommandLimits};
    use fsl_foundation::setting::parse_operands;

    let (_case, path) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let limits = AnalyzeReadLimits {
        bytes: 8_388_608,
        items: 10,
        replay_cases: 100,
    };
    for ceiling in [Some(37), Some(1024), None] {
        let mut caller = CommandLimits::analyze();
        if let Some(bytes) = ceiling {
            let operand = format!("model_check.spill_memory_ceiling_bytes={bytes}");
            let (setting, bound) = parse_operands([operand.as_str()]).unwrap()[0];
            caller.set(setting, bound).unwrap();
        }
        command::with_analyze_execution(
            &path,
            RunLimits::default(),
            &caller,
            &mut crate::negotiation::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let meaning = execution.canonical_request(limits.bytes).unwrap();
                let key: Value = serde_json::from_slice(&meaning).unwrap();
                assert_eq!(
                    key.get("spill"),
                    Some(&json!(ceiling.map(|n| n.to_string())))
                );
                assert!(key["settings"]
                    .get("model_check.spill_memory_ceiling_bytes")
                    .is_none());
                if ceiling == Some(37) {
                    let (reader, compute) = execution.into_parts();
                    let (result, facts) = compute.execute_with_facts().unwrap();
                    assert_eq!(result.exit_code, 22, "{}", result.value.as_value());
                    // The reader cannot reconstruct temporal axes or exploration.
                    // Both must survive on the original native result.
                    assert!(matches!(
                        reader.encode(&result, limits),
                        Err(AnalyzeReadError::Unsupported("/items/evidence"))
                    ));
                    assert!(matches!(
                        reader.validate_fresh(&result, limits),
                        Err(AnalyzeReadError::Unsupported("/items/evidence"))
                    ));
                    assert_eq!(facts.origins, [Some(fsl_route::ProviderOrigin::Linked)]);
                    assert!(!facts.contains_wall_time);
                    assert_eq!(facts.category, facts.records[0].value().category());
                    assert!(matches!(
                        facts.records[0].value(),
                        fsl_replay::TerminalValue::Incomplete(
                            fsl_replay::IncompleteCause::Stopped { stop }
                        ) if stop.setting == Some(fsl_replay::ModelCheckLimit::SpillMemoryBytes.setting())
                            && stop.bound == Some(37)
                    ));
                    let item = &result.value.as_value()["items"][0];
                    assert!(item["axes"].is_object());
                    assert!(item["exploration"].is_object());
                    assert_eq!(item["record"]["backend"], "en-1");
                    assert_eq!(
                        item["record"]["cause"],
                        json!({
                            "kind": "limit-reached", "limit": "spill_memory_bytes",
                            "setting": "model_check.spill_memory_ceiling_bytes", "value": 37,
                        })
                    );
                    assert_eq!(item["accounting"]["spill_memory_ceiling_bytes"], 37);
                }
            },
        )
        .unwrap();
    }
}

#[test]
#[trace("FR-620-AC-20")]
fn admitted_analyze_keeps_caller_faults_outside_results_and_refuses_duplicate_identity_first() {
    use fsl_command::command::{self, CommandLimits};

    let (_case, path) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let fault = command::with_analyze_execution(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
        |_execution| Err::<(), _>(std::io::Error::from(std::io::ErrorKind::PermissionDenied)),
    )
    .expect("admitted operation")
    .expect_err("caller fault");
    assert_eq!(fault.kind(), std::io::ErrorKind::PermissionDenied);
    let mut visits = 0;
    let refused = command::with_analyze_execution(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        vec![fsl_analyze::analyze::Engine::model_check().expect("real linked engine")],
        &ProviderOptions::default(),
        &Cancel::new(),
        |_execution| {
            visits += 1;
        },
    );
    assert!(
        refused.is_err(),
        "a duplicate identity must refuse admission"
    );
    assert_eq!(
        visits, 0,
        "no downstream lookup can occur before identity admission"
    );
}

/// FR-286-AC-3: a proved item exits 0 with one `analyze` outcome.

#[test]
#[trace("FR-286-AC-3")]
fn a_proved_item_exits_0() {
    let (_case, path) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let outcome = analyze(&path);
    let document = outcome.expect("analyze", "success", 0);
    assert_eq!(results(document), ["proved"]);
}

/// FR-286-AC-14: a refuted item exits 10 with its counterexample.
#[test]
#[trace("FR-286-AC-14", "FR-285-AC-1")]
fn a_refuted_item_exits_10_with_a_counterexample() {
    let (_case, path) = counter(SOURCE.as_bytes(), &request(json!([{"claim": "NeverFull"}])));
    let outcome = analyze(&path);
    let document = outcome.expect("analyze", "violation", 10);
    assert_eq!(results(document), ["refuted"]);
    assert!(
        document["items"][0]["counterexample"].is_object(),
        "{document}"
    );
}

#[test]
#[trace("FR-1070-AC-2", "FR-1070-AC-4")]
fn default_invariant_product_request_preserves_the_concrete_native_witness() {
    let source = r#"language "ix:native" edition "1-draft";
profile values = "filament.value.complete/v1";
model Queue = "test/counter";
pre CanStep using values on Queue::Counter::inc { self.value = 0 }
post Step using values on Queue::Counter::inc { self.value = 1 }
invariant Safe using values on Queue::Counter at current { self.value = 0 }
"#;
    let (_case, path) = counter(source.as_bytes(), &request(json!([{"claim": "Safe"}])));
    let outcome = analyze(&path);
    let document = outcome.expect("analyze", "violation", 10);
    assert_eq!(results(document), ["refuted"]);
    assert!(
        document["items"][0]["counterexample"].is_object(),
        "{document}"
    );
}

/// FR-620-AC-7 and FR-285-AC-2: an item over its `max_states` budget is
/// incomplete, and a refuted item beside it gives exit 22, not 10.
#[test]
#[trace("FR-620-AC-7", "FR-285-AC-2", "FR-286-AC-3")]
fn an_item_over_budget_is_incomplete_and_outranks_a_violation() {
    let items = json!([{"claim": "NeverFull"},
        {"claim": "WithinCapacity", "temporal": {"limits": {"max_states": 1}}}]);
    let (_case, path) = counter(SOURCE.as_bytes(), &request(items));
    let outcome = analyze(&path);
    assert_eq!(outcome.exit, 22, "{}", outcome.document);
    super::assert_outcome_schema(&outcome.document);
    assert_eq!(results(&outcome.document), ["refuted", "incomplete"]);
}

/// A handle that already carries its cause when the call starts settles every
/// item of the decoded request `incomplete` with that cause, exit 22, and
/// reports no run diagnostic in its place.
#[trace("FR-276-AC-1", "FR-276-AC-7", "FR-620-AC-21")]
#[test]
fn a_cancelled_run_settles_every_item_incomplete() {
    let items = json!([{"claim": "WithinCapacity"}, {"claim": "NeverFull"}]);
    let (_case, path) = counter(SOURCE.as_bytes(), &request(items));
    for (cause, source) in [
        (filament_exact::CancelCause::Requested, "requested"),
        (filament_exact::CancelCause::Deadline, "deadline"),
    ] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let outcome = analyze_under(
            &path,
            RunLimits::default(),
            &ProviderOptions::default(),
            &cancel,
        );
        assert_eq!(outcome.exit, 22, "{}", outcome.document);
        super::assert_outcome_schema(&outcome.document);
        assert_eq!(results(&outcome.document), ["incomplete", "incomplete"]);
        for (item, claim) in outcome.document["items"]
            .as_array()
            .expect("items")
            .iter()
            .zip(["WithinCapacity", "NeverFull"])
        {
            assert_eq!(item["claim_name"], claim, "{item}");
            assert_eq!(
                item["record"]["cause"],
                json!({"kind": "cancelled", "source": source}),
                "{item}"
            );
        }
    }
}

/// A malformed request decodes to no item, so a cancelled handle settles none:
/// the document is the refusal, with empty `items` and one run diagnostic.
#[trace("FR-620-AC-21", "FR-624-AC-1")]
#[test]
fn a_cancelled_malformed_request_settles_no_item() {
    let mut malformed = request(json!([{"claim": "WithinCapacity"}]));
    malformed["unknown_member"] = json!(1);
    let (_case, path) = counter(SOURCE.as_bytes(), &malformed);
    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let outcome = analyze_under(
        &path,
        RunLimits::default(),
        &ProviderOptions::default(),
        &cancel,
    );
    assert_eq!(outcome.exit, 20, "{}", outcome.document);
    assert_eq!(
        outcome.document["items"].as_array().map(Vec::len),
        Some(0),
        "{}",
        outcome.document
    );
    assert_eq!(
        outcome.document["diagnostics"].as_array().map(Vec::len),
        Some(1),
        "{}",
        outcome.document
    );
}

/// FR-621-AC-10: a claim the program lacks settles as one `invalid-request`
/// item (`record.settled_by` `disposition`), the document is a refusal, exit
/// 20, and the aggregate names the gap.
#[test]
#[trace("FR-621-AC-10")]
fn an_unknown_claim_is_an_invalid_request_item() {
    let (_case, path) = counter(SOURCE.as_bytes(), &request(json!([{"claim": "Absent"}])));
    let outcome = analyze(&path);
    let document = outcome.expect("analyze", "refusal", 20);
    assert_eq!(
        document["items"].as_array().map(Vec::len),
        Some(1),
        "{document}"
    );
    assert_eq!(
        document["items"][0]["record"]["settled_by"], "disposition",
        "{document}"
    );
    assert!(
        document["items"][0]["record"].get("backend").is_none(),
        "{document}"
    );
    assert_eq!(
        document["aggregate"]["gaps"][0]["result"], "invalid-request",
        "{document}"
    );
}

/// FR-620-AC-9: a run request handed to analyze and an unknown
/// request member each refuse the whole request, exit 20, `invalid-request`.
#[test]
#[trace("FR-620-AC-9")]
fn whole_request_defects_refuse() {
    let mut wrong_format = request(json!([{"claim": "WithinCapacity"}]));
    wrong_format["format"] = json!("native-run/1");
    let mut unknown = request(json!([{"claim": "WithinCapacity"}]));
    unknown["request"]["extra"] = json!(true);
    for document in [wrong_format, unknown] {
        let (_case, path) = counter(SOURCE.as_bytes(), &document);
        let outcome = analyze(&path);
        outcome.refused("analyze", 20, "invalid-request");
    }
}

/// FR-286-AC-19: an ill-typed program refuses `ill_typed`, exit 20.
#[test]
#[trace("FR-286-AC-19")]
fn an_ill_typed_program_refuses() {
    let source = SOURCE.replace("q.value <= 2", "q.value + true");
    let (_case, path) = counter(
        source.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let outcome = analyze(&path);
    let diagnostic = outcome.refused("analyze", 20, "ill_typed");
    assert!(diagnostic["details"].is_null(), "{diagnostic}");
}

/// FR-624-AC-6, FR-026-AC-9: each intake ceiling one byte short stops at intake,
/// exit 22 naming its setting and value and no option, since `analyze` has
/// none; at the exact size the request runs.
#[test]
#[trace("FR-624-AC-6", "FR-026-AC-9")]
fn request_byte_ceiling_is_reached_and_raised() {
    let (_case, path) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let size = std::fs::metadata(&path).unwrap().len() as usize;
    let limits = |request_bytes| RunLimits {
        request_bytes,
        ..RunLimits::default()
    };
    let over = analyze_under(
        &path,
        limits(size - 1),
        &ProviderOptions::default(),
        &Cancel::new(),
    );
    over.expect("analyze", "incomplete", 22);
    let text = over.document.to_string();
    assert!(
        text.contains(&format!("request_bytes limit {} exceeded", size - 1)),
        "{text}"
    );
    assert!(!text.contains("--"), "{text}");
    let over = analyze_under(
        &path,
        RunLimits {
            dependent_bytes: 1,
            ..RunLimits::default()
        },
        &ProviderOptions::default(),
        &Cancel::new(),
    );
    over.expect("analyze", "incomplete", 22);
    let text = over.document.to_string();
    assert!(text.contains("dependent_bytes limit 1 exceeded"), "{text}");
    assert!(!text.contains("--"), "{text}");
    let fits = analyze_under(
        &path,
        limits(size),
        &ProviderOptions::default(),
        &Cancel::new(),
    );
    fits.expect("analyze", "success", 0);
}

/// `fsl analyze` of `path` under `--limit <setting>=<bound>`.
fn analyze_with_limit(
    path: &std::path::Path,
    setting: fsl_foundation::Setting,
    bound: u64,
) -> super::Outcome {
    analyze_with_limits(path, &[(setting, bound)])
}

fn analyze_with_limits(
    path: &std::path::Path,
    settings: &[(fsl_foundation::Setting, u64)],
) -> super::Outcome {
    analyze_with_limits_and_cancel(path, settings, &Cancel::new())
}

fn analyze_with_limits_and_cancel(
    path: &std::path::Path,
    settings: &[(fsl_foundation::Setting, u64)],
    cancel: &Cancel,
) -> super::Outcome {
    use fsl_command::command::CommandLimits;

    let mut limits = CommandLimits::analyze();
    for &(setting, bound) in settings {
        limits
            .set(setting, bound)
            .expect("analyze exposes the setting");
    }
    match fsl_command::command::analyze_with_providers_and_limits(
        path,
        RunLimits::default(),
        &limits,
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        cancel,
    ) {
        Ok(result) => super::Outcome::from_value(result.value.as_value(), result.exit_code),
        Err(error) => super::Outcome::refusal(&error),
    }
}

/// The item named `claim` in an analyze outcome document.
fn item_named<'a>(document: &'a Value, claim: &str) -> &'a Value {
    document["items"]
        .as_array()
        .expect("items")
        .iter()
        .find(|item| item["claim_name"] == claim)
        .unwrap_or_else(|| panic!("no item {claim}: {document}"))
}

#[test]
#[trace("TC-721", "FR-255-AC-82")]
fn typed_product_analysis_accepts_packing_capacity_without_recording_it() {
    let (_case, temporal) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let refinement = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/corpus/refinement/refinement-identity.analyze.json");
    let packing = fsl_foundation::Setting::AnalysisPackingWorkspaceBytes;
    for (path, claim) in [
        (temporal.as_path(), "WithinCapacity"),
        (refinement.as_path(), "CounterIdentity"),
    ] {
        let ordinary = analyze(path);
        let expected = ordinary.expect("analyze", "success", 0);
        assert_eq!(item_named(expected, claim)["record"]["result"], "proved");
        for capacity in [0, 4096] {
            let configured = analyze_with_limit(path, packing, capacity);
            assert_eq!(configured.expect("analyze", "success", 0), expected);
        }
    }
}

#[test]
#[cfg(feature = "test-support")]
#[trace("TC-1417", "FR-101-AC-22")]
fn typed_products_retain_restore_and_fall_back_on_the_checked_routes() {
    use fsl_eval::simulation::model::{
        observe_first_backed_product_decline, observe_product_charges, observe_product_packing,
        Packing, ProductPackingEvents, ProductRouteBoundary, ProductRouteCharge,
    };
    use fsl_foundation::Setting::{
        AnalysisPackingWorkspaceBytes, ModelCheckMaxTransitions, ModelCheckSpillMemoryCeilingBytes,
    };

    // The root has two distinct still-queued successors. The first can
    // restore through the second's native directory before either is retired.
    let branching = SOURCE
        .replace("self.value < 2", "self.value < 3")
        .replace(
            "self.value - pre(self.value) = 1",
            "self.value > pre(self.value) and (pre(self.value) > 0 or self.value <= 2)",
        )
        .replace("q.value <= 2", "q.value <= 3")
        + "terminal Done using values on Queue any;\n";
    let (_case, temporal) = counter(
        branching.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let (_refinement_case, refinement) = refinement_packing_fixture("self.value");
    for (path, claim, max_transitions, attempted_transitions) in [
        (temporal.as_path(), "WithinCapacity", 2, &[0, 1, 2][..]),
        // The first concrete edge also charges its one abstract successor.
        // The next concrete attempt is refused at total 2 by the bound of 1.
        (refinement.as_path(), "CounterIdentity", 1, &[0, 2][..]),
    ] {
        let (ordinary, events) = observe_product_packing(Packing::Auto, || analyze(path));
        let expected = ordinary.expect("analyze", "success", 0);
        assert_eq!(events, ProductPackingEvents::default(), "{claim}");
        assert_eq!(item_named(expected, claim)["record"]["result"], "proved");
        assert_eq!(
            item_named(expected, claim)["record"]["certification"],
            "certified"
        );

        // Absent, zero and insufficient space all use the same native
        // representation and settle the same evidence document.
        for capacity in [0, 1] {
            let (native, events) = observe_product_packing(Packing::Auto, || {
                analyze_with_limit(path, AnalysisPackingWorkspaceBytes, capacity)
            });
            assert_eq!(events, ProductPackingEvents::default(), "{claim}");
            assert_eq!(native.expect("analyze", "success", 0), expected);
        }

        let (native, events) = observe_product_packing(Packing::Off, || {
            analyze_with_limit(path, AnalysisPackingWorkspaceBytes, 4096)
        });
        assert_eq!(events, ProductPackingEvents::default(), "{claim}");
        assert_eq!(native.expect("analyze", "success", 0), expected);
        let (packed, events) = observe_product_packing(Packing::Auto, || {
            analyze_with_limit(path, AnalysisPackingWorkspaceBytes, 4096)
        });
        assert!(events.retained > 0, "{claim}: {events:?}");
        assert!(events.restored > 0, "{claim}: {events:?}");
        assert_eq!(packed.expect("analyze", "success", 0), expected);

        let (reused, events) = observe_first_backed_product_decline(|| {
            analyze_with_limit(path, AnalysisPackingWorkspaceBytes, 4096)
        });
        assert_eq!(events.declined_after_backing, 1, "{claim}: {events:?}");
        assert!(events.declined_row_native_uses > 0, "{claim}: {events:?}");
        assert!(
            events.retained > 0 && events.restored > 0,
            "{claim}: {events:?}"
        );
        assert_eq!(reused.expect("analyze", "success", 0), expected);

        let spill = |packing| {
            observe_product_packing(packing, || {
                analyze_with_limits(
                    path,
                    &[
                        (ModelCheckSpillMemoryCeilingBytes, 1 << 20),
                        (AnalysisPackingWorkspaceBytes, 4096),
                    ],
                )
            })
        };
        let (spilled_off, off_events) = spill(Packing::Off);
        let (spilled_auto, auto_events) = spill(Packing::Auto);
        assert_eq!(off_events, ProductPackingEvents::default(), "{claim}");
        assert_eq!(auto_events, ProductPackingEvents::default(), "{claim}");
        assert_eq!(
            spilled_auto.expect("analyze", "success", 0),
            spilled_off.expect("analyze", "success", 0),
        );

        let (_, auto_polls) = typed_product_polls(path, Packing::Auto, None);
        let (_, native_polls) = typed_product_polls(path, Packing::Off, None);
        assert_same_product_polls(claim, &auto_polls, &native_polls);
        let first_restored = auto_polls
            .first_restored
            .expect("a restored row was evaluated");
        let (cancelled_auto, auto_polls) =
            typed_product_polls(path, Packing::Auto, Some(first_restored));
        let (cancelled_native, native_polls) =
            typed_product_polls(path, Packing::Off, Some(first_restored));
        assert_eq!(
            auto_polls.cancelled_at,
            Some(ProductRouteBoundary::BeforeExpansion(first_restored))
        );
        assert_eq!(auto_polls.cancelled_at, native_polls.cancelled_at);
        assert_same_product_polls(claim, &auto_polls, &native_polls);
        assert_eq!(
            cancelled_auto.expect("analyze", "incomplete", 22),
            cancelled_native.expect("analyze", "incomplete", 22),
        );

        let tight = |packing| {
            observe_product_charges(|| {
                observe_product_packing(packing, || {
                    analyze_with_limits(
                        path,
                        &[
                            (ModelCheckMaxTransitions, max_transitions),
                            (AnalysisPackingWorkspaceBytes, 4096),
                        ],
                    )
                })
            })
        };
        let ((native_tight, native_events), native_charges) = tight(Packing::Off);
        let ((packed_tight, events), packed_charges) = tight(Packing::Auto);
        assert_eq!(native_events, ProductPackingEvents::default(), "{claim}");
        assert!(events.restored > 0, "{claim}: {events:?}");
        assert_eq!(
            packed_charges, native_charges,
            "{claim}: ordered route charges"
        );
        let charged_totals: Vec<_> = packed_charges
            .iter()
            .filter_map(|charge| match charge {
                ProductRouteCharge::Transition(total) => Some(*total),
                ProductRouteCharge::RetainedBytes(_) => None,
            })
            .collect();
        assert_eq!(
            charged_totals, attempted_transitions,
            "{claim}: attempts through the denial"
        );
        assert_eq!(
            packed_tight.expect("analyze", "incomplete", 22),
            native_tight.expect("analyze", "incomplete", 22),
        );
    }
    typed_product_retained_byte_stop(&temporal);
}

#[cfg(feature = "test-support")]
fn typed_product_retained_byte_stop(path: &std::path::Path) {
    use fsl_eval::simulation::model::{
        observe_product_charges, observe_product_packing, Packing, ProductPackingEvents,
        ProductRouteCharge,
    };
    use fsl_foundation::Setting::{AnalysisPackingWorkspaceBytes, AnalysisRetainedBytes};

    let run = |packing, retained_bytes| {
        let mut settings = vec![(AnalysisPackingWorkspaceBytes, 4096)];
        if let Some(bytes) = retained_bytes {
            settings.push((AnalysisRetainedBytes, bytes));
        }
        observe_product_charges(|| {
            observe_product_packing(packing, || analyze_with_limits(path, &settings))
        })
    };
    let ((ordinary, events), charges) = run(Packing::Auto, None);
    ordinary.expect("analyze", "success", 0);
    let restored = events
        .charges_before_first_restore
        .expect("an actual restore");
    let denied_at = charges
        .iter()
        .enumerate()
        .skip(restored)
        .find_map(|(at, charge)| {
            matches!(charge, ProductRouteCharge::RetainedBytes(_)).then_some(at)
        })
        .expect("the restored state discovers a new node");
    let prefix = &charges[..=denied_at];
    let needed: u64 = prefix
        .iter()
        .map(|charge| match charge {
            ProductRouteCharge::RetainedBytes(bytes) => *bytes,
            ProductRouteCharge::Transition(_) => 0,
        })
        .sum();

    let bound = needed - 1;
    let ((off, off_events), off_charges) = run(Packing::Off, Some(bound));
    let ((auto, auto_events), auto_charges) = run(Packing::Auto, Some(bound));
    assert_eq!(off_events, ProductPackingEvents::default());
    assert_eq!(auto_events.charges_before_first_restore, Some(restored));
    assert_eq!(auto_charges, prefix);
    assert_eq!(off_charges, prefix);
    let auto = auto.expect("analyze", "incomplete", 22);
    assert_eq!(auto, off.expect("analyze", "incomplete", 22));
    assert_eq!(
        item_named(auto, "WithinCapacity")["record"]["cause"],
        json!({
            "kind": "limit-reached",
            "limit": "retained_bytes",
            "setting": "analysis.retained_bytes",
            "value": bound,
        }),
    );
}

#[cfg(feature = "test-support")]
#[derive(Debug, Default)]
struct ProductPollTrace {
    boundaries: Vec<(fsl_eval::simulation::model::ProductRouteBoundary, usize)>,
    first_restored: Option<usize>,
    cancelled_at: Option<fsl_eval::simulation::model::ProductRouteBoundary>,
    total: usize,
}

#[cfg(feature = "test-support")]
fn assert_same_product_polls(claim: &str, auto: &ProductPollTrace, off: &ProductPollTrace) {
    use fsl_eval::simulation::model::ProductRouteBoundary;
    let route_trace = |trace: &ProductPollTrace| {
        assert_eq!(
            trace.boundaries.first().unwrap().0,
            ProductRouteBoundary::Entered
        );
        assert_eq!(
            trace.boundaries.last().unwrap().0,
            ProductRouteBoundary::Exited
        );
        trace
            .boundaries
            .windows(2)
            .map(|pair| (pair[1].0, pair[1].1 - pair[0].1))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        route_trace(auto),
        route_trace(off),
        "{claim}: ordered product caller polls\nAuto {auto:?}\nOff {off:?}",
    );
    if auto.total != off.total {
        eprintln!("{claim}: whole-command poll counts\nAuto {auto:?}\nOff {off:?}");
    }
}

#[cfg(feature = "test-support")]
fn typed_product_polls(
    path: &std::path::Path,
    packing: fsl_eval::simulation::model::Packing,
    cancel_at: Option<usize>,
) -> (super::Outcome, ProductPollTrace) {
    use fsl_eval::simulation::model::{
        observe_product_boundaries, observe_product_packing, product_packing_events,
        ProductRouteBoundary,
    };
    use fsl_foundation::Setting::AnalysisPackingWorkspaceBytes;
    use std::cell::RefCell;
    use std::rc::Rc;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    use std::sync::Arc;

    let polls = Arc::new(AtomicUsize::new(0));
    let cancel = {
        let polls = Arc::clone(&polls);
        Cancel::observing(move || {
            polls.fetch_add(1, Relaxed);
        })
    };
    let trace = Rc::new(RefCell::new(ProductPollTrace::default()));
    let observe = {
        let polls = Arc::clone(&polls);
        let trace = Rc::clone(&trace);
        let cancel = cancel.clone();
        move |boundary| {
            let mut trace = trace.borrow_mut();
            trace.boundaries.push((boundary, polls.load(Relaxed)));
            if let ProductRouteBoundary::BeforeExpansion(node) = boundary {
                if product_packing_events().is_some_and(|events| events.restored > 0) {
                    trace.first_restored.get_or_insert(node);
                }
                if cancel_at == Some(node) {
                    trace.cancelled_at = Some(boundary);
                    cancel.cancel(filament_exact::CancelCause::Requested);
                }
            }
        }
    };
    let (outcome, _) = observe_product_packing(packing, || {
        observe_product_boundaries(observe, || {
            analyze_with_limits_and_cancel(path, &[(AnalysisPackingWorkspaceBytes, 4096)], &cancel)
        })
    });
    let mut trace = Rc::try_unwrap(trace)
        .expect("the observer scope ended")
        .into_inner();
    trace.total = polls.load(Relaxed);
    (outcome, trace)
}

#[test]
#[cfg(feature = "test-support")]
#[trace("TC-1417", "FR-101-AC-22")]
fn typed_product_witnesses_replay_through_the_ordinary_consumers() {
    use fsl_eval::simulation::model::{observe_product_packing, Packing, ProductPackingEvents};
    use fsl_foundation::Setting::AnalysisPackingWorkspaceBytes;

    let branching = SOURCE
        .replace("self.value < 2", "self.value < 3")
        .replace(
            "self.value - pre(self.value) = 1",
            "self.value > pre(self.value) and (pre(self.value) > 0 or self.value <= 2)",
        )
        .replace("q.value < 2", "q.value < 3")
        + "terminal Done using values on Queue any;\n";
    let (_case, temporal) = counter(
        branching.as_bytes(),
        &request(json!([{"claim": "NeverFull"}])),
    );

    // This map agrees with both roots and the first edge. Its second edge
    // expands a retained concrete row before disagreeing about the next state.
    let (_refinement_case, refinement_path) =
        refinement_packing_fixture("if self.value < 2 then self.value else 1");

    // Command settlement calls the unchanged ordinary trace consumer for each
    // producer mode. Requiring a reproduced refutation observes its success.
    for (path, claim, field, confirmed) in [
        (temporal.as_path(), "NeverFull", "reproduced", json!(true)),
        (
            refinement_path.as_path(),
            "CounterIdentity",
            "status",
            json!("reproduced-with-evaluated-witness"),
        ),
    ] {
        let (off, off_events) = observe_product_packing(Packing::Off, || {
            analyze_with_limit(path, AnalysisPackingWorkspaceBytes, 4096)
        });
        assert_eq!(off_events, ProductPackingEvents::default(), "{claim}");
        let expected = off.expect("analyze", "violation", 10);
        let (auto, events) = observe_product_packing(Packing::Auto, || {
            analyze_with_limit(path, AnalysisPackingWorkspaceBytes, 4096)
        });
        assert!(
            events.retained > 0 && events.restored > 0,
            "{claim}: {events:?}"
        );
        let actual = auto.expect("analyze", "violation", 10);
        assert_eq!(actual, expected);
        for producer in [actual, expected] {
            let result = item_named(producer, claim);
            assert!(result["counterexample"].is_object(), "{result}");
            assert_eq!(result["replay"][field], confirmed, "{result}");
        }
    }
}

#[cfg(feature = "test-support")]
fn refinement_packing_fixture(mapping: &str) -> (Case, std::path::PathBuf) {
    let repo = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let fixture = repo.join("tests/corpus/refinement");
    let refinement = Case::new();
    let source = std::fs::read_to_string(fixture.join("refinement-identity.native"))
        .expect("the checked refinement fixture source")
        .replace("value = self.value;", &format!("value = {mapping};"))
        + "terminal Done using v on M any;\n";
    refinement.write("refinement-identity.native", source.as_bytes());
    for name in ["counter-step-package.json", "counter-step-v0.json"] {
        let input = std::fs::read(repo.join("fsl-conformance/cases").join(name))
            .expect("the checked refinement fixture input");
        refinement.write(name, &input);
    }
    let input = std::fs::read_to_string(fixture.join("refinement-identity.analyze.json"))
        .expect("the checked refinement request")
        .replace("../../../fsl-conformance/cases/", "");
    let request = refinement.write("refinement-identity.analyze.json", input.as_bytes());
    (refinement, request)
}

/// The diagnostic of the item named `claim` when it settled a stage limit on
/// `setting`; `None` when the item settled otherwise or the run refused before
/// any item (an accepted bound can run on into a later stage).
fn limit_diagnostic<'a>(document: &'a Value, claim: &str, setting: &str) -> Option<&'a Value> {
    let item = document["items"]
        .as_array()?
        .iter()
        .find(|item| item["claim_name"] == claim)?;
    let diagnostic = &item["record"]["diagnostic"];
    (diagnostic["detail"]["setting"] == setting).then_some(diagnostic)
}

/// A decimal catalog field of a limit detail.
fn detail_count(detail: &Value, field: &str) -> u64 {
    detail[field]
        .as_str()
        .and_then(|text| text.parse().ok())
        .unwrap_or_else(|| panic!("no {field}: {detail}"))
}

/// FR-255-AC-1: an emit or replay-read limit below the package's need settles
/// the affected item `incomplete` with `stage_limit_exceeded` and its catalog
/// record's `kind`, `bound`, `actual` and `setting`, and the request exits 22,
/// as `fsl compile` does; never `internal-failure`. The counter request emits
/// at the source; the corpus hyper requests emit inside the item's replay; the
/// parts-saga protocol formula replays through the protocol route.
#[test]
#[trace("FR-255-AC-1", "FR-255-AC-24")]
fn analyze_emit_output_bytes_limit_is_incomplete_not_internal_failure() {
    use fsl_foundation::Setting;

    let corpus =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/corpus/refinement");
    let saga = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/internal-failure-routes/parts-saga/requests/analyze");
    let (_case, counter_path) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let hyper_impossible = corpus.join("hyper-single-impossible.analyze.json");
    let hyper_reaches_three = corpus.join("hyper-single-reaches-three.analyze.json");
    let protocol = saga.join("formula-selected-clock.json");
    let items = [
        (&counter_path, "WithinCapacity"),
        (&hyper_impossible, "CanStayZero"),
        (&hyper_reaches_three, "CanReachThree"),
        (&protocol, "ReworkedAtOnce"),
    ];
    // `emit.output_bytes`: the first unpaid byte is `bound + 1` (FR-264-AC-6).
    for (path, claim) in items {
        for bound in [0u64, 10] {
            let outcome = analyze_with_limit(path, Setting::EmitOutputBytes, bound);
            let document = outcome.expect("analyze", "incomplete", 22);
            let diagnostic = &item_named(document, claim)["record"]["diagnostic"];
            assert_eq!(
                diagnostic["code"], "stage_limit_exceeded",
                "{claim} {bound}: {document}"
            );
            assert_eq!(
                diagnostic["cause"], "input-bytes-exceeded",
                "{claim} {bound}: {diagnostic}"
            );
            let detail = &diagnostic["detail"];
            assert_eq!(
                detail["kind"], "input-bytes-exceeded",
                "{claim} {bound}: {detail}"
            );
            assert_eq!(
                detail["setting"], "emit.output_bytes",
                "{claim} {bound}: {detail}"
            );
            assert_eq!(
                detail["bound"],
                bound.to_string(),
                "{claim} {bound}: {detail}"
            );
            assert_eq!(
                detail["actual"],
                (bound + 1).to_string(),
                "{claim} {bound}: {detail}"
            );
        }
    }
    // `replay.input_bytes`: each refusal's `actual` is the encoded size N the
    // reader measured. One byte below N refuses the same stage with actual
    // exactly N; at N the run progresses, to a later measured stage or to the
    // unrestricted outcome. No other setting counts as completion.
    for (path, claim) in [
        (&hyper_impossible, "CanStayZero"),
        (&hyper_reaches_three, "CanReachThree"),
    ] {
        let setting = "replay.input_bytes";
        let unrestricted = analyze(path);
        let expected = &item_named(&unrestricted.document, claim)["record"]["result"];
        let (mut bound, mut stages) = (0u64, 0);
        loop {
            let outcome = analyze_with_limit(path, Setting::ReplayInputBytes, bound);
            let Some(diagnostic) = limit_diagnostic(&outcome.document, claim, setting) else {
                let settled = &item_named(&outcome.document, claim)["record"]["result"];
                assert_eq!(
                    settled, expected,
                    "{claim} at {bound}: {}",
                    outcome.document
                );
                break;
            };
            outcome.expect("analyze", "incomplete", 22);
            assert_eq!(
                diagnostic["code"], "stage_limit_exceeded",
                "{claim} {bound}: {diagnostic}"
            );
            assert_eq!(
                diagnostic["cause"], "input-bytes-exceeded",
                "{claim} {bound}: {diagnostic}"
            );
            let detail = &diagnostic["detail"];
            assert_eq!(
                detail["kind"], "input-bytes-exceeded",
                "{claim} {bound}: {detail}"
            );
            assert_eq!(
                detail["bound"],
                bound.to_string(),
                "{claim} {bound}: {detail}"
            );
            let measured = detail_count(detail, "actual");
            assert!(measured > bound, "{claim} {bound}: {detail}");
            let below = analyze_with_limit(path, Setting::ReplayInputBytes, measured - 1);
            let diagnostic =
                limit_diagnostic(&below.document, claim, setting).unwrap_or_else(|| {
                    panic!("{claim}: no refusal below {measured}: {}", below.document)
                });
            let detail = &diagnostic["detail"];
            assert_eq!(
                detail["bound"],
                (measured - 1).to_string(),
                "{claim}: {detail}"
            );
            assert_eq!(detail["actual"], measured.to_string(), "{claim}: {detail}");
            bound = measured;
            stages += 1;
            assert!(stages <= 4, "{claim}: the reader never accepted a bound");
        }
        assert!(stages >= 1, "{claim}: the zero bound did not refuse");
    }
}

/// `--provider-limit` with no provider configured changes no FSL-settled
/// item (: limits are carried by provider requests only).
#[test]
fn provider_limits_without_a_provider_change_nothing() {
    let (_case, path) = counter(SOURCE.as_bytes(), &request(json!([{"claim": "NeverFull"}])));
    let mut options = ProviderOptions::default();
    options.provider_limits.max_frame_bytes = 1;
    options.provider_limits.deadline_ms = 1;
    let limited = analyze_under(&path, RunLimits::default(), &options, &Cancel::new());
    let plain = analyze(&path);
    assert_eq!(limited.exit, plain.exit);
    assert_eq!(limited.bytes, plain.bytes);
}

/// invalid UTF-8 in the program, and a missing, a directory and an
/// empty request operand, each refuse, exit 20.
#[test]
#[trace("FR-001-AC-3")]
fn odd_input_refuses() {
    let (case, path) = counter(INVALID_UTF8, &request(json!([{"claim": "WithinCapacity"}])));
    analyze(&path).expect("analyze", "refusal", 20);
    std::fs::create_dir_all(case.path("folder")).unwrap();
    for path in [
        case.path("absent.json"),
        case.path("folder"),
        case.write("empty.json", b""),
    ] {
        let outcome = analyze(&path);
        outcome.expect("analyze", "refusal", 20);
        assert_eq!(
            outcome.document["diagnostics"].as_array().map(Vec::len),
            Some(1),
            "{}",
            outcome.document
        );
    }
}

#[cfg(feature = "test-support")]
mod persisted_analyze {
    use super::*;
    use fsl_analyze::analyze::{BackendTool, Engine};
    use fsl_analyze::provider::{
        ExternalProvider, ProviderRequest, ProviderTarget, ProviderVerdict,
    };
    use fsl_command::command::{self, AnalyzeReadLimits, CommandLimits};
    use std::sync::{
        atomic::{AtomicBool, AtomicUsize, Ordering},
        Arc,
    };

    const BACKEND: &str = "native-counted-values";
    const FUNCTIONS: &str = "function Yes using values(n: Int[0,3]): Boolean pure { n <= 3 }\n\
        function No using values(n: Int[0,3]): Boolean pure { n = 3 }\n\
        function Unbounded using values(n: Integer): Boolean pure { n = n }\n";
    const LIMITS: AnalyzeReadLimits = AnalyzeReadLimits {
        bytes: 16_777_216,
        items: 8,
        replay_cases: 1000,
    };

    #[derive(Debug)]
    struct CountNative(Arc<AtomicUsize>);

    impl ExternalProvider for CountNative {
        fn settle(
            &self,
            request: &ProviderRequest<'_>,
            cancel: &Cancel,
            _output_admission: &mut fsl_foundation::budget::OutputAdmission,
        ) -> Result<
            Vec<fsl_analyze::provider::ProviderAnswer>,
            fsl_foundation::budget::OutputAdmissionFailure,
        > {
            Ok({
                use fsl_analyze::value_check::check_value_target;
                use fsl_replay::outcome::engine::ValueOutcome;
                self.0.fetch_add(1, Ordering::SeqCst);
                let fixture = fsl_replay_base::test_support::FixtureContext::new()
                    .with_cancel(cancel.clone());
                let mut exec =
                    fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
                request
                    .targets()
                    .iter()
                    .zip(request.items())
                    .map(|(target, item)| {
                        let ProviderTarget::Value(target) = target else {
                            panic!("only native value targets")
                        };
                        let verdict = match check_value_target(
                            target,
                            std::num::NonZeroU64::new(1000).unwrap(),
                            &mut exec,
                        ) {
                            Ok(ValueOutcome::Proved { .. }) => ProviderVerdict::Proved,
                            Ok(ValueOutcome::Refuted(found)) => ProviderVerdict::Refuted {
                                counterexample: found
                                    .assignment()
                                    .iter()
                                    .map(|value| {
                                        value
                                            .checked_copy(exec.bounds(), exec.builder())
                                            .expect("the fixture assignment fits its bounds")
                                    })
                                    .collect(),
                            },
                            // An unbounded item is refused RequiresBound, which
                            // this provider answers as unknown.
                            Ok(_) | Err(fsl_analyze::value_check::ValueRefusal::RequiresBound) => {
                                ProviderVerdict::Unknown
                            }
                            Err(refusal) => panic!("the fixture value check: {refusal:?}"),
                        };
                        fsl_analyze::provider::ProviderAnswer::new(
                            item.index(),
                            item.kind(),
                            verdict,
                        )
                        .expect("the actual routed item index")
                    })
                    .collect()
            })
        }
    }

    fn engine(calls: &Arc<AtomicUsize>) -> Engine {
        engine_with_origin(calls, fsl_route::ProviderOrigin::Linked)
    }

    fn engine_with_origin(calls: &Arc<AtomicUsize>, origin: fsl_route::ProviderOrigin) -> Engine {
        configured_engine(calls, BACKEND, origin, "first", 1000)
    }

    fn configured_engine(
        calls: &Arc<AtomicUsize>,
        id: &str,
        origin: fsl_route::ProviderOrigin,
        option: &str,
        max_cases: u64,
    ) -> Engine {
        let descriptor = fsl_route::descriptor_from_manifest(
            fsl_route::Candidate::new(fsl_foundation::BackendId::new(id)),
            origin,
            match origin {
                fsl_route::ProviderOrigin::Linked => fsl_route::ProviderParty::FirstParty,
                fsl_route::ProviderOrigin::Process => fsl_route::ProviderParty::ThirdParty,
            },
            [
                (Some("value-validity"), Some("bounded")),
                (Some("value-validity"), Some("unbounded")),
            ],
            fsl_route::ManifestMembers {
                domains: Some(&["integer"]),
                fairness_kinds: None,
                evidence_kinds: None,
                memory_models: None,
                reductions: None,
            },
        )
        .expect("real native checker's advertised value domains")
        .with_options([("strategy".to_owned(), option.to_owned())])
        .with_max_cases(std::num::NonZeroU64::new(max_cases).unwrap());
        Engine::external(
            descriptor,
            BackendTool::new("native-value-check", "1").unwrap(),
            Box::new(CountNative(Arc::clone(calls))),
        )
        .expect("linked provider")
    }

    fn paths(mut item: Value) -> (Case, Vec<std::path::PathBuf>) {
        item["kind"] = "value-validity".into();
        let source = format!("{SOURCE}{FUNCTIONS}");
        let input = request(json!([item]));
        let (case, source_path) = counter(source.as_bytes(), &input);
        write_counter_handoff(&case, "persisted-values");
        let mut packaged = input;
        packaged["request"]
            .as_object_mut()
            .unwrap()
            .remove("program");
        packaged["request"]["package"] = json!({"directory":"handoff"});
        let package_path = case.json("analyze-package.json", &packaged);
        (case, vec![source_path, package_path])
    }

    fn assert_supported_facts<A>(
        facts: &command::AnalyzeFacts<fsl_replay_base::proof_result::TerminalStorage<A>>,
        expected: &str,
    ) {
        assert!(!facts.contains_wall_time);
        assert_eq!(facts.records.len(), 1);
        assert_eq!(facts.origins, [Some(fsl_route::ProviderOrigin::Linked)]);
        match expected {
            "proved" => assert!(matches!(
                facts.records[0].value(),
                fsl_replay::TerminalValue::Proved {
                    certification: fsl_replay::Certification::Uncertified,
                    ..
                }
            )),
            "refuted" => assert!(matches!(
                facts.records[0].value(),
                fsl_replay::TerminalValue::Refuted
            )),
            "inconclusive" => assert!(matches!(
                facts.records[0].value(),
                fsl_replay::TerminalValue::Inconclusive(_)
            )),
            "incomplete" => assert!(matches!(
                facts.records[0].value(),
                fsl_replay::TerminalValue::Incomplete(
                    fsl_replay::IncompleteCause::Stopped { stop }
                ) if stop.setting == Some(fsl_replay::ModelCheckLimit::ValueCheckMaxCases.setting())
                    && stop.bound == Some(1)
            )),
            _ => panic!("unexercised terminal form"),
        }
        assert_eq!(facts.category, facts.records[0].value().category());
    }

    fn round_trip(item: Value, expected: &str, counted: bool) {
        let (_case, paths) = paths(item);
        for path in paths {
            let calls = Arc::new(AtomicUsize::new(0));
            let fresh = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                if counted {
                    vec![engine(&calls)]
                } else {
                    vec![]
                },
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let (reader, compute) = execution.into_parts();
                    let (fresh, original_facts) =
                        compute.execute_with_facts().expect("native settlement");
                    assert_supported_facts(&original_facts, expected);
                    assert_eq!(
                        fresh.value.as_value()["items"][0]["record"]["result"],
                        expected
                    );
                    assert!(
                        reader
                            .encode(&fresh, AnalyzeReadLimits { bytes: 1, ..LIMITS })
                            .is_err(),
                        "encoding observes its explicit bound"
                    );
                    let typed = reader
                        .validate_fresh(&fresh, LIMITS)
                        .expect("fresh native facts");
                    assert_eq!(
                        typed.facts().origins,
                        [Some(fsl_route::ProviderOrigin::Linked)]
                    );
                    assert!(!typed.facts().contains_wall_time);
                    let bytes = reader
                        .encode(&fresh, LIMITS)
                        .unwrap_or_else(|error| panic!("{error:?}: {}", fresh.value.as_value()));
                    (fresh, bytes)
                },
            )
            .expect("original intake");
            assert_eq!(calls.load(Ordering::SeqCst), usize::from(counted));
            let hit = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                if counted {
                    vec![engine(&calls)]
                } else {
                    vec![]
                },
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let (reader, compute) = execution.into_parts();
                    let value = reader
                        .read(&fresh.1, LIMITS)
                        .expect("authoritative context-bound read");
                    assert_supported_facts(value.facts(), expected);
                    compute
                        .finish(&reader, value)
                        .expect("original owner finishes typed hit")
                },
            )
            .expect("second original intake");
            assert_eq!(
                calls.load(Ordering::SeqCst),
                usize::from(counted),
                "hit never calls actual provider boundary"
            );
            assert_eq!(hit.value.as_value(), fresh.0.value.as_value());
            assert_eq!(hit.exit_code, fresh.0.exit_code);
            assert_eq!(hit.sources().len(), fresh.0.sources().len());
        }
    }

    struct SelectProvider<'a>(&'a str);

    impl fsl_analyze::analyze::document::Negotiate for SelectProvider<'_> {
        fn negotiate(
            &mut self,
            _item: &fsl_analyze::analyze::ClaimItem,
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
            let fsl_route::CandidateOutcome::Candidates(set) = candidates else {
                panic!("actual candidate set")
            };
            let candidate = set
                .candidates()
                .iter()
                .find(|candidate| candidate.id().as_str() == self.0)
                .expect("selection is actually admitted");
            Ok((
                fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                None,
            ))
        }
    }

    #[test]
    #[trace("FR-620-AC-19", "FR-621-AC-34")]
    fn admitted_analyze_meaning_binds_selected_provider_defaults_origin_and_deadlines() {
        use command::AnalyzeReadError;
        let (case, paths) = paths(json!({"claim":"No"}));
        for path in paths {
            let calls = Arc::new(AtomicUsize::new(0));
            let providers = |origin, option: &str, cap| {
                vec![
                    configured_engine(&calls, BACKEND, origin, option, cap),
                    configured_engine(
                        &calls,
                        "other-native-values",
                        fsl_route::ProviderOrigin::Linked,
                        "first",
                        1000,
                    ),
                ]
            };
            let (original_meaning, original_requests, bytes) = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut SelectProvider(BACKEND),
                providers(fsl_route::ProviderOrigin::Linked, "first", 1000),
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let meaning = execution.canonical_request(LIMITS.bytes).unwrap();
                    let requests = execution.selection().requests().to_vec();
                    let (reader, compute) = execution.into_parts();
                    let bytes = reader.encode(&compute.execute().unwrap(), LIMITS).unwrap();
                    // A registered identity is still the wrong selected producer.
                    let mut wrong: Value = serde_json::from_slice(&bytes).unwrap();
                    wrong["outcome"]["items"][0]["record"]["backend"] =
                        "other-native-values".into();
                    assert!(matches!(
                        reader.read(&serde_json::to_vec(&wrong).unwrap(), LIMITS),
                        Err(AnalyzeReadError::Context("/items/record/backend"))
                    ));
                    // Tool metadata is shape-checked, not semantic identity.
                    let mut metadata: Value = serde_json::from_slice(&bytes).unwrap();
                    metadata["outcome"]["registry"][0]["tool"]["version"] = "new-version".into();
                    assert!(reader
                        .read(&serde_json::to_vec(&metadata).unwrap(), LIMITS)
                        .is_ok());
                    (meaning, requests, bytes)
                },
            )
            .unwrap();
            assert_eq!(calls.load(Ordering::SeqCst), 1);
            for variant in 0..12 {
                let mut options = ProviderOptions::default();
                if variant >= 5 {
                    let limits = &mut options.provider_limits;
                    let field = match variant {
                        5 => &mut limits.deadline_ms,
                        6 => &mut limits.max_frame_bytes,
                        7 => &mut limits.max_total_bytes,
                        8 => &mut limits.grace_ms,
                        9 => &mut limits.max_stderr_bytes,
                        10 => &mut limits.max_memory_bytes,
                        _ => &mut limits.max_cpu_ms,
                    };
                    *field += 1;
                }
                let changed_path = if variant == 4 {
                    let mut input: Value =
                        serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
                    input["request"]["deadline_ms"] = 600_000.into();
                    case.json("changed-deadline.json", &input)
                } else {
                    path.clone()
                };
                command::with_analyze_execution(
                    &changed_path,
                    RunLimits::default(),
                    &CommandLimits::analyze(),
                    &mut SelectProvider(if variant == 0 {
                        "other-native-values"
                    } else {
                        BACKEND
                    }),
                    providers(
                        if variant == 1 {
                            fsl_route::ProviderOrigin::Process
                        } else {
                            fsl_route::ProviderOrigin::Linked
                        },
                        if variant == 2 { "second" } else { "first" },
                        if variant == 3 { 999 } else { 1000 },
                    ),
                    &options,
                    &Cancel::new(),
                    |execution| {
                        if variant == 0 {
                            assert_eq!(
                                execution.selection().requests(),
                                original_requests,
                                "selection changes while candidate echo remains unchanged"
                            );
                        }
                        assert_ne!(
                            execution.canonical_request(LIMITS.bytes).unwrap(),
                            original_meaning,
                            "effective context variant {variant}"
                        );
                        let (reader, _compute) = execution.into_parts();
                        assert!(
                            matches!(
                                reader.read(&bytes, LIMITS),
                                Err(AnalyzeReadError::Context(_))
                            ),
                            "old context must refuse variant {variant}"
                        );
                    },
                )
                .unwrap();
                assert_eq!(
                    calls.load(Ordering::SeqCst),
                    1,
                    "lookup refusal never calls a provider"
                );
            }
        }
    }

    #[test]
    #[trace(
        "FR-620-AC-18",
        "FR-620-AC-19",
        "FR-621-AC-33",
        "FR-621-AC-34",
        "FR-621-AC-36"
    )]
    fn admitted_analyze_persisted_success_source_and_package_hit_without_provider() {
        round_trip(json!({"claim":"Yes","backend":BACKEND}), "proved", true);
        round_trip(json!({"claim":"Yes"}), "proved", false);
    }

    #[test]
    #[trace("FR-621-AC-50")]
    fn persisted_process_result_refuses_a_claimed_alternate_tool() {
        let (_case, paths) = paths(json!({"claim":"Yes","backend":BACKEND}));
        for path in paths {
            let calls = Arc::new(AtomicUsize::new(0));
            command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine_with_origin(
                    &calls,
                    fsl_route::ProviderOrigin::Process,
                )],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let (reader, compute) = execution.into_parts();
                    let result = compute.execute().unwrap();
                    let bytes = reader.encode(&result, LIMITS).unwrap();
                    assert!(reader.read(&bytes, LIMITS).is_ok());
                    let mut forged: Value = serde_json::from_slice(&bytes).unwrap();
                    forged["outcome"]["items"][0]["accounting"]["cross_check_tool"] =
                        json!({"name": "z3", "version": "4.16.0"});
                    assert!(matches!(
                        reader.read(&serde_json::to_vec(&forged).unwrap(), LIMITS),
                        Err(command::AnalyzeReadError::Unsupported(
                            "/items/accounting/cross_check_tool"
                        ))
                    ));
                },
            )
            .unwrap();
            assert_eq!(calls.load(Ordering::SeqCst), 1);
        }
    }

    #[derive(Debug)]
    struct StoppedRefinement;

    impl ExternalProvider for StoppedRefinement {
        fn settle(
            &self,
            request: &ProviderRequest<'_>,
            _: &Cancel,
            _: &mut fsl_foundation::budget::OutputAdmission,
        ) -> Result<
            Vec<fsl_analyze::provider::ProviderAnswer>,
            fsl_foundation::budget::OutputAdmissionFailure,
        > {
            use fsl_analyze::provider::RefinementSmtFailure;
            use fsl_replay::{CrossCheck, CrossCheckRun, CrossCheckVerdict, SolverStatus};

            assert!(matches!(request.targets(), [ProviderTarget::Refinement(_)]));
            let index = request.items()[0].index();
            let mut answer = request
                .refinement_smt_failure(
                    index,
                    RefinementSmtFailure::Solver {
                        role: None,
                        status: SolverStatus::StoppedAtWallClockLimit,
                        cross_check: CrossCheckRun::Ran(CrossCheck {
                            tool: "z3".into(),
                            verdict: CrossCheckVerdict::Inconclusive,
                        }),
                    },
                )
                .unwrap();
            request
                .attach_smt_cross_check_tool(
                    index,
                    &mut answer,
                    BackendTool::new("z3", "4.16.0").unwrap(),
                )
                .unwrap();
            Ok(vec![answer])
        }
    }

    #[test]
    #[trace("FR-621-AC-50")]
    fn stopped_selected_refinement_retains_fresh_alternate_accounting() {
        use filament_checked::model::capability::Capability;
        use fsl_foundation::{bound::DomainKind, BackendId};
        use fsl_route::{
            BackendDescriptor, Candidate, Mode, ObligationForm, ProviderOrigin, ProviderParty,
        };

        const ABSTRACT: &str = "test/counter-spec";
        let source = SOURCE.replacen(
            "model Queue = \"test/counter\";",
            "model Queue = \"test/counter\";\nmodel Spec = \"test/counter-spec\";",
            1,
        ) + "
        pre SpecSpaceAvailable using values on Spec::Counter::inc { self.value < 2 }
        post SpecAppendOne using values on Spec::Counter::inc { self.value - pre(self.value) = 1 }
        refinement Same using paths abstract Spec concrete Queue {
            population Spec::counters from Queue::counters;
            object Spec::Counter from Queue::Counter { value = self.value; }
            step Queue::Counter::inc -> Spec::Counter::inc(self);
        }";
        let mut input = request(json!([{
            "claim": "Same", "kind": "refinement", "backend": BACKEND,
            "temporal": {"item_kind": "refinement", "abstract_subject": {
                "identity": ABSTRACT, "initial_states": [
                    {"authority": "contracts", "identity": "abstract-start"}
                ]
            }}
        }]));
        let concrete = json!([{"authority": "contracts", "identity": "queue-start"}]);
        input["request"]["subject"] =
            json!({"initial_states": concrete, "universes": concrete, "proof_bounds": []});
        input["request"]["models"]
            .as_array_mut()
            .unwrap()
            .push(json!({
                "format": "semantic-ir/2.0.0",
                "source": {"file": "spec.json", "authority": "contracts", "identity": "counter-spec",
                           "document": "CounterSpec", "formal_revision": 1}
            }));
        input["request"]["documents"]
            .as_array_mut()
            .unwrap()
            .push(json!({"file":"abstract-start.json"}));
        let (case, path) = counter(source.as_bytes(), &input);
        let abstract_model = std::str::from_utf8(MODEL)
            .unwrap()
            .replace("test/counter", ABSTRACT);
        case.write("spec.json", abstract_model.as_bytes());
        let abstract_start = start()
            .to_string()
            .replace("test/counter", ABSTRACT)
            .replace("queue-start", "abstract-start");
        case.write("abstract-start.json", abstract_start.as_bytes());
        let descriptor = BackendDescriptor::new(
            Candidate::new(BackendId::new(BACKEND)),
            ProviderOrigin::Linked,
            ProviderParty::FirstParty,
            [(Capability::TemporalSatisfaction, Mode::Unbounded)],
            Some([DomainKind::Population].into_iter().collect()),
            None,
        )
        .unwrap()
        .with_obligation_forms([ObligationForm::Induction]);
        let engine = Engine::external(
            descriptor,
            BackendTool::new(BACKEND, "1").unwrap(),
            Box::new(StoppedRefinement),
        )
        .unwrap();
        command::with_analyze_execution(
            &path,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            vec![engine],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let (live, facts) = compute.execute_with_facts().unwrap();
                assert!(matches!(
                    facts.records[0].value(),
                    fsl_replay::TerminalValue::Incomplete(fsl_replay::IncompleteCause::TimedOut)
                ));
                let item = &live.value.as_value()["items"][0];
                assert_eq!(
                    item["axes"],
                    json!({"activation":"active","execution":"failed",
                           "truth":null,"settlement":"unsettled"})
                );
                assert!(item.get("notes").is_none(), "{item}");
                let bytes = live.value.to_bytes().unwrap();
                let document = fsl_replay::read_outcome_document(&bytes).unwrap();
                let tool = document.accounting(0).unwrap().cross_check_tool().unwrap();
                assert_eq!((tool.name(), tool.version()), ("z3", "4.16.0"));
                assert!(matches!(
                    reader.encode(&live, LIMITS),
                    Err(command::AnalyzeReadError::Unsupported("/items/evidence"))
                ));
            },
        )
        .unwrap();
    }

    #[test]
    #[trace("FR-621-AC-33", "FR-621-AC-34", "FR-621-AC-36")]
    fn admitted_analyze_persisted_refutation_replays_source_and_package_without_provider() {
        round_trip(json!({"claim":"No","backend":BACKEND}), "refuted", true);
    }

    #[derive(Debug)]
    struct RefuteUniversal(Arc<AtomicUsize>);

    impl ExternalProvider for RefuteUniversal {
        fn settle(
            &self,
            request: &ProviderRequest<'_>,
            _cancel: &Cancel,
            _output: &mut fsl_foundation::budget::OutputAdmission,
        ) -> Result<
            Vec<fsl_analyze::provider::ProviderAnswer>,
            fsl_foundation::budget::OutputAdmissionFailure,
        > {
            self.0.fetch_add(1, Ordering::SeqCst);
            let [ProviderTarget::Value(target)] = request.targets() else {
                panic!("the checked universal target")
            };
            let declared = target.parameters()[0].integer_set().unwrap();
            let exec = request.exec();
            let singleton = filament_exact::form_collection(
                declared,
                vec![filament_exact::Value::Integer(
                    filament_exact::Integer::zero(),
                )],
                exec.bounds(),
                exec.builder(),
            );
            let filament_exact::Outcome::Completed(singleton) = singleton else {
                panic!("the checked type admits the witness");
            };
            let item = &request.items()[0];
            let mut answer = fsl_analyze::provider::ProviderAnswer::new(
                item.index(),
                item.kind(),
                ProviderVerdict::Refuted {
                    counterexample: vec![singleton],
                },
            )
            .unwrap();
            request
                .attach_smt_cross_check_tool(
                    item.index(),
                    &mut answer,
                    BackendTool::new("z3", "4.16.0").unwrap(),
                )
                .unwrap();
            Ok(vec![answer])
        }
    }

    #[test]
    #[trace("FR-1065-AC-11", "FR-621-AC-34", "FR-621-AC-50")]
    fn persisted_integer_set_universal_refutation_replays_without_provider() {
        use filament_checked::model::capability::Capability;
        use fsl_foundation::bound::DomainKind;
        use fsl_route::{BackendDescriptor, Mode, ObligationForm, ProviderOrigin, ProviderParty};

        let source = format!(
            "{SOURCE}\nfunction SetRule using values(s: Set<Integer>): Boolean pure \
                              {{ forall(x in s: x > 0) }}\n"
        );
        let selection =
            request(json!([{"claim":"SetRule","kind":"value-validity","backend":BACKEND}]));
        let (_case, path) = counter(source.as_bytes(), &selection);
        let calls = Arc::new(AtomicUsize::new(0));
        let engine = || {
            let descriptor = BackendDescriptor::new(
                fsl_route::Candidate::new(fsl_foundation::BackendId::new(BACKEND)),
                ProviderOrigin::Linked,
                ProviderParty::FirstParty,
                [(Capability::ValueValidity, Mode::Unbounded)],
                Some(
                    [DomainKind::Collection, DomainKind::Integer]
                        .into_iter()
                        .collect(),
                ),
                None,
            )
            .unwrap()
            .with_obligation_forms([ObligationForm::Quantification]);
            Engine::external(
                descriptor,
                BackendTool::new("fixture", "1").unwrap(),
                Box::new(RefuteUniversal(Arc::clone(&calls))),
            )
            .unwrap()
        };
        let bytes = command::with_analyze_execution(
            &path,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            vec![engine()],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let result = compute.execute().unwrap();
                assert_eq!(
                    result.value.as_value()["items"][0]["record"]["result"],
                    "refuted"
                );
                reader
                    .encode(&result, LIMITS)
                    .expect("persist the checked singleton")
            },
        )
        .unwrap();
        command::with_analyze_execution(
            &path,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            vec![engine()],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let replayed = reader.read(&bytes, LIMITS).unwrap();
                let accounting = replayed.document().accounting(0).unwrap();
                let tool = accounting.cross_check_tool().unwrap();
                assert_eq!((tool.name(), tool.version()), ("z3", "4.16.0"));
                assert_supported_facts(replayed.facts(), "refuted");
                compute.finish(&reader, replayed).unwrap();
                let original: Value = serde_json::from_slice(&bytes).unwrap();
                let mut older = original.clone();
                older["outcome"]["items"][0]["accounting"]
                    .as_object_mut()
                    .unwrap()
                    .remove("cross_check_tool");
                let older = reader
                    .read(&serde_json::to_vec(&older).unwrap(), LIMITS)
                    .expect("older value records still replay");
                assert_supported_facts(older.facts(), "refuted");
                assert!(older
                    .document()
                    .accounting(0)
                    .unwrap()
                    .cross_check_tool()
                    .is_none());
                for (pointer, replacement) in [
                    ("/request/claim/occurrence/ordinal", json!(1)),
                    ("/counterexample/values/0/value/elements", json!([])),
                    (
                        "/counterexample/values/0/value/elements/0/value",
                        json!("1"),
                    ),
                ] {
                    let mut changed = original.clone();
                    let item = &mut changed["outcome"]["items"][0];
                    *item.pointer_mut(pointer).unwrap() = replacement;
                    let bytes = serde_json::to_vec(&changed).unwrap();
                    assert!(reader.read(&bytes, LIMITS).is_err(), "{pointer}");
                }
            },
        )
        .unwrap();
        assert_eq!(calls.load(Ordering::SeqCst), 1);
    }

    #[test]
    #[trace("FR-621-AC-33", "FR-621-AC-34", "FR-621-AC-36")]
    fn admitted_analyze_persisted_inconclusive_source_and_package_without_provider() {
        round_trip(
            json!({"claim":"Unbounded","backend":BACKEND}),
            "inconclusive",
            true,
        );
    }

    #[test]
    #[trace("FR-621-AC-33", "FR-621-AC-34", "FR-621-AC-36")]
    fn admitted_analyze_persisted_deterministic_budget_source_and_package() {
        round_trip(
            json!({"claim":"Yes","check":{"limits":{"max_cases":1}}}),
            "incomplete",
            false,
        );
    }
    #[test]
    #[trace("FR-621-AC-34", "FR-621-AC-35", "FR-621-AC-36")]
    fn admitted_analyze_persisted_refuses_malformed_context_evidence_and_quotas() {
        use command::AnalyzeReadError;
        let (case, paths) = paths(json!({"claim":"No","backend":BACKEND}));
        for path in paths {
            let calls = Arc::new(AtomicUsize::new(0));
            let bytes = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let (reader, compute) = execution.into_parts();
                    reader
                        .encode(&compute.execute().expect("real refutation"), LIMITS)
                        .expect("supported native value evidence")
                },
            )
            .expect("admit");
            command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let (reader, _compute) = execution.into_parts();
                    let unsupported = json!({"result":"failed", "settled_by":"result", "backend":BACKEND,
                        "cause":{"kind":"tool-failure","defect":"crash"}});
                    let fixture = fsl_replay_base::test_support::FixtureContext::new();
                    assert!(matches!(fsl_replay::planner::read_analyze_record(&unsupported, 0, "value-validity",
                        fsl_replay::planner::ProviderParty::FirstParty, false, &fixture.exec()),
                        Ok(Err(fsl_replay::planner::ResultEntryRefusal { cause: fsl_replay::planner::EntryCause::UnsupportedFeature { .. }, .. }))),
                        "the analyze adapter must not coarsen an unsupported terminal family");

                    assert!(matches!(
                        reader
                            .read(&bytes, AnalyzeReadLimits { bytes: 1, ..LIMITS })
                            .err(),
                        Some(AnalyzeReadError::Limit {
                            resource: "bytes",
                            ..
                        })
                    ));
                    assert!(matches!(
                        reader
                            .read(&bytes, AnalyzeReadLimits { items: 0, ..LIMITS })
                            .err(),
                        Some(AnalyzeReadError::Limit {
                            resource: "items",
                            ..
                        })
                    ));
                    assert!(matches!(
                        reader
                            .read(
                                &bytes,
                                AnalyzeReadLimits {
                                    replay_cases: 0,
                                    ..LIMITS
                                }
                            )
                            .err(),
                        Some(AnalyzeReadError::ReplayLimit)
                    ));
                    let original: Value = serde_json::from_slice(&bytes).unwrap();
                    type Mutation = Box<dyn Fn(&mut Value)>;
                    let mutations: Vec<Mutation> = vec![
                        Box::new(|value| value["surprise"] = true.into()),
                        Box::new(|value| value["outcome"]["items"][0]["surprise"] = true.into()),
                        Box::new(|value| { value["outcome"]["registry"][0].as_object_mut().unwrap().remove("tool"); }),
                        Box::new(|value| value["outcome"]["registry"][0]["tool"] = 42.into()),
                        Box::new(|value| value["outcome"]["registry"][0]["surprise"] = true.into()),
                        Box::new(|value| value["outcome"]["registry"][0]["tool"]["surprise"] = true.into()),
                        Box::new(|value| { value["outcome"]["registry"][0]["tool"].as_object_mut().unwrap().remove("version"); }),
                        Box::new(|value| value["outcome"]["registry"][0]["tool"]["name"] = 42.into()),
                        Box::new(|value| value["outcome"]["registry"][0]["tool"]["version"] = "".into()),
                        Box::new(|value| {
                            value["outcome"]["items"][0]
                                .as_object_mut()
                                .unwrap()
                                .remove("counterexample");
                        }),
                        Box::new(|value| {
                            value["outcome"]["items"][0]["record"]["result"] = 42.into()
                        }),
                        Box::new(|value| {
                            value["outcome"]["items"][0]["record"]["surprise"] = true.into()
                        }),
                        Box::new(|value| {
                            value["outcome"]["items"][0]["record"]["backend"] =
                                "unregistered".into()
                        }),
                        Box::new(|value| value["outcome"]["items"][0]["request_index"] = 1.into()),
                        Box::new(|value| {
                            value["outcome"]["items"][0]["category"] = "success".into()
                        }),
                        Box::new(|value| {
                            value["outcome"]["items"][0]["replay"]["reproduced"] = false.into()
                        }),
                        Box::new(|value| {
                            value["outcome"]["items"][0]["counterexample"]["surprise"] = true.into()
                        }),
                        Box::new(|value| value["outcome"]["aggregate"]["gaps"] = json!([])),
                        Box::new(|value| value["outcome"]["items"] = json!([])),
                    ];
                    for (index, mutate) in mutations.into_iter().enumerate() {
                        let mut changed = original.clone();
                        mutate(&mut changed);
                        let encoded = serde_json::to_vec(&changed).unwrap();
                        assert!(
                            reader.read(&encoded, LIMITS).is_err(),
                            "mutation {index} admitted"
                        );
                    }
                    let mut malformed = original;
                    malformed["outcome"]["items"][0]["record"]["surprise"] = true.into();
                    assert!(
                        matches!(
                            reader
                                .read(&serde_json::to_vec(&malformed).unwrap(), LIMITS)
                                .err(),
                            Some(AnalyzeReadError::Record(_))
                        ),
                        "native typed record source retained"
                    );
                    assert!(matches!(
                        reader.read(b"{", LIMITS).err(),
                        Some(AnalyzeReadError::Json(_))
                    ));
                },
            )
            .expect("admit read controls");
            assert_eq!(
                calls.load(Ordering::SeqCst),
                1,
                "all adverse reads avoid providers"
            );
            let mut changed: Value =
                serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
            changed["request"]["items"][0]["claim"] = "Yes".into();
            let changed_path = case.json("changed.json", &changed);
            command::with_analyze_execution(
                &changed_path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let (reader, _compute) = execution.into_parts();
                    assert!(
                        reader.read(&bytes, LIMITS).is_err(),
                        "another actual request cannot admit the old result"
                    );
                },
            )
            .expect("changed request admits normally");
            assert_eq!(calls.load(Ordering::SeqCst), 1);
        }
    }

    #[test]
    #[trace("FR-620-AC-21", "FR-621-AC-35", "FR-621-AC-36")]
    fn admitted_analyze_stop_after_lookup_keeps_original_cancel_settlement() {
        use command::AnalyzeReadError;
        let (_case, paths) = paths(json!({"claim":"Yes","backend":BACKEND}));
        for path in paths {
            let calls = Arc::new(AtomicUsize::new(0));
            let bytes = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let (reader, compute) = execution.into_parts();
                    reader
                        .encode(&compute.execute().expect("native success"), LIMITS)
                        .expect("native persistence")
                },
            )
            .expect("first admission");
            let cancel = Cancel::new();
            let cancelled = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &cancel,
                |execution| {
                    let (reader, compute) = execution.into_parts();
                    let value = reader
                        .read(&bytes, LIMITS)
                        .expect("lookup before cancellation");
                    cancel.cancel(filament_exact::CancelCause::Requested);
                    assert!(matches!(
                        reader.read(&bytes, LIMITS).err(),
                        Some(AnalyzeReadError::Cancelled(_))
                    ));
                    compute.finish(&reader, value)
                },
            )
            .expect("admission before stop")
            .expect("original stop settlement");
            assert_eq!(
                cancelled.value.as_value()["items"][0]["record"]["result"],
                "incomplete"
            );
            assert_eq!(
                calls.load(Ordering::SeqCst),
                1,
                "cancelled hit never invokes provider"
            );
        }
    }

    #[test]
    #[trace("FR-621-AC-33", "FR-621-AC-35")]
    fn admitted_analyze_unsupported_certificate_summary_preserves_fresh_result() {
        let (_case, path) = counter(
            SOURCE.as_bytes(),
            &request(json!([{"claim":"WithinCapacity"}])),
        );
        command::with_analyze_execution(
            &path,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            vec![],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let fresh = compute.execute().expect("ordinary certified result");
                let original = fresh.value.as_value();
                assert!(matches!(
                    reader.encode(&fresh, LIMITS),
                    Err(command::AnalyzeReadError::Unsupported(_))
                ));
                assert_eq!(fresh.value.as_value(), original);
                assert_eq!(fresh.exit_code, 0);
            },
        )
        .expect("ordinary source admission");
    }

    #[test]
    #[trace("FR-620-AC-18", "FR-620-AC-19")]
    fn admitted_analyze_keeps_mixed_order_and_empty_requests_on_both_routes() {
        let (_case, paths) = paths(json!({"claim":"Yes","backend":BACKEND}));
        for path in paths {
            let calls = Arc::new(AtomicUsize::new(0));
            let mut input: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
            input["request"]["items"] = json!([{"claim":"Yes","kind":"value-validity","backend":BACKEND},{"claim":"NeverFull"}]);
            std::fs::write(&path, serde_json::to_vec(&input).unwrap()).unwrap();
            let mixed = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    assert_eq!(
                        execution
                            .selection()
                            .providers()
                            .map(|provider| provider.id().as_str())
                            .collect::<Vec<_>>(),
                        [BACKEND, "en-1"]
                    );
                    execution.execute().expect("mixed native settlement")
                },
            )
            .expect("mixed source/package admission");
            assert_eq!(results(mixed.value.as_value()), ["proved", "refuted"]);
            assert_eq!(calls.load(Ordering::SeqCst), 1);
            input["request"]["items"] = json!([]);
            std::fs::write(&path, serde_json::to_vec(&input).unwrap()).unwrap();
            let empty = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    assert!(execution.selection().requests().is_empty());
                    execution.execute().expect("empty native settlement")
                },
            )
            .expect("empty source/package admission");
            assert!(empty.value.as_value()["items"]
                .as_array()
                .unwrap()
                .is_empty());
            assert_eq!(empty.exit_code, 0);
            assert_eq!(
                calls.load(Ordering::SeqCst),
                1,
                "empty execution never calls provider"
            );
        }
    }
    #[test]
    #[trace("FR-620-AC-20")]
    fn admitted_analyze_caller_fault_remains_typed_before_and_after_actual_provider() {
        let (_case, paths) = paths(json!({"claim":"Yes","backend":BACKEND}));
        for path in paths {
            let calls = Arc::new(AtomicUsize::new(0));
            let before = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |_execution| {
                    Err::<(), _>(std::io::Error::from(std::io::ErrorKind::PermissionDenied))
                },
            )
            .expect("original admission")
            .expect_err("typed caller fault");
            assert_eq!(before.kind(), std::io::ErrorKind::PermissionDenied);
            assert_eq!(calls.load(Ordering::SeqCst), 0);
            let after = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let fresh = execution.execute().expect("real provider settlement");
                    assert_eq!(
                        fresh.value.as_value()["items"][0]["record"]["result"],
                        "proved"
                    );
                    Err::<(), _>(std::io::Error::from(std::io::ErrorKind::StorageFull))
                },
            )
            .expect("original admission")
            .expect_err("typed record fault");
            assert_eq!(after.kind(), std::io::ErrorKind::StorageFull);
            assert_eq!(
                calls.load(Ordering::SeqCst),
                1,
                "caller recording fault never retries the provider"
            );
        }
    }
    #[test]
    #[trace("FR-621-AC-34")]
    fn admitted_analyze_persisted_indices_bind_original_item_order() {
        let (_case, paths) = paths(json!({"claim":"Yes","backend":BACKEND}));
        for path in paths {
            let mut input: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
            input["request"]["items"] = json!([
                {"claim":"Yes","kind":"value-validity","backend":BACKEND},
                {"claim":"No","kind":"value-validity","backend":BACKEND}]);
            std::fs::write(&path, serde_json::to_vec(&input).unwrap()).unwrap();
            let calls = Arc::new(AtomicUsize::new(0));
            let bytes = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let (reader, compute) = execution.into_parts();
                    reader
                        .encode(
                            &compute
                                .execute()
                                .expect("two actual native value settlements"),
                            LIMITS,
                        )
                        .expect("supported results")
                },
            )
            .expect("source/package admission");
            assert_eq!(
                calls.load(Ordering::SeqCst),
                1,
                "the actual linked provider batches both native targets"
            );
            command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let (reader, _compute) = execution.into_parts();
                    assert_eq!(
                        reader
                            .read(&bytes, LIMITS)
                            .expect("original order")
                            .facts()
                            .records
                            .len(),
                        2
                    );
                    let original: Value = serde_json::from_slice(&bytes).unwrap();
                    let mut duplicate = original.clone();
                    duplicate["outcome"]["items"][1]["request_index"] = 0.into();
                    assert!(reader
                        .read(&serde_json::to_vec(&duplicate).unwrap(), LIMITS)
                        .is_err());
                    let mut reordered = original.clone();
                    reordered["outcome"]["items"]
                        .as_array_mut()
                        .unwrap()
                        .swap(0, 1);
                    assert!(reader
                        .read(&serde_json::to_vec(&reordered).unwrap(), LIMITS)
                        .is_err());
                    let mut missing = original;
                    missing["outcome"]["items"][0]
                        .as_object_mut()
                        .unwrap()
                        .remove("request_index");
                    assert!(reader
                        .read(&serde_json::to_vec(&missing).unwrap(), LIMITS)
                        .is_err());
                },
            )
            .expect("same admitted context");
            assert_eq!(
                calls.load(Ordering::SeqCst),
                1,
                "index refusals never execute provider work"
            );
        }
    }
    #[test]
    #[trace("FR-620-AC-18", "FR-620-AC-19")]
    fn admitted_analyze_process_origin_is_preserved_beside_builtin_items() {
        let (_case, paths) = paths(json!({"claim":"Yes","backend":BACKEND}));
        for path in paths {
            let mut input: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
            input["request"]["items"] = json!([
                {"claim":"Yes","kind":"value-validity","backend":BACKEND},
                {"claim":"WithinCapacity"}]);
            std::fs::write(&path, serde_json::to_vec(&input).unwrap()).unwrap();
            let calls = Arc::new(AtomicUsize::new(0));
            let result = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine_with_origin(
                    &calls,
                    fsl_route::ProviderOrigin::Process,
                )],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    assert_eq!(
                        execution
                            .selection()
                            .providers()
                            .map(|provider| provider.origin())
                            .collect::<Vec<_>>(),
                        [
                            fsl_route::ProviderOrigin::Process,
                            fsl_route::ProviderOrigin::Linked
                        ]
                    );
                    execution
                        .execute()
                        .expect("original mixed provider settlement")
                },
            )
            .expect("source/package admission");
            assert_eq!(results(result.value.as_value()), ["proved", "proved"]);
            assert_eq!(
                result.value.as_value()["items"][0]["record"]["certification"],
                "trusted"
            );
            assert_eq!(calls.load(Ordering::SeqCst), 1);
        }
    }
    #[test]
    #[trace("FR-620-AC-19", "FR-621-AC-35", "FSpec-FR-520-AC-18")]
    fn persisted_meaning_refuses_changed_selected_snapshot_on_source_and_package() {
        let (case, paths) = paths(json!({"claim":"No","backend":BACKEND}));
        for path in paths {
            case.json("start.json", &start());
            let mut request: Value =
                serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
            request["request"]["subject"] = json!({
                "initial_states":[{"authority":"contracts","identity":"queue-start"}],
                "universes":[{"authority":"contracts","identity":"queue-start"}],
                "proof_bounds":[],
            });
            std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
            let calls = Arc::new(AtomicUsize::new(0));
            let bytes = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let (reader, compute) = execution.into_parts();
                    let bytes = reader
                        .encode(&compute.execute().expect("real original result"), LIMITS)
                        .expect("original content is persistable");
                    reader.read(&bytes, LIMITS).expect("same actual owner reads valid accounting");
                    let original: Value = serde_json::from_slice(&bytes).unwrap();
                    assert!(original["outcome"]["items"][0]["record"].get("accounting").is_none());
                    assert!(original["outcome"]["items"][0]["record"].get("record").is_none());
                    for (member, value) in [
                        ("request_index", json!(42)), ("surprise", json!(true)),
                        ("settled_by", json!("disposition")),
                        ("constraint", json!({"ordinal":0,"package":"contracts/queue","path":[{"node":9007199254740991_u64}]})),
                    ] {
                        let mut changed = original.clone();
                        changed["outcome"]["items"][0]["accounting"][member] = value;
                        assert!(reader.read(&serde_json::to_vec(&changed).unwrap(), LIMITS).is_err(),
                            "invalid canonical accounting {member} is refused before provider execution");
                    }
                    for (member, value) in [
                        ("surprise", json!(true)),
                        ("accounting", original["outcome"]["items"][0]["accounting"].clone()),
                        ("record", json!({"settled_by":"result"})),
                    ] {
                        let mut changed = original.clone();
                        changed["outcome"]["items"][0]["record"][member] = value;
                        assert!(matches!(reader.read(&serde_json::to_vec(&changed).unwrap(), LIMITS),
                            Err(command::AnalyzeReadError::Record(refusal)) if refusal.pointer == format!("/{member}")),
                            "the canonical terminal reader rejects an extra {member} without normalization");
                    }
                    bytes
                },
            )
            .expect("original source/package admission");
            assert_eq!(calls.load(Ordering::SeqCst), 1);
            let mut changed = start();
            changed["populations"][0]["objects"][0]["fields"]["value"]["integer"] = json!("1");
            case.json("start.json", &changed);
            command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &Cancel::new(),
                |execution| {
                    let (reader, compute) = execution.into_parts();
                    assert!(matches!(
                        reader.read(&bytes, LIMITS),
                        Err(command::AnalyzeReadError::Context("/meaning"))
                    ));
                    assert_eq!(
                        calls.load(Ordering::SeqCst),
                        1,
                        "context refusal executes no engine"
                    );
                    let fresh = compute
                        .execute()
                        .expect("changed valid snapshot executes normally");
                    let own = reader
                        .encode(&fresh, LIMITS)
                        .expect("new original content is persistable");
                    reader
                        .read(&own, LIMITS)
                        .expect("new owner accepts its own result");
                },
            )
            .expect("changed valid content is admitted under the same logical snapshot identity");
            assert_eq!(calls.load(Ordering::SeqCst), 2);
        }
    }

    #[test]
    #[trace("FR-620-AC-19", "FR-620-AC-20", "FR-621-AC-34")]
    fn admitted_analyze_typed_hit_retains_the_new_source_path_for_identical_content() {
        let (case, paths) = paths(json!({"claim":"No","backend":BACKEND}));
        let path = &paths[0];
        let calls = Arc::new(AtomicUsize::new(0));
        let (fresh, bytes) = command::with_analyze_execution(
            path,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            vec![engine(&calls)],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let fresh = compute.execute().expect("real refutation");
                let bytes = reader.encode(&fresh, LIMITS).expect("native persistence");
                (fresh, bytes)
            },
        )
        .expect("original source admission");
        case.write("copied.fsl", format!("{SOURCE}{FUNCTIONS}").as_bytes());
        let mut copied: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        copied["request"]["program"]["source"]["file"] = "copied.fsl".into();
        let copied_path = case.json("copied-request.json", &copied);
        let hit = command::with_analyze_execution(
            &copied_path,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            vec![engine(&calls)],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let value = reader
                    .read(&bytes, LIMITS)
                    .expect("same logical identity and content at another physical path");
                compute
                    .finish(&reader, value)
                    .expect("new source owner finishes hit")
            },
        )
        .expect("copied source admission");
        assert_eq!(hit.value.as_value(), fresh.value.as_value());
        assert_eq!(hit.exit_code, fresh.exit_code);
        assert!(
            hit.sources()
                .as_slice()
                .iter()
                .any(|source| source.path().ends_with("copied.fsl")),
            "the new invocation's sources remain authoritative"
        );
        assert_eq!(
            calls.load(Ordering::SeqCst),
            1,
            "a relocated hit executes no provider"
        );
    }
    #[test]
    #[trace("FR-620-AC-21", "FR-621-AC-35", "FR-621-AC-36")]
    fn an_analyze_deadline_at_boundary_entry_preempts_the_read_refusal_and_execution() {
        let (_case, paths) = paths(json!({"claim":"Yes","backend":BACKEND}));
        for path in paths {
            let cancel = Cancel::new();
            let calls = Arc::new(AtomicUsize::new(0));
            let stopped = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut crate::negotiation::Fr290,
                vec![engine(&calls)],
                &ProviderOptions::default(),
                &cancel,
                |execution| {
                    cancel.cancel(filament_exact::CancelCause::Deadline);
                    let (reader, compute) = execution.into_parts();
                    assert!(
                        matches!(
                            reader.read(b"{", LIMITS).err(),
                            Some(command::AnalyzeReadError::Cancelled(
                                filament_exact::CancelCause::Deadline
                            ))
                        ),
                        "the pre-cancelled deadline outranks the malformed stored value"
                    );
                    let (result, facts) = compute
                        .execute_with_facts()
                        .expect("original stopped settlement");
                    assert_eq!(
                        facts.category,
                        filament_semantic_value::catalog::Category::Incomplete
                    );
                    assert!(matches!(
                        facts.records[0].value(),
                        fsl_replay::TerminalValue::Incomplete(
                            fsl_replay::IncompleteCause::Stopped { stop }
                        ) if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
                    ));
                    result
                },
            )
            .expect("admitted before the deadline");
            assert_eq!(
                stopped.value.as_value()["items"][0]["record"]["result"],
                "incomplete"
            );
            assert_eq!(
                stopped.value.as_value()["items"][0]["record"]["cause"]["source"],
                "deadline"
            );
            assert_eq!(calls.load(Ordering::SeqCst), 0);
        }
    }
    #[test]
    #[trace("FR-620-AC-18", "FR-621-AC-36")]
    fn admitted_analyze_fresh_facts_survive_unsupported_persistence_and_absent_producers() {
        let (case, path) = counter(
            SOURCE.as_bytes(),
            &request(json!([{"claim":"WithinCapacity"}])),
        );
        command::with_analyze_execution(
            &path,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            vec![],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let (fresh, facts) = compute
                    .execute_with_facts()
                    .expect("original certified proof");
                assert_eq!(
                    facts.category,
                    filament_semantic_value::catalog::Category::Success
                );
                assert_eq!(facts.origins, [Some(fsl_route::ProviderOrigin::Linked)]);
                assert_eq!(facts.records[0].request_index().get(), 0);
                assert!(matches!(
                    facts.records[0].value(),
                    fsl_replay::TerminalValue::Proved {
                        certification: fsl_replay::Certification::Certified,
                        ..
                    }
                ));
                assert!(matches!(
                    reader.encode(&fresh, LIMITS),
                    Err(command::AnalyzeReadError::Unsupported(_))
                ));
                assert_eq!(fresh.exit_code, 0);
                assert_eq!(
                    fresh.value.as_value()["items"][0]["record"]["certification"],
                    "certified"
                );
            },
        )
        .expect("real source admission");
        let mixed = case.json(
            "mixed-facts.json",
            &request(json!([{"claim":"WithinCapacity"},{"claim":"Absent"}])),
        );
        command::with_analyze_execution(
            &mixed,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            vec![],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let (fresh, facts) = compute
                    .execute_with_facts()
                    .expect("original mixed settlement");
                assert_eq!(
                    facts.category,
                    filament_semantic_value::catalog::Category::Refusal
                );
                assert_eq!(
                    facts
                        .records
                        .iter()
                        .map(|record| record.request_index().get())
                        .collect::<Vec<_>>(),
                    [0, 1]
                );
                assert_eq!(
                    facts.origins,
                    [Some(fsl_route::ProviderOrigin::Linked), None]
                );
                assert!(matches!(
                    facts.records[1].value(),
                    fsl_replay::TerminalValue::Declined { .. }
                ));
                assert!(reader.encode(&fresh, LIMITS).is_err());
                assert_eq!(fresh.exit_code, 20);
                assert_eq!(
                    fresh.value.as_value()["items"][1]["record"]["settled_by"],
                    "disposition"
                );
            },
        )
        .expect("source admission retains original item refusals");
    }
}

fn empty_set() -> ProviderOptions {
    ProviderOptions {
        engine_set: EngineSet::Empty,
        ..ProviderOptions::default()
    }
}

#[test]
#[trace("FR-964-AC-5", "FSpec-FR-520-AC-21")]
fn the_public_request_selects_its_starting_engine_set() {
    for (selector, exit, expected) in [("empty", 21, "unsupported"), ("linked", 0, "proved")] {
        let mut input = request(json!([{"claim": "WithinCapacity"}]));
        input["request"]["engine_set"] = json!(selector);
        let (case, path) = counter(SOURCE.as_bytes(), &input);
        write_counter_handoff(&case, "registry-controls");
        let mut packaged = input;
        packaged["request"]
            .as_object_mut()
            .unwrap()
            .remove("program");
        packaged["request"]["package"] = json!({"directory":"handoff"});
        let package_path = case.json("analyze-package.json", &packaged);
        for path in [path, package_path] {
            let outcome = analyze(&path);
            assert_eq!(outcome.exit, exit, "{selector}: {}", outcome.document);
            assert_eq!(results(&outcome.document), [expected]);
            if selector == "empty" {
                assert_eq!(
                    outcome.document["items"][0]["record"]["diagnostic"]["detail"]["kind"],
                    "temporal-satisfaction"
                );
            } else {
                assert_eq!(outcome.document["items"][0]["record"]["backend"], "en-1");
            }
        }
    }
}

#[test]
#[trace("FR-964-AC-6", "FSpec-FR-520-AC-21")]
fn invalid_public_engine_set_selectors_refuse_before_analysis() {
    for selector in [
        Value::Null,
        json!(true),
        json!({}),
        json!({"empty":null}),
        json!({"linked":null}),
        json!("other"),
    ] {
        let mut input = request(json!([{"claim": "WithinCapacity"}]));
        input["request"]["engine_set"] = selector;
        let (_case, path) = counter(SOURCE.as_bytes(), &input);
        let outcome = analyze(&path);
        outcome.refused("analyze", 20, "invalid-request");
        assert_eq!(outcome.document["items"], json!([]));
    }
}

/// FR-964-AC-3: the default engine set settles an infinite-trace item through
/// EN-1.
#[test]
#[trace("FR-964-AC-3")]
fn the_linked_engine_set_settles_an_infinite_trace_item() {
    let (_case, path) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let outcome = analyze(&path);
    assert_eq!(outcome.exit, 0, "{}", outcome.document);
    assert_eq!(results(&outcome.document), ["proved"]);
    assert_eq!(outcome.document["items"][0]["record"]["backend"], "en-1");
}

/// FR-964-AC-3: an empty engine set leaves the infinite-trace item no
/// candidate, so it settles `unsupported` naming `temporal-satisfaction`.
#[test]
#[trace("FR-964-AC-3")]
fn the_empty_engine_set_settles_an_infinite_trace_item_unsupported() {
    let (_case, path) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let outcome = analyze_under(&path, RunLimits::default(), &empty_set(), &Cancel::new());
    assert_eq!(outcome.exit, 21, "{}", outcome.document);
    assert_eq!(results(&outcome.document), ["unsupported"]);
    assert_eq!(
        outcome.document["items"][0]["record"]["diagnostic"]["detail"]["kind"],
        "temporal-satisfaction"
    );
}

#[test]
#[trace("FR-964-AC-4")]
fn the_empty_engine_set_registers_a_supplied_liveness_engine() {
    let (_case, path) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let outcome = fsl_command::command::analyze_with_providers(
        &path,
        &mut crate::negotiation::Fr290,
        vec![Engine::model_check().expect("EN-1's manifest is valid")],
        &empty_set(),
        &Cancel::new(),
    )
    .expect("the supplied engine registers");
    let document = outcome.value.as_value();
    assert_eq!(outcome.exit_code, 0, "{document}");
    assert_eq!(results(document), ["proved"]);
    assert_eq!(document["items"][0]["record"]["backend"], "en-1");
    let registry = document["registry"].as_array().expect("registry list");
    assert_eq!(registry.len(), 1, "{registry:?}");
    assert_eq!(registry[0]["backend"], "en-1");
}

#[test]
#[trace("FR-964-AC-4")]
fn the_empty_engine_set_refuses_duplicate_provider_ids() {
    let (_case, path) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let model_check = || Engine::model_check().expect("EN-1's manifest is valid");
    let error = fsl_command::command::analyze_with_providers(
        &path,
        &mut crate::negotiation::Fr290,
        vec![model_check(), model_check()],
        &empty_set(),
        &Cancel::new(),
    )
    .expect_err("the second EN-1 repeats a registered backend ID");
    assert_eq!(error.category().exit_code(), 20);
    assert_eq!(error.cause.code(), fsl_foundation::Code::InvalidRequest);
    let fsl_command::command::RunCause::AnalyzeRequest { member, .. } = &error.cause else {
        panic!("expected an analyze request refusal, got {error:?}");
    };
    assert_eq!(member, "providers");
}

/// FR-661-AC-8, FR-964-AC-3: an item whose (kind, mode) pair no consumer of
/// the registry advertises settles `unsupported`, and the inventory over that
/// registry lists no consumer advertising the pair; over the linked registry
/// the item is proved and a listed consumer advertises the pair.
#[test]
#[trace("TC-1742", "FR-661-AC-8", "FR-964-AC-3")]
fn the_inventory_lists_no_consumer_for_an_unsupported_pair() {
    let advertising = |registry: &fsl_route::Registry| -> Vec<String> {
        let inventory: serde_json::Value = serde_json::from_slice(
            &fsl_replay::build_inventory(registry)
                .to_bytes()
                .expect("the inventory writes"),
        )
        .expect("the inventory is JSON");
        inventory["consumers"]
            .as_array()
            .expect("consumers")
            .iter()
            .filter(|consumer| {
                consumer["capabilities"]
                    .as_array()
                    .expect("capabilities")
                    .iter()
                    .any(|pair| pair["kind"] == "temporal-satisfaction")
            })
            .map(|consumer| consumer["backend"].as_str().expect("backend").to_owned())
            .collect()
    };
    let (_case, path) = counter(
        SOURCE.as_bytes(),
        &request(json!([{"claim": "WithinCapacity"}])),
    );
    let outcome = analyze_under(&path, RunLimits::default(), &empty_set(), &Cancel::new());
    assert_eq!(results(&outcome.document), ["unsupported"]);
    assert_eq!(
        outcome.document["items"][0]["record"]["diagnostic"]["detail"]["kind"],
        "temporal-satisfaction"
    );
    assert!(advertising(&fsl_route::Registry::new()).is_empty());

    let linked = analyze(&path);
    assert_eq!(results(&linked.document), ["proved"]);
    let backend = linked.document["items"][0]["record"]["backend"]
        .as_str()
        .expect("a backend")
        .to_owned();
    let registry = fsl_command::linked_registry().expect("the linked registry builds");
    assert!(advertising(&registry).contains(&backend), "{backend}");
}

/// FR-297-AC-1, FSpec FR-304-AC-2: the package view of a unit that selects a
/// model and holds claim requirement records lists both, and the node view
/// selected by a claim's `NodeKey` keeps its requirement record, each region
/// key naming a node of the package.
#[test]
#[trace("TC-782", "FR-297-AC-1", "FSpec-FR-304-AC-2")]
fn the_package_and_node_views_keep_the_selected_model_and_claim_records() {
    use fsl_inspect::query::{query_view, ViewDocument};
    use fsl_inspect::{InspectLimits, RenderSources};
    use fsl_replay::spine::{self, ParseRequest, SpineLimits};

    let identity = fsl_foundation::SourceIdentity::new("contracts", "queue-workflow");
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let context = fsl_replay::test_support::FixtureContext::new().with_cancel(cancel.clone());
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "workflow.fsl",
            bytes: SOURCE.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("the workflow parses")
    .into_value();
    let models = crate::fixture_package_input([MODEL]).expect("the counter model reads");
    let admitted = spine::select(
        &parsed,
        &models,
        limits.model,
        context.bounds(),
        context.storage(),
    )
    .expect("the model selection admits")
    .into_value();
    let checked = spine::check(
        &parsed,
        spine::UnitCheckOptions::new(
            "workflow".to_owned(),
            &admitted,
            &spine::DependencyInput::default(),
            limits,
            context.bounds(),
            context.storage(),
        ),
    )
    .expect("the workflow checks")
    .into_value();
    let emitted = spine::package(&checked, limits.package, &cancel)
        .expect("the package emits")
        .into_value();
    let sources = RenderSources::from_sources(emitted.sources().iter().cloned());
    let package = checked.package();
    let query = |view: &str, subject: &str| {
        let request = serde_json::json!({
            "format": "view-request/1",
            "package": "workflow",
            "view": view,
            "subject": subject,
            "traversal": null,
            "filter": null,
            "projection": null,
            "bound": 1_000,
            "renderer": {"form": "json", "profile": "filament.inspect-view/v1"},
        });
        let bound = ViewDocument::from_bytes(request.to_string().as_bytes())
            .expect("the request reads")
            .bind(
                "workflow",
                package,
                emitted.emission(),
                context.bounds(),
                context.storage(),
            )
            .expect("the request binds");
        query_view(
            bound.subject,
            &bound.options,
            &sources,
            InspectLimits::default(),
            fsl_replay::RenderLimits::default(),
            &cancel,
            context.bounds(),
            context.storage(),
        )
        .expect("the query succeeds")
        .into_value()
    };

    let result = query("package", "workflow");
    assert!(result.complete);
    let rendered = result.rendered.as_str();
    assert!(rendered.contains("test/counter"), "{rendered}");
    let data = |rendered: &str| -> serde_json::Value {
        let document: serde_json::Value = serde_json::from_str(rendered).expect("rendered JSON");
        document["view"]["data"].clone()
    };
    let package_data = data(rendered);
    let requirements = package.checker_record().requirements();
    assert!(
        !requirements.is_empty(),
        "the claims are requirement records"
    );
    let listed = |data: &serde_json::Value, member: &str| {
        data[member].as_array().map_or(0, std::vec::Vec::len)
    };
    assert_eq!(listed(&package_data, "requirements"), requirements.len());
    let selections = package.checked().model_selections();
    assert!(!selections.is_empty(), "the unit selects a model");
    assert_eq!(listed(&package_data, "model_selections"), selections.len());
    for selection in selections {
        assert!(
            package_data["model_selections"]
                .as_array()
                .unwrap()
                .iter()
                .any(|listed| listed == selection.identity.as_str()),
            "{package_data}"
        );
    }

    let (key, _) = requirements.iter().next().expect("a requirement");
    let node = key.node().clone();
    let node_text =
        fsl_foundation::node_wire::node_key_to_text(&node, context.bounds(), context.storage())
            .expect("the node selector renders");
    let result = query("node", node_text.as_str());
    assert!(
        result.regions.contains_key(&node),
        "regions are keyed by the node"
    );
    let held = requirements
        .iter()
        .filter(|(requirement, _)| requirement.node() == &node)
        .count();
    let node_data = data(result.rendered.as_str());
    assert!(held > 0, "the claim's node holds a requirement record");
    assert_eq!(listed(&node_data, "requirements"), held, "{node_data}");
}

/// FR-255-AC-1: `identity.input_bytes` below the need of the canonical
/// product key, on the `hyper-single-reaches-three` request, settles the item
/// `incomplete` with the typed `limit-reached` cause naming the setting, the
/// configured bound and the count the refused charge reached, exit 22. The
/// limit reached inside the independent checker is not a checker fault, so
/// the run is never `internal-failure` (exit 30), `proved` or `refuted`.
#[test]
#[trace("FR-255-AC-1")]
fn analyze_identity_input_bytes_below_the_need_settles_incomplete_not_internal_failure() {
    use fsl_command::command::{self, CommandLimits};
    use fsl_foundation::Setting;

    let request = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/corpus/refinement/hyper-single-reaches-three.analyze.json");
    for bound in [0_u64, 1] {
        let mut caller = CommandLimits::analyze();
        caller
            .set(
                Setting::from_name("identity.input_bytes").expect("a published setting"),
                bound,
            )
            .expect("analyze exposes identity.input_bytes");
        let result = command::analyze_with_providers_and_limits(
            &request,
            RunLimits::default(),
            &caller,
            &mut crate::negotiation::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &Cancel::new(),
        )
        .expect("the request admits");
        let outcome = super::Outcome::from_value(result.value.as_value(), result.exit_code);
        let document = &outcome.document;
        assert_eq!(outcome.exit, 22, "bound {bound}: {document}");
        assert_eq!(
            document["category"], "incomplete",
            "bound {bound}: {document}"
        );
        // Both items of the request settle with the same typed limit: the
        // cause names the setting and bound, and the item's diagnostic is the
        // `stage_limit_exceeded` catalog record with kind, bound, actual and
        // setting (FR-255-AC-1).
        let expected = json!({
            "kind": "limit-reached", "limit": "input_bytes",
            "setting": "identity.input_bytes", "value": bound
        });
        // Exactly the two request items, each once: the authored claim and the
        // generated deadlock-freedom item.
        let items = document["items"]
            .as_array()
            .unwrap_or_else(|| panic!("no items: {document}"));
        assert_eq!(items.len(), 2, "bound {bound}: {document}");
        for (index, name) in [(0, "CanReachThree"), (1, "")] {
            let other = &items[index];
            assert_eq!(other["request_index"], index, "{other}");
            assert_eq!(other["claim_name"], name, "{other}");
            assert_ne!(other["category"], "internal-failure", "{other}");
            assert_eq!(other["record"]["result"], "incomplete", "{other}");
            assert_eq!(other["record"]["cause"], expected, "{other}");
            let diagnostic = &other["record"]["diagnostic"];
            assert_eq!(diagnostic["code"], "stage_limit_exceeded", "{other}");
            assert_eq!(diagnostic["cause"], "input-bytes-exceeded", "{other}");
            // The writer refuses at the first byte past the bound, so the
            // count the refused charge reached is exactly B + 1.
            assert_eq!(
                diagnostic["detail"],
                json!({
                    "kind": "input-bytes-exceeded", "bound": bound.to_string(),
                    "actual": (bound + 1).to_string(),
                    "setting": "identity.input_bytes"
                }),
                "{other}"
            );
        }
    }
}
