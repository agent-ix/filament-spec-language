// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compile-route probes for the QSL-3457 route-by-size matrix.

use std::{
    path::{Path, PathBuf},
    time::Instant,
};

use filament_exact::Cancel;
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, RequestOverrides, RunLimits};
use fsl_foundation::{Setting, SettingName};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const NESTED: usize = 1_000;

#[derive(Default)]
struct ProbeStats {
    node_id_slots: usize,
    read_work: usize,
    write: fsl_package::test_support::WriteIndexDiagnostics,
    document: fsl_package::test_support::DocumentNodeDiagnostics,
    retained: fsl_package::test_support::S4RetainedCounts,
    phases: fsl_package::test_support::S4PhaseTimes,
    starts: Vec<(fsl_package::test_support::S4Phase, Instant)>,
}

impl ProbeStats {
    fn record(&mut self, event: fsl_package::test_support::EmitProbeEvent<'_>) {
        use fsl_package::test_support::{EmitProbeEvent as E, S4Phase as P};
        match event {
            E::NodeIdSlotVisited => self.node_id_slots += 1,
            E::ReadIndexWork(units) => self.read_work = self.read_work.saturating_add(units),
            E::WriteIndexDiagnostics(value) => self.write = value,
            E::DocumentNodeDiagnostics(value) => self.document = value,
            E::RetainedCounts(value) => self.retained = value,
            E::PhaseStarted(phase) => self.starts.push((phase, Instant::now())),
            E::PhaseFinished(phase) => {
                if let Some(at) = self
                    .starts
                    .iter()
                    .rposition(|(started, _)| *started == phase)
                {
                    let (_, started) = self.starts.remove(at);
                    let elapsed = started.elapsed().as_micros();
                    let target = match phase {
                        P::PreLockGraphTemporal => &mut self.phases.pre_lock_graph_temporal_us,
                        P::Lock => &mut self.phases.lock_us,
                        P::Inspection => &mut self.phases.inspection_us,
                        P::Index => &mut self.phases.index_us,
                        P::ProducerTemporalClaimTerm => {
                            &mut self.phases.producer_temporal_claim_term_us
                        }
                        P::SourceRequirementOperand => {
                            &mut self.phases.source_requirement_operand_us
                        }
                        P::FinalEncode => &mut self.phases.final_encode_us,
                        P::RetainedPostEncode => &mut self.phases.retained_post_encode_us,
                        P::RetainedSummary => &mut self.phases.retained_summary_us,
                        P::RetainedDisposition => &mut self.phases.retained_disposition_us,
                        P::RetainedEmissionAssembly => {
                            &mut self.phases.retained_emission_assembly_us
                        }
                        P::RetainedIdentitySelection => {
                            &mut self.phases.retained_identity_selection_us
                        }
                    };
                    *target = target.saturating_add(elapsed);
                }
            }
            E::TypedGraph(_, _) | E::OperandNodeBuffer(_) => {}
        }
    }
}

fn compile_request(directory: &Path, source: &str) -> PathBuf {
    std::fs::write(directory.join("program.native"), source).expect("source writes");
    let request = json!({"format":"native-compile/1", "request": {
        "models": [], "program": {"source": {"file":"program.native",
            "authority":"agent-ix", "identity":"test:qsl-3570", "document":"SizeMatrix",
            "formal_revision":1}}
    }});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&request).expect("request serializes"),
    )
    .expect("request writes");
    path
}

fn compile_request_with_model(directory: &Path, source: &str, model: &str) -> PathBuf {
    let path = compile_request(directory, source);
    std::fs::write(directory.join("model.fsl"), model).expect("model writes");
    let request = json!({"format":"native-compile/1", "request": {
        "models": [{"format":"native-model-unit/1", "source": {
            "file":"model.fsl", "authority":"agent-ix", "identity":"test:qsl-3570-model",
            "document":"SizeMatrixModel", "formal_revision":1
        }}],
        "program": {"source": {"file":"program.native", "authority":"agent-ix",
            "identity":"test:qsl-3570", "document":"SizeMatrix", "formal_revision":1}}
    }});
    std::fs::write(
        &path,
        serde_json::to_vec(&request).expect("request serializes"),
    )
    .expect("request writes");
    path
}

fn compile_request_with_semantic_model(directory: &Path, source: &str, model: &Value) -> PathBuf {
    std::fs::write(directory.join("program.native"), source).expect("source writes");
    let model_path = directory.join("model.json");
    std::fs::write(
        &model_path,
        serde_json::to_vec(model).expect("semantic model serializes"),
    )
    .expect("semantic model writes");
    let request = json!({"format":"native-compile/1", "request": {
        "models": [{"format":"semantic-ir/2.0.0", "source": {
            "file":"model.json", "authority":"agent-ix", "identity":"test:qsl-3570-model",
            "document":"SizeMatrixModel", "formal_revision":1
        }}],
        "program": {"source": {"file":"program.native", "authority":"agent-ix",
            "identity":"test:qsl-3570", "document":"SizeMatrix", "formal_revision":1}}
    }});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&request).expect("request serializes"),
    )
    .expect("request writes");
    path
}

struct FslNegotiate;

impl fsl_analyze::analyze::document::Negotiate for FslNegotiate {
    fn negotiate(
        &self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::Disposition,
        Option<fsl_analyze::analyze::Diagnostic>,
    ) {
        use fsl_analyze::analyze::{Diagnostic, Payload};
        use fsl_route::routing::Disposition;
        use fsl_route::NegotiationOutcome;

        match candidates {
            fsl_route::CandidateOutcome::UnknownBackend(backend) => (
                Disposition::InvalidRequest,
                Some(Diagnostic {
                    code: NegotiationOutcome::UnknownBackend.code(),
                    payload: Payload::Backend(backend.clone()),
                }),
            ),
            fsl_route::CandidateOutcome::Candidates(set) => match set.candidates() {
                [candidate] => (Disposition::Supported(candidate.clone()), None),
                [] => (
                    Disposition::Unsupported,
                    Some(Diagnostic {
                        code: NegotiationOutcome::UnsupportedRequestedCapability.code(),
                        payload: Payload::Kind(item.kind),
                    }),
                ),
                _ => (
                    Disposition::InvalidRequest,
                    Some(Diagnostic::new(NegotiationOutcome::AmbiguousBackend.code())),
                ),
            },
        }
    }
}

fn analyze_source(extra: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile values = \"filament.value.complete/v1\";\n\
         profile paths = \"filament.temporal.infinite-trace/v1\";\n\
         model Queue = \"test/counter\";\n\
         {extra}\
         pre SpaceAvailable using values on Queue::Counter::inc {{ self.value < 2 }}\n\
         post AppendOne using values on Queue::Counter::inc {{ self.value - pre(self.value) = 1 }}\n\
         temporal Bounded using paths over (q: Queue::Counter) clock \"model-steps\" on origin {{\n\
           always holds(q.value <= 2)\n\
         }}\n"
    )
}

fn nested_analyze_source() -> String {
    analyze_source(&format!(
        "function nested using values(): Boolean pure {{ {}true{} }}\n",
        "not (".repeat(NESTED),
        ")".repeat(NESTED)
    ))
}

fn flat_analyze_source() -> String {
    let terms = std::iter::repeat_n("1", 10_000)
        .collect::<Vec<_>>()
        .join(" + ");
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile values = \"filament.value.complete/v1\";\n\
         profile paths = \"filament.temporal.infinite-trace/v1\";\n\
         model Queue = \"test/counter\";\n\
         function total using values(): Integer pure {{ {terms} }}\n\
         pre SpaceAvailable using values on Queue::Counter::inc {{ self.value < 2 }}\n\
         post AppendOne using values on Queue::Counter::inc {{ self.value - pre(self.value) = 1 }}\n\
         temporal Bounded using paths over (q: Queue::Counter) clock \"model-steps\" on origin {{\n\
           always holds(q.value <= 2)\n\
         }}\n"
    )
}

fn analyze_request(directory: &Path, source_text: &str) -> PathBuf {
    analyze_request_with_model(
        directory,
        source_text,
        include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
    )
}

fn analyze_request_with_model(directory: &Path, source_text: &str, model: &[u8]) -> PathBuf {
    std::fs::write(directory.join("workflow.fsl"), source_text).expect("program writes");
    std::fs::write(directory.join("counter.json"), model).expect("counter model writes");
    let start = json!({"format":"filament.state.snapshot/v1",
        "identity":{"authority":"contracts","identity":"queue-start"},
        "observation":"current","model":{"identity":"test/counter"},
        "anchor":{"kind":"initialization","name":"queue-start"},
        "populations":[{"population":"ix://test/counter/counters","complete":true,
            "objects":[{"key":"queue-east","type":"ix://test/counter/Counter",
                "fields":{"value":{"integer":"0"}}}]}]});
    std::fs::write(
        directory.join("start.json"),
        serde_json::to_vec(&start).expect("snapshot serializes"),
    )
    .expect("snapshot writes");
    let request = json!({"format":"native-analyze/1","request":{
        "program":{"source":{"file":"workflow.fsl","authority":"contracts",
            "identity":"qsl-3570","document":"SizeMatrix","formal_revision":1}},
        "models":[{"format":"semantic-ir/2.0.0","source":{"file":"counter.json",
            "authority":"contracts","identity":"counter-reference",
            "document":"CounterInput","formal_revision":1}}],
        "documents":[{"file":"start.json"}],"items":[{"claim":"Bounded"}]}});
    let path = directory.join("analyze.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&request).expect("analyze request serializes"),
    )
    .expect("analyze request writes");
    path
}

fn counter_model_with_one_thousand_enums() -> Vec<u8> {
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../fixtures/cli-contract/counter.semantic-ir.json"
    ))
    .expect("counter model fixture is JSON");
    let constructs = model["constructs"].as_array_mut().expect("constructs");
    constructs.push(json!({
        "kind":{"module":"test/counter","name":"variant_type"},
        "moduleVersion":"1.0.0",
        "construct":{"identity":"none","shape":"enumeration",
            "members":{"variants":"required"},
            "meaning":"filament.meaning.model.variant-type/v1"}
    }));
    let types = model["types"].as_array_mut().expect("types");
    for index in 0..1_000 {
        let name = format!("SizeEnum{index:04}");
        let identity = format!("ix://test/counter/{name}");
        let generated = |suffix: &str| {
            json!({"generated":{"generatorIdentity":format!("{identity}/{suffix}"),
                "generatorVersion":"1.0.0",
                "inputIdentities":[format!("{identity}/{suffix}")]}})
        };
        let spanned = |line: u32| {
            json!({"source":{"sourceIdentity":"ix://test/counter/spec",
                "path":"spec.qspec","startLine":line,"startColumn":1}})
        };
        types.push(json!({
            "identity":identity,"displayName":name,
            "kind":{"module":"test/counter","name":"variant_type"},
            "roles":[],"origin":generated("type"),"constraints":[],"extensions":[],
            "unknownPolicy":"reject",
            "variants":[
                {"identity":format!("ix://test/counter/variant/{name}-A"),"name":"A","origin":spanned(1)},
                {"identity":format!("ix://test/counter/variant/{name}-B"),"name":"B","origin":spanned(2)}
            ]
        }));
    }
    serde_json::to_vec(&model).expect("extended counter model serializes")
}

fn counter_model_with_one_thousand_links(redefines: bool) -> Vec<u8> {
    counter_model_with_links(1_000, redefines)
}

/// The Counter model with a `Link0000`..`Link{links}` supertype chain, each
/// link redefining its parent's `query` operation when `redefines`.
fn counter_model_with_links(links: u64, redefines: bool) -> Vec<u8> {
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../fixtures/cli-contract/counter.semantic-ir.json"
    ))
    .expect("counter model fixture is JSON");
    let types = model["types"].as_array_mut().expect("types");
    for index in 0..=links {
        let name = format!("Link{index:04}");
        let identity = format!("ix://test/counter/{name}");
        let generated = |suffix: &str| {
            json!({"generated":{"generatorIdentity":format!("{identity}/{suffix}"),
                "generatorVersion":"1.0.0",
                "inputIdentities":[format!("{identity}/{suffix}")]}})
        };
        let parent = index
            .checked_sub(1)
            .map(|parent| format!("ix://test/counter/Link{parent:04}"));
        let operations = if redefines {
            let mut operation = json!({
                "identity":format!("{identity}/query"),"name":"query",
                "params":[],"pre":[],"post":[],"origin":generated("query"),
                "frame":{"modifies":[],"creates":[],"deletes":[]}
            });
            if let Some(parent) = &parent {
                operation["redefines"] = json!(format!("{parent}/query"));
            }
            vec![operation]
        } else {
            Vec::new()
        };
        let supertypes = parent.into_iter().collect::<Vec<_>>();
        types.push(json!({
            "identity":identity,"displayName":name,
            "kind":{"module":"test/counter","name":"object_type"},
            "roles":[],"origin":generated("type"),"constraints":[],"extensions":[],
            "unknownPolicy":"reject","supertypes":supertypes,"fields":[],
            "operations":operations
        }));
    }
    serde_json::to_vec(&model).expect("extended counter model serializes")
}

fn counter_model_with_unbounded_sequence() -> Vec<u8> {
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../fixtures/cli-contract/counter.semantic-ir.json"
    ))
    .expect("counter model fixture is JSON");
    let counter = model["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://test/counter/Counter")
        .expect("Counter type");
    counter["fields"]
        .as_array_mut()
        .expect("fields")
        .push(json!({
            "identity":"ix://test/counter/Counter/values","name":"values",
            "typeRef":"ix://filament/native/Integer","presence":"required","nullable":false,
            "defaultKind":"none",
            "multiplicity":{"lower":0,"upper":100_000,"ordered":true,"unique":false},
            "origin":{"generated":{"generatorIdentity":"ix://test/counter/Counter/values",
                "generatorVersion":"1.0.0",
                "inputIdentities":["ix://test/counter/Counter/values"]}}
        }));
    serde_json::to_vec(&model).expect("sequence-capable counter model serializes")
}

/// The compile controls every analyze size cell states through the FR-255
/// analyze caller-limit interface, as the compile cells do, so the fixture
/// compiles and only the route's own `request_bytes` bound is asserted.
fn analyze_size_limits() -> command::CommandLimits {
    let mut limits = command::CommandLimits::analyze();
    for (setting, bound) in [
        (Setting::S1Tokens, 2_000_000),
        (Setting::S1Nodes, 2_000_000),
        (Setting::S1WorkUnits, 2_000_000),
        (Setting::S3Nodes, 2_000_000),
        (Setting::S3WorkUnits, 2_000_000),
        (Setting::ModelSequenceMaximum, 100_000),
        (Setting::I2InputBytes, 1_073_741_824),
        (Setting::I2Nodes, 10_000_000),
        (Setting::I2Edges, 10_000_000),
        (Setting::I2Occurrences, 10_000_000),
        (Setting::I2WorkUnits, 100_000_000),
        (Setting::ReplayInputBytes, 1_073_741_824),
        (Setting::ObservationInputBytes, 1_073_741_824),
        (Setting::EmitOutputBytes, 1_073_741_824),
    ] {
        limits
            .set(SettingName::Stage(setting), bound)
            .expect("analyze exposes the compile controls");
    }
    limits
}

fn analyze_with_request_bound(
    path: &Path,
    request_bytes: usize,
) -> Result<command::RunResult, Box<command::RunError>> {
    command::analyze_with_providers_and_limits(
        path,
        RunLimits {
            request_bytes,
            ..RunLimits::default()
        },
        &analyze_size_limits(),
        &FslNegotiate,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
    )
}

/// The route of an observation-value ceiling reached (FR-106-AC-27,
/// FR-620-AC-16): a typed `stage_limit_exceeded` refusal of the document at
/// stage S4, `incomplete`, exit 22, with no items, naming
/// `observation.values`, its bound and the count reached exactly.
fn assert_observation_values_refusal(
    outcome: Result<command::RunResult, Box<command::RunError>>,
    bound: usize,
    actual: usize,
) {
    let error = outcome.expect_err("a value count over the bound refuses the document");
    assert_eq!(error.category().exit_code(), 22);
    let document = error.outcome_document(fsl_replay::Operation::Analyze);
    let value: Value = serde_json::from_slice(&document.to_bytes().expect("outcome serializes"))
        .expect("outcome is JSON");
    assert_eq!(value["category"], "incomplete");
    assert_eq!(value["items"], json!([]));
    assert_eq!(value["last_stage"], "S4");
    let diagnostics = value["diagnostics"].as_array().expect("diagnostics");
    assert_eq!(diagnostics.len(), 1, "{value}");
    assert_eq!(diagnostics[0]["code"], "stage_limit_exceeded");
    assert_eq!(diagnostics[0]["cause"], "node-count-exceeded");
    assert_eq!(
        diagnostics[0]["details"],
        json!({
            "actual": actual.to_string(),
            "bound": bound.to_string(),
            "kind": "node-count-exceeded",
            "setting": "observation.values",
        })
    );
}

fn assert_analyze_request_exact_and_one_byte_over(path: &Path) {
    let request_bytes = usize::try_from(std::fs::metadata(path).expect("request metadata").len())
        .expect("request size fits usize");
    let result = analyze_with_request_bound(path, request_bytes)
        .expect("the request at its exact byte count is admitted");
    assert_eq!(result.exit_code, 0, "{}", result.value.as_value());
    assert_eq!(
        result.value.as_value()["items"][0]["record"]["result"],
        "proved"
    );

    let mut bytes = std::fs::read(path).expect("request reads");
    bytes.push(b' ');
    std::fs::write(path, bytes).expect("one byte appends");
    let error = analyze_with_request_bound(path, request_bytes)
        .expect_err("one byte above the request limit refuses before the item");
    let document = error.outcome_document(fsl_replay::Operation::Analyze);
    let value: Value =
        serde_json::from_slice(&document.to_bytes().expect("incomplete outcome serializes"))
            .expect("incomplete outcome is JSON");
    assert_eq!(error.category().exit_code(), 22);
    assert_eq!(value["category"], "incomplete");
    assert_eq!(value["diagnostics"][0]["code"], "resource_exhausted");
    assert_eq!(value["last_stage"], Value::Null);
    assert_eq!(value["items"], json!([]));
}

/// The compile route's package read takes the caller's `i2.input_bytes`: a
/// bound below the emitted package refuses the whole request naming that
/// setting, its bound and the count reached (FR-255 Behavior 1).
#[trace("TC-3242", "FR-255-AC-1")]
#[test]
fn analyze_package_read_refuses_naming_the_callers_i2_input_bytes() {
    let directory = tempfile::tempdir().expect("analyze workspace");
    let path = analyze_request(directory.path(), &analyze_source(""));
    let mut limits = analyze_size_limits();
    limits
        .set(SettingName::Stage(Setting::I2InputBytes), 1_000)
        .expect("analyze exposes i2.input_bytes");
    let request_bytes = usize::try_from(std::fs::metadata(&path).expect("request metadata").len())
        .expect("request size fits usize");
    let error = command::analyze_with_providers_and_limits(
        &path,
        RunLimits {
            request_bytes,
            ..RunLimits::default()
        },
        &limits,
        &FslNegotiate,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
    )
    .expect_err("a package over the caller's read bound refuses");
    let rendered = format!("{error:?}");
    assert!(rendered.contains("I2InputBytes"), "{rendered}");
    assert!(rendered.contains("configured_bound: 1000"), "{rendered}");
}

/// Analyze admits the nested-source request exactly and rejects one appended
/// request byte before any item runs.
#[trace("TC-3242", "FR-620-AC-12")]
#[test]
fn analyze_admits_the_thousand_nested_expression_at_its_request_byte_bound() {
    let directory = tempfile::tempdir().expect("analyze workspace");
    let path = analyze_request(directory.path(), &nested_analyze_source());
    assert_analyze_request_exact_and_one_byte_over(&path);
}

/// Analyze retains the 10,000-term package request boundary independently of
/// the analysis engine's item outcome.
#[trace("TC-3242", "FR-620-AC-13")]
#[test]
fn analyze_admits_the_ten_thousand_term_package_at_its_request_byte_bound() {
    let directory = tempfile::tempdir().expect("analyze workspace");
    let path = analyze_request(directory.path(), &flat_analyze_source());
    assert_analyze_request_exact_and_one_byte_over(&path);
}

/// Analyze admits the 1,000-enum model and keeps its request-byte ceiling
/// independent of model declaration intake.
#[trace("TC-3242", "FR-620-AC-14")]
#[test]
fn analyze_admits_one_thousand_enums_at_its_request_byte_bound() {
    let directory = tempfile::tempdir().expect("analyze workspace");
    let model = counter_model_with_one_thousand_enums();
    let path = analyze_request_with_model(directory.path(), &analyze_source(""), &model);
    assert_analyze_request_exact_and_one_byte_over(&path);
}

/// Analyze admits the 1,000-link inheritance model at exact request bytes and
/// settles the bounded claim; one extra request byte stays document-level.
/// FR-620-AC-15 redefinition half open: QSL-3644.
#[trace("TC-3242", "FR-620-AC-15")]
#[test]
fn analyze_admits_the_thousand_link_inheritance_model_at_the_request_byte_bound() {
    let directory = tempfile::tempdir().expect("analyze workspace");
    let model = counter_model_with_one_thousand_links(false);
    let path = analyze_request_with_model(directory.path(), &analyze_source(""), &model);
    assert_analyze_request_exact_and_one_byte_over(&path);
}

/// Analyze admits the 1,000-link redefinition model at exact request bytes
/// and settles the bounded claim; one extra request byte stays document-level.
#[trace("TC-3242", "FR-620-AC-15")]
#[test]
fn analyze_admits_the_thousand_link_redefinition_model_at_the_request_byte_bound() {
    let directory = tempfile::tempdir().expect("analyze workspace");
    let model = counter_model_with_one_thousand_links(true);
    let path = analyze_request_with_model(directory.path(), &analyze_source(""), &model);
    assert_analyze_request_exact_and_one_byte_over(&path);
}

/// The peak heap of one admitted analyze run over the `links`-link
/// redefinition model, and the bytes of the package that unit emits.
fn redefinition_analyze_heap(links: u64) -> (u64, u64) {
    let directory = tempfile::tempdir().expect("analyze workspace");
    let model = counter_model_with_links(links, true);
    let source = analyze_source("");
    let compile = compile_request_with_semantic_model(
        directory.path(),
        &source,
        &serde_json::from_slice(&model).expect("model is JSON"),
    );
    let emit = [(Setting::EmitOutputBytes, 1_073_741_824)]
        .into_iter()
        .collect::<std::collections::BTreeMap<_, _>>();
    let package_bytes = command::compile_outcome_with_limits_and_overrides(
        &compile,
        RunLimits::default(),
        &RequestOverrides {
            limits: Some(&emit),
            ..RequestOverrides::default()
        },
    )
    .unwrap_or_else(|error| panic!("the unit compiles: {:?}", error.cause))
    .package_bytes()
    .len();
    let path = analyze_request_with_model(directory.path(), &source, &model);
    let request_bytes = usize::try_from(std::fs::metadata(&path).expect("request metadata").len())
        .expect("request size fits usize");
    let mut result = None;
    let heap = allocation_counter::measure(|| {
        result = Some(analyze_with_request_bound(&path, request_bytes));
    });
    let result = result
        .expect("the run happened")
        .expect("the request is admitted");
    assert_eq!(
        result.value.as_value()["items"][0]["record"]["result"],
        "proved"
    );
    (
        heap.bytes_max,
        u64::try_from(package_bytes).expect("package size fits u64"),
    )
}

/// An analyze run holds one strict read of its emitted package, so each
/// added package byte costs a bounded number of peak heap bytes. A second
/// strict read (about 9.7 more) fails this bound. It is the 1,000-link cell's
/// memory shape at a size that fits a shared host.
#[trace("TC-3242", "FR-620-AC-15")]
#[test]
fn analyze_peak_heap_per_added_package_byte_holds_one_strict_read() {
    let (small_peak, small_package) = redefinition_analyze_heap(100);
    let (large_peak, large_package) = redefinition_analyze_heap(200);
    let per_byte = (large_peak - small_peak) as f64 / (large_package - small_package) as f64;
    eprintln!(
        "QSL3829 links=100 peak={small_peak} package={small_package} \
         links=200 peak={large_peak} package={large_package} per_byte={per_byte:.2}"
    );
    assert!(
        per_byte <= 14.0,
        "{per_byte:.2} peak heap bytes per added package byte"
    );
}

/// A source analyze run of one temporal-clause item strictly reads its own
/// package once: the item's clause identity comes from that read.
#[test]
fn analyze_reads_its_own_package_strictly_once() {
    let directory = tempfile::tempdir().expect("analyze workspace");
    let path = analyze_request(directory.path(), &analyze_source(""));
    let request_bytes = usize::try_from(std::fs::metadata(&path).expect("request metadata").len())
        .expect("request size fits usize");
    let before = fsl_package::test_support::strict_read_count();
    let result = analyze_with_request_bound(&path, request_bytes).expect("the request is admitted");
    let reads = fsl_package::test_support::strict_read_count() - before;
    assert_eq!(
        result.value.as_value()["items"][0]["record"]["result"],
        "proved"
    );
    assert_eq!(reads, 1, "strict reads of the run's package");
}

/// Analyze admits an unbounded sequence field carrying exactly 100,000
/// ordered values, and its observation-value ceiling remains independently
/// typed at one value under.
#[trace("TC-3242", "FR-620-AC-16")]
#[test]
fn analyze_admits_one_hundred_thousand_observation_values_at_their_bound() {
    let directory = tempfile::tempdir().expect("analyze workspace");
    std::fs::write(
        directory.path().join("workflow.fsl"),
        "language \"ix:native\" edition \"1-draft\";\n\
         profile paths = \"filament.temporal.infinite-trace/v1\";\n\
         model Queue = \"test/counter\";\n\
         temporal Bounded using paths over (q: Queue::Counter) clock \"model-steps\" on origin {\n\
           always holds(size(q.values) = 100000)\n\
         }\n",
    )
    .expect("program writes");
    let values = (0..100_000)
        .map(|value| json!({"integer":value.to_string()}))
        .collect::<Vec<_>>();
    let start = json!({"format":"filament.state.snapshot/v1",
        "identity":{"authority":"contracts","identity":"queue-sequence-start"},
        "observation":"current","model":{"identity":"test/counter"},
        "anchor":{"kind":"initialization","name":"queue-sequence-start"},
        "populations":[{"population":"ix://test/counter/counters","complete":true,
            "objects":[{"key":"queue-east","type":"ix://test/counter/Counter",
                "fields":{"value":{"integer":"0"},"values":{"sequence":values}}}]}]});
    std::fs::write(
        directory.path().join("start.json"),
        serde_json::to_vec(&start).expect("sequence snapshot serializes"),
    )
    .expect("sequence snapshot writes");
    let request = json!({"format":"native-analyze/1","request":{
        "program":{"source":{"file":"workflow.fsl","authority":"contracts",
            "identity":"qsl-3570-sequence","document":"SizeMatrixSequence","formal_revision":1}},
        "models":[{"format":"semantic-ir/2.0.0","source":{"file":"counter.json",
            "authority":"contracts","identity":"counter-sequence-reference",
            "document":"CounterSequenceInput","formal_revision":1}}],
        "documents":[{"file":"start.json"}],"items":[{"claim":"Bounded"}],
        "limits":{"observation":{"values":100002}}}});
    std::fs::write(
        directory.path().join("counter.json"),
        counter_model_with_unbounded_sequence(),
    )
    .expect("sequence-capable counter model writes");
    let path = directory.path().join("analyze.json");
    let request = serde_json::to_vec(&request).expect("sequence analyze request serializes");
    std::fs::write(&path, &request).expect("sequence analyze request writes");
    let request_bytes = request.len();
    let result = analyze_with_request_bound(&path, request_bytes)
        .expect("the 100,000-value observation admits at the exact observation bound");
    assert_eq!(result.exit_code, 0);
    assert_eq!(
        result.value.as_value()["items"][0]["record"]["result"],
        "proved"
    );

    let mut over = request.clone();
    over.push(b' ');
    std::fs::write(&path, over).expect("one request byte appends");
    let error = analyze_with_request_bound(&path, request_bytes)
        .expect_err("one request byte over remains a whole-document refusal");
    let document = error.outcome_document(fsl_replay::Operation::Analyze);
    let value: Value = serde_json::from_slice(
        &document
            .to_bytes()
            .expect("request-limit outcome serializes"),
    )
    .expect("request-limit outcome is JSON");
    assert_eq!(error.category().exit_code(), 22);
    assert_eq!(value["category"], "incomplete");
    assert_eq!(value["diagnostics"][0]["code"], "resource_exhausted");
    assert_eq!(value["last_stage"], Value::Null);
    assert_eq!(value["items"], json!([]));

    let mut below: Value = serde_json::from_slice(&request).expect("request parses");
    below["request"]["limits"]["observation"]["values"] = json!(100_001);
    let below = serde_json::to_vec(&below).expect("one-under request serializes");
    assert_eq!(
        below.len(),
        request.len(),
        "request byte ceiling is independent"
    );
    std::fs::write(&path, below).expect("one-under observation limit writes");
    assert_observation_values_refusal(
        analyze_with_request_bound(&path, request_bytes),
        100_001,
        100_002,
    );
}

/// Every value form of the observation counts exactly one against
/// `observation.values` (FR-106-AC-27): the scalar `value` field and the
/// sequence form are one each and each element is one more, so the count is
/// `elements + 2`, admitted at that bound and refused one under it with the
/// count reached.
#[trace("TC-3242", "FR-106-AC-16", "FR-106-AC-27")]
#[test]
fn each_observation_value_form_moves_the_count_by_exactly_one() {
    for elements in [0_usize, 1, 5] {
        let count = elements + 2;
        for (bound, admits) in [(count, true), (count - 1, false)] {
            let directory = tempfile::tempdir().expect("analyze workspace");
            let program = format!(
                "language \"ix:native\" edition \"1-draft\";\n\
                 profile paths = \"filament.temporal.infinite-trace/v1\";\n\
                 model Queue = \"test/counter\";\n\
                 temporal Bounded using paths over (q: Queue::Counter) clock \"model-steps\" on origin {{\n\
                   always holds(size(q.values) = {elements})\n\
                 }}\n"
            );
            std::fs::write(directory.path().join("workflow.fsl"), program).expect("program writes");
            let values = (0..elements)
                .map(|value| json!({"integer":value.to_string()}))
                .collect::<Vec<_>>();
            let start = json!({"format":"filament.state.snapshot/v1",
                "identity":{"authority":"contracts","identity":"queue-count-start"},
                "observation":"current","model":{"identity":"test/counter"},
                "anchor":{"kind":"initialization","name":"queue-count-start"},
                "populations":[{"population":"ix://test/counter/counters","complete":true,
                    "objects":[{"key":"queue-east","type":"ix://test/counter/Counter",
                        "fields":{"value":{"integer":"0"},"values":{"sequence":values}}}]}]});
            std::fs::write(
                directory.path().join("start.json"),
                serde_json::to_vec(&start).expect("snapshot serializes"),
            )
            .expect("snapshot writes");
            std::fs::write(
                directory.path().join("counter.json"),
                counter_model_with_unbounded_sequence(),
            )
            .expect("model writes");
            let request = json!({"format":"native-analyze/1","request":{
                "program":{"source":{"file":"workflow.fsl","authority":"contracts",
                    "identity":"qsl-3634-count","document":"CountMatrix","formal_revision":1}},
                "models":[{"format":"semantic-ir/2.0.0","source":{"file":"counter.json",
                    "authority":"contracts","identity":"counter-count-reference",
                    "document":"CounterCountInput","formal_revision":1}}],
                "documents":[{"file":"start.json"}],"items":[{"claim":"Bounded"}],
                "limits":{"observation":{"values":bound}}}});
            let path = directory.path().join("analyze.json");
            let request = serde_json::to_vec(&request).expect("request serializes");
            std::fs::write(&path, &request).expect("request writes");
            let outcome = analyze_with_request_bound(&path, request.len());
            if admits {
                let result = outcome.expect("the exact count admits");
                assert_eq!(result.exit_code, 0, "{elements} elements");
            } else {
                assert_observation_values_refusal(outcome, count - 1, count);
            }
        }
    }
}

fn chain_model(prefix: &str, redefines: bool) -> String {
    let mut model =
        String::from("language \"ix:native\" edition \"1-draft\";\ndomain \"test/qsl-3570\";\n");
    for index in 0_u64..=1_000 {
        let name = format!("{prefix}{index:04}");
        let object_kind = if index == 1_000 {
            "object"
        } else {
            "abstract object"
        };
        let parent = index
            .checked_sub(1)
            .map(|parent| format!("{prefix}{parent:04}"));
        let extends = parent
            .as_ref()
            .map_or_else(String::new, |parent| format!(" extends {parent}"));
        let operation = if redefines {
            let target = parent
                .as_ref()
                .map_or_else(String::new, |parent| format!(" redefines {parent}::query"));
            format!(" operation query(): Integer{target};")
        } else {
            String::new()
        };
        model.push_str(&format!("{object_kind} {name}{extends} {{{operation} }}\n"));
    }
    model
}

fn compile_with_model_limit(
    directory: &Path,
    model: &str,
    setting: Setting,
    bound: u64,
) -> Result<command::CompileOutcome, Box<command::RunError>> {
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        model M = \"test/qsl-3570\";\n\
        function ready using v(): Boolean pure { true }\n";
    let path = compile_request_with_model(directory, source, model);
    let limits = std::collections::BTreeMap::from([(setting, bound)]);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    command::compile_outcome_with_limits_and_overrides(&path, RunLimits::default(), &overrides)
}

fn nested_source() -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function nested using v(): Boolean pure {{ {}true{} }}\n",
        "not (".repeat(NESTED),
        ")".repeat(NESTED)
    )
}

fn compile_at(path: &Path, nodes: u64) -> Result<command::CompileOutcome, Box<command::RunError>> {
    compile_at_setting(path, Setting::S1Nodes, nodes)
}

fn compile_at_setting(
    path: &Path,
    setting: Setting,
    bound: u64,
) -> Result<command::CompileOutcome, Box<command::RunError>> {
    let mut limits = std::collections::BTreeMap::from([
        (Setting::S1Tokens, 1_000_000),
        (Setting::S1Nodes, 1_000_000),
        (Setting::S1WorkUnits, 1_000_000),
        (Setting::EmitOutputBytes, 1_073_741_824),
    ]);
    limits.insert(setting, bound);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    command::compile_outcome_with_limits_and_overrides(path, RunLimits::default(), &overrides)
}

fn minimum_s1_nodes(path: &Path) -> u64 {
    minimum_setting(path, Setting::S1Nodes)
}

fn minimum_setting(path: &Path, setting: Setting) -> u64 {
    let attempt = |bound| compile_at_setting(path, setting, bound);
    let mut high = 1;
    while high < 1_000_000 {
        if attempt(high).is_ok() {
            break;
        }
        high *= 2;
    }
    if let Err(error) = attempt(high) {
        let failure = refusal(&error);
        panic!(
            "fixture does not fit within bounded {setting:?} search: stage={:?}, code={:?}",
            failure["stage"], failure["code"]
        );
    }
    let mut low = 0;
    for _ in 0..32 {
        if low + 1 >= high {
            break;
        }
        let middle = low + (high - low) / 2;
        if attempt(middle).is_ok() {
            high = middle;
        } else {
            low = middle;
        }
    }
    high
}

fn refusal(error: &command::RunError) -> Value {
    error.value().expect("compile stage refusal")
}

/// The successful bound is the smallest admitted S1 node count; the adjacent
/// lower value must retain its typed stage-limit refusal.
#[trace("TC-3242", "FR-869-AC-5")]
#[test]
fn compile_admits_the_thousand_nested_expression_at_its_counted_s1_bound() {
    let directory = tempfile::tempdir().expect("temporary workspace");
    let path = compile_request(directory.path(), &nested_source());
    let counted = minimum_s1_nodes(&path);

    let outcome = compile_at(&path, counted).expect("counted S1 boundary admits the source");
    assert!(!outcome.package_bytes().is_empty());

    let error = compile_at(&path, counted - 1)
        .err()
        .expect("one below the count refuses");
    let refusal = refusal(&error);
    assert_eq!(refusal["code"], "stage_limit_exceeded", "{refusal}");
    assert!(
        refusal["message"].as_str().unwrap().contains("s1.nodes"),
        "{refusal}"
    );
}

/// The 10,000-term source is admitted at its smallest S3 node bound and
/// refused at the adjacent lower value.
#[trace("TC-3242", "FR-869-AC-6")]
#[test]
fn compile_admits_the_ten_thousand_term_expression_at_its_counted_s3_bound() {
    let directory = tempfile::tempdir().expect("temporary workspace");
    let terms = std::iter::repeat_n("1", 10_000)
        .collect::<Vec<_>>()
        .join(" + ");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function total using v(): Integer pure {{ {terms} }}\n"
    );
    let path = compile_request(directory.path(), &source);
    let counted = minimum_setting(&path, Setting::S3Nodes);
    let outcome = compile_at_setting(&path, Setting::S3Nodes, counted)
        .expect("counted S3 boundary admits the source");
    assert!(!outcome.package_bytes().is_empty());

    let error = compile_at_setting(&path, Setting::S3Nodes, counted - 1)
        .err()
        .expect("one below the counted S3 nodes refuses");
    let failure = refusal(&error);
    assert_eq!(failure["code"], "stage_limit_exceeded", "{failure}");
    assert!(
        failure["message"].as_str().unwrap().contains("s3.nodes"),
        "{failure}"
    );
}

/// Model intake of 1,000 real declarations retains its exact counter outcome.
#[trace("TC-3242", "FR-869-AC-7")]
#[test]
fn compile_admits_one_thousand_enum_declarations_at_the_model_record_bound() {
    let directory = tempfile::tempdir().expect("temporary workspace");
    let mut model =
        String::from("language \"ix:native\" edition \"1-draft\";\ndomain \"test/qsl-3570\";\n");
    for index in 0..1_000 {
        model.push_str(&format!("enum E{index:04} {{ A, B }}\n"));
    }
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        model M = \"test/qsl-3570\";\n\
        function ready using v(): Boolean pure { true }\n";
    let path = compile_request_with_model(directory.path(), source, &model);
    let mut limits = std::collections::BTreeMap::from([(Setting::ModelDeclarationRecords, 3_000)]);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    let outcome =
        command::compile_outcome_with_limits_and_overrides(&path, RunLimits::default(), &overrides)
            .expect("the 3,000-record model intake admits all 1,000 enum types and variants");
    assert!(!outcome.package_bytes().is_empty());

    limits.insert(Setting::ModelDeclarationRecords, 2_999);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    let error =
        command::compile_outcome_with_limits_and_overrides(&path, RunLimits::default(), &overrides)
            .err()
            .expect("the 2,999-record model bound refuses the next record");
    assert_eq!(
        error.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );
    let command::RunCause::Spine(spine) = &error.cause else {
        panic!(
            "expected a typed spine intake refusal, got {:?}",
            error.cause
        );
    };
    let fsl_replay::spine::CompileRefusal::Intake { refusal, .. } = &spine.refusal else {
        panic!(
            "expected the selected model intake limit, got {:?}",
            spine.refusal
        );
    };
    let fsl_semantics::model::intake::UnitIntakeCause::Limit(limit) = &refusal.cause else {
        panic!("expected the normalization limit, got {:?}", refusal.cause);
    };
    assert_eq!(limit.limit_kind.setting(), Setting::ModelDeclarationRecords);
    assert_eq!(limit.limit, 2_999);
    assert_eq!(limit.consumed, 2_999);
    assert_eq!(limit.next_charge, 3_000);
    assert_eq!(refusal.cause.cause(), Some("insufficient-next-charge"));
}

/// The two 1,000-edge model link variants retain their distinct exact
/// normalization counters through compile intake.
#[trace("TC-3242", "FR-869-AC-8")]
#[test]
fn compile_admits_the_one_thousand_link_inheritance_and_redefinition_variants() {
    let inheritance = chain_model("Inherit", false);
    let inheritance_directory = tempfile::tempdir().expect("inheritance workspace");
    let admitted = compile_with_model_limit(
        inheritance_directory.path(),
        &inheritance,
        Setting::ModelAncestorSteps,
        1_000,
    )
    .expect("1,000 inheritance edges admit at their counted bound");
    assert!(!admitted.package_bytes().is_empty());
    let below_directory = tempfile::tempdir().expect("inheritance boundary workspace");
    let error = compile_with_model_limit(
        below_directory.path(),
        &inheritance,
        Setting::ModelAncestorSteps,
        999,
    )
    .err()
    .expect("999 ancestor steps refuses the 1,000th edge");
    let command::RunCause::Spine(spine) = &error.cause else {
        panic!("expected a spine intake refusal, got {:?}", error.cause);
    };
    let fsl_replay::spine::CompileRefusal::Intake { refusal, .. } = &spine.refusal else {
        panic!("expected a model intake refusal, got {:?}", spine.refusal);
    };
    let fsl_semantics::model::intake::UnitIntakeCause::Limit(limit) = &refusal.cause else {
        panic!("expected an ancestor-step limit, got {:?}", refusal.cause);
    };
    assert_eq!(limit.limit_kind.setting(), Setting::ModelAncestorSteps);
    assert_eq!(limit.limit, 999);
    assert_eq!(limit.consumed, 999);
    assert_eq!(limit.next_charge, 1);

    let redefinition = chain_model("Redefine", true);
    let redefinition_directory = tempfile::tempdir().expect("redefinition workspace");
    let error = compile_with_model_limit(
        redefinition_directory.path(),
        &redefinition,
        Setting::ModelDerivationFacts,
        1_504_502,
    )
    .err()
    .expect("default emit bytes refuse the completed redefinition package");
    let command::RunCause::Spine(spine) = &error.cause else {
        panic!("expected a spine emit refusal, got {:?}", error.cause);
    };
    let fsl_replay::spine::CompileRefusal::Limit(limit) = &spine.refusal else {
        panic!("expected the emit output limit, got {:?}", spine.refusal);
    };
    assert_eq!(limit.setting(), Setting::EmitOutputBytes);
    assert_eq!(limit.configured_bound(), 16_777_216);
    assert_eq!(limit.actual(), 16_777_217);

    let below_directory = tempfile::tempdir().expect("redefinition boundary workspace");
    let error = compile_with_model_limit(
        below_directory.path(),
        &redefinition,
        Setting::ModelDerivationFacts,
        1_504_501,
    )
    .err()
    .expect("one below the derivation-facts count refuses");
    let command::RunCause::Spine(spine) = &error.cause else {
        panic!("expected a spine intake refusal, got {:?}", error.cause);
    };
    let fsl_replay::spine::CompileRefusal::Intake { refusal, .. } = &spine.refusal else {
        panic!("expected a model intake refusal, got {:?}", spine.refusal);
    };
    let fsl_semantics::model::intake::UnitIntakeCause::Limit(limit) = &refusal.cause else {
        panic!("expected a derivation-facts limit, got {:?}", refusal.cause);
    };
    assert_eq!(limit.limit_kind.setting(), Setting::ModelDerivationFacts);
    assert_eq!(limit.limit, 1_504_501);
    assert_eq!(limit.next_charge, 1_504_502);
}

/// The 100,000-value sequence keeps model intake and source/S3/emission
/// ceilings independent on the compile route.
#[trace("TC-3242", "FR-869-AC-9")]
#[test]
fn compile_admits_one_hundred_thousand_sequence_values_when_model_limit_is_raised() {
    let directory = tempfile::tempdir().expect("collection workspace");
    let values = (0..100_000)
        .map(|value| value.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = \"example/config-version\";\n\
         function allValues using v(): Sequence<Integer>[0, 100000] pure {{ sequence[{values}] }}\n"
    );
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("the semantic model fixture is JSON");
    let config_version = model["types"]
        .as_array_mut()
        .expect("model types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://example/config-version/ConfigVersion")
        .expect("ConfigVersion type");
    config_version["fields"][0]["multiplicity"] = json!({
        "lower": 0, "upper": 100_000, "ordered": true, "unique": false
    });
    let path = compile_request_with_semantic_model(directory.path(), &source, &model);

    let source_limits = std::collections::BTreeMap::from([
        (Setting::S1Tokens, 2_000_000),
        (Setting::S1Nodes, 2_000_000),
        (Setting::S1WorkUnits, 2_000_000),
    ]);
    let source_overrides = RequestOverrides {
        limits: Some(&source_limits),
        ..RequestOverrides::default()
    };
    let error = command::compile_outcome_with_limits_and_overrides(
        &path,
        RunLimits::default(),
        &source_overrides,
    )
    .err()
    .expect("the default model sequence ceiling refuses the declaration");
    let command::RunCause::Spine(spine) = &error.cause else {
        panic!(
            "expected a spine model intake refusal, got {:?}",
            error.cause
        );
    };
    let fsl_replay::spine::CompileRefusal::Intake { refusal, .. } = &spine.refusal else {
        panic!("expected a model intake refusal, got {:?}", spine.refusal);
    };
    let fsl_semantics::model::intake::UnitIntakeCause::Refused(refusals) = &refusal.cause else {
        panic!(
            "expected a sequence maximum refusal, got {:?}",
            refusal.cause
        );
    };
    let cause = &refusals[0].cause;
    let catalog = cause.catalog_code();
    assert_eq!(
        (catalog.code(), catalog.cause()),
        ("resource_exhausted", "intake-limit-exceeded")
    );
    let fields = cause.catalog_fields().expect("sequence limit fields");
    assert_eq!(fields["kind"], "node-count-exceeded");
    assert_eq!(fields["setting"], "model.sequence_maximum");
    assert_eq!(fields["bound"], "10000");
    assert_eq!(fields["actual"], "100000");

    let limits = std::collections::BTreeMap::from([
        (Setting::ModelSequenceMaximum, 100_000),
        (Setting::S1Tokens, 2_000_000),
        (Setting::S1Nodes, 2_000_000),
        (Setting::S1WorkUnits, 2_000_000),
        (Setting::S3Nodes, 2_000_000),
        (Setting::S3WorkUnits, 2_000_000),
        (Setting::EmitOutputBytes, 1_073_741_824),
    ]);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    let outcome =
        command::compile_outcome_with_limits_and_overrides(&path, RunLimits::default(), &overrides)
            .expect("raised independent ceilings admit and emit the 100,000-value package");
    assert!(!outcome.package_bytes().is_empty());
}

/// The accepted 10,000-value compile keeps operand-slot rewrite visits linear.
#[trace("TC-3242", "FR-869-AC-6", "FR-869-AC-10")]
#[test]
fn compile_has_bounded_operand_rewrite_candidates_at_ten_thousand() {
    const N: usize = 10_000;
    let directory = tempfile::tempdir().expect("collection workspace");
    let values = (0..N)
        .map(|value| value.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = \"example/config-version\";\n\
         function allValues using v(): Sequence<Integer>[0, {N}] pure {{ sequence[{values}] }}\n"
    );
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("the semantic model fixture is JSON");
    let config_version = model["types"]
        .as_array_mut()
        .expect("model types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://example/config-version/ConfigVersion")
        .expect("ConfigVersion type");
    config_version["fields"][0]["multiplicity"] = json!({
        "lower": 0, "upper": N, "ordered": true, "unique": false
    });
    let path = compile_request_with_semantic_model(directory.path(), &source, &model);
    let limits = std::collections::BTreeMap::from([
        (Setting::ModelSequenceMaximum, (N + 1) as u64),
        (Setting::S1Tokens, 2_000_000),
        (Setting::S1Nodes, 2_000_000),
        (Setting::S1WorkUnits, 2_000_000),
        (Setting::S3Nodes, 2_000_000),
        (Setting::S3WorkUnits, 2_000_000),
        (Setting::EmitOutputBytes, 1_073_741_824),
    ]);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };

    let mut stats = ProbeStats::default();
    let mut observer = |event: fsl_package::test_support::EmitProbeEvent<'_>| stats.record(event);
    let mut probe = fsl_package::test_support::EmissionProbe::new(&mut observer);
    let outcome =
        command::compile_outcome_with_probe(&path, RunLimits::default(), &overrides, &mut probe)
            .expect("the 10,000-value sequence compiles with the raised independent limits");
    assert!(!outcome.package_bytes().is_empty());

    let slot_visits = stats.node_id_slots;
    assert!(
        slot_visits >= N,
        "10,000-value operand rewrite visited {slot_visits} ID slots on this thread; \
         expected at least {N}, so the counter is still on the compile thread"
    );
    assert!(
        slot_visits <= 60_000,
        "10,000-value operand rewrite visited {slot_visits} ID slots; expected at most 60,000"
    );
}

/// The accepted ordered 12,000-value compile keeps both compile index rewrites
/// within their combined work bound and preserves bytes against the repeated
/// replacement reference. The inverse checked-package rewrite retains its
/// separate AC-10 check.
#[trace("TC-3242", "FR-869-AC-10", "FR-869-AC-11")]
#[test]
fn compile_has_bounded_combined_index_rewrite_work_at_twelve_thousand() {
    const N: usize = 12_000;
    let directory = tempfile::tempdir().expect("collection workspace");
    let values = (0..N)
        .map(|value| value.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = \"example/config-version\";\n\
         function allValues using v(): Sequence<Integer>[0, {N}] pure {{ sequence[{values}] }}\n"
    );
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("the semantic model fixture is JSON");
    let config_version = model["types"]
        .as_array_mut()
        .expect("model types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://example/config-version/ConfigVersion")
        .expect("ConfigVersion type");
    config_version["fields"][0]["multiplicity"] = json!({
        "lower": 0, "upper": N, "ordered": true, "unique": false
    });
    let path = compile_request_with_semantic_model(directory.path(), &source, &model);
    let limits = std::collections::BTreeMap::from([
        (Setting::ModelSequenceMaximum, (N + 1) as u64),
        (Setting::S1Tokens, 2_000_000),
        (Setting::S1Nodes, 2_000_000),
        (Setting::S1WorkUnits, 2_000_000),
        (Setting::S3Nodes, 2_000_000),
        (Setting::S3WorkUnits, 2_000_000),
        (Setting::EmitOutputBytes, 1_073_741_824),
    ]);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };

    const MAX_WORK_UNITS: usize = N * 48;
    let mut repeated_stats = ProbeStats::default();
    let mut repeated_observer =
        |event: fsl_package::test_support::EmitProbeEvent<'_>| repeated_stats.record(event);
    let mut repeated_probe = fsl_package::test_support::EmissionProbe::new(&mut repeated_observer);
    repeated_probe.force_repeated_compile_index_rewrites();
    repeated_probe.force_repeated_read_index_rewrite();
    let repeated_outcome = command::compile_outcome_with_probe(
        &path,
        RunLimits::default(),
        &overrides,
        &mut repeated_probe,
    )
    .expect("the 12,000-value sequence compiles with repeated reference rewrites");
    assert!(!repeated_outcome.package_bytes().is_empty());
    let repeated_read_work = repeated_stats.read_work;
    let repeated_package_bytes = repeated_outcome.package_bytes().to_vec();
    let repeated_write_index = repeated_stats.write;
    let repeated_document_node = repeated_stats.document;
    assert!(
        repeated_read_work > MAX_WORK_UNITS,
        "repeated read-index replacement used only {repeated_read_work} instrumented work units; expected it to exceed {MAX_WORK_UNITS}"
    );
    let repeated_compile_work = repeated_write_index.repeated_scan_work_units
        + repeated_document_node.repeated_scan_work_units;
    assert!(
        repeated_compile_work > N * 213,
        "forced repeated compile rewrites used {repeated_compile_work} work units; expected more than {}",
        N * 213
    );
    eprintln!(
        "QSL3570_AC11_REFERENCE values={N} write_index_units={} document_nodes_units={} combined_units={} package_bytes={}",
        repeated_write_index.repeated_scan_work_units,
        repeated_document_node.repeated_scan_work_units,
        repeated_compile_work,
        repeated_package_bytes.len(),
    );

    let mut stats = ProbeStats::default();
    let mut observer = |event: fsl_package::test_support::EmitProbeEvent<'_>| stats.record(event);
    let mut probe = fsl_package::test_support::EmissionProbe::new(&mut observer);
    let outcome =
        command::compile_outcome_with_probe(&path, RunLimits::default(), &overrides, &mut probe)
            .expect("the 12,000-value sequence compiles with the raised independent limits");
    assert!(!outcome.package_bytes().is_empty());
    assert_eq!(outcome.package_bytes(), repeated_package_bytes);
    let write_index = stats.write;
    let document_rewrite = stats.document;
    let one_pass_work = write_index.linear_work_units + document_rewrite.linear_work_units;
    let repeated_default_work =
        write_index.repeated_scan_work_units + document_rewrite.repeated_scan_work_units;
    eprintln!(
        "QSL3570_AC11 values={N} write_index_linear={} document_nodes_linear={} combined_linear={} write_index_repeated={} document_nodes_repeated={} combined_repeated={} reference_bytes={} result_bytes={}",
        write_index.linear_work_units,
        document_rewrite.linear_work_units,
        one_pass_work,
        write_index.repeated_scan_work_units,
        document_rewrite.repeated_scan_work_units,
        repeated_default_work,
        repeated_package_bytes.len(),
        outcome.package_bytes().len(),
    );
    assert!(
        one_pass_work <= N * 213,
        "12,000-value combined one-pass rewrite used {one_pass_work} work units; expected at most {}",
        N * 213
    );
    assert_eq!(
        repeated_default_work, 0,
        "default compile path still performs {repeated_default_work} units of repeated rewrite scans"
    );

    eprintln!(
        "QSL3570_WRITE_INDEX_WORK values={N} linear_work_units={} repeated_scan_work_units={} one_pass_id_slots={} changed_ids={} structural_key_lookups={}",
        write_index.linear_work_units,
        write_index.repeated_scan_work_units,
        write_index.one_pass_id_slots,
        write_index.changed_ids,
        write_index.structural_key_lookups,
    );
    eprintln!(
        "QSL3570_DOCUMENT_NODE_WORK values={N} linear_work_units={} repeated_scan_work_units={} one_pass_id_slots={} changed_ids={} operand_row_lookups={} combined_linear_work_units={} combined_repeated_scan_work_units={}",
        document_rewrite.linear_work_units,
        document_rewrite.repeated_scan_work_units,
        document_rewrite.one_pass_id_slots,
        document_rewrite.changed_ids,
        document_rewrite.operand_row_lookups,
        write_index.linear_work_units + document_rewrite.linear_work_units,
        write_index.repeated_scan_work_units + document_rewrite.repeated_scan_work_units,
    );
    let retained = stats.phases;
    let retained_counts = stats.retained;
    eprintln!(
        "QSL3570_RETAINED_PHASE values={N} retained_summary_us={} disposition_us={} emission_assembly_us={} identity_selection_us={} graph_nodes={} exact_declarations={} exact_fields={} keep_nodes={} document_nodes={}",
        retained.retained_summary_us,
        retained.retained_disposition_us,
        retained.retained_emission_assembly_us,
        retained.retained_identity_selection_us,
        retained_counts.graph_node_count,
        retained_counts.exact_declaration_count,
        retained_counts.exact_field_count,
        retained_counts.keep_nodes,
        retained_counts.document_node_count,
    );

    let work_units = stats.read_work;
    assert!(
        work_units <= MAX_WORK_UNITS,
        "12,000-value read-index rewrite used {work_units} work units; expected at most 48 per value"
    );
}
