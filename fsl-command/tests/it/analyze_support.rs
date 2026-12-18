// SPDX-License-Identifier: AGPL-3.0-or-later
//! The analyze-route fixtures the `size_route_matrix` and `analyze_heap`
//! test targets share.

use std::path::{Path, PathBuf};

use filament_exact::Cancel;
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, RunLimits};
use fsl_foundation::{Setting, SettingName};
use serde_json::{json, Value};

pub(super) fn compile_request_with_semantic_model(
    directory: &Path,
    source: &str,
    model: &Value,
) -> PathBuf {
    std::fs::write(directory.join("program.native"), source).expect("source writes");
    let model_path = directory.join("model.json");
    std::fs::write(
        &model_path,
        serde_json::to_vec(model).expect("semantic model serializes"),
    )
    .expect("semantic model writes");
    let request = json!({"format":"native-compile/2", "accounting_policy":"filament.value.accounting/v2", "request": {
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

pub(super) struct FslNegotiate;

impl fsl_analyze::analyze::document::Negotiate for FslNegotiate {
    fn negotiate(
        &self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::RouteDisposition,
        Option<fsl_analyze::analyze::DispositionDiagnostic>,
    ) {
        use fsl_analyze::analyze::{DispositionDiagnostic, Payload};
        use fsl_route::routing::RouteDisposition;
        use fsl_route::NegotiationOutcome;

        match candidates {
            fsl_route::CandidateOutcome::UnknownBackend(backend) => (
                RouteDisposition::InvalidRequest,
                Some(DispositionDiagnostic {
                    code: NegotiationOutcome::UnknownBackend.code(),
                    payload: Payload::Backend(backend.clone()),
                }),
            ),
            fsl_route::CandidateOutcome::Candidates(set) => match set.candidates() {
                [candidate] => (RouteDisposition::Supported(candidate.clone()), None),
                [] => (
                    RouteDisposition::Unsupported,
                    Some(DispositionDiagnostic {
                        code: NegotiationOutcome::UnsupportedRequestedCapability.code(),
                        payload: Payload::Kind(item.kind),
                    }),
                ),
                _ => (
                    RouteDisposition::InvalidRequest,
                    Some(DispositionDiagnostic::new(
                        NegotiationOutcome::AmbiguousBackend.code(),
                    )),
                ),
            },
        }
    }
}

pub(super) fn analyze_source(extra: &str) -> String {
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

pub(super) fn analyze_request_with_model(
    directory: &Path,
    source_text: &str,
    model: &[u8],
) -> PathBuf {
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
    let request = json!({"format":"native-analyze/2", "accounting_policy":"filament.value.accounting/v2","request":{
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

/// The Counter model with a `Link0000`..`Link{links}` supertype chain, each
/// link redefining its parent's `query` operation when `redefines`.
pub(super) fn counter_model_with_links(links: u64, redefines: bool) -> Vec<u8> {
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

/// The compile controls every analyze size cell states through the FR-255
/// analyze caller-limit interface, as the compile cells do, so the fixture
/// compiles and only the route's own `request_bytes` bound is asserted.
pub(super) fn analyze_size_limits() -> command::CommandLimits {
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
        // Fund both independent producer scopes to isolate the request-byte bound.
        (Setting::EmitUseLocationWorkUnits, 100_000_000),
        (Setting::EmitUseLocationStorage, 100_000_000),
    ] {
        limits
            .set(SettingName::Stage(setting), bound)
            .expect("analyze exposes the compile controls");
    }
    limits
}

pub(super) fn analyze_with_request_bound(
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
