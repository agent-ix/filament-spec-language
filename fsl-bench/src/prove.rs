// SPDX-License-Identifier: AGPL-3.0-or-later
//! The public prove command path, including outcome certification and reread.

use filament_exact::Cancel;
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::DispositionDiagnostic;
use fsl_route::CandidateOutcome;
use std::path::PathBuf;
use std::time::{Duration, Instant};

const MODEL: &[u8] =
    include_bytes!("../../fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json");
const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile values = \"filament.value.complete/v1\";\n\
    profile paths = \"filament.temporal.infinite-trace/v1\";\n\
    model Queue = \"test/counter\";\n\
    temporal WithinCapacity using paths over (q: Queue::Counter) clock \"model-steps\" on origin {\n\
      always holds(q.value <= 3)\n\
    }\n\
    function Positive using values(n: Int[0, 3]): Boolean pure { n >= 0 }\n";

/// Prepared request workspace, reused across Criterion samples.
pub struct Case {
    _directory: tempfile::TempDir,
    request: PathBuf,
}

impl Case {
    /// Build the same checked source/model/snapshot shape as the prove
    /// contract fixture. Request and dependency setup happen outside timing.
    pub fn new() -> Result<Self, String> {
        let directory =
            tempfile::tempdir().map_err(|error| format!("create prove fixture: {error}"))?;
        std::fs::write(directory.path().join("workflow.fsl"), SOURCE)
            .map_err(|error| format!("write prove source: {error}"))?;
        std::fs::write(directory.path().join("counter.json"), MODEL)
            .map_err(|error| format!("write prove model: {error}"))?;
        std::fs::write(directory.path().join("start.json"), start_document())
            .map_err(|error| format!("write prove subject: {error}"))?;
        let request = directory.path().join("prove.json");
        std::fs::write(&request, prove_request())
            .map_err(|error| format!("write prove request: {error}"))?;
        Ok(Self {
            _directory: directory,
            request,
        })
    }

    /// Run the provider-free temporal proof through the public command API.
    /// The request requires certification, so the path includes the
    /// certificate check and outcome reread.
    pub fn run(&self) -> Result<Duration, String> {
        let start = Instant::now();
        let result = fsl_command::command::prove(&self.request, &Supported, &Cancel::new())
            .map_err(|error| format!("prove request failed: {error}"))?;
        let elapsed = start.elapsed();
        if result.exit_code != 0 {
            return Err(format!("prove returned exit code {}", result.exit_code));
        }
        let [item] = result.outcome.items() else {
            return Err(format!(
                "prove returned {} items, expected one",
                result.outcome.items().len()
            ));
        };
        if item["record"]["result"] != "proved"
            || item["record"]["certification"].as_str().is_none()
        {
            return Err(format!("prove did not return certified evidence: {item}"));
        }
        Ok(elapsed)
    }
}

struct Supported;

impl Negotiate for Supported {
    fn negotiate(
        &self,
        _item: &fsl_analyze::analyze::ClaimItem,
        candidates: &CandidateOutcome,
    ) -> (
        fsl_route::routing::RouteDisposition,
        Option<DispositionDiagnostic>,
    ) {
        match candidates {
            CandidateOutcome::Candidates(set) => match set.candidates() {
                [candidate] => (
                    fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                    None,
                ),
                _ => (fsl_route::routing::RouteDisposition::Unsupported, None),
            },
            CandidateOutcome::UnknownBackend(_) => {
                (fsl_route::routing::RouteDisposition::Unsupported, None)
            }
        }
    }
}

fn prove_request() -> String {
    serde_json::json!({
        "format": "native-prove/1",
        "request": {
            "models": [{
                "format": "semantic-ir/2.0.0",
                "source": {
                    "file": "counter.json",
                    "authority": "contracts",
                    "identity": "counter-reference",
                    "document": "CounterInput",
                    "formal_revision": 1
                }
            }],
            "program": {"source": {
                "file": "workflow.fsl",
                "authority": "contracts",
                "identity": "qsl-4099-workflow",
                "document": "ProveWorkflow",
                "formal_revision": 1
            }},
            "documents": [{"file": "start.json"}],
            "subject": {
                "initial_states": [{"authority": "contracts", "identity": "queue-start"}],
                "universes": [{"authority": "contracts", "identity": "queue-start"}]
            },
            "require_certified": true,
            "items": [{"claim": "WithinCapacity"}]
        }
    })
    .to_string()
}

fn start_document() -> String {
    serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "contracts", "identity": "queue-start"},
        "observation": "current",
        "model": {"identity": "test/counter"},
        "anchor": {"kind": "initialization", "name": "queue-start"},
        "populations": [{
            "population": "ix://test/counter/counters",
            "complete": true,
            "objects": [{
                "key": "queue-east",
                "type": "ix://test/counter/Counter",
                "fields": {"value": {"integer": "0"}}
            }]
        }]
    })
    .to_string()
}
