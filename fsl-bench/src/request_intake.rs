// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-file bytes through the public command entries (FR-1047).
//! Each prepared context owns a scratch directory with one fixed model and
//! source; only its request file changes between inputs. No subprocess driver or
//! external provider is started.

use std::path::Path;

use filament_exact::Cancel;
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic, Payload};
use fsl_command::command::{
    self, CommandLimits, ExportSelection, RequestOverrides, RunError, RunLimits, RunResult,
};
use fsl_command::outcome_format::outcome_document_bytes;
use fsl_foundation::wire_format::WireFormat;
use fsl_replay::Operation;
use fsl_route::routing::RouteDisposition;
use fsl_route::{CandidateOutcome, NegotiationOutcome};
use serde_json::{json, Value};

#[derive(Clone, Copy, Debug)]
enum Verb {
    Compile,
    Run,
    Analyze,
    Monitor,
    Replay,
    Export,
    Evidence,
}

impl Verb {
    const ALL: [Self; 7] = [
        Self::Compile,
        Self::Run,
        Self::Analyze,
        Self::Monitor,
        Self::Replay,
        Self::Export,
        Self::Evidence,
    ];

    fn format(self) -> WireFormat {
        match self {
            Self::Compile => WireFormat::CompileRequest,
            Self::Analyze => WireFormat::AnalyzeRequest,
            Self::Monitor => WireFormat::MonitorRequest,
            Self::Replay => WireFormat::ReplayRequest,
            Self::Run | Self::Export | Self::Evidence => WireFormat::RunRequest,
        }
    }

    fn selection(self) -> Option<ExportSelection> {
        match self {
            Self::Export => Some(ExportSelection::Ordinary),
            Self::Evidence => Some(ExportSelection::Evidence),
            Self::Compile | Self::Run | Self::Analyze | Self::Monitor | Self::Replay => None,
        }
    }

    fn operation(self) -> Operation {
        match self {
            Self::Compile => Operation::Package,
            Self::Run => Operation::Execute,
            Self::Analyze => Operation::Analyze,
            Self::Monitor => Operation::Monitor,
            Self::Replay => Operation::Replay,
            Self::Export | Self::Evidence => Operation::Export,
        }
    }
}

// The caller chooses a single registered candidate. No engine is replaced:
// selected items still execute through the command's actual FSL registry.
struct SingleCandidate;

impl Negotiate for SingleCandidate {
    fn negotiate(
        &self,
        item: &ClaimItem,
        candidates: &CandidateOutcome,
    ) -> (RouteDisposition, Option<DispositionDiagnostic>) {
        match candidates {
            CandidateOutcome::UnknownBackend(backend) => (
                RouteDisposition::InvalidRequest,
                Some(DispositionDiagnostic {
                    code: NegotiationOutcome::UnknownBackend.code(),
                    payload: Payload::Backend(backend.clone()),
                }),
            ),
            CandidateOutcome::Candidates(set) => match set.candidates() {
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

/// A prepared file context for request-intake fuzz inputs.
pub struct RequestIntake {
    directory: tempfile::TempDir,
    seeds: Vec<(Verb, Value)>,
}

impl RequestIntake {
    /// Provision fixed source/model files and the command's own seven examples.
    ///
    /// # Errors
    /// Returns a scratch-file error; an incompatible command example is a
    /// fixture defect and fails preparation rather than silently losing a verb.
    pub fn prepare() -> std::io::Result<Self> {
        let directory = tempfile::tempdir()?;
        let model = crate::world::Model {
            package: "bench/request-intake".to_owned(),
            object: "Item".to_owned(),
            population: "items".to_owned(),
            symmetric: false,
            integers: Vec::new(),
            fields: vec![(
                "value".to_owned(),
                "ix://filament/native/Integer".to_owned(),
            )],
            operations: Vec::new(),
            profiles: String::new(),
            body: String::new(),
            objects: Vec::new(),
            unrelated: 0,
        };
        std::fs::write(directory.path().join("model.json"), model.document())?;
        let source = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nmodel M = \"bench/request-intake\";\nfunction main using v(): Boolean pure { true }\n";
        std::fs::write(directory.path().join("program.fsl"), source)?;
        std::fs::write(directory.path().join("entry.fsl"), source)?;
        std::fs::write(directory.path().join("proof.txt"), "")?;
        let mut seeds = Vec::new();
        for verb in Verb::ALL {
            let text = command::request_example(verb.format().as_str(), verb.selection())
                .expect("a published request format");
            let mut value: Value = serde_json::from_str(&text).expect("command examples are JSON");
            if !matches!(verb, Verb::Replay) {
                value["request"]["models"] = json!([{"format":"semantic-ir/2.0.0", "source": {
                    "file":"model.json", "authority":"fsl-bench", "identity":"bench/request-intake", "document":"Model", "formal_revision":1
                }}]);
            }
            seeds.push((verb, value));
        }
        Ok(Self { directory, seeds })
    }

    /// Feed raw or structurally mutated request bytes to one real verb entry.
    ///
    /// # Panics
    /// Propagates command panics to libFuzzer and fails on internal-failure
    /// exits or unencodable outcome documents. Scratch I/O errors also fail;
    /// they are never mistaken for accepted/refused fuzz inputs.
    pub fn exercise(&self, data: &[u8]) {
        let verb_index = usize::from(data.get(1).copied().unwrap_or(0)) % self.seeds.len();
        let (verb, seed) = &self.seeds[verb_index];
        let bytes = mutate(
            seed,
            data.first().copied().unwrap_or(0) % 8,
            data.get(2..).unwrap_or_default(),
        );
        let _exit = self.run_bytes(*verb, &bytes);
    }

    fn run_bytes(&self, verb: Verb, bytes: &[u8]) -> u8 {
        let path = self.directory.path().join("request.json");
        std::fs::write(&path, bytes).expect("the process owns its request file");
        let limits = RunLimits {
            request_bytes: 65_536,
            dependent_bytes: 262_144,
        };
        let overrides = RequestOverrides::default();
        let exit = match verb {
            Verb::Compile => {
                match command::compile(&fsl_command::command::CompileRequest {
                    limits: Some(limits),
                    overrides,
                    ..fsl_command::command::CompileRequest::new(&path)
                }) {
                    Ok(outcome) => {
                        outcome_document_bytes(outcome.document())
                            .expect("the compile outcome encodes");
                        outcome.document().category().exit_code()
                    }
                    Err(error) => error_exit(error, verb.operation()),
                }
            }
            Verb::Run => run_exit(
                command::run(&fsl_command::command::RunRequest {
                    limits,
                    overrides,
                    ..fsl_command::command::RunRequest::new(&path, &SingleCandidate)
                }),
                verb.operation(),
            ),
            Verb::Analyze => run_exit(
                command::analyze_with_limits(
                    &path,
                    limits,
                    &CommandLimits::analyze(),
                    &SingleCandidate,
                    &Cancel::new(),
                ),
                verb.operation(),
            ),
            Verb::Replay => run_exit(
                command::replay_with_limits(&path, limits, &CommandLimits::replay()),
                verb.operation(),
            ),
            Verb::Export | Verb::Evidence => run_exit(
                command::run(&fsl_command::command::RunRequest {
                    export: Some(verb.selection().expect("export selection")),
                    limits,
                    overrides,
                    ..fsl_command::command::RunRequest::new(&path, &SingleCandidate)
                }),
                verb.operation(),
            ),
            Verb::Monitor => monitor(&path, limits),
        };
        assert!(
            matches!(exit, 0 | 10 | 11 | 20 | 21 | 22),
            "{verb:?}: forbidden exit {exit}"
        );
        exit
    }
}

fn error_exit(error: Box<RunError>, operation: Operation) -> u8 {
    let document = error.outcome_document(operation);
    outcome_document_bytes(&document).expect("a typed refusal encodes");
    let exit = error.category().exit_code();
    assert_eq!(exit, document.category().exit_code());
    assert_ne!(exit, 30, "{error:?}");
    exit
}

fn run_exit(result: Result<RunResult, Box<RunError>>, operation: Operation) -> u8 {
    match result {
        Ok(result) => {
            if let Some(outcome) = &result.outcome {
                assert_eq!(result.exit_code, outcome.category().exit_code());
            }
            result
                .value
                .to_bytes()
                .expect("the command outcome encodes");
            result.exit_code
        }
        Err(error) => error_exit(error, operation),
    }
}

fn monitor(path: &Path, limits: RunLimits) -> u8 {
    let caller = CommandLimits::monitor(command::MonitorPreparationLimits {
        work: 100_000,
        storage: 1_048_576,
    });
    let options = fsl_analyze::provider::ProviderOptions::default();
    let result = command::monitor(
        path,
        std::iter::empty(),
        &mut |_| {},
        command::MonitorProviders {
            negotiate: &SingleCandidate,
            providers: Vec::new(),
            options: &options,
        },
        limits,
        &caller,
        &Cancel::new(),
    );
    match result {
        Ok(result) => {
            result.to_bytes().expect("monitor outcome encodes");
            result.exit_code
        }
        Err(error) => error_exit(error, Operation::Monitor),
    }
}

fn mutate(seed: &Value, mode: u8, payload: &[u8]) -> Vec<u8> {
    if mode == 0 {
        return payload.to_vec();
    }
    let mut value = seed.clone();
    if mode == 1 {
        return serde_json::to_vec(&value).expect("seed JSON");
    }
    let request = value["request"]
        .as_object_mut()
        .expect("seed request object");
    let choice = usize::from(payload.first().copied().unwrap_or(0));
    match mode {
        2 | 3 => {
            let key = request
                .keys()
                .nth(choice % request.len())
                .expect("seed has request members")
                .clone();
            if mode == 3 {
                request.remove(&key);
            } else {
                request.insert(
                    key,
                    match choice % 4 {
                        0 => Value::Null,
                        1 => json!(false),
                        2 => json!(17),
                        _ => json!([]),
                    },
                );
            }
        }
        4 => {
            let section = serde_json::to_vec(request).expect("seed request serializes");
            let mut bytes = serde_json::to_vec(&value).expect("seed envelope");
            bytes.pop();
            bytes.extend_from_slice(b",\"request\":");
            bytes.extend(section);
            bytes.push(b'}');
            return bytes;
        }
        5 => {
            request.insert(
                "limits".to_owned(),
                json!({"work_units":"__large_number__"}),
            );
            let bytes = serde_json::to_string(&value).expect("seed envelope");
            return bytes
                .replace("\"__large_number__\"", &"9".repeat(128 + choice * 8))
                .into_bytes();
        }
        6 => {
            request.insert("models".to_owned(), json!("__nested_value__"));
            let depth = 128 + choice * 64;
            let nested = format!("{}0{}", "[".repeat(depth), "]".repeat(depth));
            return serde_json::to_string(&value)
                .expect("seed envelope")
                .replace("\"__nested_value__\"", &nested)
                .into_bytes();
        }
        7 => {
            request.insert("trace".to_owned(), json!({"kind":"not-a-trace-kind"}));
        }
        _ => unreachable!("mode is reduced modulo eight"),
    }
    serde_json::to_vec(&value).expect("structured request mutation")
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-1047-AC-7")]
    #[test]
    fn seed_requests_reach_each_verb() {
        let intake = RequestIntake::prepare().expect("scratch fixtures");
        assert_eq!(intake.seeds.len(), Verb::ALL.len());
        for (verb, seed) in &intake.seeds {
            let exit = intake.run_bytes(*verb, &serde_json::to_vec(seed).expect("seed request"));
            if matches!(verb, Verb::Compile | Verb::Run) {
                assert_eq!(exit, 0, "{verb:?}");
            }
        }
    }

    #[trace("FR-100-AC-11")]
    #[test]
    fn a_deeply_nested_request_is_refused_not_overflowed() {
        let intake = RequestIntake::prepare().expect("scratch fixtures");
        let (_, seed) = &intake.seeds[1];
        let bytes = mutate(seed, 6, &[255]);
        assert_eq!(intake.run_bytes(Verb::Run, &bytes), 20);
    }

    #[trace("FR-100-AC-11")]
    #[test]
    fn raw_and_structured_mutations_never_return_internal_failure() {
        let intake = RequestIntake::prepare().expect("scratch fixtures");
        for mode in 0..8 {
            for verb in 0..7 {
                intake.exercise(&[mode, verb, 3, 1, 2, 4]);
            }
        }
    }
}
