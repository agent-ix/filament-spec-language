// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `runtime-monitor` generate target (FSpec FR-834) under the six cases of
//! QSL-4483 block 6: represented input, conditional mapping, unrepresented
//! obligation, failed consumer, source-map identity and atomic output failure.
//!
//! An executor without a generator answers with FR-834-AC-6's typed refusal:
//! `unsupported` /
//! `unsupported-requested-capability` naming the kind, the target, the backend
//! when one was selected, and the claim's checked-node occurrence as the
//! diagnostic locus; exit 21, no artifact, no write. FSL
//! owns the request, settlement and publication lifecycle
//! (`fsl_command::command::generate_from_path`); the driver owns the executor.
//! The driver's executor reaches only the Kani proof-harness arm and settles
//! every other target `unsupported` ("the selected backend has no generator
//! arm for this target"), and its default registry advertises no
//! `temporal-satisfaction` backend. [`DriverArm`] reproduces those two
//! production arms over FSL's real lifecycle, a real compiled checked package
//! and FSL's real claim resolution, so each case measures what a
//! `runtime-monitor` request gets in those cases. The generator-shaped arms
//! verify publication of a built-in producer and FSL's source-map guard.

use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_command::command::{
    generate_from_path, CommandLimits, GenerateAdmittedInputs, GenerateArtifact,
    GenerateClaimContext, GenerateDispatch, GenerateExecution, GenerateExecutor,
    GeneratePackageItemError, GeneratePackageRequirementRows, GeneratePreparation,
    GeneratePrepared, GenerateRegistryEntry, GenerateRequestItem, GenerateResult,
    GenerateRunFailure, GenerateSelection, GenerateSettlement, GenerateSourceMapEntry,
    GenerateTarget, RunLimits,
};
use fsl_replay::outcome::OutcomeLocus;
use fsl_replay_base::test_support::FixtureContext;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

/// An event-position clause with a bounded future core: the form FSL's tick
/// monitor (`fsl-monitor`, FSL FR-251) represents completely.
const REPRESENTED_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
    record Sample { ok: Boolean; }\n\
    temporal Bounded using ep over (s: Sample) clock \"events\" on origin { always[0, 1] holds(s.ok) }\n";

/// A bounded `eventually` over the open event prefix: until the window
/// closes a monitor's verdict is pending, conditional on events not yet seen
/// (FSpec FR-095's open-prefix row, supported only under its bridge premises).
const CONDITIONAL_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
    record Sample { ok: Boolean; }\n\
    temporal Bounded using ep over (s: Sample) clock \"events\" on origin { always[0, 1] holds(s.ok) }\n\
    temporal WithinThree using ep over (s: Sample) clock \"events\" on origin { eventually[0, 3] holds(s.ok) }\n";

/// The driver's own fixture (filament-driver `fsl-cli/tests/message_text.rs`):
/// a hybrid clause whose flow no runtime monitor observes.
const HYBRID_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile t = \"filament.temporal.infinite-trace/v1\";\n\
    hybrid Tank using t {\n\
    \x20 initial { mode Fill when { level = 0 }; }\n\
    \x20 mode Fill invariant { level >= 0 and level <= 4 }\n\
    \x20   flow { level' = 2; }\n\
    \x20   transition to Fill when { level = 4 } reset { level = 0 };\n\
    }\n\
    temporal AtMostFour using t over (k: Tank) clock \"model-time\" on origin { always [0, 8] holds(k.level <= 4) }\n";

/// Executor responses exercised through the FSL lifecycle.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DriverArm {
    /// A configured provider advertising the kind is selected, then the
    /// driver's `generate_item` refuses every target but `proof-harness`
    /// (filament-driver `src/drive/generate_callback.rs:367-377`).
    NoGeneratorArm,
    /// The code generator's contract model cannot represent the claim, so the
    /// driver settles the item before negotiation (filament-driver #341,
    /// `contract_model_refusal_settlement`).
    RefusedBeforeNegotiation,
    /// A generator whose artifact maps to a node other than the claim's.
    MisownedSourceMap,
    /// The driver supplies a built-in artifact without a proof registry.
    BuiltinProducer,
}

const BACKEND: &str = "monitor-provider";
const BUILTIN: &str = "runtime-monitor";
const FIXTURE_RUST: &[u8] = b"pub const CLAUSE: &str = \"Bounded\";\n";

struct Prepared(filament_contract_model::CheckedPackageV2);

impl GeneratePrepared for Prepared {
    fn checked_package(&self) -> &filament_contract_model::CheckedPackageV2 {
        &self.0
    }
}

struct Driver {
    arm: DriverArm,
    generator_calls: usize,
}

/// The driver's FR-834-AC-6 diagnostic: kind, backend, target and the claim,
/// located at the claim's checked-node occurrence.
fn unsupported(
    index: usize,
    item: &GenerateRequestItem,
    backend: Option<&str>,
    claim: Option<&OccurrenceKey>,
    context: &FixtureContext,
) -> GenerateSettlement {
    let details = serde_json::Map::from_iter([
        ("request_index".to_owned(), json!(index)),
        ("claim".to_owned(), json!(item.claim)),
        ("kind".to_owned(), json!(item.kind)),
        ("backend".to_owned(), json!(backend)),
        ("target".to_owned(), json!(item.target.as_str())),
    ]);
    GenerateSettlement::unsupported(
        fsl_replay::outcome::OutcomeDiagnostic::new(
            Some("unsupported-requested-capability"),
            "unsupported_projection",
            claim.map(|occurrence| OutcomeLocus::Occurrence {
                occurrence: occurrence.render(context.bounds(), context.storage())
                    .expect("fixture occurrence renders"),
            }),
            format!(
                "no generator emits target `{}` for claim `{}`",
                item.target.as_str(),
                item.claim
            ),
        )
        .with_details(Some(details)),
    )
}

impl GenerateExecutor for Driver {
    type Prepared = Prepared;

    fn prepare(
        &mut self,
        inputs: &mut GenerateAdmittedInputs,
        items: &[GenerateRequestItem],
        cancel: &Cancel,
    ) -> GeneratePreparation<Self::Prepared> {
        let GenerateAdmittedInputs::Package(package) = inputs else {
            panic!("the cases use the strictly admitted package route")
        };
        let context = FixtureContext::new().with_cancel(cancel.clone());
        let rows = package.requirement_rows(context.bounds(), context.storage());
        let selections = items
            .iter()
            .enumerate()
            .map(|(index, item)| match self.arm {
                DriverArm::RefusedBeforeNegotiation => {
                    let claim = match rows.claim_context(&item.claim) {
                        Ok(claim) => Some(claim),
                        Err(GeneratePackageItemError::ClaimNameUnresolved { .. }) => None,
                        Err(error) => panic!("fixture claim resolution did not complete: {error:?}"),
                    };
                    GenerateSelection::Settled(unsupported(
                        index,
                        item,
                        None,
                        claim.as_ref().map(GenerateClaimContext::occurrence),
                        &context,
                    ))
                }
                DriverArm::NoGeneratorArm | DriverArm::MisownedSourceMap => {
                    GenerateSelection::Selected {
                        backend: BACKEND.to_owned(),
                    }
                }
                DriverArm::BuiltinProducer => GenerateSelection::Selected {
                    backend: BUILTIN.to_owned(),
                },
            })
            .collect();
        let registry = if self.arm == DriverArm::BuiltinProducer {
            Vec::new()
        } else {
            vec![GenerateRegistryEntry {
                backend: fsl_foundation::BackendId::new(BACKEND),
                tool: fsl_analyze::analyze::BackendTool::new("monitor-provider", "1")
                    .expect("tool metadata is valid"),
            }]
        };
        Ok((Prepared(package.package().clone()), selections, registry))
    }

    fn generate_item(
        &mut self,
        _prepared: &Self::Prepared,
        dispatch: &GenerateDispatch<'_>,
    ) -> GenerateExecution {
        let request_index = dispatch.request().get();
        let item = dispatch.item();
        let backend = dispatch.backend();
        let claim = dispatch.claim();
        self.generator_calls += 1;
        let context = FixtureContext::new();
        match self.arm {
            DriverArm::MisownedSourceMap | DriverArm::BuiltinProducer => {
                let bytes = FIXTURE_RUST.to_vec();
                let mut entry = GenerateSourceMapEntry::whole_artifact(
                    claim.occurrence(),
                    bytes.len(),
                    context.bounds(),
                    context.storage(),
                )
                .expect("the fixture source map renders");
                if self.arm == DriverArm::MisownedSourceMap {
                    entry.node = format!("{}-other", entry.node);
                }
                GenerateExecution {
                    settlement: GenerateSettlement::generated(backend),
                    artifacts: vec![GenerateArtifact {
                        kind: "runtime-monitor".to_owned(),
                        identity: "monitor".to_owned(),
                        bytes,
                        source_map: vec![entry],
                    }],
                }
            }
            DriverArm::NoGeneratorArm | DriverArm::RefusedBeforeNegotiation => GenerateExecution {
                settlement: unsupported(
                    request_index,
                    item,
                    Some(backend),
                    Some(claim.occurrence()),
                    &context,
                ),
                artifacts: Vec::new(),
            },
        }
    }
}

/// Compiles `unit` to a checked-package handoff in `directory` and writes a
/// package-route `native-generate/1` request with `items`.
fn package_request(directory: &Path, unit: &str, items: Value) -> PathBuf {
    std::fs::write(directory.join("unit.native"), unit).expect("fixture source");
    let mut compile_request = json!({"format":"native-compile/1","request":{
        "models":[],
        "program":{"source":{"file":"unit.native","authority":"agent-ix",
            "identity":"test:monitor","document":"Monitor","formal_revision":1}},
        "handoff":{"directory":"handoff","package_name":"test:monitor",
            "native_join":{"storage":16_777_216_u64}}
    }});
    if unit.contains("clock \"events\"") {
        compile_request["request"]["clocks"] =
            json!({"events":{"kind":"event_position","sequence_authority":"events"}});
    }
    let compile_path = directory.join("compile.json");
    std::fs::write(&compile_path, compile_request.to_string()).expect("compile request");
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .expect("the fixture unit compiles to a checked package");
    let request = json!({"format":"native-generate/1","request":{
        "models":[], "package":{"directory":"handoff"}, "items": items}});
    let path = directory.join("generate.json");
    std::fs::write(&path, request.to_string()).expect("generate request");
    path
}

fn monitor_item(claim: &str) -> Value {
    json!({"claim": claim, "kind": "temporal-satisfaction", "target": "runtime-monitor"})
}

fn run(
    driver: &mut Driver,
    request: &Path,
    output: Option<&Path>,
) -> Result<GenerateResult, GenerateRunFailure> {
    generate_from_path(
        request,
        output,
        driver,
        &CommandLimits::generate(),
        RunLimits::default(),
        &Cancel::new(),
    )
}

fn document(result: &GenerateResult) -> Value {
    serde_json::from_slice(&result.bytes).expect("canonical outcome bytes")
}

fn driver(arm: DriverArm) -> Driver {
    Driver {
        arm,
        generator_calls: 0,
    }
}

/// Executor for a request that must fail before generator preparation.
pub(super) fn refusal_driver() -> impl GenerateExecutor {
    driver(DriverArm::RefusedBeforeNegotiation)
}

/// The claim's checked-node occurrence in the handoff at `directory`, as the
/// AC-1 source map and the AC-6 diagnostic locus spell it.
fn claim_locus(directory: &Path, claim: &str) -> String {
    let admitted = fsl_command::checked_handoff::compile(&directory.join("handoff"))
        .expect("the emitted handoff strictly reads back");
    let context = FixtureContext::new();
    GeneratePackageRequirementRows::new(admitted.admitted(), context.bounds(), context.storage())
        .claim_context(claim)
        .expect("the claim resolves in the package")
        .occurrence()
        .render(context.bounds(), context.storage())
        .expect("fixture occurrence renders")
}

/// Asserts FR-834-AC-6's typed refusal on `item`: `unsupported`, the
/// diagnostic naming kind, target, claim and `backend`, located at `locus`
/// (the claim's checked-node occurrence), and no artifact.
fn assert_typed_unsupported(item: &Value, claim: &str, locus: &str, backend: Option<&str>) {
    assert_eq!(
        item["diagnostics"][0]["locus"],
        json!({"kind": "occurrence", "occurrence": locus}),
        "{item}"
    );
    assert_eq!(
        item["diagnostics"][0]["details"]["backend"],
        json!(backend),
        "{item}"
    );
    assert_eq!(item["result"], "unsupported", "{item}");
    assert_eq!(item["target"], "runtime-monitor", "{item}");
    assert_eq!(item["artifacts"], json!([]), "{item}");
    let diagnostic = &item["diagnostics"][0];
    assert_eq!(diagnostic["code"], "unsupported_projection", "{item}");
    assert_eq!(
        diagnostic["cause"], "unsupported-requested-capability",
        "{item}"
    );
    assert_eq!(
        diagnostic["details"]["kind"], "temporal-satisfaction",
        "{item}"
    );
    assert_eq!(diagnostic["details"]["target"], "runtime-monitor", "{item}");
    assert_eq!(diagnostic["details"]["claim"], claim, "{item}");
}

/// Case 1, represented input. The clause is one the tick monitor represents,
/// but the selected backend has no generator for `runtime-monitor`, so the
/// item settles FR-834-AC-6's typed refusal located at the claim, exit 21,
/// with no artifact and no write.
#[test]
#[trace("FSpec-FR-834-AC-6")]
fn represented_clause_settles_the_typed_runtime_monitor_refusal() {
    let directory = tempfile::tempdir().expect("fixture directory");
    let request = package_request(
        directory.path(),
        REPRESENTED_UNIT,
        json!([monitor_item("Bounded")]),
    );
    let locus = claim_locus(directory.path(), "Bounded");
    let output = directory.path().join("out");
    let mut driver = driver(DriverArm::NoGeneratorArm);
    let result = run(&mut driver, &request, Some(&output)).expect("an item settlement");
    let outcome = document(&result);
    assert_eq!(result.exit_code, 21, "{outcome}");
    assert_eq!(outcome["category"], "unsupported", "{outcome}");
    assert_typed_unsupported(&outcome["items"][0], "Bounded", &locus, Some(BACKEND));
    assert_eq!(outcome["artifacts"], json!([]), "{outcome}");
    assert_eq!(std::fs::read_dir(&output).expect("output").count(), 0);
}

/// Case 2, conditional mapping. FR-834 has no conditional settlement for a
/// generated artifact: an open-prefix clause whose monitor verdict is
/// pending until its window closes ends FR-834-AC-6's typed `unsupported`, exit 21, never a
/// success with the condition dropped.
#[test]
#[trace("FSpec-FR-834-AC-6")]
fn conditional_clause_settles_typed_unsupported_not_success() {
    let directory = tempfile::tempdir().expect("fixture directory");
    let request = package_request(
        directory.path(),
        CONDITIONAL_UNIT,
        json!([monitor_item("WithinThree")]),
    );
    let mut driver = driver(DriverArm::NoGeneratorArm);
    let result = run(&mut driver, &request, None).expect("an item settlement");
    let outcome = document(&result);
    assert_eq!(result.exit_code, 21, "{outcome}");
    assert_eq!(outcome["category"], "unsupported", "{outcome}");
    let locus = claim_locus(directory.path(), "WithinThree");
    assert_typed_unsupported(&outcome["items"][0], "WithinThree", &locus, Some(BACKEND));
    assert_eq!(driver.generator_calls, 1);
}

/// Case 3, unrepresented obligation. The hybrid clause the contract model
/// cannot represent settles before negotiation with its typed refusal, exit
/// 21 (not the internal failure, exit 30, of fsl v0.3.0), and no artifact
/// exists.
#[test]
#[trace("FSpec-FR-834-AC-6")]
fn unrepresented_hybrid_clause_settles_typed_unsupported() {
    let directory = tempfile::tempdir().expect("fixture directory");
    let request = package_request(
        directory.path(),
        HYBRID_UNIT,
        json!([monitor_item("AtMostFour")]),
    );
    let mut driver = driver(DriverArm::RefusedBeforeNegotiation);
    let result = run(&mut driver, &request, None).expect("an item settlement");
    let outcome = document(&result);
    assert_eq!(result.exit_code, 21, "{outcome}");
    let locus = claim_locus(directory.path(), "AtMostFour");
    assert_typed_unsupported(&outcome["items"][0], "AtMostFour", &locus, None);
    assert_eq!(outcome["items"][0]["request_index"], 0, "{outcome}");
    assert_eq!(
        driver.generator_calls, 0,
        "no generator runs for a refused claim"
    );
}

/// Case 4, failed consumer. No downstream consumer runs a generated monitor,
/// so a required `runtime-monitor` item is an aggregate gap (FR-834-AC-16):
/// the aggregate is `incomplete` naming the item, never complete. An optional
/// item leaves the aggregate complete and does not change the exit code.
#[test]
#[trace("FSpec-FR-834-AC-16")]
fn an_ungenerated_required_monitor_is_an_aggregate_gap() {
    let directory = tempfile::tempdir().expect("fixture directory");
    let request = package_request(
        directory.path(),
        REPRESENTED_UNIT,
        json!([monitor_item("Bounded")]),
    );
    let result = run(&mut driver(DriverArm::NoGeneratorArm), &request, None).expect("settled");
    let outcome = document(&result);
    let locus = claim_locus(directory.path(), "Bounded");
    assert_typed_unsupported(&outcome["items"][0], "Bounded", &locus, Some(BACKEND));
    assert_eq!(outcome["aggregate"]["status"], "incomplete", "{outcome}");
    assert_eq!(
        outcome["aggregate"]["gaps"],
        json!([{"reason": "required-item-not-generated", "request_index": 0, "result": "unsupported"}]),
        "{outcome}"
    );

    let optional = tempfile::tempdir().expect("fixture directory");
    let mut item = monitor_item("Bounded");
    item["required"] = json!(false);
    let request = package_request(optional.path(), REPRESENTED_UNIT, json!([item]));
    let optional_result =
        run(&mut driver(DriverArm::NoGeneratorArm), &request, None).expect("settled");
    let optional_outcome = document(&optional_result);
    let optional_item = &optional_outcome["items"][0];
    assert_eq!(optional_item["required"], false, "{optional_outcome}");
    assert_typed_unsupported(
        optional_item,
        "Bounded",
        &claim_locus(optional.path(), "Bounded"),
        Some(BACKEND),
    );
    assert_eq!(
        optional_outcome["aggregate"]["status"], "complete",
        "{optional_outcome}"
    );
    assert_eq!(
        optional_outcome["aggregate"]["gaps"],
        json!([]),
        "{optional_outcome}"
    );
    assert_eq!(result.exit_code, 21, "{outcome}");
    assert_eq!(optional_result.exit_code, 21, "{optional_outcome}");
}

#[test]
#[trace("FSpec-FR-834-AC-28")]
fn built_in_monitor_artifact_publishes_without_a_proof_registry_entry() {
    let directory = tempfile::tempdir().expect("fixture directory");
    let request = package_request(
        directory.path(),
        REPRESENTED_UNIT,
        json!([monitor_item("Bounded")]),
    );
    let output = directory.path().join("out");
    let mut driver = driver(DriverArm::BuiltinProducer);
    let result = run(&mut driver, &request, Some(&output)).expect("the artifact publishes");
    let outcome = document(&result);
    assert_eq!(result.exit_code, 0, "{outcome}");
    assert_eq!(driver.generator_calls, 1);
    assert!(result.outcome.registry().is_none_or(|registry| registry.is_empty()));
    let item = &outcome["items"][0];
    assert_eq!(item["record"]["backend"], BUILTIN, "{item}");
    let artifact = &item["artifacts"][0];
    assert_eq!(artifact["kind"], BUILTIN);
    assert_eq!(
        artifact["source_map"][0]["occurrence"],
        claim_locus(directory.path(), "Bounded")
    );
    assert_eq!(
        std::fs::read(output.join("item-000000/artifact-000000")).unwrap(),
        FIXTURE_RUST
    );
}

/// Case 5, source-map identity. FR-834-AC-1 requires each source-map entry to
/// resolve to the selected claim's occurrence. A monitor artifact mapped to
/// another node is refused by FSL's lifecycle: the item settles
/// internal-failure with no artifact, and nothing is published.
#[test]
#[trace("FSpec-FR-834-AC-1")]
fn a_monitor_mapped_to_another_node_is_not_published() {
    let directory = tempfile::tempdir().expect("fixture directory");
    let request = package_request(
        directory.path(),
        REPRESENTED_UNIT,
        json!([monitor_item("Bounded")]),
    );
    let output = directory.path().join("out");
    let result = run(
        &mut driver(DriverArm::MisownedSourceMap),
        &request,
        Some(&output),
    )
    .expect("an item settlement");
    let outcome = document(&result);
    let item = &outcome["items"][0];
    assert_eq!(item["result"], "internal-failure", "{outcome}");
    assert_eq!(item["artifacts"], json!([]), "{outcome}");
    assert_eq!(result.exit_code, 30, "{outcome}");
    assert!(
        !output.exists(),
        "no target directory for an internal failure"
    );
}

/// Case 6, atomic output failure. With `--output`, an all-unsupported request
/// writes an empty directory and exits 21 (FR-834-AC-14); an existing target
/// is refused and left untouched, and a target that cannot be created leaves
/// no directory and settles internal-failure, exit 30 (FR-834-AC-13).
#[test]
#[trace("FSpec-FR-834-AC-13")]
#[trace("FSpec-FR-834-AC-14")]
fn runtime_monitor_output_is_atomic() {
    let directory = tempfile::tempdir().expect("fixture directory");
    let request = package_request(
        directory.path(),
        REPRESENTED_UNIT,
        json!([monitor_item("Bounded")]),
    );

    let output = directory.path().join("out");
    let result = run(
        &mut driver(DriverArm::NoGeneratorArm),
        &request,
        Some(&output),
    )
    .expect("settled");
    assert_eq!(result.exit_code, 21);
    let locus = claim_locus(directory.path(), "Bounded");
    assert_typed_unsupported(
        &document(&result)["items"][0],
        "Bounded",
        &locus,
        Some(BACKEND),
    );
    assert!(
        output.is_dir(),
        "an all-unsupported request writes an empty directory"
    );
    assert_eq!(std::fs::read_dir(&output).expect("output").count(), 0);

    std::fs::write(output.join("keep"), b"kept").expect("marker");
    let mut existing = driver(DriverArm::NoGeneratorArm);
    let error = run(&mut existing, &request, Some(&output)).expect_err("an existing target");
    assert!(
        matches!(error, GenerateRunFailure::OutputExists { .. }),
        "{error:?}"
    );
    assert_eq!(std::fs::read(output.join("keep")).expect("marker"), b"kept");
    assert_eq!(existing.generator_calls, 0, "generation does not start");

    let blocker = directory.path().join("file");
    std::fs::write(&blocker, b"").expect("blocking file");
    let unwritable = blocker.join("out");
    let result = run(
        &mut driver(DriverArm::NoGeneratorArm),
        &request,
        Some(&unwritable),
    )
    .expect("an output failure is a settlement");
    assert_eq!(result.exit_code, 30, "{}", document(&result));
    assert!(!unwritable.exists());
}

/// FR-834's distinct-target rule: the lifecycle never substitutes another
/// target for `runtime-monitor`; the echoed target is the requested one.
#[test]
#[trace("FSpec-FR-834-AC-6")]
fn runtime_monitor_is_never_substituted() {
    assert_eq!(
        GenerateTarget::parse("runtime-monitor"),
        Some(GenerateTarget::RuntimeMonitor)
    );
    let directory = tempfile::tempdir().expect("fixture directory");
    let request = package_request(
        directory.path(),
        REPRESENTED_UNIT,
        json!([monitor_item("Bounded")]),
    );
    let result = run(&mut driver(DriverArm::NoGeneratorArm), &request, None).expect("settled");
    assert_eq!(document(&result)["items"][0]["target"], "runtime-monitor");
}
