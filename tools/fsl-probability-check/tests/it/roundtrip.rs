// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real EN-5 evidence crosses an operating-system process boundary and is
//! admitted using production source/model/checker code in the child.

use base64::Engine;
use fsl_analyze::analyze::claim_identity;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use filament_checked::key::DeclarationKey;
use filament_exact::Cancel;
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic};
use fsl_analyze::exact_probabilistic::{ExactProbLimits, ProductRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimulationRequest, PopulationUniverse};
use fsl_foundation::{RequestIndex, SourceIdentity};
use fsl_model_intake::package_input;
use fsl_package::{ModelIdentity, ObligationIdentity};
use fsl_replay::spine::{self, DependencyInput, ParseRequest, SpineLimits};
use fsl_replay::{
    write_probability_certificate, ProbabilityDocumentError, ProbabilityDocumentLimits,
};
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const DOMAIN: &[u8] = include_bytes!("../fixtures/link.semantic-ir.json");
const SNAPSHOT: &[u8] = include_bytes!("../fixtures/link.snapshot.json");
const SOURCE: &str = include_str!("../fixtures/link.native");
const CLAIM: &str = "\nprobabilistic Likely using inf on M over (m: M::Msg) under every scheduler on origin { probability >= 0.95 [ eventually holds(m.delivered) ] }\n";

/// The same FR-290 one-candidate settlement used by the driver for this
/// source-only test. This fixture has one linked EN-5 candidate.
struct SupportedCandidate;

impl Negotiate for SupportedCandidate {
    fn negotiate(
        &mut self,
        _item: &ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        Ok(match candidates {
            fsl_route::CandidateOutcome::Candidates(set) => match set.candidates() {
                [candidate] => (
                    fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                    None,
                ),
                _ => (fsl_route::routing::RouteDisposition::Unsupported, None),
            },
            fsl_route::CandidateOutcome::UnknownBackend(_) => {
                (fsl_route::routing::RouteDisposition::Unsupported, None)
            }
        })
    }
}

fn proof_request(claim: &str) -> Value {
    proof_request_with(claim, |_, _, _, _, _| {})
}

fn compile_source(
    source: &str,
) -> (
    spine::CheckedUnit,
    fsl_semantics::model::intake::ModelPackageInput,
) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let identity = SourceIdentity::new("test", "certificate-source");
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    super::bounded::with_route(&cancel, |ctx| {
        let packages = match fsl_model_intake::package_input([DOMAIN], ctx.bounds(), ctx.builder())
        {
            Ok(packages) => packages,
            Err(fsl_model_intake::ReadFailure::Refused(refusal)) => {
                panic!("the roundtrip fixture package is admitted: {refusal:?}")
            }
            Err(fsl_model_intake::ReadFailure::Stopped(stop)) => std::panic::panic_any(stop),
        };
        let parsed = spine::parse_with_context(
            &ParseRequest {
                source: &identity,
                path: "certificate.native",
                bytes: source.as_bytes(),
            },
            limits.source,
            &cancel,
            &qsl3309_parser_context,
        )
        .unwrap()
        .into_value();
        let models = spine::select(
            &parsed,
            &packages,
            limits.model,
            ctx.bounds(),
            ctx.builder(),
        )
        .unwrap()
        .into_value();
        let checked = spine::check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "certificate-fixture".to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                ctx.bounds(),
                ctx.builder(),
            ),
        )
        .unwrap()
        .into_value();
        (checked, packages)
    })
}

fn proof_request_with(
    claim: &str,
    inspect: impl FnOnce(
        &fsl_replay::ProbabilityCheckSubject<'_>,
        &[filament_checked::model::probabilistic::CheckedProbabilisticClaim],
        &ObligationIdentity,
        &[u8],
        ProbabilityDocumentLimits,
    ),
) -> Value {
    try_proof_request_with(claim, inspect).unwrap_or_else(|stop| std::panic::panic_any(stop))
}

fn try_proof_request_with(
    claim: &str,
    inspect: impl FnOnce(
        &fsl_replay::ProbabilityCheckSubject<'_>,
        &[filament_checked::model::probabilistic::CheckedProbabilisticClaim],
        &ObligationIdentity,
        &[u8],
        ProbabilityDocumentLimits,
    ),
) -> Result<Value, filament_exact::Stop> {
    let source = format!("{SOURCE}{claim}");
    try_proof_source_request(&source, inspect)
}

fn proof_source_request(
    source: &str,
    inspect: impl FnOnce(
        &fsl_replay::ProbabilityCheckSubject<'_>,
        &[filament_checked::model::probabilistic::CheckedProbabilisticClaim],
        &ObligationIdentity,
        &[u8],
        ProbabilityDocumentLimits,
    ),
) -> Value {
    try_proof_source_request(source, inspect).unwrap_or_else(|stop| std::panic::panic_any(stop))
}

fn try_proof_source_request(
    source: &str,
    inspect: impl FnOnce(
        &fsl_replay::ProbabilityCheckSubject<'_>,
        &[filament_checked::model::probabilistic::CheckedProbabilisticClaim],
        &ObligationIdentity,
        &[u8],
        ProbabilityDocumentLimits,
    ),
) -> Result<Value, filament_exact::Stop> {
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let (checked, packages) = compile_source(source);
    let package = checked.package();
    let claim = super::bounded::claim_named(package.checker_record(), "Likely");
    let snapshots = [(
        DocumentRef {
            authority: "test".to_owned(),
            identity: "s0".to_owned(),
        },
        SNAPSHOT.to_vec(),
    )]
    .into_iter()
    .collect();
    let initial = vec![DocumentRef {
        authority: "test".to_owned(),
        identity: "s0".to_owned(),
    }];
    let universes = vec![PopulationUniverse {
        population: DeclarationKey {
            package: "test/link".to_owned(),
            node: "ix://test/link/msgs".to_owned(),
        },
        keys: vec!["m".to_owned()],
    }];
    let simulation = ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(package),
        packages: &packages,
        snapshots: &snapshots,
        initial,
        universes,
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: limits.model,
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 100_000,
            },
            emit: limits.package.emit(),
        },
    };
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: simulation.limits.emit.projected_nodes,
        },
    );
    let subject = super::bounded::checker(package, &simulation);
    let engines = Engines::fsl().unwrap();
    let mut records = super::bounded::with_route(&cancel, |ctx| {
        analyze_items(
            &engines,
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                ProductRequest {
                    subject: ModelSubject {
                        simulation,
                        proof_bounds: Vec::new(),
                    },
                    claim,
                    limits: ExactProbLimits::default(),
                },
                fsl_replay::CallerLimits::default().value,
            )],
            &cancel,
            ctx,
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_owner,
        )
    })
    .expect("the fixture output owner admits the exact proof analysis");
    let record = records.remove(0);
    let evidence = record
        .exact_probabilistic
        .as_ref()
        .expect("a real EN-5 proof carries its checked certificate");
    let item = claim_identity(claim).unwrap();
    let document_limits = ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 8_000_000,
        states: 100,
        edges: 1000,
        scalar_bits: 128,
        state_edge_visits: fsl_replay::ExactProbLimits::default().max_state_edge_visits,
    };
    let written = if matches!(
        claim.form(),
        filament_checked::model::probabilistic::ProbForm::LongRunFraction { .. }
    ) {
        let retained = record
            .terminal()
            .unwrap()
            .exact_certificate_document()
            .unwrap();
        if matches!(
            &claim.form(),
            filament_checked::model::probabilistic::ProbForm::LongRunFraction {
                weight: Some(_),
                ..
            }
        ) {
            let document = fsl_replay::read_weighted_long_run_probability_certificate(
                retained,
                document_limits,
                &cancel,
            )
            .unwrap();
            fsl_replay::write_weighted_long_run_probability_certificate(
                &document,
                document_limits,
                &cancel,
            )
            .unwrap()
        } else {
            let document = fsl_replay::read_long_run_probability_certificate(
                retained,
                document_limits,
                &cancel,
            )
            .unwrap();
            fsl_replay::write_long_run_probability_certificate(&document, document_limits, &cancel)
                .unwrap()
        }
    } else {
        let retained = record
            .terminal()
            .unwrap()
            .exact_certificate_document()
            .unwrap();
        let document =
            fsl_replay::read_probability_certificate(retained, document_limits, &cancel).unwrap();
        assert_eq!(document.values, evidence.certificate.values);
        write_probability_certificate(&document, document_limits, &cancel).unwrap()
    };
    let retained = record
        .terminal()
        .unwrap()
        .exact_certificate_document()
        .expect("the public terminal record retains the checker-owned document");
    assert_eq!(
        written, retained,
        "analyze emits the production writer's exact bytes"
    );
    let certificate = retained.to_vec();
    inspect(
        &subject,
        package.checked().probabilistic_model().claims(),
        &item,
        &certificate,
        document_limits,
    );
    try_source_request(source, &item, String::from_utf8(certificate).unwrap())
}

/// The checker's source request for `certificate` over `source`, naming
/// `item`.
fn source_request(source: &str, item: &ObligationIdentity, certificate: String) -> Value {
    try_source_request(source, item, certificate).unwrap_or_else(|stop| std::panic::panic_any(stop))
}

fn try_source_request(
    source: &str,
    item: &ObligationIdentity,
    certificate: String,
) -> Result<Value, filament_exact::Stop> {
    let identity = SourceIdentity::new("test", "certificate-source");
    Ok(json!({
        "source": {"authority": identity.authority, "identity": identity.identity, "content": source},
        "package_name": "certificate-fixture",
        "item": {"node_id": super::bounded::node_id_json(item.node())?, "model": item.model().map(|model| model.as_str()), "ordinal": item.ordinal()},
        "byte_provision": [["test", "certificate-source", source.as_bytes()]],
        "documents": [DOMAIN, SNAPSHOT],
        "initial": [{"authority":"test", "identity":"s0"}],
        "universes": [{"population":{"package":"test/link", "node":"ix://test/link/msgs"}, "keys":["m"]}],
        "certificate": certificate,
        "claim_side": true,
        "limits": {"bytes":1_000_000,"storage_bytes":8_000_000, "states":100, "edges":1000, "scalar_bits":128, "expansion":100_000, "stages":{}},
    }))
}

#[trace("TC-764", "FR-282-AC-12", "FR-201-AC-11")]
#[test]
fn a_cancelled_or_visit_bounded_check_returns_no_acceptance() {
    use filament_exact::CancelCause;
    use fsl_replay::ExactProbabilityCertificateCheck;

    proof_request_with(CLAIM, |subject, claims, item, bytes, limits| {
        let check = |cancel: &Cancel, limits: ProbabilityDocumentLimits| {
            subject.check_document(claims, item, bytes, limits, cancel)
        };
        let accepts = |visits: u64| {
            let limits = ProbabilityDocumentLimits {
                state_edge_visits: visits,
                ..limits
            };
            match check(&Cancel::new(), limits) {
                Ok(ExactProbabilityCertificateCheck::Accepted(_)) => true,
                Err(ProbabilityDocumentError::Stopped(record)) => {
                    assert_eq!(record.setting, Some("exact_prob.max_state_edge_visits"));
                    assert_eq!(record.bound, Some(visits));
                    false
                }
                other => panic!("unexpected check result at {visits} visits: {other:?}"),
            }
        };
        assert!(accepts(limits.state_edge_visits));
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            let result = check(&cancel, limits);
            assert!(
                matches!(&result, Err(error) if super::bounded::cancel_cause_of(error) == Some(cause)),
                "{cause:?}: {result:?}"
            );
        }
        // The least visit bound the check accepts under; one visit fewer is a
        // search-limit stop naming the setting, never an acceptance.
        assert!(!accepts(0));
        let (mut low, mut high) = (0, limits.state_edge_visits);
        while low + 1 < high {
            let middle = low + (high - low) / 2;
            if accepts(middle) {
                high = middle;
            } else {
                low = middle;
            }
        }
        let short = ProbabilityDocumentLimits {
            state_edge_visits: high - 1,
            ..limits
        };
        match check(&Cancel::new(), short) {
            Err(ProbabilityDocumentError::Stopped(record)) => {
                assert_eq!(record.setting, Some("exact_prob.max_state_edge_visits"));
                assert_eq!(record.bound, Some(high - 1));
            }
            other => panic!("one visit short of {high} must stop: {other:?}"),
        }
    });
}

fn run(request: &Value, arguments: &[&str]) -> (i32, Value) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_fsl-probability-check"))
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let input = serde_json::to_vec(request).unwrap();
    if let Err(error) = child.stdin.take().unwrap().write_all(&input) {
        assert_eq!(
            error.kind(),
            std::io::ErrorKind::BrokenPipe,
            "the bounded child may close its input early"
        );
    }
    let output = child.wait_with_output().unwrap();
    let result = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|_| panic!("child output: {:?}", output));
    (output.status.code().unwrap(), result)
}

fn change_certificate(request: &mut Value, change: impl FnOnce(&mut Value)) {
    let mut document: Value =
        serde_json::from_str(request["certificate"].as_str().unwrap()).unwrap();
    change(&mut document);
    request["certificate"] = Value::String(serde_json::to_string(&document).unwrap());
}

fn alter_keys(document: &mut Value, change: impl Fn(&mut Value)) {
    let alter = |text: &mut Value| {
        let bytes = base64::engine::general_purpose::URL_SAFE_NO_PAD
            .decode(text.as_str().unwrap())
            .unwrap();
        let mut key: Value = serde_json::from_slice(&bytes).unwrap();
        change(&mut key);
        *text = json!(base64::engine::general_purpose::URL_SAFE_NO_PAD
            .encode(serde_json::to_vec(&key).unwrap()));
    };
    for row in document["values"].as_array_mut().unwrap() {
        alter(&mut row["state"]);
    }
    for row in document["ranking"].as_array_mut().unwrap() {
        alter(&mut row["state"]);
    }
    for target in document["objective"]["targets"].as_array_mut().unwrap() {
        alter(target);
    }
}

/// Swap the request's source (the shared `bounded::swap_source`) and re-bind
/// only the certificate's identity and the request's item. Kept apart from
/// `bounded::replace_source` on purpose: this file's requests carry roundtrip
/// certificates, whose formula and keys the bounded re-binding rewrites in a way
/// these tests do not accept (routing the calls through it fails three of them).
fn rebind_identity_to_source(request: &mut Value, source: &str) {
    try_rebind_identity_to_source(request, source)
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
}

fn try_rebind_identity_to_source(
    request: &mut Value,
    source: &str,
) -> Result<(), filament_exact::Stop> {
    let (checked, _) = compile_source(source);
    let claim = super::bounded::claim_named(checked.package().checker_record(), "Likely");
    let item = claim_identity(claim).unwrap();
    let identity = json!({"node_id":super::bounded::node_id_json(item.node())?, "model":item.model().map(|model| model.as_str()), "ordinal":item.ordinal()});
    super::bounded::swap_source(request, source);
    request["item"] = identity.clone();
    change_certificate(request, |document| {
        document["identity"] = identity;
    });
    Ok(())
}

#[trace("TC-764", "FR-201-AC-11", "FR-282-AC-11")]
#[test]
fn attained_minimum_and_maximum_thresholds_pass_and_stronger_bounds_fail() {
    for (operator, attained, beyond, numerator, denominator) in [
        (">=", "0.96", "0.97", "24", "25"),
        ("<=", "0.99", "0.98", "99", "100"),
    ] {
        let claim = format!("probabilistic Likely using inf on M over (m: M::Msg) under every scheduler on origin {{ probability {operator} {attained} [ eventually holds(m.delivered) ] }}\n");
        let mut request = proof_request(&claim);
        let (code, result) = run(&request, &[]);
        assert_eq!(code, 0, "{operator} {attained}: {result}");
        assert_eq!(
            result["value"],
            json!({"numerator":numerator, "denominator":denominator})
        );
        let source = request["source"]["content"]
            .as_str()
            .unwrap()
            .replace(attained, beyond);
        rebind_identity_to_source(&mut request, &source);
        let (code, result) = run(&request, &[]);
        assert_eq!(code, 1, "{operator} {beyond}: {result}");
        assert_eq!(result["rule"], "threshold-missed");
        assert!(result["at"].get("product_key").is_some());
    }
}

#[trace("TC-764", "FR-201-AC-10", "FR-201-AC-11", "FR-282-AC-11")]
#[test]
fn a_real_resolved_workload_uses_checked_weights_and_admits_authored_zero_weights() {
    let claim = "probabilistic Likely using inf on M over (m: M::Msg) under Even on origin { probability >= 0.9775 [ eventually holds(m.delivered) ] }\n";
    let original = proof_request(claim);
    let (code, result) = run(&original, &[]);
    assert_eq!(code, 0, "{result}");
    assert_eq!(
        result["value"],
        json!({"numerator":"391", "denominator":"400"})
    );
    let mut forged = original.clone();
    change_certificate(&mut forged, |document| {
        document["objective"]["optimization"] = json!("minimum");
    });
    let (code, result) = run(&forged, &[]);
    assert_eq!(code, 2, "{result}");
    assert_eq!(result["status"], "refused");
    let mut changed_weights = original.clone();
    let source = changed_weights["source"]["content"]
        .as_str()
        .unwrap()
        .replace("weight Msg::send_a = 1", "weight Msg::send_a = 9");
    rebind_identity_to_source(&mut changed_weights, &source);
    let (code, result) = run(&changed_weights, &[]);
    assert_eq!(code, 1, "{result}");
    assert_eq!(result["rule"], "inequality-fails");

    let mut ambiguous = original.clone();
    let source = ambiguous["source"]["content"]
        .as_str()
        .unwrap()
        .replace(" and self.delivered = (not lost)", "");
    rebind_identity_to_source(&mut ambiguous, &source);
    let (code, result) = run(&ambiguous, &[]);
    assert_eq!(
        code, 2,
        "a workload draw with several post-states is outside this profile: {result}"
    );
    assert_eq!(result["status"], "unsupported");

    // FR-185-AC-10: a zero workload weight checks, and the checker reads the
    // checked weights, so a certificate computed under `send_a = 1` no longer
    // holds once `send_a` weighs 0 (only `send_b` is drawn).
    let mut zero = original;
    let zero_source = zero["source"]["content"]
        .as_str()
        .unwrap()
        .replace("weight Msg::send_a = 1", "weight Msg::send_a = 0");
    rebind_identity_to_source(&mut zero, &zero_source);
    let (code, result) = run(&zero, &[]);
    assert_eq!(
        code, 1,
        "a zero weight is admitted and re-weights the chain: {result}"
    );
    assert_eq!(result["rule"], "inequality-fails");

    // A real proof under the zero weight draws only `send_b`:
    // 1 - (1/5)^2 = 24/25.
    let only_b = format!("{SOURCE}{claim}")
        .replace("weight Msg::send_a = 1", "weight Msg::send_a = 0")
        .replace("probability >= 0.9775", "probability >= 0.96");
    let (code, result) = run(&proof_source_request(&only_b, |_, _, _, _, _| {}), &[]);
    assert_eq!(code, 0, "{result}");
    assert_eq!(result["status"], "accepted");
    assert_eq!(
        result["value"],
        json!({"numerator":"24", "denominator":"25"})
    );

    // All-zero weights normalize to the uniform workload: the same 391/400.
    let all_zero = format!("{SOURCE}{claim}")
        .replace("weight Msg::send_a = 1", "weight Msg::send_a = 0")
        .replace("weight Msg::send_b = 1", "weight Msg::send_b = 0");
    let (code, result) = run(&proof_source_request(&all_zero, |_, _, _, _, _| {}), &[]);
    assert_eq!(code, 0, "{result}");
    assert_eq!(result["status"], "accepted");
    assert_eq!(
        result["value"],
        json!({"numerator":"391", "denominator":"400"})
    );
}

#[trace("TC-764", "FR-201-AC-11", "FR-282-AC-11")]
#[test]
fn unsupported_claim_shapes_and_document_profiles_never_produce_acceptance() {
    let original = proof_request(CLAIM);
    for (body, status) in [
        ("always holds(m.delivered)", "refused"),
        ("eventually[1,2] holds(m.delivered)", "unsupported"),
    ] {
        let mut request = original.clone();
        let mut source = request["source"]["content"]
            .as_str()
            .unwrap()
            .replace("eventually holds(m.delivered)", body);
        if body.starts_with("eventually[") {
            source = source.replace("profile inf =", "profile ev = \"filament.temporal.event-position.false-extension/v1\";\nprofile inf =").replace("Likely using inf", "Likely using ev");
        }
        rebind_identity_to_source(&mut request, &source);
        let (code, result) = run(&request, &[]);
        assert_eq!(code, 2, "{body}: {result}");
        assert_eq!(result["status"], status, "{body}: {result}");
    }
    for (member, value) in [
        ("kind", "lower"),
        ("profile", "filament.probability-objective/reachability/v2"),
    ] {
        let mut request = original.clone();
        change_certificate(&mut request, |document| {
            if member == "kind" {
                document[member] = json!(value);
            } else {
                document["objective"][member] = json!(value);
            }
        });
        let (code, result) = run(&request, &[]);
        assert_eq!(code, 2, "{result}");
        assert_eq!(result["status"], "unsupported");
    }
    let mut request = original;
    let initial = request["initial"][0].clone();
    request["initial"].as_array_mut().unwrap().push(initial);
    let (code, result) = run(&request, &[]);
    assert_eq!(code, 2, "{result}");
    assert_eq!(result["status"], "unsupported");
}

#[trace("TC-764", "FR-282-AC-1", "FR-282-AC-11", "FR-201-AC-9", "FR-201-AC-11")]
#[test]
fn an_actual_en5_proof_is_checked_in_a_fresh_process_using_its_source() {
    let request = proof_request(CLAIM);
    let (code, result) = run(&request, &[]);
    assert_eq!(code, 0, "{result}");
    assert_eq!(result["status"], "accepted");
    assert_eq!(
        result["value"],
        json!({"numerator":"24", "denominator":"25"})
    );
}

/// The item `fsl analyze` writes for the claim `Likely` of `source`, run
/// from files in a scratch directory named for `name`.
fn analyzed_item(name: &str, source: &str) -> Value {
    let scratch = std::env::temp_dir().join(format!("qsl-2158-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).unwrap();
    std::fs::write(scratch.join("program.fsl"), source).unwrap();
    std::fs::write(scratch.join("model.json"), DOMAIN).unwrap();
    std::fs::write(scratch.join("snapshot.json"), SNAPSHOT).unwrap();
    let analyze_request = json!({
        "format": "native-analyze/1",
        "request": {
            "program": {"source": {"file": "program.fsl", "authority": "test",
                "identity": "certificate-fixture", "document": "CertificateFixture",
                "formal_revision": 1}},
            "models": [{"format": "semantic-ir/2.0.0", "source": {
                "file": "model.json", "authority": "test", "identity": "link-model",
                "document": "Link", "formal_revision": 1}}],
            "documents": [{"file": "snapshot.json"}],
            "items": [{"claim": "Likely", "probabilistic": {"evidence": "exact"}}]
        }
    });
    let analyze_path = scratch.join("analyze.json");
    std::fs::write(&analyze_path, analyze_request.to_string()).unwrap();
    let analyzed = fsl_command::command::analyze(
        Path::new(&analyze_path),
        &mut SupportedCandidate,
        &Cancel::new(),
    )
    .expect("fsl analyze runs from source");
    let outcome = serde_json::to_value(analyzed.value).expect("the analyze document is JSON");
    assert_eq!(analyzed.exit_code, 0, "{outcome}");
    std::fs::remove_dir_all(scratch).unwrap();
    let item = outcome["items"][0].clone();
    assert_eq!(item["record"]["result"], "proved", "{item}");
    assert!(item["certificate"]["document"].is_object(), "{item}");
    item
}

/// The claim `Likely` of `source`, named under `model`.
fn claim_under(source: &str, model: &str) -> ObligationIdentity {
    let (checked, _) = compile_source(source);
    let claim = super::bounded::claim_named(checked.package().checker_record(), "Likely");
    let claimed = claim_identity(claim).unwrap();
    ObligationIdentity::new(
        claimed.node().clone(),
        Some(ModelIdentity::new(model.to_owned())),
        claimed.ordinal(),
    )
}

/// The checker refuses `request` for `cause`.
fn assert_refused(request: &Value, cause: &ProbabilityDocumentError) {
    let (code, result) = run(request, &[]);
    assert_ne!(code, 0, "{result}");
    assert_eq!(result["status"], "refused", "{result}");
    assert_eq!(result["reason"], cause.to_string(), "{result}");
}

#[trace("TC-764", "FR-282-AC-1", "FR-201-AC-11")]
#[trace("TC-3154", "FR-621-AC-16")]
#[test]
fn certificate_checks_independently() {
    let item = analyzed_item("certificate", &format!("{SOURCE}{CLAIM}"));
    let certificate = &item["certificate"]["document"];

    let mut checker_request = proof_request(CLAIM);
    let certificate_text = serde_json::to_string(certificate).unwrap();
    // The result names the owning model and writes the identity's node id in
    // its structural form (FSpec FR-412), while the claim locus holds index
    // segments (FSpec FR-322). The checker reads that document itself,
    // unchanged.
    assert_eq!(
        certificate["identity"], item["certificate"]["identity"],
        "{item}"
    );
    assert!(certificate["identity"]["model"].is_string(), "{item}");
    let identity_path = certificate["identity"]["node_id"]["path"]
        .as_array()
        .unwrap();
    assert!(
        identity_path
            .iter()
            .any(|segment| segment.get("package").is_some()),
        "{item}"
    );
    assert!(
        identity_path
            .iter()
            .all(|segment| segment.get("node").is_none()),
        "{item}"
    );
    assert!(
        item["request"]["claim"]["node"]["path"]
            .as_array()
            .unwrap()
            .iter()
            .any(|segment| segment.get("node").is_some()),
        "{item}"
    );
    checker_request["certificate"] = json!(certificate_text);
    let mut unnamed = checker_request.clone();
    let (code, result) = run(&unnamed, &[]);
    assert_ne!(
        code, 0,
        "an item naming no model is not the certified claim: {result}"
    );
    unnamed["item"]["model"] = certificate["identity"]["model"].clone();
    checker_request = unnamed;
    let (code, result) = run(&checker_request, &[]);
    assert_eq!(code, 0, "{result}");
    assert_eq!(result["status"], "accepted");
    assert_eq!(
        result["value"],
        json!({"numerator":"24", "denominator":"25"})
    );
    let mut held = certificate.clone();
    held["identity"]["node_id"] = item["request"]["claim"]["node"].clone();
    checker_request["certificate"] = json!(serde_json::to_string(&held).unwrap());
    // A certificate identity is the structural id.
    assert_refused(&checker_request, &ProbabilityDocumentError::Malformed);
}

/// FR-621-AC-16: the `ratio` certificate analyze writes for a workload
/// quantile claim, and for an `on each` claim, is accepted unchanged by the
/// separate checker, and refused when a part's identity names another model.
#[trace("TC-3154", "FR-621-AC-16")]
#[test]
fn held_ratio_certificates_check_independently() {
    // A finite-horizon quantile reads the event-position profile.
    let quantile = "\nprobabilistic Likely using ev on M over (m: M::Msg) under Even on origin { quantile 0.5 of (steps from holds(true) until holds(m.delivered) within 4) <= 3 }\n";
    let event_position = SOURCE.replacen(
        "profile inf = ",
        "profile ev = \"filament.temporal.event-position.false-extension/v1\";\nprofile inf = ",
        1,
    );
    let on_each = "\nprobabilistic Likely using inf on M under Even on each (k: M::Msg) when (not k.delivered) { probability >= rational(9, 10) [ eventually holds(k.delivered) ] }\n";
    for (name, source) in [
        ("quantile-ratio", format!("{event_position}{quantile}")),
        ("on-each-ratio", format!("{SOURCE}{on_each}")),
    ] {
        let item = analyzed_item(name, &source);
        let certificate = &item["certificate"]["document"];
        assert_eq!(certificate["conditional"]["mode"], "ratio", "{item}");
        let model = certificate["identity"]["model"].as_str().expect("a model");
        for part in ["numerator", "denominator"] {
            assert_eq!(
                certificate["conditional"][part]["identity"], certificate["identity"],
                "{item}"
            );
        }
        let named = claim_under(&source, model);
        let mut request = source_request(&source, &named, certificate.to_string());
        let (code, result) = run(&request, &[]);
        assert_eq!(code, 0, "{name}: {result}");
        assert_eq!(result["status"], "accepted", "{name}: {result}");
        for part in ["numerator", "denominator"] {
            let mut foreign = certificate.clone();
            foreign["conditional"][part]["identity"]["model"] = json!("foreign-model");
            request["certificate"] = json!(foreign.to_string());
            assert_refused(&request, &ProbabilityDocumentError::IdentityMismatch);
        }
    }
}

/// FR-621-AC-16, FR-282-AC-12: a certificate whose identity nests far past
/// any thread stack's recursion depth is read and refused as another claim's.
#[trace("TC-3154", "FR-621-AC-16")]
#[test]
fn a_hostile_depth_certificate_identity_is_refused() {
    const DEPTH: usize = 50_000;
    let source = format!("{SOURCE}{CLAIM}");
    let item = analyzed_item("hostile-depth", &source);
    let mut certificate = item["certificate"]["document"].clone();
    let model = certificate["identity"]["model"]
        .as_str()
        .expect("a model")
        .to_owned();
    // The identity is spliced in as text: a JSON value this deep cannot be
    // built or written by recursion.
    certificate["identity"]["node_id"] = json!("hostile");
    let open = r#"{"ordinal":0,"package":"own","path":["application","#.repeat(DEPTH);
    let leaf = r#"{"ordinal":0,"package":"own","path":["leaf"]}"#;
    let hostile = format!("{open}{leaf}{}", "]}".repeat(DEPTH));
    let text = certificate.to_string().replace(r#""hostile""#, &hostile);
    let named = claim_under(&source, &model);
    let mut request = source_request(&source, &named, text);
    request["limits"]["bytes"] = json!(16_000_000);
    request["limits"]["storage_bytes"] = json!(256_000_000);
    // The hostile identity is past the default text ceiling; admit it, so the
    // identity check is what refuses.
    request["limits"]["stages"]["value.text_input_bytes"] = json!(4_000_000);
    request["limits"]["stages"]["value.text_scalars"] = json!(4_000_000);
    assert_refused(&request, &ProbabilityDocumentError::IdentityMismatch);
}

#[trace("TC-764", "FR-282-AC-1", "FR-282-AC-2", "FR-282-AC-11", "FR-201-AC-10")]
#[test]
fn a_fresh_checker_refuses_altered_values_objectives_identities_ranks_and_provisions() {
    let original = proof_request(CLAIM);
    let mut cases = Vec::new();
    let mut changed = original.clone();
    change_certificate(&mut changed, |document| {
        document["values"][0]["value"] = json!({"numerator":"1", "denominator":"2"});
    });
    cases.push(changed);
    let mut changed = original.clone();
    change_certificate(&mut changed, |document| {
        document["objective"]["targets"] = json!([]);
    });
    cases.push(changed);
    let mut changed = original.clone();
    change_certificate(&mut changed, |document| {
        document["objective"]["optimization"] = json!("maximum");
    });
    cases.push(changed);
    let mut changed = original.clone();
    change_certificate(&mut changed, |document| {
        document["identity"]["ordinal"] = json!(1);
    });
    cases.push(changed);
    let mut changed = original.clone();
    changed["item"]["ordinal"] = json!(1);
    change_certificate(&mut changed, |document| {
        document["identity"]["ordinal"] = json!(1);
    });
    cases.push(changed);
    let mut changed = original.clone();
    changed["item"]["model"] = json!("foreign-model");
    change_certificate(&mut changed, |document| {
        document["identity"]["model"] = json!("foreign-model");
    });
    cases.push(changed);
    let mut changed = original.clone();
    change_certificate(&mut changed, |document| {
        for row in document["ranking"].as_array_mut().unwrap() {
            row["rank"] = json!(0);
        }
    });
    cases.push(changed);
    let mut changed = original.clone();
    changed["byte_provision"] = json!([]);
    cases.push(changed);
    let mut changed = original.clone();
    changed["documents"] = json!([DOMAIN]);
    cases.push(changed);
    let mut changed = original.clone();
    changed["source"]["content"] = json!("different admitted source");
    cases.push(changed);
    let mut changed = original.clone();
    change_certificate(&mut changed, |document| {
        alter_keys(document, |key| {
            key[1] = Value::Null;
        })
    });
    cases.push(changed);
    let mut changed = original.clone();
    change_certificate(&mut changed, |document| {
        alter_keys(document, |key| {
            key[1]["identity"] = json!("foreign-object");
        })
    });
    cases.push(changed);
    let mut changed = original.clone();
    change_certificate(&mut changed, |document| {
        alter_keys(document, |key| {
            key[5] = json!("foreign-monitor");
        })
    });
    cases.push(changed);
    let mut changed = original.clone();
    change_certificate(&mut changed, |document| {
        document["ranking"].as_array_mut().unwrap().remove(0);
    });
    cases.push(changed);
    for request in cases {
        let (code, result) = run(&request, &[]);
        assert_ne!(code, 0, "corrupted evidence must not pass: {result}");
        assert_ne!(result["status"], "accepted");
        assert!(result.get("value").is_none());
    }
}

#[trace("TC-764", "FR-201-AC-10", "FR-282-AC-11")]
#[test]
fn rank_rejections_use_the_shared_rule_and_state_or_member_locus() {
    let original = proof_request(CLAIM);
    let mut missing = original.clone();
    let mut removed = None;
    change_certificate(&mut missing, |document| {
        let state = document["values"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| {
                row["value"]["numerator"] != json!("0")
                    && row["value"]["numerator"] != row["value"]["denominator"]
            })
            .unwrap()["state"]
            .clone();
        document["ranking"]
            .as_array_mut()
            .unwrap()
            .retain(|row| row["state"] != state);
        removed = Some(state);
    });
    let (code, result) = run(&missing, &[]);
    assert_eq!(code, 1, "{result}");
    assert_eq!(result["rule"], "rank-missing");
    assert_eq!(result["at"]["product_key"], removed.unwrap());
    let mut broken = original.clone();
    change_certificate(&mut broken, |document| {
        for row in document["ranking"].as_array_mut().unwrap() {
            row["rank"] = json!(0);
        }
    });
    let (code, result) = run(&broken, &[]);
    assert_eq!(code, 1, "{result}");
    assert_eq!(result["rule"], "rank-broken");
    assert!(result["at"].get("product_key").is_some());
    let mut absent = original;
    change_certificate(&mut absent, |document| {
        document.as_object_mut().unwrap().remove("ranking");
    });
    let (code, result) = run(&absent, &[]);
    assert_eq!(code, 1, "{result}");
    assert_eq!(result["rule"], "malformed");
    assert_eq!(result["at"], json!({"member":"ranking"}));
}

#[trace("TC-764", "FR-201-AC-11", "FR-282-AC-1", "FR-282-AC-12")]
#[test]
fn child_limits_and_cancellation_produce_no_truth_value() {
    let original = proof_request(CLAIM);
    for name in [
        "bytes",
        "storage_bytes",
        "states",
        "edges",
        "scalar_bits",
        "expansion",
    ] {
        let mut request = original.clone();
        request["limits"][name] = json!(0);
        let (code, result) = run(&request, &[]);
        assert_ne!(code, 0, "{name}: {result}");
        assert_ne!(result["status"], "accepted");
        assert!(result.get("value").is_none());
    }
    for setting in [
        "s1.input_bytes",
        "s1.tokens",
        "s1.nodes",
        "exact_prob.max_state_edge_visits",
    ] {
        let mut request = original.clone();
        request["limits"]["stages"][setting] = json!(0);
        let (code, result) = run(&request, &[]);
        assert_ne!(code, 0, "{setting}: {result}");
        assert!(result.get("value").is_none());
    }
    let (code, result) = run(&original, &["--cancel"]);
    assert_ne!(code, 0, "{result}");
    assert!(result.get("value").is_none());
    let (code, result) = run(&original, &["--max-input-bytes", "1"]);
    assert_ne!(code, 0, "{result}");
    assert!(result.get("value").is_none());
}

#[trace("TC-764", "FR-282-AC-12")]
#[test]
fn exact_byte_ceilings_retain_the_actual_offered_lengths() {
    let original = proof_request(CLAIM);
    let mut request = original.clone();
    let certificate_bytes = request["certificate"].as_str().unwrap().len();
    request["limits"]["bytes"] = json!(certificate_bytes - 1);
    let (code, result) = run(&request, &[]);
    assert_eq!(code, 2);
    assert_eq!(
        result["limit"],
        json!({"setting":"certificate_check.max_certificate_bytes", "bound":certificate_bytes - 1, "actual":certificate_bytes})
    );
    let mut request = original.clone();
    let source_bytes = request["source"]["content"].as_str().unwrap().len();
    request["limits"]["stages"]["s1.input_bytes"] = json!(source_bytes - 1);
    let (code, result) = run(&request, &[]);
    assert_eq!(code, 2);
    assert_eq!(
        result["limit"],
        json!({"setting":"s1.input_bytes", "bound":source_bytes - 1, "actual":source_bytes})
    );
    let mut request = original;
    request["limits"]["storage_bytes"] = json!(0);
    let (code, result) = run(&request, &[]);
    assert_eq!(code, 2);
    assert_eq!(
        result["limit"]["setting"],
        "certificate_check.max_working_bytes"
    );
    assert_eq!(result["limit"]["bound"], 0);
    assert!(result["limit"]["actual"].as_u64().unwrap() > 0);
}

#[trace("FR-196-AC-6", "FR-201-AC-9", "FR-282-AC-11")]
#[test]
fn real_model_keys_embed_parsed_forms_and_refuse_inner_base64_transport() {
    let original = proof_request(CLAIM);
    let document: Value = serde_json::from_str(original["certificate"].as_str().unwrap()).unwrap();
    for row in document["values"].as_array().unwrap() {
        let bytes = base64::engine::general_purpose::URL_SAFE_NO_PAD
            .decode(row["state"].as_str().unwrap())
            .unwrap();
        let key: Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(key[4][0], "filament.simulation.state-key/v1");
        assert_eq!(key[4][1]["type"], "simulation-state");
        assert_eq!(key[4][1].as_object().unwrap().len(), 8);
        assert_eq!(
            &key.as_array().unwrap()[5..],
            &[Value::Null, Value::Null, Value::Null]
        );
    }
    assert_eq!(run(&original, &[]).0, 0);
    let mut old = original.clone();
    change_certificate(&mut old, |document| {
        alter_keys(document, |key| {
            key[4] = json!(base64::engine::general_purpose::URL_SAFE_NO_PAD
                .encode(serde_json::to_vec(&key[4][1]).unwrap()));
        })
    });
    let (code, result) = run(&old, &[]);
    assert_ne!(
        code, 0,
        "the invalid inner base64 model transport must refuse: {result}"
    );
    assert_ne!(result["status"], "accepted");
}

#[trace("TC-1401", "FR-201-AC-29")]
#[test]
fn long_run_terminal_components_round_trip_through_an_independent_source_process() {
    let claim = "\nprobabilistic Likely using inf on M over (m: M::Msg) under Even on origin { long_run_fraction holds(m.delivered) >= rational(391,400) }\n";
    let request = proof_request(claim);
    let (code, result) = run(&request, &[]);
    assert_eq!(code, 0, "{result}");
    assert_eq!(result["status"], "accepted");
    let document: Value = serde_json::from_str(request["certificate"].as_str().unwrap()).unwrap();
    assert_eq!(document["kind"], "long-run");
    assert!(document["components"].as_array().unwrap().len() >= 2);
    for mutation in 0..4 {
        let mut bad = request.clone();
        change_certificate(&mut bad, |document| match mutation {
            0 => {
                document.as_object_mut().unwrap().remove("components");
            }
            1 => {
                document["components"][0]["gain"]["numerator"] = json!("77");
            }
            2 => {
                let components = document["components"].as_array_mut().unwrap();
                components.push(components[0].clone());
            }
            _ => {
                document["objective"]["predicate_states"] = json!([]);
            }
        });
        let (code, result) = run(&bad, &[]);
        assert_ne!(code, 0, "mutation {mutation}: {result}");
        assert_ne!(result["status"], "accepted");
    }
}

const LONG_RUN: &str = "\nprobabilistic Likely using inf on M over (m: M::Msg) under Even on origin { long_run_fraction holds(m.delivered) >= rational(1,2) }\n";

fn recurrent_long_run_request() -> Value {
    let source = SOURCE
        .replace("not self.delivered and self.attempts < 2", "true")
        .replace(
            "self.attempts - pre(self.attempts) = 1",
            "self.attempts = 0",
        )
        .replace(
            "terminal Stop using v on M when { self.delivered or self.attempts = 2 };\n",
            "",
        );
    assert!(!source.contains("terminal Stop"));
    proof_source_request(&format!("{source}{LONG_RUN}"), |_, _, _, _, _| {})
}

fn decoder_limits() -> ProbabilityDocumentLimits {
    ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 8_000_000,
        states: 100,
        edges: 1000,
        scalar_bits: 128,
        state_edge_visits: fsl_replay::ExactProbLimits::default().max_state_edge_visits,
    }
}

#[trace("TC-1401", "FR-201-AC-29")]
#[test]
fn long_run_noncanonical_json_rationals_and_key_encodings_are_refused() {
    use fsl_replay::{read_long_run_probability_certificate, ProbabilityDocumentError as Error};
    let original = proof_request(LONG_RUN);
    let certificate = original["certificate"].as_str().unwrap();
    let mut cases = vec![
        (
            "JSON whitespace",
            format!(" {certificate}"),
            Error::Noncanonical,
        ),
        (
            "malformed JSON",
            certificate[..certificate.len() - 1].to_owned(),
            Error::Malformed,
        ),
        (
            "duplicate JSON member",
            format!("{{\"kind\":\"long-run\",{}", &certificate[1..]),
            Error::Malformed,
        ),
    ];
    for (name, numerator, denominator) in [
        ("leading-zero integer", "00", "1"),
        ("nonreduced rational", "2", "2"),
        ("zero denominator", "1", "0"),
    ] {
        let mut request = original.clone();
        change_certificate(&mut request, |document| {
            document["values"][0]["value"] =
                json!({"numerator":numerator,"denominator":denominator});
        });
        cases.push((
            name,
            request["certificate"].as_str().unwrap().to_owned(),
            Error::Malformed,
        ));
    }
    for noncanonical_key in [false, true] {
        let mut request = original.clone();
        change_certificate(&mut request, |document| {
            let key = document["values"][0]["state"].as_str().unwrap();
            document["values"][0]["state"] = if noncanonical_key {
                let mut bytes = base64::engine::general_purpose::URL_SAFE_NO_PAD
                    .decode(key)
                    .unwrap();
                bytes.push(b' ');
                json!(base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(bytes))
            } else {
                json!(format!("{key}="))
            };
        });
        cases.push((
            if noncanonical_key {
                "noncanonical key JSON"
            } else {
                "padded key base64"
            },
            request["certificate"].as_str().unwrap().to_owned(),
            if noncanonical_key {
                Error::Noncanonical
            } else {
                Error::Malformed
            },
        ));
    }
    for (name, certificate, expected) in cases {
        let actual = read_long_run_probability_certificate(
            certificate.as_bytes(),
            decoder_limits(),
            &Cancel::new(),
        );
        assert!(
            matches!(
                (expected, actual),
                (Error::Noncanonical, Err(Error::Noncanonical))
                    | (Error::Malformed, Err(Error::Malformed))
            ),
            "{name}: the reader preserves the named typed refusal"
        );
        let mut request = original.clone();
        request["certificate"] = json!(certificate);
        let (code, result) = run(&request, &[]);
        assert_eq!(code, 2, "{name}: {result}");
        assert_eq!(result["status"], "refused", "{name}: {result}");
        assert!(result.get("value").is_none());
    }
    let (code, result) = run(&original, &[]);
    assert_eq!(code, 0, "{result}");
    assert_eq!(result["status"], "accepted");
}

#[trace("TC-1401", "FR-201-AC-29")]
#[test]
fn long_run_missing_duplicate_and_out_of_order_rows_have_member_rejections() {
    let original = proof_request(LONG_RUN);
    for member in ["values", "bias", "gain", "value"] {
        let mut request = original.clone();
        change_certificate(&mut request, |document| {
            if member == "values" {
                document.as_object_mut().unwrap().remove(member);
            } else {
                document["components"][0]
                    .as_object_mut()
                    .unwrap()
                    .remove(member);
            }
        });
        let (code, result) = run(&request, &[]);
        assert_eq!(code, 1, "missing {member}: {result}");
        assert_eq!(result["status"], "rejected");
        assert_eq!(result["rule"], "malformed");
        assert_eq!(
            result["at"],
            json!({"member":if member=="values" {"values"}else{"components"}})
        );
    }
    let recurrent = recurrent_long_run_request();
    for rows in ["values", "bias", "components"] {
        let baseline = if rows == "bias" {
            &recurrent
        } else {
            &original
        };
        for duplicate in [false, true] {
            let mut request = baseline.clone();
            change_certificate(&mut request, |document| {
                let array = match rows {
                    "values" => document["values"].as_array_mut().unwrap(),
                    "bias" => document["components"][0]["bias"].as_array_mut().unwrap(),
                    "components" => document["components"].as_array_mut().unwrap(),
                    _ => unreachable!(),
                };
                assert!(
                    array.len() >= 2,
                    "the {rows} ordering case must compare distinct rows"
                );
                if duplicate {
                    array.insert(1, array[0].clone());
                } else {
                    array.reverse();
                }
            });
            let (code, result) = run(&request, &[]);
            assert_eq!(code, 1, "{rows} duplicate={duplicate}: {result}");
            assert_eq!(result["status"], "rejected");
            assert_eq!(result["rule"], "malformed");
            assert_eq!(
                result["at"],
                json!({"member":if rows=="values" {"values"}else{"components"}})
            );
        }
    }
    for baseline in [&original, &recurrent] {
        let (code, result) = run(baseline, &[]);
        assert_eq!(code, 0, "{result}");
        assert_eq!(result["status"], "accepted");
    }
}

fn alter_long_run_keys(document: &mut Value, change: impl Fn(&mut Value)) {
    let alter = |text: &mut Value| {
        let bytes = base64::engine::general_purpose::URL_SAFE_NO_PAD
            .decode(text.as_str().unwrap())
            .unwrap();
        let mut key: Value = serde_json::from_slice(&bytes).unwrap();
        change(&mut key);
        *text = json!(base64::engine::general_purpose::URL_SAFE_NO_PAD
            .encode(serde_json::to_vec(&key).unwrap()));
    };
    for row in document["values"].as_array_mut().unwrap() {
        alter(&mut row["state"]);
    }
    for component in document["components"].as_array_mut().unwrap() {
        for row in component["bias"].as_array_mut().unwrap() {
            alter(&mut row["state"]);
        }
    }
    for key in document["objective"]["predicate_states"]
        .as_array_mut()
        .unwrap()
    {
        alter(key);
    }
}

#[trace("TC-1401", "FR-201-AC-29")]
#[test]
fn long_run_foreign_and_model_only_keys_cannot_alias_the_checked_subject() {
    use fsl_replay::{read_long_run_probability_certificate, ProbabilityDocumentError as Error};
    let original = proof_request_with(LONG_RUN, |subject, claims, item, bytes, limits| {
        let original: Value = serde_json::from_slice(bytes).unwrap();
        for shape in [
            "foreign binding",
            "absent binding",
            "stale model-only key",
            "changed predicate set",
        ] {
            let mut document = original.clone();
            if shape == "changed predicate set" {
                assert!(!document["objective"]["predicate_states"]
                    .as_array()
                    .unwrap()
                    .is_empty());
                document["objective"]["predicate_states"] = json!([]);
            } else {
                alter_long_run_keys(&mut document, |key| match shape {
                    "foreign binding" => {
                        assert!(key[1].get("identity").is_some());
                        key[1]["identity"] = json!("foreign-instance");
                    }
                    "absent binding" => key[1] = Value::Null,
                    "stale model-only key" => {
                        key.as_array_mut().unwrap().remove(1);
                    }
                    _ => unreachable!(),
                });
            }
            let bytes = serde_json::to_vec(&document).unwrap();
            if shape == "stale model-only key" {
                assert!(matches!(
                    read_long_run_probability_certificate(&bytes, limits, &Cancel::new()),
                    Err(Error::Unsupported)
                ));
            } else {
                assert!(
                    read_long_run_probability_certificate(&bytes, limits, &Cancel::new()).is_ok(),
                    "{shape} must reach semantic checking"
                );
                assert!(
                    matches!(
                        subject.check_document(claims, item, &bytes, limits, &Cancel::new()),
                        Err(Error::ObjectiveMismatch)
                    ),
                    "{shape}"
                );
            }
        }
    });
    for shape in [
        "foreign binding",
        "absent binding",
        "stale model-only key",
        "changed predicate set",
    ] {
        let mut request = original.clone();
        change_certificate(&mut request, |document| {
            if shape == "changed predicate set" {
                document["objective"]["predicate_states"] = json!([]);
            } else {
                alter_long_run_keys(document, |key| match shape {
                    "foreign binding" => key[1]["identity"] = json!("foreign-instance"),
                    "absent binding" => key[1] = Value::Null,
                    "stale model-only key" => {
                        key.as_array_mut().unwrap().remove(1);
                    }
                    _ => unreachable!(),
                });
            }
        });
        let (code, result) = run(&request, &[]);
        assert_eq!(code, 2, "{shape}: {result}");
        assert_eq!(
            result["status"],
            if shape == "stale model-only key" {
                "unsupported"
            } else {
                "refused"
            },
            "{shape}: {result}"
        );
        assert!(result.get("value").is_none());
    }
    let (code, result) = run(&original, &[]);
    assert_eq!(code, 0, "{result}");
    assert_eq!(result["status"], "accepted");
}

fn weighted_long_run_request() -> Value {
    let source = SOURCE
        .replace("not self.delivered and self.attempts < 2", "true")
        .replace(
            "self.attempts - pre(self.attempts) = 1",
            "self.attempts = 0",
        )
        .replace(
            "terminal Stop using v on M when { self.delivered or self.attempts = 2 };\n",
            "",
        )
        .replace(
            "reward cost on Msg::send_b = 1;",
            "reward cost on Msg::send_b = 3;",
        );
    proof_source_request(&format!("{source}\nprobabilistic Likely using inf on M over (m: M::Msg) under Even on origin {{ long_run_fraction holds(m.delivered) weighted by cost >= rational(1,2) }}\n"), |_,_,_,_,_| {})
}

#[trace("TC-1402", "FR-201-AC-31", "FR-201-AC-33")]
#[test]
fn weighted_long_run_round_trip_and_members_cross_actual_source_process() {
    let request = weighted_long_run_request();
    let (code, result) = run(&request, &[]);
    assert_eq!(code, 0, "{result}");
    assert_eq!(result["status"], "accepted");
    let document: Value = serde_json::from_str(request["certificate"].as_str().unwrap()).unwrap();
    assert_eq!(
        document["objective"]["profile"],
        "filament.probability-objective/dtmc-weighted-long-run/v1"
    );
    // The step's reward labels the CURRENT state, not its destination. Weighting
    // the destination would give33/40, instead of the original-chain17/20.
    assert_eq!(
        document["components"][0]["value"],
        json!({"numerator":"17","denominator":"20"})
    );
    for member in ["values", "bias", "gain", "value"] {
        let mut bad = request.clone();
        change_certificate(&mut bad, |document| {
            if member == "values" {
                document.as_object_mut().unwrap().remove(member);
            } else {
                document["components"][0]
                    .as_object_mut()
                    .unwrap()
                    .remove(member);
            }
        });
        let (code, result) = run(&bad, &[]);
        assert_eq!(code, 1, "{member}: {result}");
        assert_eq!(result["status"], "rejected");
        assert_eq!(result["rule"], "malformed");
        assert_eq!(
            result["at"],
            json!({"member":if member=="values" {"values"} else {"components"}})
        );
    }
    for member in ["values", "bias", "components"] {
        for duplicate in [false, true] {
            if member == "components" && !duplicate {
                continue;
            }
            let mut bad = request.clone();
            change_certificate(&mut bad, |document| {
                let rows = match member {
                    "values" => document["values"].as_array_mut().unwrap(),
                    "bias" => document["components"][0]["bias"].as_array_mut().unwrap(),
                    _ => document["components"].as_array_mut().unwrap(),
                };
                if duplicate {
                    rows.insert(1, rows[0].clone());
                } else {
                    assert!(rows.len() > 1);
                    rows.reverse();
                }
            });
            let (code, result) = run(&bad, &[]);
            assert_eq!(code, 1, "{member}/{duplicate}: {result}");
            assert_eq!(result["rule"], "malformed");
        }
    }
}

#[trace("TC-1402", "FR-201-AC-33", "FR-201-AC-34")]
#[test]
fn weighted_long_run_strict_scalars_keys_and_objectives_refuse_in_fresh_process() {
    let request = weighted_long_run_request();
    for mutation in 0..7 {
        let mut bad = request.clone();
        change_certificate(&mut bad, |document| match mutation {
            0 => {
                document["components"][0]["value"] = json!({"numerator":"34","denominator":"40"});
            }
            1 => {
                document["values"][0]["state"] = json!(format!(
                    "{}=",
                    document["values"][0]["state"].as_str().unwrap()
                ));
            }
            2 => {
                document["objective"]["weight"][1] = json!("foreign");
            }
            3 => {
                document["objective"]
                    .as_object_mut()
                    .unwrap()
                    .remove("unit");
            }
            4 => {
                document["objective"]["predicate_states"] = json!([]);
            }
            5 => {
                document["objective"]["extra"] = json!(true);
            }
            _ => {
                document["identity"]["ordinal"] = json!(99);
            }
        });
        let (code, result) = run(&bad, &[]);
        assert_ne!(code, 0, "mutation{mutation}: {result}");
        assert_ne!(result["status"], "accepted");
        if mutation == 2 || mutation == 4 {
            assert!(
                result["reason"]
                    .as_str()
                    .unwrap()
                    .contains("objective mismatch"),
                "{result}"
            );
        }
        if mutation == 6 {
            assert!(
                result["reason"]
                    .as_str()
                    .unwrap()
                    .contains("conflicting_identity"),
                "{result}"
            );
        }
    }
    for shape in [0, 1] {
        let mut bad = request.clone();
        change_certificate(&mut bad, |document| {
            alter_long_run_keys(document, |key| {
                if shape == 0 {
                    assert!(key[1].get("identity").is_some());
                    key[1]["identity"] = json!("foreign-instance");
                } else {
                    key.as_array_mut().unwrap().remove(1);
                }
            })
        });
        let (code, result) = run(&bad, &[]);
        assert_ne!(code, 0, "shape{shape}: {result}");
        assert_ne!(result["status"], "accepted");
    }
    let mut bad = request.clone();
    bad["certificate"] = json!(format!(" {}", request["certificate"].as_str().unwrap()));
    let (code, result) = run(&bad, &[]);
    assert_ne!(code, 0, "{result}");
    assert_ne!(result["status"], "accepted");
}

#[trace("TC-1402", "FR-201-AC-32", "FR-201-AC-34")]
#[test]
fn weighted_zero_component_certificate_round_trips_in_fresh_process() {
    let source = weighted_long_run_request()["source"]["content"]
        .as_str()
        .unwrap()
        .replace(
            "reward cost on Msg::send_a = 1;",
            "reward cost on Msg::send_a = 0;",
        )
        .replace(
            "reward cost on Msg::send_b = 3;",
            "reward cost on Msg::send_b = 0;",
        );
    let request = proof_source_request(&source, |_, _, _, certificate, _limits| {
        let document: Value = serde_json::from_slice(certificate).unwrap();
        assert!(!document["components"].as_array().unwrap().is_empty());
    });
    let (code, result) = run(&request, &[]);
    assert_eq!(code, 0, "{result}");
    assert_eq!(result["status"], "accepted", "{result}");
}

/// The availability chain over the link domain, `delivered` standing for up:
/// `send_a` fails an up server once in 2000 steps, `send_b` repairs a down one
/// nine times in ten, and both carry `duration` 0.
const ZERO_DURATION_AVAILABILITY: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile inf = "filament.temporal.infinite-trace/v1";
model M = "test/link";
pre Up using v on M::Msg::send_a { self.delivered }
post Ticked using v on M::Msg::send_a { self.attempts = 0 and self.delivered = (not lost) }
pre Down using v on M::Msg::send_b { not self.delivered }
post Repaired using v on M::Msg::send_b { self.attempts = 0 and self.delivered = (not lost) }
random Msg::send_a(lost) ~ { true: 1, false: 1999 };
random Msg::send_b(lost) ~ { true: 1, false: 9 };
reward duration on Msg::send_a = 0;
reward duration on Msg::send_b = 0;
workload Steady on M { weight Msg::send_a = 1; weight Msg::send_b = 1; }
probabilistic Likely using inf on M over (m: M::Msg) under Steady on origin { long_run_fraction holds(m.delivered) weighted by duration >= rational(999,1000) }
"#;

/// FR-199-AC-4 (TC-2177): the checker process accepts the zero-duration
/// availability proof at the unweighted fraction `1800/1801`, and rejects it
/// once the unweighted gain-bias pair is altered.
#[trace("TC-2177", "FR-199-AC-4")]
#[test]
fn zero_duration_availability_certificate_is_checked_in_a_fresh_process() {
    let request = proof_source_request(ZERO_DURATION_AVAILABILITY, |_, _, _, _, _| {});
    let (code, result) = run(&request, &[]);
    assert_eq!(code, 0, "{result}");
    assert_eq!(result["status"], "accepted", "{result}");
    assert_eq!(
        result["value"],
        json!({"numerator":"1800", "denominator":"1801"})
    );

    let mut altered = request;
    change_certificate(&mut altered, |document| {
        let bias = &mut document["components"][0]["bias"][1]["value"];
        let zero = json!({"numerator":"0", "denominator":"1"});
        assert_ne!(*bias, zero);
        *bias = zero;
    });
    let (code, result) = run(&altered, &[]);
    assert_eq!(code, 1, "{result}");
    assert_eq!(result["status"], "rejected", "{result}");
    assert_eq!(result["rule"], "inequality-fails", "{result}");
}
