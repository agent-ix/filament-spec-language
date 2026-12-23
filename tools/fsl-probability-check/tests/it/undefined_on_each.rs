// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-875: undefined guard and target paths are independently replayed in a
//! separate `fsl-probability-check` process.

use filament_checked::key::DeclarationKey;
use filament_exact::Cancel;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_analyze::exact_probabilistic::{ExactProbLimits, ProductRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, PopulationUniverse,
};
use fsl_foundation::RequestIndex;
use fsl_replay::spine::SpineLimits;
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const DOMAIN: &[u8] = include_bytes!("../fixtures/link.semantic-ir.json");
const SNAPSHOT: &[u8] = include_bytes!("../fixtures/link.snapshot.json");
const SOURCE: &str = include_str!("../fixtures/link.native");

fn request(
    guard: &str,
    target: &str,
    name: &str,
) -> Result<Value, fsl_foundation::stop_record::StopRecord> {
    let source = format!(
        "{}\nfunction q using v(x: Integer): Integer pure {{ 1 div x }}\n\
         probabilistic E using inf on M under Even on each (k: M::Msg) when ({guard}) \
         {{ probability >= rational(9, 10) [ eventually holds({target}) ] }}\n",
        SOURCE.replace(
            "profile inf = \"filament.temporal.infinite-trace/v1\";",
            "profile inf = \"filament.temporal.infinite-trace/v1\";\nprofile d = \"filament.value.integer-division.euclidean/v1\";",
        )
    );
    let (checked, packages) = super::bounded::compile_kernel_source_with(&source, DOMAIN);
    let claim = super::bounded::claim_named(checked.package().checker_record(), "E");
    let item = fsl_package::ObligationIdentity::from_claim_occurrence(
        claim.claim().occurrence().expect("claim occurrence"),
    )
    .expect("claim identity");
    let snapshot: Value = serde_json::from_slice(SNAPSHOT).expect("snapshot");
    let limits = SpineLimits::default();
    let document = DocumentRef {
        authority: "test".to_owned(),
        identity: "s0".to_owned(),
    };
    let snapshots = [(document.clone(), SNAPSHOT.to_vec())]
        .into_iter()
        .collect();
    let simulation = ModelSimulationRequest {
        input: ModelCheckInput::source(checked.package()),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![document],
        universes: vec![PopulationUniverse {
            population: DeclarationKey {
                package: snapshot["model"]["identity"].as_str().unwrap().to_owned(),
                node: snapshot["populations"][0]["population"]
                    .as_str()
                    .unwrap()
                    .to_owned(),
            },
            keys: vec![snapshot["populations"][0]["objects"][0]["key"]
                .as_str()
                .unwrap()
                .to_owned()],
        }],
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
    let cancel = Cancel::new();
    let mut record = super::bounded::with_route(&cancel, |ctx| {
        analyze_items(
            &Engines::fsl().expect("the exact engine registers"),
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
    .expect("the explicit fixture output owner admits analysis")
    .remove(0);
    let terminal = record.terminal().expect("the on-each claim settles");
    assert!(matches!(
        terminal.value().native_value(),
        fsl_replay::TerminalValue::Refuted
    ));
    let expected_counterexample = match record.probabilistic_counterexample.take() {
        Some(counterexample) => match counterexample.wire {
            Ok(wire) => wire,
            Err(fsl_replay::CounterexampleWireError::Stopped(stop)) => return Err(stop),
            Err(error) => panic!("the analyzer spells its reproduced undefined witness: {error:?}"),
        },
        None => panic!("the analyzer emits a reproduced undefined witness"),
    };
    let request = json!({
        "source": {"authority":"test", "identity":name, "content":source},
        "package_name":"bounded-fixture",
        "item": {
            "node_id": super::bounded::node_id_json(item.node()).map_err(record_stop)?,
            "model": item.model().map(|model| model.as_str()),
            "ordinal": item.ordinal(),
        },
        "byte_provision":[["test",name,source.as_bytes()]],
        "documents":[DOMAIN, SNAPSHOT],
        "initial":[{"authority":"test", "identity":"s0"}],
        "universes":[{
            "population": {"package":"test/link", "node":"ix://test/link/msgs"},
            "keys":[snapshot["populations"][0]["objects"][0]["key"].as_str().unwrap()],
        }],
        "certificate":"",
        "undefined_witness":true,
        "expected_counterexample":expected_counterexample,
        "claim_side":true,
        "limits":{"bytes":1000000,"storage_bytes":8000000,"states":100,"edges":1000,
                   "scalar_bits":128,"expansion":100000,"stages":{}},
    });
    Ok(request)
}

fn assert_replayed(
    guard: &str,
    target: &str,
    name: &str,
) -> Result<(), fsl_foundation::stop_record::StopRecord> {
    let request = request(guard, target, name)?;
    let (code, output) = super::bounded::run(&request);
    assert_eq!(code, 0, "{output}");
    assert_eq!(output["status"], "reproduced", "{output}");
    assert_eq!(output["evidence"], "undefined-path", "{output}");
    assert_eq!(output["instance"], "m", "{output}");
    assert_eq!(output["position"], 0, "{output}");
    Ok(())
}

fn record_stop(stop: filament_exact::Stop) -> fsl_foundation::stop_record::StopRecord {
    fsl_foundation::stop_record::StopRecord::from_kernel(
        stop,
        fsl_foundation::Setting::ModelCheckSpillMemoryCeilingBytes.name(),
    )
    .expect("fixture output encoding reports a common stop")
}

/// FR-875-AC-9: the independent checker re-evaluates the reachable guard.
#[trace("FR-875-AC-9")]
#[test]
fn a_kernel_undefined_on_each_guard_is_replayed_in_another_process(
) -> Result<(), fsl_foundation::stop_record::StopRecord> {
    assert_replayed(
        "q(k.attempts) > 0",
        "k.delivered",
        "bounded-certificate-source",
    )?;
    Ok(())
}

/// FR-875-AC-10: the independent checker re-evaluates the active target.
#[trace("FR-875-AC-10")]
#[test]
fn a_kernel_undefined_on_each_target_is_replayed_in_another_process(
) -> Result<(), fsl_foundation::stop_record::StopRecord> {
    assert_replayed(
        "not k.delivered",
        "q(k.attempts) > 0",
        "bounded-certificate-source",
    )?;
    Ok(())
}

/// FR-875: the checker refuses an analyzer witness that does not match its
/// independently rebuilt checked-subject evidence.
#[trace("FR-875-AC-9", "FR-875-AC-10")]
#[test]
fn a_tampered_on_each_undefined_witness_is_rejected_in_another_process(
) -> Result<(), fsl_foundation::stop_record::StopRecord> {
    let mut request = request(
        "q(k.attempts) > 0",
        "k.delivered",
        "bounded-certificate-source",
    )?;
    request["expected_counterexample"]["instance"]["identity"] = json!("forged");
    let (code, output) = super::bounded::run(&request);
    assert_eq!(code, 1, "{output}");
    assert_eq!(output["status"], "rejected", "{output}");
    assert_eq!(output["reason"], "undefined witness mismatch", "{output}");
    Ok(())
}
