// SPDX-License-Identifier: AGPL-3.0-or-later
//! Certificate transport in EN-6's actual finite scheduler proof.

use super::*;
use crate::timed_world::{document, ident, wire_field, world, World, DENSE};
use filament_exact::Cancel;
use fsl_eval::simulation::model::{TaskProductSystem, TimedSystem};
use fsl_replay::{
    TaskProductShapeReason, ZoneCertificate, ZoneCertificateWire, ZoneCertificateWireError,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn parameter(name: &str, ty: &str) -> Value {
    let mut field = wire_field(name, ty);
    let identity = ident(&format!("Call/fire/{name}"));
    field["identity"] = json!(identity);
    field["origin"]["generated"]["generatorIdentity"] = json!(identity);
    field["origin"]["generated"]["inputIdentities"] = json!([identity]);
    field
}

fn preempting_release() -> World {
    let mut model: Value = serde_json::from_slice(&document(
        &["x"],
        &[("start", &["phase"]), ("fire", &["phase"])],
    ))
    .unwrap();
    model["types"][1]["operations"][1]["params"] = json!([
        parameter("age", "ix://filament/native/Clock"),
        parameter("gate", "ix://filament/native/Boolean"),
    ]);
    world(
        model.to_string().as_bytes(),
        "",
        &format!(
            r#"{DENSE}
pre Begin using v on M::Call::start {{ self.phase = 0 }}
post Begun using v on M::Call::start {{ self.phase = 1 }}
pre Ready using v on M::Call::fire {{ self.phase = 1 and gate and age >= 0 ms }}
post Fired using v on M::Call::fire {{ self.phase = 2 }}
taskset S {{
    task a sporadic 3 ms deadline 3 ms bcet 1 ms wcet 1 ms priority 2 lo;
    task b sporadic 3 ms deadline 3 ms bcet 1 ms wcet 1 ms priority 1 lo;
}}
release S.a on M::Call::start;
release S.b on M::Call::fire;
schedulable SFp on S under fixed_priority;
"#
        ),
    )
}

#[trace("FSpec-FR-418-AC-23")]
#[test]
fn finite_product_keeps_declared_clock_order() {
    let world = preempting_release();
    let checked_claim = &world.package.checked().task_sets().claims()[0];
    let system = world.system();
    let cancel = Cancel::new();
    let root = crate::test_context::TestRoot::with_cancel(&cancel);
    let mut exec = root.exec();
    let claim = fsl_semantics::source::schedule_claim_occurrence(
        checked_claim,
        exec.bounds(),
        exec.builder(),
    )
    .expect("the fixture claim occurrence fits execution bounds")
    .expect("the fixture has a checked claim occurrence");
    let product = TaskProductSystem::new(
        TimedSystem::new(&system, "M", &exec).unwrap(),
        "SFp",
        &exec,
    )
    .unwrap();
    let mut accounting = ItemAccounting::new(RequestIndex::new(0), AccountingSettlement::Result);
    let mut bounds = super::super::EngineBounds::default();
    assert!(bounds.set(Setting::ZoneCheckMaxCheckWork, 100_000_000));
    let proof = prove(
        &product,
        world.request(),
        TaskProofClaim {
            model: "M",
            checked_claim,
            claim: &claim,
        },
        bounds,
        &cancel,
        &mut exec,
        &mut accounting,
    );
    assert!(
        matches!(
            proof.verdict,
            ProofVerdict::Checked(fsl_replay::ZoneCertificateVerdict::Accepted)
        ),
        "{:?}",
        proof.verdict
    );
    let wire = proof.certificate.expect("accepted scheduler certificate");
    assert_eq!(
        wire["task_product"]["time_progress"]["method"],
        "closed-finite-product/v1"
    );
    assert_eq!(wire["bounds"], json!([]));
    let activation = wire["edges"]
        .as_array()
        .unwrap()
        .iter()
        .position(|edge| {
            let template = &edge["transition"];
            template["action"] == "activate" && template["task"] == "b"
        })
        .expect("the mixed operation activates b");
    let subtraction = wire["task_product"]["subtractions"]
        .as_array()
        .unwrap()
        .iter()
        .position(|row| row["transition"]["task"] == "b")
        .expect("b can preempt a");
    for path in [
        format!("/edges/{activation}/transition/release/arguments"),
        format!("/edges/{activation}/transition/source_transition/arguments"),
        format!("/task_product/subtractions/{subtraction}/transition/release/arguments"),
    ] {
        let mut grouped = wire.clone();
        let arguments = grouped.pointer_mut(&path).unwrap().as_array_mut().unwrap();
        assert_eq!(arguments[0]["type"], "clock_place", "{path}");
        assert_eq!(
            arguments[1],
            json!({"type":"boolean", "value":true}),
            "{path}"
        );
        arguments.swap(0, 1);
        let read = ZoneCertificate::from_wire_with_source(
            &grouped,
            claim.clone(),
            product.source(),
            &exec,
        );
        assert!(
            matches!(&read, Err(ZoneCertificateWireError::Shape(error))
            if error.reason == TaskProductShapeReason::NotCanonical
                && error.pointer == format!("{path}/0")),
            "{path}: {read:?}"
        );
    }
}
