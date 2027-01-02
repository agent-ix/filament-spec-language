// SPDX-License-Identifier: AGPL-3.0-or-later
//! The output rewrite of reference slots, over a package the spine composes.

use crate::reference_codec::ReferenceOutputKind;
use crate::reference_codec::{ReferenceCodecError, ReferenceFailure, ReferenceRuntime};
use crate::spine::reference_codec_tests::with_carrier_codec;
use filament_exact::{Bounds, StorageBudget, StorageClass};
use ix_trace_rs::trace;
use serde_json::{json, Value};

struct Budget {
    bounds: Bounds,
    storage: StorageBudget,
}

impl Budget {
    fn measured() -> Self {
        Self {
            bounds: crate::route::test_bounds(),
            storage: StorageBudget::new(StorageClass::Builder, 10_000_000),
        }
    }

    fn resources(&self) -> crate::reference_budget::ReferenceResources<'_> {
        crate::reference_budget::ReferenceResources::new(&self.bounds, &self.storage)
    }
}

fn native_reference(codec: &crate::ReferenceCodec<'_, '_, '_>) -> Value {
    let ReferenceRuntime::Call(objects) = codec.fixture_runtime() else {
        panic!("the authentic fixture uses its direct-call environment");
    };
    let reference = objects.references().first().expect("fixture reference");
    fsl_eval::simulation::model::value_json(&filament_exact::Value::Reference(reference.clone()))
        .expect("native reference value")
}

#[test]
#[trace("FR-940-AC-61", "FR-267-AC-32")]
#[trace("FSpec-FR-181-AC-21")]
fn backend_output_uses_explicit_identity_conventions_and_identity_only_inspection() {
    with_carrier_codec(|codec| {
        let mut native = native_reference(codec);
        native["identity"] = "6162".into();
        let budget = Budget::measured();
        let mut scope = codec.scope(
            budget.resources(),
            64,
            filament_canonical::Limits::new(1_000_000),
        );
        let text = scope
            .encode_output(&native, ReferenceOutputKind::NativeValue)
            .unwrap();
        let wire = scope
            .encode_output(&native, ReferenceOutputKind::NativeWireValue)
            .unwrap();
        assert_eq!(text["identity"], "36313632");
        assert_eq!(wire["identity"], "6162");
        assert_eq!(text["object_type"], native["object_type"]);
        assert_eq!(wire["object_type"], native["object_type"]);
        assert_eq!(
            scope
                .encode_output(&wire, ReferenceOutputKind::BackendValue)
                .unwrap(),
            wire
        );
        let mut malformed = native;
        malformed["identity"] = "AB".into();
        assert!(
            matches!(scope.encode_output(&malformed, ReferenceOutputKind::NativeWireValue),
            Err(ReferenceCodecError::Refused { reason: ReferenceFailure::InvalidIdentity, pointer })
                if pointer == "/identity")
        );
    });
}

#[test]
#[trace("FR-940-AC-61", "FR-277-AC-14")]
#[trace("FSpec-FR-181-AC-21")]
fn analysis_output_converts_typed_slots_and_preserves_opaque_metadata() {
    with_carrier_codec(|codec| {
        let mut reference = native_reference(codec);
        reference["identity"] = "6162".into();
        let effective_type = reference["object_type"].clone();
        let opaque = json!({"type": "reference", "identity": "not a runtime reference"});
        let input = json!({"kind": "formula", "over_binding": reference,
            "prefix": [{"transition": {"type": "transition", "operation": "tick",
                "receiver": reference, "arguments": [
                    {"type": "json_object", "value": opaque.to_string()},
                    {"type": "option", "value": reference}]} }],
            "loop": [], "metadata": opaque});
        let budget = Budget::measured();
        let actual = codec
            .scope(
                budget.resources(),
                64,
                filament_canonical::Limits::new(1_000_000),
            )
            .encode_output(&input, ReferenceOutputKind::Temporal)
            .unwrap();
        assert_eq!(actual["metadata"], opaque);
        assert_eq!(
            actual["prefix"][0]["transition"]["arguments"][0]["value"],
            opaque.to_string()
        );
        for reference in [
            &actual["over_binding"],
            &actual["prefix"][0]["transition"]["receiver"],
            &actual["prefix"][0]["transition"]["arguments"][1]["value"],
        ] {
            assert_eq!(reference["object_type"], effective_type, "{reference}");
            assert_eq!(reference["identity"], "6162");
        }
        let expected =
            filament_canonical::to_vec(&actual, filament_canonical::Limits::new(1_000_000))
                .unwrap();
        let bytes = u64::try_from(expected.len()).unwrap();
        let exact = Budget::measured();
        assert_eq!(
            codec
                .scope(
                    exact.resources(),
                    64,
                    filament_canonical::Limits::new(bytes)
                )
                .encode_output(&input, ReferenceOutputKind::Temporal)
                .unwrap(),
            actual
        );
        let short = Budget::measured();
        assert!(
            matches!(codec.scope(short.resources(), 64, filament_canonical::Limits::new(bytes - 1))
            .encode_output(&input, ReferenceOutputKind::Temporal),
            Err(ReferenceCodecError::Key { source: fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(limit)), .. })
                if limit.setting() == fsl_foundation::Setting::IdentityInputBytes
                    && limit.configured_bound() == bytes - 1 && limit.actual() == u128::from(bytes))
        );
        let shared = Budget::measured();
        let mut scope = codec.scope(
            shared.resources(),
            64,
            filament_canonical::Limits::new(bytes),
        );
        assert_eq!(
            scope
                .encode_output(&input, ReferenceOutputKind::Temporal)
                .unwrap(),
            actual
        );
        // FR-277: independent top-level calls on a reused scope each apply
        // the byte ceiling.
        assert_eq!(
            scope
                .encode_output(&input, ReferenceOutputKind::Temporal)
                .unwrap(),
            actual
        );
    });
}

#[test]
#[trace("FR-940-AC-61", "FR-277-AC-14")]
#[trace("FSpec-FR-181-AC-21")]
fn proof_basis_converts_all_entry_references_under_one_carrier_limit() {
    with_carrier_codec(|codec| {
        let mut reference = native_reference(codec);
        reference["identity"] = "6162".into();
        let effective_type = reference["object_type"].clone();
        for kind in ["exact-value", "value-bounds"] {
            let entry_value = if kind == "exact-value" {
                json!({"type": "exact", "value": {"numerator": "1", "denominator": "2"}})
            } else {
                json!({"type": "bounds", "lower": {"numerator": "1", "denominator": "2"},
                    "upper": {"numerator": "1", "denominator": "1"}})
            };
            let native = json!({"type": kind, "entries": [
                {"initial": 0, "binding": reference, "instance": null,
                    "value": entry_value, "extremum": null},
                {"initial": 1, "binding": null, "instance": reference,
                    "value": entry_value, "extremum": null}], "reductions": []});
            let original = native.clone();
            let budget = Budget::measured();
            let output = codec
                .scope(
                    budget.resources(),
                    64,
                    filament_canonical::Limits::new(1_000_000),
                )
                .retain_output(&native, ReferenceOutputKind::ProofBasis)
                .unwrap();
            assert_eq!(native, original);
            assert_eq!(output.form()["entries"][0]["value"], entry_value);
            assert_eq!(output.form()["entries"][1]["value"], entry_value);
            for slot in [
                &output.form()["entries"][0]["binding"],
                &output.form()["entries"][1]["instance"],
            ] {
                assert_eq!(slot["object_type"], effective_type, "{slot}");
                assert_eq!(slot["identity"], "6162");
            }
            let bytes = u64::try_from(
                filament_canonical::to_vec(
                    output.form(),
                    filament_canonical::Limits::new(1_000_000),
                )
                .unwrap()
                .len(),
            )
            .unwrap();
            let exact = Budget::measured();
            assert_eq!(
                codec
                    .scope(
                        exact.resources(),
                        64,
                        filament_canonical::Limits::new(bytes)
                    )
                    .retain_output(&native, ReferenceOutputKind::ProofBasis)
                    .unwrap(),
                output
            );
            let short = Budget::measured();
            assert!(matches!(codec.scope(short.resources(), 64,
                filament_canonical::Limits::new(bytes - 1))
                .retain_output(&native, ReferenceOutputKind::ProofBasis),
                Err(ReferenceCodecError::Key { source:
                    fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_foundation::diagnostic::EncodingRefusal::Limit(limit)), .. })
                    if limit.setting() == fsl_foundation::Setting::IdentityInputBytes
                        && limit.actual() == u128::from(bytes)));
        }
    });
}

#[test]
#[trace("FR-940-AC-61", "FR-277-AC-14")]
#[trace("FSpec-FR-181-AC-21")]
fn simulation_and_task_carriers_convert_typed_steps_and_keep_opaque_states() {
    with_carrier_codec(|codec| {
        let mut reference = native_reference(codec);
        reference["identity"] = "6162".into();
        let effective_type = reference["object_type"].clone();
        let transition = json!({"type": "transition", "operation": "tick",
            "receiver": reference, "arguments": []});
        let state = json!({"type": "reference", "identity": "opaque state payload"});
        let trace = json!({"states": [state], "steps": [{"transition": transition}]});
        let budget = Budget::measured();
        let mut scope = codec.scope(
            budget.resources(),
            64,
            filament_canonical::Limits::new(1_000_000),
        );
        let projected = scope
            .convert_output_at(&trace, ReferenceOutputKind::SimulationTrace, "/traces/0")
            .unwrap();
        assert_eq!(
            scope
                .convert_owned_output_at(trace, ReferenceOutputKind::SimulationTrace, "/traces/0")
                .unwrap(),
            projected
        );
        let input = json!({"request_index": 1, "traces": [projected],
            "findings": [{"self": reference}]});
        let item = scope
            .encode_output(&input, ReferenceOutputKind::Simulation)
            .unwrap();
        let bytes = filament_canonical::to_vec(&item, filament_canonical::Limits::new(1_000_000))
            .unwrap()
            .len() as u64;
        let exact = Budget::measured();
        assert_eq!(
            codec
                .scope(
                    exact.resources(),
                    64,
                    filament_canonical::Limits::new(bytes)
                )
                .encode_owned_output(input.clone(), ReferenceOutputKind::Simulation)
                .unwrap(),
            item
        );
        let short = Budget::measured();
        assert!(matches!(
            codec.scope(short.resources(), 64, filament_canonical::Limits::new(bytes - 1))
                .encode_owned_output(input, ReferenceOutputKind::Simulation),
            Err(ReferenceCodecError::Key { source:
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Limit(limit)), .. })
                if limit.setting() == fsl_foundation::Setting::IdentityInputBytes
                    && limit.configured_bound() == bytes - 1 && limit.actual() == u128::from(bytes)
        ));
        assert_eq!(item["traces"][0]["states"][0], state);
        for reference in [
            &item["traces"][0]["steps"][0]["transition"]["receiver"],
            &item["findings"][0]["self"],
        ] {
            assert_eq!(reference["object_type"], effective_type, "{reference}");
            assert_eq!(reference["identity"], "6162");
        }
        let task_step = json!({"type": "task-transition", "action": "release",
            "release": transition, "source_transition": transition});
        let input = json!({"request_index": 1, "backend": "en-6", "counterexample": {
            "prefix": [{"transition": task_step, "post_state": state}], "loop": []}});
        let output = scope
            .encode_output(&input, ReferenceOutputKind::TaskCounterexample)
            .unwrap();
        assert_eq!(output["request_index"], 1);
        assert_eq!(output["counterexample"]["prefix"][0]["post_state"], state);
        for arm in ["release", "source_transition"] {
            let reference = &output["counterexample"]["prefix"][0]["transition"][arm]["receiver"];
            assert_eq!(reference["object_type"], effective_type, "{reference}");
            assert_eq!(reference["identity"], "6162");
        }
    });
}
