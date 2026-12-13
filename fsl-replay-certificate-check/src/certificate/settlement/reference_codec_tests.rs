// SPDX-License-Identifier: AGPL-3.0-or-later
//! The reference codec over certificate carriers.

use crate::certificate::zone_certificate::ZoneCertificateWire;
use crate::reference_codec::tests::Budget;
use crate::reference_codec::{ReferenceCodecError, ReferenceFailure};
use crate::spine::reference_codec_tests::with_carrier_codec;
use crate::TaskTransitionTemplateWire;
use filament_exact::{Cancel, Integer, IntegerDecimalBudget};
use fsl_eval::simulation::model::ModelKeyError;
use ix_trace_rs::trace;

/// Trace: FSpec-FR-181, FSpec-FR-418-AC-11
#[trace("TC-471", "FR-120-AC-40")]
#[test]
fn call_reference_adapter_uses_checked_admission_and_environment() {
    use crate::{reference_fixture, ReferenceCodec};
    use filament_semantic_value::model_transition::ModelTransition;
    use fsl_eval::execution::{PrepareLimits, SuppliedBackends};
    use fsl_package_read::reference_catalog::ReferenceCatalog;
    use fsl_semantics::model::intake::SelectedModels;
    use fsl_semantics::model::observation::{
        admit_current_snapshot, DocumentRef, ObservationLimits,
    };
    use serde_json::json;
    use std::collections::BTreeMap;

    let packages =
        fsl_model_intake::package_input([reference_fixture::DOMAIN_PACKAGE.as_bytes()]).unwrap();
    let source = fsl_foundation::SourceIdentity::new("test", "checked-call-reference");
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = {:?};\nfunction keep using v(x: Config::ConfigVersion): Config::ConfigVersion pure {{ x }}\n",
        reference_fixture::PACKAGE_IDENTITY
    );
    let limits = crate::spine::SpineLimits::default();
    let compiled = crate::spine::compose(
        source,
        "checked-call.native",
        text.as_bytes(),
        &packages,
        &crate::spine::DependencyInput::default(),
        limits,
    )
    .expect("actual function checking and model admission");
    let checked = &compiled.package;
    let models = compiled.models.selected_models();
    let population = "ix://example/config-version/config_history";
    let selected = DocumentRef {
        authority: "test".to_owned(),
        identity: "checked-call-current".to_owned(),
    };
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": selected.authority, "identity": selected.identity},
        "observation": "current", "anchor": {"kind": "handler", "name": "read"},
        "model": {"identity": reference_fixture::PACKAGE_IDENTITY},
        "populations": [{"population": population, "complete": true, "objects": [{
            "key": "雪call", "type": "ix://example/config-version/ConfigVersion",
            "fields": {"versionNumber": {"integer": "2"}, "parent": {"absent": {}}}
        }]}]
    });
    let provisions = BTreeMap::from([(selected.clone(), serde_json::to_vec(&snapshot).unwrap())]);
    let (objects, _) = admit_current_snapshot(
        checked.checker_record().model_inputs(),
        checked.checked().scope().types(),
        &packages,
        limits.model,
        &provisions,
        &selected,
        ObservationLimits::default(),
    )
    .expect("actual call object environment");
    let [native] = objects.references() else {
        panic!("one admitted reference");
    };
    let call = crate::spine::Call::new(
        "keep".to_owned(),
        vec![crate::spine::CallArgument {
            parameter: "x".to_owned(),
            value: filament_exact::Value::Reference(native.clone()),
        }],
        crate::spine::default_accounting(1_000_000),
        filament_semantic_value::supplied_stop::SuppliedLimits::default(),
    );
    let cancel = Cancel::new();
    let outcome = crate::spine::run_compiled(
        &compiled.checked,
        &compiled.models,
        crate::spine::CallSources {
            package_name: checked.checked().package_name(),
            packages: &packages,
            model_limits: limits.model,
        },
        &call,
        &compiled.emitted_unit,
        &objects,
        &SuppliedBackends::default(),
        &PrepareLimits::default(),
        &cancel,
    )
    .expect("direct checked function execution");
    let crate::spine::CallOutcome::Completed(crate::spine::CallValue::Reference(result)) = outcome
    else {
        panic!("a reference-valued completed call");
    };
    assert_eq!(&result, native);
    let mut join_budget = Budget::new(1_000_000, 1_000_000);
    let catalog = ReferenceCatalog::from_checked_call(checked, models, &mut join_budget)
        .expect("genuine checked call catalog");
    assert!(catalog.package().is_none());
    assert!(catalog.model().is_none());
    let codec = ReferenceCodec::for_checked_call(&catalog, checked, models, &objects).unwrap();
    let mut storage = Budget::new(1_000_000, 1_000_000);
    // An erased core work/storage budget cannot be downcast to a model
    // simulation/restoration budget. This is the actual call adapter API.
    let budget: &mut dyn IntegerDecimalBudget = &mut storage;
    let wire = codec
        .encode_reference(&result, budget, &cancel, 64)
        .unwrap();
    assert_eq!(wire["identity"], "e99baa63616c6c");
    assert_eq!(
        codec.restore_reference(&wire, budget, &cancel, 64).unwrap(),
        result
    );
    // A genuine call-admitted reference also crosses both task-template
    // transition arms. This exercises the shared operation adapter and
    // nested refusal pointer rather than constructing catalog evidence.
    let native_text = serde_json::to_string(
        &fsl_eval::simulation::model::value_json(&filament_exact::Value::Reference(result.clone()))
            .unwrap(),
    )
    .unwrap();
    let transition = ModelTransition::new(
        r#"{"node":"ix://test/tasks/Task/keep","package":"test/tasks"}"#.to_owned(),
        Some(native_text.clone()),
        vec![native_text],
        filament_canonical::Limits::new(100000),
    )
    .unwrap();
    let template = crate::TaskTransitionTemplate {
        action: crate::TaskTransitionAction::Release,
        task_set: "tasks".to_owned(),
        task: "task".to_owned(),
        job_rank: 0,
        slot: 0,
        release: transition.clone(),
        source_transition: Some(transition),
        priority: Some(1),
    };
    let mut carrier_budget = Budget::new(10_000_000, 10_000_000);
    let mut carrier = codec.scope(
        &mut carrier_budget,
        &cancel,
        64,
        filament_canonical::Limits::new(100000),
    );
    let mut task_wire = carrier.encode_task_template(&template).unwrap();
    assert_eq!(
        task_wire["release"]["operation"],
        "ix://test/tasks/Task/keep"
    );
    assert_eq!(task_wire["release"]["receiver"], wire);
    assert_eq!(task_wire["source_transition"]["arguments"][0], wire);
    let restored = carrier.restore_task_template(&task_wire).unwrap();
    assert!(template.same_identity(&restored));
    let original_wire = template
        .to_wire()
        .expect("unchanged unscoped source spelling");
    assert!(
        template.same_identity(&crate::TaskTransitionTemplate::from_wire(&original_wire).unwrap())
    );
    task_wire["source_transition"]["arguments"][0]["identity"] = json!("FF");
    assert!(
        matches!(carrier.restore_task_template(&task_wire), Err(ReferenceCodecError::Refused { reason: ReferenceFailure::InvalidIdentity, pointer }) if pointer == "/source_transition/arguments/0/identity")
    );
    // The certificate codec transports this opaque key; this is a carrier
    // roundtrip, not a claim that its graph proves an obligation.
    let key = fsl_eval::simulation::StateKey::from_canonical_bytes(b"null".to_vec());
    let certificate = crate::ZoneCertificate {
        obligation: (),
        scale: filament_exact::Integer::from(1_i64),
        lu_bounds: crate::LuBounds {
            lower: Vec::new(),
            upper: Vec::new(),
        },
        nodes: vec![crate::CertNode {
            state_key: key.clone(),
            automaton_state: 0,
            zone: crate::Zone::zero(1),
            locked: false,
            product: None,
        }],
        edges: vec![
            crate::CertEdge {
                from: 0,
                to: 0,
                transition: Some(template.release.clone()),
                task_transition: None,
                part: None,
                horizon: None,
                silent: None,
            },
            crate::CertEdge {
                from: 0,
                to: 0,
                transition: None,
                task_transition: Some(template),
                part: None,
                horizon: None,
                silent: None,
            },
        ],
        initials: vec![0],
        components: None,
        non_zeno: None,
        divergence: None,
        admitted: None,
        state_graph: None,
        refinement: None,
        task_product: None,
    };
    let certificate_wire = certificate
        .to_wire_with_references(json!({}), None, &mut carrier)
        .unwrap();
    assert_eq!(certificate_wire["edges"][0]["transition"]["receiver"], wire);
    assert_eq!(
        certificate_wire["edges"][1]["transition"]["release"]["receiver"],
        wire
    );
    let (restored_certificate, identity) = crate::ZoneCertificate::from_wire_with_references(
        &certificate_wire,
        (),
        None,
        &mut carrier,
    )
    .unwrap();
    assert_eq!(
        restored_certificate.nodes[0].state_key.as_bytes(),
        key.as_bytes()
    );
    assert_eq!(
        restored_certificate
            .to_wire_with_references(identity, None, &mut carrier)
            .unwrap(),
        certificate_wire
    );
    let mut malformed_certificate = certificate_wire;
    malformed_certificate["edges"][1]["transition"]["release"]["receiver"]["identity"] =
        json!("FF");
    assert!(
        matches!(crate::ZoneCertificate::from_wire_with_references(&malformed_certificate, (), None, &mut carrier), Err(crate::ZoneCertificateReferenceError::Reference(ReferenceCodecError::Refused { reason: ReferenceFailure::InvalidIdentity, pointer })) if pointer == "/edges/1/transition/release/receiver/identity")
    );
    let foreign: SelectedModels = models.clone();
    assert!(matches!(
        ReferenceCodec::for_checked_call(&catalog, checked, &foreign, &objects),
        Err(ReferenceCodecError::Refused {
            reason: ReferenceFailure::ForeignCatalog,
            ..
        })
    ));
    let mut denied = Budget::new(0, 1_000_000);
    assert!(matches!(
        codec.encode_reference(native, &mut denied, &cancel, 64),
        Err(ReferenceCodecError::Key {
            source: ModelKeyError::Denied,
            ..
        })
    ));
    assert_eq!(denied.storage_used, 0);
}

fn assert_complete_carrier_limit(
    codec: &crate::reference_codec::ReferenceCodec<'_, '_, '_>,
    expected: &serde_json::Value,
    mut encode: impl FnMut(
        &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<serde_json::Value, ReferenceCodecError>,
) {
    let bytes = filament_canonical::to_vec(expected, filament_canonical::Limits::new(u64::MAX))
        .expect("independent complete wire oracle");
    let size = u64::try_from(bytes.len()).unwrap();
    let cancel = Cancel::new();
    let mut exact = Budget::new(10_000_000, 10_000_000);
    let mut scope = codec.scope(
        &mut exact,
        &cancel,
        64,
        filament_canonical::Limits::new(size),
    );
    for _ in 0..2 {
        let actual = encode(&mut scope).expect("the complete root fits exactly");
        assert_eq!(actual, *expected);
        assert_eq!(
            filament_canonical::to_vec(&actual, filament_canonical::Limits::new(size)).unwrap(),
            bytes,
        );
    }
    drop(scope);
    assert!(exact.storage_used > 0);
    assert!(exact.work_left < 10_000_000);
    let mut once = Budget::new(10_000_000, 10_000_000);
    encode(&mut codec.scope(
        &mut once,
        &cancel,
        64,
        filament_canonical::Limits::new(size),
    ))
    .expect("one independently returned carrier");
    assert_eq!(exact.storage_used, 2 * once.storage_used);
    assert_eq!(
        10_000_000 - exact.work_left,
        2 * (10_000_000 - once.work_left)
    );
    let mut short = Budget::new(10_000_000, 10_000_000);
    let mut scope = codec.scope(
        &mut short,
        &cancel,
        64,
        filament_canonical::Limits::new(size - 1),
    );
    let error = encode(&mut scope).expect_err("whole-root bytes exceed N-1");
    let ReferenceCodecError::Key {
        source: ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(limit)),
        pointer,
    } = error
    else {
        panic!("expected typed carrier byte limit, got {error:?}");
    };
    assert_eq!(
        limit.setting(),
        fsl_foundation::setting::Setting::IdentityInputBytes
    );
    assert_eq!(limit.configured_bound(), size - 1);
    assert_eq!(limit.actual(), u128::from(size));
    assert_eq!(pointer, "");
}

#[trace("FR-277-AC-14")]
#[test]
fn complete_carrier_bytes_bound_transitions_templates_and_scalar_certificates() {
    use filament_exact::Rational;
    use filament_semantic_value::model_transition::ModelTransition;
    use serde_json::json;

    with_carrier_codec(|codec| {
        let transition = ModelTransition::new(
            r#""tick""#.to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(100_000),
        )
        .unwrap();
        let template = crate::TaskTransitionTemplate {
            action: crate::TaskTransitionAction::Release,
            task_set: "line\n雪".to_owned(),
            task: "quoted\"task".to_owned(),
            job_rank: 0,
            slot: 0,
            release: transition.clone(),
            source_transition: Some(transition.clone()),
            priority: Some(1),
        };
        let rational = || Rational::from_integer(Integer::one());
        let product =
            crate::certificate::task_product::task_product_closed_no_release_product(vec![
                crate::TaskQueueBound {
                    task_set: template.task_set.clone(),
                    task: template.task.clone(),
                    arrival: crate::TaskArrivalKind::Periodic,
                    interarrival: rational(),
                    relative_deadline: rational(),
                    max_jitter: Rational::from_integer(Integer::zero()),
                    work_lower: rational(),
                    work_upper: rational(),
                    max_jobs: 1,
                },
            ])
            .unwrap();
        let mut certificate = crate::ZoneCertificate {
            obligation: (),
            scale: Integer::one(),
            lu_bounds: crate::LuBounds {
                lower: Vec::new(),
                upper: Vec::new(),
            },
            nodes: vec![crate::CertNode {
                state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(b"null".to_vec()),
                automaton_state: 0,
                zone: crate::Zone::zero(1),
                locked: false,
                product: None,
            }],
            edges: Vec::new(),
            initials: vec![0],
            components: None,
            non_zeno: None,
            divergence: None,
            admitted: None,
            state_graph: None,
            refinement: None,
            task_product: None,
        };
        let identity = json!({"name": "identity\n雪\""});
        let expected =
            crate::certificate::task_product::source_transition_wire(&transition).unwrap();
        assert_complete_carrier_limit(codec, &expected, |scope| {
            scope.encode_transition(&transition)
        });
        assert_complete_carrier_limit(codec, &template.to_wire().unwrap(), |scope| {
            scope.encode_task_template(&template)
        });
        assert_complete_carrier_limit(
            codec,
            &crate::certificate::task_product::task_product_to_wire(&product).unwrap(),
            |scope| {
                crate::certificate::task_product::task_product_to_wire_with_references(
                    &product, scope,
                )
                .map_err(|error| match error {
                    crate::TaskProductReferenceError::Reference(error) => error,
                    error => panic!("valid product shape: {error:?}"),
                })
            },
        );
        assert_complete_carrier_limit(
            codec,
            &certificate.to_wire(identity.clone()).unwrap(),
            |scope| {
                certificate
                    .to_wire_with_references(identity.clone(), None, scope)
                    .map_err(|error| match error {
                        crate::ZoneCertificateReferenceError::Reference(error) => error,
                        error => panic!("valid scalar certificate: {error:?}"),
                    })
            },
        );
        certificate.task_product = Some(product);
        certificate.edges = vec![crate::CertEdge {
            from: 0,
            to: 0,
            transition: None,
            task_transition: Some(template),
            part: None,
            horizon: None,
            silent: None,
        }];
        assert_complete_carrier_limit(
            codec,
            &certificate.to_wire(identity.clone()).unwrap(),
            |scope| {
                use crate::ZoneCertificateScope as _;
                scope
                    .retain_zone_certificate(&certificate, identity.clone(), None)
                    .map(|retained| retained.form().clone())
                    .map_err(|error| match error {
                        crate::ReferenceOutputError::Codec(error) => error,
                        error => panic!("valid nested certificate: {error:?}"),
                    })
            },
        );
    });
}
