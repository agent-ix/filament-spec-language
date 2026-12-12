// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::TaskTransitionTemplateWire as _;
use filament_exact::Value;
use super::fixture::fixture;

/// Review FND-001: unmigrated certificate consumers retain their original IO.
#[test]
fn review_fix_legacy_certificate_reference_roundtrip() {
    let fixture = fixture(None);
    let [reference] = fixture.objects.references() else {
        panic!("one genuine object")
    };
    let value =
        fsl_eval::simulation::model::value_json(&Value::Reference(reference.clone())).unwrap();
    let text = serde_json::to_string(&value).unwrap();
    let transition = filament_semantic_value::model_transition::ModelTransition::new(
        r#"{"name":"keep"}"#.into(),
        Some(text.clone()),
        vec![text],
        filament_canonical::Limits::new(100_000),
    )
    .unwrap();
    let template = crate::TaskTransitionTemplate {
        action: crate::TaskTransitionAction::Release,
        task_set: "tasks".into(),
        task: "task".into(),
        job_rank: 0,
        slot: 0,
        release: transition.clone(),
        source_transition: Some(transition),
        priority: Some(1),
    };
    let wire = template
        .to_wire()
        .expect("existing certificate writer accepts native references");
    let restored = crate::TaskTransitionTemplate::from_wire(&wire)
        .expect("existing certificate reader accepts its reference spelling");
    assert!(template.same_identity(&restored));
}
