// SPDX-License-Identifier: AGPL-3.0-or-later
use filament_exact::{Integer, Rational};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::StateKey;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

use super::*;
use crate::outcome::counterexample::{model_transition, state};

fn stored<T>(value: T) -> filament_exact::StorageBox<T> {
    filament_exact::StorageBox::admitted(
        value,
        crate::test_support::fixture_bounds(),
        crate::test_support::fixture_storage(),
    )
    .expect("the fixture value admits")
}

fn rational(numerator: u64, denominator: u64) -> filament_exact::StorageBox<Rational> {
    crate::test_support::fixture_boxed_rational(numerator, denominator)
}

fn spelled(
    witness: &crate::statistical::SampledWitness,
    declarations: &dyn WitnessDeclarations,
) -> Result<Json, UnspelledMember> {
    let w = fsl_foundation::identity_text::WireLimits::new(
        crate::test_support::fixture_bounds(),
        crate::test_support::fixture_storage(),
    );
    sampled_witness_wire(witness, declarations, &w).expect("the fixture bounds do not stop")
}

fn key(index: usize) -> StateKey {
    StateKey::from_canonical_bytes(format!("[{index},[]]").into_bytes())
}

/// FSpec FR-410-AC-14 (TC-431 BP-77): the spelled sampled witness is
/// admitted by the published `SampledWitness` schema, including timed
/// draws, rewards, each run end and an untimed item draw.
#[trace("FSpec-FR-410-AC-14")]
#[test]
fn a_spelled_sampled_witness_is_admitted_by_the_published_schema() {
    use crate::statistical::{MeasureValue, SampledWitness, WitnessValue};
    use filament_exact::Value;
    use fsl_eval::simulation::model::TransitionId;
    use fsl_eval::simulation::{Draw, DrawValue, SampleEnd, SampledStep};

    let published = |path: &str| -> Json {
        let bytes = filament_specification::published_file(path).expect("FSpec publishes it");
        serde_json::from_slice(bytes).expect("the schema is JSON")
    };
    let schema = published("proposals/backend-provider-v1/schema.json");
    let definition = json!({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/SampledWitness",
    });
    let compiled = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .with_document(
            "urn:filament:checked-package:v2".to_owned(),
            published("proposals/checked-package-v2/schema.json"),
        )
        .compile(&definition)
        .expect("the schema compiles");
    /// A subject with no declared types and no random parameter.
    struct Plain(filament_semantic_value::declaration::TypeEnvironment);
    impl super::WitnessDeclarations for Plain {
        fn typed_value(&self, value: &Value) -> Option<Json> {
            fsl_eval::simulation::model::typed_value_json(value, &self.0, &[], &[])
        }

        fn transition(&self, transition: &ModelTransition) -> Option<Json> {
            model_transition(transition).ok()
        }

        fn scheduled(&self, transition: &ModelTransition) -> Option<ModelTransition> {
            Some(transition.clone())
        }
    }
    let types = Plain(
        filament_semantic_value::declaration::TypeEnvironment::bounded(
            Vec::new(),
            Vec::new(),
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            crate::test_support::fixture_bounds(),
            crate::test_support::fixture_storage(),
        )
        .expect("the empty environment is valid"),
    );
    let identity = |name: &str| {
        ModelTransition::new(
            format!(r#""{name}""#),
            None,
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical transition")
    };
    let (reply, timeout) = (identity("reply"), identity("timeout"));
    let delay = |identity: &ModelTransition,
                 choice: Option<u32>,
                 delay: filament_exact::StorageBox<Rational>| Draw {
        choice,
        value: DrawValue::Delay {
            identity: identity.clone(),
            delay,
        },
    };
    let raced = SampledStep {
        transition: TransitionId::Operation(reply.clone()),
        delay: Some(rational(1, 1)),
        post_state: key(1),
        draws: vec![
            delay(&reply, Some(0), rational(1, 1)),
            delay(&timeout, Some(1), rational(5, 2)),
        ],
        random: stored(Vec::new()),
        probability: rational(1, 2),
        rewards: stored(Vec::new()),
    };
    let stutter = SampledStep {
        transition: TransitionId::Stutter,
        delay: None,
        post_state: key(1),
        draws: Vec::new(),
        random: stored(Vec::new()),
        probability: rational(1, 1),
        rewards: stored(vec![(
            crate::test_support::fixture_identifier("cost"),
            Value::Integer(Integer::from(0_i64)),
        )]),
    };
    let mut rewarded = raced.clone();
    rewarded.draws[1].choice = None;
    rewarded.rewards = stored(vec![(
        crate::test_support::fixture_identifier("cost"),
        Value::Integer(Integer::from(1_i64)),
    )]);
    let witness = |steps: Vec<SampledStep>, end: Option<SampleEnd>| SampledWitness {
        test: 0,
        trace: 3,
        steps,
        end,
        path_probability: crate::test_support::fixture_rational(1, 2),
        value: WitnessValue::Event(false),
        wire: None,
    };
    let ends = [
        SampleEnd::TimeLock {
            state: key(2),
            stamp: rational(7, 2),
        },
        SampleEnd::Crossing(Box::new(raced.clone())),
        SampleEnd::DenseIdleTail,
        SampleEnd::Complete,
    ];
    let mut item = raced.clone();
    item.delay = None;
    item.draws = vec![Draw {
        choice: Some(0),
        value: DrawValue::Item { selected: 1 },
    }];
    let mut witnesses: Vec<SampledWitness> = ends
        .into_iter()
        .map(|end| witness(vec![raced.clone(), stutter.clone()], Some(end)))
        .collect();
    witnesses.push(witness(vec![rewarded], Some(SampleEnd::Complete)));
    witnesses.push(witness(vec![item], None));
    for witness in &witnesses {
        let written = spelled(witness, &types).expect("the witness has a spelling");
        let errors: Vec<String> = match compiled.validate(&written) {
            Ok(()) => Vec::new(),
            Err(errors) => errors.map(|error| error.to_string()).collect(),
        };
        assert!(
            errors.is_empty(),
            "the witness violates the schema: {errors:?}\n{written}"
        );
    }
    let first = spelled(&witnesses[0], &types).expect("spelled");
    assert_eq!(
        first["steps"][0]["draws"],
        json!([
            {"choice": 0, "delay": {"identity": model_transition(&reply).expect("spelled"),
                "delay": {"numerator": "1", "denominator": "1"}}},
            {"choice": 1, "delay": {"identity": model_transition(&timeout).expect("spelled"),
                "delay": {"numerator": "5", "denominator": "2"}}},
        ])
    );
    assert_eq!(first["steps"][1]["rewards"], json!([]));
    assert_eq!(
        first["end"],
        json!({"type": "time-lock", "state": state(&key(2)).expect("spelled"),
                "stamp": {"numerator": "7", "denominator": "2"}})
    );
    assert_eq!(witnesses[5].end, None);
    assert!(spelled(&witnesses[5], &types)
        .expect("spelled")
        .get("end")
        .is_none());

    let mut missing_horizon = witness(
        vec![raced.clone(), stutter.clone()],
        Some(SampleEnd::Complete),
    );
    missing_horizon.value = WitnessValue::Measure(MeasureValue::Censored { horizon: None });
    assert_eq!(
        spelled(&missing_horizon, &types)
            .expect_err("a censored measure without a finite horizon is unspelled")
            .at,
        "/value/horizon"
    );
}
