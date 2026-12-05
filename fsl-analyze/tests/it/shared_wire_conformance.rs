// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-037's acceptance net for each shared wire type: the real writer's bytes
//! validate against FSpec's provider schema and read back through the same
//! type as an equal value that writes the same bytes. The written bytes are
//! hand-written from FSpec.

use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::StateKey;
use fsl_replay::shared_wire::{ProbabilisticBound, StateLocus, TransitionIdentity};
use ix_trace_rs::trace;
use serde_json::Value;

use crate::provider_schema_support::{assert_valid, provider_definition};

/// `bytes` as the schema's instance.
fn instance(bytes: &str) -> Value {
    serde_json::from_str(bytes).expect("JSON")
}

// FSpec FR-331: `[0,[]]` has the unpadded base64url `WzAsW11d`.
#[trace("FSpec-FR-331")]
#[test]
fn a_state_locus_conforms_and_round_trips() {
    let locus = StateLocus::from(StateKey::from_canonical_bytes(b"[0,[]]".to_vec()));
    let written = serde_json::to_string(&locus).expect("writes");
    assert_eq!(written, r#"{"key":"WzAsW11d"}"#);
    assert_valid(&provider_definition("State"), &instance(&written), "State");
    let read: StateLocus = serde_json::from_str(&written).expect("reads");
    assert_eq!(read, locus);
    assert_eq!(serde_json::to_string(&read).expect("writes"), written);
}

// FSpec FR-181: `{type, operation, receiver, arguments}`, a name identity
// written as the bare name.
#[trace("FSpec-FR-181", "FR-120-AC-40")]
#[test]
fn a_transition_identity_conforms_and_round_trips() {
    let transition = ModelTransition::new(
        r#""tick""#.to_owned(),
        None,
        vec![r#"{"type":"integer","value":"1"}"#.to_owned()],
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("a canonical identity");
    let identity = TransitionIdentity::borrowed(&transition);
    let written = serde_json::to_string(&identity).expect("writes");
    assert_eq!(
        written,
        r#"{"type":"transition","operation":"tick","receiver":null,"arguments":[{"type":"integer","value":"1"}]}"#
    );
    assert_valid(
        &provider_definition("SourceTransitionIdentity"),
        &instance(&written),
        "SourceTransitionIdentity",
    );
    let read: TransitionIdentity<'_> = serde_json::from_str(&written).expect("reads");
    assert_eq!(read, identity);
    assert_eq!(serde_json::to_string(&read).expect("writes"), written);
}

// FSpec FR-181 and FR-120: a source operation is written as its declaration
// key's `node` URI, the schema's qualified name. The context-free read holds
// it as a name; the checked package's `OperationIdentities` restores the
// declaration identity text, and an unknown URI is refused.
#[trace("FSpec-FR-181", "FR-120-AC-40")]
#[test]
fn a_source_operation_is_written_as_its_node_uri_and_restored_by_the_package() {
    let declaration =
        r#"{"node":"ix://test/counters/Counter/increment","package":"test/counters"}"#;
    let transition = ModelTransition::new(
        declaration.to_owned(),
        None,
        Vec::new(),
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("a canonical identity");
    let written =
        serde_json::to_string(&TransitionIdentity::borrowed(&transition)).expect("writes");
    assert_eq!(
        written,
        r#"{"type":"transition","operation":"ix://test/counters/Counter/increment","receiver":null,"arguments":[]}"#
    );
    assert_valid(
        &provider_definition("TransitionIdentity"),
        &instance(&written),
        "TransitionIdentity",
    );
    assert_valid(
        &provider_definition("SourceTransitionIdentity"),
        &instance(&written),
        "SourceTransitionIdentity",
    );
    let blind: TransitionIdentity<'_> = serde_json::from_str(&written).expect("reads");
    assert_ne!(blind.clone().into_model(), transition);
    let package = fsl_replay::OperationIdentities::from_identity_texts([declaration]);
    assert_eq!(
        package
            .restore(blind.clone().into_model())
            .expect("restores"),
        transition
    );
    let other = fsl_replay::OperationIdentities::from_identity_texts([
        r#"{"node":"ix://test/counters/Counter/reset","package":"test/counters"}"#,
    ]);
    assert_eq!(
        other.restore(blind.into_model()),
        Err(fsl_replay::OperationRestoreRefusal::UnknownOperation),
        "a URI no operation of the checked package has is refused"
    );
}

// FSpec FR-181 and FR-413: the operation of every written source transition is
// the declaration's `node` URI, a nonempty string. The three shapes are those
// of the tutorial journeys (lock `served-weak-each`, plant `close-unguarded`,
// rover `timed-zone-deadline-refuted`), which the repository does not hold as
// examples; each writer validates against the pinned `TransitionIdentity`.
#[trace("FSpec-FR-181", "FSpec-FR-413", "FR-120-AC-40")]
#[test]
fn every_source_writer_writes_the_operation_node_uri_the_schema_requires() {
    for (package, node) in [
        ("example/lock", "ix://example/lock/Lock/acquire"),
        ("example/plant", "ix://example/plant/Valve/close"),
        ("example/rover", "ix://example/rover/Rover/drive"),
    ] {
        let declaration = format!(r#"{{"node":"{node}","package":"{package}"}}"#);
        let transition = ModelTransition::new(
            declaration,
            None,
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical identity");
        let counterexample_step =
            serde_json::to_value(TransitionIdentity::borrowed(&transition)).expect("writes");
        let task_edge = fsl_replay::task_source_transition_wire(&transition).expect("writes");
        for (writer, wire) in [
            ("counterexample step", counterexample_step),
            ("task or certificate edge", task_edge),
        ] {
            assert_eq!(wire["operation"], node, "{writer}");
            assert_valid(&provider_definition("TransitionIdentity"), &wire, writer);
        }
    }
}

// FSpec FR-413's claim-bound table, including both elapsed comparisons.
#[trace("FSpec-FR-413", "FSpec-FR-413-AC-20")]
#[test]
fn each_listed_claim_bound_conforms_and_round_trips() {
    let schema = provider_definition("ProbabilisticBound");
    for bytes in [
        r#"{"type":"probability","comparison":"less-or-equal","threshold":{"numerator":"1","denominator":"2"}}"#,
        r#"{"type":"quantile","comparison":"greater-or-equal","threshold":{"numerator":"3","denominator":"1"},"level":{"numerator":"19","denominator":"20"}}"#,
        r#"{"type":"mean-of-fraction","comparison":"greater-or-equal","threshold":{"numerator":"1","denominator":"4"}}"#,
        r#"{"type":"long-run-fraction","comparison":"less-or-equal","threshold":{"numerator":"2","denominator":"3"}}"#,
        r#"{"type":"expected-elapsed","comparison":"less-or-equal","threshold":{"numerator":"3","denominator":"1"}}"#,
        r#"{"type":"expected-elapsed","comparison":"greater-or-equal","threshold":{"numerator":"1","denominator":"1"}}"#,
    ] {
        let bound: ProbabilisticBound = serde_json::from_str(bytes).expect("reads");
        let written = serde_json::to_string(&bound).expect("writes");
        assert_valid(&schema, &instance(&written), "ProbabilisticBound");
        let read: ProbabilisticBound = serde_json::from_str(&written).expect("reads");
        assert_eq!(read, bound);
        // The member order is the serializer's; the members are FSpec's.
        assert_eq!(instance(&written), instance(bytes));
        assert_eq!(serde_json::to_string(&read).expect("writes"), written);
    }
}

// FR-120-AC-40: the reader of a checked package restores a written step's
// operation URI to the declaration identity text the package's operation has,
// reads an `ix://` URI as a name without a package (FR-120-AC-39), and refuses
// a URI the package has no operation for.
#[trace("FR-120-AC-39", "FR-120-AC-40")]
#[test]
fn a_counterexample_step_is_restored_by_the_checked_package_or_refused() {
    use fsl_replay::{
        CounterexampleKind, Lasso, ModelStep, OperationIdentities, TemporalCounterexample,
        TemporalCounterexampleReadRefusal,
    };

    let declaration =
        r#"{"node":"ix://test/counters/Counter/increment","package":"test/counters"}"#;
    let transition = ModelTransition::new(
        declaration.to_owned(),
        None,
        Vec::new(),
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("a canonical identity");
    let key = StateKey::from_canonical_bytes(b"[0,[]]".to_vec());
    let found = TemporalCounterexample {
        initial_state: 0,
        prefix: vec![ModelStep {
            transition: transition.clone(),
            post_state: key,
            delay: None,
        }],
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: Some(Lasso {
            entry: 0,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        }),
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let wire = fsl_replay::temporal_wire(&found, None, None).expect("spells");
    assert_eq!(
        wire["loop"][0]["transition"]["operation"],
        "ix://test/counters/Counter/increment"
    );
    let blind = fsl_replay::read_temporal_counterexample::<ModelTransition>(&wire)
        .expect("a context-free read");
    assert_eq!(
        blind.prefix[0].transition.operation(),
        r#""ix://test/counters/Counter/increment""#
    );
    let package = OperationIdentities::from_identity_texts([declaration]);
    let restored = fsl_replay::read_temporal_counterexample_in::<ModelTransition>(&wire, &package)
        .expect("the package restores");
    assert_eq!(restored.prefix[0].transition, transition);
    let other = OperationIdentities::from_identity_texts([
        r#"{"node":"ix://test/counters/Counter/reset","package":"test/counters"}"#,
    ]);
    assert!(matches!(
        fsl_replay::read_temporal_counterexample_in::<ModelTransition>(&wire, &other),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "invalid-value",
            ..
        })
    ));
}
