// SPDX-License-Identifier: AGPL-3.0-or-later
//! Identity bytes of the bounded projections, and the order in which a stop,
//! a refusal and a cancellation are reported.

use super::*;
use crate::simulation::model::key_budget::test_route;
use filament_exact::{Cancel, CancelCause, PhysicalStop, Stop};
use ix_trace_rs::trace;

fn cancelled(cause: CancelCause) -> ModelKeyError {
    ModelKeyError::Stopped(
        filament_exact::StopRecord::from_kernel(
            Stop::Cancelled { cause },
            fsl_foundation::Setting::StorageBuilderBytes.name(),
        )
        .expect("cancellation is a portable stop"),
    )
}

#[trace("FR-1059-AC-3")]
#[test]
fn native_result_member_uses_the_fr181_type_tag() {
    use crate::simulation::model::{run_value_bytes, write_run_value, RunValueContext};

    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 1 << 20);
    let types = TypeEnvironment::default();
    let inputs = || RunValueContext::new(&types, &[], &[], None, IdentityLimits::default());
    let value = Value::Boolean(true);
    let mut bytes = Vec::new();
    let mut writer = Writer::new(&mut bytes, Limits::new(64));
    writer.begin_array().unwrap();
    write_run_value(&value, inputs(), &ctx, &mut writer).unwrap();
    writer.end_array().unwrap();
    writer.finish().unwrap();
    assert_eq!(bytes, br#"[{"type":"boolean","value":true}]"#);
    assert_eq!(
        &bytes[1..bytes.len() - 1],
        run_value_bytes(&value, inputs(), &ctx).unwrap(),
    );
}

#[trace("FR-120-AC-42")]
#[test]
fn signed_safe_integer_key_tokens_preserve_canonical_bytes() {
    use filament_exact::Integer;

    let bounds = test_route::bounds(Cancel::new());
    let inline_ctx = test_route::context(&bounds, 0);
    let fallback_ctx = test_route::context(&bounds, 1 << 20);
    for value in [
        Integer::from(0_i64),
        Integer::from(1_i64),
        Integer::from(-1_i64),
        Integer::from(1_i128 << 53),
        Integer::from(-(1_i128 << 53)),
    ] {
        let value = Value::Integer(value);
        let expected = value_bytes(
            &value,
            Typing::none(),
            IdentityLimits::default(),
            &fallback_ctx,
        )
        .expect("checked fallback encodes the same canonical value");
        let mut bytes = Vec::new();
        write_key_value_into(
            &value,
            Typing::none(),
            IdentityLimits::default(),
            &inline_ctx,
            &mut bytes,
        )
        .expect("signed safe-integer tokens do not need builder storage");
        assert_eq!(bytes, expected);
    }

    for value in [
        Integer::from(-((1_i128 << 53) + 1)),
        Integer::from(i128::MIN),
    ] {
        let value = Value::Integer(value);
        let expected = value_bytes(
            &value,
            Typing::none(),
            IdentityLimits::default(),
            &fallback_ctx,
        )
        .expect("the checked fallback remains available for larger negatives");
        let mut bytes = Vec::new();
        write_key_value_into(
            &value,
            Typing::none(),
            IdentityLimits::default(),
            &fallback_ctx,
            &mut bytes,
        )
        .expect("the checked fallback encodes larger negative keys");
        assert_eq!(bytes, expected);
    }
}

fn clock_place_fixture() -> (
    filament_exact::ObjectReference,
    DeclarationKey,
    Vec<filament_checked::model::timed::ClockPlaceStep>,
    Vec<usize>,
) {
    use filament_checked::model::timed::ClockPlaceStep;
    let shape =
        filament_checked::construct::clock_collection_shape(true, false, 0, Some(10), false);
    (
        scheduled_fixture().0.receiver,
        DeclarationKey {
            package: "fixture".into(),
            node: "Cell/timers".into(),
        },
        vec![
            ClockPlaceStep::Field("timers".into()),
            ClockPlaceStep::Slot(shape),
            ClockPlaceStep::Union("active".into()),
            ClockPlaceStep::Field("nested".into()),
            ClockPlaceStep::Slot(shape),
        ],
        vec![2, 7],
    )
}

#[trace("FR-120-AC-4", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
#[test]
fn bounded_clock_place_projection_preserves_original_field_and_resolved_slots() {
    let (object, field, path, slots) = clock_place_fixture();
    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 1 << 30);
    let actual = clock_place_bytes(
        &object,
        &field,
        &path,
        &slots,
        IdentityLimits::default(),
        &ctx,
    )
    .unwrap();
    let legacy = super::super::clock_place_enc(&object, &field, &path, &slots)
        .canonical_text(Limits::new(u64::MAX))
        .unwrap();
    assert_eq!(actual, legacy.as_bytes());
    let value: serde_json::Value = serde_json::from_slice(&actual).unwrap();
    let original_object: serde_json::Value = serde_json::from_str(
        &super::super::reference_enc(&object)
            .canonical_text(Limits::new(u64::MAX))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        value,
        serde_json::json!({"type":"clock_place","object":original_object,
        "field":{"package":"fixture","node":"Cell/timers"},
        "path":[{"type":"field","name":"timers"},{"type":"slot","index":"2"},
                {"type":"union","case":"active"},{"type":"field","name":"nested"},{"type":"slot","index":"7"}]})
    );
    let changed = clock_place_bytes(
        &object,
        &field,
        &path,
        &[2, 8],
        IdentityLimits::default(),
        &ctx,
    )
    .unwrap();
    assert_ne!(
        changed, actual,
        "resolved slots are part of the original source identity"
    );
}

#[trace("FR-120-AC-4", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
#[test]
fn bounded_clock_place_projection_reports_the_real_stop_refusal_and_cancellation() {
    let (object, field, path, slots) = clock_place_fixture();
    let bounds = test_route::bounds(Cancel::new());
    let starved = test_route::context(&bounds, 0);
    assert!(matches!(
        clock_place_bytes(
            &object,
            &field,
            &path,
            &slots,
            IdentityLimits::default(),
            &starved
        ),
        Err(ModelKeyError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    ));
    assert_eq!(starved.builder().live(), 0);
    let roomy = test_route::context(&bounds, 1 << 30);
    assert!(matches!(
        clock_place_bytes(
            &object,
            &field,
            &path,
            &slots,
            IdentityLimits::default().with_input_bytes(8),
            &roomy
        ),
        Err(ModelKeyError::Encoding(EncodingRefusal::Limit(_)))
    ));
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    let bounds = test_route::bounds(cancel);
    let ctx = test_route::context(&bounds, 1 << 30);
    assert_eq!(
        clock_place_bytes(
            &object,
            &field,
            &path,
            &slots,
            IdentityLimits::default(),
            &ctx
        ),
        Err(cancelled(CancelCause::Deadline))
    );
    assert_eq!(ctx.builder().live(), 0);
}

fn scheduled_fixture() -> (
    super::super::super::ScheduledIdentity,
    filament_semantic_value::model_transition::ModelTransition,
) {
    let scheduled = super::super::super::ScheduledIdentity {
        operation: r#"{"node":"Cell/choose","package":"fixture"}"#.into(),
        receiver: {
            let (bounds, storage) = crate::test_support::context();
            let object = crate::test_support::built(filament_exact::ObjectId::construct(
                "cell".to_owned(),
                &bounds,
                &storage,
            ));
            crate::test_support::built(filament_exact::ObjectReference::construct(
                crate::test_ids::universe_id([1]),
                crate::test_ids::effective_id([2]),
                object,
                &bounds,
                &storage,
            ))
        },
        arguments: vec![Value::Integer(Integer::from(7_i64))],
    };
    let receiver = super::super::reference_enc(&scheduled.receiver)
        .canonical_text(Limits::new(u64::MAX))
        .unwrap();
    let argument =
        String::from_utf8(value_for_test(&scheduled.arguments[0], Typing::none()).unwrap())
            .unwrap();
    let transition = filament_semantic_value::model_transition::ModelTransition::new(
        scheduled.operation.clone(),
        Some(receiver),
        vec![argument],
        Limits::new(u64::MAX),
    )
    .unwrap();
    (scheduled, transition)
}

#[trace("FR-196-AC-25")]
#[test]
fn complete_pending_transition_preserves_data_bytes_and_distinct_clock_selectors() {
    let (data, transition) = scheduled_fixture();
    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 1 << 30);
    let identity = IdentityLimits::default();
    let random = [Value::Boolean(true)];
    let original = pending_bytes(&data, &random, Typing::none(), identity, &ctx).unwrap();
    let complete_data =
        pending_transition_bytes(&transition, &random, Typing::none(), identity, &ctx).unwrap();
    assert_eq!(
        complete_data, original,
        "the original data-only drawn bytes must be unchanged"
    );
    let wire: serde_json::Value = serde_json::from_slice(&original).unwrap();
    let schedule = scheduled_transition_bytes(&transition, identity, &ctx).unwrap();
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&schedule).unwrap(),
        wire[1]
    );
    assert_eq!(
        pending_schedule_bytes(&schedule, &random, Typing::none(), identity, &ctx).unwrap(),
        original
    );
    assert_eq!(wire[0], "drawn");
    assert_eq!(
        wire[1][2][0],
        serde_json::json!({"type":"integer","value":"7"})
    );
    assert_eq!(
        wire[2][0],
        serde_json::json!({"type":"boolean","value":true})
    );
    let mut pending = Vec::new();
    for field in ["x", "y"] {
        let selector = serde_json::json!({"type":"clock_place","field":{"package":"fixture","node":field},"object":wire[1][1],"path":[]});
        let mut arguments = transition.arguments().to_vec();
        arguments.push(
            String::from_utf8(
                filament_canonical::to_vec(
                    &filament_canonical::read(&serde_json::to_vec(&selector).unwrap(), u64::MAX)
                        .unwrap(),
                    Limits::new(u64::MAX),
                )
                .unwrap(),
            )
            .unwrap(),
        );
        let selected = filament_semantic_value::model_transition::ModelTransition::new(
            transition.operation().into(),
            transition.receiver().map(str::to_owned),
            arguments,
            Limits::new(u64::MAX),
        )
        .unwrap();
        let bytes =
            pending_transition_bytes(&selected, &random, Typing::none(), identity, &ctx).unwrap();
        let actual: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        let schedule = scheduled_transition_bytes(&selected, identity, &ctx).unwrap();
        assert_eq!(
            pending_schedule_bytes(&schedule, &random, Typing::none(), identity, &ctx).unwrap(),
            bytes,
            "reusing the complete schedule keeps each opaque selector"
        );
        assert_eq!(actual[1][2][0], wire[1][2][0]);
        assert_eq!(actual[1][2][1], selector);
        assert_eq!(actual[2], wire[2]);
        pending.push(bytes);
    }
    assert_ne!(
        pending[0], pending[1],
        "a selected clock remains part of pending identity"
    );
}

#[trace("FR-196-AC-25", "FR-921-AC-29")]
#[test]
fn complete_pending_transition_reports_the_real_stop_and_cancellation() {
    let (_, transition) = scheduled_fixture();
    let bounds = test_route::bounds(Cancel::new());
    let starved = test_route::context(&bounds, 0);
    assert!(matches!(
        pending_transition_bytes(
            &transition,
            &[],
            Typing::none(),
            IdentityLimits::default(),
            &starved
        ),
        Err(ModelKeyError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    ));
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    let bounds = test_route::bounds(cancel);
    let ctx = test_route::context(&bounds, 1 << 30);
    assert_eq!(
        pending_transition_bytes(
            &transition,
            &[],
            Typing::none(),
            IdentityLimits::default(),
            &ctx
        ),
        Err(cancelled(CancelCause::Deadline))
    );
}

#[trace("FR-196-AC-25", "FR-204-AC-45")]
#[test]
fn reused_pending_schedule_keeps_the_complete_transition_bytes() {
    let (_, transition) = scheduled_fixture();
    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 1 << 30);
    let identity = IdentityLimits::default();
    let schedule = scheduled_transition_bytes(&transition, identity, &ctx).unwrap();
    let random = [Value::Integer(Integer::from(19_u64)), Value::Boolean(false)];
    let reused =
        pending_schedule_bytes(&schedule, &random, Typing::none(), identity, &ctx).unwrap();
    let original =
        pending_transition_bytes(&transition, &random, Typing::none(), identity, &ctx).unwrap();
    assert_eq!(reused, original);
}

#[test]
#[trace("TC-471", "FR-120-AC-4")]
fn a_refused_model_projection_growth_leaves_actual_buffers_empty() {
    let bounds = test_route::bounds(Cancel::new());
    let starved = test_route::context(&bounds, 0);
    let scope = Scope::admitted(IdentityLimits::default(), &starved);
    let mut sink = Bounded::new(&scope);
    assert!(matches!(
        sink.begin_object(),
        Err(ModelKeyError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    ));
    assert_eq!(sink.stack.capacity(), 0);
    drop(sink);
    drop(scope);
    assert_eq!(starved.builder().live(), 0);

    let roomy = test_route::context(&bounds, 1 << 30);
    let scope = Scope::admitted(IdentityLimits { input_bytes: 0 }, &roomy);
    let mut sink = Bounded::new(&scope);
    assert!(matches!(
        sink.begin_object(),
        Err(ModelKeyError::Encoding(EncodingRefusal::Limit(_)))
    ));
    assert_eq!(sink.stack.capacity(), 0);
}

#[test]
#[trace("TC-471", "FR-120-AC-4")]
fn borrowed_node_comparison_cancels_inside_the_actual_path_traversal() {
    use filament_exact::{NodeKey, PathSegment};
    let node = |tail: &str| {
        let (bounds, storage) = crate::test_support::context();
        let new = |path| {
            crate::test_support::built(NodeKey::construct(
                "fixture".to_owned(),
                path,
                0,
                &bounds,
                &storage,
            ))
        };
        let mut key = new(vec![PathSegment::Text(tail.to_owned())]);
        for _ in 0..128 {
            key = new(vec![PathSegment::Node(key)]);
        }
        key
    };
    let left = node("left");
    let equal = node("left");
    let other = node("right");
    let cancel = Cancel::new();
    let bounds = test_route::bounds(cancel.clone());
    let ctx = test_route::context(&bounds, 1 << 30);
    let scope = Scope::admitted(IdentityLimits::default(), &ctx);
    assert_eq!(scope.node_equal(&left, &equal), Ok(true));
    assert_eq!(scope.node_equal(&left, &other), Ok(false));
    cancel.cancel(CancelCause::Requested);
    assert_eq!(
        scope.node_equal(&left, &equal),
        Err(cancelled(CancelCause::Requested))
    );
}

#[test]
#[trace("TC-729", "FR-259-AC-3")]
fn real_deep_value_projection_uses_heap_frames_and_the_complete_writer() {
    const DEPTH: usize = 100_000;
    // A union chain: each level's member names its declaration by key, so
    // the fixture is linear in DEPTH (an owned option payload type is not).
    let shape = crate::test_ids::node_key([0x33]);
    let mut value = Value::Integer(Integer::from(42_i64));
    for _ in 0..DEPTH {
        let member = crate::test_support::union_member(shape.clone(), "wrap");
        value = crate::test_support::union(member, vec![value]);
    }
    // Kernel construction and the final owned-handle drops stay here; each
    // worker only borrows the root.
    let encode = |stack| {
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(stack)
                .spawn_scoped(scope, || {
                    value_for_test(&value, Typing::none()).expect("real value encodes")
                })
                .unwrap()
                .join()
                .unwrap()
        })
    };
    let constrained = encode(512 * 1024);
    let control = encode(8 * 1024 * 1024);
    let name = serde_json::to_string(r#"{"node":"[51]","package":"fixture"}"#)
        .expect("declaration text serializes");
    let mut expected = r#"{"components":["#.repeat(DEPTH);
    expected.push_str(r#"{"type":"integer","value":"42"}"#);
    expected
        .push_str(&format!(r#"],"member":"wrap","name":{name},"type":"union"}}"#).repeat(DEPTH));
    assert_eq!(
        constrained,
        expected.as_bytes(),
        "independent literal canonical value oracle"
    );
    assert_eq!(
        constrained, control,
        "thread stack size must not change the actual Value projection"
    );

    let error = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn_scoped(scope, || {
                let cancel = Cancel::new();
                cancel.cancel(CancelCause::Deadline);
                let bounds = test_route::bounds(cancel);
                let ctx = test_route::context(&bounds, 1 << 30);
                value_bytes(&value, Typing::none(), IdentityLimits::default(), &ctx)
            })
            .unwrap()
            .join()
            .unwrap()
    });
    assert_eq!(error, Err(cancelled(CancelCause::Deadline)));
    drop(value);
}

/// Component control of the original native read/restore bridge, not full B6 activation.
#[trace("FR-120-AC-42")]
#[test]
fn native_malformed_read_keeps_original_post_read_cancellation_precedence() {
    let cancel = Cancel::new();
    let bounds = test_route::bounds(cancel.clone());
    let ctx = test_route::context(&bounds, 1 << 30);
    let result = with_reservation(IdentityLimits::default(), &ctx, |reservation| {
        let original = filament_canonical::read_with_reservation(b"{", 100, reservation);
        assert!(matches!(
            &original,
            Err(filament_canonical::ReadError::Malformed { .. })
        ));
        cancel.cancel(CancelCause::Requested);
        original
    });
    assert_eq!(
        result.map(|_| ()),
        Err(cancelled(CancelCause::Requested)),
        "ordinary malformed-versus-cancellation precedence is unchanged"
    );
}

#[trace("FR-120-AC-42")]
#[test]
fn native_reservation_refusal_precedes_later_cancellation_at_restore_bridge() {
    let cancel = Cancel::new();
    let bounds = test_route::bounds(cancel.clone());
    let ctx = test_route::context(&bounds, 0);
    let result = with_reservation(IdentityLimits::default(), &ctx, |reservation| {
        let original = filament_canonical::read_with_reservation(b"[]", 100, reservation);
        assert!(matches!(
            &original,
            Err(filament_canonical::ReadError::ReservationDenied { .. })
        ));
        cancel.cancel(CancelCause::Deadline);
        original
    });
    assert!(matches!(
        result,
        Err(ModelKeyError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    ));
    assert_eq!(ctx.builder().live(), 0);
}

#[trace("FR-120-AC-42")]
#[test]
fn successful_native_read_keeps_original_post_success_cancellation_poll() {
    let cancel = Cancel::new();
    let bounds = test_route::bounds(cancel.clone());
    let ctx = test_route::context(&bounds, 1 << 30);
    let result = with_reservation(IdentityLimits::default(), &ctx, |reservation| {
        let original = filament_canonical::read_with_reservation(b"true", 100, reservation);
        assert!(original.is_ok());
        cancel.cancel(CancelCause::Requested);
        original
    });
    assert_eq!(result.map(|_| ()), Err(cancelled(CancelCause::Requested)));
}

#[trace("FR-120-AC-42")]
#[test]
fn native_writer_semantic_failure_keeps_original_cancellation_precedence() {
    let cancel = Cancel::new();
    let bounds = test_route::bounds(cancel.clone());
    let ctx = test_route::context(&bounds, 1 << 30);
    let scope = Scope::admitted(IdentityLimits::default(), &ctx);
    let result = scope.canonical(|writer| {
        writer.begin_array()?;
        let original = writer.end_object();
        assert!(
            original.is_err(),
            "the real writer rejects a mismatched close"
        );
        cancel.cancel(CancelCause::Deadline);
        original
    });
    assert_eq!(result, Err(cancelled(CancelCause::Deadline)));
}

/// Adverse component input reaches the SAME write_arena Unsupported arm;
/// no native error record or model state is manufactured.
#[trace("FR-120-AC-42")]
#[test]
fn latched_writer_unsupported_keeps_original_cancellation_precedence() {
    let cancel = Cancel::new();
    let bounds = test_route::bounds(cancel.clone());
    let ctx = test_route::context(&bounds, 1 << 30);
    let scope = Scope::admitted(IdentityLimits::default(), &ctx);
    let result = scope.canonical(|writer| {
        let original = write_arena(&scope, &[], 0, writer);
        assert!(matches!(
            scope.refused.borrow().as_ref(),
            Some(ModelKeyError::Unsupported("arena node"))
        ));
        cancel.cancel(CancelCause::Requested);
        original
    });
    assert_eq!(result, Err(cancelled(CancelCause::Requested)));
}
