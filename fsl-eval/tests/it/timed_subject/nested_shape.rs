// SPDX-License-Identifier: AGPL-3.0-or-later
//! Synthetic clock rows, kept separately from the snapshot's data fields.
use super::*;
use filament_exact::{Bounds, Cancel, CancelCause, Stop, Value};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError, ModelRestoreError};
use std::num::NonZeroU64;

fn fixture(rows: bool, flat: Option<Json>, outer: Option<u64>, granted: &[&str]) -> World {
    let mut types = Vec::new();
    let mut fields = Vec::new();
    if rows {
        let mut ticks = wire_type(
            &ident("Ticks"),
            "sequence",
            json!({"items":"ix://filament/native/Clock"}),
        );
        ticks["kind"] = json!("sequence");
        types.push(ticks);
        fields.push(("g", ident("Ticks"), Some(shape(outer, true, false))));
    }
    if let Some(multiplicity) = flat {
        fields.push((
            "u",
            "ix://filament/native/Clock".to_owned(),
            Some(multiplicity),
        ));
    }
    world_holding(
        cells_document(types, fields, granted, &[]),
        "",
        &only(&["work"], ""),
        json!({"t":{"record":{"type":ident("Timer"),"fields":{"n":{"integer":"0"}}}}}),
    )
}

fn number(value: &Value) -> u64 {
    let Value::Integer(length) = value else {
        panic!("expected a count")
    };
    length.to_u64().unwrap()
}

fn staged_world(sequence: bool) -> World {
    let mut model: Json = serde_json::from_slice(&option_clock_document()).unwrap();
    // The RPC spawn frame otherwise grants every field of a new Call,
    // including the open rows. These snapshots vary only initial bits.
    for operation in model["types"][1]["operations"].as_array_mut().unwrap() {
        operation["frame"]["creates"] = json!([]);
    }
    let mut ticks = wire_type(&ident("Ticks"), "sequence", json!({"items":CLOCK}));
    ticks["kind"] = json!("sequence");
    model["types"].as_array_mut().unwrap().push(ticks);
    let fields = model["types"][1]["fields"].as_array_mut().unwrap();
    let mut g = wire_field("g", &ident("Ticks"));
    g["multiplicity"] = shape(None, true, false);
    fields.push(g);
    if sequence {
        let mut q = wire_field("q", CLOCK);
        q["presence"] = json!("optional");
        q["multiplicity"] = shape(Some(2), true, false);
        fields.push(q);
    }
    world_over(
        serde_json::to_vec(&model).unwrap(),
        "",
        &only(&["work"], ""),
    )
}

#[test]
#[trace("FR-230-AC-78")]
fn nested_stages_admit_the_snapshot_and_presence_bits_before_pulling() {
    use fsl_eval::simulation::model::TimedSubjectRefusal;
    let world = staged_world(false);
    // Without a selected snapshot the open sequence is itself a data
    // generation root, so no ordinary product can reach staged pulls.
    let mut request = model_request(&world, &["c"], 1_000_000);
    request.initial.clear();
    let domain = ModelSystem::new_for_initial_domain(request, &mut crate::ctx()).unwrap();
    assert!(matches!(
        TimedSystem::new(&domain, "M", &crate::ctx()),
        Err(TimedSubjectRefusal::NotSimulated(
            NotSimulated::RequiresBound(_)
        ))
    ));
    let held = system(&world);
    let timed =
        TimedSystem::with_max_clocks(&held, "M", NonZeroU64::new(2).unwrap(), &crate::ctx())
            .unwrap();
    #[cfg(feature = "test-support")]
    let before = held.generated_initial_count();
    let bounds = crate::support::route::bounds();
    let refused =
        timed.initial_with_budget(IdentityLimits::default(), &paid_initial::starved(&bounds));
    assert!(
        matches!(&refused, Err(ModelKeyExpansionError::Key(error)) if paid_initial::workspace_refused(error)),
        "{refused:?}"
    );

    for cause in [CancelCause::Deadline, CancelCause::Requested] {
        let bounds = crate::support::route::cancelled(cause);
        let cancelled = crate::support::route::root(&bounds);
        if cause == CancelCause::Deadline {
            assert!(matches!(
                timed.initial_with_budget(IdentityLimits::default(), &cancelled),
                Err(ModelKeyExpansionError::Key(ModelKeyError::Stopped(record)))
                    if record.cause == fsl_foundation::stop_record::StopCause::Deadline
            ));
        } else {
            let result = timed.visit_initials(|_| Ok::<_, ()>(()), &cancelled);
            assert!(cancelled_by(&result, cause), "{result:?}");
        }
    }
    #[cfg(feature = "test-support")]
    assert_eq!(
        held.generated_initial_count(),
        before,
        "no denied pull may deliver a staged base"
    );
    let mut seen = Vec::new();
    let result = visit(&timed, |state| {
        seen.push((
            lengths(&state),
            matches!(field_of(&state, "c", "v"), Value::Boolean(true)),
        ));
        Ok::<_, ()>(())
    });
    assert!(matches!(
        result,
        Err(TimedStop::MaxClocks { max_clocks: 2 })
    ));
    assert_eq!(
        seen,
        [
            (vec![], false),
            (vec![], true),
            (vec![0], false),
            (vec![0], true),
            (vec![1], false),
            (vec![0, 0], false)
        ]
    );
    let all = timed
        .initial_with_budget(IdentityLimits::default(), &crate::ctx())
        .unwrap();
    assert_eq!(all.len(), seen.len() + 1);
    assert_eq!(lengths(all.last().unwrap()), [1]);
    assert!(matches!(
        field_of(all.last().unwrap(), "c", "v"),
        Value::Boolean(true)
    ));
}

#[test]
#[trace("FR-230-AC-78")]
fn nested_stages_preserve_the_order_of_independent_optional_sequences() {
    let world = staged_world(true);
    let held = system(&world);
    let timed =
        TimedSystem::with_max_clocks(&held, "M", NonZeroU64::new(4).unwrap(), &crate::ctx())
            .unwrap();
    let mut seen = Vec::new();
    let result = visit(&timed, |state| {
        if !lengths(&state).is_empty() {
            return Err(());
        }
        seen.push((
            option_bits(&state),
            matches!(field_of(&state, "c", "v"), Value::Boolean(true)),
        ));
        Ok(())
    });
    assert!(matches!(result, Ok(Err(()))));
    let expected: Vec<_> = [
        vec![],
        vec![false],
        vec![true],
        vec![false, false],
        vec![false, true],
        vec![true, false],
        vec![true, true],
    ]
    .into_iter()
    .flat_map(|bits| [(bits.clone(), false), (bits, true)])
    .collect();
    assert_eq!(seen, expected);
}

fn lengths(state: &TimedState) -> Vec<u64> {
    let Value::Collection(rows) = field_of(state, "c", "g") else {
        panic!("expected rows")
    };
    rows.elements().iter().map(number).collect()
}

fn bytes(held: &ModelSystem<'_>, state: &TimedState) -> Vec<u8> {
    held.state_key(state.discrete(), IdentityLimits::default(), &crate::ctx())
        .unwrap()
        .0
}

#[trace("FR-230-AC-78")]
#[test]
fn nested_lengths_reach_the_first_real_excess_and_restore_by_shape() {
    let world = fixture(true, None, None, &[]);
    let held = system(&world);
    let layers = vec![
        vec![],
        vec![0],
        vec![1],
        vec![0, 0],
        vec![2],
        vec![0, 1],
        vec![1, 0],
        vec![0, 0, 0],
        vec![3],
    ];
    // Call.x and Timer.x,y already account for three live clocks.
    for (limit, end) in [(4, 5), (5, 9)] {
        let timed = TimedSystem::with_max_clocks(
            &held,
            "M",
            NonZeroU64::new(limit).unwrap(),
            &crate::ctx(),
        )
        .unwrap();
        let initials = timed.initial(&crate::ctx()).unwrap();
        assert_eq!(
            initials.iter().map(lengths).collect::<Vec<_>>(),
            layers[..end]
        );
        let mut keys = std::collections::BTreeSet::new();
        for state in &initials {
            let key = bytes(&held, state);
            let restored = held
                .restore_state_key_for_reconstruction(
                    &key,
                    IdentityLimits::default(),
                    &crate::ctx(),
                )
                .expect("typed nested shape");
            assert_eq!(
                held.state_key(&restored, IdentityLimits::default(), &crate::ctx())
                    .unwrap()
                    .0,
                key
            );
            assert!(keys.insert(key));
        }
        let mut seen = Vec::new();
        let result = visit(&timed, |state| {
            seen.push(lengths(&state));
            Ok::<_, ()>(())
        });
        assert!(matches!(result,Err(TimedStop::MaxClocks{max_clocks}) if max_clocks==limit));
        assert_eq!(seen, layers[..end - 1]);
        assert!(
            matches!(timed.steps(initials.last().unwrap(), &mut crate::ctx()),Err(TimedStop::MaxClocks{max_clocks}) if max_clocks==limit)
        );
        let malformed = String::from_utf8(bytes(&held, &initials[2]))
            .unwrap()
            .replacen(r#""name":"Clock""#, r#""name":"Wrong""#, 1);
        assert!(matches!(
            held.restore_state_key_for_reconstruction(
                malformed.as_bytes(),
                IdentityLimits::default(),
                &crate::ctx(),
            ),
            Err(ModelRestoreError::Malformed(_))
        ));
    }
}

#[trace("FR-230-AC-78")]
#[test]
fn nested_joint_layers_order_holders_and_respect_declared_row_bound() {
    let world = fixture(true, Some(shape(None, true, false)), Some(2), &[]);
    let held = system(&world);
    let timed =
        TimedSystem::with_max_clocks(&held, "M", NonZeroU64::new(5).unwrap(), &crate::ctx())
            .unwrap();
    let initials = timed.initial(&crate::ctx()).unwrap();
    let counts = initials
        .iter()
        .map(|state| (lengths(state), number(field_of(state, "c", "u"))))
        .collect::<Vec<_>>();
    assert_eq!(
        counts,
        [
            (vec![], 0),
            (vec![], 1),
            (vec![0], 0),
            (vec![], 2),
            (vec![0], 1),
            (vec![1], 0),
            (vec![0, 0], 0),
            (vec![], 3)
        ]
    );
    let open = fixture(true, None, None, &[]);
    let system_open = system(&open);
    let timed_open = TimedSystem::with_max_clocks(
        &system_open,
        "M",
        NonZeroU64::new(5).unwrap(),
        &crate::ctx(),
    )
    .unwrap();
    let three_empty = bytes(&system_open, &timed_open.initial(&crate::ctx()).unwrap()[7]);
    let bounded = fixture(true, None, Some(2), &[]);
    let bounded = system(&bounded);
    assert!(matches!(
        bounded.restore_state_key_for_reconstruction(
            &three_empty,
            IdentityLimits::default(),
            &crate::ctx()
        ),
        Err(ModelRestoreError::Malformed(_))
    ));
    let mut impossible = shape(Some(5), false, true);
    impossible["lower"] = json!(2);
    let impossible = fixture(true, Some(impossible), None, &[]);
    let constrained = system(&impossible);
    let empty_product = TimedSystem::new(&constrained, "M", &crate::ctx()).unwrap();
    assert!(empty_product.initial(&crate::ctx()).unwrap().is_empty());

    let granted = fixture(true, None, None, &["g"]);
    assert!(matches!(
        check_model_bounds(&system(&granted), BOUND_POSITIONS, &crate::ctx()),
        Err(NotSimulated::RequiresBound(_))
    ));
}

#[trace("FR-230-AC-78")]
#[test]
fn nested_cursor_stops_before_a_later_layer() {
    let world = fixture(true, None, None, &[]);
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).unwrap();
    for cause in [CancelCause::Deadline, CancelCause::Requested] {
        let cancel = Cancel::new();
        let bounds = bounds_of(&cancel);
        let ctx = crate::support::route::root(&bounds);
        let mut seen = 0;
        let result = timed.visit_initials(
            |_| {
                seen += 1;
                cancel.cancel(cause);
                Ok::<_, ()>(())
            },
            &ctx,
        );
        assert!(cancelled_by(&result, cause), "{result:?}");
        assert_eq!(cancel.cause(), Some(cause));
        assert_eq!(seen, 1);
    }
    let bounds = crate::support::route::bounds();
    let refused =
        timed.initial_with_budget(IdentityLimits::default(), &paid_initial::starved(&bounds));
    assert!(
        matches!(&refused, Err(ModelKeyExpansionError::Key(error)) if paid_initial::workspace_refused(error)),
        "{refused:?}"
    );
    let bounds = crate::support::route::cancelled(CancelCause::Deadline);
    let cancelled = timed.visit_initials(
        |_| -> Result<(), ()> { panic!("stopped before materializing") },
        &crate::support::route::root(&bounds),
    );
    assert!(
        cancelled_by(&cancelled, CancelCause::Deadline),
        "{cancelled:?}"
    );
    assert!(matches!(visit(&timed, |_| Err(7)), Ok(Err(7))));
}

#[trace("FR-230-AC-78")]
#[test]
fn flat_clock_keys_keep_the_original_sequence_of_shells() {
    let plain = fixture(false, None, None, &[]);
    let base = system(&plain);
    let initial = TimedSystem::new(&base, "M", &crate::ctx())
        .unwrap()
        .initial(&crate::ctx())
        .unwrap()
        .remove(0);
    let mut expected: Json = serde_json::from_slice(&bytes(&base, &initial)).unwrap();
    let fields = expected["semantic"]["entries"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find_map(|entry| {
            entry
                .pointer_mut("/value/entries/0/value/fields")?
                .as_array_mut()
        })
        .unwrap();
    let shell = json!({"components":[],"name":"Clock","type":"tuple"});
    fields.push(json!({"name":"u","value":{"elements":[shell,shell],"type":"sequence"}}));
    let expected =
        filament_canonical::to_vec(&expected, filament_canonical::Limits::new(u64::MAX)).unwrap();
    let world = fixture(false, Some(shape(None, true, false)), None, &[]);
    let held = system(&world);
    let timed =
        TimedSystem::with_max_clocks(&held, "M", NonZeroU64::new(5).unwrap(), &crate::ctx())
            .unwrap();
    let key = bytes(&held, &timed.initial(&crate::ctx()).unwrap()[2]);
    assert_eq!(key, expected);
    held.restore_state_key_for_reconstruction(&key, IdentityLimits::default(), &crate::ctx())
        .unwrap();
}

/// The point operation can choose the single live place, plus any valid
/// original reference data, even when that earlier row is now empty.
#[trace("FR-230-AC-78", "FR-106-AC-80")]
#[test]
fn nested_clock_domain_uses_actual_selectors_and_retains_inactive_seeds() {
    use fsl_semantics::model::clock_reference::identity::PlaceIdentity;
    let mut document: Json = serde_json::from_slice(&nested_layout::document(false)).unwrap();
    let mut reference = wire_type(
        &ident("ClockRef"),
        "unused",
        json!({"target":"ix://filament/native/Clock"}),
    );
    reference["kind"] = json!("reference");
    document["types"].as_array_mut().unwrap().push(reference);
    let mut field = wire_field("r", &ident("ClockRef"));
    field["presence"] = json!("optional");
    document["types"][1]["fields"]
        .as_array_mut()
        .unwrap()
        .push(field);
    document["types"][1]["operations"]
        .as_array_mut()
        .unwrap()
        .push(operation("point", &["r"]));
    let choices = |counts: &[usize], seed: Option<&str>| {
        let mut fields = nested_layout::fields(counts);
        fields["r"] = seed.map_or_else(
            || json!({"absent":{}}),
            |key| json!({"present":{"reference":{"population":ident("calls"),"key":key}}}),
        );
        let world = world_holding(
            serde_json::to_vec(&document).unwrap(),
            "",
            &only(
                &["point"],
                "post PointPresent using v on M::Call::point { present(self.r) }",
            ),
            fields,
        );
        let held = system(&world);
        let timed =
            TimedSystem::with_max_clocks(&held, "M", NonZeroU64::MIN, &crate::ctx()).unwrap();
        let initial = timed.initial(&crate::ctx()).unwrap().remove(0);
        assert_eq!(
            timed
                .live_clocks(initial.discrete(), &crate::ctx())
                .expect("admitted"),
            1
        );
        timed
            .steps(&initial, &mut crate::ctx())
            .unwrap()
            .into_iter()
            .map(|(_, post)| match field_of(&post, "c", "r") {
                Value::ClockReference(value) => value.text().to_owned(),
                Value::Reference(value) => value.object().as_str().to_owned(),
                other => panic!("clock identity, got {other:?}"),
            })
            .collect::<Vec<_>>()
    };
    let early = choices(&[1], None);
    assert_eq!(early.len(), 1);
    let sparse = choices(&[0, 0, 1], None);
    assert_eq!(sparse.len(), 1);
    let place =
        PlaceIdentity::decode(&sparse[0], filament_canonical::Limits::new(1 << 16)).unwrap();
    assert_eq!(
        place
            .indices
            .iter()
            .map(|s| s.index.as_str())
            .collect::<Vec<_>>(),
        ["2", "0"]
    );
    let mut expected = [early[0].clone(), sparse[0].clone()];
    expected.sort();
    let mut both = choices(&[0, 0, 1], Some(&early[0]));
    both.sort();
    assert_eq!(both, expected);
}

/// Every initial state of `timed`, visited under an ample context.
fn visit<E>(
    timed: &TimedSystem<'_, '_>,
    accept: impl FnMut(TimedState) -> Result<(), E>,
) -> Result<Result<(), E>, TimedStop> {
    timed.visit_initials(accept, &crate::ctx())
}

/// Whether `result` is the expansion stop of a cancellation with `cause`.
fn cancelled_by<E>(result: &Result<Result<(), E>, TimedStop>, cause: CancelCause) -> bool {
    matches!(
        result,
        Err(TimedStop::Expansion(stop))
            if stop.stop_record().is_some_and(|record| match cause {
                CancelCause::Requested => record.cause == fsl_foundation::stop_record::StopCause::Cancelled,
                CancelCause::Deadline => record.cause == fsl_foundation::stop_record::StopCause::Deadline,
            })
    )
}

/// Bounds over the route limits whose cancellation is `cancel`.
fn bounds_of(cancel: &Cancel) -> Bounds {
    Bounds::new(crate::support::route::LIMITS, cancel.clone())
}
