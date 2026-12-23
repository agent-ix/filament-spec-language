// SPDX-License-Identifier: AGPL-3.0-or-later
//! Current native keys and the cached fragments, including genuine COW.

use super::*;
use crate::simulation::model::key_budget::test_route;
use crate::simulation::model::origin_custody_tests::{
    cell, fixture, observe, parent_has_population,
};
use filament_exact::{Cancel, CancelCause, Stop};
use ix_trace_rs::trace;

#[trace("FR-120-AC-42")]
#[test]
fn prepared_keys_keep_current_state_and_equal_value_write_custody_live() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let state = &system.initial_base[0];
            let identity = IdentityLimits::default();
            let bounds = test_route::bounds(Cancel::new());
            let ctx = test_route::context(&bounds, 1 << 30);
            let expected = system
                .state_key_bytes_with_budget(state, identity, &ctx)
                .unwrap();
            let mut encoder = system.state_key_encoder(identity, &ctx).unwrap();
            let cold = encoder.encode(state, &ctx).unwrap();
            let warm = encoder.encode(state, &ctx).unwrap();
            assert_eq!(cold, expected);
            assert_eq!(warm, expected);
            assert!(
                !encoder.fragments.borrow().0.is_empty(),
                "the first key keeps its complete immutable fragments"
            );

            let scalar = cell(system, "versionNumber");
            let mut changed = state.clone();
            changed.set_cell(
                &scalar,
                Some(
                    filament_exact::StorageBox::admitted(
                        Value::Integer(Integer::from(2_u64)),
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .unwrap(),
                ),
            );
            let changed_native = system
                .state_key_bytes_with_budget(&changed, identity, &ctx)
                .unwrap();
            let changed_prepared = encoder.encode(&changed, &ctx).unwrap();
            assert_eq!(changed_prepared, changed_native);
            assert_ne!(
                changed_prepared, expected,
                "current values are never memoized"
            );

            let parent = cell(system, "parent");
            let mut rewritten = state.clone();
            let same = filament_exact::StorageBox::admitted(
                crate::test_support::copy(rewritten.cell(&parent).unwrap()),
                ctx.bounds(),
                ctx.builder(),
            )
            .unwrap();
            rewritten.set_cell(&parent, Some(same));
            assert!(parent_has_population(
                system,
                state,
                &observe(system, state)
            ));
            assert!(
                !parent_has_population(system, &rewritten, &observe(system, &rewritten)),
                "native owner sees the real same-value write's shadow"
            );
            assert_eq!(encoder.encode(&rewritten, &ctx).unwrap(), expected);
        }
    });
}

fn declaration(
    scope: &Scope<'_>,
    fragments: Option<&RefCell<Fragments>>,
    package: &str,
    node: &str,
) -> Result<Vec<u8>, ModelKeyError> {
    let mut value = match fragments {
        Some(fragments) => Bounded::with_fragments(scope, fragments),
        None => Bounded::new(scope),
    };
    value.scalar(Scalar::Declaration(
        crate::simulation::model::encode::DeclarationRecord { package, node },
    ))?;
    value.finish_bytes()
}

#[trace("FR-120-AC-42")]
#[test]
fn prepared_declaration_identity_compares_both_fields_and_survives_reordering() {
    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 1 << 30);
    let scope = Scope::admitted(IdentityLimits::default(), &ctx);
    let fragments = RefCell::new(Fragments(Vec::new()));
    let keys = [
        ("first/package", "same/node"),
        ("other/package", "same/node"),
        ("first/package", "other/node"),
    ];
    let mut written = Vec::new();
    for (package, node) in keys {
        let prepared = declaration(&scope, Some(&fragments), package, node).unwrap();
        assert_eq!(prepared, declaration(&scope, None, package, node).unwrap());
        written.push(prepared);
    }
    assert_ne!(written[0], written[1]);
    assert_ne!(written[0], written[2]);
    for ((package, node), expected) in keys.into_iter().zip(written).rev() {
        assert_eq!(
            declaration(&scope, Some(&fragments), package, node).unwrap(),
            expected
        );
    }
    assert_eq!(fragments.borrow().0.len(), 3);
}

#[trace("FR-120-AC-42")]
#[test]
fn a_failed_preparation_publishes_no_partial_fragment() {
    fixture(|source, _bare| {
        let state = &source.initial_base[0];
        let bounds = test_route::bounds(Cancel::new());
        let ctx = test_route::context(&bounds, 1 << 30);
        let identity = IdentityLimits { input_bytes: 1 };
        let mut encoder = source.state_key_encoder(identity, &ctx).unwrap();
        assert!(matches!(
            encoder.encode(state, &ctx),
            Err(ModelKeyError::Encoding(EncodingRefusal::Limit(_)))
        ));
        assert!(
            encoder.fragments.borrow().0.is_empty(),
            "failed preparation publishes no partial entry"
        );
    });
}

#[trace("FR-120-AC-42")]
#[test]
fn preparation_reports_the_observed_cancellation_cause() {
    fixture(|source, _bare| {
        let state = &source.initial_base[0];
        let cancel = Cancel::new();
        let bounds = test_route::bounds(cancel.clone());
        let ctx = test_route::context(&bounds, 1 << 30);
        let mut encoder = source
            .state_key_encoder(IdentityLimits::default(), &ctx)
            .unwrap();
        cancel.cancel(CancelCause::Deadline);
        let result = encoder.encode(state, &ctx);
        assert!(matches!(
            result,
            Err(ModelKeyError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::Deadline
        ));
    });
}

#[trace("FR-120-AC-42")]
#[test]
fn a_cached_fragment_keeps_its_builder_bytes_live_until_the_cache_drops() {
    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 1 << 30);
    let fragments = RefCell::new(Fragments(Vec::new()));
    {
        let scope = Scope::admitted(IdentityLimits::default(), &ctx);
        declaration(&scope, Some(&fragments), "first/package", "same/node").unwrap();
    }
    assert_eq!(fragments.borrow().0.len(), 1);
    assert!(
        ctx.builder().live() > 0,
        "the entry holds the bytes it retains after the scope that built it"
    );
    drop(fragments);
    assert_eq!(ctx.builder().live(), 0);
}

#[trace("FR-120-AC-42")]
#[test]
fn prepared_ordered_writer_keeps_ordinary_semantic_post_action_cancellation() {
    let cancel = Cancel::new();
    let bounds = test_route::bounds(cancel.clone());
    let ctx = test_route::context(&bounds, 1 << 30);
    let scope = Scope::admitted(IdentityLimits::default(), &ctx);
    let result = scope.canonical_preordered(|_| {
        let error = scope.refuse(ModelKeyError::Unsupported("semantic contract failure"));
        cancel.cancel(CancelCause::Deadline);
        Err(error)
    });
    assert!(matches!(
        result,
        Err(ModelKeyError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::Deadline
    ));
}
