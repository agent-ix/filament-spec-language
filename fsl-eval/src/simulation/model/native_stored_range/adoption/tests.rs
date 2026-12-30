// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same reference can have different provenance after an unrelated write.

use super::*;
use crate::simulation::model::{
    handler_anchor, native_expansion::single_successor_page, origin_custody_tests,
    NativeExpansionOrdinal, NativePostKeyOutcome, StepEffect,
};
use crate::simulation::{
    explore::TransitionSystem, test_route, NativeCandidateWrite, NativeInitialStates,
    NativeModelIr, NativeRowOrdinal,
};
use fsl_replay_base::model_check::spill::{Scratch, SeenSet};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;

#[test]
#[trace("FR-226-AC-9", "FR-1097-AC-9")]
fn stored_session_unrelated_write_keeps_a_generated_reference_shadow() {
    origin_custody_tests::fixture(|mut system, _| {
        let bounds = test_route::bounds();
        let ctx = test_route::root(&bounds);
        super::super::tests::stage_equal_reference(&mut system);
        let generated = system.generated_initial().pull(&ctx).unwrap().unwrap();
        let arena = ModelRowArena::new();
        let mut meter = || Ok::<_, std::convert::Infallible>(());
        let source = NativeStoredParentRow::from_model_state(
            NativeParentOrdinal(7),
            &arena,
            &system,
            &generated,
            &ctx,
            &mut meter,
        )
        .unwrap();
        let source_mask = source.origin_custody.as_ref().unwrap().writes().unwrap();
        let layout = system.native_state_layout(&ctx, &mut meter).unwrap();
        let shape = layout.packed_row_shape().unwrap();
        let object = layout
            .objects
            .iter()
            .position(|row| row.identity.key == b"c1")
            .unwrap();
        let field = layout.objects[object].variants[0]
            .fields
            .iter()
            .find(|slot| slot.name == "versionNumber")
            .unwrap()
            .index;
        let model = Arc::new(NativeModelIr {
            layout,
            initial: NativeInitialStates::ReferenceGenerator,
            operations: vec![],
            invariants: vec![],
        });
        let bytes = arena
            .with_row(source.row(), |row| row[..shape.logical_byte_len()].to_vec())
            .unwrap();
        let candidate = NativeExpansionCandidate {
            parent: source.ordinal,
            ordinal: NativeExpansionOrdinal(0),
            global_ordinal: NativeRowOrdinal(35),
            model: model.clone(),
            operation: 0,
            receiver: object as u32,
            argument_ranks: vec![],
            predecessor: Arc::from(bytes.clone()),
            disposition: NativeExpansionCandidateDisposition::Successor,
            post_state: Some(bytes),
            writes: vec![NativeCandidateWrite {
                object: object as u32,
                variant: 0,
                field,
            }],
            invariants: vec![],
            transition_key: None,
        };
        let make_page = |session_id| NativeStoredParentSessionPage {
            session_id,
            source_row: source.row.clone(),
            model: Some(model.clone()),
            owner: system.observation_owner.clone(),
            shape,
            page: single_successor_page(candidate.clone()),
            global_base: candidate.global_ordinal,
            origin_custody: source.origin_custody.clone(),
        };
        let page = make_page(41);
        let other = make_page(42);
        let NativeExpansionPageEvent::Candidate(row) = &page.events[0] else {
            unreachable!()
        };
        let NativeExpansionPageEvent::Candidate(other_row) = &other.events[0] else {
            unreachable!()
        };
        let deltas = page
            .candidate_origin_deltas(&system, &ctx, &mut meter)
            .unwrap()
            .unwrap();
        let other_deltas = other
            .candidate_origin_deltas(&system, &ctx, &mut meter)
            .unwrap()
            .unwrap();
        let key = |outcome| match outcome {
            NativePostKeyOutcome::Encoded(key) | NativePostKeyOutcome::Projected(key) => key,
            error => panic!("{error:?}"),
        };
        let valid = key(page.post_key(&system, row, &ctx).unwrap());
        let foreign = key(other.post_key(&system, other_row, &ctx).unwrap());

        let mut seen = SeenSet::new();
        let mut scratch = None;
        seen.insert(&encoded_key(&valid), 41, None, &mut scratch)
            .unwrap();
        assert_eq!(seen.get_projection(&valid).unwrap(), Some(41));

        let mut spilled = SeenSet::new();
        let mut scratch = Some(Scratch::create("seen-set").unwrap());
        spilled
            .insert(&encoded_key(&valid), 73, Some(1), &mut scratch)
            .unwrap();
        assert_eq!(spilled.get_projection(&valid).unwrap(), Some(73));
        spilled.close().unwrap();
        let (concrete, _) = system
            .state_key(&generated, system.identity_limits(), &ctx)
            .unwrap();
        assert!(valid.bytes().eq(concrete));
        let encoded = system
            .encoded_state_key(&generated, system.identity_limits(), &ctx)
            .unwrap();
        assert!(valid.bytes().eq(encoded.as_bytes().iter().copied()));
        let adopt = |key, origins| {
            page.adopt_successor(row, key, Some(origins), NativeParentOrdinal(8), &arena)
        };
        assert!(matches!(
            adopt(&foreign, &deltas),
            Err(NativeAdoptionError::Binding)
        ));
        assert!(matches!(
            adopt(&valid, &other_deltas),
            Err(NativeAdoptionError::Binding)
        ));
        let adopted = adopt(&valid, &deltas).unwrap();
        let custody = adopted.origin_custody.as_ref().unwrap();
        assert!(Arc::ptr_eq(source_mask, custody.writes().unwrap()));
        // The child owns the resulting indices and inherited shadow mask.
        drop(deltas);
        drop(other_deltas);
        drop(page);
        drop(other);
        drop(source);
        let observation = system
            .reference_model()
            .observation_with_origins_with_budget(
                generated.state(),
                DocumentRef {
                    authority: "test".into(),
                    identity: "adopted".into(),
                },
                custody.indices(),
                custody.writes().map(AsRef::as_ref),
                &bounds,
                ctx.builder(),
            )
            .unwrap();
        assert!(!origin_custody_tests::parent_has_population(
            &system,
            &generated,
            &observation
        ));
        let synchronous = generated.reached_native(
            &system.observation_owner,
            generated.state().clone(),
            handler_anchor("step"),
            StepEffect {
                created: vec![],
                deleted: vec![],
                changed: vec![],
                result: None,
                written: vec![],
            },
            custody.indices().clone(),
        );
        assert!(!origin_custody_tests::parent_has_population(
            &system,
            &synchronous,
            &origin_custody_tests::observe(&system, &synchronous)
        ));
    });
}

fn encoded_key(key: &crate::simulation::model::NativeKeyProjection) -> Vec<u8> {
    key.bytes().collect()
}
