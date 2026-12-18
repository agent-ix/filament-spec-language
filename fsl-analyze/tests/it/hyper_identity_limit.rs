// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-163-AC-14: the product-closure key reader keeps the identity limit it
//! is given instead of selecting a fresh default.

use filament_exact::Cancel;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::model_check::{retain, ProductStateId};
use fsl_eval::hyper::{CheckedHyperLetters, CheckedStepMatch, ProjectedInputs, ProjectedProduct};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{product_state_key, ModelCheckLimits};
use ix_trace_rs::trace;

use crate::counter::UNLIMITED;
use crate::hyper_world::{instance, Vault, World};

/// A product key that encodes within the default identity ceiling is refused
/// under a one-byte ceiling and accepted, byte for byte, under a larger one.
#[trace("FR-163-AC-14")]
#[test]
fn a_product_key_keeps_the_callers_nondefault_identity_limit() {
    let declaration = crate::hyper_projected_support::aligned(&[])
        .replace("v.l", "v.h")
        .replace("v.h @ a = v.h @ b", "v.h @ a != v.h @ b");
    let world = World::busy(
        Vault::Busy,
        &crate::hyper_projected_support::IDLE,
        &declaration,
    );
    let subject = world.subject();
    let system = ModelSystem::new(subject.simulation.clone()).expect("subject");
    let systems = vec![&system; world.extra.clause.quantifiers().len()];
    let letters = CheckedHyperLetters::new(
        &world.package,
        &world.extra.evaluator_clause,
        systems.clone(),
    )
    .expect("letters");
    let matcher = CheckedStepMatch::new(&world.package, &world.extra.evaluator_clause);
    let cancel = Cancel::new();
    let instance = instance();
    let limits = ModelCheckLimits::default();
    let mut product = ProjectedProduct::new(ProjectedInputs {
        systems,
        instance: &instance,
        body: world.extra.evaluator_clause.formula(),
        profile: world.extra.evaluator_clause.profile(),
        align_skip: world.extra.evaluator_clause.align_skip(),
        letters: &letters,
        matcher: Some(&matcher),
        max_automaton_states: limits.max_automaton_states,
        meter: UNLIMITED,
        work_admission: &fsl_eval::hyper::UNLIMITED_HYPER_WORK_ADMISSION,
        cancel: &cancel,
    })
    .expect("projected product");
    product.start().expect("initial letters");
    let explored = retain(
        &product,
        limits.limits,
        IdentityLimits::default(),
        None,
        || false,
    )
    .expect("retained product");
    let state = explored
        .graph
        .state_at(&product, ProductStateId::from_index(0))
        .expect("the retained product path replays");
    let key = product.key(&state);

    let default = product_state_key(&key, IdentityLimits::default()).expect("default ceiling");
    assert!(
        product_state_key(&key, IdentityLimits::default().with_input_bytes(1)).is_err(),
        "a one-byte identity ceiling must refuse the key"
    );
    let wide = product_state_key(&key, IdentityLimits::default().with_input_bytes(1 << 20))
        .expect("a wider ceiling");
    assert_eq!(default, wide);
}
