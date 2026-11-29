// SPDX-License-Identifier: AGPL-3.0-or-later
//! The exact checker refuses a claim whose `over` parameter has no instance,
//! and the EN-5 item settles it `no-instance`, rather than supplying a
//! vacuous probability proof.

use filament_exact::{Cancel, ValueType};
use fsl_analyze::analyze::claim_binding;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_eval::simulation::model::ModelSystem;
use fsl_foundation::RequestIndex;
use fsl_package::ObligationIdentity;
use fsl_replay::{ExactProbabilityCertificate, ExactProbabilityGraphError, ModelCheckLimits};
use ix_trace_rs::trace;

use crate::prob_world::{self, World};

const CLAIM: &str =
    "probabilistic Likely using inf on M over (m: M::Msg) under every scheduler on origin \
     { probability >= 0.95 [ eventually holds(m.delivered) ] }\n";

#[trace("TC-636", "FR-201")]
#[test]
fn the_checker_reports_an_empty_over_population_as_unsupported_binding() {
    let world = World::with_objects(&prob_world::link(CLAIM), &[]);
    let system = ModelSystem::new(world.subject().simulation)
        .expect("the empty bounded population must admit before checking the binding");
    let subject = world.checker();
    let claim = world.claim("Likely");
    let over = claim
        .over
        .as_ref()
        .expect("the claim has an over parameter");
    assert!(matches!(&over.value_type, ValueType::Reference(_)));
    assert!(system
        .instances(&over.value_type)
        .expect("the bounded population can enumerate its instances")
        .is_empty());
    assert_eq!(
        claim_binding(&system, claim).expect_err("zero instances cannot bind the claim"),
        ExactProbabilityGraphError::UnsupportedBinding,
    );

    let occurrence = claim
        .occurrence()
        .expect("the checked claim has a package identity");
    let item = ObligationIdentity::new(occurrence.node().clone(), None, 0);
    let limits = ModelCheckLimits::default();
    assert_eq!(
        subject.check_exact_reachability(
            world.package.graph().probabilistic_model().claims(),
            &item,
            &ExactProbabilityCertificate { values: Vec::new() },
            limits.limits.max_states,
            limits.limits.max_transitions,
            &Cancel::new(),
        ),
        Err(ExactProbabilityGraphError::UnsupportedBinding),
        "the public checker must refuse the empty binding before inspecting certificate values",
    );
}

/// FR-125-AC-13 and FR-201 "Instancing outcomes": over bounded universes and
/// an empty `initial` list the subject has no initial state, never no
/// instance. The producer's own binding and the checker's binding read it
/// through `claim_instances` and refuse it the same way, and the EN-5 item
/// settles `inconclusive`, `NoInitialState`, with no proof or counterexample.
#[trace("TC-636", "FR-201")]
#[trace("TC-520", "FR-125-AC-13")]
#[trace("TC-3241", "FR-201-AC-85")]
#[test]
fn a_subject_with_no_initial_state_refuses_the_binding_on_both_sides() {
    let world = World::with_initials(&prob_world::link(CLAIM), &[]);
    let system = ModelSystem::new(world.subject().simulation)
        .expect("a bounded subject with no initial state admits before binding");
    let claim = world.claim("Likely");
    let over = claim
        .over
        .as_ref()
        .expect("the claim has an over parameter");
    assert!(matches!(
        system.claim_instances(&over.value_type),
        Err(fsl_eval::simulation::model::NoClaimInstances::NoInitialState)
    ));
    assert_eq!(
        claim_binding(&system, claim).expect_err("no initial state cannot bind the claim"),
        ExactProbabilityGraphError::UnsupportedBinding,
    );

    let occurrence = claim
        .occurrence()
        .expect("the checked claim has a package identity");
    let item = ObligationIdentity::new(occurrence.node().clone(), None, 0);
    let limits = ModelCheckLimits::default();
    assert_eq!(
        world.checker().check_exact_reachability(
            world.package.graph().probabilistic_model().claims(),
            &item,
            &ExactProbabilityCertificate { values: Vec::new() },
            limits.limits.max_states,
            limits.limits.max_transitions,
            &Cancel::new(),
        ),
        Err(ExactProbabilityGraphError::UnsupportedBinding),
        "the checker's binding refuses the subject as the producer's does",
    );

    let engines = Engines::fsl().expect("the linked engines are admitted");
    let request = exact_probabilistic_item(
        RequestIndex::new(0),
        world.request("Likely", ModelCheckLimits::default()),
    );
    let records = analyze_items(
        &engines,
        vec![request],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
    );
    let [record] = records.as_slice() else {
        panic!("a subject with no initial state settles exactly one item: {records:?}");
    };
    let terminal = record
        .terminal()
        .expect("no initial state settles a terminal record, not a disposition");
    assert_eq!(
        terminal.value(),
        &fsl_replay::TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInitialState)
    );
    assert!(record.exact_probabilistic.is_none());
    assert!(record.counterexample().is_none());
}

#[trace("TC-762", "FR-281", "FR-203")]
#[trace("TC-3241", "FR-203-AC-34")]
#[test]
fn an_en5_item_over_no_instances_settles_no_instance_without_proof_or_counterexample() {
    let world = World::with_objects(&prob_world::link(CLAIM), &[]);
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let item = exact_probabilistic_item(
        RequestIndex::new(0),
        world.request("Likely", ModelCheckLimits::default()),
    );
    let records = analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
    );
    let [record] = records.as_slice() else {
        panic!("the empty population must still settle exactly one item: {records:?}");
    };
    let terminal = record
        .terminal()
        .expect("an empty population settles a terminal record, not a disposition");
    assert_eq!(
        terminal.value(),
        &fsl_replay::TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInstance)
    );
    assert!(record.exact_probabilistic.is_none());
    assert!(record.counterexample().is_none());
}
