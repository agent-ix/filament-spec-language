// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201 "Instancing outcomes": a claim with no initial state or no admitted
//! instance is that outcome from the claim binding, the checker and the EN-5
//! item, never an unsupported binding or a vacuous probability proof.

use filament_exact::{Cancel, ValueType};
use fsl_analyze::analyze::claim_binding;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_eval::simulation::model::ModelSystem;
use fsl_foundation::RequestIndex;
use fsl_package::ObligationIdentity;
use fsl_replay::{
    ExactProbabilityCertificate, ExactProbabilityCertificateCheck, ExactProbabilityGraphError,
    ModelCheckLimits,
};
use ix_trace_rs::trace;

use crate::long_run_certificate::produce;
use crate::long_run_support::limits as document_limits;
use crate::prob_world::{self, World};

const CLAIM: &str =
    "probabilistic Likely using inf on M over (m: M::Msg) under every scheduler on origin \
     { probability >= 0.95 [ eventually holds(m.delivered) ] }\n";

#[trace("TC-3241", "FR-201-AC-85", "FR-203-AC-35")]
#[test]
fn an_empty_over_population_is_no_instance_from_the_binding_and_the_checker() {
    let world = World::with_objects(&prob_world::link(CLAIM), &[]);
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the empty bounded population must admit before checking the binding");
    let subject = world.checker();
    let claim = world.claim("Likely");
    let over = claim.over().expect("the claim has an over parameter");
    assert!(matches!(&over.1, ValueType::Reference(_)));
    assert!(system
        .instances(over.1)
        .expect("the bounded population can enumerate its instances")
        .is_empty());
    assert_eq!(
        claim_binding(&system, claim).expect_err("zero instances cannot bind the claim"),
        ExactProbabilityGraphError::NoInstance,
    );

    let occurrence = claim
        .claim()
        .occurrence()
        .expect("the checked claim has a package identity");
    let item = ObligationIdentity::new(occurrence.node().clone(), None, 0);
    let limits = ModelCheckLimits::default();
    assert_eq!(
        subject.check_exact_reachability(
            world.package.checked().probabilistic_model().claims(),
            &item,
            &ExactProbabilityCertificate { values: Vec::new() },
            limits.limits.max_states,
            limits.limits.max_transitions,
            &Cancel::new(),
        ),
        Ok(ExactProbabilityCertificateCheck::NoInstance),
        "the checker decides instancing before inspecting certificate values",
    );
}

/// FR-125-AC-13 and "Instancing outcomes": over bounded universes and
/// an empty `initial` list the subject has no initial state, never no
/// instance. The producer's own binding and the checker's binding read it
/// through `claim_instances` and report the same cause, and the EN-5 item
/// settles `inconclusive`, `NoInitialState`, with no proof or counterexample.
#[trace("TC-636")]
#[trace("TC-520", "FR-125-AC-13")]
#[trace("TC-3241", "FR-201-AC-85")]
#[test]
fn a_subject_with_no_initial_state_is_that_outcome_on_both_sides() {
    let world = World::with_initials(&prob_world::link(CLAIM), &[]);
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("a bounded subject with no initial state admits before binding");
    let claim = world.claim("Likely");
    let over = claim.over().expect("the claim has an over parameter");
    assert!(matches!(
        system.claim_instances(over.1),
        Err(fsl_eval::simulation::model::NoClaimInstances::NoInitialState)
    ));
    assert_eq!(
        claim_binding(&system, claim).expect_err("no initial state cannot bind the claim"),
        ExactProbabilityGraphError::NoInitialState,
    );

    let occurrence = claim
        .claim()
        .occurrence()
        .expect("the checked claim has a package identity");
    let item = ObligationIdentity::new(occurrence.node().clone(), None, 0);
    let limits = ModelCheckLimits::default();
    assert_eq!(
        world.checker().check_exact_reachability(
            world.package.checked().probabilistic_model().claims(),
            &item,
            &ExactProbabilityCertificate { values: Vec::new() },
            limits.limits.max_states,
            limits.limits.max_transitions,
            &Cancel::new(),
        ),
        Ok(ExactProbabilityCertificateCheck::NoInitialState),
        "the checker reports the cause the producer's binding does",
    );

    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let request = exact_probabilistic_item(
        RequestIndex::new(0),
        world.request("Likely", ModelCheckLimits::default()),
    );
    let records = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![request],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let [record] = records.as_slice() else {
        panic!("a subject with no initial state settles exactly one item: {records:?}");
    };
    let terminal = record
        .terminal()
        .expect("no initial state settles a terminal record, not a disposition");
    assert!(matches!(
        terminal.value(),
        fsl_replay::TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInitialState)
    ));
    assert!(record.exact_probabilistic.is_none());
    assert!(record.counterexample().is_none());
}

#[trace("TC-762")]
#[trace("TC-3241", "FR-203-AC-34")]
#[test]
fn an_en5_item_over_no_instances_settles_no_instance_without_proof_or_counterexample() {
    let world = World::with_objects(&prob_world::link(CLAIM), &[]);
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        RequestIndex::new(0),
        world.request("Likely", ModelCheckLimits::default()),
    );
    let records = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let [record] = records.as_slice() else {
        panic!("the empty population must still settle exactly one item: {records:?}");
    };
    let terminal = record
        .terminal()
        .expect("an empty population settles a terminal record, not a disposition");
    assert!(matches!(
        terminal.value(),
        fsl_replay::TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInstance)
    ));
    assert!(record.exact_probabilistic.is_none());
    assert!(record.counterexample().is_none());
}

const ON_EACH: &str = "probabilistic Likely using inf on M under Even on each (m: M::Msg) \
     when (not m.delivered) { probability >= 0.95 [ eventually holds(m.delivered) ] }\n";

/// FR-203-AC-35: the checker, called directly with the claim's own document,
/// returns the instancing outcome for an `on each` claim and for one that is
/// not. Each expected cause is stated here, from FR-125's order.
#[trace("TC-3241", "FR-203-AC-35", "FR-201-AC-85")]
#[test]
fn the_document_form_called_directly_returns_the_instancing_outcome() {
    for body in [CLAIM, ON_EACH] {
        let model = prob_world::link(body);
        let bytes = produce(&World::new(&model), "Likely");
        for (world, expected) in [
            (
                World::with_initials(&model, &[]),
                ExactProbabilityCertificateCheck::NoInitialState,
            ),
            (
                World::with_objects(&model, &[]),
                ExactProbabilityCertificateCheck::NoInstance,
            ),
        ] {
            let item = fsl_analyze::analyze::claim_identity(world.claim("Likely"))
                .expect("the claim's identity");
            let checked = world.checker().check_document(
                world.package.checked().probabilistic_model().claims(),
                &item,
                &bytes,
                document_limits(),
                &Cancel::new(),
            );
            assert!(
                matches!(checked, Ok(actual) if actual == expected),
                "{body}"
            );
        }
    }
}

/// FR-203-AC-37: a claim form EN-5 does not admit still settles
/// `no-initial-state` over an empty `initial` list, with or without `over`.
#[trace("TC-3241", "FR-203-AC-37")]
#[test]
fn an_unadmitted_form_over_no_initial_state_settles_no_initial_state() {
    const OVER: &str =
        "probabilistic Likely using inf on M over (m: M::Msg) under every scheduler fair weak Msg::send_a on origin \
         { probability >= 0.95 [ always holds(m.delivered) ] }\n";
    const NO_OVER: &str = "probabilistic Likely using inf on M under every scheduler fair weak Msg::send_a on origin \
         { probability >= 0.95 [ always holds(true) ] }\n";
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let settle = |world: &World| {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(
            RequestIndex::new(0),
            world.request("Likely", ModelCheckLimits::default()),
        );
        let mut records = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        };
        records.remove(0)
    };
    for body in [OVER, NO_OVER] {
        let model = prob_world::link(body);
        // The positive control: with an initial state the form is not admitted.
        let admitted = settle(&World::new(&model));
        assert!(
            !matches!(
                admitted.terminal().map(|terminal| terminal.value()),
                Some(fsl_replay::TerminalValue::Proved { .. } | fsl_replay::TerminalValue::Refuted)
            ),
            "{body}: {admitted:?}"
        );
        let record = settle(&World::with_initials(&model, &[]));
        assert!(
            matches!(
                record.terminal().map(|terminal| terminal.value()),
                Some(fsl_replay::TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::NoInitialState
                ))
            ),
            "{body}: {record:?}"
        );
    }
}
