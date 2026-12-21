// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual checked fairness, cancellation phases and caller admission ceilings.
use super::long_run_certificate::produce;
use crate::long_run_support::limits;
use crate::prob_world::{self, World};
use crate::route::{value_limits, TestRoot};
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, DispositionKind, Engines};
use fsl_analyze::analyze::{claim_binding, claim_identity, monitor_context};
use fsl_eval::simulation::model::ModelSystem;
use fsl_foundation::RequestIndex;
use fsl_replay::{
    read_probability_proof_document, BoundedFairProbabilityPhase, ExactProbabilityCertificateCheck,
    ModelCheckLimits, PhaseProbe, ProbabilityDocumentError,
};
use ix_trace_rs::trace;

const CLAIM: &str = "probabilistic Likely using ev on M over (m: M::Msg) under every scheduler fair weak Msg::send_a fair strong each Msg::send_b on origin { probability >= 0.95 [ eventually[0,2] holds(m.delivered) ] }\n";

fn assert_cancelled<T: std::fmt::Debug>(
    result: Result<T, ProbabilityDocumentError>,
    expected: CancelCause,
) {
    let Err(ProbabilityDocumentError::Cancelled(actual)) = result else {
        panic!("expected cancellation {expected:?}, got {result:?}");
    };
    assert_eq!(actual, expected);
}

#[trace("TC-1406", "FR-201-AC-50")]
#[test]
fn in_horizon_undefined_preserves_the_actual_owner_predicate_cause() {
    use filament_checked::model::probabilistic::Event;
    use filament_checked::model::probabilistic::ProbForm;
    use fsl_eval::simulation::model::PredicateReading;
    use fsl_eval::simulation::TransitionSystem;
    let source = CLAIM
        .replace(">= 0.95", "<= 0.5")
        .replace("eventually[0,2]", "eventually[0,0]");
    let valid = World::new(&prob_world::link(&source));
    let bytes = produce(&valid, "Likely");
    let undefined_source = format!(
        "function zero_mod using vc(n: Int[0, 2]): Boolean pure {{ 1 mod n = 0 }}\n{}",
        source.replace("holds(m.delivered)", "holds(zero_mod(m.attempts))")
    );
    let undefined = World::new_with_mode(&prob_world::link(&undefined_source), CheckMode::Kernel);
    let system =
        ModelSystem::new(undefined.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let subject = undefined.checker();
    let claim = undefined.claim("Likely");
    let item = claim_identity(claim).unwrap();
    assert_ne!(item, claim_identity(valid.claim("Likely")).unwrap());
    let root = TestRoot::new();
    let mut exec = root.exec();
    let mut document = read_probability_proof_document(&bytes, limits(), &mut exec).unwrap();
    document.document_mut().identity = item.clone();
    let bytes =
        fsl_replay::write_probability_proof_document(&document, limits(), &mut exec).unwrap();
    let item_exec = fsl_analyze::exact_probabilistic::ItemExec::new(
        root.exec(),
        limits().state_edge_visits,
    );
    let binding = claim_binding(&system, claim, &item_exec).unwrap().unwrap();
    let ProbForm::Probability {
        event: Event::Formula { formula, .. },
        ..
    } = &claim.form()
    else {
        panic!("the bounded event must remain a checked formula");
    };
    let context = monitor_context(claim, Some(&binding.reference)).unwrap();
    let evaluator_formula = formula.formula();
    let monitor =
        fsl_eval::automaton::QualifiedBoundedMonitor::new(evaluator_formula, &context, u64::MAX)
            .unwrap();
    let predicate = formula.condition(monitor.atom().index()).unwrap();
    let initial = system
        .try_initial(&mut exec)
        .expect("the fixture native initial domain constructs");
    let reading = system
        .state_predicates(
            &initial[0],
            &[(predicate, Some(&binding.reference))],
            &mut exec,
        )
        .unwrap()
        .remove(0);
    let PredicateReading::Undefined { cause, .. } = reading else {
        panic!("the actual input must evaluate as undefined, not refuse or return false");
    };
    let result = subject.check_document(
        undefined.package.checked().probabilistic_model().claims(),
        &item,
        &bytes,
        limits(),
        &mut exec,
    );
    let Err(ProbabilityDocumentError::UndefinedPredicate(actual)) = result else {
        panic!("the exact undefined predicate cause is returned: {result:?}");
    };
    assert_eq!(actual, cause);
}

#[trace("TC-1406", "FR-201-AC-47", "FR-201-AC-48", "FR-201-AC-50")]
#[test]
fn actual_fairness_stages_preserve_requested_deadline_and_caller_ceilings() {
    let world = World::new(&prob_world::link(CLAIM));
    let bytes = produce(&world, "Likely");
    let root = TestRoot::new();
    let mut exec = root.exec();
    assert!(read_probability_proof_document(&bytes, limits(), &mut exec)
        .unwrap()
        .is_bounded_fair());
    let subject = world.checker();
    let item = claim_identity(world.claim("Likely")).unwrap();
    let claims = world.package.checked().probabilistic_model().claims();
    for phase in [
        BoundedFairProbabilityPhase::Intake,
        BoundedFairProbabilityPhase::Declaration,
        BoundedFairProbabilityPhase::Metadata,
        BoundedFairProbabilityPhase::Graph,
        BoundedFairProbabilityPhase::Equality,
    ] {
        let mut probe = PhaseProbe::watching();
        let control = subject
            .check_bounded_fair_observing(claims, &item, &bytes, limits(), &mut exec, &mut probe)
            .unwrap();
        assert!(probe.has_reached(phase));
        assert!(matches!(
            control,
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            let cancelled_root = TestRoot::with_cancel(&cancel);
            let mut cancelled_exec = cancelled_root.exec();
            let mut probe = PhaseProbe::stopping_at(phase, cause);
            let stopped = subject.check_bounded_fair_observing(
                claims,
                &item,
                &bytes,
                limits(),
                &mut cancelled_exec,
                &mut probe,
            );
            assert!(probe.has_reached(phase), "phase {phase:?}");
            assert_cancelled(stopped, cause);
        }
    }
    for cap in 0..6 {
        let mut narrow = limits();
        let mut value = value_limits();
        match cap {
            0 => narrow.bytes = 0,
            1 => narrow.storage_bytes = 0,
            2 => narrow.states = 0,
            3 => narrow.edges = 0,
            4 => narrow.scalar_bits = 0,
            5 => value.integer_bits = 0,
            _ => unreachable!(),
        }
        let narrow_root = TestRoot::with_limits(value, &Cancel::new());
        let mut narrow_exec = narrow_root.exec();
        let stopped = subject.check_document(claims, &item, &bytes, narrow, &mut narrow_exec);
        assert!(
            matches!(
                stopped,
                Err(ProbabilityDocumentError::Limit { .. }
                    | ProbabilityDocumentError::Stopped(_)
                    | ProbabilityDocumentError::IntegerText { .. })
            ),
            "cap {cap}: {stopped:?}"
        );
    }
}

#[trace("TC-1406", "FR-201-AC-47")]
#[trace("TC-3241", "FR-203-AC-34")]
#[test]
fn empty_multiple_bindings_and_refuted_fair_bound_never_emit_new_profile_proofs() {
    let model = prob_world::link(CLAIM);
    let empty = World::with_objects(&model, &[]);
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                empty.request("Likely", ModelCheckLimits::default()),
                output_limits.value,
            )],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert!(matches!(
        records[0]
            .terminal()
            .expect("no instance is a terminal record")
            .value(),
        fsl_replay::TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInstance)
    ));
    assert!(records[0].exact_probabilistic.is_none());
    assert!(records[0].counterexample().is_none());
    for world in [
        World::with_objects(&model, &["a", "b"]),
        World::new(&prob_world::link(&CLAIM.replace("0.95", "0.97"))),
    ] {
        let records = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &Engines::fsl().unwrap(),
                vec![exact_probabilistic_item(
                    RequestIndex::new(0),
                    world.request("Likely", ModelCheckLimits::default()),
                    output_limits.value,
                )],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        };
        assert!(records[0].terminal().is_none());
        assert!(
            matches!(&records[0].settlement, fsl_analyze::analyze::AnalysisSettlement::Disposed(disposal) if disposal.kind == DispositionKind::Unsupported)
        );
    }
    for threshold in ["0", "1"] {
        assert!(World::try_new(&prob_world::link(&CLAIM.replace("0.95", threshold))).is_err());
    }
}

#[trace("TC-1406", "FR-201-AC-47", "FR-201-AC-48", "FR-201-AC-50")]
#[test]
fn multiple_receivers_require_actual_markov_draws_and_keep_each_identity() {
    use fsl_eval::simulation::TransitionSystem;
    let global = CLAIM
        .replace("over (m: M::Msg) ", "")
        .replace("holds(m.delivered)", "holds(true)");
    let invalid = World::with_objects(&prob_world::link(&global), &["a", "b"]);
    let invalid_system =
        ModelSystem::new(invalid.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let initial = invalid_system
        .try_initial(&mut exec)
        .expect("the fixture native initial domain constructs");
    let actions = invalid_system
        .actions(&initial[0], &mut exec)
        .unwrap()
        .unwrap();
    assert!(
        actions
            .iter()
            .flat_map(|action| &action.draws)
            .any(|draw| draw.successors.len() > 1),
        "a self-only postcondition with a type-wide frame leaves other receivers unresolved"
    );
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                invalid.request("Likely", ModelCheckLimits::default()),
                output_limits.value,
            )],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert!(records[0].terminal().is_none());
    assert!(
        matches!(&records[0].settlement, fsl_analyze::analyze::AnalysisSettlement::Disposed(disposal) if disposal.kind == DispositionKind::Unsupported)
    );
    let mut model = prob_world::link(&global);
    for operation in &mut model.operations {
        operation.modifies.clear();
    }
    model.body = model.body.replace(
        "self.attempts - pre(self.attempts) = 1 and self.delivered = (not lost)",
        "self.attempts = pre(self.attempts) and self.delivered = pre(self.delivered)",
    );
    let world = World::with_objects(&model, &["a", "b"]);
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                world.request("Likely", ModelCheckLimits::default()),
                output_limits.value,
            )],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let terminal = records[0].terminal().unwrap_or_else(|| {
        panic!(
            "actual multi-receiver admission: {:?}",
            records[0].settlement
        )
    });
    let bytes = terminal.exact_certificate_document().unwrap().to_vec();
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let subject = world.checker();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let initial = system
        .try_initial(&mut exec)
        .expect("the fixture native initial domain constructs");
    let actions = system
        .actions(&initial[0], &mut exec)
        .unwrap()
        .unwrap();
    assert_eq!(actions.len(), 4);
    let receivers: std::collections::BTreeSet<_> = actions
        .iter()
        .map(|action| action.identity.receiver.clone())
        .collect();
    assert_eq!(receivers.len(), 2);
    assert!(actions
        .iter()
        .flat_map(|action| &action.draws)
        .all(|draw| draw.successors.len() == 1));
    let item = claim_identity(world.claim("Likely")).unwrap();
    let root = TestRoot::new();
    let mut exec = root.exec();
    assert!(matches!(
        subject.check_document(
            world.package.checked().probabilistic_model().claims(),
            &item,
            &bytes,
            limits(),
            &mut exec
        ),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
}
