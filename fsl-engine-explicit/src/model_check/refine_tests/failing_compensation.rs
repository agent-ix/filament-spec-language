// SPDX-License-Identifier: AGPL-3.0-or-later
/// One concrete step of [`failing_compensation`]: along each abstract
/// path that fails the compensation of `inc`, the engine's label takes
/// the class of `add` and leaves the class of `inc` enabled and not
/// taken, so a loop along the path does not satisfy strong fairness of
/// `inc`.
#[trace("TC-657", "FR-212-AC-5")]
#[test]
fn a_loop_along_a_failed_compensation_attempt_starves_the_operation() {
    let world = failing_compensation();
    let systems = crate::model_check::refinement_protocol::subject::open_protocol_systems(
        &world.refinement(),
        &world.concrete_request(UNLIMITED),
        world.package(),
        vec![world.abstract_initial()],
        ModelInstance {
            population: key(SPEC, "counters"),
            key: "c".to_owned(),
        },
        &[],
    )
    .expect("the compensating protocol opens");
    let protocol = systems.abstract_protocol.as_ref().expect("a protocol side");
    let resident = Resident::new(None);
    let cancel = Cancel::new();
    let mut output = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: u64::MAX,
            output_bytes: u64::MAX,
        },
    );
    let mut inputs = 0;
    let state = systems
        .concrete
        .initial_states()
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let StepVerdict::Passes { post: position, .. } = check_protocol_initial_with_transition_limit(
        &world.refinement(),
        &systems.concrete,
        &systems.abstract_system,
        protocol,
        0,
        state.state(),
        u64::MAX,
        0,
        None,
        ClosureSearch::new(
            &resident,
            None,
            None,
            &mut inputs,
            None,
            &mut output,
            &cancel,
        ),
    )
    .expect("initial states settle")
    .verdict
    else {
        panic!("the root maps");
    };
    let (transition, post) = systems
        .concrete
        .successors(&state)
        .expect("the concrete state expands")
        .successors
        .into_iter()
        .next()
        .expect("bump is enabled");
    let StepVerdict::Passes { taken, .. } = check_protocol_step_with_transition_limit(
        &world.refinement(),
        &systems.concrete,
        &systems.abstract_system,
        protocol,
        &position,
        &ConcreteStep {
            position: 1,
            transition: Some(&ConcreteTransition::Model(transition.clone())),
            post: &post,
        },
        u64::MAX,
        0,
        None,
        ClosureSearch::new(
            &resident,
            None,
            None,
            &mut inputs,
            None,
            &mut output,
            &cancel,
        ),
    )
    .expect("the step uses no scratch storage")
    .verdict
    else {
        panic!("bump passes");
    };
    let traces = match *taken {
        Taken::ProtocolTraces(traces) => traces,
        Taken::ProtocolPathRefs(paths) => paths
            .iter()
            .map(crate::model_check::refinement_protocol::path::materialize_protocol_path_for_test)
            .collect(),
        other => panic!("bump takes protocol traces: {other:?}"),
    };
    let run_closure = |work_units| {
        let mut output = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units,
                output_bytes: u64::MAX,
            },
        );
        let mut closure_inputs = 0;
        let closure = crate::model_check::refinement_protocol::step::protocol_closure_traces(
            &world.refinement(),
            protocol,
            traces.clone(),
            u64::MAX,
            u64::MAX,
            None,
            ClosureSearch::new(
                &resident,
                None,
                None,
                &mut closure_inputs,
                None,
                &mut output,
                &cancel,
            ),
        );
        (closure, output.work_units())
    };
    let (exact_closure, exact_work) = run_closure(u64::MAX);
    assert!(exact_work > 0, "the closure admits actual protocol work");
    assert!(matches!(exact_closure, Ok((paths, _)) if !paths.is_empty()));
    let one_short = exact_work - 1;
    let (stopped_closure, consumed) = run_closure(one_short);
    assert_eq!(consumed, one_short);
    assert!(matches!(
        stopped_closure,
        Err(crate::model_check::refinement_protocol::step::ClosureError::Verdict(stop))
            if matches!(
                *stop,
                StepVerdict::Stopped(fsl_replay_base::result::terminal_data::ReachedLimit {
                    limit: ModelCheckLimit::EvaluationMeter { counter: filament_exact::LimitKind::WorkUnits },
                    value,
                }) if value == one_short
            )
    ));
    let fairness: Vec<_> = abstract_operation_fairness(&world.refinement())
        .cloned()
        .collect();
    let classes = abstract_classes(&systems.abstract_system, &fairness, &[])
        .expect("both constraints name declared operations");
    let mut run = Run {
        concrete_protocol: None,
        fairness: Vec::new(),
        accounting: None,
        refinement: &world.refinement(),
        concrete: &systems.concrete,
        abstract_system: &systems.abstract_system,
        abstract_protocol: Some(protocol),
        limits: ModelCheckLimits::default(),
        max_depth: None,
        meter: UNLIMITED,
        max_candidates: systems.abstract_system.max_candidates(),
        cancel: &cancel,
        retained: published_item_budget(UNLIMITED, &cancel),
        nodes: Vec::new(),
        known: SeenSet::new(),
        resident,
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        fingerprint_key_inputs: 0,
        queue: Frontier::new(None),
        scratch: None,
        initial_positions: Vec::new(),
        transitions: 0,
        edges: 0,
        horizon_cut: false,
        classes_of: abstract_classes,
    };
    let mut failed = 0;
    for path in traces.iter().filter(|path| {
        path.transitions
            .iter()
            .any(|step| step.kind() == StepKind::CFail)
    }) {
        let mut count = 0;
        let Ok(start_enabled) = run.protocol_enabled(protocol, &path.start, &mut count) else {
            panic!("the start expands");
        };
        let interior = path
            .candidates
            .split_last()
            .map_or(&[][..], |(_, interior)| interior);
        let Ok(label) =
            run.protocol_path_label(&start_enabled, interior, &path.transitions, &classes)
        else {
            panic!("the path labels");
        };
        let [add, inc] = label.as_slice() else {
            panic!("one class per constraint: {label:?}");
        };
        assert!(add.taken, "{label:?}");
        assert!(inc.enabled_somewhere && !inc.taken, "{label:?}");
        let mut relation = CandidateRelation::new();
        let lap = (0, path.start_key.clone());
        insert_relation_label(&mut relation, (lap.clone(), lap), label);
        assert!(!idempotent_has_fair_candidate(
            &relation, &classes, &fairness
        ));
        failed += 1;
    }
    assert!(failed > 0, "some path fails the compensation of inc");
}
