// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual-position observation and the original graph-admission boundary.

use super::*;
use ix_trace_rs::trace;

fn world(activation: &str, predicate: &str) -> crate::timed_world::World {
    world_with_post(activation, predicate, "self.phase = 1 and self.late = true")
}

fn world_with_post(activation: &str, predicate: &str, post: &str) -> crate::timed_world::World {
    crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("arm", &["phase", "late"])]),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &format!(
            "{}\n\
            pre Arm using v on M::Call::arm {{ self.phase = 0 }}\n\
            post Armed using v on M::Call::arm {{ {post} }}\n\
            probabilistic Q using inf on M over (c: M::Call) under every scheduler {activation} {{ \
            long_run_fraction holds({predicate}) weighted by delay >= rational(1,2) }}",
            crate::timed_world::DENSE
        ),
    )
}

fn initial(
    builder: &mut Builder<
        '_,
        '_,
        '_,
        '_,
        crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    >,
    activation: Option<ActivationPhase>,
) -> DState {
    let initial = builder
        .timed
        .initial()
        .expect("the fixture initial domain constructs")
        .remove(0);
    DState {
        model: initial.discrete().clone(),
        clocks: builder
            .digital(initial.clocks())
            .unwrap_or_else(|_| panic!("initial clocks")),
        activation,
        corner: None,
        deadline: None,
        tail: Tail::Running,
        tied: Vec::new(),
        residual: None,
        window: None,
    }
}

fn start(
    builder: &mut Builder<
        '_,
        '_,
        '_,
        '_,
        crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    >,
    mut state: DState,
) -> usize {
    let truths = match builder
        .truths_at(&mut state, 0, &[])
        .unwrap_or_else(|_| panic!("initial read"))
    {
        Ok(truths) => truths,
        Err(_) => panic!("defined initial read"),
    };
    let monitor = if state.activation == Some(ActivationPhase::Waiting) {
        None
    } else {
        builder
            .deadline_start(&truths, &mut state, 0)
            .unwrap_or_else(|_| panic!("initial control"))
    };
    let key = builder
        .key_of(&state, 0, monitor, None)
        .unwrap_or_else(|_| panic!("initial key"));
    builder
        .intern(
            Target {
                key,
                state,
                truths,
                resolution: None,
                trace_step: None,
            },
            None,
            None,
            0,
        )
        .unwrap_or_else(|_| panic!("initial node"))
}

#[trace("FR-196-AC-30")]
#[test]
fn silent_delay_holds_truth_and_actual_idle_observation_reads_the_advanced_clock() {
    let world = world("on origin", "c.x >= 1 ms");
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let state = initial(&mut builder, None);
    let at = start(&mut builder, state.clone());
    let reads = builder.readings.len();
    let mut delayed = state.clone();
    delayed.clocks[0] = builder.scale;
    delayed.tail = Tail::IdleDelayed;
    let delayed = builder
        .arrive(at, delayed, builder.scale, &[], None, &[], |_| false)
        .unwrap_or_else(|_| panic!("silent delay"));
    assert_eq!(delayed.truths, [false]);
    assert_eq!(
        builder.readings.len(),
        reads,
        "no predicate read at the virtual wait"
    );
    let previous = delayed.state.clone();
    let mut observed = previous.clone();
    observed.tail = Tail::IdleReady;
    let nodes = builder.nodes.len();
    let pending = builder.pending_keys.len();
    builder.max_states = nodes;
    let observed = match builder
        .observe_post(at, &previous, observed, None, 0, None)
        .unwrap_or_else(|_| panic!("native observation does not admit graph state"))
    {
        Ok(target) => target,
        Err(_) => panic!("defined advanced clock"),
    };
    assert_eq!(observed.truths, [true]);
    assert_eq!(builder.nodes.len(), nodes);
    assert_eq!(builder.pending_keys.len(), pending);
    assert!(observed.trace_step.is_none());
    assert!(matches!(
        builder.retain_arrival(observed, &[], |_| false),
        Err(Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
            limit: ModelCheckLimit::ExactProbMaxStates,
            ..
        })))
    ));
}

#[trace("FR-875-AC-9", "FR-875-AC-10")]
#[test]
fn initial_each_first_undefined_preserves_guard_before_target_and_native_phase() {
    for (guard, role, phase) in [
        (
            "quotient(q.phase) > 0",
            super::super::PredicateRole::Activation,
            "waiting",
        ),
        ("true", super::super::PredicateRole::Target, "active"),
    ] {
        let profiles = format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::timed_hand_models::PROFILES,
        );
        let body = format!(
            "{}\n\
            function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
            pre Arm using v on M::Call::arm {{ self.phase = 0 }}\n\
            post Armed using v on M::Call::arm {{ self.phase = 1 and self.late = true }}\n\
            probabilistic Q using inf on M over (c: M::Call) under every scheduler on each (q: M::Call) when ({guard}) {{ \
            long_run_fraction holds(quotient(q.phase) > 0) weighted by delay >= rational(1,2) }}",
            crate::timed_world::DENSE,
        );
        let world = crate::timed_world::world_with_mode(
            &crate::timed_world::document(&["x"], &[("arm", &["phase", "late"])]),
            &profiles,
            &body,
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
        let cancel = Cancel::new();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &ExactProbLimits::default(),
            &cancel,
            Some(false),
            &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        )
        .unwrap();
        let Err(Halt::Undefined(path)) = builder.explore() else {
            panic!("initial undefined read")
        };
        assert_eq!(path.position, 0);
        assert!(path.steps.is_empty());
        assert!(matches!(path.read, UndefinedRead::Predicate(actual) if actual == role));
        assert_eq!(path.initial, 0);
        let raw: JsonValue =
            serde_json::from_slice(path.key.certificate_state.as_ref().unwrap().as_bytes())
                .unwrap();
        assert_eq!(raw[3], phase);
        assert!(
            !raw[1].is_null() && !raw[2].is_null(),
            "over and Each remain separate native identities"
        );
        assert!(raw[5].is_null(), "unread P leaves its monitor untouched");
    }
}

#[trace("FR-875-AC-9", "FR-875-AC-10")]
#[test]
fn actual_each_post_keeps_activation_sticky_when_the_guard_later_becomes_undefined() {
    let profiles = format!(
        "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
        crate::timed_hand_models::PROFILES,
    );
    let body = format!(
        "{}\n\
        function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
        pre Arm using v on M::Call::arm {{ self.phase = 0 }}\n\
        post Armed using v on M::Call::arm {{ self.phase = 1 and self.late = true }}\n\
        probabilistic Q using inf on M over (c: M::Call) under every scheduler on each (q: M::Call) when (quotient(1 - q.phase) > 0) {{ \
        long_run_fraction holds(q.late) weighted by delay >= rational(1,2) }}",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &[("arm", &["phase", "late"])]),
        &profiles,
        &body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let state = initial(&mut builder, Some(ActivationPhase::Waiting));
    let at = start(&mut builder, state);
    let previous = builder.nodes[at].state.clone();
    assert_eq!(previous.activation, Some(ActivationPhase::Active));
    let local = builder
        .local(&previous.model)
        .unwrap_or_else(|_| panic!("original local"));
    let enabled = builder
        .enabled(&local, &previous.model, &previous.clocks)
        .unwrap_or_else(|_| panic!("original enabled draw"));
    let post = &enabled[0].draws[0].posts[0];
    let reached = DState {
        model: post.model.clone(),
        clocks: post.clocks.clone(),
        ..previous.clone()
    };
    let target = match builder
        .observe_post(at, &previous, reached, None, 0, None)
        .unwrap_or_else(|_| panic!("actual post observation"))
    {
        Ok(target) => target,
        Err(_) => panic!("the activated guard must never be read again"),
    };
    assert_eq!(target.state.activation, Some(ActivationPhase::Active));
    assert_eq!(target.truths, [true]);
    assert!(target.trace_step.is_none());
    assert_eq!(builder.nodes.len(), 1);
}

#[trace("FR-875-AC-9", "FR-875-AC-10")]
#[test]
fn later_each_activation_precedes_the_first_undefined_target_at_the_actual_post() {
    let profiles = format!(
        "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
        crate::timed_hand_models::PROFILES,
    );
    let body = format!(
        "{}\n\
        function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
        pre Arm using v on M::Call::arm {{ self.phase = 0 }}\n\
        post Armed using v on M::Call::arm {{ self.phase = 1 and self.late = true }}\n\
        probabilistic Q using inf on M over (c: M::Call) under every scheduler on each (q: M::Call) when (q.late) {{ \
        long_run_fraction holds(quotient(q.phase * (1 - q.phase)) > 0) weighted by delay >= rational(1,2) }}",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &[("arm", &["phase", "late"])]),
        &profiles,
        &body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let state = initial(&mut builder, Some(ActivationPhase::Waiting));
    let at = start(&mut builder, state);
    let previous = builder.nodes[at].state.clone();
    assert_eq!(previous.activation, Some(ActivationPhase::Waiting));
    assert!(
        builder.nodes[at].truths.is_empty() && builder.readings.is_empty(),
        "undefined P is outside waiting scope"
    );
    let local = builder
        .local(&previous.model)
        .unwrap_or_else(|_| panic!("original local"));
    let enabled = builder
        .enabled(&local, &previous.model, &previous.clocks)
        .unwrap_or_else(|_| panic!("original enabled draw"));
    let post = &enabled[0].draws[0].posts[0];
    let reached = DState {
        model: post.model.clone(),
        clocks: post.clocks.clone(),
        ..previous.clone()
    };
    let expected = builder
        .model_key(&reached.model)
        .unwrap_or_else(|_| panic!("actual post key"));
    let Err((state, key, hit)) = builder
        .observe_post(at, &previous, reached, None, 0, None)
        .unwrap_or_else(|_| panic!("undefined is typed observation, not a fault"))
    else {
        panic!("the actual activating post has undefined P");
    };
    assert_eq!(state.activation, Some(ActivationPhase::Active));
    assert!(matches!(
        hit.read,
        UndefinedRead::Predicate(super::super::PredicateRole::Target)
    ));
    assert_eq!(hit.state_key, StateKey::from_canonical_bytes(expected));
    let raw: JsonValue =
        serde_json::from_slice(key.certificate_state.as_ref().unwrap().as_bytes()).unwrap();
    assert_eq!(raw[3], "active");
    assert!(raw[5].is_null());
    assert_eq!(builder.nodes.len(), 1);
}

#[trace("FR-196-AC-25")]
#[test]
fn certificate_key_attaches_the_actual_native_pending_draw_even_when_the_draw_is_empty() {
    let world = world("on origin", "c.late");
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let state = initial(&mut builder, None);
    let local = builder
        .local(&state.model)
        .unwrap_or_else(|_| panic!("original local"));
    let enabled = builder
        .enabled(&local, &state.model, &state.clocks)
        .unwrap_or_else(|_| panic!("original enabled draw"));
    let action = &enabled[0];
    let draw = &action.draws[0];
    assert!(draw.random.is_empty());
    let scheduled = system
        .scheduled_transition(draw.transition)
        .expect("actual original scheduled transition");
    let mut meter = system.fresh_meter();
    let mut used = 0;
    let identity_bytes = {
        let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut used, 1 << 20, &cancel);
        system
            .pending_transition_key_bytes_with_budget(
                &scheduled,
                &draw.random,
                IdentityLimits::default(),
                &mut admission,
                &cancel,
            )
            .unwrap()
    };
    let pending = Pending {
        identity: action.identity.clone(),
        random: draw.random.clone(),
        identity_bytes: identity_bytes.clone(),
    };
    let ordinary = builder
        .key_of(&state, 0, None, None)
        .unwrap_or_else(|_| panic!("ordinary key"));
    let drawn = builder
        .key_of(&state, 0, None, Some(pending))
        .unwrap_or_else(|_| panic!("native drawn key"));
    assert_ne!(drawn, ordinary);
    assert!(drawn.pending.as_ref().unwrap().random.is_empty());
    let before: JsonValue =
        serde_json::from_slice(ordinary.certificate_state.as_ref().unwrap().as_bytes()).unwrap();
    let after: JsonValue =
        serde_json::from_slice(drawn.certificate_state.as_ref().unwrap().as_bytes()).unwrap();
    assert_eq!(
        after[7],
        serde_json::from_slice::<JsonValue>(&identity_bytes).unwrap()
    );
    for index in 0..7 {
        assert_eq!(after[index], before[index]);
    }
}

#[trace("FR-196-AC-25")]
#[test]
fn a_native_post_resolution_retains_its_actual_complete_drawn_invocation() {
    let world = world_with_post(
        "on origin",
        "c.late",
        "(self.phase = 1 or self.phase = 2) and self.late = true",
    );
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let cancel = Cancel::new();
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let state = initial(&mut builder, None);
    let at = start(&mut builder, state.clone());
    let local = builder
        .local(&state.model)
        .unwrap_or_else(|_| panic!("native local"));
    let enabled = builder
        .enabled(&local, &state.model, &state.clocks)
        .unwrap_or_else(|_| panic!("native enabled post set"));
    let [action] = enabled.as_slice() else {
        panic!("one native invocation")
    };
    let [draw] = action.draws.as_slice() else {
        panic!("one actual empty draw")
    };
    assert!(draw.random.is_empty());
    assert_eq!(draw.posts.len(), 2);
    let expected = builder
        .with_key_budget(|budget| {
            let scheduled = system
                .scheduled_transition(draw.transition)
                .expect("independent native scheduled reference");
            system.pending_transition_key_bytes_with_budget(
                &scheduled,
                &draw.random,
                IdentityLimits::default(),
                budget,
                &cancel,
            )
        })
        .unwrap_or_else(|_| panic!("native reference drawn bytes"));
    let choice = ProductAction::Identity(action.identity.clone());
    let mut planned = Vec::new();
    builder
        .picked_edges_scaled(
            at,
            (&state, action),
            one(),
            &[],
            (&choice, true),
            &mut planned,
        )
        .unwrap_or_else(|_| panic!("native scheduler post resolution"));
    let [edge] = planned.as_slice() else {
        panic!("one drawn edge")
    };
    let pending = edge
        .target
        .key
        .pending
        .as_ref()
        .expect("current draw retained");
    assert_eq!(pending.identity_bytes, expected);
    assert!(pending.random.is_empty());
    assert_eq!(edge.target.resolution.as_ref().unwrap().successors.len(), 2);
    let key: JsonValue = serde_json::from_slice(
        edge.target
            .key
            .certificate_state
            .as_ref()
            .unwrap()
            .as_bytes(),
    )
    .unwrap();
    assert_eq!(
        key[7],
        serde_json::from_slice::<JsonValue>(&expected).unwrap()
    );
    assert_eq!(key[7][0], "drawn");
}

#[trace("FR-204-AC-21", "FR-196-AC-30")]
#[test]
fn a_legal_post_is_observed_before_its_later_undefined_kernel_is_expanded() {
    let world = crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &[])]),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile d = \"filament.value.integer-division.truncating/v1\";\n",
        &format!("{}\n\
            function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
            pre A using v on M::Call::a {{ self.phase = 0 }}\n\
            post APost using v on M::Call::a {{ self.phase = 1 }}\n\
            pre B using v on M::Call::b {{ if self.phase = 0 then true else quotient(1 - self.phase) > 0 }}\n\
            probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(quotient(1 - c.phase) >= 0) weighted by delay >= rational(1,2) }}",
            crate::timed_world::DENSE),
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let cancel = Cancel::new();
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let state = initial(&mut builder, None);
    let at = start(&mut builder, state.clone());
    let local = builder
        .local(&state.model)
        .unwrap_or_else(|_| panic!("defined initial kernels"));
    let choices = builder
        .enabled(&local, &state.model, &state.clocks)
        .unwrap_or_else(|_| {
            panic!("physical post qualification reads its invariants, not later kernels")
        });
    let reached = choices
        .iter()
        .flat_map(|choice| &choice.draws)
        .flat_map(|draw| &draw.posts)
        .find(|post| {
            matches!(
                builder.local(&post.model),
                Err(Halt::Refusal(ProductRefusal::UndecidedSuccessor(_)))
            )
        })
        .expect("the actual A post has an independently undefined next kernel");
    let reached = DState {
        model: reached.model.clone(),
        clocks: reached.clocks.clone(),
        ..state.clone()
    };
    let Err((_, _, hit)) = builder
        .observe_post(at, &state, reached, None, 0, None)
        .unwrap_or_else(|_| panic!("the reached target predicate owns the first actual read"))
    else {
        panic!("P is undefined at the same actual post, before any next kernel");
    };
    assert!(matches!(
        hit.read,
        UndefinedRead::Predicate(super::super::PredicateRole::Target)
    ));
}

#[trace("FR-204-AC-21")]
#[test]
fn native_tied_continuation_reads_the_updated_window_residual_and_restores_the_fire_cache() {
    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("a", &["late"]), ("b", &["late"])]),
        "profile timed = \"filament.temporal.timed/v1\";\n",
        &format!("{}\n\
            post A using v on M::Call::a {{ self.late = true }}\n\
            post B using v on M::Call::b {{ self.late = false }}\n\
            probabilistic Q using timed on M over (c: M::Call) under every scheduler on origin {{ \
            probability >= rational(1,2) [ always[0 ms, 2 ms] eventually[1 ms, 1 ms] holds(c.late) ] }}", crate::timed_world::DENSE),
    );
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(true),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let state = initial(&mut builder, None);
    let at = start(&mut builder, state);
    let previous = builder.nodes[at].state.clone();
    let mut fire = previous.clone();
    let elapsed = builder.scale;
    fire.clocks[0] = elapsed;
    builder
        .residual_after(previous.residual.as_ref().unwrap(), &mut fire, &[], elapsed)
        .unwrap_or_else(|_| panic!("native delayed pre-fire residual"));
    let cached = fire.residual.clone().unwrap();
    let mut expected = fire.clone();
    builder
        .residual_after(&cached, &mut expected, &[vec![true], vec![false]], 0)
        .unwrap_or_else(|_| {
            panic!("two actual ordered letters through the original residual owner")
        });
    let expected = residual::monitor_key_bytes(expected.residual.as_ref().unwrap());
    builder.race_residual = Some(cached.clone());
    let mut repeated = fire.clone();
    builder
        .residual_after(&cached, &mut repeated, &[vec![false]], 0)
        .unwrap_or_else(|_| panic!("adverse repeated pre-fire cache"));
    assert_ne!(
        expected,
        residual::monitor_key_bytes(repeated.residual.as_ref().unwrap()),
        "discarding the first true post leaves its old obligation incorrectly pending"
    );
    let local = builder
        .local(&fire.model)
        .unwrap_or_else(|_| panic!("original local"));
    let enabled = builder
        .enabled(&local, &fire.model, &fire.clocks)
        .unwrap_or_else(|_| panic!("original enabled identities"));
    let ordered = enabled
        .iter()
        .map(|action| action.identity.clone())
        .collect::<Vec<_>>();
    assert_eq!(ordered.len(), 2);
    let trajectory = builder
        .trajectory(&previous)
        .unwrap_or_else(|_| panic!("the original Ready trajectory"));
    let windows = builder
        .windows(&trajectory)
        .unwrap_or_else(|_| panic!("the complete original Ready windows"));
    assert!(windows.iter().all(|window| window.given.is_none()));
    let original_ready = windows
        .into_iter()
        .map(|window| window.identity)
        .collect::<Vec<_>>();
    assert_eq!(
        original_ready, ordered,
        "both original free identities are eligible and due in this native fixture"
    );
    let factors = [one(), one()];
    let mut planned = Vec::new();
    builder
        .chain_edges(
            DueSource::new(at, &fire, &original_ready),
            TieOrder {
                identities: &ordered,
                factors: &factors,
            },
            &one(),
            (one(), false, elapsed, &ordered[0]),
            None,
            &mut planned,
        )
        .unwrap_or_else(|_| panic!("one existing native physical chain"));
    assert_eq!(planned.len(), 1);
    assert_eq!(
        residual::monitor_key_bytes(planned[0].target.state.residual.as_ref().unwrap()),
        expected
    );
    assert_eq!(
        residual::monitor_key_bytes(builder.race_residual.as_ref().unwrap()),
        residual::monitor_key_bytes(&cached),
        "sibling original edges retain their pre-fire cache"
    );
}
