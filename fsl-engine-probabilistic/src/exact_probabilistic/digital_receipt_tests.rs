#[cfg(test)]
mod receipt_tests {
    use super::*;
    use ix_trace_rs::trace;

    fn world() -> crate::timed_world::World {
        crate::timed_world::world_with_mode(
            &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &[])]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile d = \"filament.value.integer-division.truncating/v1\";\n",
            &format!(
                "{}\n\
                 function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
                 pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                 post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                 pre B using v on M::Call::b {{ self.phase = 0 }}\n\
                 delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
                 delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
                 workload W on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
                 probabilistic Q using inf on M over (c: M::Call) under W on origin {{ \
                 long_run_fraction holds(quotient(1 - c.phase) >= 0) weighted by delay >= rational(1,2) }}",
                crate::timed_world::DENSE,
            ),
            filament_semantic_value::checking::CheckMode::Kernel,
        )
    }

    #[trace("FR-196-AC-14", "FR-196-AC-31", "FR-203-AC-33")]
    #[test]
    fn undefined_digital_mixed_receipt_names_every_positive_original_row_before_reading_the_post() {
        let world = crate::timed_world::world_with_mode(
            &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &[])]),
            "profile timed = \"filament.temporal.timed/v1\";\n\
             profile d = \"filament.value.integer-division.truncating/v1\";\n",
            &format!("{}\n\
                function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
                pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                pre B using v on M::Call::b {{ self.phase = 0 and self.x >= 1 ms and self.x <= 2 ms }}\n\
                delay M::Call::a ~ discrete {{ 1 ms: 1, 3 ms: 1 }};\n\
                workload W on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
                probabilistic Q using timed on M over (c: M::Call) under W on origin {{ \
                expected elapsed until holds(quotient(1 - c.phase) < 0) <= 4 ms }}", crate::timed_world::DENSE),
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
        let cancel = Cancel::new();
        let limits = ExactProbLimits::default();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &limits,
            &cancel,
            Some(false),
            &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        )
        .unwrap();
        let Err(Halt::Undefined(path)) = builder.explore() else {
            panic!("A at the first original tie makes the target undefined");
        };
        let ProductAction::FreeDelays(rows) = path.steps[0]
            .choice
            .as_ref()
            .expect("actual full mixed choice")
        else {
            panic!("mixed action, not Identity(selected)");
        };
        assert_eq!(rows.len(), 2);
        assert_eq!(
            rows.iter().map(|row| row.given[0].1).collect::<Vec<_>>(),
            [1, 3]
        );
        assert!(rows
            .iter()
            .all(|row| row.given.len() == 1 && row.free.len() == 1));
        assert!(rows
            .iter()
            .all(|row| row.free[0].1 == fsl_replay::FreeDelay::Tick(1)));
        assert_eq!(
            path.steps[0].choice_source.as_deref(),
            Some(path.initial_key.as_ref())
        );
        assert_eq!(
            path.position, 1,
            "off-row policy completion must not read a later hypothetical post"
        );
        assert_eq!(path.probability, Rational::new(Integer::one(), Integer::from(4_u64)).unwrap(), "G=1 has mass one half, then A wins the two-operation tie with one half; no other G gives this first-A prefix");
        let product = path
            .steps
            .iter()
            .fold(one(), |mass, step| mass.mul(&step.probability));
        assert_eq!(product, path.probability);
    }

    #[trace("FR-196-AC-8", "FR-196-AC-13", "FR-203-AC-33")]
    #[test]
    fn first_undefined_tied_post_keeps_due_key_and_automatic_choice_receipt() {
        let world = world();
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
        let cancel = Cancel::new();
        let limits = ExactProbLimits::default();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &limits,
            &cancel,
            None,
            &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        )
        .unwrap();
        let Err(Halt::Undefined(path)) = builder.explore() else {
            panic!("the actual first A post must make P undefined");
        };
        assert_eq!(path.position, 1);
        assert_eq!(path.steps.len(), 1);
        assert_eq!(path.steps[0].draw.as_ref().unwrap().len(), 0);
        assert!(
            path.steps[0].choice_source.is_none(),
            "the workload draw is automatic"
        );
        assert!(
            matches!(&path.steps[0].choice, Some(ProductAction::Identity(identity)) if identity.operation.ends_with("/a\",\"package\":\"test/timed\"}"))
        );
        let key: JsonValue =
            serde_json::from_slice(path.key.certificate_state.as_ref().unwrap().as_bytes())
                .unwrap();
        assert_eq!(key[7][0], "tied");
        assert_eq!(
            key[7][1].as_array().unwrap().len(),
            1,
            "disabled B is retained at the failing read before neutral discharge"
        );
        assert_eq!(
            path.steps[0].target.certificate_state,
            path.key.certificate_state
        );
        assert_eq!(
            path.probability,
            Rational::new(Integer::one(), Integer::from(2_u64)).unwrap()
        );
        assert!(matches!(
            path.read,
            UndefinedRead::Predicate(super::super::PredicateRole::Target)
        ));
    }

    #[trace("FR-196-AC-13", "FR-196-AC-14", "FR-196-AC-28", "FR-204-AC-45")]
    #[test]
    fn original_trace_copy_keeps_context_full_policy_decision_source_and_nonempty_chain() {
        let world = world();
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
        let cancel = Cancel::new();
        let limits = ExactProbLimits::default();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &limits,
            &cancel,
            None,
            &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        )
        .unwrap();
        let Err(Halt::Undefined(path)) = builder.explore() else {
            panic!("actual undefined source prefix");
        };
        let state = &builder.nodes[0].state;
        let identities = system
            .actions_with_cancel(&state.model, &cancel)
            .unwrap()
            .unwrap();
        let a = identities
            .iter()
            .find(|action| action.identity.operation.contains("/a\""))
            .unwrap()
            .identity
            .clone();
        let b = identities
            .iter()
            .find(|action| action.identity.operation.contains("/b\""))
            .unwrap()
            .identity
            .clone();
        let policy = ProductAction::FreeDelays(vec![
            FreeDelayRow {
                given: vec![(a.clone(), 1)],
                free: vec![(b.clone(), fsl_replay::FreeDelay::Tick(2))],
            },
            FreeDelayRow {
                given: vec![(a.clone(), 3)],
                free: vec![(b.clone(), fsl_replay::FreeDelay::Tick(1))],
            },
        ]);
        let mut reached = builder
            .copy_state(state)
            .unwrap_or_else(|_| panic!("legacy state copy"));
        reached.tied = vec![b];
        let trace = TraceStep {
            choice_source: Some(Box::new((*path.initial_key).clone())),
            choice: Some(policy.clone()),
            action: Some(a.clone()),
            draw: Some(Vec::new()),
            probability: path.probability.clone(),
            elapsed_ticks: 1,
            chain: vec![TraceHop {
                choice_source: Some(Box::new((*path.initial_key).clone())),
                choice: Some(policy.clone()),
                action: a,
                draw: Vec::new(),
                probability: path.probability.clone(),
                elapsed_ticks: 1,
                reached,
                target: Some((*path.key).clone()),
            }],
        };
        let work = filament_exact::WorkScope::new(system.meter_limits());
        let mut meter = work.meter();
        let mut storage = 31;
        builder.caller_admission = Some(Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            1 << 24,
            &cancel,
        ))));
        let copied = builder
            .copy_source_trace(&trace)
            .unwrap_or_else(|_| panic!("contextual original trace copy"));
        assert_eq!(copied.choice, Some(policy.clone()));
        assert_eq!(
            copied.choice_source.as_deref(),
            trace.choice_source.as_deref()
        );
        assert_eq!(copied.chain.len(), 1);
        assert_eq!(copied.chain[0].choice, Some(policy));
        assert_eq!(copied.chain[0].reached.tied, trace.chain[0].reached.tied);
        assert_eq!(copied.chain[0].target, trace.chain[0].target);
        assert!(copied.choice_source.as_ref().unwrap().binding.is_some());
        let steps = builder
            .path_steps(&copied, &path.key)
            .unwrap_or_else(|_| panic!("the same admitted path projection"));
        assert_eq!(steps[0].choice, copied.chain[0].choice);
        assert_eq!(
            steps[0].choice_source.as_deref(),
            trace.choice_source.as_deref()
        );
        assert!(steps[0].draw.as_ref().is_some_and(Vec::is_empty));
        drop(builder);
        assert!(
            storage > 31,
            "new receipt copies retain the original consumed storage prefix"
        );
    }
}
