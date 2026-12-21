// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    const FIXTURE_LIMITS: ProbabilityDocumentLimits = ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 8_000_000,
        states: 100,
        edges: 100,
        scalar_bits: 128,
        state_edge_visits: 10_000_000,
    };

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        fixture_rational(numerator, denominator)
    }

    #[trace("FR-203-AC-12")]
    #[test]
    fn checked_mixed_initial_entries_reject_missing_duplicate_and_nonactivation_values() {
        let fixture = FixtureContext::new();
        let value = ratio(3, 4);
        let accepted = ExactProbabilityAcceptance {
            value: value.fixture_copy(),
            side: ProbabilityBoundSide::AtMost,
            certificate: ExactProbabilityCertificate { values: Vec::new() },
            document: None,
            bound: None,
            policy: Vec::new(),
            initial_values: Some(CheckedInitialValues {
                values: vec![(0, None), (1, Some(value.fixture_copy()))],
                bindings: vec![None, None],
                instances: Some(vec![None, None]),
            }),
        };
        let make_entry = || crate::ExactEntry {
            initial: 1,
            instance: None,
            binding: None,
            value: crate::ExactOrBounds::Exact {
                value: crate::ExactRational::new(
                    value.fixture_copy(),
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("the fixture rational is admitted"),
            },
            extremum: None,
        };
        let entry = make_entry();
        assert!(accepted.initial_entries_match(std::slice::from_ref(&entry)));
        assert!(!accepted.initial_entries_match(&[]));
        assert!(!accepted.initial_entries_match(&[make_entry(), make_entry()]));
        let mut nonactivating = entry;
        nonactivating.initial = 0;
        assert!(!accepted.initial_entries_match(&[nonactivating]));
    }

    fn key(value: u8) -> ProbabilityProductKey {
        ProbabilityProductKey::from_canonical_bytes(vec![value])
    }

    fn edge(target: u8, numerator: i64, denominator: i64) -> ProbabilityEdge {
        ProbabilityEdge {
            target: key(target),
            probability: ratio(numerator, denominator),
        }
    }

    fn graph() -> CheckerGraph {
        let initial = key(0);
        let mut states = BTreeMap::new();
        states.insert(
            initial.clone(),
            CheckerState {
                terminal: None,
                choices: vec![
                    vec![edge(1, 4, 5), edge(2, 1, 5)],
                    vec![edge(1, 9, 10), edge(2, 1, 10)],
                ],
            },
        );
        states.insert(
            key(1),
            CheckerState {
                terminal: Some(true),
                choices: Vec::new(),
            },
        );
        states.insert(
            key(2),
            CheckerState {
                terminal: Some(false),
                choices: Vec::new(),
            },
        );
        CheckerGraph {
            initial_states: vec![initial.clone()],
            initial,
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        }
    }

    #[trace("FR-203-AC-23")]
    #[test]
    fn exact_reachability_checks_every_initial_root_and_its_claim_extremum() {
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            state_edge_visits: 10_000_000,
        };
        let cancel = Cancel::new();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let check_context = ProbabilityCheck::start(&bounds);
        let mut graph = graph();
        let second_initial = key(3);
        graph.states.insert(
            second_initial.clone(),
            CheckerState {
                terminal: Some(true),
                choices: Vec::new(),
            },
        );
        graph.initial_states.push(second_initial.clone());
        let fraction = |numerator: i64, denominator: i64| {
            ratio(numerator, denominator)
        };
        let certificate = |first: i64| ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: fraction(first, if first == 4 { 5 } else { 10 }),
                },
                ExactProbabilityValue {
                    state: key(1),
                    value: rational(1),
                },
                ExactProbabilityValue {
                    state: key(2),
                    value: rational(0),
                },
                ExactProbabilityValue {
                    state: second_initial.clone(),
                    value: rational(1),
                },
            ],
        };
        let check = |objective, bound, values| {
            check_exact_reachability(
                &graph,
                &values,
                objective,
                &bound,
                GraphCycles::Reject,
                &cancel,
                &check_context,
            )
            .expect("the checker evaluates every root")
        };
        assert!(matches!(
            check(
                ProbabilityObjective::Minimum,
                Bound::AtLeast(fraction(4, 5)),
                certificate(4),
            ),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        assert!(matches!(
            check(
                ProbabilityObjective::Maximum,
                Bound::AtMost(rational(1)),
                certificate(9),
            ),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        assert!(matches!(
            check(
                ProbabilityObjective::Minimum,
                Bound::AtLeast(fraction(9, 10)),
                certificate(4),
            ),
            ExactProbabilityCertificateCheck::Rejected(_)
        ));
        assert!(matches!(
            check(
                ProbabilityObjective::Maximum,
                Bound::AtMost(fraction(9, 10)),
                certificate(9),
            ),
            ExactProbabilityCertificateCheck::Rejected(rejection)
                if rejection.at == ProbabilityCertificateLocus::ProductState(second_initial)
        ));
    }

    fn zero_time_mec_graph() -> CheckerGraph {
        let initial = key(0);
        let accepted = key(1);
        let rejected = key(2);
        let mut states = BTreeMap::new();
        states.insert(
            initial.clone(),
            CheckerState {
                terminal: None,
                choices: vec![
                    vec![edge(0, 1, 1)],
                    vec![edge(1, 1, 1)],
                    vec![edge(2, 1, 1)],
                ],
            },
        );
        states.insert(
            accepted,
            CheckerState {
                terminal: Some(true),
                choices: Vec::new(),
            },
        );
        states.insert(
            rejected,
            CheckerState {
                terminal: Some(false),
                choices: Vec::new(),
            },
        );
        CheckerGraph {
            initial_states: vec![initial.clone()],
            initial,
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        }
    }

    fn zero_time_mec_certificate(initial: i64) -> ExactProbabilityCertificate {
        ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: rational(initial),
                },
                ExactProbabilityValue {
                    state: key(1),
                    value: rational(1),
                },
                ExactProbabilityValue {
                    state: key(2),
                    value: rational(0),
                },
            ],
        }
    }

    #[test]
    fn checker_reconstructs_action_level_zero_time_mec_best_exit() {
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            state_edge_visits: 10_000_000,
        };
        let cancel = Cancel::new();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let check_context = ProbabilityCheck::start(&bounds);
        let graph = zero_time_mec_graph();
        let minimum = check_exact_reachability(
            &graph,
            &zero_time_mec_certificate(0),
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(rational(0)),
            GraphCycles::CollapseNonprogressive,
            &cancel,
            &check_context,
        )
        .expect("checker evaluates the minimum MEC exit");
        assert!(matches!(
            minimum,
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        let maximum = check_exact_reachability(
            &graph,
            &zero_time_mec_certificate(1),
            ProbabilityObjective::Maximum,
            &Bound::AtLeast(rational(1)),
            GraphCycles::CollapseNonprogressive,
            &cancel,
            &check_context,
        )
        .expect("checker evaluates the maximum MEC exit");
        assert!(matches!(
            maximum,
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        let forged = check_exact_reachability(
            &graph,
            &zero_time_mec_certificate(1),
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(rational(0)),
            GraphCycles::CollapseNonprogressive,
            &cancel,
            &check_context,
        )
        .expect("a non-optimal MEC value is a typed rejection");
        assert!(matches!(
            forged,
            ExactProbabilityCertificateCheck::Rejected(_)
        ));
    }

    #[test]
    fn checker_does_not_collapse_a_leaky_zero_time_cycle() {
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            state_edge_visits: 10_000_000,
        };
        let cancel = Cancel::new();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let check_context = ProbabilityCheck::start(&bounds);
        let initial = key(0);
        let target = key(1);
        let mut states = BTreeMap::new();
        states.insert(
            initial.clone(),
            CheckerState {
                terminal: None,
                choices: vec![vec![edge(0, 1, 2), edge(1, 1, 2)]],
            },
        );
        states.insert(
            target.clone(),
            CheckerState {
                terminal: Some(true),
                choices: Vec::new(),
            },
        );
        let graph = CheckerGraph {
            initial_states: vec![initial.clone()],
            initial,
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        };
        let certificate = ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: rational(1),
                },
                ExactProbabilityValue {
                    state: target,
                    value: rational(1),
                },
            ],
        };
        let checked = check_exact_reachability(
            &graph,
            &certificate,
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(rational(1)),
            GraphCycles::CollapseNonprogressive,
            &cancel,
            &check_context,
        )
        .expect("the leaky cycle has an exact checker value");
        assert!(matches!(
            checked,
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
    }

    /// FR-920 "Keys" by hand: a digital key outside a tie decision state is
    /// FR-196's eight-member key with `pending` `null`, byte for byte; the
    /// tie decision state's `pending` alternative leaves it unchanged.
    #[trace("FR-196-AC-6")]
    #[test]
    fn a_digital_key_without_a_tie_keeps_its_bytes() {
        let key = digital_probability_product_key(DigitalProductKeyInput {
            binding: None,
            discrete: json!([]),
            unit: json!("second"),
            scale: 1,
            clocks: Vec::new(),
            deadline: Some(DigitalDeadlineKey {
                limit: 2,
                elapsed: 0,
            }),
            tail: DigitalTail::Running,
            monitor: Some(json!(["deadline", "eventually", "pending"]).into()),
            accumulator: None,
            pending: None,
            elapsed: None,
            window: None,
        })
        .expect("a valid digital key");
        assert_eq!(
            std::str::from_utf8(key.as_bytes()).expect("JCS text"),
            concat!(
                r#"["filament.probability-product-key/v1",null,null,null,"#,
                r#"["filament.simulation.state-key/v1",["digital",[],"second","1",[],"#,
                r#"["deadline","2","0"],"running"]],"#,
                r#"["deadline","eventually","pending"],null,null]"#
            )
        );
    }

    /// FR-920-AC-13: a time-window-measure key reads back to the members
    /// that write it byte for byte; the same key with FR-196's untimed
    /// measure key written around it, with noncanonical bytes, with its clocks
    /// out of identity order, or with an instance or activation, is not a
    /// digital key.
    #[trace("FR-196-AC-6", "FR-920-AC-13")]
    #[test]
    fn a_window_key_reads_back_to_the_members_that_write_it() {
        let input = DigitalProductKeyInput {
            binding: Some(json!({"over": null, "each": ["c"]})),
            discrete: json!([["phase", "1"]]),
            unit: json!(["declared", ["package", "model", "unit", 0]]),
            scale: 1,
            clocks: vec![
                DigitalClockKey {
                    identity: json!([["package", "model", "object_type", 1], "a", ["c"]]),
                    value: 0,
                    cap: 3,
                },
                DigitalClockKey {
                    identity: json!([["package", "model", "object_type", 1], "x", ["c"]]),
                    value: 2,
                    cap: 3,
                },
            ],
            deadline: None,
            tail: DigitalTail::IdleEntry,
            monitor: Some(json!(["measure", null, "censored"]).into()),
            accumulator: Some(json!(["steps", true, "1"])),
            pending: None,
            elapsed: None,
            window: Some((11, 12)),
        };
        let key = digital_probability_product_key(input.clone()).expect("a window key");
        assert_eq!(DigitalProductKeyInput::read(&key), Some(input));
        let flat: Value = serde_json::from_slice(key.as_bytes()).expect("JSON");
        let mut wrapped = flat.clone();
        wrapped[4] = json!(["filament.simulation.state-key/v1", flat.clone()]);
        wrapped[5] = json!(["measure", "0", "censored"]);
        wrapped[6] = json!(["steps", true, ["censored"]]);
        let wrapped =
            ProbabilityProductKey::from_canonical_bytes(canonical_json(&wrapped).expect("JCS"));
        assert!(DigitalProductKeyInput::read(&wrapped).is_none());
        let mut padded = String::from_utf8(key.as_bytes().to_vec()).expect("JCS text");
        padded.insert(1, ' ');
        let padded = ProbabilityProductKey::from_canonical_bytes(padded.into_bytes());
        assert!(DigitalProductKeyInput::read(&padded).is_none());
        let altered = |change: &dyn Fn(&mut Value)| {
            let mut altered = flat.clone();
            change(&mut altered);
            ProbabilityProductKey::from_canonical_bytes(canonical_json(&altered).expect("JCS"))
        };
        let reversed = altered(&|key| {
            key[4][1][4].as_array_mut().expect("clocks").reverse();
        });
        let instance = altered(&|key| key[2] = json!(["c"]));
        let activation = altered(&|key| key[3] = json!(["c"]));
        for other in [reversed, instance, activation] {
            assert!(DigitalProductKeyInput::read(&other).is_none());
        }
    }

    #[test]
    fn checker_mec_progress_uses_the_checked_deadline_clock() {
        let fixture = FixtureContext::new();
        let bounds = ProbabilityBounds::new(&FIXTURE_LIMITS, fixture.bounds().cancel());
        let check_context = ProbabilityCheck::start(&bounds);
        let key = |elapsed| {
            digital_probability_product_key(DigitalProductKeyInput {
                binding: None,
                discrete: json!([]),
                unit: json!("second"),
                scale: 1,
                clocks: Vec::new(),
                deadline: Some(DigitalDeadlineKey { limit: 2, elapsed }),
                tail: DigitalTail::Running,
                monitor: Some(json!(["deadline", "eventually", "pending"]).into()),
                accumulator: None,
                pending: None,
                elapsed: None,
                window: None,
            })
            .expect("digital timed keys are valid")
        };
        assert!(timed_axes::edge_is_zero_time(&key(0), &key(0)));
        assert!(!timed_axes::edge_is_zero_time(&key(0), &key(1)));

        let no_clock = digital_probability_product_key(DigitalProductKeyInput {
            binding: None,
            discrete: json!([]),
            unit: json!("second"),
            scale: 1,
            clocks: Vec::new(),
            deadline: None,
            tail: DigitalTail::Running,
            monitor: None,
            accumulator: None,
            pending: None,
            elapsed: None,
            window: None,
        })
        .expect("clockless timed key is valid");
        let one_clock = digital_probability_product_key(DigitalProductKeyInput {
            binding: None,
            discrete: json!([]),
            unit: json!("second"),
            scale: 1,
            clocks: vec![DigitalClockKey {
                identity: json!(["Type", "clock", ["u", "object"]]),
                value: 0,
                cap: 2,
            }],
            deadline: None,
            tail: DigitalTail::Running,
            monitor: None,
            accumulator: None,
            pending: None,
            elapsed: None,
            window: None,
        })
        .expect("clocked timed key is valid");
        let graph = |state: ProbabilityProductKey| CheckerGraph {
            initial: state.clone(),
            initial_states: vec![state.clone()],
            actions_by_state: None,
            states: BTreeMap::from([(
                state.clone(),
                CheckerState {
                    terminal: None,
                    choices: vec![vec![ProbabilityEdge {
                        target: state,
                        probability: rational(1),
                    }]],
                },
            )]),
            scheduler_actions: Default::default(),
        };
        let positive_cost = BTreeMap::from([(no_clock.clone(), vec![vec![rational(1)]])]);
        assert!(nonprogressive_end_components(
            &graph(no_clock),
            &Cancel::new(),
            Some(&positive_cost),
            &mut GraphWork::unmetered(&check_context),
        )
        .expect("clockless time progress is understood")
        .is_empty());
        let reset_cost = BTreeMap::from([(one_clock.clone(), vec![vec![rational(1)]])]);
        assert_eq!(
            nonprogressive_end_components(
                &graph(one_clock),
                &Cancel::new(),
                Some(&reset_cost),
                &mut GraphWork::unmetered(&check_context),
            )
            .expect("a positive-cost reset loop remains nonprogressive")
            .len(),
            1
        );
    }

    fn certificate(initial_value: Rational) -> ExactProbabilityCertificate {
        ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: initial_value,
                },
                ExactProbabilityValue {
                    state: key(1),
                    value: rational(1),
                },
                ExactProbabilityValue {
                    state: key(2),
                    value: rational(0),
                },
            ],
        }
    }

    #[trace("TC-636")]
    #[test]
    fn the_claim_fixes_the_scheduler_objective() {
        let half = || ratio(1, 2);
        let every = ProbScheduler::Every;
        let workload = ProbScheduler::Workload("W".to_owned());
        assert_eq!(
            claim_objective(&every, &Bound::AtLeast(half())),
            ProbabilityObjective::Minimum
        );
        assert_eq!(
            claim_objective(&every, &Bound::AtMost(half())),
            ProbabilityObjective::Maximum
        );
        for bound in [Bound::AtLeast(half()), Bound::AtMost(half())] {
            assert_eq!(
                claim_objective(&workload, &bound),
                ProbabilityObjective::Workload
            );
        }
    }

    #[trace("TC-636")]
    #[test]
    fn bounded_model_product_key_uses_the_complete_fr196_v1_tuple() {
        let model = include_bytes!(
            "../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
        );
        let key = model_state_product_key(None, model).expect("the production model key encodes");
        let actual: serde_json::Value =
            serde_json::from_slice(key.as_bytes()).expect("the key is JSON");
        assert_eq!(
            actual,
            serde_json::json!([
                "filament.probability-product-key/v1",
                null,
                null,
                null,
                [
                    "filament.simulation.state-key/v1",
                    serde_json::from_slice::<Value>(model).unwrap()
                ],
                null,
                null,
                null
            ])
        );
    }

    #[trace("TC-636")]
    #[test]
    fn exact_certificate_checks_each_state_and_reports_first_bad_key() {
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            state_edge_visits: 10_000_000,
        };
        let cancel = Cancel::new();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let check_context = ProbabilityCheck::start(&bounds);
        let graph = graph();
        let result = check_exact_reachability(
            &graph,
            &certificate(ratio(4, 5)),
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(ratio(3, 4)),
            GraphCycles::Reject,
            &cancel,
            &check_context,
        )
        .expect("the checker graph is acyclic and closed");
        assert_eq!(
            result,
            ExactProbabilityCertificateCheck::Accepted(Box::new(ExactProbabilityAcceptance {
                initial_values: None,
                bound: None,
                policy: Vec::new(),
                document: None,
                value: ratio(4, 5),
                side: ProbabilityBoundSide::AtLeast,
                certificate: certificate(
                    ratio(4, 5)
                ),
            }))
        );

        let rejected_result = check_exact_reachability(
            &graph,
            &certificate(ratio(9, 10)),
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(ratio(3, 4)),
            GraphCycles::Reject,
            &cancel,
            &check_context,
        )
        .expect("the checker graph is acyclic and closed");
        assert_eq!(
            rejected_result,
            rejected(ProbabilityCertificateRule::InequalityFails, key(0))
        );
    }

    #[trace("TC-636")]
    #[test]
    fn exact_certificate_rejects_threshold_miss_and_cycles() {
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            state_edge_visits: 10_000_000,
        };
        let cancel = Cancel::new();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let check_context = ProbabilityCheck::start(&bounds);
        let graph = graph();
        let missed = check_exact_reachability(
            &graph,
            &certificate(ratio(4, 5)),
            ProbabilityObjective::Minimum,
            &Bound::AtLeast(ratio(9, 10)),
            GraphCycles::Reject,
            &cancel,
            &check_context,
        )
        .expect("the checker graph is acyclic and closed");
        assert_eq!(
            missed,
            rejected(ProbabilityCertificateRule::ThresholdMissed, key(0))
        );

        let mut cyclic = graph;
        let state = cyclic.states.get_mut(&key(2)).unwrap();
        state.terminal = None;
        state.choices = vec![vec![edge(2, 1, 1)]];
        for objective in [
            ProbabilityObjective::Minimum,
            ProbabilityObjective::Maximum,
            ProbabilityObjective::Workload,
        ] {
            assert_eq!(
                check_exact_reachability(
                    &cyclic,
                    &certificate(
                        ratio(4, 5)
                    ),
                    objective,
                    &Bound::AtLeast(rational(0)),
                    GraphCycles::Reject,
                    &cancel,
                    &check_context,
                ),
                Err(ExactProbabilityGraphError::Cycle)
            );
        }
    }

    #[trace("TC-636")]
    #[test]
    fn an_untimed_wait_loop_cannot_certify_a_scheduler_minimum() {
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            state_edge_visits: 10_000_000,
        };
        let cancel = Cancel::new();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let check_context = ProbabilityCheck::start(&bounds);
        // `wait` loops on the start state, `flip` reaches the target: a
        // scheduler that waits forever never reaches it, so the value 1 is
        // forged under either optimization.
        let initial = key(0);
        let target = key(1);
        let mut states = BTreeMap::new();
        states.insert(
            initial.clone(),
            CheckerState {
                terminal: None,
                choices: vec![vec![edge(0, 1, 1)], vec![edge(1, 1, 1)]],
            },
        );
        states.insert(
            target,
            CheckerState {
                terminal: Some(true),
                choices: Vec::new(),
            },
        );
        let graph = CheckerGraph {
            initial_states: vec![initial.clone()],
            initial,
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        };
        let forged = ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: rational(1),
                },
                ExactProbabilityValue {
                    state: key(1),
                    value: rational(1),
                },
            ],
        };
        for objective in [ProbabilityObjective::Minimum, ProbabilityObjective::Maximum] {
            assert_eq!(
                check_exact_reachability(
                    &graph,
                    &forged,
                    objective,
                    &Bound::AtLeast(
                        ratio(9, 10)
                    ),
                    GraphCycles::Reject,
                    &cancel,
                    &check_context,
                ),
                Err(ExactProbabilityGraphError::Cycle)
            );
        }
    }

    #[trace("TC-636")]
    #[test]
    fn cancellation_stops_graph_validation() {
        let graph = graph();
        let certificate =
            certificate(ratio(4, 5));
        let bound = Bound::AtLeast(rational(0));
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            state_edge_visits: 10_000_000,
        };
        let run = |cancel: &Cancel, check: &ProbabilityCheck<'_>| {
            check_exact_reachability(
                &graph,
                &certificate,
                ProbabilityObjective::Minimum,
                &bound,
                GraphCycles::Reject,
                cancel,
                check,
            )
        };
        let live = Cancel::new();
        let live_bounds = ProbabilityBounds::new(&limits, &live);
        let live_check = ProbabilityCheck::start(&live_bounds);
        assert!(matches!(
            run(&live, &live_check),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ));
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            let bounds = ProbabilityBounds::new(&limits, &cancel);
            let check = ProbabilityCheck::start(&bounds);
            assert_eq!(
                run(&cancel, &check),
                Err(ExactProbabilityGraphError::Cancelled(cause))
            );
        }
    }

    #[trace("FR-196-AC-6")]
    #[test]
    fn digital_product_key_encodes_the_complete_timed_model_and_orders_clocks() {
        let key = digital_probability_product_key(DigitalProductKeyInput {
            binding: None,
            discrete: json!(["state", {"z": 1, "a": true}]),
            unit: json!(["unit", "second"]),
            scale: 10,
            clocks: vec![
                DigitalClockKey {
                    identity: json!(["Type", "zeta", ["u", "object-z"]]),
                    value: 1,
                    cap: 3,
                },
                DigitalClockKey {
                    identity: json!(["Type", "alpha", ["u", "object-a"]]),
                    value: 0,
                    cap: 3,
                },
            ],
            deadline: Some(DigitalDeadlineKey {
                limit: 4,
                elapsed: 1,
            }),
            tail: DigitalTail::IdleDelayed,
            monitor: None,
            accumulator: None,
            pending: None,
            elapsed: None,
            window: None,
        })
        .expect("the complete timed key is representable");
        assert_eq!(
            key.as_bytes(),
            br#"["filament.probability-product-key/v1",null,null,null,["filament.simulation.state-key/v1",["digital",["state",{"a":true,"z":1}],["unit","second"],"10",[[["Type","alpha",["u","object-a"]],"0","3"],[["Type","zeta",["u","object-z"]],"1","3"]],["deadline","4","1"],"idle-delayed"]],null,null,null]"#
        );
    }

    #[trace("FR-920-AC-1")]
    #[test]
    fn digital_elapsed_key_encodes_the_measure_clock_and_rejects_a_second_clock() {
        let key = |deadline, elapsed| {
            digital_probability_product_key(DigitalProductKeyInput {
                binding: None,
                discrete: json!([]),
                unit: json!(["unit", "second"]),
                scale: 1,
                clocks: Vec::new(),
                deadline,
                tail: DigitalTail::Running,
                monitor: Some(json!(["measure", null, "inactive"]).into()),
                accumulator: None,
                pending: None,
                elapsed,
                window: None,
            })
        };
        let inactive = key(None, Some((4, None))).expect("an inactive measure encodes");
        let active = key(None, Some((4, Some(0)))).expect("an active measure encodes");
        assert_ne!(inactive, active, "null differs from zero");
        assert!(String::from_utf8_lossy(inactive.as_bytes()).contains(r#"["elapsed","4",null]"#));
        assert!(
            key(None, Some((4, Some(5)))).is_ok(),
            "the clock is capped at W + 1"
        );
        assert_eq!(
            key(None, Some((4, Some(6)))),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(
                Some(DigitalDeadlineKey {
                    limit: 4,
                    elapsed: 0
                }),
                Some((4, None))
            ),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
    }

    /// A time-window measure's key carries `["window", H, w]` in the deadline
    /// slot, `w` at most `H + 1`, and no second claim clock.
    #[trace("FSpec-FR-725-AC-4")]
    #[test]
    fn digital_window_key_encodes_the_window_clock_and_rejects_a_second_clock() {
        let key = |deadline, elapsed, window| {
            digital_probability_product_key(DigitalProductKeyInput {
                binding: None,
                discrete: json!([]),
                unit: json!(["unit", "second"]),
                scale: 1,
                clocks: Vec::new(),
                deadline,
                tail: DigitalTail::Running,
                monitor: Some(json!(["fraction", null, "collecting"]).into()),
                accumulator: None,
                pending: None,
                elapsed,
                window,
            })
        };
        let capped = key(None, None, Some((5, 6))).expect("the clock is capped at H + 1");
        assert!(String::from_utf8_lossy(capped.as_bytes()).contains(r#"["window","5","6"]"#));
        assert_ne!(
            key(None, None, Some((5, 5))).expect("an open window encodes"),
            capped
        );
        assert_eq!(
            key(None, None, Some((5, 7))),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(
                Some(DigitalDeadlineKey {
                    limit: 5,
                    elapsed: 0
                }),
                None,
                Some((5, 0))
            ),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(None, Some((5, None)), Some((5, 0))),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
    }

    #[test]
    fn strict_upper_terminal_rewards_at_zero_follow_tight_actions() {
        let fixture = FixtureContext::new();
        let bounds = ProbabilityBounds::new(&FIXTURE_LIMITS, fixture.bounds().cancel());
        let check_context = ProbabilityCheck::start(&bounds);
        let ratio = |numerator: i64, denominator: i64| {
            ratio(numerator, denominator)
        };
        let terminal = || CheckerState {
            terminal: Some(true),
            choices: Vec::new(),
        };
        // s0 = key(0); the tight choice reaches t1 = key(1) with 9/10 and
        // t2 = key(2) with 1/10, so its value is 9/100 - 9/100 = 0; the
        // optional second choice reaches sx = key(3) with value -1/2.
        let graph = |with_other: bool| {
            let mut choices = vec![vec![edge(1, 9, 10), edge(2, 1, 10)]];
            if with_other {
                choices.push(vec![edge(3, 1, 1)]);
            }
            let mut states = BTreeMap::new();
            states.insert(
                key(0),
                CheckerState {
                    terminal: None,
                    choices,
                },
            );
            for target in 1..=3 {
                states.insert(key(target), terminal());
            }
            CheckerGraph {
                initial: key(0),
                initial_states: vec![key(0)],
                states,
                scheduler_actions: Default::default(),
                actions_by_state: None,
            }
        };
        let rewards: BTreeMap<_, _> = BTreeMap::from([
            (key(1), ratio(1, 10)),
            (key(2), ratio(-9, 10)),
            (key(3), ratio(-1, 2)),
        ]);
        let certificate = |initial: Rational| ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: key(0),
                    value: initial,
                },
                ExactProbabilityValue {
                    state: key(1),
                    value: ratio(1, 10),
                },
                ExactProbabilityValue {
                    state: key(2),
                    value: ratio(-9, 10),
                },
                ExactProbabilityValue {
                    state: key(3),
                    value: ratio(-1, 2),
                },
            ],
        };
        let check = |graph: &CheckerGraph, initial: Rational, activated: &[u8]| {
            check_exact_terminal_rewards(
                graph,
                &rewards,
                &certificate(initial),
                ProbabilityObjective::Maximum,
                &Bound::AtMost(rational(0)),
                RewardValues::StrictUpper,
                ProbabilityBoundSide::AtLeast,
                &activated.iter().copied().map(key).collect(),
                TerminalOrder::Topological,
                &Cancel::new(),
                &mut GraphWork::unmetered(&check_context),
            )
            .expect("the check settles")
        };
        // (a) The initial state is activated: the tight search rejects there.
        match check(&graph(false), rational(0), &[0]) {
            ExactProbabilityCertificateCheck::Rejected(rejection) => {
                assert_eq!(rejection.rule, ProbabilityCertificateRule::InequalityFails);
                assert_eq!(
                    rejection.at,
                    ProbabilityCertificateLocus::ProductState(key(0))
                );
            }
            other => panic!("expected a rejection, got {other:?}"),
        }
        // (b) Only a non-tight choice reaches the activated state: accepted
        // with the claim's side.
        match check(&graph(true), rational(0), &[3]) {
            ExactProbabilityCertificateCheck::Accepted(accepted) => {
                assert_eq!(accepted.side, ProbabilityBoundSide::AtLeast);
                assert_eq!(accepted.value, rational(0));
            }
            other => panic!("expected an acceptance, got {other:?}"),
        }
        // (c) An initial value below the best choice is unsound.
        match check(&graph(false), ratio(-1, 20), &[]) {
            ExactProbabilityCertificateCheck::Rejected(rejection) => {
                assert_eq!(rejection.rule, ProbabilityCertificateRule::InequalityFails);
            }
            other => panic!("expected a rejection, got {other:?}"),
        }
    }

    /// FR-203-AC-24: the independent checker combines expected-reward values
    /// across every initial root using the claim's adverse direction.
    #[trace("FR-203-AC-24")]
    #[test]
    fn exact_terminal_reward_checks_every_initial_root() {
        let fixture = FixtureContext::new();
        let bounds = ProbabilityBounds::new(&FIXTURE_LIMITS, fixture.bounds().cancel());
        let check_context = ProbabilityCheck::start(&bounds);
        let ratio = |numerator: i64, denominator: i64| {
            ratio(numerator, denominator)
        };
        let roots = [key(0), key(1)];
        let graph = CheckerGraph {
            initial: roots[0].clone(),
            initial_states: roots.to_vec(),
            states: BTreeMap::from([
                (
                    roots[0].clone(),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
                (
                    roots[1].clone(),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
            ]),
            scheduler_actions: Default::default(),
            actions_by_state: None,
        };
        let rewards = BTreeMap::from([
            (roots[0].clone(), ratio(1, 1)),
            (roots[1].clone(), ratio(0, 1)),
        ]);
        let certificate = ExactProbabilityCertificate {
            values: vec![
                ExactProbabilityValue {
                    state: roots[0].clone(),
                    value: ratio(1, 1),
                },
                ExactProbabilityValue {
                    state: roots[1].clone(),
                    value: ratio(0, 1),
                },
            ],
        };
        let check = |bound, objective| {
            check_exact_terminal_rewards(
                &graph,
                &rewards,
                &certificate,
                objective,
                &bound,
                RewardValues::Exact,
                ProbabilityBoundSide::AtLeast,
                &BTreeSet::new(),
                TerminalOrder::Topological,
                &Cancel::new(),
                &mut GraphWork::unmetered(&check_context),
            )
            .expect("the check settles")
        };
        match check(Bound::AtLeast(ratio(1, 2)), ProbabilityObjective::Minimum) {
            ExactProbabilityCertificateCheck::Rejected(rejection) => {
                assert_eq!(rejection.rule, ProbabilityCertificateRule::ThresholdMissed);
                assert_eq!(
                    rejection.at,
                    ProbabilityCertificateLocus::ProductState(roots[1].clone())
                );
            }
            other => panic!("expected the lower bound to fail at the adverse root, got {other:?}"),
        }
        match check(Bound::AtMost(ratio(1, 1)), ProbabilityObjective::Maximum) {
            ExactProbabilityCertificateCheck::Accepted(accepted) => {
                assert_eq!(accepted.value, ratio(1, 1));
            }
            other => panic!("expected the upper bound to pass across both roots, got {other:?}"),
        }
    }

    #[trace("FR-196-AC-6")]
    #[test]
    fn digital_product_key_rejects_invalid_scale_clock_and_deadline_values() {
        let clock = || DigitalClockKey {
            identity: json!(["Type", "clock", ["u", "object"]]),
            value: 1,
            cap: 1,
        };
        let key = |scale, clocks, deadline| {
            digital_probability_product_key(DigitalProductKeyInput {
                binding: None,
                discrete: json!([]),
                unit: json!(["unit", "second"]),
                scale,
                clocks,
                deadline,
                tail: DigitalTail::Running,
                monitor: None,
                accumulator: None,
                pending: None,
                elapsed: None,
                window: None,
            })
        };
        assert_eq!(
            key(0, vec![], None),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(
                1,
                vec![DigitalClockKey {
                    value: 2,
                    ..clock()
                }],
                None
            ),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(1, vec![clock(), clock()], None),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
        assert_eq!(
            key(
                1,
                vec![clock()],
                Some(DigitalDeadlineKey {
                    limit: 1,
                    elapsed: 3,
                })
            ),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
    }

    /// A hand-built graph over the states `0..` with the given choices; a
    /// state with no choice listed is terminal (`1` accepts, others reject).
    fn hand_graph(choices: &[(u8, Vec<Vec<ProbabilityEdge>>)], terminals: &[u8]) -> CheckerGraph {
        let mut states = BTreeMap::new();
        for (state, state_choices) in choices {
            states.insert(
                key(*state),
                CheckerState {
                    terminal: None,
                    choices: state_choices
                        .iter()
                        .map(|choice| {
                            choice
                                .iter()
                                .map(|edge| ProbabilityEdge {
                                    target: edge.target.clone(),
                                    probability: edge.probability.fixture_copy(),
                                })
                                .collect()
                        })
                        .collect(),
                },
            );
        }
        for state in terminals {
            states.insert(
                key(*state),
                CheckerState {
                    terminal: Some(*state == 1),
                    choices: Vec::new(),
                },
            );
        }
        CheckerGraph {
            initial: key(0),
            initial_states: vec![key(0)],
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        }
    }

    /// FR-921 item 5 by hand: `0 -> 1` with probability 1 reaches the
    /// terminal `1` under every choice; a leaky self-loop `0 -> {0: 1/2,
    /// 1: 1/2}` reaches it with probability `sum (1/2)^k = 1` too.
    #[trace("TC-2490", "FR-921-AC-14")]
    #[test]
    fn a_chain_and_a_leaky_loop_stop_for_every_scheduler() {
        let fixture = FixtureContext::new();
        let bounds = ProbabilityBounds::new(&FIXTURE_LIMITS, fixture.bounds().cancel());
        let check_context = ProbabilityCheck::start(&bounds);
        let chain = hand_graph(&[(0, vec![vec![edge(1, 1, 1)]])], &[1]);
        assert_eq!(
            stops_for_every_scheduler(&chain, &[], &Cancel::new(), &mut GraphWork::unmetered(&check_context)),
            Ok(None)
        );
        let leaky = hand_graph(&[(0, vec![vec![edge(0, 1, 2), edge(1, 1, 2)]])], &[1]);
        assert_eq!(
            stops_for_every_scheduler(&leaky, &[], &Cancel::new(), &mut GraphWork::unmetered(&check_context)),
            Ok(None)
        );
    }

    /// FR-921-AC-10 by hand: state 0 offers `0 -> 1` and a self-loop that
    /// takes time (no component holds it). A scheduler that always loops
    /// never stops, so 0 lies outside `F` and the check names it; its only
    /// choice being the loop names it too.
    #[trace("TC-2490", "FR-921-AC-14")]
    #[test]
    fn a_positive_time_self_loop_does_not_stop() {
        let fixture = FixtureContext::new();
        let bounds = ProbabilityBounds::new(&FIXTURE_LIMITS, fixture.bounds().cancel());
        let check_context = ProbabilityCheck::start(&bounds);
        let choosing = hand_graph(&[(0, vec![vec![edge(1, 1, 1)], vec![edge(0, 1, 1)]])], &[1]);
        assert_eq!(
            stops_for_every_scheduler(&choosing, &[], &Cancel::new(), &mut GraphWork::unmetered(&check_context)),
            Ok(Some(key(0)))
        );
        let only = hand_graph(
            &[
                (0, vec![vec![edge(0, 1, 1)]]),
                (3, vec![vec![edge(1, 1, 1)]]),
            ],
            &[1],
        );
        assert_eq!(
            stops_for_every_scheduler(&only, &[], &Cancel::new(), &mut GraphWork::unmetered(&check_context)),
            Ok(Some(key(0)))
        );
    }

    /// FR-921-AC-10 by hand: the zero-time component `{0, 2}` (`0 -> 2`,
    /// `2 -> 0`, and the exit `2 -> {0: 1/2, 1: 1/2}`) stops once taken as
    /// one state whose one choice is that exit, which reaches the terminal
    /// `1` with positive probability; on the raw graph the internal choices
    /// leave 0 and 2 outside `F`. A component whose members have no exit
    /// stays outside `F`.
    #[trace("TC-2490", "FR-921-AC-14")]
    #[test]
    fn a_zero_time_component_with_an_exit_stops_only_collapsed() {
        let fixture = FixtureContext::new();
        let bounds = ProbabilityBounds::new(&FIXTURE_LIMITS, fixture.bounds().cancel());
        let check_context = ProbabilityCheck::start(&bounds);
        let graph = hand_graph(
            &[
                (0, vec![vec![edge(2, 1, 1)]]),
                (
                    2,
                    vec![vec![edge(0, 1, 1)], vec![edge(0, 1, 2), edge(1, 1, 2)]],
                ),
            ],
            &[1],
        );
        let component = vec![vec![key(0), key(2)]];
        assert_eq!(
            stops_for_every_scheduler(
                &graph,
                &component,
                &Cancel::new(),
                &mut GraphWork::unmetered(&check_context)
            ),
            Ok(None)
        );
        assert_eq!(
            stops_for_every_scheduler(&graph, &[], &Cancel::new(), &mut GraphWork::unmetered(&check_context)),
            Ok(Some(key(0)))
        );
        let closed = hand_graph(
            &[
                (0, vec![vec![edge(2, 1, 1)]]),
                (2, vec![vec![edge(0, 1, 1)]]),
            ],
            &[1],
        );
        assert_eq!(
            stops_for_every_scheduler(
                &closed,
                &component,
                &Cancel::new(),
                &mut GraphWork::unmetered(&check_context)
            ),
            Ok(Some(key(0)))
        );
    }

    /// FR-921-AC-23: with a visit bound of 0 each graph pass stops at
    /// the first edge it reads, with the visit bound's search-limit stop.
    #[trace("TC-2490", "FR-921-AC-23")]
    #[test]
    fn a_spent_visit_bound_stops_each_graph_pass() {
        let graph = hand_graph(&[(0, vec![vec![edge(0, 1, 2), edge(1, 1, 2)]])], &[1]);
        let values: BTreeMap<_, _> = [(key(0), rational(1)), (key(1), rational(1))]
            .into_iter()
            .collect();
        let stopped = |pass: &dyn Fn(&mut GraphWork<'_, '_>) -> Option<ExactProbabilityGraphError>| {
            let limits = ProbabilityDocumentLimits {
                bytes: 1_000_000,
                storage_bytes: 1_000_000,
                states: 100,
                edges: 100,
                scalar_bits: 128,
                state_edge_visits: 0,
            };
            let bounds = ProbabilityBounds::new(&limits, &Cancel::new());
            let check = ProbabilityCheck::start(&bounds);
            let mut work = GraphWork::metered(&check);
            assert_eq!(
                pass(&mut work),
                Some(ExactProbabilityGraphError::LimitReached)
            );
            let spent = work.spent.expect("the visit bound refused");
            assert!(matches!(
                &spent,
                ProbabilityDocumentError::Stopped(record)
                    if record.setting == Some(MAX_STATE_EDGE_VISITS)
                        && record.bound == Some(0)
            ), "the zero visit bound's stop is retained: {spent:?}");
        };
        stopped(&|work| nonprogressive_end_components(&graph, &Cancel::new(), None, work).err());
        stopped(&|work| stops_for_every_scheduler(&graph, &[], &Cancel::new(), work).err());
        stopped(&|work| {
            component_exit_value(
                &graph,
                &[key(0)],
                &values,
                ProbabilityObjective::Maximum,
                &Cancel::new(),
                work,
            )
            .err()
        });
    }

    /// FR-201-AC-63: restricted SCC decomposition preserves the typed
    /// cancellation cause.
    #[trace("FR-201-AC-63")]
    #[test]
    fn restricted_components_preserve_cancellation_cause() {
        let allowed = BTreeSet::from([0, 1]);
        let adjacency = vec![vec![1], vec![0]];
        let reverse = vec![vec![1], vec![0]];
        let run = |cancel: &Cancel| restricted_components(&allowed, &adjacency, &reverse, cancel);
        let live = Cancel::new();
        assert_eq!(run(&live), Ok(vec![BTreeSet::from([0, 1])]));
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            assert_eq!(
                run(&cancel),
                Err(ExactProbabilityGraphError::Cancelled(cause))
            );
        }
    }

    /// FR-204 "Zero-delay cycles" by hand: the component `{0}` with the
    /// internal loop `0 -> 0`, the exits `0 -> 1` (value 1) and `0 -> 2`
    /// (value 0), and the leaky exit `0 -> {0: 1/2, 1: 1/2}`, whose exit
    /// value is `(1/2 * 1) / (1 - 1/2) = 1`. The best exit is 1 for the
    /// maximum and 0 for the minimum; a choice of mass `1/2` is rejected at
    /// its member.
    #[trace("TC-2490", "FR-921-AC-15")]
    #[test]
    fn a_component_is_valued_at_its_best_exit() {
        let fixture = FixtureContext::new();
        let bounds = ProbabilityBounds::new(&FIXTURE_LIMITS, fixture.bounds().cancel());
        let check_context = ProbabilityCheck::start(&bounds);
        let graph = hand_graph(
            &[(
                0,
                vec![
                    vec![edge(0, 1, 1)],
                    vec![edge(1, 1, 1)],
                    vec![edge(2, 1, 1)],
                    vec![edge(0, 1, 2), edge(1, 1, 2)],
                ],
            )],
            &[1, 2],
        );
        let values: BTreeMap<_, _> = [
            (key(0), rational(0)),
            (key(1), rational(1)),
            (key(2), rational(0)),
        ]
        .into_iter()
        .collect();
        let members = [key(0)];
        assert_eq!(
            component_exit_value(
                &graph,
                &members,
                &values,
                ProbabilityObjective::Maximum,
                &Cancel::new(),
                &mut GraphWork::unmetered(&check_context)
            ),
            Ok(Ok(rational(1)))
        );
        assert_eq!(
            component_exit_value(
                &graph,
                &members,
                &values,
                ProbabilityObjective::Minimum,
                &Cancel::new(),
                &mut GraphWork::unmetered(&check_context)
            ),
            Ok(Ok(rational(0)))
        );
        let short = hand_graph(&[(0, vec![vec![edge(1, 1, 2)]])], &[1]);
        assert_eq!(
            component_exit_value(
                &short,
                &members,
                &values,
                ProbabilityObjective::Maximum,
                &Cancel::new(),
                &mut GraphWork::unmetered(&check_context)
            ),
            Ok(Err(key(0)))
        );
    }
}
