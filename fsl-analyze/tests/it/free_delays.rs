// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204 (TC-642, TC-631): the post-draw `FreeDelays` action of a digital
//! product where given-delay and free-delay identities race together under a
//! workload, its row choices, the row-factored values and the policy's
//! whole-action choice.
//!
//! The fixture's `Call` stands for FR-204's models: `phase` 0 is `Idle`, 1
//! `Half` and 2 `Done`, and `late` is `b`.
//!
//! These tests assert the product's choices, the exact extrema, the policy's
//! whole `FreeDelays` action, the produced path sets with their merged step
//! probabilities, and the canonical `free-delays` body with its admission at
//! the race state. A claim's `proved`/`refuted` reading is the value against
//! its threshold; the settled outcome item and FR-202's replay through
//! `ModelSystem` are not asserted here (remaining work: QSL-1708).

use filament_checked::model::probabilistic::Bound;
use filament_exact::{Cancel, Rational, StorageBox};
use filament_semantic_value::catalog::CatalogCode;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_analyze::exact_probabilistic::{
    action_steps, build_product, decide_bounded_event, decide_fair_expected_reward,
    decide_fair_reachability, decide_reachability, free_delays_choice, produce_witness,
    witness_scheduler, ActionChoice, EntryChoice, ExactProbLimits, ExtRational, FhResult,
    FreeDelay, FreeDelayRow, MonitorVerdict, ProbBuild, ProbProduct, ProbStateId, ProductAction,
    ProductKind, ProductRequest, SchedulerChoice, UnboundedObjective, WitnessError, WitnessScope,
};
use fsl_engine_probabilistic::exact_probabilistic::ItemExec;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::ScheduledIdentity;
use fsl_replay::{
    FreeDelayActionRow, FreeDelaysRace, FreeRacer, GivenRacer, ProbabilisticSchedulerChoice,
    ProductAction as ReplayProductAction, ProductActionRefusal, Schedule,
};
use fsl_replay_base::test_support::{
    fixture_add, fixture_bounds, fixture_less, fixture_mul, fixture_rational, fixture_storage,
    FixtureCheckedCopy,
};
use ix_trace_rs::trace;

use crate::prob_world::number;
use crate::timed_world::{self, World};

const PROFILES: &str = "profile ev = \"filament.temporal.timed/v1\";\n\
     profile inf = \"filament.temporal.infinite-trace/v1\";\n";

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn item_exec<'a>(limits: &ExactProbLimits) -> ItemExec<'a> {
    let ctx = fsl_replay_spine::route::route_ctx(fixture_bounds(), crate::route::storage());
    ItemExec::new(ctx, limits.max_state_edge_visits)
}

fn boxed<T>(value: T) -> StorageBox<T> {
    StorageBox::admitted(value, fixture_bounds(), fixture_storage())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
}

fn copy_identity(identity: &ScheduledIdentity) -> ScheduledIdentity {
    fsl_replay_base::product_action::copy_identity(identity, fixture_bounds(), fixture_storage())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
}

fn copy_row(row: &FreeDelayRow) -> FreeDelayRow {
    FreeDelayRow {
        given: row
            .given
            .iter()
            .map(|(identity, delay)| (copy_identity(identity), *delay))
            .collect(),
        free: row
            .free
            .iter()
            .map(|(identity, delay)| (copy_identity(identity), *delay))
            .collect(),
    }
}

fn witness_or_stop<T>(result: Result<T, WitnessError>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(WitnessError::Stopped(stop)) => std::panic::panic_any(stop),
        Err(error) => panic!("{context}: {error}"),
    }
}

fn fh_or_stop<T>(result: Result<T, fsl_analyze::exact_probabilistic::FhError>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(fsl_analyze::exact_probabilistic::FhError::Stopped(stop)) => {
            std::panic::panic_any(stop)
        }
        Err(error) => panic!("{context}: {error}"),
    }
}

fn unbounded_or_stop<T>(
    result: Result<T, fsl_analyze::exact_probabilistic::UnboundedError>,
    context: &str,
) -> T {
    match result {
        Ok(value) => value,
        Err(fsl_analyze::exact_probabilistic::UnboundedError::Stopped(stop)) => {
            std::panic::panic_any(stop)
        }
        Err(error) => panic!("{context}: {error}"),
    }
}

fn fair_or_stop<T>(
    result: Result<T, fsl_analyze::exact_probabilistic::FairProductError>,
    context: &str,
) -> T {
    match result {
        Ok(value) => value,
        Err(fsl_analyze::exact_probabilistic::FairProductError::Product(
            fsl_analyze::exact_probabilistic::UnboundedError::Stopped(stop),
        )) => std::panic::panic_any(stop),
        Err(error) => panic!("{context}: {error}"),
    }
}

fn item_or_stop<T>(
    result: Result<T, fsl_engine_probabilistic::exact_probabilistic::Fail>,
    _context: &str,
) -> T {
    match result {
        Ok(value) => value,
        Err(fsl_engine_probabilistic::exact_probabilistic::Fail::Stopped(stop)) => {
            std::panic::panic_any(stop)
        }
        Err(fsl_engine_probabilistic::exact_probabilistic::Fail::Kernel(stop)) => {
            std::panic::panic_any(stop)
        }
    }
}

fn product_or_stop<T>(
    result: Result<T, fsl_analyze::exact_probabilistic::ProductRefusal>,
    context: &str,
) -> T {
    match result {
        Ok(value) => value,
        Err(fsl_analyze::exact_probabilistic::ProductRefusal::Expansion(expansion)) => {
            if let fsl_eval::simulation::ExpansionFailure::Stopped(record) = *expansion {
                std::panic::panic_any(record);
            }
            panic!("{context}: expansion stopped");
        }
        Err(error) => panic!("{context}: {error}"),
    }
}

/// A model over `Call` with the clock `x`, the operations `operations` (name,
/// the fields it modifies) and the unit text `body`.
fn model(operations: &[(&str, &[&str])], body: &str) -> World {
    let document = timed_world::document(&["x"], operations);
    timed_world::world(
        &document,
        PROFILES,
        &format!("{}{body}", timed_world::DENSE),
    )
}

/// An operation `name` guarded by `guard` whose post-state is `post`.
fn operation(name: &str, guard: &str, post: &str) -> String {
    format!(
        "pre G{name} using v on M::Call::{name} {{ {guard} }}\n\
         post P{name} using v on M::Call::{name} {{ {post} }}\n"
    )
}

/// A workload `name` weighting each of `operations` 1.
fn workload(name: &str, operations: &[&str]) -> String {
    let weights: String = operations
        .iter()
        .map(|operation| format!("weight Call::{operation} = 1; "))
        .collect();
    format!("workload {name} on M {{ {weights}}}\n")
}

/// A probability claim over `c` under `scheduler`.
fn claim(name: &str, scheduler: &str, bound: &str, event: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) {scheduler} on origin \
         {{ probability {bound} [ {event} ] }}\n"
    )
}

/// FR-204-AC-6's `Race` with `A`'s delay `a_delay` and `B`'s guard `x >= b_from`
/// ms, plus `extra` operation text and the `Both` workload over `weighted`.
fn race(a_delay: &str, b_from: u32, extra: &str, weighted: &[&str], claims: &str) -> World {
    let mut operations: Vec<(&str, &[&str])> = vec![("A", &["phase"]), ("B", &["phase", "late"])];
    if weighted.contains(&"C") {
        operations.push(("C", &["phase"]));
    }
    model(
        &operations,
        &format!(
            "{}{}{extra}\
             time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
             delay M::Call::A ~ discrete {{ {a_delay} }};\n{}{claims}",
            operation("A", "self.phase = 0", "self.phase = 2"),
            operation(
                "B",
                &format!("self.phase = 0 and self.x >= {b_from} ms"),
                "self.phase = 2 and self.late = true",
            ),
            workload("Both", weighted),
        ),
    )
}

/// `Max` (`<= max`) and `Min` (`>= min`) over `eventually[0 ms, D] holds(c.late)`.
fn extrema_claims(deadline: u32, max: &str, min: &str) -> String {
    let event = format!("eventually[0 ms, {deadline} ms] holds(c.late)");
    format!(
        "{}{}",
        claim("Max", "under Both", &format!("<= {max}"), &event),
        claim("Min", "under Both", &format!(">= {min}"), &event),
    )
}

fn build(world: &World, name: &str) -> ProbProduct {
    let claim = crate::claims::claim_ref(world.package.checker_record(), name);
    let item = item_exec(&ExactProbLimits::default());
    match product_or_stop(
        build_product(
            ProductRequest {
                subject: ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim,
                limits: ExactProbLimits::default(),
            },
            &item,
            item.cancel(),
            crate::prob_world::native_operations::NativeProbabilityOperations,
        ),
        name,
    ) {
        ProbBuild::Built(product) => product,
        other => panic!("{name}: expected a product, got {other:?}"),
    }
}

/// An operation text's operation name.
fn short(world: &World, text: &str) -> String {
    world
        .system()
        .operations()
        .into_iter()
        .find(|(_, _, candidate)| *candidate == text)
        .map(|(_, name, _)| name.to_owned())
        .unwrap_or_else(|| panic!("no operation {text}"))
}

/// A row as `(given, free)`, each `(operation name, delay)`.
type Named = (Vec<(String, u64)>, Vec<(String, u64)>);

fn named(world: &World, row: &FreeDelayRow) -> Named {
    let names = |list: &[(fsl_eval::simulation::model::ScheduledIdentity, u64)]| {
        list.iter()
            .map(|(identity, delay)| (short(world, &identity.operation), *delay))
            .collect()
    };
    (
        names(&row.given),
        row.free
            .iter()
            .map(|(identity, delay)| (short(world, &identity.operation), tick(*delay)))
            .collect(),
    )
}

fn tick(delay: FreeDelay) -> u64 {
    match delay {
        FreeDelay::Tick(ticks) => ticks,
        FreeDelay::Class(class) => panic!("a digital test received a region class: {class:?}"),
    }
}

/// The same model has nine digital actions and 25 symbolic actions. This
/// checks construction and values only; no replayed verdict is claimed.
#[trace("FR-204-AC-9")]
#[test]
fn the_region_race_builds_25_class_actions_with_the_hand_extrema() {
    let world = race(
        "1 ms: 1, 3 ms: 1",
        1,
        "",
        &["A", "B"],
        &extrema_claims(5, "0.7", "0.3"),
    );
    for (name, bound, expected) in [
        ("Max", Bound::AtMost(ratio(7, 10)), ratio(3, 4)),
        ("Min", Bound::AtLeast(ratio(3, 10)), ratio(1, 4)),
    ] {
        let claim = crate::claims::claim_ref(world.package.checker_record(), name);
        let item = item_exec(&ExactProbLimits::default());
        let result = product_or_stop(
            fsl_analyze::exact_probabilistic::build_product_with_region_route(
                ProductRequest {
                    subject: ModelSubject {
                        simulation: world.request(),
                        proof_bounds: Vec::new(),
                    },
                    claim,
                    limits: ExactProbLimits::default(),
                },
                &item,
                item.cancel(),
                crate::prob_world::native_operations::NativeProbabilityOperations,
            ),
            "a region build",
        );
        let ProbBuild::Built(product) = result else {
            panic!("a built product: {result:?}")
        };
        let mut rows: Vec<Vec<FreeDelayRow>> = Vec::new();
        for edge in product.outgoing(product.initial[0].2) {
            let ProductAction::FreeDelays(body) = &edge.choice else {
                panic!("class row")
            };
            let [row] = body.as_slice() else {
                panic!("one row per edge")
            };
            assert!(row
                .free
                .iter()
                .all(|(_, delay)| matches!(delay, FreeDelay::Class(_))));
            if let Some(group) = rows.iter_mut().find(|group| group[0].given == row.given) {
                if !group.contains(row) {
                    group.push(copy_row(row));
                }
            } else {
                rows.push(vec![copy_row(row)]);
            }
        }
        assert_eq!(rows.iter().map(Vec::len).collect::<Vec<_>>(), [5, 5]);
        assert_eq!(rows.iter().map(Vec::len).product::<usize>(), 25);
        let FhResult::Exact { values, .. } = fh_or_stop(
            decide_bounded_event(
                &product,
                &bound,
                &ExactProbLimits::default(),
                &item_exec(&ExactProbLimits::default()),
            ),
            "bounded values",
        ) else {
            panic!("exact values")
        };
        assert_eq!(&*values[product.initial[0].2.index()], &expected, "{name}");
    }
}

#[trace("FR-204-AC-9", "FR-204-AC-11")]
#[test]
fn region_class_rows_stop_at_the_named_state_limit_before_expansion() {
    // Every winner decides the claim, so later silent clock states cannot
    // consume the state budget intended to bound the initial race rows.
    for (world, rows) in [
        (
            race(
                "1 ms: 1, 3 ms: 1",
                1,
                "",
                &["A", "B"],
                &claim(
                    "Max",
                    "under Both",
                    "<= 0.7",
                    "eventually[0 ms, 5 ms] holds(c.phase = 2)",
                ),
            ),
            10_usize,
        ),
        (
            race(
                "2 ms: 1",
                1,
                &operation("C", "self.phase = 0 and self.x >= 1 ms", "self.phase = 2"),
                &["A", "B", "C"],
                &claim(
                    "Max",
                    "under Both",
                    "<= 0.5",
                    "eventually[0 ms, 5 ms] holds(c.phase = 2)",
                ),
            ),
            29_usize,
        ),
    ] {
        let claim = crate::claims::claim_ref(world.package.checker_record(), "Max");
        let build = |cap| {
            let mut limits = ExactProbLimits::default();
            limits.model.limits.max_states = cap;
            let item = item_exec(&limits);
            fsl_analyze::exact_probabilistic::build_product_with_region_route(
                ProductRequest {
                    subject: ModelSubject {
                        simulation: world.request(),
                        proof_bounds: Vec::new(),
                    },
                    claim,
                    limits,
                },
                &item,
                item.cancel(),
                crate::prob_world::native_operations::NativeProbabilityOperations,
            )
        };
        let admitted = build(rows);
        assert!(
            matches!(&admitted, Ok(ProbBuild::Built(_))),
            "{rows} rows fit: {admitted:?}"
        );
        assert!(
            matches!(build(rows - 1), Err(fsl_analyze::exact_probabilistic::ProductRefusal::Stopped(fsl_analyze::exact_probabilistic::ProductStop::Limit { limit: fsl_replay::ModelCheckLimit::ExactProbMaxStates, value }) ) if value == (rows - 1) as u64),
            "N-1 reports exact_prob.max_states"
        );
        let mut limits = ExactProbLimits::default();
        limits.document.storage_bytes = 1;
        let item = item_exec(&limits);
        let bytes = fsl_analyze::exact_probabilistic::build_product_with_region_route(
            ProductRequest {
                subject: ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim,
                limits,
            },
            &item,
            item.cancel(),
            crate::prob_world::native_operations::NativeProbabilityOperations,
        );
        assert!(matches!(
            bytes,
            Err(fsl_analyze::exact_probabilistic::ProductRefusal::Stopped(
                fsl_analyze::exact_probabilistic::ProductStop::Limit {
                    limit: fsl_replay::ModelCheckLimit::CertificateMaxWorkingBytes,
                    value: 1
                }
            ))
        ));
    }
}

#[trace("FR-877-AC-21", "FR-202-AC-3")]
#[test]
fn ordinary_root_choices_and_the_row_dispatch_keep_their_own_policies() {
    let world = race(
        "1 ms: 1, 3 ms: 1",
        1,
        "",
        &["A", "B"],
        &extrema_claims(5, "0.7", "0.3"),
    );
    let mut product = build(&world, "Max");
    let start = product.initial[0].2;
    let rejected = product
        .decided
        .iter()
        .find(|(_, verdict)| *verdict == MonitorVerdict::Reject)
        .expect("a non-late terminal")
        .0;
    product
        .edges
        .push(fsl_analyze::exact_probabilistic::ProbEdge {
            from: start,
            choice: ProductAction::TerminalStutter,
            action: None,
            draw: None,
            to: rejected,
            probability: number(ratio(1, 1)),
            elapsed: number(ratio(0, 1)),
            rewards: boxed(Vec::new()),
        });
    product.edges.sort_by_key(|edge| edge.from);
    let solve = |bound| {
        let FhResult::Exact { values, policy } = fh_or_stop(
            decide_bounded_event(
                &product,
                &bound,
                &ExactProbLimits::default(),
                &item_exec(&ExactProbLimits::default()),
            ),
            "a bounded row graph",
        ) else {
            panic!("exact values")
        };
        (values[start.index()].fixture_copy(), policy)
    };
    let (min, min_policy) = solve(Bound::AtLeast(ratio(1, 2)));
    assert_eq!(min, ratio(0, 1));
    assert_eq!(
        witness_or_stop(
            fsl_analyze::exact_probabilistic::policy_action(
                &product,
                start,
                &min_policy,
                &item_exec(&ExactProbLimits::default())
            ),
            "minimum policy action"
        ),
        Some(ProductAction::TerminalStutter)
    );
    assert!(item_or_stop(
        free_delays_choice(
            &product,
            start,
            &min_policy,
            &item_exec(&ExactProbLimits::default())
        ),
        "minimum free-delay choice"
    )
    .is_none());
    let (max, max_policy) = solve(Bound::AtMost(ratio(1, 2)));
    assert_eq!(max, ratio(3, 4));
    assert!(
        matches!(witness_or_stop(fsl_analyze::exact_probabilistic::policy_action(&product, start, &max_policy, &item_exec(&ExactProbLimits::default())), "maximum policy action"), Some(ProductAction::FreeDelays(rows)) if rows.len() == 2)
    );
    let mut randomized: Vec<_> = max_policy
        .iter()
        .map(|choice| choice.map(|index| SchedulerChoice::Deterministic(ActionChoice(index))))
        .collect();
    randomized[start.index()] = Some(SchedulerChoice::Randomized(vec![
        (ActionChoice(0), number(ratio(1, 2))),
        (ActionChoice(1), number(ratio(1, 2))),
    ]));
    let entry = witness_or_stop(
        fsl_analyze::exact_probabilistic::entry_choice(
            &product,
            start,
            &randomized,
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        ),
        "root and row randomizations compose",
    );
    let EntryChoice::Randomized(alternatives) = entry else {
        panic!("two root alternatives")
    };
    assert_eq!(alternatives.len(), 2);
    assert!(
        matches!(&alternatives[0], (ProductAction::TerminalStutter, mass) if &**mass == &ratio(1, 2))
    );
    assert!(
        matches!(&alternatives[1], (ProductAction::FreeDelays(rows), mass) if rows.len() == 2 && &**mass == &ratio(1, 2))
    );
}

fn row(given: &[(&str, u64)], free: &[(&str, u64)]) -> Named {
    let owned = |list: &[(&str, u64)]| {
        list.iter()
            .map(|(name, delay)| ((*name).to_owned(), *delay))
            .collect()
    };
    (owned(given), owned(free))
}

/// The initial state's row choices in edge order, each once, grouped by row.
fn row_choices(world: &World, product: &ProbProduct) -> Vec<Vec<Named>> {
    let start = product.initial[0].2;
    let mut rows: Vec<Vec<Named>> = Vec::new();
    for edge in product.edges.iter().filter(|edge| edge.from == start) {
        let ProductAction::FreeDelays(bodies) = &edge.choice else {
            panic!("a mixed race offers FreeDelays only: {:?}", edge.choice);
        };
        let [body] = bodies.as_slice() else {
            panic!("a row-choice edge names one row: {bodies:?}");
        };
        let choice = named(world, body);
        match rows.last_mut() {
            Some(last) if last[0].0 == choice.0 => {
                if last.last() != Some(&choice) {
                    last.push(choice);
                }
            }
            _ => rows.push(vec![choice]),
        }
    }
    rows
}

/// The number of `FreeDelays` actions the row choices make: one row choice
/// per row.
fn actions(rows: &[Vec<Named>]) -> usize {
    rows.iter().map(Vec::len).product()
}

/// The initial value of a deadline claim and the whole `FreeDelays` action
/// its policy takes at the initial state.
fn decide(world: &World, product: &ProbProduct, bound: Bound) -> (Rational, Vec<Named>) {
    let result = fh_or_stop(
        decide_bounded_event(
            product,
            &bound,
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        ),
        "the digital product is acyclic",
    );
    let FhResult::Exact { values, policy } = result else {
        panic!("exact values: {result:?}");
    };
    let start = product.initial[0].2;
    (
        values[start.index()].fixture_copy(),
        witness(world, product, start, &policy),
    )
}

fn witness(
    world: &World,
    product: &ProbProduct,
    state: fsl_analyze::exact_probabilistic::ProbStateId,
    policy: &[Option<usize>],
) -> Vec<Named> {
    let Some(ProductAction::FreeDelays(rows)) = item_or_stop(
        free_delays_choice(
            product,
            state,
            policy,
            &item_exec(&ExactProbLimits::default()),
        ),
        "free-delay witness choice",
    ) else {
        panic!("the policy takes a FreeDelays action at the initial state");
    };
    rows.iter().map(|row| named(world, row)).collect()
}

/// FR-204-AC-6 (TC-642 step 3): the one row given `[2]` offers `B` the delays
/// 1, 2 and 3; the minimum `0` takes `B` delay 3 and the maximum `1` delay 1,
/// and the tie at `m = 2` splits `1/2` and `1/2`.
#[trace("TC-642", "FR-204-AC-6")]
#[test]
fn race_offers_three_free_delays_actions() {
    let world = race(
        "2 ms: 1",
        1,
        "",
        &["A", "B"],
        &extrema_claims(5, "0.5", "0.5"),
    );
    let built = build(&world, "Max");
    assert_eq!(built.kind, ProductKind::Mdp);
    let rows = row_choices(&world, &built);
    assert_eq!(
        rows,
        [vec![
            row(&[("A", 2)], &[("B", 1)]),
            row(&[("A", 2)], &[("B", 2)]),
            row(&[("A", 2)], &[("B", 3)]),
        ]]
    );
    assert_eq!(actions(&rows), 3);
    let tie: Vec<_> = built
        .edges
        .iter()
        .filter(|edge| {
            edge.from == built.initial[0].2
                && matches!(&edge.choice, ProductAction::FreeDelays(rows)
                    if rows[0].free[0].1 == FreeDelay::Tick(2))
        })
        .map(|edge| edge.probability.fixture_copy())
        .collect();
    assert_eq!(tie, [ratio(1, 2), ratio(1, 2)], "the tie at m = 2");

    let (maximum, max_witness) = decide(&world, &built, Bound::AtMost(ratio(1, 2)));
    assert_eq!(maximum, ratio(1, 1));
    assert_eq!(max_witness, [row(&[("A", 2)], &[("B", 1)])]);
    let (minimum, min_witness) = decide(&world, &build(&world, "Min"), Bound::AtLeast(ratio(1, 2)));
    assert_eq!(minimum, ratio(0, 1));
    assert_eq!(min_witness, [row(&[("A", 2)], &[("B", 3)])]);
}

/// FR-204-AC-7 (TC-642 step 4): with `B` guarded by `x >= 2 ms` the maximum
/// is the tie `1/2`, taken by the row given `[2]` to `B` delay 2, and the
/// minimum `0`. Under every scheduler the same claim is decided with `A`'s
/// distribution applied (`a_later_guard_is_decided_under_every_scheduler`).
#[trace("TC-642", "FR-204-AC-7")]
#[test]
fn a_later_guard_leaves_the_tie_as_the_maximum() {
    let world = later_guard_race();
    let built = build(&world, "Max");
    assert_eq!(actions(&row_choices(&world, &built)), 2);
    let (maximum, max_witness) = decide(&world, &built, Bound::AtMost(ratio(2, 5)));
    assert_eq!(maximum, ratio(1, 2));
    assert!(
        fixture_less(&ratio(2, 5), &maximum),
        "`<= 0.4` is refuted on the maximum"
    );
    assert!(!fixture_less(&ratio(1, 2), &maximum), "`<= 0.5` is proved");
    assert_eq!(max_witness, [row(&[("A", 2)], &[("B", 2)])]);
    let (minimum, _) = decide(&world, &build(&world, "Min"), Bound::AtLeast(ratio(1, 2)));
    assert_eq!(minimum, ratio(0, 1));
}

/// FR-204-AC-7 (TC-642 step 4): under every scheduler the claim of
/// `a_later_guard_leaves_the_tie_as_the_maximum` is decided with `A`'s
/// distribution applied, never refused `DelayDistribution`.
#[trace("TC-642", "FR-204-AC-7")]
#[test]
fn a_later_guard_is_decided_under_every_scheduler() {
    let world = later_guard_race();
    let built = build(&world, "Every");
    assert!(!built.states.is_empty());
}

/// The race of `a_later_guard_leaves_the_tie_as_the_maximum`.
fn later_guard_race() -> World {
    race(
        "2 ms: 1",
        2,
        "",
        &["A", "B"],
        &format!(
            "{}{}",
            extrema_claims(5, "0.4", "0.5"),
            claim(
                "Every",
                "under every scheduler",
                "<= 0.5",
                "eventually[0 ms, 5 ms] holds(c.late)"
            ),
        ),
    )
}

/// FR-204-AC-8 (TC-642 step 5): two rows, given `[1]` and `[3]`,
/// each offering `B` the delays 1 to 3, make nine actions; the maximum `3/4`
/// and the minimum `1/4` take the least attaining delay of each row.
#[trace("TC-642", "FR-204-AC-8")]
#[trace("TC-642", "FR-204-AC-9")]
#[trace("FSpec-TC-374", "FSpec-FR-413-AC-8")]
#[test]
fn two_rows_take_the_least_attaining_delay_of_each() {
    let world = race(
        "1 ms: 1, 3 ms: 1",
        1,
        "",
        &["A", "B"],
        &extrema_claims(5, "0.7", "0.3"),
    );
    let built = build(&world, "Max");
    let rows = row_choices(&world, &built);
    let delays = |given: u64| -> Vec<Named> {
        (1..=3)
            .map(|delay| row(&[("A", given)], &[("B", delay)]))
            .collect()
    };
    assert_eq!(rows, [delays(1), delays(3)]);
    assert_eq!(actions(&rows), 9);

    let (maximum, max_witness) = decide(&world, &built, Bound::AtMost(ratio(7, 10)));
    assert_eq!(maximum, ratio(3, 4));
    assert!(
        fixture_less(&ratio(7, 10), &maximum),
        "`<= 0.7` is refuted on the maximum"
    );
    assert_eq!(
        max_witness,
        [row(&[("A", 1)], &[("B", 1)]), row(&[("A", 3)], &[("B", 1)])]
    );
    let (minimum, min_witness) =
        decide(&world, &build(&world, "Min"), Bound::AtLeast(ratio(3, 10)));
    assert_eq!(minimum, ratio(1, 4));
    assert!(
        fixture_less(&minimum, &ratio(3, 10)),
        "`>= 0.3` is refuted on the minimum"
    );
    assert_eq!(
        min_witness,
        [row(&[("A", 1)], &[("B", 2)]), row(&[("A", 3)], &[("B", 3)])]
    );
}

/// FR-204-AC-9: the `Race` producer's maximum and minimum scheduler entries
/// retain the independently selected `B` delay for each given `A` row.
#[trace("TC-642", "FR-204-AC-9")]
#[test]
fn timed_race_replays_the_maximum_and_minimum_free_delay_rows() {
    let world = race(
        "1 ms: 1, 3 ms: 1",
        1,
        "",
        &["A", "B"],
        &extrema_claims(5, "0.7", "0.3"),
    );
    let engines = Engines::fsl().expect("the linked engines are admitted");
    for (name, expected_delays) in [("Max", [1, 1]), ("Min", [2, 3])] {
        let claim = crate::claims::claim_ref(world.package.checker_record(), name);
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(
            fsl_foundation::RequestIndex::new(0),
            fsl_analyze::exact_probabilistic::ProductRequest {
                subject: ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim,
                limits: ExactProbLimits::default(),
            },
            output_limits.value,
        );
        let record = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let analysis_root = crate::route::TestRoot::new();
            analyze_items(
                &engines,
                vec![item],
                analysis_root.bounds().cancel(),
                &analysis_root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        let evidence = record
            .probabilistic_counterexample
            .as_ref()
            .unwrap_or_else(|| panic!("{name} witness replays: {record:#?}"));
        assert!(
            evidence.evidence().scheduler.iter().any(|(_, choice)| {
                matches!(
                    choice,
                    ProbabilisticSchedulerChoice::Deterministic(
                        ReplayProductAction::FreeDelays(rows)
                    ) if rows.len() == 2
                        && rows[0].given.len() == 1
                        && rows[0].given[0].1 == 1
                        && rows[0].free.len() == 1
                        && rows[0].free[0].1 == FreeDelay::Class(fsl_replay::ClassDelta { steps: expected_delays[0] * 2, rank: 0 })
                        && rows[1].given.len() == 1
                        && rows[1].given[0].1 == 3
                        && rows[1].free.len() == 1
                        && rows[1].free[0].1 == FreeDelay::Class(fsl_replay::ClassDelta { steps: expected_delays[1] * 2, rank: 0 })
                )
            }),
            "{name} keeps both race-row scheduler choices"
        );
    }
}

/// FR-204-AC-10's `Detour`: `B` leads to `Half`, where `G` (sets `b`) and `L`
/// tie at one more millisecond.
fn detour(claims: &str) -> World {
    model(
        &[
            ("A", &["phase", "late"]),
            ("B", &["phase"]),
            ("G", &["phase", "late"]),
            ("L", &["phase"]),
        ],
        &format!(
            "{}{}{}{}\
             time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
             delay M::Call::A ~ discrete {{ 1 ms: 1, 3 ms: 1 }};\n\
             delay M::Call::G ~ discrete {{ 1 ms: 1 }};\n\
             delay M::Call::L ~ discrete {{ 1 ms: 1 }};\n{}{claims}",
            operation("A", "self.phase = 0", "self.phase = 2 and self.late = true"),
            operation("B", "self.phase = 0 and self.x >= 1 ms", "self.phase = 1"),
            operation("G", "self.phase = 1", "self.phase = 2 and self.late = true"),
            operation("L", "self.phase = 1", "self.phase = 2"),
            workload("All", &["A", "B", "G", "L"]),
        ),
    )
}

/// FR-204-AC-10 (TC-642 step 6), the separating vector: after the draw the
/// maximum is `3/4` and the minimum `3/8`, so `<= 0.7` and `>= 0.45` are both
/// refuted; a choice made before the draw would give `5/8`, `1/2` and `1/2`
/// for `B` at 1, 2 and 3, proving both claims.
#[trace("TC-642", "FR-204-AC-10")]
#[test]
fn detour_separates_the_post_draw_choice_from_the_pre_draw_one() {
    let event = "eventually[0 ms, 2 ms] holds(c.late)";
    let world = detour(&format!(
        "{}{}",
        claim("Max", "under All", "<= 0.7", event),
        claim("Min", "under All", ">= 0.45", event),
    ));
    let built = build(&world, "Max");
    let rows = row_choices(&world, &built);
    assert_eq!(actions(&rows), 9);

    let result = fh_or_stop(
        decide_bounded_event(
            &built,
            &Bound::AtMost(ratio(7, 10)),
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        ),
        "the digital product is acyclic",
    );
    let FhResult::Exact { values, policy } = result else {
        panic!("exact values: {result:?}");
    };
    let start = built.initial[0].2;
    let maximum = values[start.index()].fixture_copy();
    assert_eq!(maximum, ratio(3, 4));
    assert!(
        fixture_less(&ratio(7, 10), &maximum),
        "`<= 0.7` is refuted on the maximum"
    );
    assert_eq!(
        witness(&world, &built, start, &policy),
        [row(&[("A", 1)], &[("B", 2)]), row(&[("A", 3)], &[("B", 1)])]
    );

    // Before the draw the scheduler would fix one delay `d` for both rows:
    // `Σ_g P(g) Q(g, d)`, read from the row-choice edges with `B` at `d`.
    // The race's successors have no further free delay, so their values are
    // the scheduler's under either objective.
    let pre_draw = |delay: u64| {
        built
            .edges
            .iter()
            .filter(|edge| {
                edge.from == start
                    && matches!(&edge.choice, ProductAction::FreeDelays(rows)
                        if rows[0].free[0].1 == FreeDelay::Tick(delay))
            })
            .fold(ratio(0, 1), |sum, edge| {
                fixture_add(
                    &sum,
                    &fixture_mul(&edge.probability, &values[edge.to.index()]),
                )
            })
    };
    assert_eq!(
        [pre_draw(1), pre_draw(2), pre_draw(3)],
        [ratio(5, 8), ratio(1, 2), ratio(1, 2)]
    );
    assert!(
        !fixture_less(&ratio(7, 10), &ratio(5, 8)),
        "before the draw `<= 0.7` would be proved"
    );

    let (minimum, min_witness) =
        decide(&world, &build(&world, "Min"), Bound::AtLeast(ratio(9, 20)));
    assert_eq!(minimum, ratio(3, 8));
    assert!(
        fixture_less(&minimum, &ratio(9, 20)),
        "`>= 0.45` is refuted on the minimum"
    );
    assert!(
        !fixture_less(&ratio(1, 2), &ratio(9, 20)),
        "before the draw `>= 0.45` would be proved"
    );
    assert_eq!(
        min_witness,
        [row(&[("A", 1)], &[("B", 1)]), row(&[("A", 3)], &[("B", 2)])]
    );
}

/// FR-204-AC-11 (TC-642 step 7): with a second free operation `C` each row
/// assigns both `B` and `C`; the maximum `1` takes `B` 1, `C` 2 and the
/// minimum `0` takes `B` 2, `C` 1.
#[trace("TC-642", "FR-204-AC-11")]
#[test]
fn every_free_identity_is_in_each_row() {
    let world = race(
        "2 ms: 1",
        1,
        &operation("C", "self.phase = 0 and self.x >= 1 ms", "self.phase = 2"),
        &["A", "B", "C"],
        &extrema_claims(5, "0.5", "0.5"),
    );
    let built = build(&world, "Max");
    let rows = row_choices(&world, &built);
    let expected: Vec<Named> = (1..=3)
        .flat_map(|b| (1..=3).map(move |c| row(&[("A", 2)], &[("B", b), ("C", c)])))
        .collect();
    assert_eq!(rows, [expected]);
    assert!(rows[0].iter().all(|candidate| {
        candidate.1.len() == 2
            && candidate.1.iter().any(|(name, _)| name == "B")
            && candidate.1.iter().any(|(name, _)| name == "C")
    }));
    assert_eq!(actions(&rows), 9);

    let (maximum, max_witness) = decide(&world, &built, Bound::AtMost(ratio(1, 2)));
    assert_eq!(maximum, ratio(1, 1));
    assert_eq!(max_witness, [row(&[("A", 2)], &[("B", 1), ("C", 2)])]);
    let (minimum, min_witness) = decide(&world, &build(&world, "Min"), Bound::AtLeast(ratio(1, 2)));
    assert_eq!(minimum, ratio(0, 1));
    assert_eq!(min_witness, [row(&[("A", 2)], &[("B", 2), ("C", 1)])]);
}

/// FR-204-AC-12's `Loop` with `A`'s delay `a_delay`: `B` resets `x` and keeps
/// `Idle`. `Reach` is AC-12's claim; `Cost` is the expected number of `B`
/// steps until `b`.
fn loop_world(a_delay: &str) -> World {
    model(
        &[("A", &["phase", "late"]), ("B", &["x"])],
        &format!(
            "{}{}\
             time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 2 ms }}\n\
             delay M::Call::A ~ discrete {{ {a_delay} }};\n\
             reward steps on M::Call::B = 1;\n{}\
             probabilistic Reach using inf on M over (c: M::Call) under Both on origin \
             {{ probability <= 0.9 [ eventually holds(c.late) ] }}\n\
             probabilistic Cost using inf on M over (c: M::Call) under Both on origin \
             {{ expected accumulate steps until holds(c.late) <= 5 }}\n",
            operation("A", "self.phase = 0", "self.phase = 2 and self.late = true"),
            operation("B", "self.phase = 0 and self.x >= 1 ms", "self.x = 0 ms"),
            workload("Both", &["A", "B"]),
        ),
    )
}

/// A fair scheduler's deterministic choices as an evaluator policy.
fn deterministic(policy: &[Option<SchedulerChoice>]) -> Vec<Option<usize>> {
    policy
        .iter()
        .map(|choice| match choice {
            Some(SchedulerChoice::Deterministic(ActionChoice(index))) => Some(*index),
            _ => None,
        })
        .collect()
}

/// FR-204 "row-factored operator" for FR-200's fair reachability: over
/// AC-12's `Loop` the fair maximum is `1` and its scheduler takes the end
/// component's exit, `B` delay 2, not the row choice `B` delay 1.
#[trace("TC-642", "FR-204-AC-12")]
#[test]
fn fair_reachability_takes_the_row_factored_exit() {
    let world = loop_world("2 ms: 1");
    let built = build(&world, "Reach");
    let start = built.initial[0].2;
    let target: Vec<bool> = built.labels.iter().map(|labels| labels[0]).collect();
    let result = fair_or_stop(
        decide_fair_reachability(
            &built,
            None,
            &target,
            UnboundedObjective::Max,
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        ),
        "the fair maximum is decided",
    );
    assert_eq!(result.values.len(), built.states.len());
    assert_eq!(
        result.values[start.index()],
        ExtRational::Finite(number(ratio(1, 1)))
    );
    assert_eq!(
        witness(&world, &built, start, &deterministic(&result.policy)),
        [row(&[("A", 2)], &[("B", 2)])]
    );
}

/// with `A` drawing 1 or 2 ms, `Loop`'s initial state has two rows.
/// FR-200's fair reachability and fair expected reward decide it through the
/// row-factored operator: maximum reachability `1`; minimum expected `B`
/// steps `1/4` (row `[1]` takes `B` delay 2, where `A` wins alone; row `[2]`
/// takes the tie, `1/2`, over returning at cost 1); maximum `3/2` (both rows
/// take `B` delay 1).
#[trace("TC-642")]
#[test]
fn fair_decisions_read_two_rows_through_the_row_factored_operator() {
    let world = loop_world("1 ms: 1, 2 ms: 1");
    let built = build(&world, "Reach");
    let start = built.initial[0].2;
    assert_eq!(actions(&row_choices(&world, &built)), 4);
    let target: Vec<bool> = built.labels.iter().map(|labels| labels[0]).collect();
    let limits = ExactProbLimits::default();
    let reach = fair_or_stop(
        decide_fair_reachability(
            &built,
            None,
            &target,
            UnboundedObjective::Max,
            &limits,
            &item_exec(&limits),
        ),
        "the fair maximum is decided",
    );
    assert_eq!(
        reach.values[start.index()],
        ExtRational::Finite(number(ratio(1, 1)))
    );

    let built = build(&world, "Cost");
    let start = built.initial[0].2;
    let target: Vec<bool> = built.labels.iter().map(|labels| labels[0]).collect();
    let minimum = fair_or_stop(
        decide_fair_expected_reward(
            &built,
            &target,
            "steps",
            UnboundedObjective::Min,
            &limits,
            &item_exec(&limits),
        ),
        "the fair minimum is decided",
    );
    assert_eq!(minimum.values.len(), built.states.len());
    assert_eq!(
        minimum.values[start.index()],
        ExtRational::Finite(number(ratio(1, 4)))
    );
    let policy = deterministic(minimum.policy.as_deref().expect("a fair scheduler"));
    assert_eq!(
        witness(&world, &built, start, &policy),
        [row(&[("A", 1)], &[("B", 2)]), row(&[("A", 2)], &[("B", 2)])]
    );
    let maximum = fair_or_stop(
        decide_fair_expected_reward(
            &built,
            &target,
            "steps",
            UnboundedObjective::Max,
            &limits,
            &item_exec(&limits),
        ),
        "the fair maximum is decided",
    );
    assert_eq!(
        maximum.values[start.index()],
        ExtRational::Finite(number(ratio(3, 2)))
    );
}

/// FR-204-AC-12 (TC-642 step 8): `Loop`'s `B` delay 1 returns to the initial
/// state and delay 2 ties with `A`. Both attain the maximum's upper iterate
/// 1; the maximum `1` takes the end component's exit, `B` delay 2, and the
/// chain `B` delay 1 induces never reaches `b`: it is the minimum's choice,
/// with value `0`.
#[trace("TC-642", "FR-204-AC-12")]
#[test]
fn loop_witness_takes_the_end_component_exit() {
    let world = loop_world("2 ms: 1");
    let built = build(&world, "Reach");
    let start = built.initial[0].2;
    assert_eq!(
        row_choices(&world, &built),
        [vec![
            row(&[("A", 2)], &[("B", 1)]),
            row(&[("A", 2)], &[("B", 2)])
        ]]
    );
    let returns = built.edges.iter().any(|edge| {
        edge.from == start
            && edge.to == start
            && matches!(&edge.choice, ProductAction::FreeDelays(rows) if rows[0].free[0].1 == FreeDelay::Tick(1))
    });
    assert!(returns, "`B` delay 1 wins and returns to the initial state");
    let target: Vec<bool> = built.labels.iter().map(|labels| labels[0]).collect();
    // ADR-026 SD-3 takes tied identities in order at one instant, each while
    // still enabled: with `B` first, `A` is still enabled and sets `b`, so
    // every outcome of the tie reaches the target.
    let tie: Vec<_> = built
        .edges
        .iter()
        .filter(|edge| {
            edge.from == start
                && matches!(&edge.choice, ProductAction::FreeDelays(rows) if rows[0].free[0].1 == FreeDelay::Tick(2))
        })
        .collect();
    assert_eq!(tie.len(), 2, "one edge per order of the tie");
    assert!(tie.iter().all(|edge| target[edge.to.index()]));

    let limits = ExactProbLimits::default();
    let maximum = unbounded_or_stop(
        decide_reachability(
            &built,
            &target,
            UnboundedObjective::Max,
            &limits,
            &item_exec(&limits),
        ),
        "the labelled product is solved",
    );
    assert_eq!(
        maximum.values[start.index()],
        ExtRational::Finite(number(ratio(1, 1)))
    );
    assert!(
        fixture_less(&ratio(9, 10), &ratio(1, 1)),
        "`<= 0.9` is refuted on the maximum"
    );
    assert_eq!(
        witness(&world, &built, start, &maximum.policy),
        [row(&[("A", 2)], &[("B", 2)])]
    );
    let minimum = unbounded_or_stop(
        decide_reachability(
            &built,
            &target,
            UnboundedObjective::Min,
            &limits,
            &item_exec(&limits),
        ),
        "the labelled product is solved",
    );
    assert_eq!(
        minimum.values[start.index()],
        ExtRational::Finite(number(ratio(0, 1)))
    );
    assert_eq!(
        witness(&world, &built, start, &minimum.policy),
        [row(&[("A", 2)], &[("B", 1)])]
    );
}

/// FR-196-AC-14 (TC-631 step 12): a given `A` drawing 9 or 10 digital units
/// and a free `B` in `[1, 2]` make two rows, given `[9]` before `[10]`
/// (numeric order), each assigning `B` alone; four actions, and no state key
/// carries a pending given draw.
#[trace("TC-631", "FR-196-AC-14")]
#[test]
fn rows_are_in_numeric_order_and_add_no_key_member() {
    let world = model(
        &[("A", &["phase"]), ("B", &["phase", "late"])],
        &format!(
            "{}{}\
             time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 10 ms }}\n\
             delay M::Call::A ~ discrete {{ 10 ms: 1, 9 ms: 1 }};\n{}{}",
            operation("A", "self.phase = 0", "self.phase = 2"),
            operation(
                "B",
                "self.phase = 0 and self.x >= 1 ms and self.x <= 2 ms",
                "self.phase = 2 and self.late = true",
            ),
            workload("Both", &["A", "B"]),
            claim(
                "Rows",
                "under Both",
                ">= 0.5",
                "eventually[0 ms, 12 ms] holds(c.late)"
            ),
        ),
    );
    let built = build(&world, "Rows");
    let rows = row_choices(&world, &built);
    assert_eq!(
        rows,
        [
            vec![row(&[("A", 9)], &[("B", 1)]), row(&[("A", 9)], &[("B", 2)])],
            vec![
                row(&[("A", 10)], &[("B", 1)]),
                row(&[("A", 10)], &[("B", 2)])
            ],
        ]
    );
    assert_eq!(actions(&rows), 4);
    assert!(built.states.iter().all(|key| key.pending.is_none()));
    let start = built.initial[0].2;
    let mass = |given: u64, free: u64| {
        built
            .edges
            .iter()
            .filter(|edge| {
                edge.from == start
                    && matches!(&edge.choice, ProductAction::FreeDelays(rows)
                        if rows[0].given[0].1 == given && rows[0].free[0].1 == FreeDelay::Tick(free))
            })
            .fold(ratio(0, 1), |sum, edge| fixture_add(&sum, &edge.probability))
    };
    for given in [9, 10] {
        for free in [1, 2] {
            assert_eq!(mass(given, free), ratio(1, 2), "P(g) folded into the row");
        }
    }
}

/// The racing identity `name` among the initial state's row choices.
fn racer(world: &World, product: &ProbProduct, name: &str) -> ScheduledIdentity {
    product
        .outgoing(product.initial[0].2)
        .iter()
        .find_map(|edge| match &edge.choice {
            ProductAction::FreeDelays(rows) => rows
                .iter()
                .flat_map(|row| {
                    row.given
                        .iter()
                        .map(|(id, _)| id)
                        .chain(row.free.iter().map(|(id, _)| id))
                })
                .find(|identity| short(world, &identity.operation) == name)
                .map(copy_identity),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no racer {name}"))
}

fn schedule(world: &World, product: &ProbProduct, name: &str) -> Schedule {
    Schedule::of(&world.system(), &racer(world, product, name)).expect("the schedule encodes")
}

/// The initial state's race as the spec states it: each given racer's
/// conditioned support and each free racer's window, in digital units.
fn stated_race(
    world: &World,
    product: &ProbProduct,
    given: &[(&str, &[u64])],
    free: &[(&str, &[u64])],
) -> FreeDelaysRace {
    let given = given
        .iter()
        .map(|(name, support)| GivenRacer {
            identity: racer(world, product, name),
            schedule: schedule(world, product, name),
            support: support.iter().copied().collect(),
        })
        .collect();
    let free = free
        .iter()
        .map(|(name, window)| FreeRacer {
            identity: racer(world, product, name),
            schedule: schedule(world, product, name),
            window: window.iter().copied().collect(),
        })
        .collect();
    FreeDelaysRace::new(given, free).expect("a mixed race")
}

fn body_of(world: &World, rows: &[FreeDelayRow]) -> Vec<FreeDelayActionRow> {
    match ReplayProductAction::free_delays(&world.system(), rows).expect("the body encodes") {
        ReplayProductAction::FreeDelays(rows) => rows,
        other => panic!("a free-delays body: {other:?}"),
    }
}

/// Write `body` as JCS octets, read it back and admit it at `race`.
fn admit(
    race: &FreeDelaysRace,
    body: ReplayProductAction,
) -> Result<Vec<FreeDelayRow>, ProductActionRefusal> {
    let bytes = body.to_bytes().expect("the body writes");
    let action = ReplayProductAction::parse(&bytes, fixture_bounds(), fixture_storage())
        .expect("the body fits fixture bounds")?;
    race.admit(&action, fixture_bounds(), fixture_storage())
        .expect("the admitted race action fits fixture bounds")
}

/// Every refusal of `body` at `race` is `cause`, `invalid_runtime_input`/
/// `invalid-value`.
fn refuses(race: &FreeDelaysRace, rows: Vec<FreeDelayActionRow>, cause: ProductActionRefusal) {
    let refusal = admit(race, ReplayProductAction::FreeDelays(rows)).expect_err("the body refuses");
    assert_eq!(refusal, cause);
    assert_eq!(
        refusal.code(),
        CatalogCode::new("invalid_runtime_input", "invalid-value")
    );
}

fn accepted(product: &ProbProduct) -> Vec<bool> {
    let mut accepted = vec![false; product.states.len()];
    for (state, verdict) in &product.decided {
        if *verdict == MonitorVerdict::Accept {
            accepted[state.index()] = true;
        }
    }
    accepted
}

/// The whole action a witness step or entry names.
fn action_rows(world: &World, action: &ProductAction) -> Vec<Named> {
    let ProductAction::FreeDelays(rows) = action else {
        panic!("a FreeDelays action: {action:?}");
    };
    rows.iter().map(|row| named(world, row)).collect()
}

/// The mass the row choice `row` gives the initial state's successor `to`.
fn row_mass(product: &ProbProduct, row: &FreeDelayRow, to: ProbStateId) -> Rational {
    product
        .outgoing(product.initial[0].2)
        .iter()
        .filter(|edge| {
            edge.to == to
                && matches!(&edge.choice, ProductAction::FreeDelays(body)
                    if body.as_slice() == std::slice::from_ref(row))
        })
        .fold(ratio(0, 1), |sum, edge| {
            fixture_add(&sum, &edge.probability)
        })
}

/// FR-204-AC-10 (TC-637, TC-642 step 6): `Detour`'s maximum
/// witness entry is the `FreeDelays` action given `[1]` to `B` delay 2 and
/// given `[3]` to `B` delay 1, and its path set is `A` at 1 ms (`1/2`) then
/// `B` at 1 ms followed by `G` (`1/4`): `3/4 > 7/10`. The first step's merged
/// `1/2` comes from row `[1]` alone and the `B` step's `1/2` from row `[3]`.
/// One path alone does not pass the bound.
#[trace("TC-637")]
#[trace("TC-642", "FR-204-AC-10")]
#[test]
fn detour_maximum_witness_is_a_two_path_set_of_merged_steps() {
    let world = detour(&claim(
        "Max",
        "under All",
        "<= 0.7",
        "eventually[0 ms, 2 ms] holds(c.late)",
    ));
    let built = build(&world, "Max");
    let FhResult::Exact { policy, .. } = fh_or_stop(
        decide_bounded_event(
            &built,
            &Bound::AtMost(ratio(7, 10)),
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        ),
        "the digital product is acyclic",
    ) else {
        panic!("exact values");
    };
    let start = built.initial[0].2;
    let produce = |max_witness_paths| {
        produce_witness(
            &built,
            &policy,
            WitnessScope::Workload,
            start,
            &accepted(&built),
            &ratio(7, 10),
            &ExactProbLimits {
                max_witness_paths,
                ..ExactProbLimits::default()
            },
            &item_exec(&ExactProbLimits::default()),
        )
    };
    let witness = witness_or_stop(produce(2), "the policy induces a chain")
        .expect("two paths pass the bound");
    let expected = [row(&[("A", 1)], &[("B", 2)]), row(&[("A", 3)], &[("B", 1)])];
    // FR-204 "Evidence": the race state's entry, and the entry of the
    // continuation state the chain also reaches (a unit delay no emitted path
    // leaves).
    let [(entry_state, entry), (continuation, delay)] = witness.entries.as_slice() else {
        panic!(
            "the race state and one continuation state: {:?}",
            witness.entries
        );
    };
    assert_eq!(*entry_state, start);
    assert_eq!(action_rows(&world, entry), expected);
    assert!(matches!(delay, ProductAction::UnitDelay));
    assert!(witness.paths.iter().all(|path| path
        .steps
        .iter()
        .take(path.steps.len() - 1)
        .all(|step| step.to != *continuation)));

    let probabilities: Vec<Rational> = witness
        .paths
        .iter()
        .map(|path| path.probability.fixture_copy())
        .collect();
    assert_eq!(probabilities, [ratio(1, 2), ratio(1, 4)]);
    let sum = probabilities
        .iter()
        .fold(ratio(0, 1), |sum, p| fixture_add(&sum, p));
    assert_eq!(sum, ratio(3, 4));
    assert!(fixture_less(&ratio(7, 10), &sum));

    let [a_wins] = witness.paths[0].steps.as_slice() else {
        panic!("A at 1 ms is one step");
    };
    let [b_wins, g_wins] = witness.paths[1].steps.as_slice() else {
        panic!("B at 1 ms then G is two steps");
    };
    for merged in [a_wins, b_wins] {
        assert_eq!(action_rows(&world, &merged.action), expected);
        assert!(merged.draw.is_none(), "a merged step carries no draw");
        assert_eq!(&*merged.probability, &ratio(1, 2));
    }
    assert!(!matches!(g_wins.action, ProductAction::FreeDelays(_)));
    assert_eq!(&*g_wins.probability, &ratio(1, 2));
    let ProductAction::FreeDelays(rows) = entry else {
        unreachable!("asserted above");
    };
    assert_eq!(row_mass(&built, &rows[0], a_wins.to), ratio(1, 2));
    assert_eq!(row_mass(&built, &rows[1], a_wins.to), ratio(0, 1));
    assert_eq!(row_mass(&built, &rows[0], b_wins.to), ratio(0, 1));
    assert_eq!(row_mass(&built, &rows[1], b_wins.to), ratio(1, 2));

    assert!(
        matches!(
            produce(1),
            Err(fsl_analyze::exact_probabilistic::WitnessError::Limit {
                limit: fsl_replay::ModelCheckLimit::ExactProbMaxWitnessPaths,
                value: 1
            })
        ),
        "`1/2` alone does not pass `7/10` before the path budget stops production"
    );

    // A path probability wider than `max_rational_bits` is unproducible.
    let narrow = ExactProbLimits {
        max_rational_bits: 1,
        ..ExactProbLimits::default()
    };
    let produce_with = |limits: &ExactProbLimits| {
        produce_witness(
            &built,
            &policy,
            WitnessScope::Workload,
            start,
            &accepted(&built),
            &ratio(7, 10),
            limits,
            &item_exec(limits),
        )
    };
    assert!(
        matches!(
            produce_with(&narrow),
            Err(fsl_analyze::exact_probabilistic::WitnessError::Limit {
                limit: fsl_replay::ModelCheckLimit::ExactProbMaxRationalBits,
                value: 1
            })
        ),
        "`1/2` needs two bits"
    );
    // Frontier pushes count against `max_transitions`: the two expansions
    // fit in 2, the four pushes do not.
    let mut few = ExactProbLimits::default();
    few.model.limits.max_transitions = 2;
    assert!(matches!(
        produce_with(&few),
        Err(fsl_analyze::exact_probabilistic::WitnessError::Limit {
            limit: fsl_replay::ModelCheckLimit::ExactProbMaxTransitions,
            value: 2
        })
    ));
    assert!(matches!(
        produce_with(&ExactProbLimits::default()),
        Ok(Some(_))
    ));
}

/// FR-204-AC-10 and FR-202-AC-8: the checked timed refutation preserves the
/// post-draw `FreeDelays` scheduler choice and replays its two merged paths.
#[trace("TC-642", "FR-204-AC-10")]
#[trace("FR-202-AC-8")]
#[test]
fn timed_detour_refutation_replays_its_free_delay_scheduler() {
    let world = detour(&claim(
        "Max",
        "under All",
        "<= 0.7",
        "eventually[0 ms, 2 ms] holds(c.late)",
    ));
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let max_claim = crate::claims::claim_ref(world.package.checker_record(), "Max");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        fsl_foundation::RequestIndex::new(0),
        fsl_analyze::exact_probabilistic::ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim: max_claim,
            limits: ExactProbLimits::default(),
        },
        output_limits.value,
    );
    let record = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let replayed_witness = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap_or_else(|| panic!("expected replayed Detour witness: {record:#?}"));
    assert_eq!(
        replayed_witness.mass().expect("replayed path-set mass"),
        &ratio(3, 4)
    );
    assert!(replayed_witness
        .evidence()
        .scheduler
        .iter()
        .any(|(_, choice)| match choice {
            ProbabilisticSchedulerChoice::Deterministic(ReplayProductAction::FreeDelays(rows)) => {
                rows.len() == 2
                    && rows[0].given.len() == 1
                    && rows[0].given[0].1 == 1
                    && rows[0].free.len() == 1
                    && rows[0].free[0].1
                        == FreeDelay::Class(fsl_replay::ClassDelta { steps: 4, rank: 0 })
                    && rows[1].given.len() == 1
                    && rows[1].given[0].1 == 3
                    && rows[1].free.len() == 1
                    && rows[1].free[0].1
                        == FreeDelay::Class(fsl_replay::ClassDelta { steps: 2, rank: 0 })
            }
            _ => false,
        }));
    // This continuation key is deterministic and has no FreeDelays alias,
    // so omitting its UnitDelay from the FreeDelays choice map is legitimate.
    assert!(
        replayed_witness
            .evidence()
            .scheduler
            .iter()
            .any(|(_, choice)| {
                matches!(
                    choice,
                    ProbabilisticSchedulerChoice::Deterministic(ReplayProductAction::UnitDelay)
                )
            }),
        "ordinary non-FreeDelays scheduler entries remain admissible"
    );
    let mut path_lengths: Vec<_> = replayed_witness
        .evidence()
        .paths
        .iter()
        .map(|path| path.steps.len())
        .collect();
    path_lengths.sort_unstable();
    assert_eq!(path_lengths, [1, 2]);

    let minimum_world = detour(&claim(
        "Min",
        "under All",
        ">= 0.45",
        "eventually[0 ms, 2 ms] holds(c.late)",
    ));
    let minimum_product = build(&minimum_world, "Min");
    let FhResult::Exact { values, policy } = fh_or_stop(
        decide_bounded_event(
            &minimum_product,
            &Bound::AtLeast(ratio(9, 20)),
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        ),
        "the digital product is acyclic",
    ) else {
        panic!("exact minimum value");
    };
    let initial = minimum_product.initial[0].2;
    assert_eq!(&*values[initial.index()], &ratio(3, 8));
    assert_eq!(
        witness(&minimum_world, &minimum_product, initial, &policy),
        [row(&[("A", 1)], &[("B", 1)]), row(&[("A", 3)], &[("B", 2)])]
    );
}

/// FR-202-AC-8: tampering with any part of a timed `FreeDelays` scheduler
/// action refuses replay as invalid runtime input.
#[trace("FR-202-AC-8")]
#[test]
fn timed_detour_scheduler_tampering_is_refused() {
    use fsl_replay::{InconclusiveCause, TerminalValue};

    let world = detour(&claim(
        "Max",
        "under All",
        "<= 0.7",
        "eventually[0 ms, 2 ms] holds(c.late)",
    ));
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Max");
    let tampered = |tamper: fn(&mut fsl_replay::ProbabilisticCounterexample)| {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = fsl_analyze::analyze::exact_probabilistic_item_witness_tampered(
            fsl_foundation::RequestIndex::new(0),
            fsl_analyze::exact_probabilistic::ProductRequest {
                subject: ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim,
                limits: ExactProbLimits::default(),
            },
            tamper,
            output_limits.value,
        );
        {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let analysis_root = crate::route::TestRoot::new();
            analyze_items(
                &engines,
                vec![item],
                analysis_root.bounds().cancel(),
                &analysis_root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0)
    };
    let refusal = |record: fsl_analyze::analyze::AnalyzeRecord| {
        assert!(
            matches!(
                (record.terminal().expect("terminal result").value()).native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(
                    fsl_foundation::diagnostic::Code::InvalidRuntimeInput
                ))
            ),
            "tampered scheduler action must be refused: {record:#?}"
        );
        assert!(record.probabilistic_counterexample.is_none());
    };
    fn scheduler(
        witness: &mut fsl_replay::ProbabilisticCounterexample,
    ) -> &mut Vec<FreeDelayActionRow> {
        witness
            .scheduler
            .iter_mut()
            .find_map(|(_, choice)| match choice {
                ProbabilisticSchedulerChoice::Deterministic(ReplayProductAction::FreeDelays(
                    rows,
                )) => Some(rows),
                _ => None,
            })
            .expect("the fixture has a FreeDelays action")
    }

    refusal(tampered(|witness| scheduler(witness).swap(0, 1)));
    refusal(tampered(|witness| {
        scheduler(witness).remove(1);
    }));
    refusal(tampered(|witness| {
        scheduler(witness)[0].free[0].1 = FreeDelay::Tick(4);
    }));
    refusal(tampered(|witness| {
        let schedule = { scheduler(witness)[0].free[0].0.clone() };
        let (_, choice) = witness
            .scheduler
            .iter_mut()
            .find(|(_, choice)| {
                matches!(
                    choice,
                    ProbabilisticSchedulerChoice::Deterministic(ReplayProductAction::FreeDelays(_))
                )
            })
            .expect("the fixture has a FreeDelays action");
        *choice =
            ProbabilisticSchedulerChoice::Deterministic(ReplayProductAction::WorkloadResolve {
                schedule,
                delay: 1,
            });
    }));
    refusal(tampered(|witness| {
        let schedule = { scheduler(witness)[0].free[0].0.clone() };
        let (_, choice) = witness
            .scheduler
            .iter_mut()
            .find(|(_, choice)| {
                !matches!(
                    choice,
                    ProbabilisticSchedulerChoice::Deterministic(ReplayProductAction::FreeDelays(_))
                )
            })
            .expect("a non-race scheduler state is present");
        *choice =
            ProbabilisticSchedulerChoice::Deterministic(ReplayProductAction::WorkloadResolve {
                schedule,
                delay: 1,
            });
    }));
}

/// TC-637: the `Detour` witness action's canonical body admits
/// at the race state (`A` drawing 1 or 3, `B` in `[1, 3]`); with its rows
/// swapped, with the row given `[3]` removed, with `B` delay 4, or as
/// `WorkloadResolve{B, 1}` it refuses `invalid_runtime_input`/`invalid-value`.
#[trace("TC-637")]
#[test]
fn detour_witness_body_admits_and_its_variants_refuse() {
    let world = detour(&claim(
        "Max",
        "under All",
        "<= 0.7",
        "eventually[0 ms, 2 ms] holds(c.late)",
    ));
    let built = build(&world, "Max");
    let FhResult::Exact { policy, .. } = fh_or_stop(
        decide_bounded_event(
            &built,
            &Bound::AtMost(ratio(7, 10)),
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        ),
        "the digital product is acyclic",
    ) else {
        panic!("exact values");
    };
    let start = built.initial[0].2;
    let Some(ProductAction::FreeDelays(rows)) = item_or_stop(
        free_delays_choice(
            &built,
            start,
            &policy,
            &item_exec(&ExactProbLimits::default()),
        ),
        "free-delay witness choice",
    ) else {
        panic!("a FreeDelays witness");
    };
    let race = stated_race(&world, &built, &[("A", &[1, 3])], &[("B", &[1, 2, 3])]);
    let body = body_of(&world, &rows);
    assert_eq!(
        admit(&race, ReplayProductAction::FreeDelays(body.clone())).expect("the witness admits"),
        rows.as_slice()
    );

    let mut swapped = body.clone();
    swapped.reverse();
    refuses(&race, swapped, ProductActionRefusal::RowOrder { row: 1 });
    let mut removed = body.clone();
    removed.truncate(1);
    refuses(&race, removed, ProductActionRefusal::RowsMissing);
    let mut late = body;
    late[1].free[0].1 = FreeDelay::Tick(4);
    refuses(
        &race,
        late,
        ProductActionRefusal::FreeOutsideWindow { row: 1 },
    );
    let resolve = admit(
        &race,
        ReplayProductAction::WorkloadResolve {
            schedule: schedule(&world, &built, "B"),
            delay: 1,
        },
    )
    .expect_err("WorkloadResolve is not offered at a mixed race");
    assert_eq!(resolve, ProductActionRefusal::Disabled);
    assert_eq!(
        resolve.code(),
        CatalogCode::new("invalid_runtime_input", "invalid-value")
    );
}

/// FR-204-AC-11 (TC-642 step 7): the maximum's row `B` delay 1, `C` delay 2
/// admits at the race state; the same row naming `B` alone refuses
/// `invalid_runtime_input`/`invalid-value`.
#[trace("TC-642", "FR-204-AC-11")]
#[test]
fn a_witness_row_naming_b_alone_refuses() {
    let world = race(
        "2 ms: 1",
        1,
        &operation("C", "self.phase = 0 and self.x >= 1 ms", "self.phase = 2"),
        &["A", "B", "C"],
        &extrema_claims(5, "0.5", "0.5"),
    );
    let built = build(&world, "Max");
    let FhResult::Exact { policy, .. } = fh_or_stop(
        decide_bounded_event(
            &built,
            &Bound::AtMost(ratio(1, 2)),
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        ),
        "the digital product is acyclic",
    ) else {
        panic!("exact values");
    };
    let Some(ProductAction::FreeDelays(rows)) = item_or_stop(
        free_delays_choice(
            &built,
            built.initial[0].2,
            &policy,
            &item_exec(&ExactProbLimits::default()),
        ),
        "free-delay witness choice",
    ) else {
        panic!("a FreeDelays witness");
    };
    let race = stated_race(
        &world,
        &built,
        &[("A", &[2])],
        &[("B", &[1, 2, 3]), ("C", &[1, 2, 3])],
    );
    let body = body_of(&world, &rows);
    assert_eq!(
        admit(&race, ReplayProductAction::FreeDelays(body.clone()))
            .expect("both free delays admit"),
        rows.as_slice()
    );
    let c = schedule(&world, &built, "C");
    let mut alone = body;
    alone[0].free.retain(|(schedule, _)| *schedule != c);
    assert_eq!(alone[0].free.len(), 1, "`B` alone");
    refuses(
        &race,
        alone,
        ProductActionRefusal::FreeIdentities { row: 0 },
    );

    let engines = Engines::fsl().expect("the linked engines are admitted");
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Max");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        fsl_foundation::RequestIndex::new(0),
        fsl_analyze::exact_probabilistic::ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            limits: ExactProbLimits::default(),
        },
        output_limits.value,
    );
    let admitted = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let evidence = admitted
        .probabilistic_counterexample
        .as_ref()
        .expect("the maximum refutation replays");
    assert_eq!(
        evidence.mass().expect("replayed path-set mass"),
        &ratio(1, 1)
    );
    let region_rows = rows
        .iter()
        .map(|row| FreeDelayRow {
            given: row
                .given
                .iter()
                .map(|(identity, delay)| (copy_identity(identity), *delay))
                .collect(),
            free: row
                .free
                .iter()
                .map(|(identity, delay)| {
                    (
                        copy_identity(identity),
                        FreeDelay::Class(fsl_replay::ClassDelta {
                            steps: u32::try_from(tick(*delay) * 2).expect("small class"),
                            rank: 0,
                        }),
                    )
                })
                .collect(),
        })
        .collect::<Vec<_>>();
    let expected_body = ReplayProductAction::free_delays(&world.system(), &region_rows)
        .expect("the expected FreeDelays action canonicalizes");
    assert!(evidence.evidence().scheduler.iter().any(|(_, choice)| {
        matches!(
            choice,
            ProbabilisticSchedulerChoice::Deterministic(action) if action == &expected_body
        )
    }));

    let c = schedule(&world, &built, "C");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = fsl_analyze::analyze::exact_probabilistic_item_witness_tampered(
        fsl_foundation::RequestIndex::new(0),
        fsl_analyze::exact_probabilistic::ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            limits: ExactProbLimits::default(),
        },
        move |witness| {
            let Some((
                _,
                ProbabilisticSchedulerChoice::Deterministic(ReplayProductAction::FreeDelays(rows)),
            )) = witness.scheduler.iter_mut().find(|(_, choice)| {
                matches!(
                    choice,
                    ProbabilisticSchedulerChoice::Deterministic(ReplayProductAction::FreeDelays(_))
                )
            })
            else {
                panic!("the witness has a FreeDelays scheduler entry");
            };
            rows[0].free.retain(|(identity, _)| identity != &c);
        },
        output_limits.value,
    );
    let refused = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(
        matches!(
            (refused.terminal().expect("terminal result").value()).native_value(),
            fsl_replay::TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::ReplayRefused(
                fsl_foundation::diagnostic::Code::InvalidRuntimeInput
            ))
        ),
        "omitting C from the witness row must be refused: {refused:#?}"
    );
}

/// FR-204-AC-12 (TC-642 step 8): over `Loop` the maximum's witness entry is
/// `B` delay 2, the end component's exit, and its path set reaches `b` with
/// probability `1 > 9/10`; the minimum's entry `B` delay 1 induces a chain
/// that never reaches `b`, so it has no path set. The entry's body admits.
#[trace("TC-642", "FR-204-AC-12")]
#[test]
fn loop_witness_reaches_b_through_the_exit() {
    let world = loop_world("2 ms: 1");
    let built = build(&world, "Reach");
    let start = built.initial[0].2;
    let target: Vec<bool> = built.labels.iter().map(|labels| labels[0]).collect();
    let limits = ExactProbLimits::default();
    let produce = |objective| {
        let solved = unbounded_or_stop(
            decide_reachability(&built, &target, objective, &limits, &item_exec(&limits)),
            "the labelled product is solved",
        );
        produce_witness(
            &built,
            &solved.policy,
            WitnessScope::Workload,
            start,
            &target,
            &ratio(9, 10),
            &limits,
            &item_exec(&limits),
        )
    };
    let witness = witness_or_stop(produce(UnboundedObjective::Max), "the exit reaches b")
        .expect("the exit reaches b");
    let exit = [row(&[("A", 2)], &[("B", 2)])];
    let [(entry_state, entry)] = witness.entries.as_slice() else {
        panic!("one entry: {:?}", witness.entries);
    };
    assert_eq!(*entry_state, start);
    assert_eq!(action_rows(&world, entry), exit);
    let sum = witness.paths.iter().fold(ratio(0, 1), |sum, path| {
        fixture_add(&sum, &path.probability)
    });
    assert_eq!(sum, ratio(1, 1));
    assert!(witness
        .paths
        .iter()
        .all(|path| path.steps.len() == 1 && action_rows(&world, &path.steps[0].action) == exit));
    assert!(
        produce(UnboundedObjective::Min)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .is_none(),
        "`B` delay 1 never reaches b"
    );

    let ProductAction::FreeDelays(rows) = entry else {
        unreachable!("asserted above");
    };
    let race = stated_race(&world, &built, &[("A", &[2])], &[("B", &[1, 2])]);
    let admitted = admit(
        &race,
        ReplayProductAction::FreeDelays(body_of(&world, rows)),
    )
    .expect("the exit admits");
    assert_eq!(admitted.as_slice(), rows.as_slice());
    assert_eq!(rows[0].given[0].1, 2, "the end-component exit uses A at 2");
    assert_eq!(
        rows[0].free[0].1,
        FreeDelay::Tick(2),
        "the end-component exit uses B at 2"
    );
}

/// FR-196-AC-14 (TC-631 step 12): each of the four `FreeDelays` actions over
/// `A` drawing 9 or 10 units and a free `B` in `[1, 2]` has the canonical
/// body listing the row given `["9"]` before `["10"]`, although `"10"`
/// precedes `"9"` as bytes, with `given` naming `A` and `free` `B` only. The
/// body in byte order, with a row missing or repeated, with `free` empty or
/// naming `A`, or with `B` delay 3 refuses.
#[trace("TC-631", "FR-196-AC-14")]
#[test]
fn free_delays_bodies_are_in_numeric_row_order_and_malformed_ones_refuse() {
    let world = model(
        &[("A", &["phase"]), ("B", &["phase", "late"])],
        &format!(
            "{}{}\
             time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 10 ms }}\n\
             delay M::Call::A ~ discrete {{ 10 ms: 1, 9 ms: 1 }};\n{}{}",
            operation("A", "self.phase = 0", "self.phase = 2"),
            operation(
                "B",
                "self.phase = 0 and self.x >= 1 ms and self.x <= 2 ms",
                "self.phase = 2 and self.late = true",
            ),
            workload("Both", &["A", "B"]),
            claim(
                "Rows",
                "under Both",
                ">= 0.5",
                "eventually[0 ms, 12 ms] holds(c.late)"
            ),
        ),
    );
    let built = build(&world, "Rows");
    let mut choices: Vec<FreeDelayRow> = Vec::new();
    for edge in built.outgoing(built.initial[0].2) {
        let ProductAction::FreeDelays(body) = &edge.choice else {
            panic!("a mixed race offers FreeDelays only");
        };
        if let [only] = body.as_slice() {
            if !choices.contains(only) {
                choices.push(copy_row(only));
            }
        }
    }
    let (nine, ten): (Vec<_>, Vec<_>) = choices.into_iter().partition(|row| row.given[0].1 == 9);
    let race = stated_race(&world, &built, &[("A", &[9, 10])], &[("B", &[1, 2])]);
    let (a, b) = (schedule(&world, &built, "A"), schedule(&world, &built, "B"));
    let text =
        |schedule: &Schedule| String::from_utf8(schedule.as_bytes().to_vec()).expect("UTF-8");
    let mut actions = 0;
    for first in &nine {
        for second in &ten {
            actions += 1;
            // Handed over in byte order; the body is in numeric order.
            let rows = [copy_row(second), copy_row(first)];
            let body =
                ReplayProductAction::free_delays(&world.system(), &rows).expect("the body encodes");
            let bytes = String::from_utf8(body.to_bytes().expect("writes")).expect("UTF-8");
            assert_eq!(
                bytes,
                format!(
                    r#"["free-delays",[[[[{a},"9"]],[[{b},"{}"]]],[[[{a},"10"]],[[{b},"{}"]]]]]"#,
                    tick(first.free[0].1),
                    tick(second.free[0].1),
                    a = text(&a),
                    b = text(&b),
                )
            );
            assert_eq!(
                admit(&race, body).expect("each action admits"),
                [copy_row(first), copy_row(second)]
            );
        }
    }
    assert_eq!(actions, 4);

    // `B` at delay 1 wins at 1 unit after either draw: the two rows reach one
    // post-state with one elapsed amount, one merged step of mass `1/2 + 1/2`.
    let b_first = |rows: &[FreeDelayRow]| {
        rows.iter()
            .find(|row| row.free[0].1 == FreeDelay::Tick(1))
            .map(copy_row)
            .expect("B at delay 1")
    };
    let both = ProductAction::FreeDelays(boxed(vec![b_first(&nine), b_first(&ten)]));
    let steps = witness_or_stop(
        action_steps(
            &built,
            built.initial[0].2,
            &both,
            &item_exec(&ExactProbLimits::default()),
        ),
        "an offered action",
    )
    .expect("an offered action");
    let [merged] = steps.as_slice() else {
        panic!("one merged step: {steps:?}");
    };
    assert_eq!(&*merged.probability, &ratio(1, 1));
    assert!(merged.draw.is_none());

    let body = body_of(&world, &[copy_row(&nine[0]), copy_row(&ten[0])]);
    let mut byte_order = body.clone();
    byte_order.reverse();
    refuses(&race, byte_order, ProductActionRefusal::RowOrder { row: 1 });
    refuses(
        &race,
        vec![body[0].clone()],
        ProductActionRefusal::RowsMissing,
    );
    refuses(
        &race,
        vec![body[0].clone(), body[0].clone()],
        ProductActionRefusal::RowRepeated { row: 1 },
    );
    let mut empty = body.clone();
    empty[0].free.clear();
    refuses(
        &race,
        empty,
        ProductActionRefusal::FreeIdentities { row: 0 },
    );
    let mut names_a = body.clone();
    names_a[1].free[0].0 = a.clone();
    refuses(
        &race,
        names_a,
        ProductActionRefusal::FreeIdentities { row: 1 },
    );
    let mut late = body;
    late[0].free[0].1 = FreeDelay::Tick(3);
    refuses(
        &race,
        late,
        ProductActionRefusal::FreeOutsideWindow { row: 0 },
    );
}

/// `Detour`'s maximum policy over the `Max` claim.
fn detour_maximum(world: &World) -> (ProbProduct, Vec<Option<usize>>) {
    let built = build(world, "Max");
    let FhResult::Exact { policy, .. } = fh_or_stop(
        decide_bounded_event(
            &built,
            &Bound::AtMost(ratio(7, 10)),
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        ),
        "the digital product is acyclic",
    ) else {
        panic!("exact values");
    };
    (built, policy)
}

fn detour_max_claim() -> World {
    detour(&claim(
        "Max",
        "under All",
        "<= 0.7",
        "eventually[0 ms, 2 ms] holds(c.late)",
    ))
}

/// "Evidence" (TC-642): the witness scheduler has an entry at every
/// digital evidence and continuation state, not only at the states the
/// emitted paths leave. Under the workload `All` `Detour`'s maximum scheduler
/// also names a continuation state beside the paths.
#[trace("TC-642")]
#[test]
fn witness_entries_cover_continuation_states_beside_the_paths() {
    use std::collections::{BTreeSet, VecDeque};

    let world = detour_max_claim();
    let (built, policy) = detour_maximum(&world);
    let start = built.initial[0].2;
    let witness = witness_or_stop(
        produce_witness(
            &built,
            &policy,
            WitnessScope::Workload,
            start,
            &accepted(&built),
            &ratio(7, 10),
            &ExactProbLimits::default(),
            &item_exec(&ExactProbLimits::default()),
        ),
        "the policy induces a chain",
    )
    .expect("two paths pass the bound");
    let mut left: Vec<ProbStateId> = Vec::new();
    for path in &witness.paths {
        let sources = std::iter::once(start).chain(path.steps.iter().map(|step| step.to));
        left.extend(sources.take(path.steps.len()));
    }
    let entered: Vec<ProbStateId> = witness.entries.iter().map(|(state, _)| *state).collect();
    let accepting = accepted(&built);
    let mut expected = BTreeSet::new();
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::from([start]);
    while let Some(state) = queue.pop_front() {
        if accepting[state.index()] || built.outgoing(state).is_empty() || !visited.insert(state) {
            continue;
        }
        let Some(first) = built.outgoing(state).first() else {
            continue;
        };
        let action = if matches!(first.choice, ProductAction::FreeDelays(_)) {
            item_or_stop(
                free_delays_choice(
                    &built,
                    state,
                    &policy,
                    &item_exec(&ExactProbLimits::default()),
                ),
                "the policy selects each row",
            )
            .expect("the policy selects each row")
        } else {
            first.choice.clone()
        };
        if matches!(
            &action,
            ProductAction::UnitDelay
                | ProductAction::EnterIdleDelay
                | ProductAction::IdleDelay
                | ProductAction::IdleObserve
                | ProductAction::WorkloadResolve { .. }
                | ProductAction::FreeDelays(_)
        ) {
            expected.insert(state);
        }
        for step in witness_or_stop(
            action_steps(
                &built,
                state,
                &action,
                &item_exec(&ExactProbLimits::default()),
            ),
            "the action is enabled",
        )
        .expect("the action is enabled")
        {
            queue.push_back(step.to);
        }
    }
    assert_eq!(entered.iter().copied().collect::<BTreeSet<_>>(), expected);
    assert!(
        entered.iter().any(|state| !left.contains(state)),
        "a continuation state without an emitted path has an entry: {entered:?}"
    );
    assert!(entered.windows(2).all(|pair| pair[0] < pair[1]));
}

/// A randomized policy over `Detour`'s product: `first` and `second` are the
/// choices of the race state's two rows, and every other node takes choice 0.
fn randomized_policy(
    built: &ProbProduct,
    first: SchedulerChoice,
    second: SchedulerChoice,
) -> Vec<Option<SchedulerChoice>> {
    let mut policy: Vec<Option<SchedulerChoice>> =
        vec![Some(SchedulerChoice::Deterministic(ActionChoice(0))); built.states.len()];
    policy.push(Some(first));
    policy.push(Some(second));
    policy
}

fn weights(list: &[(usize, Rational)]) -> SchedulerChoice {
    SchedulerChoice::Randomized(
        list.iter()
            .map(|(index, mass)| (ActionChoice(*index), number(mass.fixture_copy())))
            .collect(),
    )
}

fn entries_of(
    built: &ProbProduct,
    policy: &[Option<SchedulerChoice>],
    limits: &ExactProbLimits,
) -> Result<Vec<(ProbStateId, EntryChoice)>, WitnessError> {
    witness_scheduler(
        built,
        policy,
        WitnessScope::Workload,
        built.initial[0].2,
        &accepted(built),
        limits,
        &item_exec(limits),
    )
}

/// The entry at the race state, which is the first.
fn race_entry(entries: &[(ProbStateId, EntryChoice)]) -> Vec<(&ProductAction, Rational)> {
    let Some((_, EntryChoice::Randomized(alternatives))) = entries.first() else {
        panic!("a randomized entry at the race state: {entries:?}");
    };
    alternatives
        .iter()
        .map(|(action, mass)| (action, mass.fixture_copy()))
        .collect()
}

/// FR-202 (TC-642): the policy randomizes row `[1]` between `B`
/// delay 1 and 2 with `1/2` each and takes `B` delay 1 on row `[3]`; the
/// witness scheduler's entry at the race state is the exact randomization
/// over the two whole actions, and the continuation state has its own entry.
#[trace("TC-642")]
#[test]
fn randomized_rows_give_an_exact_randomized_entry() {
    let world = detour_max_claim();
    let (built, _) = detour_maximum(&world);
    let start = built.initial[0].2;
    let half = ratio(1, 2);
    let policy = randomized_policy(
        &built,
        weights(&[(0, half.fixture_copy()), (1, half.fixture_copy())]),
        SchedulerChoice::Deterministic(ActionChoice(0)),
    );
    let entries = entries_of(&built, &policy, &ExactProbLimits::default())
        .expect("the policy gives an entry at each reached state");
    let [(state, EntryChoice::Randomized(_)), (continuation, EntryChoice::Action(delay))] =
        entries.as_slice()
    else {
        panic!("a randomized entry at the race state, then a continuation: {entries:?}");
    };
    assert!(*continuation > *state);
    assert!(matches!(delay, ProductAction::UnitDelay));
    assert_eq!(*state, start);
    let alternatives = race_entry(&entries);
    let [(first, p), (second, q)] = alternatives.as_slice() else {
        panic!("two whole actions: {alternatives:?}");
    };
    assert_eq!((p, q), (&half, &half));
    assert_eq!(
        action_rows(&world, first),
        [row(&[("A", 1)], &[("B", 1)]), row(&[("A", 3)], &[("B", 1)])]
    );
    assert_eq!(
        action_rows(&world, second),
        [row(&[("A", 1)], &[("B", 2)]), row(&[("A", 3)], &[("B", 1)])]
    );
}

/// FR-202 (TC-642): with two randomized rows the entry is the product
/// measure, `1/2 * 1/4`, `1/2 * 3/4`, ...: a sum of the row masses, or a
/// dropped row, changes a value; alternatives are in row-major canonical
/// order.
#[trace("TC-642")]
#[test]
fn two_randomized_rows_give_the_product_measure() {
    let world = detour_max_claim();
    let (built, _) = detour_maximum(&world);
    let policy = randomized_policy(
        &built,
        weights(&[(0, ratio(1, 2)), (1, ratio(1, 2))]),
        weights(&[(0, ratio(1, 4)), (2, ratio(3, 4))]),
    );
    let entries = entries_of(&built, &policy, &ExactProbLimits::default())
        .expect("two randomized rows give an entry");
    let alternatives = race_entry(&entries);
    let masses: Vec<Rational> = alternatives
        .iter()
        .map(|(_, mass)| mass.fixture_copy())
        .collect();
    assert_eq!(masses, [ratio(1, 8), ratio(3, 8), ratio(1, 8), ratio(3, 8)]);
    let rows: Vec<Vec<Named>> = alternatives
        .iter()
        .map(|(action, _)| action_rows(&world, action))
        .collect();
    assert_eq!(
        rows[1],
        [row(&[("A", 1)], &[("B", 1)]), row(&[("A", 3)], &[("B", 3)])]
    );
    assert_eq!(
        rows[2],
        [row(&[("A", 1)], &[("B", 2)]), row(&[("A", 3)], &[("B", 1)])]
    );
}

/// FR-202 (TC-642): alternatives are in canonical choice order, not
/// the policy's order.
#[trace("TC-642")]
#[test]
fn alternatives_are_in_canonical_choice_order() {
    let world = detour_max_claim();
    let (built, _) = detour_maximum(&world);
    let half = ratio(1, 2);
    let policy = randomized_policy(
        &built,
        weights(&[(1, half.fixture_copy()), (0, half.fixture_copy())]),
        SchedulerChoice::Deterministic(ActionChoice(0)),
    );
    let entries = entries_of(&built, &policy, &ExactProbLimits::default())
        .expect("a reordered distribution is the same entry");
    let alternatives = race_entry(&entries);
    let delays: Vec<Vec<Named>> = alternatives
        .iter()
        .map(|(action, _)| action_rows(&world, action))
        .collect();
    assert_eq!(delays[0][0], row(&[("A", 1)], &[("B", 1)]));
    assert_eq!(delays[1][0], row(&[("A", 1)], &[("B", 2)]));
}

/// FR-202 (TC-642): zero or negative mass, a repeated choice, a total
/// other than 1 (below or above) and a choice the row lacks give no entry.
#[trace("TC-642")]
#[test]
fn malformed_distributions_give_no_entry() {
    let world = detour_max_claim();
    let (built, _) = detour_maximum(&world);
    let start = built.initial[0].2;
    let half = ratio(1, 2);
    let det = SchedulerChoice::Deterministic(ActionChoice(0));
    let malformed = [
        weights(&[(0, ratio(1, 1)), (1, ratio(-1, 2))]),
        weights(&[(0, ratio(1, 1)), (1, ratio(0, 1))]),
        weights(&[(0, half.fixture_copy()), (0, half.fixture_copy())]),
        weights(&[(0, ratio(1, 3))]),
        weights(&[(0, half.fixture_copy()), (9, half.fixture_copy())]),
        weights(&[(0, half.fixture_copy()), (1, ratio(3, 4))]),
    ];
    for bad in malformed {
        for in_first_row in [true, false] {
            let policy = if in_first_row {
                randomized_policy(&built, bad.clone(), det.clone())
            } else {
                randomized_policy(&built, det.clone(), bad.clone())
            };
            assert!(
                matches!(
                    entries_of(&built, &policy, &ExactProbLimits::default()),
                    Err(WitnessError::NoChoice { state }) if state == start.index()
                ),
                "{bad:?} refuses"
            );
        }
    }
}

/// FR-202 (TC-642): alternatives respect the transition limit, while
/// an independent safe bound refuses large whole-action materializations.
#[trace("TC-642")]
#[test]
fn randomized_entries_respect_alternative_and_expansion_bounds() {
    let world = detour_max_claim();
    let (built, _) = detour_maximum(&world);
    let start = built.initial[0].2;
    let policy = randomized_policy(
        &built,
        weights(&[(0, ratio(1, 2)), (1, ratio(1, 2))]),
        weights(&[(0, ratio(1, 2)), (1, ratio(1, 2))]),
    );
    let capped = |max: usize| {
        let mut limits = ExactProbLimits::default();
        limits.model.limits.max_transitions = max;
        limits
    };
    assert!(matches!(
        entries_of(&built, &policy, &capped(3)),
        Err(WitnessError::TooManyAlternatives { state }) if state == start.index()
    ));
    assert_eq!(
        race_entry(&entries_of(&built, &policy, &capped(4)).expect("four alternatives fit")).len(),
        4
    );

    let mut large = built.clone();
    let originals: Vec<_> = large
        .outgoing(start)
        .iter()
        .filter_map(|edge| match &edge.choice {
            ProductAction::FreeDelays(rows) => {
                rows.first().map(|row| (edge.clone(), copy_row(row)))
            }
            _ => None,
        })
        .collect();
    let first_given = copy_row(&originals[0].1).given;
    let mut base_choices: Vec<(fsl_analyze::exact_probabilistic::ProbEdge, FreeDelayRow)> =
        Vec::new();
    for candidate in originals
        .into_iter()
        .filter(|(_, row)| row.given == first_given)
    {
        if !base_choices
            .iter()
            .any(|existing| existing.1.eq(&candidate.1))
        {
            base_choices.push(candidate);
            if base_choices.len() == 2 {
                break;
            }
        }
    }
    assert_eq!(base_choices.len(), 2, "the source row has two choices");

    let mut expanded_edges = Vec::with_capacity(23 * 2);
    for row_index in 0..23 {
        for (template, source_row) in &base_choices {
            let mut row = copy_row(source_row);
            row.given[0].1 = 100 + row_index as u64;
            let mut edge = template.clone();
            edge.choice = ProductAction::FreeDelays(boxed(vec![row]));
            expanded_edges.push(edge);
        }
    }
    let range = large.edges.partition_point(|edge| edge.from < start)
        ..large.edges.partition_point(|edge| edge.from <= start);
    large.edges.splice(range, expanded_edges);
    let mut large_policy =
        vec![Some(SchedulerChoice::Deterministic(ActionChoice(0))); large.states.len() + 23];
    for row in 0..23 {
        large_policy[large.states.len() + row] =
            Some(weights(&[(0, ratio(1, 2)), (1, ratio(1, 2))]));
    }
    assert!(
        item_or_stop(
            free_delays_choice(
                &large,
                start,
                &vec![Some(0); large_policy.len()],
                &item_exec(&ExactProbLimits::default())
            ),
            "synthetic first free-delay rows"
        )
        .is_some(),
        "synthetic rows are well formed"
    );
    assert!(
        item_or_stop(
            free_delays_choice(
                &large,
                start,
                &vec![Some(1); large_policy.len()],
                &item_exec(&ExactProbLimits::default())
            ),
            "synthetic second free-delay rows"
        )
        .is_some(),
        "each synthetic row has its second choice"
    );
    let mut generous = ExactProbLimits::default();
    generous.model.limits.max_transitions = 100_000_000;
    let result = entries_of(&large, &large_policy, &generous);
    assert!(
        matches!(
            &result,
            Err(WitnessError::TooManyAlternatives { state }) if *state == start.index()
        ),
        "23 two-choice rows should be refused, got {result:?}"
    );
}
