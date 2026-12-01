// SPDX-License-Identifier: AGPL-3.0-or-later
//! Differential count checks using a Rust-only explicit transition graph.

use filament_exact::Cancel;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_replay::{ModelCheckItem, ModelCheckLimits};
use fsl_route::reductions::Reductions;

use crate::counter::UNLIMITED;
use crate::graph_world::{Field, Model, Object, Operation, World};
use crate::state_space_oracle_support::{enumerate, Counts};

const FIELD_NAMES: [&str; 10] = ["f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9"];
const MODIFIES: [&[&str]; 10] = [
    &["f0"],
    &["f0", "f1"],
    &["f0", "f1", "f2"],
    &["f0", "f1", "f2", "f3"],
    &["f0", "f1", "f2", "f3", "f4"],
    &["f0", "f1", "f2", "f3", "f4", "f5"],
    &["f0", "f1", "f2", "f3", "f4", "f5", "f6"],
    &["f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7"],
    &["f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8"],
    &["f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9"],
];

#[derive(Clone)]
struct Rule {
    guard: String,
    old_guard: String,
    updates: Vec<(usize, String)>,
}

fn rule(guard: String, old_guard: String, updates: Vec<(usize, String)>) -> Rule {
    Rule {
        guard,
        old_guard,
        updates,
    }
}

fn check_graph<F>(initial: Vec<i64>, high: i64, successors: F, rules: &[Rule]) -> (Counts, Counts)
where
    F: FnMut(&[i64]) -> Vec<Vec<i64>>,
{
    let bounds = vec![high; initial.len()];
    check_graph_with_bounds(initial, bounds, successors, rules)
}

fn check_graph_with_bounds<F>(
    initial: Vec<i64>,
    bounds: Vec<i64>,
    mut successors: F,
    rules: &[Rule],
) -> (Counts, Counts)
where
    F: FnMut(&[i64]) -> Vec<Vec<i64>>,
{
    let oracle = enumerate(initial.clone(), |state| successors(state));
    let fields: Vec<Field> = bounds
        .iter()
        .enumerate()
        .map(|(index, high)| Field {
            name: FIELD_NAMES[index],
            range: Some((0, *high)),
        })
        .collect();
    let field_values: Vec<(&str, i64)> = FIELD_NAMES
        .iter()
        .take(initial.len())
        .zip(initial.iter())
        .map(|(field, value)| (*field, *value))
        .collect();
    let objects: [Object<'_>; 1] = [("x", field_values.as_slice())];
    let operations = vec![Operation {
        name: "step",
        modifies: MODIFIES[initial.len() - 1],
    }];
    let model = Model {
        package: "test/state-space-oracle",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields,
        operations,
    };

    let precondition = rules
        .iter()
        .map(|rule| format!("({})", rule.guard))
        .collect::<Vec<_>>()
        .join(" or ");
    let postcondition = rules
        .iter()
        .map(|rule| {
            let assignments: Vec<_> = (0..initial.len())
                .map(|index| {
                    let expression = rule
                        .updates
                        .iter()
                        .find(|(field, _)| *field == index)
                        .map(|(_, expression)| expression.as_str());
                    match expression {
                        Some(expression) => format!("self.f{index} = {expression}"),
                        None => format!("self.f{index} = pre(self.f{index})"),
                    }
                })
                .collect();
            format!("({} and {})", rule.old_guard, assignments.join(" and "))
        })
        .collect::<Vec<_>>()
        .join(" or ");
    let body = format!(
        "pre CanStep using v on M::Cell::step {{ {} }}\n\
         post Step using v on M::Cell::step {{ {} }}\n\
         terminal Halt using v on M any;\n",
        precondition, postcondition,
    );
    let world = World::new(model, &body, &[&objects]);
    let outcome = check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject: world.subject(&["x"], UNLIMITED),
            workers: 1,
            temporal_clock_selections: &[],
            item: ModelCheckItem::DeadlockFreedom,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &Cancel::new(),
    )
    .expect("the finite graph is checked");
    let stats = outcome.stats();
    (
        oracle,
        Counts {
            states: usize::try_from(stats.product_states).expect("small state count"),
            edges: usize::try_from(stats.product_edges).expect("small edge count"),
        },
    )
}

fn assert_counts(actual: (Counts, Counts), expected: Counts) {
    assert_matches(actual, expected, "closed form");
}

fn assert_matches(actual: (Counts, Counts), expected: Counts, family: &str) {
    assert_eq!(
        actual.0, expected,
        "independent BFS and closed form: {family}"
    );
    assert_eq!(actual.1, expected, "engine and closed form: {family}");
}

fn without_initial_transition(rules: &[Rule], rule_index: usize, initial: &[i64]) -> Vec<Rule> {
    let mut mutated = rules.to_vec();
    let current_state = initial
        .iter()
        .enumerate()
        .map(|(field, value)| format!("self.f{field} = {value}"))
        .collect::<Vec<_>>()
        .join(" and ");
    let old_state = initial
        .iter()
        .enumerate()
        .map(|(field, value)| format!("pre(self.f{field}) = {value}"))
        .collect::<Vec<_>>()
        .join(" and ");
    let selected = &mut mutated[rule_index];
    selected.guard = format!("({}) and not ({current_state})", selected.guard);
    selected.old_guard = format!("({}) and not ({old_state})", selected.old_guard);
    mutated
}

fn counter_rules(n: usize, max: i64, wraps: bool) -> Vec<Rule> {
    (0..n)
        .map(|field| {
            let condition = if wraps {
                "true".to_owned()
            } else {
                format!("self.f{field} < {max}")
            };
            let old_condition = if wraps {
                "true".to_owned()
            } else {
                format!("pre(self.f{field}) < {max}")
            };
            let increment = format!("pre(self.f{field}) + 1");
            let value = if wraps {
                format!("({increment}) mod {}", max + 1)
            } else {
                increment
            };
            rule(condition, old_condition, vec![(field, value)])
        })
        .collect()
}

fn buffer_rules(capacity: i64) -> Vec<Rule> {
    vec![
        rule(
            format!("self.f0 < {capacity}"),
            format!("pre(self.f0) < {capacity}"),
            vec![(0, "pre(self.f0) + 1".to_owned())],
        ),
        rule(
            "self.f0 > 0".to_owned(),
            "pre(self.f0) > 0".to_owned(),
            vec![(0, "pre(self.f0) - 1".to_owned())],
        ),
    ]
}

fn condition(field: usize, operator: &str, value: i64, old: bool) -> String {
    if old {
        format!("pre(self.f{field}) {operator} {value}")
    } else {
        format!("self.f{field} {operator} {value}")
    }
}

fn conjunction(conditions: impl IntoIterator<Item = String>) -> String {
    conditions
        .into_iter()
        .map(|condition| format!("({condition})"))
        .collect::<Vec<_>>()
        .join(" and ")
}

fn peterson_rules() -> Vec<Rule> {
    let mut rules = Vec::new();
    for process in 0..2 {
        let other = 1 - process;
        rules.push(rule(
            conjunction([
                condition(process, "=", 0, false),
                condition(3 + process, "=", 0, false),
            ]),
            conjunction([
                condition(process, "=", 0, true),
                condition(3 + process, "=", 0, true),
            ]),
            vec![(process, "1".to_owned()), (2, other.to_string())],
        ));
        rules.push(rule(
            format!(
                "{} and ({} or {}) and {}",
                condition(process, "=", 1, false),
                condition(other, "=", 0, false),
                condition(2, "=", process as i64, false),
                condition(3 + process, "=", 0, false),
            ),
            format!(
                "{} and ({} or {}) and {}",
                condition(process, "=", 1, true),
                condition(other, "=", 0, true),
                condition(2, "=", process as i64, true),
                condition(3 + process, "=", 0, true),
            ),
            vec![(3 + process, "1".to_owned())],
        ));
        rules.push(rule(
            condition(3 + process, "=", 1, false),
            condition(3 + process, "=", 1, true),
            vec![(3 + process, "0".to_owned()), (process, "0".to_owned())],
        ));
    }
    rules
}

fn flag_mutex_rules() -> Vec<Rule> {
    let mut rules = Vec::new();
    for process in 0..2 {
        let other = 1 - process;
        rules.push(rule(
            conjunction([
                condition(process, "=", 0, false),
                condition(2 + process, "=", 0, false),
            ]),
            conjunction([
                condition(process, "=", 0, true),
                condition(2 + process, "=", 0, true),
            ]),
            vec![(process, "1".to_owned())],
        ));
        rules.push(rule(
            conjunction([
                condition(process, "=", 1, false),
                condition(other, "=", 0, false),
                condition(2 + process, "=", 0, false),
            ]),
            conjunction([
                condition(process, "=", 1, true),
                condition(other, "=", 0, true),
                condition(2 + process, "=", 0, true),
            ]),
            vec![(2 + process, "1".to_owned())],
        ));
        rules.push(rule(
            condition(2 + process, "=", 1, false),
            condition(2 + process, "=", 1, true),
            vec![(2 + process, "0".to_owned()), (process, "0".to_owned())],
        ));
    }
    rules
}

fn tas_rules(processes: usize) -> Vec<Rule> {
    let mut rules = Vec::new();
    for process in 0..processes {
        rules.push(rule(
            conjunction([
                condition(0, "=", 0, false),
                condition(process + 1, "=", 0, false),
            ]),
            conjunction([
                condition(0, "=", 0, true),
                condition(process + 1, "=", 0, true),
            ]),
            vec![(0, "1".to_owned()), (process + 1, "1".to_owned())],
        ));
        rules.push(rule(
            condition(process + 1, "=", 1, false),
            condition(process + 1, "=", 1, true),
            vec![(0, "0".to_owned()), (process + 1, "0".to_owned())],
        ));
    }
    rules
}

fn no_lock_rules() -> Vec<Rule> {
    (0..2)
        .flat_map(|process| {
            [0, 1].map(move |value| {
                rule(
                    condition(process, "=", value, false),
                    condition(process, "=", value, true),
                    vec![(process, (1 - value).to_string())],
                )
            })
        })
        .collect()
}

fn two_phase_commit_rules(managers: usize) -> Vec<Rule> {
    let mut rules = Vec::new();
    for manager in 0..managers {
        let field = manager + 1;
        let guard = conjunction([condition(0, "=", 0, false), condition(field, "=", 0, false)]);
        let old_guard = conjunction([condition(0, "=", 0, true), condition(field, "=", 0, true)]);
        rules.push(rule(
            guard.clone(),
            old_guard.clone(),
            vec![(field, "1".to_owned())],
        ));
        rules.push(rule(guard, old_guard, vec![(field, "2".to_owned())]));
    }
    let all_prepared = (0..managers).map(|manager| condition(manager + 1, "=", 1, false));
    let all_prepared_old = (0..managers).map(|manager| condition(manager + 1, "=", 1, true));
    rules.push(rule(
        conjunction(std::iter::once(condition(0, "=", 0, false)).chain(all_prepared)),
        conjunction(std::iter::once(condition(0, "=", 0, true)).chain(all_prepared_old)),
        vec![(0, "1".to_owned())],
    ));
    let has_no_vote = (0..managers)
        .map(|manager| condition(manager + 1, "=", 2, false))
        .collect::<Vec<_>>()
        .join(" or ");
    let has_no_vote_old = (0..managers)
        .map(|manager| condition(manager + 1, "=", 2, true))
        .collect::<Vec<_>>()
        .join(" or ");
    rules.push(rule(
        format!("{} and ({has_no_vote})", condition(0, "=", 0, false)),
        format!("{} and ({has_no_vote_old})", condition(0, "=", 0, true)),
        vec![(0, "2".to_owned())],
    ));
    for manager in 0..managers {
        let field = manager + 1;
        rules.push(rule(
            conjunction([condition(0, "=", 1, false), condition(field, "=", 1, false)]),
            conjunction([condition(0, "=", 1, true), condition(field, "=", 1, true)]),
            vec![(field, "3".to_owned())],
        ));
        let learns_abort = format!(
            "{} and ({} or {})",
            condition(0, "=", 2, false),
            condition(field, "=", 1, false),
            condition(field, "=", 2, false),
        );
        let learns_abort_old = format!(
            "{} and ({} or {})",
            condition(0, "=", 2, true),
            condition(field, "=", 1, true),
            condition(field, "=", 2, true),
        );
        rules.push(rule(
            learns_abort,
            learns_abort_old,
            vec![(field, "4".to_owned())],
        ));
    }
    rules
}

fn dining_rules(philosophers: usize, ordered: bool) -> Vec<Rule> {
    let mut rules = Vec::new();
    for philosopher in 0..philosophers {
        let left = philosopher;
        let right = (philosopher + 1) % philosophers;
        let (first, second) = if ordered && left > right {
            (right, left)
        } else {
            (left, right)
        };
        let fork_base = philosophers;
        let stage = philosopher;
        let first_fork = fork_base + first;
        let second_fork = fork_base + second;
        rules.push(rule(
            conjunction([
                condition(stage, "=", 0, false),
                condition(first_fork, "=", 0, false),
            ]),
            conjunction([
                condition(stage, "=", 0, true),
                condition(first_fork, "=", 0, true),
            ]),
            vec![(stage, "1".to_owned()), (first_fork, "1".to_owned())],
        ));
        rules.push(rule(
            conjunction([
                condition(stage, "=", 1, false),
                condition(second_fork, "=", 0, false),
            ]),
            conjunction([
                condition(stage, "=", 1, true),
                condition(second_fork, "=", 0, true),
            ]),
            vec![(stage, "2".to_owned()), (second_fork, "1".to_owned())],
        ));
        rules.push(rule(
            condition(stage, "=", 2, false),
            condition(stage, "=", 2, true),
            vec![
                (stage, "0".to_owned()),
                (first_fork, "0".to_owned()),
                (second_fork, "0".to_owned()),
            ],
        ));
    }
    rules
}

#[test]
fn counter_grid_counts_match_closed_forms() {
    for (n, m) in [(1_usize, 5_i64), (2, 3), (3, 2), (4, 2), (3, 3)] {
        let high = m;
        let actual = check_graph(
            vec![0; n],
            high,
            move |state| {
                state
                    .iter()
                    .enumerate()
                    .filter(|(_, value)| **value < m)
                    .map(|(index, value)| {
                        let mut next = state.to_vec();
                        next[index] = *value + 1;
                        next
                    })
                    .collect()
            },
            &counter_rules(n, m, false),
        );
        let states = usize::try_from(m + 1).expect("small").pow(n as u32);
        let edges = n
            * usize::try_from(m).expect("small")
            * usize::try_from(m + 1).expect("small").pow((n - 1) as u32);
        assert_counts(actual, Counts { states, edges });
    }
}

#[test]
fn wrapping_counter_and_token_ring_counts_match_closed_forms() {
    for (n, modulus) in [(1_usize, 4_i64), (2, 3), (3, 3)] {
        let actual = check_graph(
            vec![0; n],
            modulus - 1,
            move |state| {
                state
                    .iter()
                    .enumerate()
                    .map(|(index, value)| {
                        let mut next = state.to_vec();
                        next[index] = (*value + 1) % modulus;
                        next
                    })
                    .collect()
            },
            &counter_rules(n, modulus - 1, true),
        );
        let states = usize::try_from(modulus).expect("small").pow(n as u32);
        assert_counts(
            actual,
            Counts {
                states,
                edges: n * states,
            },
        );
    }
    for size in 2_i64..=5 {
        let actual = check_graph(
            vec![0],
            size - 1,
            move |state| vec![vec![(state[0] + 1) % size]],
            &counter_rules(1, size - 1, true),
        );
        assert_counts(
            actual,
            Counts {
                states: size as usize,
                edges: size as usize,
            },
        );
    }
}

#[test]
fn bounded_buffer_counts_match_closed_forms() {
    for capacity in 1_i64..=3 {
        let actual = check_graph(
            vec![0],
            capacity,
            move |state| {
                let mut next = Vec::new();
                if state[0] < capacity {
                    next.push(vec![state[0] + 1]);
                }
                if state[0] > 0 {
                    next.push(vec![state[0] - 1]);
                }
                next
            },
            &buffer_rules(capacity),
        );
        assert_counts(
            actual,
            Counts {
                states: (capacity + 1) as usize,
                edges: (2 * capacity) as usize,
            },
        );
    }
}

#[test]
fn mutex_and_two_phase_commit_counts_match_the_enumerator() {
    let peterson = check_graph(
        vec![0; 5],
        1,
        |state| {
            let mut next = Vec::new();
            for process in 0..2 {
                let other = 1 - process;
                if state[process] == 0 && state[3 + process] == 0 {
                    let mut request = state.to_vec();
                    request[process] = 1;
                    request[2] = other as i64;
                    next.push(request);
                }
                if state[process] == 1
                    && (state[other] == 0 || state[2] == process as i64)
                    && state[3 + process] == 0
                {
                    let mut enter = state.to_vec();
                    enter[3 + process] = 1;
                    next.push(enter);
                }
                if state[3 + process] == 1 {
                    let mut leave = state.to_vec();
                    leave[3 + process] = 0;
                    leave[process] = 0;
                    next.push(leave);
                }
            }
            next
        },
        &peterson_rules(),
    );
    let flag_only = check_graph(
        vec![0; 4],
        1,
        |state| {
            let mut next = Vec::new();
            for process in 0..2 {
                let other = 1 - process;
                if state[process] == 0 && state[2 + process] == 0 {
                    let mut request = state.to_vec();
                    request[process] = 1;
                    next.push(request);
                }
                if state[process] == 1 && state[other] == 0 && state[2 + process] == 0 {
                    let mut enter = state.to_vec();
                    enter[2 + process] = 1;
                    next.push(enter);
                }
                if state[2 + process] == 1 {
                    let mut leave = state.to_vec();
                    leave[2 + process] = 0;
                    leave[process] = 0;
                    next.push(leave);
                }
            }
            next
        },
        &flag_mutex_rules(),
    );
    let tas_two = tas_mutex(2);
    let tas_three = tas_mutex(3);
    let no_lock = check_graph(
        vec![0; 2],
        1,
        |state| {
            let mut next = Vec::new();
            for process in 0..2 {
                if state[process] == 0 {
                    let mut enter = state.to_vec();
                    enter[process] = 1;
                    next.push(enter);
                } else {
                    let mut leave = state.to_vec();
                    leave[process] = 0;
                    next.push(leave);
                }
            }
            next
        },
        &no_lock_rules(),
    );

    for counts in [peterson, flag_only, tas_two, tas_three, no_lock] {
        assert_matches(counts, counts.0, "mutex");
    }

    for managers in 2_usize..=4 {
        let initial = vec![0; managers + 1];
        let counts = check_graph(
            initial,
            4,
            move |state| {
                let mut next = Vec::new();
                if state[0] == 0 {
                    for manager in 0..managers {
                        if state[manager + 1] == 0 {
                            let mut yes = state.to_vec();
                            yes[manager + 1] = 1;
                            next.push(yes);
                            let mut no = state.to_vec();
                            no[manager + 1] = 2;
                            next.push(no);
                        }
                    }
                    if state[1..].iter().all(|vote| *vote == 1) {
                        let mut commit = state.to_vec();
                        commit[0] = 1;
                        next.push(commit);
                    }
                    if state[1..].contains(&2) {
                        let mut abort = state.to_vec();
                        abort[0] = 2;
                        next.push(abort);
                    }
                } else {
                    let target = if state[0] == 1 { 3 } else { 4 };
                    for manager in 0..managers {
                        if state[manager + 1] == 1 || state[manager + 1] == 2 {
                            let mut decide = state.to_vec();
                            decide[manager + 1] = target;
                            next.push(decide);
                        }
                    }
                }
                next
            },
            &two_phase_commit_rules(managers),
        );
        assert_matches(counts, counts.0, &format!("2PC n={managers}"));
    }
}

fn tas_mutex(processes: usize) -> (Counts, Counts) {
    check_graph(
        vec![0; processes + 1],
        1,
        move |state| {
            let mut next = Vec::new();
            for process in 0..processes {
                if state[0] == 0 && state[process + 1] == 0 {
                    let mut acquire = state.to_vec();
                    acquire[0] = 1;
                    acquire[process + 1] = 1;
                    next.push(acquire);
                }
                if state[process + 1] == 1 {
                    let mut release = state.to_vec();
                    release[0] = 0;
                    release[process + 1] = 0;
                    next.push(release);
                }
            }
            next
        },
        &tas_rules(processes),
    )
}

#[test]
fn dining_philosophers_counts_match_the_enumerator() {
    for philosophers in 2_usize..=5 {
        for ordered in [false, true] {
            let initial = vec![0; philosophers * 2];
            let bounds = std::iter::repeat_n(2, philosophers)
                .chain(std::iter::repeat_n(1, philosophers))
                .collect();
            let counts = check_graph_with_bounds(
                initial,
                bounds,
                move |state| {
                    let mut next = Vec::new();
                    for philosopher in 0..philosophers {
                        let left = philosopher;
                        let right = (philosopher + 1) % philosophers;
                        let (first, second) = if ordered && left > right {
                            (right, left)
                        } else {
                            (left, right)
                        };
                        let stage = state[philosopher];
                        if stage == 0 && state[philosophers + first] == 0 {
                            let mut acquire = state.to_vec();
                            acquire[philosophers + first] = 1;
                            acquire[philosopher] = 1;
                            next.push(acquire);
                        }
                        if stage == 1 && state[philosophers + second] == 0 {
                            let mut eat = state.to_vec();
                            eat[philosophers + second] = 1;
                            eat[philosopher] = 2;
                            next.push(eat);
                        }
                        if stage == 2 {
                            let mut release = state.to_vec();
                            release[philosophers + first] = 0;
                            release[philosophers + second] = 0;
                            release[philosopher] = 0;
                            next.push(release);
                        }
                    }
                    next
                },
                &dining_rules(philosophers, ordered),
            );
            assert_matches(
                counts,
                counts.0,
                &format!("dining n={philosophers}, ordered={ordered}"),
            );
        }
    }
}

fn assert_mutation_detected(counts: (Counts, Counts), family: &str) {
    assert_ne!(counts.0, counts.1, "dropped initial edge in {family}");
    assert!(
        counts.1.edges < counts.0.edges,
        "the mutated FSL relation explores fewer edges for {family}"
    );
}

#[test]
fn dropped_edge_mutations_are_detected_for_every_family() {
    let initial = vec![0];
    let rules = counter_rules(1, 5, false);
    assert_mutation_detected(
        check_graph(
            initial.clone(),
            5,
            |state| {
                if state[0] < 5 {
                    vec![vec![state[0] + 1]]
                } else {
                    Vec::new()
                }
            },
            &without_initial_transition(&rules, 0, &initial),
        ),
        "counter grid",
    );

    let initial = vec![0];
    let rules = counter_rules(1, 1, true);
    assert_mutation_detected(
        check_graph(
            initial.clone(),
            1,
            |state| vec![vec![(state[0] + 1) % 2]],
            &without_initial_transition(&rules, 0, &initial),
        ),
        "wrapping counter and token ring",
    );

    let initial = vec![0];
    let rules = buffer_rules(1);
    assert_mutation_detected(
        check_graph(
            initial.clone(),
            1,
            |state| {
                let mut next = Vec::new();
                if state[0] < 1 {
                    next.push(vec![state[0] + 1]);
                }
                if state[0] > 0 {
                    next.push(vec![state[0] - 1]);
                }
                next
            },
            &without_initial_transition(&rules, 0, &initial),
        ),
        "bounded buffer",
    );

    let initial = vec![0; 2];
    let rules = no_lock_rules();
    assert_mutation_detected(
        check_graph(
            initial.clone(),
            1,
            |state| {
                (0..2)
                    .map(|process| {
                        let mut next = state.to_vec();
                        next[process] = 1 - next[process];
                        next
                    })
                    .collect()
            },
            &without_initial_transition(&rules, 0, &initial),
        ),
        "mutex",
    );

    let initial = vec![0; 3];
    let managers = 2;
    let rules = two_phase_commit_rules(managers);
    assert_mutation_detected(
        check_graph(
            initial.clone(),
            4,
            |state| {
                let mut next = Vec::new();
                if state[0] == 0 {
                    for manager in 0..managers {
                        if state[manager + 1] == 0 {
                            let mut yes = state.to_vec();
                            yes[manager + 1] = 1;
                            next.push(yes);
                            let mut no = state.to_vec();
                            no[manager + 1] = 2;
                            next.push(no);
                        }
                    }
                    if state[1..].iter().all(|vote| *vote == 1) {
                        let mut commit = state.to_vec();
                        commit[0] = 1;
                        next.push(commit);
                    }
                    if state[1..].contains(&2) {
                        let mut abort = state.to_vec();
                        abort[0] = 2;
                        next.push(abort);
                    }
                } else {
                    let target = if state[0] == 1 { 3 } else { 4 };
                    for manager in 0..managers {
                        if state[manager + 1] == 1 || state[manager + 1] == 2 {
                            let mut decide = state.to_vec();
                            decide[manager + 1] = target;
                            next.push(decide);
                        }
                    }
                }
                next
            },
            &without_initial_transition(&rules, 0, &initial),
        ),
        "2PC",
    );

    let philosophers = 2;
    let initial = vec![0; philosophers * 2];
    let rules = dining_rules(philosophers, false);
    assert_mutation_detected(
        check_graph_with_bounds(
            initial.clone(),
            vec![2, 2, 1, 1],
            |state| {
                let mut next = Vec::new();
                for philosopher in 0..philosophers {
                    let first = philosopher;
                    let second = (philosopher + 1) % philosophers;
                    if state[philosopher] == 0 && state[philosophers + first] == 0 {
                        let mut acquire = state.to_vec();
                        acquire[philosophers + first] = 1;
                        acquire[philosopher] = 1;
                        next.push(acquire);
                    }
                    if state[philosopher] == 1 && state[philosophers + second] == 0 {
                        let mut eat = state.to_vec();
                        eat[philosophers + second] = 1;
                        eat[philosopher] = 2;
                        next.push(eat);
                    }
                    if state[philosopher] == 2 {
                        let mut release = state.to_vec();
                        release[philosophers + first] = 0;
                        release[philosophers + second] = 0;
                        release[philosopher] = 0;
                        next.push(release);
                    }
                }
                next
            },
            &without_initial_transition(&rules, 0, &initial),
        ),
        "dining philosophers",
    );
}
