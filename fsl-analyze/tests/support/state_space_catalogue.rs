// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "the catalogue support is shared by split integration test binaries"
)]
//! Shared finite model catalogue for the independent-state and model-checker
//! oracle tests. The relation below is a plain Rust reference; the FSL
//! transition contract is generated separately from `Rule` declarations.

use crate::graph_world::{Field, Model, Operation};

pub(crate) const FIELD_NAMES: [&str; 10] =
    ["f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9"];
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

#[derive(Clone, Debug)]
pub(crate) struct Rule {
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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Family {
    CounterGrid,
    WrappingCounter,
    TokenRing,
    Buffer,
    Peterson,
    FlagMutex,
    TestAndSet,
    NoLock,
    TwoPhaseCommit,
    Dining,
}

#[derive(Clone, Debug)]
enum Relation {
    Counter {
        max: i64,
        fields: usize,
        wraps: bool,
    },
    Ring {
        size: i64,
    },
    Buffer {
        capacity: i64,
    },
    Peterson,
    FlagMutex,
    TestAndSet {
        processes: usize,
    },
    NoLock,
    TwoPhaseCommit {
        managers: usize,
    },
    Dining {
        philosophers: usize,
        ordered: bool,
    },
}

/// One model in QSL-2069's catalogue, including its independent transition
/// relation and the separate authored pre/post rules used by the FSL engine.
#[derive(Clone, Debug)]
pub(crate) struct Case {
    pub(crate) name: String,
    pub(crate) family: Family,
    pub(crate) initial: Vec<i64>,
    bounds: Vec<i64>,
    relation: Relation,
    rules: Vec<Rule>,
    closed_form: Option<(usize, usize)>,
}

impl Case {
    pub(crate) fn catalogue() -> Vec<Self> {
        let mut cases = Vec::new();
        for (fields, max) in [(1, 5), (2, 3), (3, 2), (4, 2), (3, 3)] {
            let states = usize::try_from(max + 1).expect("small").pow(fields as u32);
            let edges = fields
                * usize::try_from(max).expect("small")
                * usize::try_from(max + 1)
                    .expect("small")
                    .pow((fields - 1) as u32);
            cases.push(Self::counter(
                format!("counter grid n={fields},m={max}"),
                Family::CounterGrid,
                fields,
                max,
                false,
                Some((states, edges)),
            ));
        }
        for (fields, modulus) in [(1, 4), (2, 3), (3, 3)] {
            let states = usize::try_from(modulus).expect("small").pow(fields as u32);
            cases.push(Self::counter(
                format!("wrapping counter n={fields},m={modulus}"),
                Family::WrappingCounter,
                fields,
                modulus - 1,
                true,
                Some((states, fields * states)),
            ));
        }
        for size in 2_i64..=5 {
            cases.push(Self {
                name: format!("token ring n={size}"),
                family: Family::TokenRing,
                initial: vec![0],
                bounds: vec![size - 1],
                relation: Relation::Ring { size },
                rules: counter_rules(1, size - 1, true),
                closed_form: Some((size as usize, size as usize)),
            });
        }
        for capacity in 1_i64..=3 {
            cases.push(Self {
                name: format!("bounded buffer c={capacity}"),
                family: Family::Buffer,
                initial: vec![0],
                bounds: vec![capacity],
                relation: Relation::Buffer { capacity },
                rules: buffer_rules(capacity),
                closed_form: Some(((capacity + 1) as usize, (2 * capacity) as usize)),
            });
        }
        cases.extend([
            Self::bounded(
                "Peterson mutex".to_owned(),
                Family::Peterson,
                vec![0; 5],
                vec![1; 5],
                Relation::Peterson,
                peterson_rules(),
            ),
            Self::bounded(
                "flag-only mutex".to_owned(),
                Family::FlagMutex,
                vec![0; 4],
                vec![1; 4],
                Relation::FlagMutex,
                flag_mutex_rules(),
            ),
        ]);
        for processes in [2, 3] {
            cases.push(Self::bounded(
                format!("test-and-set mutex n={processes}"),
                Family::TestAndSet,
                vec![0; processes + 1],
                vec![1; processes + 1],
                Relation::TestAndSet { processes },
                tas_rules(processes),
            ));
        }
        cases.push(Self::bounded(
            "no-lock mutex".to_owned(),
            Family::NoLock,
            vec![0; 2],
            vec![1; 2],
            Relation::NoLock,
            no_lock_rules(),
        ));
        for managers in 2..=4 {
            cases.push(Self::bounded(
                format!("two-phase commit n={managers}"),
                Family::TwoPhaseCommit,
                vec![0; managers + 1],
                vec![4; managers + 1],
                Relation::TwoPhaseCommit { managers },
                two_phase_commit_rules(managers),
            ));
        }
        for philosophers in 2..=5 {
            for ordered in [false, true] {
                cases.push(Self::bounded(
                    format!("dining n={philosophers},ordered={ordered}"),
                    Family::Dining,
                    vec![0; philosophers * 2],
                    std::iter::repeat_n(2, philosophers)
                        .chain(std::iter::repeat_n(1, philosophers))
                        .collect(),
                    Relation::Dining {
                        philosophers,
                        ordered,
                    },
                    dining_rules(philosophers, ordered),
                ));
            }
        }
        cases
    }

    fn counter(
        name: String,
        family: Family,
        fields: usize,
        max: i64,
        wraps: bool,
        closed_form: Option<(usize, usize)>,
    ) -> Self {
        Self {
            name,
            family,
            initial: vec![0; fields],
            bounds: vec![max; fields],
            relation: Relation::Counter { max, fields, wraps },
            rules: counter_rules(fields, max, wraps),
            closed_form,
        }
    }

    fn bounded(
        name: String,
        family: Family,
        initial: Vec<i64>,
        bounds: Vec<i64>,
        relation: Relation,
        rules: Vec<Rule>,
    ) -> Self {
        Self {
            name,
            family,
            initial,
            bounds,
            relation,
            rules,
            closed_form: None,
        }
    }

    pub(crate) fn closed_form(&self) -> Option<(usize, usize)> {
        self.closed_form
    }

    pub(crate) fn successors(&self, state: &[i64]) -> Vec<Vec<i64>> {
        match self.relation {
            Relation::Counter { max, fields, wraps } => state
                .iter()
                .take(fields)
                .enumerate()
                .filter(|(_, value)| wraps || **value < max)
                .map(|(index, value)| {
                    let mut next = state.to_vec();
                    next[index] = if wraps {
                        (*value + 1) % (max + 1)
                    } else {
                        *value + 1
                    };
                    next
                })
                .collect(),
            Relation::Ring { size } => vec![vec![(state[0] + 1) % size]],
            Relation::Buffer { capacity } => {
                let mut next = Vec::new();
                if state[0] < capacity {
                    next.push(vec![state[0] + 1]);
                }
                if state[0] > 0 {
                    next.push(vec![state[0] - 1]);
                }
                next
            }
            Relation::Peterson => {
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
            }
            Relation::FlagMutex => {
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
            }
            Relation::TestAndSet { processes } => {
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
            }
            Relation::NoLock => (0..2)
                .map(|process| {
                    let mut next = state.to_vec();
                    next[process] = 1 - next[process];
                    next
                })
                .collect(),
            Relation::TwoPhaseCommit { managers } => {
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
            }
            Relation::Dining {
                philosophers,
                ordered,
            } => {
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
            }
        }
    }

    pub(crate) fn rules(&self) -> &[Rule] {
        &self.rules
    }

    /// Build the authored FSL world for this catalogue case. The model
    /// contract is generated from its independent Rule list, while
    /// [`Self::successors`] remains a separate reference relation.
    pub(crate) fn world(&self) -> crate::graph_world::World {
        self.world_with("")
    }

    pub(crate) fn world_with(&self, extra_body: &str) -> crate::graph_world::World {
        self.build_world(&self.body(), extra_body)
    }

    /// Build the authored FSL world without the catalogue's `terminal any`
    /// declaration. This keeps deadlock classification independent of the
    /// count fixture's terminal policy.
    pub(crate) fn world_without_terminal(&self, extra_body: &str) -> crate::graph_world::World {
        self.build_world(&self.body_without_terminal(), extra_body)
    }

    fn build_world(&self, base_body: &str, extra_body: &str) -> crate::graph_world::World {
        use crate::graph_world::{Object, World};

        let field_values: Vec<(&str, i64)> = FIELD_NAMES
            .iter()
            .take(self.initial.len())
            .zip(self.initial.iter())
            .map(|(field, value)| (*field, *value))
            .collect();
        let objects: [Object<'_>; 1] = [("x", field_values.as_slice())];
        let body = format!("{base_body}{extra_body}");
        World::with_profiles(
            self.model(),
            "profile t = \"filament.temporal.infinite-trace/v1\";\n",
            &body,
            &[&objects],
        )
    }

    pub(crate) fn model(&self) -> Model {
        let fields = self
            .bounds
            .iter()
            .enumerate()
            .map(|(index, high)| Field {
                name: FIELD_NAMES[index],
                range: Some((0, *high)),
                boolean: false,
            })
            .collect();
        Model {
            package: "test/state-space-oracle",
            alias: "M",
            object: "Cell",
            population: "Cells",
            symmetric: false,
            fields,
            operations: vec![Operation {
                name: "step",
                modifies: MODIFIES[self.initial.len() - 1],
            }],
        }
    }

    pub(crate) fn body(&self) -> String {
        format!(
            "{}terminal Halt using v on M any;\n",
            self.body_without_terminal()
        )
    }

    pub(crate) fn body_without_terminal(&self) -> String {
        let precondition = self
            .rules
            .iter()
            .map(|rule| format!("({})", rule.guard))
            .collect::<Vec<_>>()
            .join(" or ");
        let postcondition = self
            .rules
            .iter()
            .map(|rule| {
                let assignments: Vec<_> = (0..self.initial.len())
                    .map(|index| {
                        let expression = rule
                            .updates
                            .iter()
                            .find(|(field, _)| *field == index)
                            .map(|(_, expression)| expression.as_str());
                        match expression {
                            // Express the small finite arithmetic relations as
                            // bounded predecessor/result pairs. This keeps the
                            // checked postcondition well typed and avoids
                            // widening a finite field to unbounded Integer.
                            Some(expression) => {
                                finite_arithmetic_relation(index, expression, self.bounds[index])
                                    .unwrap_or_else(|| format!("self.f{index} = {expression}"))
                            }
                            None => format!("self.f{index} = pre(self.f{index})"),
                        }
                    })
                    .collect();
                format!("({} and {})", rule.old_guard, assignments.join(" and "))
            })
            .collect::<Vec<_>>()
            .join(" or ");
        format!(
            "pre CanStep using v on M::Cell::step {{ {precondition} }}\n\
             post Step using v on M::Cell::step {{ {postcondition} }}\n"
        )
    }

    pub(crate) fn without_initial_transition(&self) -> Self {
        let mut cloned = self.clone();
        let current_state = self
            .initial
            .iter()
            .enumerate()
            .map(|(field, value)| format!("self.f{field} = {value}"))
            .collect::<Vec<_>>()
            .join(" and ");
        let old_state = self
            .initial
            .iter()
            .enumerate()
            .map(|(field, value)| format!("pre(self.f{field}) = {value}"))
            .collect::<Vec<_>>()
            .join(" and ");
        if let Some(rule) = cloned.rules.first_mut() {
            rule.guard = format!("({}) and not ({current_state})", rule.guard);
            rule.old_guard = format!("({}) and not ({old_state})", rule.old_guard);
        }
        cloned
    }
}

fn finite_arithmetic_relation(index: usize, expression: &str, upper: i64) -> Option<String> {
    let previous = format!("pre(self.f{index})");
    let increment = format!("{previous} + 1");
    let decrement = format!("{previous} - 1");
    let operation = if expression == increment {
        Some((1_i64, None))
    } else if expression == decrement {
        Some((-1_i64, None))
    } else {
        let modular_prefix = format!("({increment}) mod ");
        expression
            .strip_prefix(&modular_prefix)
            .and_then(|modulus| modulus.parse::<i64>().ok())
            .map(|modulus| (1_i64, Some(modulus)))
    }?;
    let (delta, modulus) = operation;
    let alternatives = (0..=upper)
        .filter_map(|before| {
            let after = before.checked_add(delta)?;
            let after = modulus.map_or(after, |modulus| after.rem_euclid(modulus));
            (0 <= after && after <= upper)
                .then(|| format!("(pre(self.f{index}) = {before} and self.f{index} = {after})"))
        })
        .collect::<Vec<_>>();
    (!alternatives.is_empty()).then(|| alternatives.join(" or "))
}

fn counter_rules(fields: usize, max: i64, wraps: bool) -> Vec<Rule> {
    (0..fields)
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
        let stage = philosopher;
        let first_fork = philosophers + first;
        let second_fork = philosophers + second;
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
