// SPDX-License-Identifier: AGPL-3.0-or-later
//! The named probabilistic cases of FR-1051, each a small model with a value
//! derived by hand. The values and derivations were written before any
//! external tool was run on them; a change to one carries its corrected
//! derivation.
//!
//! Every model is one object `n` of type `Node` whose `at` field names where it
//! is. An operation that branches takes the next place as a random parameter
//! `dest`, so each drawn value has one post-state.

use serde_json::json;

use crate::prob_world::{Model, Operation};

const PACKAGE: &str = "test/oracle";

/// Which way a claim bounds its quantity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Side {
    /// `>= v`: the value, or the minimum over schedulers.
    AtLeast,
    /// `<= v`: the value, or the maximum over schedulers.
    AtMost,
}

/// One quantity of a case with its hand value.
pub(super) struct Quantity {
    /// The claim-name stem.
    pub(super) name: &'static str,
    /// The claim up to its bound, the bound's `{}`.
    template: &'static str,
    pub(super) side: Side,
    /// The hand value as `(numerator, denominator)`, `None` when infinite.
    pub(super) value: Option<(i64, i64)>,
}

/// One named case.
pub(super) struct Case {
    /// The golden file stem.
    pub(super) name: &'static str,
    /// The FR-1051 route of the "Named cases" table.
    pub(super) route: &'static str,
    /// The objective profile of an EN-5 certificate of the route.
    pub(super) profile: &'static str,
    /// Operation names, in the order the export reads them.
    pub(super) operations: &'static [&'static str],
    /// The states, actions and transitions of the model, counted by hand.
    pub(super) counts: (usize, usize, usize),
    /// The greatest value of `at`.
    places: i64,
    /// Whether the model counts its steps in `tries`.
    counts_tries: bool,
    body: &'static str,
    pub(super) quantities: Vec<Quantity>,
}

/// The bound 1/1000000, past which FR-1051-AC-27 requires a refutation.
const STEP: i64 = 1_000_000;

/// The value a claim `<= v` states for an infinite quantity.
const LARGE: (i64, i64) = (1000, 1);

fn rational((numerator, denominator): (i64, i64)) -> String {
    format!("rational({numerator}, {denominator})")
}

impl Quantity {
    /// The claim name that states the hand value itself.
    pub(super) fn at(&self) -> String {
        format!("{}At", self.name)
    }

    /// The claim name that states the bound 1/1000000 past the hand value.
    pub(super) fn past(&self) -> String {
        format!("{}Past", self.name)
    }

    fn claim(&self, name: &str, bound: (i64, i64)) -> String {
        let side = match self.side {
            Side::AtLeast => ">=",
            Side::AtMost => "<=",
        };
        let stated = self
            .template
            .replace("{}", &format!("{side} {}", rational(bound)));
        format!("probabilistic {name} {stated}\n")
    }

    /// The claims of this quantity: at the value and just past it, or for an
    /// infinite value the one upper claim [`LARGE`].
    fn claims(&self) -> String {
        match self.value {
            None => self.claim(&self.at(), LARGE),
            Some((numerator, denominator)) => {
                let shift = match self.side {
                    Side::AtLeast => denominator,
                    Side::AtMost => -denominator,
                };
                let past = (numerator * STEP + shift, denominator * STEP);
                self.claim(&self.at(), (numerator, denominator)) + &self.claim(&self.past(), past)
            }
        }
    }
}

impl Case {
    /// The fixture model with every claim of the case.
    pub(super) fn model(&self) -> Model {
        let at = format!("ix://{PACKAGE}/At");
        let tries = format!("ix://{PACKAGE}/Tries");
        let mut integers = vec![("At", 0, self.places)];
        let mut fields = vec![("at", at.clone())];
        let mut initial = json!({"at": {"integer": "0"}});
        let mut modifies = vec!["at"];
        if self.counts_tries {
            integers.push(("Tries", 0, 2));
            fields.push(("tries", tries));
            initial["tries"] = json!({"integer": "0"});
            modifies.push("tries");
        }
        let operations = self
            .operations
            .iter()
            .map(|name| Operation {
                name,
                parameters: if self.body.contains(&format!("random Node::{name}(dest)")) {
                    vec![("dest", at.clone())]
                } else {
                    Vec::new()
                },
                modifies: modifies.clone(),
                deletes: false,
            })
            .collect();
        let claims: String = self.quantities.iter().map(Quantity::claims).collect();
        Model {
            package: PACKAGE,
            object: "Node",
            population: "nodes",
            key: "n",
            integers,
            fields,
            operations,
            body: format!("{}{claims}", self.body),
            initial,
        }
    }

    /// The initial value of each field, by name.
    pub(super) fn start(&self) -> Vec<(&'static str, i64)> {
        if self.counts_tries {
            vec![("at", 0), ("tries", 0)]
        } else {
            vec![("at", 0)]
        }
    }
}

/// R-1. Two senders, one message, at most two sends.
///
/// Under `Even` each send picks `send_a` or `send_b` with 1/2 and loses with
/// 1/10 or 1/5, so one send is lost with `1/20 + 1/10 = 3/20`. Delivery within
/// the two steps of the window fails only when both are lost:
/// `1 - (3/20)^2 = 391/400`.
///
/// States `(at, tries)`: `(0,0)`, `(0,1)`, `(1,1)`, `(0,2)`, `(1,2)`. The two
/// with a send left have two successors each; the three others stay: 5 states,
/// 5 actions, 2 + 2 + 3 = 7 transitions.
fn step_bounded() -> Case {
    Case {
        name: "r01-step-bounded",
        route: "R-1",
        profile: "filament.probability-objective/reachability/v1",
        operations: &["send_a", "send_b"],
        counts: (5, 5, 7),
        places: 1,
        counts_tries: true,
        body: "pre ReadyA using v on M::Node::send_a { self.at = 0 and self.tries < 2 }\n\
               post SentA using v on M::Node::send_a { self.at = dest and self.tries = pre(self.tries) + 1 }\n\
               pre ReadyB using v on M::Node::send_b { self.at = 0 and self.tries < 2 }\n\
               post SentB using v on M::Node::send_b { self.at = dest and self.tries = pre(self.tries) + 1 }\n\
               random Node::send_a(dest) ~ { 0: 1, 1: 9 };\n\
               random Node::send_b(dest) ~ { 0: 1, 1: 4 };\n\
               workload Even on M { weight Node::send_a = 1; weight Node::send_b = 1; }\n",
        quantities: vec![Quantity {
            name: "Delivered",
            template: "using ev on M over (n: M::Node) under Even on origin { probability {} [ eventually[0,2] holds(n.at = 1) ] }",
            side: Side::AtLeast,
            value: Some((391, 400)),
        }],
    }
}

/// R-5. Two coins in a cycle.
///
/// From 0 the coin leads to 1 or to the winning place 2; from 1 back to 0 or to
/// the losing place 3. With `x_i` the chance of reaching 2 from `i`:
/// `x0 = 1/2 + x1/2` and `x1 = x0/2`, so `x0 = 1/2 + x0/4`, `x0 = 2/3`.
///
/// 4 states, 4 actions, 2 + 2 + 1 + 1 = 6 transitions.
fn cyclic_reachability() -> Case {
    Case {
        name: "r05-cyclic-chain",
        route: "R-5",
        profile: "filament.probability-objective/cyclic-dtmc-eventual/v1",
        operations: &["first", "second"],
        counts: (4, 4, 6),
        places: 3,
        counts_tries: false,
        body: "pre AtZero using v on M::Node::first { self.at = 0 }\n\
               post First using v on M::Node::first { self.at = dest }\n\
               pre AtOne using v on M::Node::second { self.at = 1 }\n\
               post Second using v on M::Node::second { self.at = dest }\n\
               random Node::first(dest) ~ { 1: 1, 2: 1 };\n\
               random Node::second(dest) ~ { 0: 1, 3: 1 };\n\
               workload Coins on M { weight Node::first = 1; weight Node::second = 1; }\n",
        quantities: vec![Quantity {
            name: "Win",
            template: "using inf on M over (n: M::Node) under Coins on origin { probability {} [ eventually holds(n.at = 2) ] }",
            side: Side::AtLeast,
            value: Some((2, 3)),
        }],
    }
}

/// R-6. At 0 the scheduler picks `safe` (stay 1/2, win 1/4, lose 1/4) or
/// `risky` (win 1/3, lose 2/3) at each visit.
///
/// Repeating `safe` leaves 0 with probability 1 and wins half of the time it
/// leaves: 1/2. Taking `risky` at once wins 1/3. Any other scheduler mixes
/// those two exits, so the minimum is 1/3 and the maximum 1/2. Repeating
/// `safe` never stays at 0 for ever with positive probability, so no scheduler
/// goes below 1/3.
///
/// States 0, 2 (win), 3 (lose): actions `safe`, `risky` and two stays, 4;
/// transitions 3 + 2 + 1 + 1 = 7.
fn decision_reachability() -> Case {
    let template = "using inf on M over (n: M::Node) under every scheduler on origin { probability {} [ eventually holds(n.at = 2) ] }";
    Case {
        name: "r06-decision-reach",
        route: "R-6",
        profile: "filament.probability-objective/cyclic-mdp-eventual/v1",
        operations: &["safe", "risky"],
        counts: (3, 4, 7),
        places: 3,
        counts_tries: false,
        body: "pre SafeAt using v on M::Node::safe { self.at = 0 }\n\
               post Safe using v on M::Node::safe { self.at = dest }\n\
               pre RiskyAt using v on M::Node::risky { self.at = 0 }\n\
               post Risky using v on M::Node::risky { self.at = dest }\n\
               random Node::safe(dest) ~ { 0: 2, 2: 1, 3: 1 };\n\
               random Node::risky(dest) ~ { 2: 1, 3: 2 };\n",
        quantities: vec![
            Quantity {
                name: "Least",
                template,
                side: Side::AtLeast,
                value: Some((1, 3)),
            },
            Quantity {
                name: "Most",
                template,
                side: Side::AtMost,
                value: Some((1, 2)),
            },
        ],
    }
}

/// R-4. Two retries in a row, `first` costing 2 and `second` costing 3.
///
/// `first` succeeds (to 1) with 2/3, else stays; `second` reaches 2 with 3/4,
/// else falls back to 0. With `x_i` the expected cost from `i` to 2:
/// `x0 = 2 + x0/3 + 2*x1/3` and `x1 = 3 + x0/4`. So
/// `2*x0/3 = 2 + 2*(3 + x0/4)/3 = 4 + x0/6`, `x0/2 = 4`, `x0 = 8`.
///
/// 3 states, 3 actions, 2 + 2 + 1 = 5 transitions.
fn chain_reward() -> Case {
    Case {
        name: "r04-chain-reward",
        route: "R-4",
        profile: "filament.probability-objective/dtmc-expected-reward/v1",
        operations: &["first", "second"],
        counts: (3, 3, 5),
        places: 2,
        counts_tries: false,
        body: "pre AtZero using v on M::Node::first { self.at = 0 }\n\
               post First using v on M::Node::first { self.at = dest }\n\
               pre AtOne using v on M::Node::second { self.at = 1 }\n\
               post Second using v on M::Node::second { self.at = dest }\n\
               random Node::first(dest) ~ { 0: 1, 1: 2 };\n\
               random Node::second(dest) ~ { 0: 1, 2: 3 };\n\
               reward cost on Node::first = 2;\n\
               reward cost on Node::second = 3;\n\
               workload Retry on M { weight Node::first = 1; weight Node::second = 1; }\n",
        quantities: vec![Quantity {
            name: "Cost",
            template: "using inf on M over (n: M::Node) under Retry on origin { expected accumulate cost until holds(n.at = 2) {} }",
            side: Side::AtMost,
            value: Some((8, 1)),
        }],
    }
}

const REWARD_TEMPLATE: &str = "using inf on M over (n: M::Node) under every scheduler on origin { expected accumulate cost until holds(n.at = 1) {} }";

macro_rules! decision_reward_body {
    ($idle_at:literal) => {
        concat!(
            "pre QuickAt using v on M::Node::quick { self.at = 0 }\n\
             post Quick using v on M::Node::quick { self.at = 1 }\n\
             pre SlowAt using v on M::Node::slow { self.at = 0 }\n\
             post Slow using v on M::Node::slow { self.at = dest }\n\
             pre IdleAt using v on M::Node::idle { self.at = ",
            $idle_at,
            " }\n\
             post Idle using v on M::Node::idle { self.at = pre(self.at) }\n\
             random Node::slow(dest) ~ { 0: 3, 1: 1 };\n\
             reward cost on Node::quick = 5;\n\
             reward cost on Node::slow = 1;\n\
             reward cost on Node::idle = 1;\n"
        )
    };
}

/// R-9, finite. `quick` reaches 1 for 5; `slow` costs 1 and reaches 1 with
/// 1/4, so it expects 4 steps, 4. `idle` is guarded by `at = 2`, which no run
/// reaches. Every scheduler mixes `quick` and `slow`: the minimum is 4, the
/// maximum 5.
///
/// States 0 and 1: actions `quick`, `slow` and one stay, 3; transitions
/// 1 + 2 + 1 = 4.
fn decision_reward_finite() -> Case {
    Case {
        name: "r09-decision-reward",
        route: "R-9",
        profile: "filament.probability-objective/cyclic-mdp-expected-reward/v1",
        operations: &["quick", "slow", "idle"],
        counts: (2, 3, 4),
        places: 2,
        counts_tries: false,
        body: decision_reward_body!("2"),
        quantities: vec![
            Quantity {
                name: "Cheapest",
                template: REWARD_TEMPLATE,
                side: Side::AtLeast,
                value: Some((4, 1)),
            },
            Quantity {
                name: "Dearest",
                template: REWARD_TEMPLATE,
                side: Side::AtMost,
                value: Some((5, 1)),
            },
        ],
    }
}

/// R-9, infinite: the sibling whose one change is `idle`'s guard, `at = 0`.
/// A scheduler that idles for ever never reaches 1, so the maximum is
/// infinite; the minimum stays 4, idling only adding cost.
///
/// One action more at 0: 2 states, 4 actions, 5 transitions.
fn decision_reward_infinite() -> Case {
    Case {
        name: "r09-decision-reward-infinite",
        counts: (2, 4, 5),
        body: decision_reward_body!("0"),
        quantities: vec![Quantity {
            name: "Dearest",
            template: REWARD_TEMPLATE,
            side: Side::AtMost,
            value: None,
        }],
        ..decision_reward_finite()
    }
}

/// R-15. A first draw picks one of two closed classes.
///
/// `choose` goes to 1 with 1/4 and to 3 with 3/4. In the class {1, 2}, 1 moves
/// to 2 and 2 moves to 1 or stays with 1/2 each: `p1 = p2/2` with
/// `p1 + p2 = 1` gives `p1 = 1/3`. The class {3, 4} alternates, so 3 holds
/// half of the time. The long-run fraction of `at = 1 or at = 3` is
/// `1/4 * 1/3 + 3/4 * 1/2 = 11/24`.
///
/// 5 states, 5 actions, 2 + 1 + 2 + 1 + 1 = 7 transitions.
fn two_classes() -> Case {
    Case {
        name: "r15-long-run",
        route: "R-15",
        profile: "filament.probability-objective/dtmc-long-run/v1",
        operations: &["choose", "up", "down", "left", "right"],
        counts: (5, 5, 7),
        places: 4,
        counts_tries: false,
        body: "pre AtStart using v on M::Node::choose { self.at = 0 }\n\
               post Chose using v on M::Node::choose { self.at = dest }\n\
               pre AtOne using v on M::Node::up { self.at = 1 }\n\
               post Up using v on M::Node::up { self.at = 2 }\n\
               pre AtTwo using v on M::Node::down { self.at = 2 }\n\
               post Down using v on M::Node::down { self.at = dest }\n\
               pre AtThree using v on M::Node::left { self.at = 3 }\n\
               post Left using v on M::Node::left { self.at = 4 }\n\
               pre AtFour using v on M::Node::right { self.at = 4 }\n\
               post Right using v on M::Node::right { self.at = 3 }\n\
               random Node::choose(dest) ~ { 1: 1, 3: 3 };\n\
               random Node::down(dest) ~ { 1: 1, 2: 1 };\n\
               workload Walk on M { weight Node::choose = 1; weight Node::up = 1; weight Node::down = 1; weight Node::left = 1; weight Node::right = 1; }\n",
        quantities: vec![Quantity {
            name: "Share",
            template: "using inf on M over (n: M::Node) under Walk on origin { long_run_fraction holds(n.at = 1 or n.at = 3) {} }",
            side: Side::AtLeast,
            value: Some((11, 24)),
        }],
    }
}

/// Every named probabilistic case.
pub(super) fn probabilistic() -> Vec<Case> {
    vec![
        step_bounded(),
        chain_reward(),
        cyclic_reachability(),
        decision_reachability(),
        decision_reward_finite(),
        decision_reward_infinite(),
        two_classes(),
    ]
}

impl Case {
    /// This case with `from` in its operation clauses written as `to`.
    pub(super) fn edited(mut self, from: &str, to: &'static str) -> Self {
        assert!(self.body.contains(from), "the case has no {from}");
        self.body = Box::leak(self.body.replace(from, to).into_boxed_str());
        self
    }

    /// This case with its first quantity's claim stated by `template`.
    pub(super) fn claimed(mut self, template: &'static str) -> Self {
        self.quantities[0].template = template;
        self
    }
}

/// The cases of the route-coverage group named `route`, for a test that wants
/// one of them.
pub(super) fn named(name: &str) -> Case {
    probabilistic()
        .into_iter()
        .find(|case| case.name == name)
        .unwrap_or_else(|| panic!("no case named {name}"))
}
