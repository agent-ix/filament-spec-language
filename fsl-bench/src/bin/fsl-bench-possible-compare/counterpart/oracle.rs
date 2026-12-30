// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::{HashSet, VecDeque};

use serde_json::Value;

use super::{Counterpart, Jugs, SEATS};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum State {
    Jugs([u8; 2]),
    Dining {
        stages: [u8; SEATS],
        forks: [u8; SEATS],
    },
}

pub(in super::super) struct Expectation {
    pub(in super::super) actions: Vec<String>,
    live_depths: HashSet<usize>,
}

impl Expectation {
    pub(in super::super) fn is_open(&self, horizon: usize) -> bool {
        self.live_depths.contains(&horizon)
    }
}

impl Counterpart {
    pub(in super::super) fn expectation(self) -> Result<Expectation, String> {
        let initial = self.initial();
        let mut queue = VecDeque::from([(initial, Vec::<String>::new())]);
        let mut seen = HashSet::from([initial]);
        let mut shortest = None;
        let mut live_depths = HashSet::new();
        while let Some((state, path)) = queue.pop_front() {
            if self.goal(state) && shortest.is_none() {
                shortest = Some(path.clone());
            }
            let mut successors = self.successors(state);
            if !successors.is_empty() {
                live_depths.insert(path.len());
            }
            // The native transition key orders these argument-free operations
            // on the one receiver by their qualified operation names.
            successors.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            for (action, state) in successors {
                if seen.insert(state) {
                    let mut path = path.clone();
                    path.push(action);
                    queue.push_back((state, path));
                }
            }
        }
        let actions = shortest.ok_or_else(|| format!("{} oracle found no goal", self.label()))?;
        Ok(Expectation {
            actions,
            live_depths,
        })
    }

    pub(in super::super) fn replay_itf(self, states: &[Value]) -> Result<(), String> {
        let mut current = self.initial();
        for (position, row) in states.iter().enumerate() {
            let observed = self.read_itf_state(row)?;
            if position == 0 {
                if observed != current {
                    return Err("Apalache trace begins at a different initial state".into());
                }
            } else if !self
                .successors(current)
                .iter()
                .any(|(_, next)| *next == observed)
            {
                return Err(format!(
                    "Apalache trace has an invalid action at step {position}"
                ));
            }
            current = observed;
            if self.goal(current) != (position + 1 == states.len()) {
                return Err(format!(
                    "Apalache trace has incorrect goal status at state {position}"
                ));
            }
        }
        Ok(())
    }

    fn read_itf_state(self, row: &Value) -> Result<State, String> {
        if let Some(Jugs {
            small,
            large,
            target,
        }) = self.jugs()
        {
            if integer(&row["SmallCapacity"]) != Some(small)
                || integer(&row["LargeCapacity"]) != Some(large)
                || integer(&row["Target"]) != Some(target)
            {
                return Err("Apalache trace has wrong jug capacities or target".into());
            }
            let small = integer(&row["small"]).ok_or("missing small jug value")?;
            let large = integer(&row["large"]).ok_or("missing large jug value")?;
            return Ok(State::Jugs([small, large]));
        }
        if integer(&row["N"]).map(usize::from) != Some(SEATS) {
            return Err("Apalache trace has wrong philosopher count".into());
        }
        Ok(State::Dining {
            stages: seat_map(&row["stages"])?,
            forks: seat_map(&row["forks"])?,
        })
    }

    fn initial(self) -> State {
        match self {
            Self::DieHard | Self::LargerJugs => State::Jugs([0, 0]),
            Self::DiningPhilosophers => State::Dining {
                stages: [0; SEATS],
                forks: [0; SEATS],
            },
        }
    }

    fn goal(self, state: State) -> bool {
        match state {
            State::Jugs([_, large]) => self.jugs().is_some_and(|jugs| jugs.target == large),
            State::Dining { stages, .. } => stages == [1; SEATS],
        }
    }

    fn successors(self, state: State) -> Vec<(String, State)> {
        match state {
            State::Jugs(amounts) => self
                .jugs()
                .map_or_else(Vec::new, |jugs| jug_steps(jugs, amounts)),
            State::Dining { stages, forks } => dining_steps(stages, forks),
        }
    }
}

fn jug_steps(jugs: Jugs, [small, large]: [u8; 2]) -> Vec<(String, State)> {
    let mut steps = Vec::new();
    let mut add = |action: &str, after: [u8; 2]| {
        if after != [small, large] {
            steps.push((action.to_owned(), State::Jugs(after)));
        }
    };
    add("fillSmall", [jugs.small, large]);
    add("fillLarge", [small, jugs.large]);
    add("emptySmall", [0, large]);
    add("emptyLarge", [small, 0]);
    let to_large = small.min(jugs.large - large);
    let to_small = large.min(jugs.small - small);
    add("pourSmall", [small - to_large, large + to_large]);
    add("pourLarge", [small + to_small, large - to_small]);
    steps
}

fn dining_steps(stages: [u8; SEATS], forks: [u8; SEATS]) -> Vec<(String, State)> {
    let mut steps = Vec::new();
    for (seat, &stage) in stages.iter().enumerate() {
        let right = (seat + 1) % SEATS;
        let mut next_stages = stages;
        let mut next_forks = forks;
        let action = match stage {
            0 if forks[seat] == 0 => {
                next_stages[seat] = 1;
                next_forks[seat] = 1;
                "takeLeft"
            }
            1 if forks[right] == 0 => {
                next_stages[seat] = 2;
                next_forks[right] = 1;
                "takeRight"
            }
            2 => {
                next_stages[seat] = 0;
                next_forks[seat] = 0;
                next_forks[right] = 0;
                "putBoth"
            }
            _ => continue,
        };
        steps.push((
            format!("{action}{seat}"),
            State::Dining {
                stages: next_stages,
                forks: next_forks,
            },
        ));
    }
    steps
}

fn integer(value: &Value) -> Option<u8> {
    value["#bigint"].as_str()?.parse().ok()
}

fn seat_map(value: &Value) -> Result<[u8; SEATS], String> {
    let entries = value["#map"].as_array().ok_or("ITF seating is not a map")?;
    if entries.len() != SEATS {
        return Err("incomplete ITF seat map".into());
    }
    let mut seats = [0; SEATS];
    let mut seen = [false; SEATS];
    for entry in entries {
        let [key, value] = entry
            .as_array()
            .map(Vec::as_slice)
            .ok_or("invalid ITF map entry")?
        else {
            return Err("invalid ITF map entry cardinality".into());
        };
        let seat = integer(key)
            .and_then(|key| key.checked_sub(1))
            .map(usize::from)
            .filter(|&key| key < SEATS)
            .ok_or("ITF seat is out of range")?;
        if std::mem::replace(&mut seen[seat], true) {
            return Err("duplicate ITF seat".into());
        }
        seats[seat] = integer(value).ok_or("invalid ITF seat value")?;
    }
    Ok(seats)
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    use super::{Counterpart, SEATS};

    #[test]
    #[trace("FR-628-AC-6")]
    fn the_independent_relation_finds_the_first_hit_and_a_live_frontier_at_each_bound() {
        for (model, first_hit) in [
            (Counterpart::DieHard, 6),
            (Counterpart::LargerJugs, 12),
            (Counterpart::DiningPhilosophers, 9),
        ] {
            let oracle = model.expectation().unwrap();
            assert_eq!(oracle.actions.len(), first_hit, "{model:?}");
            assert!(oracle.is_open(first_hit - 1), "{model:?}");
            assert!(oracle.is_open(first_hit), "{model:?}");
        }
        assert_eq!(
            Counterpart::DieHard.expectation().unwrap().actions,
            [
                "fillLarge",
                "pourLarge",
                "emptySmall",
                "pourLarge",
                "fillLarge",
                "pourLarge"
            ]
        );
        assert_eq!(
            Counterpart::DiningPhilosophers
                .expectation()
                .unwrap()
                .actions,
            (0..SEATS)
                .map(|seat| format!("takeLeft{seat}"))
                .collect::<Vec<_>>()
        );
    }

    #[test]
    #[trace("FR-628-AC-6")]
    fn the_itf_oracle_rejects_a_pour_that_does_not_preserve_water() {
        let row = |small, large| {
            json!({
                "SmallCapacity": {"#bigint": "3"}, "LargeCapacity": {"#bigint": "5"},
                "Target": {"#bigint": "4"}, "small": integer(small), "large": integer(large)
            })
        };
        let mut trace = [
            row(0, 0),
            row(0, 5),
            row(3, 2),
            row(0, 2),
            row(2, 0),
            row(2, 5),
            row(3, 4),
        ];
        assert_eq!(Counterpart::DieHard.replay_itf(&trace), Ok(()));
        trace[2]["large"] = integer(3);
        assert!(Counterpart::DieHard
            .replay_itf(&trace)
            .unwrap_err()
            .contains("step 2"));
    }

    fn integer(value: u8) -> Value {
        json!({"#bigint": value.to_string()})
    }
}
