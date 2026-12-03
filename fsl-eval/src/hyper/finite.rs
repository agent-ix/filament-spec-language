// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-898 finite trace-set quantification.

use std::collections::BTreeMap;

/// A quantifier in a finite trace population prefix.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FiniteQuantifier {
    /// Every trace in the population must satisfy the remaining prefix.
    Forall,
    /// At least one trace in the population must satisfy the remaining prefix.
    Exists,
}

/// Whether a supplied trace population is closed to additional traces.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FiniteTraceClosure {
    /// The document contains the complete population.
    Closed,
    /// Additional traces may exist outside the document.
    Open,
}

/// One identified finite trace, represented as its ordered state records.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiniteTrace<T> {
    /// Stable trace identity within its population.
    pub identity: String,
    /// The trace's finite state sequence.
    pub records: Vec<T>,
}

/// The request-supplied population quantified by an FR-898 clause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiniteTracePopulation<T> {
    /// Stable identity of this population document.
    pub identity: String,
    /// Qualified record type declared by the finite hyper clause.
    pub record_type: String,
    /// Whether this document closes the population.
    pub closure: FiniteTraceClosure,
    /// Traces in their input order, with repeated identical identities folded.
    pub traces: Vec<FiniteTrace<T>>,
}

/// Why population admission rejected its trace identities.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FinitePopulationError {
    /// A trace identity is empty.
    EmptyTraceIdentity,
    /// A trace has no states.
    EmptyTrace {
        /// The trace with no states.
        identity: String,
    },
    /// One identity occurs with different records in the population document.
    ConflictingTraceIdentity {
        /// The repeated trace identity.
        identity: String,
    },
}

impl<T: PartialEq> FiniteTracePopulation<T> {
    /// Construct a population, rejecting empty identities, empty traces, and
    /// identities that name different records. Repeated identical traces are
    /// folded at their first occurrence.
    pub fn new(
        identity: impl Into<String>,
        record_type: impl Into<String>,
        closure: FiniteTraceClosure,
        traces: Vec<FiniteTrace<T>>,
    ) -> Result<Self, FinitePopulationError> {
        let mut indices: BTreeMap<String, usize> = BTreeMap::new();
        let mut unique: Vec<FiniteTrace<T>> = Vec::with_capacity(traces.len());
        for trace in traces {
            if trace.identity.is_empty() {
                return Err(FinitePopulationError::EmptyTraceIdentity);
            }
            if trace.records.is_empty() {
                return Err(FinitePopulationError::EmptyTrace {
                    identity: trace.identity,
                });
            }
            if let Some(index) = indices.get(&trace.identity).copied() {
                if unique[index].records.as_slice() == trace.records.as_slice() {
                    continue;
                }
                return Err(FinitePopulationError::ConflictingTraceIdentity {
                    identity: trace.identity,
                });
            }
            indices.insert(trace.identity.clone(), unique.len());
            unique.push(trace);
        }
        Ok(Self {
            identity: identity.into(),
            record_type: record_type.into(),
            closure,
            traces: unique,
        })
    }
}

/// One all-false trace tuple in a finite-hyperproperty refutation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiniteFalseTuple {
    /// The chosen trace identity for each variable, in quantifier order.
    pub traces: Vec<String>,
    /// The joint position where the body is false.
    pub position: u64,
}

/// The finite population check's result (FR-898).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FiniteHyperOutcome {
    /// The prefix holds over a closed population and every tuple is decided.
    Proved,
    /// A decisive false prefix, with its falsifying tuple or completions.
    Refuted {
        /// The falsifying tuples and their first false positions.
        false_tuples: Vec<FiniteFalseTuple>,
    },
    /// The population is open or a required tuple is incomplete.
    Inconclusive,
    /// The population exceeds the declaration's trace bound.
    RequiresBound {
        /// The declared maximum trace count.
        bound: u64,
        /// The admitted population's trace count.
        found: usize,
    },
}

/// The truth of the clause body on one selected trace tuple.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FiniteTupleOutcome {
    /// The temporal body is decided true on this tuple.
    True,
    /// The temporal body is decided false at this joint position.
    False {
        /// The first joint position where the body is false.
        position: u64,
    },
    /// An aligned read or the temporal body is incomplete on this tuple.
    Incomplete,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Truth {
    True,
    False(Vec<FiniteFalseTuple>),
    Incomplete,
}

/// Evaluate an FR-898 prefix in source order over every trace identity.
/// `body` evaluates the checked temporal formula over one full trace tuple,
/// using lockstep alignment; absent aligned records must produce
/// [`FiniteTupleOutcome::Incomplete`].
pub fn evaluate_finite_hyper<T>(
    population: &FiniteTracePopulation<T>,
    bound: u64,
    quantifiers: &[(FiniteQuantifier, String)],
    mut body: impl FnMut(&[&FiniteTrace<T>]) -> FiniteTupleOutcome,
) -> FiniteHyperOutcome {
    if population.traces.len() as u128 > u128::from(bound) {
        return FiniteHyperOutcome::RequiresBound {
            bound,
            found: population.traces.len(),
        };
    }
    let truth = quantify(population, quantifiers, &mut body);
    match (truth, population.closure) {
        (Truth::False(false_tuples), FiniteTraceClosure::Closed) => {
            FiniteHyperOutcome::Refuted { false_tuples }
        }
        // FR-898: an open population settles `inconclusive` whatever the
        // prefix, since a trace outside it may change the truth.
        (Truth::False(_), FiniteTraceClosure::Open) => FiniteHyperOutcome::Inconclusive,
        (Truth::True, FiniteTraceClosure::Closed) => FiniteHyperOutcome::Proved,
        (Truth::True | Truth::Incomplete, _) => FiniteHyperOutcome::Inconclusive,
    }
}

/// Re-evaluate a finite-hyperproperty counterexample against the supplied
/// population and accept it only when its named traces and positions match.
pub fn replays_finite_refutation<T>(
    population: &FiniteTracePopulation<T>,
    bound: u64,
    quantifiers: &[(FiniteQuantifier, String)],
    counterexample: &[FiniteFalseTuple],
    body: impl FnMut(&[&FiniteTrace<T>]) -> FiniteTupleOutcome,
) -> bool {
    matches!(
        evaluate_finite_hyper(population, bound, quantifiers, body),
        FiniteHyperOutcome::Refuted { false_tuples }
            if false_tuples.as_slice() == counterexample
    )
}

/// One open quantifier of [`quantify`]: the next trace to select and what the
/// tuples finished so far under it decided.
struct Level {
    kind: FiniteQuantifier,
    next: usize,
    any_true: bool,
    any_incomplete: bool,
    false_tuples: Vec<FiniteFalseTuple>,
}

impl Level {
    fn new(kind: FiniteQuantifier) -> Self {
        Self {
            kind,
            next: 0,
            any_true: false,
            any_incomplete: false,
            false_tuples: Vec::new(),
        }
    }

    /// The level's truth once every trace was selected under it.
    fn settled(self) -> Truth {
        match self.kind {
            FiniteQuantifier::Forall if self.any_incomplete => Truth::Incomplete,
            FiniteQuantifier::Forall => Truth::True,
            FiniteQuantifier::Exists if self.any_true => Truth::True,
            FiniteQuantifier::Exists if self.any_incomplete => Truth::Incomplete,
            FiniteQuantifier::Exists => Truth::False(self.false_tuples),
        }
    }

    /// Take in the truth of the tuple subtree under the trace selected last;
    /// a decisive one settles the level at once (`Some`).
    fn record(&mut self, truth: Truth) -> Option<Truth> {
        match (self.kind, truth) {
            (FiniteQuantifier::Forall, Truth::False(false_tuples)) => {
                return Some(Truth::False(false_tuples));
            }
            (FiniteQuantifier::Exists, Truth::True) => return Some(Truth::True),
            (_, Truth::True) => self.any_true = true,
            (_, Truth::Incomplete) => self.any_incomplete = true,
            (FiniteQuantifier::Exists, Truth::False(mut tuples)) => {
                self.false_tuples.append(&mut tuples);
            }
        }
        None
    }
}

/// The truth of the quantifier prefix over every trace tuple, selecting
/// traces in population order for each quantifier in source order. One
/// [`Level`] per quantifier is open at a time (an odometer), so the depth of
/// the prefix costs heap entries, not native stack frames.
fn quantify<T>(
    population: &FiniteTracePopulation<T>,
    quantifiers: &[(FiniteQuantifier, String)],
    body: &mut impl FnMut(&[&FiniteTrace<T>]) -> FiniteTupleOutcome,
) -> Truth {
    let count = population.traces.len();
    let mut selected = Vec::with_capacity(quantifiers.len());
    let mut levels: Vec<Level> = Vec::with_capacity(quantifiers.len());
    // Open the quantifier at `selected.len()`, or evaluate the full tuple.
    let mut finished = match quantifiers.first() {
        None => Some(evaluate_tuple(population, &selected, body)),
        Some((kind, _)) => {
            levels.push(Level::new(*kind));
            None
        }
    };
    loop {
        if let Some(truth) = finished.take() {
            let Some(level) = levels.last_mut() else {
                return truth;
            };
            selected.pop();
            if let Some(settled) = level.record(truth) {
                levels.pop();
                finished = Some(settled);
                continue;
            }
        }
        let Some(level) = levels.last_mut() else {
            unreachable!("a level is open while no truth is pending");
        };
        if level.next < count {
            selected.push(level.next);
            level.next += 1;
            finished = match quantifiers.get(selected.len()) {
                None => Some(evaluate_tuple(population, &selected, body)),
                Some((kind, _)) => {
                    levels.push(Level::new(*kind));
                    None
                }
            };
        } else if let Some(level) = levels.pop() {
            finished = Some(level.settled());
        }
    }
}

fn evaluate_tuple<T>(
    population: &FiniteTracePopulation<T>,
    selected: &[usize],
    body: &mut impl FnMut(&[&FiniteTrace<T>]) -> FiniteTupleOutcome,
) -> Truth {
    let traces: Vec<_> = selected
        .iter()
        .filter_map(|index| population.traces.get(*index))
        .collect();
    if traces.len() != selected.len() {
        return Truth::Incomplete;
    }
    match body(&traces) {
        FiniteTupleOutcome::True => Truth::True,
        FiniteTupleOutcome::False { position } => Truth::False(vec![FiniteFalseTuple {
            traces: traces.iter().map(|trace| trace.identity.clone()).collect(),
            position,
        }]),
        FiniteTupleOutcome::Incomplete => Truth::Incomplete,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        evaluate_tuple, quantify, FiniteFalseTuple, FiniteQuantifier, FiniteTrace,
        FiniteTraceClosure, FiniteTracePopulation, FiniteTupleOutcome, Truth,
    };
    use ix_trace_rs::trace;

    /// The recursive body [`quantify`] replaces, kept as its oracle.
    fn quantify_recursive<T>(
        population: &FiniteTracePopulation<T>,
        quantifiers: &[(FiniteQuantifier, String)],
        level: usize,
        selected: &mut Vec<usize>,
        body: &mut impl FnMut(&[&FiniteTrace<T>]) -> FiniteTupleOutcome,
    ) -> Truth {
        let Some((kind, _)) = quantifiers.get(level) else {
            return evaluate_tuple(population, selected, body);
        };
        let mut any_true = false;
        let mut any_incomplete = false;
        let mut false_tuples = Vec::new();
        for index in 0..population.traces.len() {
            selected.push(index);
            let truth = quantify_recursive(population, quantifiers, level + 1, selected, body);
            selected.pop();
            match (kind, truth) {
                (FiniteQuantifier::Forall, Truth::False(false_tuples)) => {
                    return Truth::False(false_tuples);
                }
                (FiniteQuantifier::Exists, Truth::True) => return Truth::True,
                (_, Truth::True) => any_true = true,
                (_, Truth::Incomplete) => any_incomplete = true,
                (FiniteQuantifier::Exists, Truth::False(mut tuples)) => {
                    false_tuples.append(&mut tuples);
                }
            }
        }
        match kind {
            FiniteQuantifier::Forall if any_incomplete => Truth::Incomplete,
            FiniteQuantifier::Forall => Truth::True,
            FiniteQuantifier::Exists if any_true => Truth::True,
            FiniteQuantifier::Exists if any_incomplete => Truth::Incomplete,
            FiniteQuantifier::Exists => Truth::False(false_tuples),
        }
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % bound
        }
    }

    fn population(traces: usize) -> FiniteTracePopulation<u8> {
        FiniteTracePopulation::new(
            "population",
            "Record",
            FiniteTraceClosure::Closed,
            (0..traces)
                .map(|index| FiniteTrace {
                    identity: format!("t{index}"),
                    records: vec![u8::try_from(index).expect("few traces")],
                })
                .collect(),
        )
        .expect("a valid population")
    }

    /// A body that decides each tuple from a hash of its trace records, and
    /// logs every tuple it is called on.
    fn body(
        seed: u64,
        log: &mut Vec<Vec<u8>>,
    ) -> impl FnMut(&[&FiniteTrace<u8>]) -> FiniteTupleOutcome + '_ {
        move |tuple: &[&FiniteTrace<u8>]| {
            let records: Vec<u8> = tuple.iter().map(|trace| trace.records[0]).collect();
            let mut hash = seed;
            for record in &records {
                hash = hash.wrapping_mul(0x100_0000_01B3) ^ u64::from(*record);
            }
            log.push(records);
            match hash % 5 {
                0 => FiniteTupleOutcome::Incomplete,
                1 | 2 => FiniteTupleOutcome::False { position: hash % 7 },
                _ => FiniteTupleOutcome::True,
            }
        }
    }

    /// The odometer settles every random prefix (Forall-false and
    /// Exists-true early exits, the three accumulators, the empty prefix)
    /// exactly as the recursive body did, calling the body on the same
    /// tuples in the same order.
    #[trace("FR-898-AC-4", "TC-902")]
    #[test]
    fn odometer_matches_the_recursive_body() {
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        let mut shapes = [0_usize; 3];
        for _ in 0..2000 {
            let traces = 1 + usize::try_from(rng.below(3)).expect("small");
            // Depth up to 40 with one trace; shallower with more, since the
            // tuple count is exponential in the depth.
            let depth = match traces {
                1 => rng.below(41),
                2 => rng.below(9),
                _ => rng.below(6),
            };
            let quantifiers: Vec<(FiniteQuantifier, String)> = (0..depth)
                .map(|at| {
                    let kind = if rng.below(2) == 0 {
                        FiniteQuantifier::Forall
                    } else {
                        FiniteQuantifier::Exists
                    };
                    (kind, format!("v{at}"))
                })
                .collect();
            let population = population(traces);
            let seed = rng.below(u64::MAX);
            let mut expected_log = Vec::new();
            let mut selected = Vec::new();
            let expected = quantify_recursive(
                &population,
                &quantifiers,
                0,
                &mut selected,
                &mut body(seed, &mut expected_log),
            );
            let mut log = Vec::new();
            let truth = quantify(&population, &quantifiers, &mut body(seed, &mut log));
            assert_eq!(truth, expected, "{quantifiers:?} over {traces} traces");
            assert_eq!(log, expected_log);
            shapes[match truth {
                Truth::True => 0,
                Truth::False(_) => 1,
                Truth::Incomplete => 2,
            }] += 1;
        }
        assert!(shapes.iter().all(|seen| *seen > 100), "{shapes:?}");
    }

    /// A Forall over a tuple that is false stops at that tuple: the later
    /// traces are never selected.
    #[trace("FR-898-AC-4", "TC-902")]
    #[test]
    fn forall_false_stops_at_the_first_false_tuple() {
        let population = population(3);
        let quantifiers = [
            (FiniteQuantifier::Forall, "a".to_owned()),
            (FiniteQuantifier::Forall, "b".to_owned()),
        ];
        let mut calls = Vec::new();
        let truth = quantify(
            &population,
            &quantifiers,
            &mut |tuple: &[&FiniteTrace<u8>]| {
                calls.push((tuple[0].records[0], tuple[1].records[0]));
                if tuple[1].records[0] == 1 {
                    FiniteTupleOutcome::False { position: 4 }
                } else {
                    FiniteTupleOutcome::True
                }
            },
        );
        assert_eq!(
            truth,
            Truth::False(vec![FiniteFalseTuple {
                traces: vec!["t0".to_owned(), "t1".to_owned()],
                position: 4,
            }])
        );
        assert_eq!(calls, [(0, 0), (0, 1)]);
    }
}
