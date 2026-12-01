// SPDX-License-Identifier: AGPL-3.0-or-later
//! The tie-ordering odometer of [`super::each_ordering`] against the
//! recursive draw it replaced, and on a deep tie.

use filament_exact::{Integer, ObjectId, ObjectReference, Rational};
use fsl_eval::simulation::model::ScheduledIdentity;
use ix_trace_rs::trace;
use num_bigint::BigInt;

use super::{each_ordering, fault, zero, Halt, OrderingVisit, Step};

/// The recursive draw [`each_ordering`] replaced, kept as its oracle.
fn recursive(
    tied: &[(ScheduledIdentity, Rational)],
    probability: Rational,
    prefix: &mut Vec<ScheduledIdentity>,
    factors: &mut Vec<Rational>,
    visit: &mut OrderingVisit<'_>,
) -> Step<()> {
    if tied.is_empty() {
        return visit(probability, prefix, factors);
    }
    let mut operations: Vec<(&str, &Rational, u64)> = Vec::new();
    for (identity, weight) in tied {
        match operations
            .iter_mut()
            .find(|(name, _, _)| *name == identity.operation)
        {
            Some((_, _, count)) => *count += 1,
            None => operations.push((identity.operation.as_str(), weight, 1)),
        }
    }
    let effective =
        fsl_eval::simulation::model::draw_weights(operations.iter().map(|(_, weight, _)| *weight));
    let total = effective
        .iter()
        .flatten()
        .fold(zero(), |sum, weight| sum.add(weight));
    for ((name, _, count), weight) in operations.iter().zip(effective) {
        let Some(weight) = weight else {
            continue;
        };
        let each = weight
            .div(&total)
            .and_then(|share| {
                share.div(&Rational::from_integer(Integer::from_big(BigInt::from(
                    *count,
                ))))
            })
            .ok_or_else(|| fault("workload-weights-sum"))?;
        for (index, (identity, _)) in tied.iter().enumerate() {
            if identity.operation != *name {
                continue;
            }
            let rest: Vec<(ScheduledIdentity, Rational)> = tied
                .iter()
                .enumerate()
                .filter(|(position, _)| *position != index)
                .map(|(_, entry)| entry.clone())
                .collect();
            prefix.push(identity.clone());
            factors.push(each.clone());
            recursive(&rest, probability.mul(&each), prefix, factors, visit)?;
            factors.pop();
            prefix.pop();
        }
    }
    Ok(())
}

fn identity(operation: &str, object: usize) -> ScheduledIdentity {
    ScheduledIdentity {
        operation: operation.to_owned(),
        receiver: ObjectReference::new(
            crate::test_ids::universe_id([1]),
            crate::test_ids::effective_id([2]),
            ObjectId::new(format!("n{object}")).expect("a key"),
        ),
        arguments: Vec::new(),
    }
}

fn rational(value: u64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

/// One visited ordering: its probability, identities and factors.
type Visited = (Rational, Vec<ScheduledIdentity>, Vec<Rational>);

/// What a run of an enumeration saw: the orderings visited, whether it
/// stopped, and the prefix and factors it left behind.
type Run = (Vec<Visited>, bool, Vec<ScheduledIdentity>, Vec<Rational>);

/// An ordering enumeration under test: the recursive one or the walk.
type Enumerate = fn(
    &[(ScheduledIdentity, Rational)],
    Rational,
    &mut Vec<ScheduledIdentity>,
    &mut Vec<Rational>,
    &mut OrderingVisit<'_>,
) -> Step<()>;

/// Run `enumerate` with a visitor that records each ordering and stops the
/// enumeration at the `stop_at`-th one (none when `None`).
fn run(
    enumerate: Enumerate,
    tied: &[(ScheduledIdentity, Rational)],
    stop_at: Option<usize>,
) -> Run {
    let mut visited = Vec::new();
    let mut prefix = Vec::new();
    let mut factors = Vec::new();
    let outcome = enumerate(
        tied,
        rational(3),
        &mut prefix,
        &mut factors,
        &mut |probability, ordered, factors| {
            visited.push((probability, ordered.to_vec(), factors.to_vec()));
            if Some(visited.len()) == stop_at {
                return Err(fault("visitor-stop").into());
            }
            Ok(())
        },
    );
    let stopped = match outcome {
        Ok(()) => false,
        Err(Halt::Refusal(_)) => true,
        Err(Halt::Undefined(_)) => panic!("the visitor raises no undefined read"),
    };
    (visited, stopped, prefix, factors)
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
    }
}

/// On random ties of up to six identities over up to three operations,
/// with zero, equal and unequal weights, the odometer visits the same
/// orderings in the same order with the same probabilities and factors as
/// the recursive draw, and a visitor that stops at a chosen ordering stops
/// both at the same point with the same prefix left behind.
#[trace("FR-204-AC-18", "FR-204-AC-19", "FR-204-AC-20", "TC-902")]
#[test]
fn the_odometer_matches_the_recursive_draw() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut stops = 0;
    for _ in 0..2000 {
        let operations = 1 + rng.below(3);
        let weights: Vec<u64> = (0..operations)
            .map(|_| u64::try_from(rng.below(4)).expect("small"))
            .collect();
        let tied: Vec<(ScheduledIdentity, Rational)> = (0..rng.below(7))
            .map(|object| {
                let operation = rng.below(operations);
                (
                    identity(&format!("op{operation}"), object),
                    rational(weights[operation]),
                )
            })
            .collect();
        let expected = run(recursive, &tied, None);
        assert_eq!(run(each_ordering, &tied, None), expected);
        if !expected.0.is_empty() {
            let stop_at = 1 + rng.below(expected.0.len());
            let stopped = run(recursive, &tied, Some(stop_at));
            assert!(stopped.1);
            assert_eq!(run(each_ordering, &tied, Some(stop_at)), stopped);
            stops += 1;
        }
    }
    assert!(stops > 1000, "the generator exercises stops: {stops}");
}

/// A tie of 10,000 identities of one operation enumerates on a 512 KiB
/// stack: the first ordering is the tie order, with probability
/// `3 / 10,000!` and factors `1/10,000, 1/9,999, ..., 1/1`. The recursive
/// draw used one native frame per tied identity. The depth is 10,000, not
/// 100,000: each position scans the undrawn identities, so reaching the
/// first ordering costs the square of the tie's size.
#[trace("FR-204-AC-18", "TC-902")]
#[test]
fn a_deep_tie_enumerates_on_a_small_stack() {
    const TIED: usize = 10_000;
    let (visited, stopped) = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let tied: Vec<(ScheduledIdentity, Rational)> = (0..TIED)
                .map(|object| (identity("op", object), rational(1)))
                .collect();
            let (visited, stopped, _, _) = run(each_ordering, &tied, Some(1));
            (visited, stopped)
        })
        .expect("the thread starts")
        .join()
        .expect("the enumeration does not overflow the stack");
    assert!(stopped);
    let [(probability, ordered, factors)] = &visited[..] else {
        panic!("one ordering is visited before the stop");
    };
    assert!(ordered
        .iter()
        .zip(0..)
        .all(|(identity, object)| identity.receiver.object().as_str() == format!("n{object}")));
    let mut expected = rational(3);
    for (factor, left) in factors.iter().zip((1..=TIED).rev()) {
        let share = Rational::new(
            Integer::from(1_u64),
            Integer::from(u64::try_from(left).expect("fits")),
        )
        .expect("a nonzero count");
        assert_eq!(factor, &share);
        expected = expected.mul(&share);
    }
    assert_eq!(probability, &expected);
}
