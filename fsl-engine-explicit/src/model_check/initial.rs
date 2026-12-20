// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126-AC-26 (ADR-018 EN-1): the initial states of an explicit-state run,
//! keyed and coalesced one at a time under the `max_states` budget.

use fsl_eval::simulation::StateKey;
use fsl_replay_base::model_check::spill::{Resident, Scratch, SeenSet, SpillStorageError};
use ix_trace_rs::implements;
use std::collections::BTreeMap;

/// Borrow canonical bytes without converting or copying the evaluator's key.
pub(super) trait RootKey: Ord {
    fn root_bytes(&self) -> &[u8];
}

impl RootKey for StateKey {
    fn root_bytes(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl RootKey for Vec<u8> {
    fn root_bytes(&self) -> &[u8] {
        self
    }
}

#[cfg(test)]
thread_local! {
    static ROOT_PEAK: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn observe_store(seen: &SeenSet, scratch: &Option<Scratch>) {
    if let Some(scratch) = scratch {
        let bytes = SeenSet::root_storage_bytes(seen, scratch);
        ROOT_PEAK.with(|peak| peak.set(peak.get().max(bytes)));
    }
}

#[cfg(feature = "test-support")]
thread_local! {
    static KEYED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// How many initial states this thread has handed to the keying step of
/// `admit_initial` so far: the count FR-126-AC-26's tests read.
#[cfg(feature = "test-support")]
pub fn keyed_initial_states() -> u64 {
    KEYED.with(std::cell::Cell::get)
}

/// Why an initial set was not admitted.
pub(super) enum Refused<E, I> {
    /// The distinct keys exceed the budget; the states after the one that
    /// exceeded it were never keyed.
    OverBudget,
    /// Construction failed at a state pulled before the budget refused.
    Construction(I),
    /// Keying a state failed.
    Keying(E),
    SpillLimit(u64),
    Storage(SpillStorageError),
}

/// Key each initial state through `key` and coalesce equal keys into the
/// first state that has the key, returning `(index, payload)` ascending
/// by key. `next` pulls the next initial state under the route context
/// `ctx`, which `key` also reads. Stops as soon as the distinct count exceeds
/// `max_states`, before constructing or keying the states that follow. A
/// construction failure reached before that stop is passed through unchanged.
///
/// # Errors
///
/// [`Refused::OverBudget`] past the budget, [`Refused::Construction`] with a
/// source error, or [`Refused::Keying`] with a key error.
#[implements("FR-126-AC-26", "FR-126-AC-34", "FR-126-AC-35")]
pub(super) fn admit_initial<T, K: RootKey, P, E, I, C: ?Sized>(
    mut next: impl FnMut(&mut C) -> Option<Result<T, I>>,
    max_states: usize,
    ceiling: Option<u64>,
    mut key: impl FnMut(usize, T, &mut C) -> Result<(K, P), E>,
    mut declaration: impl FnMut(usize, usize),
    ctx: &mut C,
) -> Result<Vec<(usize, P)>, Refused<E, I>> {
    if let Some(bytes) = ceiling {
        return admit_bounded_initial(
            max_states,
            bytes,
            |_, ctx| next(ctx),
            key,
            declaration,
            ctx,
        );
    }
    let mut roots = BTreeMap::new();
    let mut index = 0_usize;
    while let Some(state) = next(ctx) {
        let state = state.map_err(Refused::Construction)?;
        #[cfg(feature = "test-support")]
        KEYED.with(|keyed| keyed.set(keyed.get().saturating_add(1)));
        let (bytes, payload) = key(index, state, ctx).map_err(Refused::Keying)?;
        let first = roots.entry(bytes).or_insert((index, payload)).0;
        if roots.len() > max_states {
            return Err(Refused::OverBudget);
        }
        declaration(index, first);
        index += 1;
    }
    Ok(roots.into_values().collect())
}

/// Protocol projection can borrow an already settled payload without keeping
/// a second index or running the same start transition again.
#[implements("FR-126-AC-26", "FR-126-AC-34", "FR-126-AC-35")]
pub(super) fn admit_bounded_initial<T, K: RootKey, P, E, I, C: ?Sized>(
    max_states: usize,
    ceiling: u64,
    mut next: impl FnMut(&[(usize, P)], &mut C) -> Option<Result<T, I>>,
    mut key: impl FnMut(usize, T, &mut C) -> Result<(K, P), E>,
    mut declaration: impl FnMut(usize, usize),
    ctx: &mut C,
) -> Result<Vec<(usize, P)>, Refused<E, I>> {
    if ceiling < Resident::minimum() {
        return Err(Refused::SpillLimit(ceiling));
    }
    // Only original evaluator payloads and their witness ordinals survive
    // admission. The root index reuses the product's workspace before seeding.
    let mut scratch = None;
    let mut seen = SeenSet::new();
    let result = (|| {
        let mut roots = Vec::new();
        for index in 0.. {
            let Some(state) = next(&roots, ctx) else { break };
            let state = state.map_err(Refused::Construction)?;
            #[cfg(feature = "test-support")]
            KEYED.with(|keyed| keyed.set(keyed.get().saturating_add(1)));
            let (bytes, payload) = key(index, state, ctx).map_err(Refused::Keying)?;
            if let Some(first) = seen.get(bytes.root_bytes()).map_err(Refused::Storage)? {
                declaration(index, first);
                continue;
            }
            if roots.len() >= max_states {
                return Err(Refused::OverBudget);
            }
            seen.insert(bytes.root_bytes(), index, Some(ceiling), &mut scratch)
                .map_err(Refused::Storage)?;
            #[cfg(test)]
            observe_store(&seen, &scratch);
            declaration(index, index);
            roots.push((index, payload));
        }
        SeenSet::order_roots(&mut seen, &mut roots).map_err(Refused::Storage)?;
        #[cfg(test)]
        observe_store(&seen, &scratch);
        Ok(roots)
    })();
    let cleanup = seen
        .close()
        .and(scratch.as_mut().map_or(Ok(()), Scratch::remove));
    if !matches!(result, Err(Refused::Storage(_))) {
        cleanup.map_err(Refused::Storage)?;
    }
    result
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::convert::Infallible;

    use ix_trace_rs::trace;

    use super::*;

    #[test]
    #[trace("TC-3245", "FR-126-AC-26", "FR-126-AC-34", "FR-126-AC-35")]
    fn root_index_spills_before_growth_and_orders_first_witnesses() {
        let minimum = Resident::minimum();
        let pulled = Cell::new(0);
        let run = |ceiling, max_states| {
            pulled.set(0);
            ROOT_PEAK.with(|peak| peak.set(0));
            let mut declarations = Vec::new();
            let mut states = (0_u32..1026).map(|i| {
                pulled.set(pulled.get() + 1);
                Ok::<_, Infallible>(512 - (i / 2))
            });
            let roots = admit_initial(
                |_: &mut ()| states.next(),
                max_states,
                ceiling,
                |ordinal, value, _| {
                    let mut bytes = vec![42; 1057];
                    bytes.extend_from_slice(&value.to_be_bytes());
                    Ok::<_, Infallible>((bytes, (ordinal, value)))
                },
                |ordinal, first| declarations.push((ordinal, first)),
                &mut (),
            );
            (roots, declarations, ROOT_PEAK.with(Cell::get))
        };
        let (Err(Refused::SpillLimit(limit)), _, 0) = run(Some(minimum - 1), 513) else {
            panic!("short admission must stop without allocating an index")
        };
        assert_eq!(limit, minimum - 1);
        assert_eq!(pulled.get(), 0);
        let (Ok(memory), original, 0) = run(None, 513) else {
            panic!("unbounded")
        };
        assert_eq!(memory.len(), 513);
        for (rank, (first, (payload, value))) in memory.iter().enumerate() {
            assert_eq!(*first, (512 - rank) * 2);
            assert_eq!(first, payload);
            assert_eq!(*value as usize, rank);
        }
        for ceiling in [minimum, 1024] {
            let (Ok(disk), declarations, peak) = run(Some(ceiling), 513) else {
                panic!("bounded")
            };
            assert_eq!(disk, memory);
            assert_eq!(declarations, original);
            assert!(
                peak > 0 && peak <= ceiling,
                "actual root storage {peak} / {ceiling}"
            );
            let (Err(Refused::OverBudget), _, _) = run(Some(ceiling), 2) else {
                panic!("state cut")
            };
            assert_eq!(pulled.get(), 5);
        }
    }

    #[test]
    #[trace("TC-3245", "FR-126-AC-35")]
    fn root_order_io_failure_never_emits_partial_roots() {
        use fsl_replay_base::model_check::spill::inject_failure_once;
        for operation in ["read", "write", "flush", "verify", "close", "remove"] {
            let mut states = [Ok::<_, Infallible>(1u8), Ok(0)].into_iter();
            let roots = admit_initial(
                |_: &mut ()| states.next(),
                2,
                Some(1024),
                |_, n, _| Ok::<_, Infallible>((vec![n], ())),
                |index, _| {
                    if index == 1 {
                        inject_failure_once("seen-set", operation)
                    }
                },
                &mut (),
            );
            assert!(matches!(roots, Err(Refused::Storage(error)) if error.operation == operation));
        }
    }

    /// FR-126-AC-26: with `max_states` 1 and a thousand distinct initial
    /// states, exactly two are pulled from the source and keyed before the
    /// refusal.
    #[test]
    #[trace("TC-521", "FR-126-AC-26")]
    fn over_budget_initial_set_stops_after_the_state_that_exceeds_it() {
        let pulled = Cell::new(0_usize);
        let mut source = (0_u32..1000)
            .inspect(|_| pulled.set(pulled.get() + 1))
            .map(Ok::<_, Infallible>);
        let mut keyed = 0_usize;
        let refused = admit_initial(
            |_: &mut ()| source.next(),
            1,
            None,
            |_, state, _| -> Result<_, ()> {
                keyed += 1;
                Ok((state.to_be_bytes().to_vec(), ()))
            },
            |_, _| {},
            &mut (),
        );
        assert!(matches!(refused, Err(Refused::OverBudget)));
        assert_eq!(keyed, 2);
        assert_eq!(
            pulled.get(),
            2,
            "the source yields no state past the second"
        );
    }

    /// FR-126-AC-26: equal keys coalesce into the first state and consume one
    /// slot; the result is ascending by key.
    #[test]
    #[trace("TC-521", "FR-126-AC-26")]
    fn equal_keys_coalesce_into_the_first_state() {
        let mut source = [3_u8, 1, 3, 1].map(Ok::<_, Infallible>).into_iter();
        let admitted = admit_initial(
            |_: &mut ()| source.next(),
            2,
            None,
            |index, state, _| -> Result<_, ()> { Ok((vec![state], index)) },
            |_, _| {},
            &mut (),
        );
        let Ok(admitted) = admitted else {
            panic!("two distinct keys fit a budget of two");
        };
        assert_eq!(admitted, vec![(1, 1), (0, 0)]);
    }

    /// FR-126-AC-26: a keying failure before the budget is exceeded is
    /// reported.
    #[test]
    #[trace("TC-521", "FR-126-AC-26")]
    fn a_keying_failure_is_reported() {
        let mut source = [Ok::<_, Infallible>(1_u8)].into_iter();
        let refused = admit_initial(
            |_: &mut ()| source.next(),
            4,
            None,
            |_, _, _| Err::<(Vec<u8>, ()), _>("unkeyable"),
            |_, _| {},
            &mut (),
        );
        assert!(matches!(refused, Err(Refused::Keying("unkeyable"))));
    }

    /// FR-126-AC-26: a fault during construction reaches the caller with
    /// the same variant and invariant. A state past the refusal is unobserved.
    #[test]
    #[trace("TC-521", "FR-126-AC-26")]
    fn construction_fault_precedence_follows_initial_admission_order() {
        use filament_semantic_value::catalog::InternalFault;
        use fsl_eval::simulation::protocol::ProtocolRefusal;

        let fault = ProtocolRefusal::Fault(InternalFault::new(
            "protocol-simulation",
            "settling-reaches-a-rest-point",
        ));
        let constructed = Cell::new(0_u8);
        let source = || {
            constructed.set(0);
            (0_u8..4).map(|state| {
                constructed.set(constructed.get() + 1);
                if state == 2 {
                    Err(fault.clone())
                } else {
                    Ok(state)
                }
            })
        };
        let key = |_: usize, state, _: &mut ()| Ok::<_, Infallible>((vec![state], ()));
        let mut first = source();
        assert!(matches!(
            admit_initial(|_: &mut ()| first.next(), 2, None, key, |_, _| {}, &mut ()),
            Err(Refused::Construction(refusal)) if refusal == fault
        ));
        assert_eq!(constructed.get(), 3);
        let mut second = source();
        assert!(matches!(
            admit_initial(|_: &mut ()| second.next(), 1, None, key, |_, _| {}, &mut ()),
            Err(Refused::OverBudget)
        ));
        assert_eq!(constructed.get(), 2);
    }
}
