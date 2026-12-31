// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use fsl_eval::simulation::{Expansion, InitialStream, Plain};
use fsl_foundation::RequestIndex;
use fsl_replay_base::model_check::fingerprint::{FingerprintBits, FingerprintSeed};
use fsl_replay_base::outcome::accounting::AccountingSettlement;
use ix_trace_rs::trace;
use std::cell::Cell;

#[derive(Default)]
struct Repeated(Cell<u64>);

const INPUTS: u64 = 512;
type Root = (u8, u64);

impl TransitionSystem for Repeated {
    type State = Root;
    type Key = u8;
    type TransitionId = u8;
    type Finding = ();
    type InitialError = std::convert::Infallible;

    fn initial_iter(&self) -> impl InitialStream<Root, Self::InitialError> + '_ {
        Plain((0..INPUTS).map(|i| Ok(([3, 2, 1, 2][(i % 4) as usize], i))))
    }

    fn key(&self, state: &Root) -> u8 {
        self.0.set(self.0.get() + 1);
        state.0
    }

    fn successors(
        &self,
        _: &Root,
        _: &mut EvalContext<'_>,
    ) -> Result<Expansion<u8, Root, ()>, ExpansionFailure> {
        Ok(Expansion {
            successors: Vec::new(),
            findings: Vec::new(),
        })
    }
}

impl RetainedTransitionSystem for Repeated {
    type Reconstruction = Root;

    fn reconstruction(
        &self,
        state: &Root,
        _: &EvalContext<'_>,
    ) -> Result<Root, ReconstructionError> {
        Ok(*state)
    }

    fn restore(
        &self,
        reconstruction: &Root,
        _: &EvalContext<'_>,
    ) -> Result<Root, StateRebuildError> {
        Ok(*reconstruction)
    }
}

fn options() -> [Option<FingerprintOptions>; 3] {
    [
        None,
        Some(FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"11".repeat(32)).unwrap(),
        }),
        Some(FingerprintOptions {
            bits: FingerprintBits::Bits128,
            seed: FingerprintSeed::from_hex(&"11".repeat(32)).unwrap(),
        }),
    ]
}

fn config(
    ceiling: Option<u64>,
    fingerprint: Option<FingerprintOptions>,
    max_states: usize,
) -> RetainConfig {
    RetainConfig {
        limits: ExplorationLimits {
            max_states,
            ..Default::default()
        },
        identity: IdentityLimits::default(),
        max_depth: None,
        fingerprint,
        spill_memory_ceiling_bytes: admit_spill(ceiling, fingerprint, None).unwrap(),
    }
}

fn frontier() -> Vec<StateKey> {
    (1..=3u8)
        .map(|v| StateKey::from_canonical_bytes(encode(&v, IdentityLimits::default()).unwrap()))
        .collect()
}

fn stats(states: usize) -> Stats {
    Stats {
        states,
        transitions: 0,
        depth: 0,
    }
}

#[test]
#[trace(
    "TC-3245",
    "FR-126-AC-26",
    "FR-126-AC-33",
    "FR-126-AC-34",
    "FR-621-AC-37"
)]
fn root_order_keeps_the_first_declaration_and_the_stopped_frontier() {
    let bounds = crate::test_route::bounds();
    let mut ctx = crate::test_route::root(&bounds);
    for fingerprint in options() {
        for ceiling in [None, Some(Resident::minimum()), Some(1024)] {
            for max in [0, 1, 3] {
                let system = Repeated::default();
                let mut accounting =
                    ItemAccounting::new(RequestIndex::new(0), AccountingSettlement::Result);
                #[cfg(feature = "test-support")]
                PEAK.with(|peak| peak.set(0));
                let run = retain_with_fingerprint(
                    &system,
                    config(ceiling, fingerprint, max),
                    || false,
                    Some(&mut accounting),
                    &mut ctx,
                )
                .unwrap();
                #[cfg(feature = "test-support")]
                if let Some(bound) = ceiling {
                    let bytes = PEAK.with(Cell::take);
                    assert!(
                        (1..=bound).contains(&bytes),
                        "measured {bytes} bytes at {bound}"
                    );
                }
                assert_eq!(system.0.get(), INPUTS);
                let inputs = if fingerprint.is_some() { INPUTS } else { 0 };
                assert_eq!(run.fingerprint_key_inputs, inputs);
                assert_eq!(run.graph.fingerprint_key_inputs(), inputs);
                let core = accounting.unwrap();
                assert_eq!(core.spill_memory_ceiling_bytes(), ceiling);
                assert_eq!(core.fingerprint().map_or(0, |fp| fp.key_inputs()), inputs);
                assert_eq!(
                    run.graph.initial(),
                    &(0..max)
                        .filter_map(|index| run.graph.id_at(index))
                        .collect::<Vec<_>>()
                );
                assert_eq!(
                    run.graph
                        .states()
                        .iter()
                        .map(|s| s.reconstruction)
                        .collect::<Vec<_>>(),
                    &[(1, 2), (2, 1), (3, 0)][..max]
                );
                let expected = if max == 3 {
                    Outcome::Exhaustive(stats(max))
                } else {
                    Outcome::Bounded {
                        stats: stats(max),
                        frontier: frontier(),
                        limit: Limit::States(max),
                    }
                };
                assert_eq!(run.outcome, expected);
            }
        }
    }
}

#[test]
#[trace("TC-3245", "FR-126-AC-26", "FR-126-AC-33", "FR-126-AC-34")]
fn refused_root_keeps_prior_current_and_pending_keys_without_reencoding() {
    let bounds = crate::test_route::bounds();
    let mut ctx = crate::test_route::root(&bounds);
    for fingerprint in options() {
        for ceiling in [None, Some(Resident::minimum()), Some(1024)] {
            let system = Repeated::default();
            let mut admitted = Vec::new();
            let cause = CatalogCode::new("cancelled", "caller-cancelled");
            let run = retain_reduced_admitting_with_accounting(
                &system,
                Reduction {
                    group: &SymmetryGroup::default(),
                    ample: None,
                },
                config(ceiling, fingerprint, 3),
                || false,
                |state, len| {
                    admitted.push((*state, len));
                    if state.0 == 2 {
                        Err(cause)
                    } else {
                        Ok(())
                    }
                },
                None,
                &mut ctx,
            )
            .unwrap();
            assert_eq!(system.0.get(), INPUTS);
            assert_eq!(admitted, [((1, 2), 1), ((2, 1), 1)]);
            assert_eq!(
                run.outcome,
                Outcome::Stopped {
                    stats: stats(1),
                    frontier: frontier(),
                    cause
                }
            );
        }
    }
}

#[test]
#[trace("TC-3245", "FR-126-AC-33", "FR-126-AC-34")]
fn colliding_fingerprints_keep_the_first_canonical_root() {
    for ceiling in [None, Some(Resident::minimum()), Some(1024)] {
        let mut seeds = Seeds::new(ceiling);
        let mut roots = Vec::new();
        for (i, (key, digest)) in [(3, 1), (2, 0), (1, 1), (1, 1), (4, 2)]
            .into_iter()
            .enumerate()
        {
            seeds
                .stage(&mut roots, i, vec![key], Some(vec![digest; 8]))
                .unwrap();
        }
        seeds.order(&mut roots, 8).unwrap();
        assert_eq!(roots, [2, 1, 4]);
        for (position, key) in [1, 2, 4].into_iter().enumerate() {
            let handle = seeds.keys.handle(position).unwrap();
            assert_eq!(seeds.keys.read_key(handle, 8).unwrap(), [key]);
        }
        assert_eq!(seeds.known.get(&[1]).unwrap(), Some(0));
        assert_eq!(seeds.known.get(&[2]).unwrap(), Some(1));
        assert_eq!(seeds.known.get(&[4]).unwrap(), Some(2));
        seeds
            .finish(Ok(Some(Outcome::Exhaustive(stats(3)))))
            .unwrap();
    }
}

#[test]
#[trace("FR-126-AC-26", "FR-126-AC-34")]
fn spilled_root_lookup_keeps_nonordinal_journal_handles_across_resize() {
    let mut seeds = Seeds::new(Some(Resident::minimum()));
    let mut roots = Vec::new();
    let keys = (0_u64..96)
        .map(u64::to_le_bytes)
        .map(Vec::from)
        .collect::<Vec<_>>();
    for (index, key) in keys.iter().enumerate() {
        seeds
            .stage(&mut roots, index, key.clone(), None)
            .expect("root stages");
    }

    let before_duplicate = roots.len();
    seeds
        .stage(&mut roots, 96, keys[95].clone(), None)
        .expect("the repeated root is found by its nonordinal handle");
    assert_eq!(roots.len(), before_duplicate);
    assert_eq!(seeds.known.get(&keys[95]).unwrap(), Some(95 * 16));
    assert!(matches!(
        seeds.finish(Ok(None)).unwrap(),
        Seeded::Done(_, _)
    ));
}

#[cfg(feature = "test-support")]
#[test]
#[trace("TC-3245", "FR-126-AC-35")]
fn journal_failures_are_typed_even_on_bounded_frontiers() {
    let bounds = crate::test_route::bounds();
    let mut ctx = crate::test_route::root(&bounds);
    for operation in ["write", "read", "flush", "verify", "close"] {
        fsl_replay_base::model_check::spill::inject_failure_once("frontier", operation);
        let result = retain_with_fingerprint(
            &Repeated::default(),
            config(Some(Resident::minimum()), None, 1),
            || false,
            None,
            &mut ctx,
        );
        let Err(RetainError::SpillStorage(error)) = result else {
            panic!("missing {operation} error")
        };
        assert_eq!(error.operation, operation);
        assert_eq!(error.store, "frontier");
        assert_eq!(error.segment, Some(1));
    }
}

struct Distinct;

impl TransitionSystem for Distinct {
    type State = u32;
    type Key = u32;
    type TransitionId = u8;
    type Finding = ();
    type InitialError = std::convert::Infallible;

    fn initial_iter(&self) -> impl InitialStream<u32, Self::InitialError> + '_ {
        Plain((0..512u32).rev().map(Ok))
    }

    fn key(&self, state: &u32) -> u32 {
        *state
    }

    fn successors(
        &self,
        _: &u32,
        _: &mut EvalContext<'_>,
    ) -> Result<Expansion<u8, u32, ()>, ExpansionFailure> {
        Ok(Expansion {
            successors: Vec::new(),
            findings: Vec::new(),
        })
    }
}

impl RetainedTransitionSystem for Distinct {
    type Reconstruction = u32;
    fn reconstruction(&self, state: &u32, _: &EvalContext<'_>) -> Result<u32, ReconstructionError> {
        Ok(*state)
    }
    fn restore(&self, reconstruction: &u32, _: &EvalContext<'_>) -> Result<u32, StateRebuildError> {
        Ok(*reconstruction)
    }
}

#[test]
#[trace("TC-3245", "FR-126-AC-26", "FR-126-AC-33", "FR-126-AC-34")]
fn distinct_root_offsets_stay_on_disk_at_zero_partial_and_full_admission() {
    let bounds = crate::test_route::bounds();
    let mut ctx = crate::test_route::root(&bounds);
    let mut expected: Vec<_> = (0..512u32)
        .map(|v| (encode(&v, IdentityLimits::default()).unwrap(), v))
        .collect();
    expected.sort_unstable();
    let frontier: Vec<_> = expected
        .iter()
        .map(|(bytes, _)| StateKey::from_canonical_bytes(bytes.clone()))
        .collect();
    for fingerprint in options() {
        for ceiling in [None, Some(Resident::minimum()), Some(1024)] {
            for max in [0, 257, 512] {
                #[cfg(feature = "test-support")]
                PEAK.with(|peak| peak.set(0));
                let run = retain_with_fingerprint(
                    &Distinct,
                    config(ceiling, fingerprint, max),
                    || false,
                    None,
                    &mut ctx,
                )
                .unwrap();
                #[cfg(feature = "test-support")]
                if let Some(bound) = ceiling {
                    let measured = PEAK.with(Cell::take);
                    assert!(
                        (1..=bound).contains(&measured),
                        "peak {measured} at {bound} with {max} admitted"
                    );
                }
                let inputs = if fingerprint.is_some() { 512 } else { 0 };
                assert_eq!(run.fingerprint_key_inputs, inputs);
                assert_eq!(run.graph.fingerprint_key_inputs(), inputs);
                assert_eq!(run.graph.initial().len(), max);
                assert_eq!(run.graph.states().len(), max);
                for (i, (bytes, value)) in expected.iter().take(max).enumerate() {
                    let id = run.graph.id_at(i).expect("each retained state has an id");
                    assert_eq!(run.graph.initial()[i], id);
                    assert_eq!(run.graph.states()[i].reconstruction, *value);
                    let identity = fingerprint.map_or_else(
                        || bytes.clone(),
                        |fp| fsl_replay_base::model_check::fingerprint::fingerprint(fp, bytes),
                    );
                    assert_eq!(run.graph.identity(id).unwrap(), Some(identity));
                }
                if max == 512 {
                    assert_eq!(run.outcome, Outcome::Exhaustive(stats(max)));
                } else {
                    assert_eq!(
                        run.outcome,
                        Outcome::Bounded {
                            stats: stats(max),
                            frontier: frontier.clone(),
                            limit: Limit::States(max)
                        }
                    );
                }
            }
        }
    }
}
