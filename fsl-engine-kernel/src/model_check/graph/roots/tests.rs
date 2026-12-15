// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::model_check::fingerprint::{FingerprintBits, FingerprintSeed};
use fsl_eval::simulation::Expansion;
use fsl_foundation::RequestIndex;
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

    fn initial_iter(&self) -> impl Iterator<Item = Result<Root, Self::InitialError>> + '_ {
        (0..INPUTS).map(|i| Ok(([3, 2, 1, 2][(i % 4) as usize], i)))
    }

    fn key(&self, state: &Root) -> u8 {
        self.0.set(self.0.get() + 1);
        state.0
    }

    fn successors(&self, _: &Root) -> Result<Expansion<u8, Root, ()>, ExpansionStop> {
        Ok(Expansion {
            successors: Vec::new(),
            findings: Vec::new(),
        })
    }
}

impl RetainedTransitionSystem for Repeated {
    type Reconstruction = Root;

    fn reconstruction(&self, state: &Root) -> Result<Root, filament_canonical::Error> {
        Ok(*state)
    }

    fn restore(&self, reconstruction: &Root) -> Result<Root, StateRebuildError> {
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
                    &(0..max).map(ProductStateId).collect::<Vec<_>>()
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
    for fingerprint in options() {
        for ceiling in [None, Some(Resident::minimum()), Some(1024)] {
            let system = Repeated::default();
            let mut admitted = Vec::new();
            let cause = CatalogCode::new("cancelled", "caller-cancelled");
            let run = retain_reduced_admitting_with_accounting(
                &system,
                &SymmetryGroup::default(),
                None,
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
        for (i, (key, digest)) in [(3, 1), (2, 0), (1, 1), (1, 1)].into_iter().enumerate() {
            seeds
                .stage(&mut roots, i, vec![key], Some(vec![digest; 8]))
                .unwrap();
        }
        seeds.order(&mut roots, 8).unwrap();
        assert_eq!(
            roots.iter().map(|r| r.1).collect::<Vec<_>>(),
            [Some(2), Some(1)]
        );
        assert_eq!(seeds.known.get(&[1; 8]).unwrap(), Some(0));
        assert_eq!(seeds.known.get(&[0; 8]).unwrap(), Some(1));
        seeds
            .finish(Ok(Some(Outcome::Exhaustive(stats(2)))))
            .unwrap();
    }
}

#[cfg(feature = "test-support")]
#[test]
#[trace("TC-3245", "FR-126-AC-35")]
fn journal_failures_are_typed_even_on_bounded_frontiers() {
    for operation in ["write", "read", "flush", "verify", "close"] {
        crate::model_check::spill::inject_failure_once("frontier", operation);
        let result = retain_with_fingerprint(
            &Repeated::default(),
            config(Some(Resident::minimum()), None, 1),
            || false,
            None,
        );
        let Err(RetainError::SpillStorage(error)) = result else {
            panic!("missing {operation} error")
        };
        assert_eq!(error.operation, operation);
        assert_eq!(error.store, "frontier");
        assert_eq!(error.segment, Some(1));
    }
}
