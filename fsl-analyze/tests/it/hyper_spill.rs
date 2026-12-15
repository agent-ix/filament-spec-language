// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126-AC-34: the hyper product routes use the shared bounded frontier and
//! exact-key spill index without changing canonical results.

use filament_checked::model::hyper::HyperForm;
use fsl_analyze::model_check::{
    inject_spill_failure_once, FingerprintBits, FingerprintOptions, FingerprintSeed,
    ModelCheckRefusal,
};
use fsl_replay::ModelCheckLimits;
use ix_trace_rs::trace;

use crate::hyper_projected_support::{aligned, IDLE};
use crate::hyper_world::{non_interference, opaque, Vault, World, STARTS};

const SPILL_CEILING: u64 = 1024;

fn fingerprint() -> FingerprintOptions {
    FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed: FingerprintSeed::from_hex(&"31".repeat(32)).expect("valid seed"),
    }
}

/// HP-2's self-composition graph spills both resident stores and preserves its
/// certificate and result; the same is true of HP-3's witness-set product.
#[trace("TC-3245", "FR-126-AC-34")]
#[test]
fn hp2_and_hp3_product_spill_preserves_results() {
    let hp2 = World::busy(
        Vault::Busy,
        &IDLE,
        &non_interference("match { a.step.Vault::step.i = b.step.Vault::step.i }"),
    );
    assert_eq!(hp2.extra.clause.form(), Some(HyperForm::Universal));
    let hp3 = World::new(Vault::Secure, false, &STARTS, &opaque(""));
    assert_eq!(hp3.extra.clause.form(), Some(HyperForm::ForallExistsSafety));
    for world in [&hp2, &hp3] {
        for selected in [None, Some(fingerprint())] {
            let memory = world
                .run_with_search_options(selected, None)
                .expect("in memory");
            let disk = world
                .run_with_search_options(selected, Some(SPILL_CEILING))
                .expect("spilled");
            assert_hyper_outcomes(&disk, &memory);
        }
    }
}

/// HP-6's projected product keeps exact and same-seed fingerprint settlements
/// stable when both resident stores spill.
#[trace("TC-3245", "FR-126-AC-34")]
#[test]
fn hp6_projected_product_spill_preserves_exact_and_fingerprint_results() {
    let hp6 = World::busy(Vault::Busy, &IDLE, &aligned(&[]));
    assert_eq!(hp6.extra.clause.form(), Some(HyperForm::ProjectionAligned));
    for selected in [None, Some(fingerprint())] {
        let exact = hp6
            .run_with_search_options(selected, None)
            .expect("HP-6 in memory");
        let spilled = hp6
            .run_with_search_options(selected, Some(SPILL_CEILING))
            .expect("HP-6 spills its resident stores");
        assert_hyper_outcomes(&spilled, &exact);
    }
}

/// HP-5's product-closure route spills independently of its witness sampler;
/// the no-witness outcome is unchanged under exact and fingerprint identity.
#[trace("TC-3245", "FR-126-AC-34")]
#[test]
fn hp5_product_closure_spill_preserves_no_witness_result() {
    let hp5_text = "hyper Possible using inf over behaviours (v: V::Vault) \
                    exists trace b of V { eventually holds(v.l @ b != v.l @ b) }";
    let hp5 = World::new(Vault::Secure, false, &STARTS, hp5_text);
    assert_eq!(hp5.extra.clause.form(), Some(HyperForm::SingleExistential));
    let no_sampling = ModelCheckLimits {
        witness_samples: 0,
        ..ModelCheckLimits::default()
    };
    for selected in [None, Some(fingerprint())] {
        let exact = hp5
            .run_single_with_search_options(no_sampling, selected, None, None)
            .expect("HP-5 in memory");
        let spilled = hp5
            .run_single_with_search_options(no_sampling, selected, Some(SPILL_CEILING), None)
            .expect("HP-5 product closure spills its resident stores");
        assert_eq!(spilled.seed, exact.seed);
        assert_eq!(spilled.phase0_started, exact.phase0_started);
        assert_eq!(spilled.instances.len(), exact.instances.len());
        for (actual, expected) in spilled.instances.iter().zip(&exact.instances) {
            assert_eq!(actual.certificate, expected.certificate);
            assert_eq!(actual.instance, expected.instance);
            assert_eq!(actual.sampled, expected.sampled);
            assert_eq!(actual.walks_stopped, expected.walks_stopped);
            assert_eq!(actual.stats, expected.stats);
            match (&actual.outcome, &expected.outcome) {
                (fsl_replay::ExistentialOutcome::Trapped { stem }, fsl_replay::ExistentialOutcome::Trapped { stem: expected }) => assert_eq!(stem, expected),
                (fsl_replay::ExistentialOutcome::FingerprintComplete { fingerprint_bits, fingerprint_seed, fingerprint_key_inputs }, fsl_replay::ExistentialOutcome::FingerprintComplete { fingerprint_bits: expected_bits, fingerprint_seed: expected_seed, fingerprint_key_inputs: expected_inputs }) => assert_eq!((fingerprint_bits, fingerprint_seed, fingerprint_key_inputs), (expected_bits, expected_seed, expected_inputs)),
                (actual, expected) => panic!("spill changed the canonical no-witness outcome: actual={actual:?}, expected={expected:?}"),
            }
        }
    }
}

/// A witnessed HP-5 run exercises the positive product certificate, which
/// the no-witness run cannot supply.
#[trace("TC-3245", "FR-126-AC-34")]
#[test]
fn hp5_spill_preserves_witness_order_and_closure_bytes() {
    use fsl_replay::ExistentialOutcome;
    let world = World::new(Vault::Secure, false, &STARTS,
        "hyper Possible using inf over behaviours (v: V::Vault) exists trace b of V { eventually always holds(v.l @ b = 1) }");
    let limits = ModelCheckLimits {
        witness_samples: 0,
        ..ModelCheckLimits::default()
    };
    for selected in [None, Some(fingerprint())] {
        let run = |ceiling| {
            world
                .run_single_with_search_options(limits, selected, ceiling, None)
                .unwrap()
        };
        let memory = run(None);
        let disk = run(Some(SPILL_CEILING));
        assert_eq!(memory.instances.len(), 1);
        assert_eq!(disk.instances.len(), 1);
        let (actual, expected) = (&disk.instances[0], &memory.instances[0]);
        assert_eq!(actual.stats, expected.stats);
        assert_eq!(actual.instance, expected.instance);
        let (
            ExistentialOutcome::Witnessed { lassos },
            ExistentialOutcome::Witnessed { lassos: original },
        ) = (&actual.outcome, &expected.outcome)
        else {
            panic!("both starts must be witnessed")
        };
        assert_eq!(lassos.len(), 2);
        assert_eq!(lassos, original);
        assert_eq!(actual.certificate, expected.certificate);
        assert!(actual.certificate.is_some());
        assert_closure_bytes(
            actual.certificate.as_slice(),
            expected.certificate.as_slice(),
        );
    }
}

fn assert_closure_bytes(
    actual: &[fsl_replay::ProductClosureCertificate],
    expected: &[fsl_replay::ProductClosureCertificate],
) {
    assert!(!actual.is_empty());
    assert_eq!(actual.len(), expected.len());
    for (disk, memory) in actual.iter().zip(expected) {
        assert_eq!(
            serde_json::to_vec(&disk.closure).expect("product closure wire"),
            serde_json::to_vec(&memory.closure).expect("product closure wire")
        );
    }
}

/// Failures in either shared spill store remain typed refusals and cannot
/// settle a hyper verdict.
#[trace("TC-3245", "FR-126-AC-35")]
#[test]
fn hyper_product_storage_failures_are_typed() {
    let hp2 = World::busy(
        Vault::Busy,
        &IDLE,
        &non_interference("match { a.step.Vault::step.i = b.step.Vault::step.i }"),
    );
    for (store, operation) in [("frontier", "write"), ("seen-set", "write")] {
        inject_spill_failure_once(store, operation);
        let refusal = hp2
            .run_with_search_options(None, Some(SPILL_CEILING))
            .expect_err("spill storage failure refuses without a verdict");
        let ModelCheckRefusal::SpillStorage(error) = refusal else {
            panic!("typed spill refusal: {refusal:?}");
        };
        assert_eq!(error.store, store);
        assert_eq!(error.operation, operation);
    }
}

/// Compare every native field of the decisive and fingerprint results these fixtures produce.
fn assert_hyper_outcomes(actual: &fsl_replay::HyperOutcome, expected: &fsl_replay::HyperOutcome) {
    use fsl_replay::HyperOutcome;
    match (actual, expected) {
        (
            HyperOutcome::Holds {
                certificates,
                stats,
            },
            HyperOutcome::Holds {
                certificates: expected,
                stats: expected_stats,
            },
        ) => {
            assert_eq!(certificates, expected);
            assert_closure_bytes(certificates, expected);
            assert_eq!(stats, expected_stats);
        }
        (
            HyperOutcome::HoldsReduced {
                certificates,
                scope,
                reductions,
                stats,
            },
            HyperOutcome::HoldsReduced {
                certificates: expected_certificates,
                scope: expected_scope,
                reductions: expected_reductions,
                stats: expected_stats,
            },
        ) => {
            assert_eq!(certificates, expected_certificates);
            assert_closure_bytes(certificates, expected_certificates);
            assert_eq!(scope, expected_scope);
            assert_eq!(reductions, expected_reductions);
            assert_eq!(stats, expected_stats);
        }
        (
            HyperOutcome::Violated {
                counterexample,
                stats,
            },
            HyperOutcome::Violated {
                counterexample: expected,
                stats: expected_stats,
            },
        ) => {
            assert_eq!(counterexample, expected);
            assert_eq!(stats, expected_stats);
        }
        (
            HyperOutcome::FingerprintComplete {
                fingerprint_bits,
                fingerprint_seed,
                fingerprint_key_inputs,
                stats,
            },
            HyperOutcome::FingerprintComplete {
                fingerprint_bits: expected_bits,
                fingerprint_seed: expected_seed,
                fingerprint_key_inputs: expected_inputs,
                stats: expected_stats,
            },
        ) => {
            assert_eq!(
                (
                    fingerprint_bits,
                    fingerprint_seed,
                    fingerprint_key_inputs,
                    stats
                ),
                (
                    expected_bits,
                    expected_seed,
                    expected_inputs,
                    expected_stats
                )
            );
        }
        (actual, expected) => panic!(
            "spill changed the complete native outcome: actual={actual:?}, expected={expected:?}"
        ),
    }
}
