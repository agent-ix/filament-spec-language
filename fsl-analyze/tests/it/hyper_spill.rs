// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126-AC-34: the hyper product routes use the shared bounded frontier and
//! exact-key spill index without changing canonical results.

use fsl_analyze::model_check::{
    inject_spill_failure_once, FingerprintBits, FingerprintOptions, FingerprintSeed,
    ModelCheckRefusal,
};
use fsl_replay::ModelCheckLimits;
use fsl_semantics::check::HyperForm;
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
    assert_eq!(hp2.clause.form(), Some(&HyperForm::Universal));
    let exact = hp2
        .run_with_search_options(None, None)
        .expect("HP-2 in memory");
    let spilled = hp2
        .run_with_search_options(None, Some(SPILL_CEILING))
        .expect("HP-2 spills its resident stores");
    assert_eq!(spilled, exact);

    let hp3 = World::new(Vault::Secure, false, &STARTS, &opaque(""));
    assert_eq!(hp3.clause.form(), Some(&HyperForm::ForallExistsSafety));
    let exact = hp3
        .run_with_search_options(None, None)
        .expect("HP-3 in memory");
    let spilled = hp3
        .run_with_search_options(None, Some(SPILL_CEILING))
        .expect("HP-3 spills its resident stores");
    assert_eq!(spilled, exact);
}

/// HP-6's projected product keeps exact and same-seed fingerprint settlements
/// stable when both resident stores spill.
#[trace("TC-3245", "FR-126-AC-34")]
#[test]
fn hp6_projected_product_spill_preserves_exact_and_fingerprint_results() {
    let hp6 = World::busy(Vault::Busy, &IDLE, &aligned(&[]));
    assert_eq!(hp6.clause.form(), Some(&HyperForm::ProjectionAligned));
    for selected in [None, Some(fingerprint())] {
        let exact = hp6
            .run_with_search_options(selected, None)
            .expect("HP-6 in memory");
        let spilled = hp6
            .run_with_search_options(selected, Some(SPILL_CEILING))
            .expect("HP-6 spills its resident stores");
        assert_eq!(spilled, exact);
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
    assert_eq!(hp5.clause.form(), Some(&HyperForm::SingleExistential));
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
        assert_eq!(spilled, exact);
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
