// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered EN-1 admission, certificate and counter checks shared by derived items.

use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
use fsl_engine_explicit::model_check::observe_discoveries_for_test;
use fsl_eval::simulation::SubjectTransition;
use fsl_replay::{ModelCheckOutcome, ProofCertificate};

pub(crate) type Discovery = (Vec<u8>, usize, Option<usize>, usize);

thread_local! {
    static DISCOVERIES: std::cell::RefCell<Vec<Discovery>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn capture(key: &[u8], initial: usize, parent: Option<usize>, depth: usize) {
    DISCOVERIES.with(|events| {
        events
            .borrow_mut()
            .push((key.to_vec(), initial, parent, depth))
    });
}

pub(crate) fn observed<T: SubjectTransition>(
    run: impl FnOnce() -> ModelCheckOutcome<T>,
) -> (ModelCheckOutcome<T>, Vec<Discovery>) {
    observe_discoveries_for_test(Some(capture));
    let outcome = run();
    observe_discoveries_for_test(None);
    let ordered = DISCOVERIES.with(|events| events.take());
    assert!(!ordered.is_empty());
    assert_eq!(ordered.len() as u64, outcome.stats().product_states);
    (outcome, ordered)
}

pub(crate) fn assert_clean<T: SubjectTransition>(
    check: impl Fn(Option<FingerprintOptions>, Option<u64>) -> ModelCheckOutcome<T>,
) -> Vec<Discovery> {
    let run = |fp, ceiling| observed(|| check(fp, ceiling));
    let bytes = |outcome: &ModelCheckOutcome<T>| {
        let ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Closure(closure),
            ..
        } = outcome
        else {
            panic!("expected complete closure");
        };
        serde_json::to_vec(closure).unwrap()
    };
    let (exact, order) = run(None, None);
    let (disk, disk_order) = run(None, Some(1024));
    assert_eq!(disk_order, order);
    assert_eq!(disk.stats(), exact.stats());
    assert_eq!(bytes(&disk), bytes(&exact));
    let seed = FingerprintSeed::from_hex(&"af".repeat(32)).unwrap();
    for bits in [FingerprintBits::Bits64, FingerprintBits::Bits128] {
        let seeded = |ceiling| {
            let (result, events) = run(Some(FingerprintOptions { bits, seed }), ceiling);
            assert_eq!(events, order);
            let ModelCheckOutcome::FingerprintComplete {
                fingerprint_bits,
                fingerprint_seed,
                fingerprint_key_inputs,
                stats,
            } = result
            else {
                panic!("a clean seeded search retains a collision bound")
            };
            assert_eq!(fingerprint_bits, bits.get());
            assert_eq!(fingerprint_seed, seed.bytes());
            assert!(fingerprint_key_inputs >= stats.product_states);
            assert_eq!(stats, exact.stats());
            fingerprint_key_inputs
        };
        assert_eq!(seeded(None), seeded(Some(1024)));
    }
    order
}

pub(crate) fn assert_protocol<'a>(
    subject: impl Fn() -> fsl_eval::model_subject::ProtocolSubject<'a>,
    temporal_clock_selections: &'a [fsl_package::TemporalClockSelection],
    item: fsl_replay::ModelCheckItem<'a>,
) {
    use fsl_analyze::model_check::{check_protocol, ProtocolCheckRequest};
    assert_clean(|fingerprint, spill_memory_ceiling_bytes| {
        check_protocol(
            ProtocolCheckRequest {
                fingerprint,
                spill_memory_ceiling_bytes,
                workers: 1,
                temporal_clock_selections,
                subject: subject(),
                item,
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: Default::default(),
                ignore_memory_constraints: false,
            },
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the derived item checks")
    });
}
