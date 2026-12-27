// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;

struct Buffered {
    order: &'static [u64],
}

impl BehaviourSampler for Buffered {
    type Walk = NoWalk;

    fn sample_batch_width(&self) -> usize {
        3
    }

    fn sample(&mut self, _test: &TestSubject, _seed: u64, trace: u64) -> Result<Drawn, SampleHalt> {
        Ok(Drawn {
            sample: if trace == 0 {
                undefined_at(0)
            } else {
                Sample::Event(true)
            },
            steps: Vec::new(),
            end: None,
        })
    }

    fn sample_batch(
        &mut self,
        test: &TestSubject,
        seed: u64,
        _traces: &[u64],
    ) -> Vec<(u64, Result<Drawn, SampleHalt>)> {
        self.order
            .iter()
            .map(|&trace| (trace, self.sample(test, seed, trace)))
            .collect()
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> Self::Walk {
        NoWalk
    }
}

const MALFORMED: [&[u64]; 4] = [&[0, 1, 1], &[0, 1], &[0, 1, 3], &[0, 1, 2, 3]];

#[trace("FR-1073-AC-3")]
#[test]
fn malformed_buffer_never_reaches_the_receiver() {
    let tests = one_test();
    let cancel = Cancel::new();
    for order in MALFORMED {
        let mut sampler = Buffered { order };
        let mut received = Vec::new();
        sampler.sample_batch_with(&tests[0], 7, &[0, 1, 2], &cancel, &mut |trace, _| {
            received.push(trace);
            false
        });
        assert!(received.is_empty(), "returned traces {order:?}");
    }
}

#[trace("FR-1073-AC-1", "FR-1073-AC-3")]
#[test]
fn malformed_suffix_cannot_publish_an_early_fixed_sample_decision() {
    let claim = half_claim();
    let tests = one_test();
    let sampler = sampler_ref();
    let request = || SampledRequest {
        workers: 3,
        ..request(&claim, &tests, StatisticalMethod::Okamoto, &sampler)
    };

    let valid = completed(run(request(), &mut Buffered { order: &[2, 1, 0] }));
    assert_eq!(valid.decision, Decision::Rejected);
    assert_eq!(valid.basis.draws, 1);
    assert_eq!(valid.tests[0].undefined.as_ref().unwrap().trace, 0);

    for order in MALFORMED {
        let refused = check_sampled(request(), &mut Buffered { order }, &num());
        assert!(
            matches!(refused, Err(StatisticalRefusal::Internal(fault))
                if fault.invariant() == "worker-batch-omitted-a-trace"),
            "returned traces {order:?}"
        );
    }
}
