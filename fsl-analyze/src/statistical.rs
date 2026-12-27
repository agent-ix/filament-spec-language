// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-4 statistical model-checking facade and provider integration (ADR-040).

pub mod provider;

pub use fsl_engine_statistical::statistical::{
    check_sampled, check_statistical, check_statistical_with_sample_backend, manifest,
    reduce_quantile, require_statistical, witness_reader, witness_reader_with_timed_sampling,
    BehaviourSampler, ClaimBound, ClaimRefusal, Comparison, Drawn, MeasureEvent,
    ModelWitnessReader, NegativeWeight, NotAFraction, QuantileComparison, RegenerationWalk, Sample,
    SampleHalt, SampledRequest, StatisticalClaim, StatisticalRequest, TestSubject, UnitFraction,
    WalkStep, Weight, DEFAULT_MAX_WITNESSES,
};
pub(crate) use fsl_engine_statistical::statistical::{
    check_statistical_with_references, StatisticalOutput, StatisticalOutputRefusal,
};
#[cfg(feature = "test-support")]
pub use fsl_engine_statistical::statistical::{
    check_statistical_with_worker_observer, monotone, ModelSampleEvent, Monotone,
};
