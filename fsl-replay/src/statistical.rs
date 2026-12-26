// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public statistical replay and settlement paths.

pub use fsl_replay_base::limits::statistical_limits::{
    StatisticalLimit, StatisticalLimits, TimedSampling,
};
pub use fsl_replay_base::model_check::bound::verdict::{BoundComparison, UndecidedCause};
pub use fsl_replay_base::result::terminal_data::{IdleTailReason, IdleTailUndecided};
pub use fsl_replay_base::statistical::claim::{
    ClaimForm, Coverage, MeasureHorizon, MeasureValue, StatisticalMethod, VerdictBound,
};
pub use fsl_replay_base::statistical::settle::vocabulary::{
    NotStatisticalRequest, SubjectLimits,
};
pub use fsl_replay_settle::statistical::settle::StatisticalRecord;
pub use fsl_replay_base::statistical::verdict::{
    ConfidenceRefusal, SampledWitness, StatisticalBasis, StatisticalConfidence,
    StatisticalProvenance, StatisticalVerdict, TestProvenance, TestResult, TraceRange,
    WitnessValue,
};
pub use fsl_replay_base::statistical::vocabulary::{
    OnEachRead, StatisticalOutcome, StatisticalRefusal, StatisticalStop, StatisticalUnsupported,
};
pub use fsl_replay_base::statistical::{Decision, SampledUndefined};
pub use fsl_replay_engine::statistical::{
    read_statistical_verdict, replay_sampled_witness, sampled_witness_counterexample,
    verify_statistical_result_bound, RecordedReading, SampledParity, SampledWitnessRefusal,
    SampledWitnessReplay, StatisticalBoundReadError, StatisticalVerdictRead,
    StatisticalVerdictReadError, WitnessReadStop, WitnessReader, WitnessReading, WitnessReplay,
};
