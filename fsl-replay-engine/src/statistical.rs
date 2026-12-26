// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-4's result types (FR-189 to FR-191; ADR-024 ST-1, SV-2, RP-1): the
//! method and budgets of a statistical request, each test's result, the
//! verdict, its basis and provenance, and the outcome and refusals of a
//! run.
//!
//! The engine that computes them is `fsl-engine-statistical` (layer A). They
//! live here, in layer 6, because ADR-024 ST-1 places every verdict type the
//! settlement map (`fsl-replay-settle`) and CG read in the replay crates.

pub use self::claim::{
    Coverage, MeasureHorizon, MeasureValue, StatisticalMethod,
};
pub use fsl_replay_base::result::terminal_data::{IdleTailReason, IdleTailUndecided};
pub use self::verdict::{
    ConfidenceRefusal, SampledWitness, StatisticalBasis, StatisticalConfidence,
    StatisticalProvenance, StatisticalVerdict, TestProvenance, TestResult, TraceRange,
    WitnessValue,
};
pub use self::witness::sampled_witness_counterexample;
pub use self::witness::vocabulary::WitnessReader;

pub use fsl_replay_base::limits::statistical_limits::{StatisticalLimit, StatisticalLimits};
pub use fsl_replay_base::model_check::bound::verdict::{
    BoundComparison, Decision, SampledUndefined, UndecidedCause,
};

pub(crate) use fsl_replay_base::statistical::claim;
mod result_reader;
pub(crate) use fsl_replay_base::statistical::verdict;
use fsl_replay_base::statistical::vocabulary;
mod witness;

pub use claim::{ClaimForm, VerdictBound};
pub use fsl_replay_base::limits::statistical_limits::TimedSampling;
pub use result_reader::{
    read_statistical_verdict, verify_statistical_result_bound, StatisticalBoundReadError,
    StatisticalVerdictRead, StatisticalVerdictReadError,
};
pub use vocabulary::{
    OnEachRead, StatisticalOutcome, StatisticalRefusal, StatisticalStop, StatisticalUnsupported,
};
pub use witness::{
    replay_sampled_witness, RecordedReading, SampledParity, SampledWitnessRefusal,
    SampledWitnessReplay, WitnessReadStop, WitnessReading, WitnessReplay,
};

#[cfg(test)]
mod tests {
    use filament_exact::{Integer, Rational};

    use super::*;

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        let bounds = fsl_replay_spine::route::test_bounds();
        let exec = fsl_replay_spine::route::route_exec(&bounds);
        Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            &bounds,
            exec.storage().budget(),
        )
        .expect("ratio")
    }

    #[test]
    fn confidence_parameters_lie_in_the_open_unit_interval() {
        assert!(StatisticalConfidence::new(
            ratio(1, 100),
            ratio(1, 100),
            ratio(1, 100)
        )
        .is_ok());
        assert_eq!(
            StatisticalConfidence::new(ratio(0, 1), ratio(1, 100), ratio(1, 100)),
            Err(ConfidenceRefusal::Alpha)
        );
        assert_eq!(
            StatisticalConfidence::new(ratio(1, 100), ratio(1, 1), ratio(1, 100)),
            Err(ConfidenceRefusal::Beta)
        );
        assert_eq!(
            StatisticalConfidence::new(ratio(1, 100), ratio(1, 100), ratio(3, 2)),
            Err(ConfidenceRefusal::Indifference)
        );
    }

    #[test]
    fn timed_sample_limit_reports_the_caller_configured_value() {
        let configured_steps = 1;
        let limit = StatisticalLimit::MaxSampleSteps {
            value: configured_steps,
        };

        assert_eq!(StatisticalLimits::default().value(limit), configured_steps);
        assert_eq!(limit.as_str(), "max_sample_steps");
        assert_eq!(limit.setting(), "statistical.max_sample_steps");
    }

    #[test]
    fn each_form_admits_exactly_its_methods() {
        let regenerative = StatisticalMethod::Regenerative { min_cycles: 1 };
        for (form, okamoto, sprt, clopper_pearson, regenerates) in [
            (ClaimForm::Probability, true, true, true, false),
            (ClaimForm::Quantile, true, true, true, false),
            (ClaimForm::MeanOfFraction, true, false, false, false),
            (ClaimForm::LongRunFraction, false, false, false, true),
        ] {
            assert_eq!(form.admits(StatisticalMethod::Okamoto), okamoto);
            assert_eq!(form.admits(StatisticalMethod::Sprt), sprt);
            assert_eq!(
                form.admits(StatisticalMethod::ClopperPearson),
                clopper_pearson
            );
            assert_eq!(form.admits(regenerative), regenerates);
        }
        assert_eq!(regenerative.coverage(), Coverage::Asymptotic);
        assert_eq!(StatisticalMethod::Sprt.coverage(), Coverage::FiniteSample);
        assert_eq!(
            StatisticalMethod::ClopperPearson.coverage(),
            Coverage::FiniteSample
        );
    }
}
