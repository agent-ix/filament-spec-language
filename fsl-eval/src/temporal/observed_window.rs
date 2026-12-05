// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-194 (FR-107): the [`WindowSource`] that reads a window aggregate's
//! filter, value and predicate from observed snapshots, the one clause
//! evaluator filling the [`WindowSource`] seam as [`super::observed`] fills
//! [`super::TemporalLetters`].
//!
//! Each position of the trace is the object environment its snapshot
//! admitted. Each expression has one parameter, the object the clause's
//! `over` parameter is bound to, and is read through
//! [`crate::value::CheckedPackageEvaluation::evaluate`]'s expression path with
//! that position's environment, which FR-106 already admitted.

use filament_eval::{Evaluation, FamilyOutcome, FamilyResult};
use filament_exact::{Meter, ObjectReference, Outcome, Rational, Value};
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::source::CheckedExpression;
use ix_trace_rs::implements;

use super::observed::HoldsStop;
use super::window::{WindowRead, WindowSource};
use super::{LetterStop, TemporalPosition, UndefinedCause};
use crate::value::evaluate_over_admitted_environment;

#[implements("FR-090-AC-27")]
fn incomplete_read(
    cause: &dyn filament_semantic_value::incomplete::IncompleteCoded,
    meter: &mut Meter,
) -> Result<WindowRead<Value>, LetterStop> {
    Err(match crate::semantic_incomplete::snapshot(cause, meter) {
        Ok(snapshot) => LetterStop::FamilyIncomplete(snapshot),
        Err(crate::semantic_incomplete::SnapshotFailure::Incomplete(incomplete)) => {
            LetterStop::Incomplete(incomplete)
        }
        Err(crate::semantic_incomplete::SnapshotFailure::Allocation { requested }) => {
            LetterStop::NativeConstruction(crate::simulation::model::ClauseOutcome::Allocation {
                requested,
                location: None,
            })
        }
    })
}

/// The expressions of an aggregate term, each with the `over` object as its
/// one parameter.
#[derive(Clone, Copy, Debug, Default)]
pub struct ObservedWindowExpressions<'a> {
    /// The term's filter, a Boolean; absent admits every position.
    pub filter: Option<&'a CheckedExpression>,
    /// The term's value expression, a number; read for `sum`, `min`, `max`
    /// and `quantile`.
    pub value: Option<&'a CheckedExpression>,
    /// The predicate of `fraction holds(P)`, a Boolean.
    pub predicate: Option<&'a CheckedExpression>,
}

/// A [`WindowSource`] over the object environment of each position of an
/// observed trace.
#[derive(Debug)]
pub struct ObservedWindowSource<'a> {
    package: &'a CheckedPackage,
    environments: &'a [ObjectEnvironment],
    over: &'a ObjectReference,
    expressions: ObservedWindowExpressions<'a>,
    stopped: Option<HoldsStop>,
}

impl<'a> ObservedWindowSource<'a> {
    /// A source reading `expressions` of `package` at position `i` over
    /// `environments[i]`, with `over` the object the clause's `over`
    /// parameter is bound to.
    pub fn new(
        package: &'a CheckedPackage,
        environments: &'a [ObjectEnvironment],
        over: &'a ObjectReference,
        expressions: ObservedWindowExpressions<'a>,
    ) -> Self {
        Self {
            package,
            environments,
            over,
            expressions,
            stopped: None,
        }
    }

    /// Why an expression stopped the run, if one did; the stop's result is
    /// then a fault.
    pub fn stopped(&self) -> Option<&HoldsStop> {
        self.stopped.as_ref()
    }

    /// The outcome of `expression` at `position`.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn read(
        &mut self,
        expression: &CheckedExpression,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<Value>, LetterStop> {
        let objects = usize::try_from(position.index())
            .ok()
            .and_then(|slot| self.environments.get(slot))
            .ok_or_else(|| {
                crate::fault::letter_stop("temporal.observed-window", "position-has-an-environment")
            })?;
        // Each position's environment is the one FR-106 admitted for its
        // snapshot under this package's declarations, so the read does not
        // walk it again at entry (QSL-1565); each attribute read still
        // admits its own slot.
        let evaluation: Evaluation = match evaluate_over_admitted_environment(
            self.package,
            expression,
            vec![Value::Reference(self.over.clone())],
            objects,
            meter,
        ) {
            Ok(evaluation) => evaluation,
            Err(failure) => {
                self.stopped = Some(HoldsStop::Failed(failure));
                return Err(crate::fault::letter_stop(
                    "temporal.observed-window",
                    "window-expression-call-failed",
                ));
            }
        };
        if let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = &evaluation.outcome {
            let outcome = crate::simulation::model::ClauseOutcome::family_refusal(
                cause.as_ref(),
                evaluation.location.as_ref(),
            );
            if outcome.allocation_stop().is_some() {
                return Err(LetterStop::NativeConstruction(outcome));
            }
        }
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => Ok(WindowRead::Defined(value)),
            FamilyOutcome::Evaluated(Outcome::Undefined(undefined)) => {
                Ok(WindowRead::Undefined(UndefinedCause::Kernel(undefined)))
            }
            FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => Ok(
                WindowRead::Undefined(UndefinedCause::Family(cause.undefined_record())),
            ),
            FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => {
                Err(LetterStop::Incomplete(incomplete))
            }
            FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) => {
                incomplete_read(cause.as_ref(), meter)
            }
            FamilyOutcome::Evaluated(Outcome::Refused(_))
            | FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_)) => {
                self.stopped = Some(HoldsStop::Refused {
                    at: position,
                    evaluation,
                });
                Err(crate::fault::letter_stop(
                    "temporal.observed-window",
                    "window-expression-refused",
                ))
            }
            #[cfg(seam_probe_eval_downstream)]
            FamilyOutcome::__SeamProbe => unreachable!("never constructed outside the probe build"),
        }
    }

    fn boolean(
        &mut self,
        expression: &CheckedExpression,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        match self.read(expression, position, meter)? {
            WindowRead::Defined(Value::Boolean(held)) => Ok(WindowRead::Defined(held)),
            WindowRead::Defined(_) => Err(crate::fault::letter_stop(
                "temporal.observed-window",
                "window-condition-boolean",
            )),
            WindowRead::Undefined(cause) => Ok(WindowRead::Undefined(cause)),
            WindowRead::Missing => Ok(WindowRead::Missing),
        }
    }
}

impl WindowSource for ObservedWindowSource<'_> {
    fn admits(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        match self.expressions.filter {
            Some(filter) => self.boolean(filter, position, meter),
            None => Ok(WindowRead::Defined(true)),
        }
    }

    fn value(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<Rational>, LetterStop> {
        let expression = self.expressions.value.ok_or_else(|| {
            crate::fault::letter_stop(
                "temporal.observed-window",
                "aggregate-has-a-value-expression",
            )
        })?;
        match self.read(expression, position, meter)? {
            WindowRead::Defined(Value::Rational(value)) => Ok(WindowRead::Defined(value)),
            WindowRead::Defined(Value::Integer(value)) => {
                Ok(WindowRead::Defined(Rational::from_integer(value)))
            }
            WindowRead::Defined(_) => Err(crate::fault::letter_stop(
                "temporal.observed-window",
                "window-value-is-a-number",
            )),
            WindowRead::Undefined(cause) => Ok(WindowRead::Undefined(cause)),
            WindowRead::Missing => Ok(WindowRead::Missing),
        }
    }

    fn predicate(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        let expression = self.expressions.predicate.ok_or_else(|| {
            crate::fault::letter_stop(
                "temporal.observed-window",
                "aggregate-has-a-predicate-expression",
            )
        })?;
        self.boolean(expression, position, meter)
    }
}

#[cfg(test)]
mod projection_tests {
    use super::*;
    use filament_exact::{LimitKind, ScalarLimits};
    use filament_semantic_value::catalog::projection::{FieldFormatter, ProjectionFailure};
    use filament_semantic_value::catalog::CatalogCode;
    use filament_semantic_value::incomplete::IncompleteCoded;
    use ix_trace_rs::trace;

    #[derive(Debug)]
    struct FieldCause;

    impl IncompleteCoded for FieldCause {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("incomplete_population", "missing-required-artifact")
        }

        fn project_incomplete_fields(
            &self,
            output: &mut FieldFormatter<'_>,
        ) -> Result<Option<()>, ProjectionFailure> {
            output.text("member", "sender")?;
            Ok(Some(()))
        }
    }

    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    #[test]
    fn observed_window_snapshot_preserves_funded_fields() {
        let mut meter = Meter::new(crate::test_support::scalar_limits());
        let Err(LetterStop::FamilyIncomplete(snapshot)) = incomplete_read(&FieldCause, &mut meter)
        else {
            panic!("funded window projection preserves the incomplete fields");
        };
        assert_eq!(
            snapshot.fields,
            Some([("member".to_owned(), "sender".to_owned())].into())
        );
        assert!(meter.consumed(LimitKind::ProjectionBytes) > 0);
    }

    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    #[test]
    fn observed_window_projection_exhaustion_stays_typed() {
        let mut meter = Meter::new(ScalarLimits {
            projection_bytes: 0,
            ..crate::test_support::scalar_limits()
        });
        let Err(LetterStop::Incomplete(incomplete)) = incomplete_read(&FieldCause, &mut meter)
        else {
            panic!("window projection exhaustion remains typed");
        };
        assert_eq!(incomplete.limit_kind, LimitKind::ProjectionBytes);
        assert_eq!(incomplete.limit, 0);
    }
}
