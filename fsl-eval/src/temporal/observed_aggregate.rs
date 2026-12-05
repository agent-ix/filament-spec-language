// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-194 "Evaluation": the [`WindowSource`] that reads a window aggregate's
//! filter, value and predicate from record samples, one per represented
//! position, with the clause's subject (and trigger) binder bound to the
//! sample and each fixed capture after it. The finite-window route reads a
//! duration window against the trace's time stamps through it.

use filament_eval::{Evaluation, FamilyOutcome, FamilyResult};
use filament_exact::{Meter, Outcome, Rational, Value};
use fsl_package::CheckedPackage;
use fsl_semantics::source::{CheckedAggregateConditionsRef, CheckedNode, StatePredicate};
use ix_trace_rs::implements;

use super::window::{WindowRead, WindowSource};
use super::{LetterStop, TemporalPosition, UndefinedCause};

/// One checked expression as a state predicate of the clause evaluator.
pub(super) struct Expression<'n> {
    pub(super) body: CheckedNode<'n>,
    pub(super) slots: usize,
}

impl StatePredicate for Expression<'_> {
    fn body(&self) -> Option<CheckedNode<'_>> {
        Some(self.body)
    }

    fn slots(&self) -> usize {
        self.slots
    }
}

/// What reading one expression gave.
pub(super) enum Reading {
    Defined(Value),
    Undefined(UndefinedCause),
}

/// Evaluate `expression` with `bindings` bound after the clause's `over`
/// parameter. A refused or failed evaluation is returned whole in
/// `refusal`; the run then stops.
#[implements("FR-063-AC-7")]
pub(super) fn read(
    package: &CheckedPackage,
    expression: (CheckedNode<'_>, usize),
    bindings: Vec<Value>,
    refusal: &mut Option<filament_eval::Evaluation>,
    meter: &mut Meter,
) -> Result<Reading, LetterStop> {
    let (body, slots) = expression;
    let evaluation = evaluate_expression(package, &Expression { body, slots }, bindings, meter)?;
    reading(evaluation, refusal, meter)
}

/// Preserve the same whole outcome for source and admitted-package expressions.
#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-063-AC-7", "FR-531-AC-76")]
#[implements("FR-090-AC-27")]
pub(super) fn reading(
    evaluation: filament_eval::Evaluation,
    refusal: &mut Option<filament_eval::Evaluation>,
    meter: &mut Meter,
) -> Result<Reading, LetterStop> {
    if let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = &evaluation.outcome {
        let outcome = crate::simulation::model::ClauseOutcome::family_refusal(
            cause.as_ref(),
            evaluation.location.as_ref(),
        );
        if outcome.allocation_stop().is_some() {
            return Err(LetterStop::NativeConstruction(outcome));
        }
    }
    if matches!(
        evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Refused(_))
            | FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))
    ) {
        refusal.get_or_insert(evaluation);
        return Err(LetterStop::Refused);
    }
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => Ok(Reading::Defined(value)),
        FamilyOutcome::Evaluated(Outcome::Undefined(undefined)) => {
            Ok(Reading::Undefined(UndefinedCause::Kernel(undefined)))
        }
        FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => {
            Err(LetterStop::Incomplete(incomplete))
        }
        FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) => Err(
            match crate::semantic_incomplete::snapshot(cause.as_ref(), meter) {
                Ok(snapshot) => LetterStop::FamilyIncomplete(snapshot),
                Err(crate::semantic_incomplete::SnapshotFailure::Incomplete(incomplete)) => {
                    LetterStop::Incomplete(incomplete)
                }
                Err(crate::semantic_incomplete::SnapshotFailure::Allocation { requested }) => {
                    LetterStop::NativeConstruction(
                        crate::simulation::model::ClauseOutcome::Allocation {
                            requested,
                            location: None,
                        },
                    )
                }
            },
        ),
        FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => Ok(Reading::Undefined(
            UndefinedCause::Family(cause.undefined_record()),
        )),
        FamilyOutcome::Evaluated(Outcome::Refused(_))
        | FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_)) => Err(LetterStop::Refused),
        #[cfg(seam_probe_eval_downstream)]
        FamilyOutcome::__SeamProbe => unreachable!("never constructed outside the probe build"),
    }
}

fn evaluate_expression(
    package: &CheckedPackage,
    predicate: &Expression<'_>,
    bindings: Vec<Value>,
    meter: &mut Meter,
) -> Result<filament_eval::Evaluation, LetterStop> {
    let environment = Default::default();
    crate::value::evaluate_state_predicate_with(
        package,
        predicate,
        &environment,
        None,
        bindings,
        meter,
    )
    .map_err(|_| {
        crate::fault::letter_stop("temporal.observed-aggregate", "aggregate-expression-call")
    })
}

/// The magnitude of a numeric value: an integer, a rational or a quantity
/// (its magnitude, in the unit the checker converted the threshold into).
pub(super) fn magnitude(value: Value) -> Result<Rational, LetterStop> {
    match value {
        Value::Integer(value) => Ok(Rational::from_integer(value)),
        Value::Rational(value) => Ok(value),
        Value::Quantity(quantity) => Ok(quantity.magnitude().clone()),
        _ => Err(crate::fault::letter_stop(
            "temporal.observed-aggregate",
            "aggregate-value-is-number",
        )),
    }
}

/// The record samples a window reads: listed, or held by value on a carried
/// clause state's tape (FR-820).
#[derive(Clone, Copy)]
pub(super) enum Held<'a> {
    Listed(&'a [Value]),
    Tape(&'a super::tape::LetterTape),
}

impl<'a> Held<'a> {
    /// The sample at `slot`; a position the tape read into a letter holds none.
    pub(super) fn get(self, slot: usize) -> Option<&'a Value> {
        match self {
            Self::Listed(samples) => samples.get(slot),
            Self::Tape(tape) => match tape.entries().get(slot)? {
                super::tape::TapeEntry::Held(sample)
                | super::tape::TapeEntry::Anchored(sample, _) => Some(sample),
                super::tape::TapeEntry::Read(_) | super::tape::TapeEntry::Object(_) => None,
            },
        }
    }
}

/// A [`WindowSource`] over the record samples of a trace.
pub(super) struct SampleWindowSource<'a> {
    pub(super) package: &'a CheckedPackage,
    pub(super) expressions: CheckedAggregateConditionsRef<'a>,
    pub(super) samples: Held<'a>,
    /// Whether the clause has a trigger binder, bound to the sample too.
    pub(super) trigger: bool,
    /// The captures the activation fixed.
    pub(super) captures: &'a [Value],
    /// The `(position, atom)` valuations absent from the admitted observations,
    /// and the aggregate atom this source reads: a window member whose
    /// observation holds no valuation for the atom reads as missing (FR-194-AC-17).
    pub(super) absent: &'a [(u64, u64)],
    pub(super) atom: u64,
    /// The first refused evaluation, kept whole.
    pub(super) refused: Option<filament_eval::Evaluation>,
}

impl SampleWindowSource<'_> {
    fn read(
        &mut self,
        expression: Option<(CheckedNode<'_>, usize)>,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<Value>, LetterStop> {
        let expression = expression.ok_or_else(|| {
            crate::fault::letter_stop(
                "temporal.observed-aggregate",
                "aggregate-expression-present",
            )
        })?;
        if self.absent.contains(&(position.index(), self.atom)) {
            return Ok(WindowRead::Missing);
        }
        let Some(sample) = usize::try_from(position.index())
            .ok()
            .and_then(|slot| self.samples.get(slot))
        else {
            return Ok(WindowRead::Missing);
        };
        let mut bindings = vec![sample.clone()];
        if self.trigger {
            bindings.push(sample.clone());
        }
        bindings.extend(self.captures.iter().cloned());
        Ok(
            match read(self.package, expression, bindings, &mut self.refused, meter)? {
                Reading::Defined(value) => WindowRead::Defined(value),
                Reading::Undefined(cause) => WindowRead::Undefined(cause),
            },
        )
    }

    fn boolean(
        &mut self,
        expression: Option<(CheckedNode<'_>, usize)>,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        match self.read(expression, position, meter)? {
            WindowRead::Defined(Value::Boolean(held)) => Ok(WindowRead::Defined(held)),
            WindowRead::Defined(_) => Err(crate::fault::letter_stop(
                "temporal.observed-aggregate",
                "aggregate-condition-is-boolean",
            )),
            WindowRead::Undefined(cause) => Ok(WindowRead::Undefined(cause)),
            WindowRead::Missing => Ok(WindowRead::Missing),
        }
    }
}

impl WindowSource for SampleWindowSource<'_> {
    fn admits(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        match self.expressions.filter {
            None => Ok(WindowRead::Defined(true)),
            filter => self.boolean(filter, position, meter),
        }
    }

    fn value(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<Rational>, LetterStop> {
        let expression = self.expressions.value;
        match self.read(expression, position, meter)? {
            WindowRead::Defined(value) => Ok(WindowRead::Defined(magnitude(value)?)),
            WindowRead::Undefined(cause) => Ok(WindowRead::Undefined(cause)),
            WindowRead::Missing => Ok(WindowRead::Missing),
        }
    }

    fn predicate(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        let expression = self.expressions.predicate;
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

    fn evaluation() -> Evaluation {
        Evaluation {
            outcome: FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(Box::new(FieldCause))),
            location: None,
            losses: Vec::new(),
            frame_depth: 0,
            peak_live_occurrences: 0,
        }
    }

    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    #[test]
    fn aggregate_condition_snapshot_preserves_funded_fields() {
        let mut meter = Meter::new(crate::test_support::scalar_limits());
        let result = reading(evaluation(), &mut None, &mut meter);
        let Err(LetterStop::FamilyIncomplete(snapshot)) = result else {
            panic!("funded aggregate projection preserves the incomplete fields");
        };
        assert_eq!(
            snapshot.fields,
            Some([("member".to_owned(), "sender".to_owned())].into())
        );
        assert!(meter.consumed(LimitKind::ProjectionBytes) > 0);
    }

    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    #[test]
    fn aggregate_condition_projection_exhaustion_stays_typed() {
        let mut meter = Meter::new(ScalarLimits {
            projection_bytes: 0,
            ..crate::test_support::scalar_limits()
        });
        let result = reading(evaluation(), &mut None, &mut meter);
        let Err(LetterStop::Incomplete(incomplete)) = result else {
            panic!("projection exhaustion remains the typed meter incomplete");
        };
        assert_eq!(incomplete.limit_kind, LimitKind::ProjectionBytes);
        assert_eq!(incomplete.limit, 0);
    }
}
