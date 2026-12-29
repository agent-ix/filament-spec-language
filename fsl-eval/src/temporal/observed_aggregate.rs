// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-194 "Evaluation": the [`WindowSource`] that reads a window aggregate's
//! filter, value and predicate from record samples, one per represented
//! position, with the clause's subject (and trigger) binder bound to the
//! sample and each fixed capture after it. The finite-window route reads a
//! duration window against the trace's time stamps through it.

use crate::context::EvalContext;
use filament_checked::model::state_graph::StatePredicate;
use filament_checked::model::temporal::CheckedAggregateConditionsRef;
use filament_checked::CheckedNode;
use filament_exact::{Rational, Value};
use fsl_package_base::CheckedPackage;
use ix_trace_rs::implements;

use super::letters::{classify, copy_value, copy_values, Classified};
use super::numbers::Numbers;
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
#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-063-AC-7")]
pub(super) fn read(
    package: &CheckedPackage,
    expression: (CheckedNode<'_>, usize),
    bindings: Vec<Value>,
    refusal: &mut Option<filament_eval::Evaluation>,
    ctx: &mut EvalContext<'_>,
) -> Result<Reading, LetterStop> {
    let (body, slots) = expression;
    let evaluation = evaluate_expression(package, &Expression { body, slots }, bindings, ctx)?;
    reading(ctx, evaluation, refusal)
}

/// Preserve the same whole outcome for source and admitted-package expressions.
#[implements("FR-063-AC-7", "FR-531-AC-76")]
#[deny(clippy::wildcard_enum_match_arm)]
pub(super) fn reading(
    ctx: &EvalContext<'_>,
    evaluation: filament_eval::Evaluation,
    refusal: &mut Option<filament_eval::Evaluation>,
) -> Result<Reading, LetterStop> {
    match classify(ctx, evaluation) {
        Classified::Completed(value) => Ok(Reading::Defined(value)),
        Classified::Undefined(cause) => Ok(Reading::Undefined(cause)),
        Classified::Stopped(record) => Err(LetterStop::Incomplete(record)),
        Classified::FamilyIncomplete(cause) => Err(LetterStop::FamilyIncomplete(cause)),
        Classified::Native(stop) => Err(stop),
        Classified::Refused(evaluation) => {
            refusal.get_or_insert(evaluation);
            Err(LetterStop::Refused)
        }
    }
}

fn evaluate_expression(
    package: &CheckedPackage,
    predicate: &Expression<'_>,
    bindings: Vec<Value>,
    ctx: &mut EvalContext<'_>,
) -> Result<filament_eval::Evaluation, LetterStop> {
    let environment = Default::default();
    crate::value::evaluate_state_predicate_with(
        package,
        predicate,
        &environment,
        None,
        bindings,
        ctx,
    )
    .map_err(|_| {
        crate::temporal::letters::letter_stop(
            "temporal.observed-aggregate",
            "aggregate-expression-call",
        )
    })
}

/// The magnitude of a numeric value: an integer, a rational or a quantity
/// (its magnitude, in the unit the checker converted the threshold into).
pub(super) fn magnitude(ctx: &EvalContext<'_>, value: Value) -> Result<Rational, LetterStop> {
    match value {
        Value::Integer(value) => Numbers::of(ctx)
            .rational(&value)
            .map_err(|stop| LetterStop::of_kernel(ctx, stop)),
        Value::Rational(value) => Ok(value),
        Value::Quantity(quantity) => Numbers::of(ctx)
            .copy(quantity.magnitude())
            .map_err(|stop| LetterStop::of_kernel(ctx, stop)),
        _ => Err(crate::temporal::letters::letter_stop(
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
    Tape(&'a dyn super::tape::TapeReadView),
}

impl<'a> Held<'a> {
    /// The sample at `slot`; a position the tape read into a letter holds none.
    pub(super) fn get(self, slot: usize) -> Option<&'a Value> {
        match self {
            Self::Listed(samples) => samples.get(slot),
            Self::Tape(tape) => match tape.entry(u64::try_from(slot).ok()?)? {
                super::tape::TapeEntry::Held(sample)
                | super::tape::TapeEntry::Anchored(sample, _) => Some(sample),
                super::tape::TapeEntry::Read(_)
                | super::tape::TapeEntry::Object(_)
                | super::tape::TapeEntry::ObjectSlot(_) => None,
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<Value>, LetterStop> {
        let expression = expression.ok_or_else(|| {
            crate::temporal::letters::letter_stop(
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
        let mut bindings = vec![copy_value(&*ctx, sample)?];
        if self.trigger {
            bindings.push(copy_value(&*ctx, sample)?);
        }
        bindings.extend(copy_values(&*ctx, self.captures)?);
        Ok(
            match read(self.package, expression, bindings, &mut self.refused, ctx)? {
                Reading::Defined(value) => WindowRead::Defined(value),
                Reading::Undefined(cause) => WindowRead::Undefined(cause),
            },
        )
    }

    fn boolean(
        &mut self,
        expression: Option<(CheckedNode<'_>, usize)>,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        match self.read(expression, position, ctx)? {
            WindowRead::Defined(Value::Boolean(held)) => Ok(WindowRead::Defined(held)),
            WindowRead::Defined(_) => Err(crate::temporal::letters::letter_stop(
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        match self.expressions.filter {
            None => Ok(WindowRead::Defined(true)),
            filter => self.boolean(filter, position, ctx),
        }
    }

    fn value(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<Rational>, LetterStop> {
        let expression = self.expressions.value;
        match self.read(expression, position, ctx)? {
            WindowRead::Defined(value) => Ok(WindowRead::Defined(magnitude(&*ctx, value)?)),
            WindowRead::Undefined(cause) => Ok(WindowRead::Undefined(cause)),
            WindowRead::Missing => Ok(WindowRead::Missing),
        }
    }

    fn predicate(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        let expression = self.expressions.predicate;
        self.boolean(expression, position, ctx)
    }
}
