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

use crate::context::EvalContext;
use filament_checked::model::expression::ExpressionRecord;
use filament_eval::Evaluation;
use filament_exact::{ObjectReference, Rational, Value};
use fsl_package_base::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;

use super::letters::{classify, Classified};
use super::numbers::Numbers;
use super::observed::HoldsStop;
use super::window::{WindowRead, WindowSource};
use super::{LetterStop, TemporalPosition};
use crate::value::evaluate_over_admitted_environment;

/// The expressions of an aggregate term, each with the `over` object as its
/// one parameter.
#[derive(Clone, Copy, Debug, Default)]
pub struct ObservedWindowExpressions<'a> {
    /// The term's filter, a Boolean; absent admits every position.
    pub filter: Option<&'a ExpressionRecord>,
    /// The term's value expression, a number; read for `sum`, `min`, `max`
    /// and `quantile`.
    pub value: Option<&'a ExpressionRecord>,
    /// The predicate of `fraction holds(P)`, a Boolean.
    pub predicate: Option<&'a ExpressionRecord>,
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
        expression: &ExpressionRecord,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<Value>, LetterStop> {
        let objects = usize::try_from(position.index())
            .ok()
            .and_then(|slot| self.environments.get(slot))
            .ok_or_else(|| {
                crate::temporal::letters::letter_stop(
                    "temporal.observed-window",
                    "position-has-an-environment",
                )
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
            ctx,
        ) {
            Ok(evaluation) => evaluation,
            Err(failure) => {
                if let Some(stop) = crate::temporal::letters::call_stop(&*ctx, &failure) {
                    return Err(stop);
                }
                self.stopped = Some(HoldsStop::Failed(failure));
                return Err(crate::temporal::letters::letter_stop(
                    "temporal.observed-window",
                    "window-expression-call-failed",
                ));
            }
        };
        match classify(&*ctx, evaluation) {
            Classified::Completed(value) => Ok(WindowRead::Defined(value)),
            Classified::Undefined(cause) => Ok(WindowRead::Undefined(cause)),
            Classified::Stopped(record) => Err(LetterStop::Incomplete(record)),
            Classified::FamilyIncomplete(cause) => Err(LetterStop::FamilyIncomplete(cause)),
            Classified::Native(native) => Err(native),
            Classified::Refused(evaluation) => {
                self.stopped = Some(HoldsStop::Refused {
                    at: position,
                    evaluation,
                });
                Err(crate::temporal::letters::letter_stop(
                    "temporal.observed-window",
                    "window-expression-refused",
                ))
            }
        }
    }

    fn boolean(
        &mut self,
        expression: &ExpressionRecord,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        match self.read(expression, position, ctx)? {
            WindowRead::Defined(Value::Boolean(held)) => Ok(WindowRead::Defined(held)),
            WindowRead::Defined(_) => Err(crate::temporal::letters::letter_stop(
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        match self.expressions.filter {
            Some(filter) => self.boolean(filter, position, ctx),
            None => Ok(WindowRead::Defined(true)),
        }
    }

    fn value(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<Rational>, LetterStop> {
        let expression = self.expressions.value.ok_or_else(|| {
            crate::temporal::letters::letter_stop(
                "temporal.observed-window",
                "aggregate-has-a-value-expression",
            )
        })?;
        match self.read(expression, position, ctx)? {
            WindowRead::Defined(Value::Rational(value)) => Ok(WindowRead::Defined(value)),
            WindowRead::Defined(Value::Integer(value)) => Numbers::of(&*ctx)
                .rational(&value)
                .map(WindowRead::Defined)
                .map_err(|stop| LetterStop::of_kernel(&*ctx, stop)),
            WindowRead::Defined(_) => Err(crate::temporal::letters::letter_stop(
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        let expression = self.expressions.predicate.ok_or_else(|| {
            crate::temporal::letters::letter_stop(
                "temporal.observed-window",
                "aggregate-has-a-predicate-expression",
            )
        })?;
        self.boolean(expression, position, ctx)
    }
}
