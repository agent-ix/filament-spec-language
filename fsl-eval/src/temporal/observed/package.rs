// SPDX-License-Identifier: AGPL-3.0-or-later
//! Package-backed observed temporal evaluation and valuation.

use super::*;
use crate::context::EvalContext;
use crate::temporal::window::TermError;

/// [`evaluate_observed_timed`] for a clause a checked package carries: its
/// atoms and guard read through the package's own evaluator `evaluator`, the
/// clause from its package form `clause`, whose node is `key`. A clause with
/// captures is not read.
pub fn evaluate_package_timed(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    timing: (Vec<Rational>, Option<(u64, Rational)>, Option<Rational>),
    ctx: &mut EvalContext<'_>,
) -> ObservedRun {
    evaluate_package_timed_with_context(evaluator, clause, key, positions, timing, ctx, None)
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_package_timed_for_use(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    timing: (Vec<Rational>, Option<(u64, Rational)>, Option<Rational>),
    ctx: &mut EvalContext<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    native_budget: &std::sync::Mutex<filament_contract_model::NativeJoinBudget>,
) -> ObservedRun {
    evaluate_package_timed_with_context(
        evaluator,
        clause,
        key,
        positions,
        timing,
        ctx,
        Some(PackageUseContext {
            claim,
            budget: native_budget,
        }),
    )
}

fn evaluate_package_timed_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    (stamps, loop_start, through): (Vec<Rational>, Option<(u64, Rational)>, Option<Rational>),
    ctx: &mut EvalContext<'_>,
    context: Option<PackageUseContext<'_>>,
) -> ObservedRun {
    let shape = timed_shape(&stamps, loop_start.as_ref());
    let mut letters = PackageLetters {
        aggregates: None,
        context,
        evaluator,
        clause,
        key,
        positions,
        timestamped_trace: None,
        absent: &[],
        trace: shape,
        empty: ObjectEnvironment::default(),
        stopped: None,
        undefined: None,
        activated: false,
        fixed: BTreeMap::new(),
        active: None,
    };
    let closed = loop_start.is_some() || through.is_some();
    let result = timed_result(clause, &mut letters, (stamps, loop_start, through), ctx);
    let stopped = match (letters.stopped, &result) {
        (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
        (stopped, _) => stopped,
    };
    let inactive = closed
        && matches!(clause.activation(), Activation::Each { guarded: true })
        && matches!(result, Ok(TemporalOutcome::Holds))
        && !letters.activated;
    ObservedRun {
        inactive,
        result,
        stopped,
        undefined: letters.undefined,
        decisive: None,
        captures: Vec::new(),
    }
}

/// The `holds` atoms and `on each` guard of a clause a checked package
/// carries, read at the positions of an observed trace through the package's
/// own evaluator.
#[derive(Clone, Copy)]
struct PackageUseContext<'a> {
    claim: &'a filament_semantic_value::provenance::OccurrenceKey,
    budget: &'a std::sync::Mutex<filament_contract_model::NativeJoinBudget>,
}

fn package_reading(
    ctx: &EvalContext<'_>,
    stopped: &mut Option<HoldsStop>,
    position: TemporalPosition,
    evaluation: Result<Evaluation, CallFailure>,
    codes: [&'static str; 2],
    slot: Option<filament_contract_model::CheckedUseLocationSlot>,
) -> Result<AtomReading, LetterStop> {
    let result = ObservedLetters::reading(ctx, stopped, position, evaluation, codes);
    if result.is_err() {
        if let Some(slot) = slot {
            *stopped = match stopped.take() {
                Some(HoldsStop::Refused { at, evaluation }) => Some(HoldsStop::RefusedUse {
                    at,
                    evaluation,
                    slot,
                }),
                Some(HoldsStop::Failed(failure)) => Some(HoldsStop::FailedUse { failure, slot }),
                original => original,
            };
        }
    }
    result
}

struct PackageLetters<'a> {
    aggregates: Option<(
        &'a BTreeMap<usize, filament_checked::model::temporal::CheckedAggregate>,
        u64,
    )>,
    context: Option<PackageUseContext<'a>>,
    evaluator: &'a dyn crate::simulation::model::ModelEvaluator,
    clause: &'a filament_checked::model::temporal::CheckedTemporalClause,
    key: &'a filament_exact::NodeKey,
    positions: PackagePositions<'a>,
    /// Timestamped sample trace used to build duration aggregate windows.
    /// Position windows continue to use their position count directly.
    timestamped_trace: Option<&'a TimestampedTrace>,
    /// Aggregate atom valuations missing at a represented position.
    absent: &'a [(u64, u64)],
    activated: bool,
    trace: TemporalTrace,
    /// The environment a sample position reads: it holds no object.
    empty: ObjectEnvironment,
    stopped: Option<HoldsStop>,
    /// The first undefined reading, at the earliest position read.
    undefined: Option<FirstUndefined>,
    /// Captures fixed by each activation.
    fixed: BTreeMap<u64, Vec<Value>>,
    /// The activation whose capture values the current atom reads.
    active: Option<u64>,
}

impl NoteUndefined for PackageLetters<'_> {
    fn note_undefined(
        &mut self,
        locus: ObservedLocus,
        position: TemporalPosition,
        cause: &UndefinedCause,
    ) {
        keep_first_undefined(&mut self.undefined, || locus, position, cause);
    }
}

impl PackageLetters<'_> {
    #[implements("FR-531-AC-76")]
    fn aggregate_component(
        &mut self,
        slot: filament_contract_model::CheckedUseLocationSlot,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<observed_aggregate::Reading>, LetterStop> {
        let (objects, over) = self.subject(position, &*ctx)?;
        let captures = self.active_captures()?;
        let evaluated = match self.context {
            Some(context) => {
                let mut budget = context.budget.lock().map_err(|_| {
                    LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "native-join-budget-lock",
                    ))
                })?;
                self.evaluator.evaluate_aggregate_component(
                    self.key,
                    &slot,
                    over,
                    captures,
                    objects,
                    ctx,
                    Some((context.claim, &mut budget)),
                )
            }
            None => self
                .evaluator
                .evaluate_aggregate_component(self.key, &slot, over, captures, objects, ctx, None),
        };
        let evaluation = match evaluated {
            Ok(Some(evaluation)) => evaluation,
            Ok(None) => return Ok(None),
            Err(crate::value::TemporalUseFailure::Use(failure)) => {
                self.stopped = Some(HoldsStop::UseAt { failure, slot });
                return Err(LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "consuming-use-stopped",
                )));
            }
            Err(crate::value::TemporalUseFailure::Call(failure)) => {
                self.stopped = Some(if self.context.is_some() {
                    HoldsStop::FailedUse { failure, slot }
                } else {
                    HoldsStop::Failed(failure)
                });
                return Err(LetterStop::Refused);
            }
        };
        let mut refused = None;
        let reading = observed_aggregate::reading(&*ctx, evaluation, &mut refused);
        if let Some(evaluation) = refused {
            self.stopped = Some(if self.context.is_some() {
                HoldsStop::RefusedUse {
                    at: position,
                    evaluation,
                    slot,
                }
            } else {
                HoldsStop::Refused {
                    at: position,
                    evaluation,
                }
            });
        }
        reading.map(Some)
    }

    #[implements("FR-531-AC-76")]
    fn aggregate(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        // The window dispatches the context for each position it visits.
        let mut visit = |_ctx: &mut EvalContext<'_>| Ok(());
        match self.aggregate_valuation(atom, position, ctx, &mut visit)? {
            Valuation::True => Ok(AtomReading::True),
            Valuation::False => Ok(AtomReading::False),
            Valuation::Undefined(cause) => Ok(AtomReading::Undefined(cause)),
            Valuation::Missing => Err(LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "aggregate-sample-is-present",
            ))),
        }
    }

    #[implements(
        "FR-531-AC-76",
        "FR-531-AC-78",
        "FR-531-AC-81",
        "FR-531-AC-82",
        "FR-531-AC-83"
    )]
    fn aggregate_valuation(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
        visit: &mut dyn FnMut(&mut EvalContext<'_>) -> Result<(), LetterStop>,
    ) -> Result<Valuation, LetterStop> {
        let fault = |name| LetterStop::Fault(InternalFault::new("temporal.observed", name));
        let (aggregates, max_window_values) = self
            .aggregates
            .ok_or_else(|| fault("aggregate-facts-retained"))?;
        let checked = aggregates
            .get(&atom.index())
            .ok_or_else(|| fault("aggregate-facts-retained"))?;
        let formula_ordinal =
            u64::try_from(atom.index()).map_err(|_| fault("raw-formula-position-fits"))?;
        let threshold = match self.aggregate_component(
            filament_contract_model::CheckedUseLocationSlot::AggregateThreshold { formula_ordinal },
            position,
            ctx,
        )? {
            Some(observed_aggregate::Reading::Defined(value)) => {
                observed_aggregate::magnitude(&*ctx, value)?
            }
            Some(observed_aggregate::Reading::Undefined(cause)) => {
                return Ok(Valuation::Undefined(cause))
            }
            None => return Err(fault("aggregate-threshold-present")),
        };
        let TemporalTrace::Finite { len } = self.trace else {
            return Err(fault("aggregate-reads-finite-samples"));
        };
        let window_trace = match &checked.window() {
            AggregateWindow::Positions { .. } => WindowTrace::positions(len),
            AggregateWindow::Duration(_) => self
                .timestamped_trace
                .ok_or_else(|| fault("duration-aggregate-has-timestamped-trace"))?
                .timed_window_trace(&*ctx)
                .map_err(|_| fault("duration-aggregate-timestamps-are-ordered"))?,
        };
        let aggregate = AggregateAtom::of_checked(checked, threshold, ctx.bounds(), ctx.builder())
            .map_err(|error| match error {
                TermError::Stopped(stop) => LetterStop::of_kernel(&*ctx, stop),
                TermError::Refused(_) => fault("checked-aggregate-term-is-valid"),
            })?;
        let reading = aggregate.evaluate_valuation_with_visits(
            &window_trace,
            &mut PackageAggregateSource {
                letters: self,
                formula_ordinal,
            },
            max_window_values,
            position,
            ctx,
            visit,
        )?;
        if let Valuation::Undefined(cause) = &reading {
            if !matches!(cause, UndefinedCause::InsufficientData(_)) {
                keep_first_undefined(
                    &mut self.undefined,
                    || ObservedLocus::Atom(atom),
                    position,
                    cause,
                );
            }
        }
        Ok(reading)
    }

    /// The environment position `position` observes and the value its `over`
    /// parameter takes there: the record sample at its represented slot.
    fn subject(
        &self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(&ObjectEnvironment, Value), LetterStop> {
        let slot = represented_slot(self.trace, position.index());
        let found = match self.positions {
            PackagePositions::Objects { environments, over } => slot
                .and_then(|slot| environments.get(slot))
                .map(|environment| (environment, Value::Reference(over.clone()))),
            PackagePositions::Samples(samples) => slot
                .and_then(|slot| samples.get(slot))
                .map(|sample| copy_value(ctx, sample).map(|sample| (&self.empty, sample)))
                .transpose()?,
        };
        found.ok_or_else(|| {
            LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "position-has-an-environment",
            ))
        })
    }
}

struct PackageAggregateSource<'a, 'p> {
    letters: &'a mut PackageLetters<'p>,
    formula_ordinal: u64,
}

impl PackageAggregateSource<'_, '_> {
    #[implements("FR-194-AC-17", "FR-531-AC-76", "FR-531-AC-77")]
    fn boolean(
        &mut self,
        slot: filament_contract_model::CheckedUseLocationSlot,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<WindowRead<bool>>, LetterStop> {
        if self
            .letters
            .absent
            .contains(&(position.index(), self.formula_ordinal))
        {
            return Ok(Some(WindowRead::Missing));
        }
        match self.letters.aggregate_component(slot, position, ctx)? {
            Some(observed_aggregate::Reading::Defined(Value::Boolean(value))) => {
                Ok(Some(WindowRead::Defined(value)))
            }
            Some(observed_aggregate::Reading::Undefined(cause)) => {
                Ok(Some(WindowRead::Undefined(cause)))
            }
            None => Ok(None),
            _ => Err(LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "aggregate-condition-is-boolean",
            ))),
        }
    }
}

impl WindowSource for PackageAggregateSource<'_, '_> {
    #[implements("FR-531-AC-76", "FR-531-AC-77")]
    fn admits(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        Ok(self
            .boolean(
                filament_contract_model::CheckedUseLocationSlot::AggregateFilter {
                    formula_ordinal: self.formula_ordinal,
                },
                position,
                ctx,
            )?
            .unwrap_or(WindowRead::Defined(true)))
    }
    #[implements("FR-194-AC-17", "FR-531-AC-77")]
    fn value(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<Rational>, LetterStop> {
        if self
            .letters
            .absent
            .contains(&(position.index(), self.formula_ordinal))
        {
            return Ok(WindowRead::Missing);
        }
        match self.letters.aggregate_component(
            filament_contract_model::CheckedUseLocationSlot::AggregateValue {
                formula_ordinal: self.formula_ordinal,
            },
            position,
            ctx,
        )? {
            Some(observed_aggregate::Reading::Defined(value)) => Ok(WindowRead::Defined(
                observed_aggregate::magnitude(&*ctx, value)?,
            )),
            Some(observed_aggregate::Reading::Undefined(cause)) => Ok(WindowRead::Undefined(cause)),
            None => Err(LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "aggregate-value-present",
            ))),
        }
    }
    #[implements("FR-531-AC-77")]
    fn predicate(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        self.boolean(
            filament_contract_model::CheckedUseLocationSlot::AggregatePredicate {
                formula_ordinal: self.formula_ordinal,
            },
            position,
            ctx,
        )?
        .ok_or_else(|| {
            LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "aggregate-predicate-present",
            ))
        })
    }
}

impl TemporalLetters for PackageLetters<'_> {
    #[implements("FSpec-FR-370-AC-23")]
    fn begin_position(
        &mut self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(), LetterStop> {
        let PackagePositions::Objects { environments, .. } = self.positions else {
            return Ok(());
        };
        let objects = represented_slot(self.trace, position.index())
            .and_then(|slot| environments.get(slot))
            .ok_or_else(|| {
                InternalFault::new("temporal.observed", "position-has-an-environment")
            })?;
        check_position_population(
            self.evaluator,
            self.clause,
            self.key,
            self.context.map(|context| context.claim),
            objects,
            position,
            &mut self.stopped,
            ctx,
        )
    }

    #[implements("FR-531-AC-76")]
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        if matches!(
            self.clause.formula().nodes().get(atom.index()),
            Some(FormulaNode::Aggregate)
        ) {
            return self.aggregate(atom, position, ctx);
        }
        let (objects, over) = self.subject(position, &*ctx)?;
        let consuming_slot = filament_contract_model::CheckedUseLocationSlot::Holds {
            formula_ordinal: u64::try_from(atom.index()).map_err(|_| {
                LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "raw-formula-position-fits",
                ))
            })?,
        };
        let named = crate::value::HoldsAtom {
            clause: self.key.clone(),
            position: atom.index(),
        };
        let captures = self.active_captures()?;
        let evaluation = if let Some(context) = self.context {
            let mut budget = context.budget.lock().map_err(|_| {
                LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "native-join-budget-lock",
                ))
            })?;
            match self.evaluator.evaluate_holds_for_use(
                &named,
                over,
                captures,
                objects,
                ctx,
                context.claim,
                &mut budget,
            ) {
                Ok(evaluation) => Ok(evaluation),
                Err(crate::value::TemporalUseFailure::Call(failure)) => Err(failure),
                Err(crate::value::TemporalUseFailure::Use(failure)) => {
                    self.stopped = Some(HoldsStop::UseAt {
                        failure,
                        slot: consuming_slot,
                    });
                    return Err(LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "consuming-use-stopped",
                    )));
                }
            }
        } else {
            self.evaluator
                .evaluate_holds(&named, over, captures, objects, ctx)
        };
        let reading = package_reading(
            &*ctx,
            &mut self.stopped,
            position,
            evaluation,
            HOLDS_CODES,
            self.context.map(|_| consuming_slot),
        )?;
        if let AtomReading::Undefined(cause) = &reading {
            keep_first_undefined(
                &mut self.undefined,
                || ObservedLocus::Atom(atom),
                position,
                cause,
            );
        }
        Ok(reading)
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let (objects, over) = self.subject(position, &*ctx)?;
        let consuming_slot = filament_contract_model::CheckedUseLocationSlot::ActivationGuard;
        let evaluation = if let Some(context) = self.context {
            let mut budget = context.budget.lock().map_err(|_| {
                LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "native-join-budget-lock",
                ))
            })?;
            match self.evaluator.evaluate_guard_for_use(
                self.key,
                over,
                objects,
                ctx,
                context.claim,
                &mut budget,
            ) {
                Ok(evaluation) => Ok(evaluation),
                Err(crate::value::TemporalUseFailure::Call(failure)) => Err(failure),
                Err(crate::value::TemporalUseFailure::Use(failure)) => {
                    self.stopped = Some(HoldsStop::UseAt {
                        failure,
                        slot: consuming_slot,
                    });
                    return Err(LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "consuming-use-stopped",
                    )));
                }
            }
        } else {
            self.evaluator.evaluate_guard(self.key, over, objects, ctx)
        };
        let reading = package_reading(
            &*ctx,
            &mut self.stopped,
            position,
            evaluation,
            ACTIVATION_CODES,
            self.context.map(|_| consuming_slot),
        )?;
        if let AtomReading::Undefined(cause) = &reading {
            keep_first_undefined(
                &mut self.undefined,
                || ObservedLocus::Activation,
                position,
                cause,
            );
        }
        self.activated |= matches!(reading, AtomReading::True);
        Ok(reading)
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, LetterStop> {
        if self.clause.captures().is_empty() {
            return Ok(CaptureReading::Fixed);
        }
        let (objects, over) = self.subject(position, &*ctx)?;
        let mut values = Vec::with_capacity(self.clause.captures().len());
        for (index, (name, _)) in self.clause.captures().iter().enumerate() {
            let consuming_slot = filament_contract_model::CheckedUseLocationSlot::Capture {
                index: u64::try_from(index).map_err(|_| {
                    LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "capture-index-fits",
                    ))
                })?,
            };
            let evaluation = if let Some(context) = self.context {
                let mut budget = context.budget.lock().map_err(|_| {
                    LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "native-join-budget-lock",
                    ))
                })?;
                match self.evaluator.evaluate_package_capture_for_use(
                    self.key,
                    index,
                    copy_value(&*ctx, &over)?,
                    &values,
                    objects,
                    ctx,
                    context.claim,
                    &mut budget,
                ) {
                    Ok(evaluation) => Ok(evaluation),
                    Err(crate::value::TemporalUseFailure::Call(failure)) => Err(failure),
                    Err(crate::value::TemporalUseFailure::Use(failure)) => {
                        self.stopped = Some(HoldsStop::UseAt {
                            failure,
                            slot: consuming_slot,
                        });
                        return Err(LetterStop::Fault(InternalFault::new(
                            "temporal.observed",
                            "consuming-use-stopped",
                        )));
                    }
                }
            } else {
                self.evaluator.evaluate_package_capture(
                    self.key,
                    index,
                    copy_value(&*ctx, &over)?,
                    &values,
                    objects,
                    ctx,
                )
            };
            if let Ok(evaluation) = &evaluation {
                if let FamilyOutcome::Evaluated(Outcome::Completed(value)) = &evaluation.outcome {
                    values.push(copy_value(&*ctx, value)?);
                    continue;
                }
            }
            let reading = package_reading(
                &*ctx,
                &mut self.stopped,
                position,
                evaluation,
                CAPTURE_CODES,
                self.context.map(|_| consuming_slot),
            )?;
            match reading {
                AtomReading::Undefined(cause) => {
                    self.note_undefined(ObservedLocus::Capture(name.to_owned()), position, &cause);
                    return Ok(CaptureReading::Undefined {
                        capture: name.to_owned(),
                        cause,
                    });
                }
                AtomReading::True | AtomReading::False => {
                    return Err(LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        CAPTURE_CODES[1],
                    )));
                }
            }
        }
        self.fixed.insert(position.index(), values);
        self.active = Some(position.index());
        Ok(CaptureReading::Fixed)
    }

    fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
        // Package forms carry capture declarations but not the source
        // condition bodies needed to distinguish which atom reads them.
        // Conservatively defer every atom of a captured clause so its
        // activation's values are selected before evaluation.
        !self.clause.captures().is_empty()
    }

    fn select_activation(&mut self, activation: TemporalPosition) -> Result<(), LetterStop> {
        if !self.fixed.contains_key(&activation.index()) {
            return Err(LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "selected-activation-fixed-its-captures",
            )));
        }
        self.active = Some(activation.index());
        Ok(())
    }
}

impl PackageLetters<'_> {
    fn active_captures(&self) -> Result<&[Value], LetterStop> {
        if self.clause.captures().is_empty() {
            return Ok(&[]);
        }
        self.active
            .and_then(|active| self.fixed.get(&active))
            .map(Vec::as_slice)
            .ok_or_else(|| {
                LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "holds-atom-reads-its-activation-captures",
                ))
            })
    }
}
