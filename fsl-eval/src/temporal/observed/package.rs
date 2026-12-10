// SPDX-License-Identifier: AGPL-3.0-or-later
//! Package-backed observed temporal evaluation and valuation.

use super::*;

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
    meter: &mut Meter,
) -> ObservedRun {
    evaluate_package_timed_with_context(evaluator, clause, key, positions, timing, meter, None)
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
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    native_budget: &std::sync::Mutex<fsl_package::NativeJoinBudget>,
) -> ObservedRun {
    evaluate_package_timed_with_context(
        evaluator,
        clause,
        key,
        positions,
        timing,
        meter,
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
    meter: &mut Meter,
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
    let result = timed_result(clause, &mut letters, (stamps, loop_start, through), meter);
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

/// What [`observed_valuation`] returns: the reading of every `holds` atom of
/// a clause at each represented position of a closed finite trace or a lasso,
/// and the clause formula's native value at each activation position (FR-757
/// "Cross-evaluation"). Over a lasso the activation positions are the
/// unrolled positions `n + m x L` (FR-329), the readings the represented ones.
#[derive(Debug)]
pub struct ObservedValuation {
    /// The clause's `holds` atoms, in arena order.
    pub atoms: Vec<FormulaNodeId>,
    /// For each represented position, each atom's reading, in the order of
    /// [`Self::atoms`].
    pub readings: Vec<Vec<AtomReading>>,
    /// Each activation position, in order, with the formula's native value
    /// there.
    pub activations: Vec<(TemporalPosition, TemporalOutcome)>,
    /// The trace the valuation reads: the closed finite trace, or the lasso
    /// whose prefix and loop the readings are split by.
    pub trace: TemporalTrace,
}

/// Why [`observed_valuation`] has no valuation.
#[derive(Debug)]
pub enum ValuationStop {
    /// Exact consuming-use projection stopped before a value was read.
    Use(fsl_package::occurrence_source::UseSourceRefusal),
    /// Exact projection stopped with its actual consuming slot retained.
    UseAt {
        /// The original source or native-accounting refusal.
        failure: fsl_package::occurrence_source::UseSourceRefusal,
        /// The actual consuming slot whose projection stopped.
        slot: fsl_package::CheckedUseLocationSlot,
    },
    /// A letter stopped: a condition refused or failed, a meter stopped, or
    /// an internal invariant broke.
    Letter(LetterStop),
    /// The evaluator refused the trace at an activation position.
    Refused(TemporalRefusal),
}

/// The valuation FR-757's cross-evaluation compares: each `holds` atom of
/// `clause` read by the one clause evaluator at every position of the
/// closed finite `trace`, the activation positions (position 0 `on origin`;
/// every position `on each` whose `when` condition, if any, holds) and the
/// formula's value at each, as [`evaluate_observed_at`] reads it.
pub fn observed_valuation(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: TemporalTrace,
    meter: &mut Meter,
) -> Result<ObservedValuation, ValuationStop> {
    let mut letters = ObservedLetters {
        package,
        clause,
        positions,
        empty: ObjectEnvironment::default(),
        trace,
        stopped: None,
        undefined: None,
        absent: &[],
        max_window_values: DEFAULT_MAX_WINDOW_VALUES,
        classes: &[],
        silent_from: None,
        fixed: BTreeMap::new(),
        active: None,
        windows: None,
        activated: false,
    };
    let evaluator_clause = clause.clause();
    letters_valuation(&evaluator_clause, &mut letters, trace, meter)
}

/// The represented snapshot objects or record samples of a package run.
#[derive(Clone, Copy, Debug)]
pub enum PackagePositions<'a> {
    /// Objects in each represented snapshot, with the clause's bound object.
    Objects {
        /// The admitted environments.
        environments: &'a [ObjectEnvironment],
        /// The object bound to the clause's subject.
        over: &'a ObjectReference,
    },
    /// One record sample per represented position.
    Samples(&'a [Value]),
}

/// The `holds` atoms and `on each` guard of a clause a checked package
/// carries, read at the positions of an observed trace through the package's
/// own evaluator.
#[derive(Clone, Copy)]
struct PackageClause<'a> {
    clause: &'a filament_checked::model::temporal::CheckedTemporalClause,
    key: &'a filament_exact::NodeKey,
}

#[derive(Clone, Copy)]
struct PackageUseContext<'a> {
    claim: &'a filament_semantic_value::provenance::OccurrenceKey,
    budget: &'a std::sync::Mutex<fsl_package::NativeJoinBudget>,
}

fn package_reading(
    stopped: &mut Option<HoldsStop>,
    position: TemporalPosition,
    evaluation: Result<Evaluation, CallFailure>,
    codes: [&'static str; 2],
    slot: Option<fsl_package::CheckedUseLocationSlot>,
) -> Result<AtomReading, LetterStop> {
    let result = ObservedLetters::reading(stopped, position, evaluation, codes);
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
        slot: fsl_package::CheckedUseLocationSlot,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<Option<observed_aggregate::Reading>, LetterStop> {
        let (objects, over) = self.subject(position)?;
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
                    meter,
                    Some((context.claim, &mut budget)),
                )
            }
            None => self.evaluator.evaluate_aggregate_component(
                self.key, &slot, over, captures, objects, meter, None,
            ),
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
        let reading = observed_aggregate::reading(evaluation, &mut refused);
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
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let mut visit = |meter: &mut Meter| {
            meter
                .charge(Charge::new(ChargePoint::TemporalVisit))
                .map_err(LetterStop::Incomplete)
        };
        match self.aggregate_valuation(atom, position, meter, &mut visit)? {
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
        meter: &mut Meter,
        visit: &mut dyn FnMut(&mut Meter) -> Result<(), LetterStop>,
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
            fsl_package::CheckedUseLocationSlot::AggregateThreshold { formula_ordinal },
            position,
            meter,
        )? {
            Some(observed_aggregate::Reading::Defined(value)) => {
                observed_aggregate::magnitude(value)?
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
                .timed_window_trace()
                .map_err(|_| fault("duration-aggregate-timestamps-are-ordered"))?,
        };
        let aggregate = AggregateAtom::of_checked(checked, threshold)
            .map_err(|_| fault("checked-aggregate-term-is-valid"))?;
        let reading = aggregate.evaluate_valuation_with_visits(
            &window_trace,
            &mut PackageAggregateSource {
                letters: self,
                formula_ordinal,
            },
            max_window_values,
            position,
            meter,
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
    ) -> Result<(&ObjectEnvironment, Value), LetterStop> {
        let slot = represented_slot(self.trace, position.index());
        let found = match self.positions {
            PackagePositions::Objects { environments, over } => slot
                .and_then(|slot| environments.get(slot))
                .map(|environment| (environment, Value::Reference(over.clone()))),
            PackagePositions::Samples(samples) => slot
                .and_then(|slot| samples.get(slot))
                .map(|sample| (&self.empty, sample.clone())),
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
        slot: fsl_package::CheckedUseLocationSlot,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<Option<WindowRead<bool>>, LetterStop> {
        if self
            .letters
            .absent
            .contains(&(position.index(), self.formula_ordinal))
        {
            return Ok(Some(WindowRead::Missing));
        }
        match self.letters.aggregate_component(slot, position, meter)? {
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
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        Ok(self
            .boolean(
                fsl_package::CheckedUseLocationSlot::AggregateFilter {
                    formula_ordinal: self.formula_ordinal,
                },
                position,
                meter,
            )?
            .unwrap_or(WindowRead::Defined(true)))
    }
    #[implements("FR-194-AC-17", "FR-531-AC-77")]
    fn value(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<Rational>, LetterStop> {
        if self
            .letters
            .absent
            .contains(&(position.index(), self.formula_ordinal))
        {
            return Ok(WindowRead::Missing);
        }
        match self.letters.aggregate_component(
            fsl_package::CheckedUseLocationSlot::AggregateValue {
                formula_ordinal: self.formula_ordinal,
            },
            position,
            meter,
        )? {
            Some(observed_aggregate::Reading::Defined(value)) => {
                Ok(WindowRead::Defined(observed_aggregate::magnitude(value)?))
            }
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
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        self.boolean(
            fsl_package::CheckedUseLocationSlot::AggregatePredicate {
                formula_ordinal: self.formula_ordinal,
            },
            position,
            meter,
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
    #[implements("FR-531-AC-76")]
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        if matches!(
            self.clause.formula().nodes().get(atom.index()),
            Some(FormulaNode::Aggregate)
        ) {
            return self.aggregate(atom, position, meter);
        }
        let (objects, over) = self.subject(position)?;
        let consuming_slot = fsl_package::CheckedUseLocationSlot::Holds {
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
                meter,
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
                .evaluate_holds(&named, over, captures, objects, meter)
        };
        let reading = package_reading(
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
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let (objects, over) = self.subject(position)?;
        let consuming_slot = fsl_package::CheckedUseLocationSlot::ActivationGuard;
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
                meter,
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
                .evaluate_guard(self.key, over, objects, meter)
        };
        let reading = package_reading(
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
        meter: &mut Meter,
    ) -> Result<CaptureReading, LetterStop> {
        if self.clause.captures().is_empty() {
            return Ok(CaptureReading::Fixed);
        }
        let (objects, over) = self.subject(position)?;
        let mut values = Vec::with_capacity(self.clause.captures().len());
        for (index, (name, _)) in self.clause.captures().iter().enumerate() {
            let consuming_slot = fsl_package::CheckedUseLocationSlot::Capture {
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
                    over.clone(),
                    &values,
                    objects,
                    meter,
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
                    over.clone(),
                    &values,
                    objects,
                    meter,
                )
            };
            if let Ok(evaluation) = &evaluation {
                if let FamilyOutcome::Evaluated(Outcome::Completed(value)) = &evaluation.outcome {
                    values.push(value.clone());
                    continue;
                }
            }
            let reading = package_reading(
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

/// FR-501/FR-504 over admitted package expressions. The existing window
/// engine owns truth, support and charges; this supplies the same letters
/// through the package evaluator, without reconstructing checked source.
pub fn evaluate_package_finite_window(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
) -> ObservedWindowRun {
    evaluate_package_finite_window_with_context(
        evaluator,
        PackageClause { clause, key },
        positions,
        trace,
        valuations,
        meter,
        None,
        None,
    )
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_package_finite_window_for_use(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    native_budget: &std::sync::Mutex<fsl_package::NativeJoinBudget>,
) -> ObservedWindowRun {
    evaluate_package_finite_window_with_context(
        evaluator,
        PackageClause { clause, key },
        positions,
        trace,
        valuations,
        meter,
        Some(PackageUseContext {
            claim,
            budget: native_budget,
        }),
        None,
    )
}

/// Evaluate a package window with its admitted aggregate facts and the original
/// consuming owner. Window visits and value limits use the caller's valuations.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-78")]
pub fn evaluate_package_window_with_aggregates(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
    aggregates: &BTreeMap<usize, filament_checked::model::temporal::CheckedAggregate>,
    consuming: Option<(
        &filament_semantic_value::provenance::OccurrenceKey,
        &std::sync::Mutex<fsl_package::NativeJoinBudget>,
    )>,
) -> ObservedWindowRun {
    evaluate_package_finite_window_with_context(
        evaluator,
        PackageClause { clause, key },
        positions,
        trace,
        valuations,
        meter,
        consuming.map(|(claim, budget)| PackageUseContext { claim, budget }),
        Some(aggregates),
    )
}

#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69", "FR-531-AC-78")]
#[allow(clippy::too_many_arguments)]
fn evaluate_package_finite_window_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    subject: PackageClause<'_>,
    positions: PackagePositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
    context: Option<PackageUseContext<'_>>,
    aggregates: Option<&BTreeMap<usize, filament_checked::model::temporal::CheckedAggregate>>,
) -> ObservedWindowRun {
    let PackageClause { clause, key } = subject;
    let mut letters = PackageWindowLetters {
        inner: PackageLetters {
            aggregates: aggregates.map(|facts| (facts, valuations.max_window_values)),
            context,
            evaluator,
            clause,
            key,
            positions,
            timestamped_trace: Some(trace),
            absent: valuations.absent,
            trace: TemporalTrace::Finite {
                len: u64::try_from(trace.len()).unwrap_or(u64::MAX),
            },
            empty: ObjectEnvironment::default(),
            stopped: None,
            undefined: None,
            activated: false,
            fixed: BTreeMap::new(),
            active: None,
        },
        valuations,
    };
    let facts = match positions {
        PackagePositions::Objects { .. } => crate::temporal::facts::ClauseFacts::of_checked(clause),
        PackagePositions::Samples(_) => {
            crate::temporal::facts::ClauseFacts::of_checked_letters(clause)
        }
    };
    let result = evaluate_finite_window(&facts, trace, &mut letters, meter)
        .map(super::super::finite_window::WindowEvaluationView::Owned);
    let stopped = match (letters.inner.stopped, &result) {
        (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
        (stopped, _) => stopped,
    };
    ObservedWindowRun {
        result,
        stopped,
        undefined: letters.inner.undefined,
    }
}

struct PackageWindowLetters<'a> {
    inner: PackageLetters<'a>,
    valuations: WindowValuations<'a>,
}

impl TemporalLetters for PackageWindowLetters<'_> {
    #[implements("FR-531-AC-78")]
    fn valuation_with_window_visits(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
        visit: &mut dyn FnMut(&mut Meter) -> Result<(), LetterStop>,
    ) -> Result<Valuation, LetterStop> {
        if self.inner.aggregates.is_some()
            && matches!(
                self.inner.clause.formula().nodes().get(atom.index()),
                Some(FormulaNode::Aggregate)
            )
            && !self
                .valuations
                .silent_from
                .is_some_and(|first| position.index() >= first)
        {
            let absent = u64::try_from(atom.index())
                .is_ok_and(|atom| self.valuations.absent.contains(&(position.index(), atom)));
            if absent {
                return Ok(Valuation::Missing);
            }
            let reading = self
                .inner
                .aggregate_valuation(atom, position, meter, visit)?;
            if let Valuation::Undefined(cause) = &reading {
                self.inner
                    .note_undefined(ObservedLocus::Atom(atom), position, cause);
            }
            return Ok(reading);
        }
        self.valuation(atom, position, meter)
    }

    #[implements("FR-194-AC-16")]
    fn aggregate_lag(&self, atom: FormulaNodeId) -> Option<i128> {
        let (aggregates, _) = self.inner.aggregates?;
        let checked = aggregates.get(&atom.index())?;
        let AggregateWindow::Duration(window) = &checked.window() else {
            return None;
        };
        let lower = &window.lower();
        // A bound that does not convert reads as 0, the latest window end:
        // the most conservative reading, never a window taken as complete.
        let ceiling = || {
            let denominator = filament_exact::NonZeroInteger::try_from(lower.denominator()).ok()?;
            let (whole, rest) = lower.numerator().div_rem_truncating(denominator);
            let whole = i128::from(whole.to_u64()?);
            Some(if rest.is_zero() { whole } else { whole + 1 })
        };
        Some(ceiling().unwrap_or(0))
    }

    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        if self
            .valuations
            .silent_from
            .is_some_and(|first| position.index() >= first)
        {
            return Ok(AtomReading::False);
        }
        self.inner.atom(atom, position, meter)
    }

    fn valuation(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<Valuation, LetterStop> {
        let atom_index = u64::try_from(atom.index()).map_err(|_| {
            LetterStop::Fault(InternalFault::new("temporal.observed", "atom-in-u64"))
        })?;
        if self
            .valuations
            .absent
            .contains(&(position.index(), atom_index))
        {
            return Ok(Valuation::Missing);
        }
        self.atom(atom, position, meter).map(Valuation::from)
    }

    fn atom_class(&self, atom: FormulaNodeId) -> usize {
        self.valuations
            .classes
            .get(atom.index())
            .copied()
            .unwrap_or(atom.index())
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        self.inner.activation(position, meter)
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<CaptureReading, LetterStop> {
        self.inner.captures(position, meter)
    }
}

/// [`observed_valuation`] for a clause a checked package carries: its `holds`
/// atoms and guard read through the package's own evaluator `evaluator`,
/// the clause's formula and activation from its package form `clause`, whose
/// node is `key`. A clause with captures is not read.
///
/// # Errors
///
/// [`ValuationStop`], as for [`observed_valuation`].
pub fn package_observed_valuation(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
) -> Result<ObservedValuation, ValuationStop> {
    package_observed_valuation_with_context(evaluator, clause, key, samples, trace, meter, None)
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn package_observed_valuation_for_use(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    native_budget: &std::sync::Mutex<fsl_package::NativeJoinBudget>,
) -> Result<ObservedValuation, ValuationStop> {
    package_observed_valuation_with_context(
        evaluator,
        clause,
        key,
        samples,
        trace,
        meter,
        Some(PackageUseContext {
            claim,
            budget: native_budget,
        }),
    )
}

fn package_observed_valuation_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
    context: Option<PackageUseContext<'_>>,
) -> Result<ObservedValuation, ValuationStop> {
    let mut letters = PackageLetters {
        aggregates: None,
        context,
        evaluator,
        clause,
        key,
        positions: PackagePositions::Samples(samples),
        timestamped_trace: None,
        absent: &[],
        trace,
        empty: ObjectEnvironment::default(),
        stopped: None,
        undefined: None,
        activated: false,
        fixed: BTreeMap::new(),
        active: None,
    };
    let result = letters_valuation(clause, &mut letters, trace, meter);
    match letters.stopped {
        Some(HoldsStop::Use(failure)) => Err(ValuationStop::Use(failure)),
        Some(HoldsStop::UseAt { failure, slot }) => Err(ValuationStop::UseAt { failure, slot }),
        _ => result,
    }
}

/// Evaluate a finite record trace with its admitted aggregate facts. A supplied
/// consuming owner is used unchanged; no native allowance is manufactured.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-76")]
pub fn evaluate_package_positions_with_aggregates(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
    aggregates: &BTreeMap<usize, filament_checked::model::temporal::CheckedAggregate>,
    max_window_values: u64,
    consuming: Option<(
        &filament_semantic_value::provenance::OccurrenceKey,
        &std::sync::Mutex<fsl_package::NativeJoinBudget>,
    )>,
) -> ObservedRun {
    package_positions_run(
        evaluator,
        PackageClause { clause, key },
        PackagePositions::Samples(samples),
        trace,
        false,
        meter,
        consuming.map(|(claim, budget)| PackageUseContext { claim, budget }),
        Some((aggregates, max_window_values)),
    )
}

/// Evaluate package holds conditions without an aggregate fact map.
pub fn evaluate_package_positions(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
) -> ObservedRun {
    evaluate_package_positions_with_context(evaluator, clause, key, samples, trace, meter, None)
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_package_positions_for_use(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    native_budget: &std::sync::Mutex<fsl_package::NativeJoinBudget>,
) -> ObservedRun {
    evaluate_package_positions_with_context(
        evaluator,
        clause,
        key,
        samples,
        trace,
        meter,
        Some(PackageUseContext {
            claim,
            budget: native_budget,
        }),
    )
}

fn evaluate_package_positions_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
    context: Option<PackageUseContext<'_>>,
) -> ObservedRun {
    package_positions_run(
        evaluator,
        PackageClause { clause, key },
        PackagePositions::Samples(samples),
        trace,
        false,
        meter,
        context,
        None,
    )
}

/// [`evaluate_package_positions`] that also finds the decisive atom of a
/// violation (FR-330 "The decisive atom") on the same evaluator and meter.
pub fn evaluate_package_positions_decisive(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: TemporalTrace,
    meter: &mut Meter,
) -> ObservedRun {
    evaluate_package_positions_decisive_with_context(
        evaluator, clause, key, positions, trace, meter, None,
    )
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_package_positions_decisive_for_use(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: TemporalTrace,
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    native_budget: &std::sync::Mutex<fsl_package::NativeJoinBudget>,
) -> ObservedRun {
    evaluate_package_positions_decisive_with_context(
        evaluator,
        clause,
        key,
        positions,
        trace,
        meter,
        Some(PackageUseContext {
            claim,
            budget: native_budget,
        }),
    )
}

fn evaluate_package_positions_decisive_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: TemporalTrace,
    meter: &mut Meter,
    context: Option<PackageUseContext<'_>>,
) -> ObservedRun {
    package_positions_run(
        evaluator,
        PackageClause { clause, key },
        positions,
        trace,
        true,
        meter,
        context,
        None,
    )
}

#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
#[implements("FR-531-AC-76")]
#[allow(clippy::too_many_arguments)]
fn package_positions_run(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    subject: PackageClause<'_>,
    positions: PackagePositions<'_>,
    trace: TemporalTrace,
    seek: bool,
    meter: &mut Meter,
    context: Option<PackageUseContext<'_>>,
    aggregates: Option<(
        &BTreeMap<usize, filament_checked::model::temporal::CheckedAggregate>,
        u64,
    )>,
) -> ObservedRun {
    let PackageClause { clause, key } = subject;
    let mut letters = PackageLetters {
        aggregates,
        context,
        evaluator,
        clause,
        key,
        positions,
        timestamped_trace: None,
        absent: &[],
        trace,
        empty: ObjectEnvironment::default(),
        stopped: None,
        undefined: None,
        activated: false,
        fixed: BTreeMap::new(),
        active: None,
    };
    let (result, decisive, inactive) = super::super::engine::run_seeking(
        super::super::engine::Subject::of_clause(clause),
        trace,
        super::super::engine::Goal::Clause,
        seek,
        &mut letters,
        meter,
    );
    // A refusal the result does not stop at was passed over: an activation
    // before it evaluated false, or an atom before it was undefined, and
    // that result is the run's (FR-327 "Refused condition").
    let stopped = match (letters.stopped, &result) {
        (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
        (stopped, _) => stopped,
    };
    ObservedRun {
        inactive,
        result,
        stopped,
        undefined: letters.undefined,
        decisive,
        captures: Vec::new(),
    }
}

/// [`observed_valuation`] over any letter source: each `holds` atom of
/// `clause` read through `letters` at every position of the closed finite
/// `trace`, the activation positions, and the formula's value at each, on
/// the one clause evaluator. A model behaviour's letters reach FR-931's
/// cross-evaluation through this entry.
///
/// # Errors
///
/// [`ValuationStop`], as for [`observed_valuation`].
pub fn letters_valuation<L: TemporalLetters>(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    letters: &mut L,
    trace: TemporalTrace,
    meter: &mut Meter,
) -> Result<ObservedValuation, ValuationStop> {
    // A lasso reads its represented positions and is activated over the
    // unrolled word (FR-329): every unrolled position past the represented
    // ones reads the loop position it wraps to.
    let (len, unrolled) = match trace {
        TemporalTrace::Finite { len } => (len, len),
        TemporalTrace::Lasso { .. } => {
            let represented = trace
                .represented()
                .ok_or(ValuationStop::Refused(TemporalRefusal::TraceTooLong))?;
            let unrolled = super::super::engine::unrolling(clause, trace)
                .map_err(ValuationStop::Refused)?
                .positions;
            let unrolled = u64::try_from(unrolled)
                .map_err(|_| ValuationStop::Refused(TemporalRefusal::TraceTooLong))?;
            (represented, unrolled)
        }
    };
    let atoms: Vec<FormulaNodeId> = clause
        .formula()
        .nodes()
        .iter()
        .enumerate()
        .filter(|(_, node)| matches!(node, filament_checked::model::temporal::FormulaNode::Holds))
        .map(|(index, _)| FormulaNodeId::from_arena_index(index))
        .collect();
    let mut readings = Vec::new();
    let mut activations = Vec::new();
    // Whether the guard of an `on each ... when` clause holds at each
    // represented position.
    let mut guards = Vec::new();
    for index in 0..unrolled {
        let position = TemporalPosition::new(index);
        if index < len {
            let row = atoms
                .iter()
                .map(|atom| letters.atom(*atom, position, meter))
                .collect::<Result<Vec<_>, _>>()
                .map_err(ValuationStop::Letter)?;
            readings.push(row);
            if matches!(clause.activation(), Activation::Each { guarded: true }) {
                guards.push(matches!(
                    letters
                        .activation(position, meter)
                        .map_err(ValuationStop::Letter)?,
                    AtomReading::True
                ));
            }
        }
        let active = match clause.activation() {
            Activation::Origin => index == 0,
            Activation::Each { guarded: false } => true,
            Activation::Each { guarded: true } => {
                let represented = match trace {
                    TemporalTrace::Lasso { prefix, loop_len } if index >= len => {
                        prefix + (index - prefix) % loop_len
                    }
                    TemporalTrace::Finite { .. } | TemporalTrace::Lasso { .. } => index,
                };
                usize::try_from(represented)
                    .ok()
                    .and_then(|represented| guards.get(represented))
                    .copied()
                    .ok_or(ValuationStop::Refused(TemporalRefusal::TraceTooLong))?
            }
        };
        if active {
            let (result, _, _) = super::super::engine::run_seeking(
                super::super::engine::Subject::of_clause(clause),
                trace,
                super::super::engine::Goal::At(position),
                false,
                letters,
                meter,
            );
            activations.push((position, result.map_err(ValuationStop::Refused)?));
        }
    }
    Ok(ObservedValuation {
        atoms,
        readings,
        activations,
        trace,
    })
}

/// FR-820 "Summarized positions": the letter of the position `at` of a carried
/// clause state, read while the samples of the position's window
/// are still held: each `holds` atom and each window aggregate atom, the
/// aggregate read against the selected profile's positions or stamps of `trace`.
/// `Ok(None)` for a clause with a guard or captures, and for a reading that
/// does not reduce to a letter, which keep the sample. `valuations.absent`
/// names the `(position, atom)` valuations the observations hold none of: a
/// window holding such a member, or an anchor missing an atom, reads no
/// letter (FR-194-AC-17), so it keeps its sample. The same caller window limit
/// applies when reducing an anchor to its letter.
/// Native construction failure or meter denial is returned to the caller;
/// other non-letter readings keep
/// their sample for the clause's ordinary evaluation.
///
/// # Errors
///
/// The original native construction failure or caller's meter denial, including
/// cancellation, before a letter is returned.
#[implements(
    "FR-194-AC-2",
    "FR-194-AC-3",
    "FR-820-AC-2",
    "FR-643-AC-12",
    "FR-820-AC-3"
)]
pub fn read_anchor_letter(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    tape: &super::super::tape::LetterTape,
    trace: &TimestampedTrace,
    at: u64,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
) -> Result<Option<TapeLetter>, super::super::StreamStop> {
    let checked = clause.clause();
    if !checked.captures().is_empty()
        || matches!(checked.activation(), Activation::Each { guarded: true })
    {
        return Ok(None);
    }
    let (Ok(len), Ok(windows)) = (
        u64::try_from(trace.len()),
        aggregate_window_trace(clause, trace),
    ) else {
        return Ok(None);
    };
    let mut letters = ObservedLetters::over(
        package,
        clause,
        ObservedPositions::Tape(tape),
        TemporalTrace::Finite { len },
    );
    letters.absent = valuations.absent;
    letters.max_window_values = valuations.max_window_values;
    letters.windows = Some(windows);
    let evaluator_clause = clause.clause();
    let formula = evaluator_clause.formula();
    let mut atoms = Vec::new();
    for (index, node) in formula.nodes().iter().enumerate() {
        if matches!(node, FormulaNode::Holds | FormulaNode::Aggregate) {
            let (Some(id), Ok(atom)) = (formula.node_id(index), u64::try_from(index)) else {
                return Ok(None);
            };
            if valuations.absent.contains(&(at, atom)) {
                return Ok(None);
            }
            let reading = match letters.atom(id, TemporalPosition::new(at), meter) {
                Ok(reading) => reading,
                Err(LetterStop::NativeConstruction(outcome)) => {
                    return Err(super::super::StreamStop::NativeConstruction(outcome));
                }
                Err(LetterStop::Incomplete(incomplete)) => {
                    return Err(super::super::StreamStop::Incomplete(incomplete));
                }
                Err(LetterStop::Encoding(_)) => return Ok(None),
                Err(
                    LetterStop::FamilyIncomplete(_)
                    | LetterStop::WindowLimit(_)
                    | LetterStop::Window(_)
                    | LetterStop::Fault(_)
                    | LetterStop::Refused,
                ) => return Ok(None),
            };
            let Some(reading) = super::super::tape::TapeReading::of(&reading) else {
                return Ok(None);
            };
            atoms.push((index, reading));
        }
    }
    Ok(Some(TapeLetter::new(atoms, None, false)))
}
