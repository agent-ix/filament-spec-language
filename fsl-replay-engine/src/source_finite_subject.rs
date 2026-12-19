// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native source record-sample evaluation shared by finite and carried adapters.

use filament_checked::model::state_graph::StatePredicate;
use filament_checked::model::temporal::{
    CheckedAggregateConditionsRef, CheckedTemporalClauseNode, FormulaNode, FormulaNodeId,
    FormulaNodeId as SourceFormulaNodeId, TemporalProfile,
};
use filament_checked::CheckedNode;
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{Outcome, Rational, SemanticStop, Stop, Value, ValueType};
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::StopRecord;
use filament_semantic_value::declaration::CompositeShape;
use fsl_eval::temporal::{
    AggregateAtom, AtomReading, CaptureReading, FirstUndefined, LetterStop, LetterTape,
    ObservedLocus, TapeEntry, TapeLetter, TapeReading, TemporalLetters, TemporalOutcome,
    TemporalPosition, TemporalTrace, UndefinedCause, WindowRead, WindowSource, WindowTrace,
};
use fsl_replay_spine::spine::{TemporalUndefinedCause, TemporalVerdict};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

/// The record samples a trace-subject run reads: every sample by value, or
/// FR-820's letter tape with the samples the carried state holds by value
/// (the positions some reading still needs) and the captures fixed at the
/// clause's origin activation.
#[derive(Clone, Copy)]
pub enum SubjectSamples<'a> {
    /// One sample per position.
    Values(&'a [Value]),
    /// A letter tape of `len` positions.
    Tape {
        /// The letters read at admission.
        tape: &'a LetterTape,
        /// The samples held by value, by position.
        values: &'a BTreeMap<u64, Value>,
        /// The captures fixed at the origin activation, in source order.
        captures: &'a [Value],
        /// The number of positions.
        len: u64,
    },
}

impl<'a> SubjectSamples<'a> {
    fn len(&self) -> u64 {
        match self {
            Self::Values(samples) => u64::try_from(samples.len()).unwrap_or(u64::MAX),
            Self::Tape { len, .. } => *len,
        }
    }

    /// The samples the run admits again: every sample, or the held ones.
    fn admitted(&self) -> Box<dyn Iterator<Item = &'a Value> + 'a> {
        match *self {
            Self::Values(samples) => Box::new(samples.iter()),
            Self::Tape { values, .. } => Box::new(values.values()),
        }
    }

    fn fixed_captures(&self) -> &'a [Value] {
        match *self {
            Self::Values(_) => &[],
            Self::Tape { captures, .. } => captures,
        }
    }

    fn get(&self, index: u64) -> Option<&'a Value> {
        match *self {
            Self::Values(samples) => usize::try_from(index)
                .ok()
                .and_then(|index| samples.get(index)),
            Self::Tape { values, .. } => values.get(&index),
        }
    }

    fn letter(&self, index: u64) -> Option<&'a TapeLetter> {
        match *self {
            Self::Values(_) => None,
            Self::Tape { tape, .. } => match tape.entry(index)? {
                TapeEntry::Read(letter) => Some(letter),
                TapeEntry::Held(_) | TapeEntry::Anchored(..) | TapeEntry::Object(_) => None,
            },
        }
    }
}

/// FR-820: read the newest sample, at `position`, of a trace-subject clause
/// into its letter. `samples` holds the earlier letters, the samples still
/// held by value (the newest included) and the origin captures. Every `holds`
/// and aggregate atom, the guard and, at an activation, the captures are read
/// once; a reading that does not reduce to a letter returns `None`, so the
/// caller holds the sample by value. The captures fixed here are returned
/// beside the letter.
pub fn read_subject_letter(
    package: &fsl_package::CheckedPackage,
    node: &CheckedTemporalClauseNode,
    samples: SubjectSamples<'_>,
    position: u64,
    max_window_values: u64,
    exec: &Exec,
) -> Option<(TapeLetter, Vec<Value>)> {
    let mut letters = TraceSubjectLetters {
        package,
        node,
        samples,
        max_window_values,
        trace: WindowTrace::positions(position.checked_add(1)?),
        captures: samples.fixed_captures().to_vec(),
        atom_values: BTreeMap::new(),
        undefined_atom: None,
        first_undefined: None,
        refused: None,
        fixed: BTreeMap::new(),
    };
    let at = TemporalPosition::new(position);
    let clause = node.clause();
    let activates = match clause.activation() {
        filament_checked::model::temporal::Activation::Origin => position == 0,
        filament_checked::model::temporal::Activation::Each { .. } => true,
    };
    let activation = match clause.activation() {
        filament_checked::model::temporal::Activation::Each { guarded: true } => {
            match letters.activation(at, exec).ok()? {
                AtomReading::True => Some(true),
                AtomReading::False => Some(false),
                AtomReading::Undefined(_) => return None,
            }
        }
        _ => None,
    };
    let captured = !clause.captures().is_empty();
    // Captures fixed at a later `on each` activation would change what every
    // atom reads, so such a clause is read by value.
    if captured
        && !matches!(
            clause.activation(),
            filament_checked::model::temporal::Activation::Origin
        )
    {
        return None;
    }
    let captures = if captured && activates {
        match letters.captures(at, exec).ok()? {
            CaptureReading::Fixed => true,
            CaptureReading::Undefined { .. } => return None,
        }
    } else {
        false
    };
    let formula = clause.formula();
    let mut atoms = Vec::new();
    for (index, formula_node) in formula.nodes().iter().enumerate() {
        if matches!(formula_node, FormulaNode::Holds | FormulaNode::Aggregate) {
            let id = formula.node_id(index)?;
            let reading = letters.read_atom(id, at, exec).ok()?;
            atoms.push((index, TapeReading::of(&reading)?));
        }
    }
    Some((
        TapeLetter::new(atoms, activation, captures),
        letters.captures,
    ))
}

/// FR-330's direct entry promises closed event positions. FR-283 lets the
/// checked profile determine the reading of finite samples.
pub enum SubjectInput<'a> {
    Direct(&'a [Value]),
    Finite(SubjectSamples<'a>),
}

/// FR-820: what reading one record sample of a trace-subject clause into its
/// carried stream recorded besides the stream's own state.
#[derive(Debug, Default)]
pub struct SubjectRead {
    /// The last atom read short of data, when one was.
    pub undefined_atom: Option<usize>,
    /// The first undefined reading that is not a data shortfall.
    pub first_undefined: Option<FirstUndefined>,
    /// Each atom value read, by node and position.
    pub atom_values: BTreeMap<(usize, u64), Option<bool>>,
    /// The captures as the reading left them.
    pub captures: Vec<Value>,
}

/// FR-820: the letters of a trace-subject clause at the newest position of a
/// carried state: `values` holds the samples its window aggregates still
/// read, by position, the newest included.
fn carried_letters<'a>(
    package: &'a fsl_package::CheckedPackage,
    node: &'a CheckedTemporalClauseNode,
    values: &'a BTreeMap<u64, Value>,
    captures: &'a [Value],
    empty: &'a LetterTape,
    position: u64,
    max_window_values: u64,
) -> TraceSubjectLetters<'a> {
    let len = position.saturating_add(1);
    TraceSubjectLetters {
        package,
        node,
        samples: SubjectSamples::Tape {
            tape: empty,
            values,
            captures,
            len,
        },
        max_window_values,
        trace: WindowTrace::positions(len),
        captures: captures.to_vec(),
        atom_values: BTreeMap::new(),
        undefined_atom: None,
        first_undefined: None,
        refused: None,
        fixed: BTreeMap::new(),
    }
}

/// FR-820: read the sample at the stream's next position, which `values`
/// holds beside the earlier samples its window aggregates read, into the
/// carried `stream` of the trace-subject clause `node`, the streaming form of
/// [`run_subject`]. `captures` are the captures the earlier positions fixed.
///
/// # Errors
///
/// [`StreamStop`](fsl_eval::temporal::StreamStop) when a bound or the caller's stop ends the read; the
/// stream is unchanged.
pub fn push_subject_sample(
    package: &fsl_package::CheckedPackage,
    node: &CheckedTemporalClauseNode,
    stream: &mut fsl_eval::temporal::ClauseStream,
    values: &BTreeMap<u64, Value>,
    captures: &[Value],
    max_window_values: u64,
    exec: &Exec,
) -> Result<SubjectRead, fsl_eval::temporal::StreamStop> {
    let empty = LetterTape::new();
    let position = stream.len();
    let mut letters = carried_letters(
        package,
        node,
        values,
        captures,
        &empty,
        position,
        max_window_values,
    );
    let evaluator_clause = node.clause();
    stream.push(
        evaluator_clause,
        &mut letters,
        TemporalPosition::new(position),
        exec,
    )?;
    Ok(SubjectRead {
        undefined_atom: letters.undefined_atom,
        first_undefined: letters.first_undefined,
        atom_values: letters.atom_values,
        captures: letters.captures,
    })
}

/// FR-820: read the position at which `stream`'s reading stopped again, from
/// the samples `values` holds there, restoring the stop's records in the
/// stream; returns what [`push_subject_sample`] recorded there.
pub fn reread_subject_stop(
    package: &fsl_package::CheckedPackage,
    node: &CheckedTemporalClauseNode,
    stream: &mut fsl_eval::temporal::ClauseStream,
    values: &BTreeMap<u64, Value>,
    captures: &[Value],
    max_window_values: u64,
    exec: &Exec,
) -> SubjectRead {
    let Some(position) = stream.stopped() else {
        return SubjectRead::default();
    };
    let empty = LetterTape::new();
    let mut letters = carried_letters(
        package,
        node,
        values,
        captures,
        &empty,
        position,
        max_window_values,
    );
    let evaluator_clause = node.clause();
    stream.reread_stop(
        evaluator_clause,
        &mut letters,
        TemporalPosition::new(position),
        exec,
    );
    SubjectRead {
        undefined_atom: letters.undefined_atom,
        first_undefined: letters.first_undefined,
        atom_values: letters.atom_values,
        captures: letters.captures,
    }
}

#[implements("FR-330-AC-17", "FSpec-FR-331-AC-87")]
pub fn map_outcome(outcome: TemporalOutcome, undefined_atom: Option<usize>) -> TemporalVerdict {
    match outcome {
        TemporalOutcome::Holds => TemporalVerdict::Holds,
        TemporalOutcome::Violated { at } => TemporalVerdict::Violated { at: at.index() },
        TemporalOutcome::Undefined(undefined) => TemporalVerdict::Undefined {
            at: undefined.at.index(),
            cause: match undefined.cause {
                UndefinedCause::Kernel(cause) => TemporalUndefinedCause::Kernel(cause),
                UndefinedCause::Family(cause) => TemporalUndefinedCause::Family(cause),
                UndefinedCause::InsufficientData(data) => {
                    TemporalUndefinedCause::InsufficientData {
                        atom: undefined_atom.unwrap_or_default(),
                        count: data.count,
                        min_count: data.min_count,
                    }
                }
            },
        },
        TemporalOutcome::InsufficientData(data) => TemporalVerdict::Undefined {
            at: data.at.index(),
            cause: TemporalUndefinedCause::InsufficientData {
                atom: data.atom.index(),
                count: data.data.count,
                min_count: data.data.min_count,
            },
        },
        TemporalOutcome::Pending => TemporalVerdict::Pending,
        TemporalOutcome::MissingFairnessPremise { constraint } => {
            TemporalVerdict::MissingFairnessPremise { constraint }
        }
        TemporalOutcome::Incomplete(incomplete) => TemporalVerdict::Incomplete(incomplete),
        TemporalOutcome::FamilyIncomplete(cause) => {
            TemporalVerdict::FamilyIncomplete(Box::new(*cause))
        }
        TemporalOutcome::FamilyIncompleteShared(cause) => {
            TemporalVerdict::SharedFamilyIncomplete(cause)
        }
        TemporalOutcome::WindowLimitReached(reached) => TemporalVerdict::WindowLimitReached {
            limit: "max_window_values",
            value: reached.limit,
            setting: reached.setting,
        },
    }
}

struct Predicate<'a> {
    body: CheckedNode<'a>,
    slots: usize,
}

impl StatePredicate for Predicate<'_> {
    fn body(&self) -> Option<CheckedNode<'_>> {
        Some(self.body)
    }
    fn slots(&self) -> usize {
        self.slots
    }
}

struct TraceSubjectLetters<'a> {
    package: &'a fsl_package::CheckedPackage,
    node: &'a CheckedTemporalClauseNode,
    samples: SubjectSamples<'a>,
    /// FR-194's window limit.
    max_window_values: u64,
    trace: WindowTrace,
    captures: Vec<Value>,
    atom_values: BTreeMap<(usize, u64), Option<bool>>,
    undefined_atom: Option<usize>,
    /// The first undefined reading of an atom that is not a data shortfall.
    first_undefined: Option<FirstUndefined>,
    /// The S6a evaluation of the first condition whose evaluation was
    /// refused, kept whole for the report (FR-327 "Refused condition").
    refused: Option<filament_eval::Evaluation>,
    /// The captures each activation fixed, by its position (FR-860).
    fixed: BTreeMap<u64, Vec<Value>>,
}

impl TraceSubjectLetters<'_> {
    fn sample(&self, position: TemporalPosition) -> Result<Value, LetterStop> {
        self.samples
            .get(position.index())
            .cloned()
            .ok_or_else(|| fault("position-has-record-sample"))
    }

    fn evaluate(
        &mut self,
        body: CheckedNode<'_>,
        slots: usize,
        bindings: Vec<Value>,
        exec: &Exec,
    ) -> Result<ExpressionReading, LetterStop> {
        let predicate = Predicate { body, slots };
        let environment = Default::default();
        let evaluation = fsl_eval::value::evaluate_state_predicate_with(
            self.package,
            &predicate,
            &environment,
            None,
            bindings,
            exec,
        )
        .map_err(|_error| fault("record-expression-evaluation"))?;
        if let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = &evaluation.outcome {
            let outcome = fsl_eval::simulation::model::ClauseOutcome::family_refusal(
                cause.as_ref(),
                evaluation.location.as_ref(),
            );
            if outcome.allocation_stop().is_some() {
                return Err(LetterStop::NativeConstruction(Box::new(outcome)));
            }
        }
        if matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(_))))
                | FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))
        ) {
            self.refused.get_or_insert(evaluation);
            return Err(LetterStop::Refused);
        }
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => {
                Ok(ExpressionReading::Defined(value))
            }
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(undefined)))) => Ok(
                ExpressionReading::Undefined(UndefinedCause::Kernel(undefined)),
            ),
            FamilyOutcome::Evaluated(Outcome::Stopped(
                stop @ (Stop::ValueLimit { .. } | Stop::Cancelled { .. } | Stop::Physical(_)),
            )) => {
                Err(stop_letter(stop, exec))
            }
            FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) => {
                Err(LetterStop::FamilyIncomplete(Box::new(
                    fsl_eval::semantic_incomplete::snapshot(cause),
                )))
            }
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(_))))
            | FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_)) => Err(LetterStop::Refused),
            FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => Ok(
                ExpressionReading::Undefined(UndefinedCause::Family(cause.undefined_record())),
            ),
            #[cfg(seam_probe_eval_downstream)]
            FamilyOutcome::__SeamProbe => unreachable!("probe outcome is not constructed here"),
        }
    }

    fn bindings(&self, position: TemporalPosition) -> Result<Vec<Value>, LetterStop> {
        let sample = self.sample(position)?;
        let mut bindings = vec![sample.clone()];
        if self.node.clause().trigger().is_some() {
            bindings.push(sample);
        }
        bindings.extend(self.captures.iter().cloned());
        Ok(bindings)
    }
}

enum ExpressionReading {
    Defined(Value),
    Undefined(UndefinedCause),
}

impl TraceSubjectLetters<'_> {
    fn read_atom(
        &mut self,
        atom: SourceFormulaNodeId,
        position: TemporalPosition,
        exec: &Exec,
    ) -> Result<AtomReading, LetterStop> {
        if let Some(letter) = self.samples.letter(position.index()) {
            let reading = letter
                .atom(atom.index())
                .map(TapeReading::reading)
                .ok_or_else(|| fault("tape-letter-reads-every-atom"))?;
            if matches!(
                &reading,
                AtomReading::Undefined(UndefinedCause::InsufficientData(_))
            ) {
                self.undefined_atom = Some(atom.index());
            }
            self.atom_values.insert(
                (atom.index(), position.index()),
                match reading {
                    AtomReading::True => Some(true),
                    AtomReading::False => Some(false),
                    AtomReading::Undefined(_) => None,
                },
            );
            return Ok(reading);
        }
        if let Some(expressions) = self
            .node
            .aggregates()
            .get(&atom.index())
            .map(|aggregate| aggregate.read())
        {
            let checked = self
                .node
                .clause()
                .aggregates()
                .get(&atom.index())
                .ok_or_else(|| fault("aggregate-term-retained"))?;
            let bindings = self.bindings(position)?;
            let (threshold_body, threshold_slots) = expressions.threshold;
            let threshold = match self.evaluate(threshold_body, threshold_slots, bindings, exec)? {
                ExpressionReading::Defined(value) => value,
                ExpressionReading::Undefined(cause) => return Ok(AtomReading::Undefined(cause)),
            };
            let threshold = match threshold {
                Value::Integer(value) => Rational::from_integer(value),
                Value::Rational(value) => value,
                _ => return Err(fault("aggregate-threshold-is-number")),
            };
            let aggregate = AggregateAtom::of_checked(checked, threshold)
                .map_err(|_| fault("checked-aggregate-term-is-valid"))?;
            let mut source = SubjectWindowSource {
                package: self.package,
                expressions,
                samples: self.samples,
                captures: &self.captures,
                subject_trigger: self.node.clause().trigger().is_some(),
            };
            let reading = aggregate.evaluate(
                &self.trace,
                &mut source,
                self.max_window_values,
                position,
                exec,
            )?;
            if matches!(
                &reading,
                AtomReading::Undefined(UndefinedCause::InsufficientData(_))
            ) {
                self.undefined_atom = Some(atom.index());
            }
            self.atom_values.insert(
                (atom.index(), position.index()),
                match reading {
                    AtomReading::True => Some(true),
                    AtomReading::False => Some(false),
                    AtomReading::Undefined(_) => None,
                },
            );
            return Ok(reading);
        }
        let (body, slots) = self
            .node
            .conditions()
            .get(&atom.index())
            .map(|(body, slots)| (body.root(), *slots))
            .ok_or_else(|| fault("holds-condition-retained"))?;
        let bindings = self.bindings(position)?;
        let reading = match self.evaluate(body, slots, bindings, exec)? {
            ExpressionReading::Defined(Value::Boolean(true)) => Ok(AtomReading::True),
            ExpressionReading::Defined(Value::Boolean(false)) => Ok(AtomReading::False),
            ExpressionReading::Defined(_) => Err(fault("holds-condition-is-boolean")),
            ExpressionReading::Undefined(cause) => Ok(AtomReading::Undefined(cause)),
        }?;
        self.atom_values.insert(
            (atom.index(), position.index()),
            match reading {
                AtomReading::True => Some(true),
                AtomReading::False => Some(false),
                AtomReading::Undefined(_) => None,
            },
        );
        Ok(reading)
    }
}

impl TemporalLetters for TraceSubjectLetters<'_> {
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        exec: &Exec,
    ) -> Result<AtomReading, LetterStop> {
        let reading = self.read_atom(
            SourceFormulaNodeId::from_arena_index(atom.index()),
            position,
            exec,
        )?;
        if let AtomReading::Undefined(cause) = &reading {
            if !matches!(cause, UndefinedCause::InsufficientData(_))
                && self.first_undefined.is_none()
            {
                self.first_undefined = Some(FirstUndefined {
                    locus: ObservedLocus::Atom(atom),
                    position,
                    cause: cause.clone(),
                });
            }
        }
        Ok(reading)
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        exec: &Exec,
    ) -> Result<AtomReading, LetterStop> {
        let Some((guard, slots)) = self.node.guard().map(|(body, slots)| (body.root(), slots))
        else {
            return Ok(AtomReading::True);
        };
        if let Some(letter) = self.samples.letter(position.index()) {
            return match letter.activation() {
                Some(true) => Ok(AtomReading::True),
                Some(false) => Ok(AtomReading::False),
                None => Err(fault("tape-letter-reads-the-guard")),
            };
        }
        let sample = self.sample(position)?;
        match self.evaluate(guard, slots, vec![sample.clone(), sample], exec)? {
            ExpressionReading::Defined(Value::Boolean(true)) => Ok(AtomReading::True),
            ExpressionReading::Defined(Value::Boolean(false)) => Ok(AtomReading::False),
            ExpressionReading::Defined(_) => Err(fault("activation-guard-is-boolean")),
            ExpressionReading::Undefined(cause) => Ok(AtomReading::Undefined(cause)),
        }
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        exec: &Exec,
    ) -> Result<CaptureReading, LetterStop> {
        if let Some(letter) = self.samples.letter(position.index()) {
            // The captures were fixed when the tape read this position; the
            // state carries their values (FR-860).
            return if letter.captures() {
                self.captures = self.samples.fixed_captures().to_vec();
                self.fixed.insert(position.index(), self.captures.clone());
                Ok(CaptureReading::Fixed)
            } else {
                Err(fault("tape-letter-reads-the-captures"))
            };
        }
        self.captures.clear();
        let mut bindings = vec![self.sample(position)?];
        if self.node.clause().trigger().is_some() {
            bindings.push(bindings[0].clone());
        }
        for index in 0..self.node.clause().captures().len() {
            let Some((body, slots)) = self
                .node
                .captures()
                .get(index)
                .map(|(body, slots)| (body.root(), *slots))
            else {
                return Err(fault("capture-expression-retained"));
            };
            let value = self.evaluate(body, slots, bindings.clone(), exec)?;
            match value {
                ExpressionReading::Defined(value) => {
                    self.captures.push(value.clone());
                    bindings.push(value);
                }
                ExpressionReading::Undefined(cause) => {
                    let capture = self
                        .node
                        .clause()
                        .captures()
                        .get(index)
                        .map(|(name, _)| name.to_owned())
                        .ok_or_else(|| fault("capture-name-retained"))?;
                    // FR-860 "Capture faults": the undefined activation is
                    // located at the capture's initializer.
                    if self.first_undefined.is_none() {
                        self.first_undefined = Some(FirstUndefined {
                            locus: ObservedLocus::Capture(capture.clone()),
                            position,
                            cause: cause.clone(),
                        });
                    }
                    return Ok(CaptureReading::Undefined { capture, cause });
                }
            }
        }
        self.fixed.insert(position.index(), self.captures.clone());
        Ok(CaptureReading::Fixed)
    }

    fn reads_captures(&self, atom: FormulaNodeId) -> bool {
        self.node
            .atom_reads_captures(SourceFormulaNodeId::from_arena_index(atom.index()))
    }

    fn select_activation(&mut self, activation: TemporalPosition) -> Result<(), LetterStop> {
        let fixed = self
            .fixed
            .get(&activation.index())
            .ok_or_else(|| fault("selected-activation-fixed-its-captures"))?;
        self.captures.clone_from(fixed);
        Ok(())
    }
}

struct SubjectWindowSource<'a> {
    package: &'a fsl_package::CheckedPackage,
    expressions: CheckedAggregateConditionsRef<'a>,
    samples: SubjectSamples<'a>,
    captures: &'a [Value],
    subject_trigger: bool,
}

impl SubjectWindowSource<'_> {
    fn read(
        &mut self,
        expression: Option<(CheckedNode<'_>, usize)>,
        position: TemporalPosition,
        exec: &Exec,
    ) -> Result<WindowRead<Value>, LetterStop> {
        let (body, slots) = expression.ok_or_else(|| fault("aggregate-expression-present"))?;
        let Some(sample) = self.samples.get(position.index()).cloned() else {
            return Ok(WindowRead::Missing);
        };
        let mut bindings = vec![sample.clone()];
        if self.subject_trigger {
            bindings.push(sample);
        }
        bindings.extend(self.captures.iter().cloned());
        let predicate = Predicate { body, slots };
        let env = Default::default();
        let evaluation = fsl_eval::value::evaluate_state_predicate_with(
            self.package,
            &predicate,
            &env,
            None,
            bindings,
            exec,
        )
        .map_err(|_| fault("aggregate-expression-call"))?;
        if let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = &evaluation.outcome {
            let outcome = fsl_eval::simulation::model::ClauseOutcome::family_refusal(
                cause.as_ref(),
                evaluation.location.as_ref(),
            );
            if outcome.allocation_stop().is_some() {
                return Err(LetterStop::NativeConstruction(Box::new(outcome)));
            }
        }
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => Ok(WindowRead::Defined(value)),
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(undefined)))) => {
                Ok(WindowRead::Undefined(UndefinedCause::Kernel(undefined)))
            }
            FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => Ok(
                WindowRead::Undefined(UndefinedCause::Family(cause.undefined_record())),
            ),
            FamilyOutcome::Evaluated(Outcome::Stopped(
                stop @ (Stop::ValueLimit { .. } | Stop::Cancelled { .. } | Stop::Physical(_)),
            )) => {
                Err(stop_letter(stop, exec))
            }
            FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) => {
                Err(LetterStop::FamilyIncomplete(Box::new(
                    fsl_eval::semantic_incomplete::snapshot(cause),
                )))
            }
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(_))))
            | FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_)) => Err(LetterStop::Refused),
            #[cfg(seam_probe_eval_downstream)]
            FamilyOutcome::__SeamProbe => unreachable!("probe outcome is not constructed here"),
        }
    }
}

impl WindowSource for SubjectWindowSource<'_> {
    fn admits(
        &mut self,
        position: TemporalPosition,
        exec: &Exec,
    ) -> Result<WindowRead<bool>, LetterStop> {
        let filter = self.expressions.filter;
        match filter {
            None => Ok(WindowRead::Defined(true)),
            Some(expression) => match self.read(Some(expression), position, exec)? {
                WindowRead::Defined(Value::Boolean(value)) => Ok(WindowRead::Defined(value)),
                WindowRead::Defined(_) => Err(fault("aggregate-filter-is-boolean")),
                WindowRead::Undefined(cause) => Ok(WindowRead::Undefined(cause)),
                WindowRead::Missing => Ok(WindowRead::Missing),
            },
        }
    }

    fn value(
        &mut self,
        position: TemporalPosition,
        exec: &Exec,
    ) -> Result<WindowRead<Rational>, LetterStop> {
        let expression = self.expressions.value;
        match self.read(expression, position, exec)? {
            WindowRead::Defined(Value::Integer(value)) => {
                Ok(WindowRead::Defined(Rational::from_integer(value)))
            }
            WindowRead::Defined(Value::Rational(value)) => Ok(WindowRead::Defined(value)),
            WindowRead::Defined(_) => Err(fault("aggregate-value-is-number")),
            WindowRead::Undefined(cause) => Ok(WindowRead::Undefined(cause)),
            WindowRead::Missing => Ok(WindowRead::Missing),
        }
    }

    fn predicate(
        &mut self,
        position: TemporalPosition,
        exec: &Exec,
    ) -> Result<WindowRead<bool>, LetterStop> {
        let expression = self.expressions.predicate;
        match self.read(expression, position, exec)? {
            WindowRead::Defined(Value::Boolean(value)) => Ok(WindowRead::Defined(value)),
            WindowRead::Defined(_) => Err(fault("aggregate-predicate-is-boolean")),
            WindowRead::Undefined(cause) => Ok(WindowRead::Undefined(cause)),
            WindowRead::Missing => Ok(WindowRead::Missing),
        }
    }
}

/// Builds a fault for a trace-subject temporal letter.
fn fault(invariant: &'static str) -> LetterStop {
    LetterStop::Fault(fsl_replay_base::fault::identity(
        "FR-330.trace-subject",
        invariant,
    ))
}

/// The letter stop of a value, storage, deadline or cancellation `stop`: its
/// record, so the cause reaches the verdict as observed.
fn stop_letter(stop: Stop, exec: &Exec) -> LetterStop {
    match exec.stop_record(stop) {
        Ok(record) => LetterStop::Incomplete(record),
        Err(_) => fault("physical-stop-has-no-record"),
    }
}

/// A source input refusal before any condition is evaluated.
#[derive(Debug)]
pub enum SourceSubjectRefusal {
    /// The original source declares no such clause.
    MissingName,
    /// The selected source subject, profile or sample is not admitted.
    InvalidValue,
    /// A bound, storage, deadline or cancellation stop ended the run before
    /// any condition was evaluated.
    Stopped(Box<StopRecord>),
}

/// The native evaluation, before diagnostic work.
pub struct SourceSubjectRun<'a> {
    /// The same checked clause selected before evaluation.
    pub node: &'a CheckedTemporalClauseNode,
    /// The evaluator's original outcome or refusal.
    pub result: Result<TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
    /// Whether the closed trace had no active clause instance.
    pub inactive: bool,
    /// The last data-shortfall atom read.
    pub undefined_atom: Option<usize>,
    /// The first undefined reading other than a data shortfall.
    pub first_undefined: Option<FirstUndefined>,
    /// Atom observations in their original node and position coordinates.
    pub atom_values: BTreeMap<(usize, u64), Option<bool>>,
    /// The original refused condition evaluation, when present.
    pub refused: Option<filament_eval::Evaluation>,
    /// The original usage snapshot taken before diagnostic work.
    pub usage: crate::clause_usage::ClauseRunUsage,
}

/// Evaluate the original source clause over its admitted finite or carried input.
#[implements("FR-330-AC-17", "FR-283-AC-11", "FR-895-AC-72", "FR-895-AC-73")]
pub fn run_source_subject<'a>(
    package: &'a fsl_package::CheckedPackage,
    name: &str,
    subject: &ValueType,
    input: SubjectInput<'_>,
    max_window_values: u64,
    exec: &Exec,
) -> Result<SourceSubjectRun<'a>, SourceSubjectRefusal> {
    let Some(node) = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
    else {
        return Err(SourceSubjectRefusal::MissingName);
    };
    if !fsl_eval::temporal::samples_subject_admitted(node.clause(), false) {
        return Err(SourceSubjectRefusal::InvalidValue);
    }
    let record_type = match subject {
        ValueType::Composite(key) => package
            .checked()
            .scope()
            .types()
            .composite(key.clone())
            .is_some_and(|declaration| matches!(declaration.shape(), CompositeShape::Record(_))),
        _ => false,
    };
    let matches_subject = *subject == node.clause().over().1;
    let profile = node.clause().profile();
    let samples = match input {
        SubjectInput::Direct(values) if profile == TemporalProfile::EventPositionFalseExtension => {
            SubjectSamples::Values(values)
        }
        SubjectInput::Finite(samples) if profile_reads(profile).contains(&"finite") => samples,
        SubjectInput::Direct(_) | SubjectInput::Finite(_) => {
            return Err(SourceSubjectRefusal::InvalidValue);
        }
    };
    if samples.len() == 0 || !record_type || !matches_subject {
        return Err(SourceSubjectRefusal::InvalidValue);
    }
    for sample in samples.admitted() {
        if !package
            .checked()
            .scope()
            .types()
            .admits(subject, sample)
            .is_ok_and(|admitted| admitted)
        {
            return Err(SourceSubjectRefusal::InvalidValue);
        }
    }
    let len = samples.len();
    // A deadline or cancel before the first evaluation is the run's stop.
    exec.poll().map_err(SourceSubjectRefusal::Stopped)?;
    let mut letters = TraceSubjectLetters {
        package,
        node,
        samples,
        max_window_values,
        trace: WindowTrace::positions(len),
        captures: samples.fixed_captures().to_vec(),
        atom_values: BTreeMap::new(),
        undefined_atom: None,
        first_undefined: None,
        refused: None,
        fixed: BTreeMap::new(),
    };
    let evaluator_clause = node.clause();
    let (result, inactive) = fsl_eval::temporal::evaluate_reporting_inactive(
        evaluator_clause,
        TemporalTrace::Finite { len },
        &mut letters,
        exec,
    );
    let first_undefined = letters.first_undefined.take();
    let usage = crate::clause_usage::ClauseRunUsage::default();

    Ok(SourceSubjectRun {
        node,
        result,
        inactive,
        undefined_atom: letters.undefined_atom,
        first_undefined,
        atom_values: letters.atom_values,
        refused: letters.refused.take(),
        usage,
    })
}

/// Read typed finite samples under the recording's original source and execution context.
#[implements("FR-283-AC-11", "FR-895-AC-72", "FR-895-AC-73")]
pub fn run_source_finite_subject<'a>(
    package: &'a fsl_package::CheckedPackage,
    name: &str,
    subject: &ValueType,
    samples: &[Value],
    max_window_values: u64,
    exec: &Exec,
) -> Result<SourceSubjectRun<'a>, SourceSubjectRefusal> {
    run_source_subject(
        package,
        name,
        subject,
        SubjectInput::Finite(SubjectSamples::Values(samples)),
        max_window_values,
        exec,
    )
}

/// The checked temporal profiles' admitted trace kinds.
pub fn profile_reads(profile: TemporalProfile) -> &'static [&'static str] {
    match profile {
        TemporalProfile::EventPositionFalseExtension
        | TemporalProfile::FixedSampleFalseExtension => &["finite", "progressed"],
        TemporalProfile::InfiniteTrace => &["finite", "lasso", "model"],
        TemporalProfile::TimestampedEventFiniteWindow => &["timestamped"],
        TemporalProfile::Timed => &["timed"],
    }
}
