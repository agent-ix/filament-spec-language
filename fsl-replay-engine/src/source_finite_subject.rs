// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native source record-sample evaluation shared by finite and carried adapters.

use filament_checked::model::state_graph::StatePredicate;
use filament_checked::model::temporal::{
    CheckedAggregateConditionsRef, CheckedTemporalClauseNode, FormulaNode, FormulaNodeId,
    FormulaNodeId as SourceFormulaNodeId, TemporalProfile,
};
use filament_checked::CheckedNode;
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{Integer, Outcome, Rational, SemanticStop, Stop, Value, ValueType};
use filament_semantic_value::declaration::{CompositeShape, EnvironmentError};
use fsl_eval::context::EvalContext;
use fsl_eval::temporal::{
    AggregateAtom, AtomReading, CaptureReading, FirstUndefined, LetterStop, LetterTape,
    ObservedLocus, TapeEntry, TapeLetter, TapeReading, TemporalLetters, TemporalOutcome,
    TemporalPosition, TemporalTrace, TermError, UndefinedCause, WindowRead, WindowSource,
    WindowTrace,
};
use fsl_replay_spine::spine::{TemporalUndefinedCause, TemporalVerdict};
use ix_trace_rs::implements;
use std::collections::BTreeMap;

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
                TapeEntry::Held(_)
                | TapeEntry::Anchored(..)
                | TapeEntry::Object(_)
                | TapeEntry::ObjectSlot(_) => None,
            },
        }
    }
}

/// A sample's letter and, beside it, the captures the reading fixed:
/// `None` when it left the origin captures as they were.
pub type SubjectLetter = (TapeLetter, Option<Vec<Value>>);

/// FR-820: read the newest sample, at `position`, of a trace-subject clause
/// into its letter. `samples` holds the earlier letters, the samples still
/// held by value (the newest included) and the origin captures. Every `holds`
/// and aggregate atom, the guard and, at an activation, the captures are read
/// once; a reading that does not reduce to a letter returns `Ok(None)`, so the
/// caller holds the sample by value. Beside the letter are the captures fixed
/// here, `None` when the reading left the origin captures as they were.
///
/// # Errors
///
/// The stop of the route while the sample is read ([`LetterStop::Incomplete`]
/// or [`LetterStop::Encoding`]): it is carried, never read as a letter.
pub fn read_subject_letter(
    package: &fsl_package::CheckedPackage,
    node: &CheckedTemporalClauseNode,
    samples: SubjectSamples<'_>,
    position: u64,
    max_window_values: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<SubjectLetter>, LetterStop> {
    let Some(len) = position.checked_add(1) else {
        return Ok(None);
    };
    let mut letters = TraceSubjectLetters::new(package, node, samples, max_window_values, len);
    let at = TemporalPosition::new(position);
    let clause = node.clause();
    let activates = match clause.activation() {
        filament_checked::model::temporal::Activation::Origin => position == 0,
        filament_checked::model::temporal::Activation::Each { .. } => true,
    };
    let activation = match clause.activation() {
        filament_checked::model::temporal::Activation::Each { guarded: true } => {
            match read(letters.activation(at, ctx))? {
                Some(AtomReading::True) => Some(true),
                Some(AtomReading::False) => Some(false),
                Some(AtomReading::Undefined(_)) | None => return Ok(None),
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
        return Ok(None);
    }
    let captures = if captured && activates {
        match read(letters.captures(at, ctx))? {
            Some(CaptureReading::Fixed) => true,
            Some(CaptureReading::Undefined { .. }) | None => return Ok(None),
        }
    } else {
        false
    };
    let formula = clause.formula();
    let mut atoms = Vec::new();
    for (index, formula_node) in formula.nodes().iter().enumerate() {
        if matches!(formula_node, FormulaNode::Holds | FormulaNode::Aggregate) {
            let Some(id) = formula.node_id(index) else {
                return Ok(None);
            };
            let Some(reading) = read(letters.read_atom(id, at, ctx))? else {
                return Ok(None);
            };
            let Some(reading) = TapeReading::of(&reading) else {
                return Ok(None);
            };
            atoms.push((index, reading));
        }
    }
    Ok(Some((
        TapeLetter::new(atoms, activation, captures),
        letters.take_captures(),
    )))
}

/// A letter's reading, `None` when it gives none; the route's stop is
/// carried.
fn read<T>(reading: Result<T, LetterStop>) -> Result<Option<T>, LetterStop> {
    match reading {
        Ok(reading) => Ok(Some(reading)),
        Err(stop @ (LetterStop::Incomplete(_) | LetterStop::Encoding(_))) => Err(stop),
        Err(_) => Ok(None),
    }
}

/// FR-330's direct entry promises closed event positions. FR-283 lets the
/// checked profile determine the reading of finite samples.
pub enum SubjectInput<'a> {
    /// The closed event values of the direct entry.
    Direct(&'a [Value]),
    /// The finite samples the checked profile reads.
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
    /// The captures as the reading left them; `None` when it left the
    /// caller's as they were.
    pub captures: Option<Vec<Value>>,
}

/// FR-820: read the sample at the stream's next position, which `values`
/// holds beside the earlier samples its window aggregates read, into the
/// carried `stream` of the trace-subject clause `node`, the streaming form of
/// [`run_source_subject`]. `captures` are the captures the earlier positions fixed.
///
/// # Errors
///
/// [`StreamStop`](fsl_eval::temporal::StreamStop) when the route stops; the
/// stream is unchanged.
pub fn push_subject_sample(
    package: &fsl_package::CheckedPackage,
    node: &CheckedTemporalClauseNode,
    stream: &mut fsl_eval::temporal::ClauseStream,
    values: &BTreeMap<u64, Value>,
    captures: &[Value],
    max_window_values: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<SubjectRead, fsl_eval::temporal::StreamStop> {
    let empty = LetterTape::new();
    let position = stream.len();
    let mut letters = TraceSubjectLetters::new(
        package,
        node,
        carried(values, captures, &empty, position),
        max_window_values,
        position.saturating_add(1),
    );
    stream.push(
        node.clause(),
        &mut letters,
        TemporalPosition::new(position),
        ctx,
    )?;
    Ok(letters.into_read())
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
    ctx: &mut EvalContext<'_>,
) -> SubjectRead {
    let Some(position) = stream.stopped() else {
        return SubjectRead::default();
    };
    let empty = LetterTape::new();
    let mut letters = TraceSubjectLetters::new(
        package,
        node,
        carried(values, captures, &empty, position),
        max_window_values,
        position.saturating_add(1),
    );
    stream.reread_stop(
        node.clause(),
        &mut letters,
        TemporalPosition::new(position),
        ctx,
    );
    letters.into_read()
}

/// FR-820: the samples of a carried state at its newest `position`: `values`
/// holds the samples its window aggregates still read, by position, the
/// newest included.
fn carried<'a>(
    values: &'a BTreeMap<u64, Value>,
    captures: &'a [Value],
    empty: &'a LetterTape,
    position: u64,
) -> SubjectSamples<'a> {
    SubjectSamples::Tape {
        tape: empty,
        values,
        captures,
        len: position.saturating_add(1),
    }
}

/// FR-330: the temporal verdict a monitor outcome is; `undefined_atom`
/// names the atom an insufficient-data outcome is short at.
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
    atom_values: BTreeMap<(usize, u64), Option<bool>>,
    undefined_atom: Option<usize>,
    /// The first undefined reading of an atom that is not a data shortfall.
    first_undefined: Option<FirstUndefined>,
    /// The S6a evaluation of the first condition whose evaluation was
    /// refused, kept whole for the report (FR-327 "Refused condition").
    refused: Option<filament_eval::Evaluation>,
    /// The captures each activation fixed, by its position (FR-860).
    fixed: BTreeMap<u64, Fixed>,
    /// The captures the next reading binds.
    current: Current,
}

/// The captures one activation fixed (FR-860).
enum Fixed {
    /// The origin captures the samples carry.
    Origin,
    /// Captures this reading evaluated.
    Read(Vec<Value>),
}

/// The captures the next reading binds.
enum Current {
    /// The origin captures the samples carry.
    Origin,
    /// Those an activation fixed, by its position.
    At(u64),
    /// Those read before a capture was undefined.
    Partial(Vec<Value>),
}

impl<'a> TraceSubjectLetters<'a> {
    fn new(
        package: &'a fsl_package::CheckedPackage,
        node: &'a CheckedTemporalClauseNode,
        samples: SubjectSamples<'a>,
        max_window_values: u64,
        len: u64,
    ) -> Self {
        Self {
            package,
            node,
            samples,
            max_window_values,
            trace: WindowTrace::positions(len),
            atom_values: BTreeMap::new(),
            undefined_atom: None,
            first_undefined: None,
            refused: None,
            fixed: BTreeMap::new(),
            current: Current::Origin,
        }
    }

    /// The captures the next reading binds.
    fn captures_bound(&self) -> &[Value] {
        match &self.current {
            Current::Origin => self.samples.fixed_captures(),
            Current::At(position) => match self.fixed.get(position) {
                Some(Fixed::Read(captures)) => captures,
                Some(Fixed::Origin) | None => self.samples.fixed_captures(),
            },
            Current::Partial(captures) => captures,
        }
    }

    /// The captures as the reading left them, moved out; `None` when they
    /// are the origin captures the samples carry.
    fn take_captures(&mut self) -> Option<Vec<Value>> {
        match std::mem::replace(&mut self.current, Current::Origin) {
            Current::Origin => None,
            Current::At(position) => match self.fixed.remove(&position) {
                Some(Fixed::Read(captures)) => Some(captures),
                Some(Fixed::Origin) | None => None,
            },
            Current::Partial(captures) => Some(captures),
        }
    }

    fn into_read(mut self) -> SubjectRead {
        let captures = self.take_captures();
        SubjectRead {
            undefined_atom: self.undefined_atom,
            first_undefined: self.first_undefined,
            atom_values: self.atom_values,
            captures,
        }
    }

    /// The sample at `position`, copied under the route's bounds.
    fn sample(
        &self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<Value, LetterStop> {
        let sample = self
            .samples
            .get(position.index())
            .ok_or_else(|| fault("position-has-record-sample"))?;
        copy(sample, ctx)
    }

    fn evaluate(
        &mut self,
        body: CheckedNode<'_>,
        slots: usize,
        bindings: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ExpressionReading, LetterStop> {
        let predicate = Predicate { body, slots };
        let environment = Default::default();
        let evaluation = fsl_eval::value::evaluate_state_predicate_with(
            self.package,
            &predicate,
            &environment,
            None,
            bindings,
            ctx,
        )
        .map_err(|_error| fault("record-expression-evaluation"))?;
        match expression_reading(evaluation, ctx)? {
            Read::Reading(reading) => Ok(reading),
            Read::Refused(evaluation) => {
                self.refused.get_or_insert(*evaluation);
                Err(LetterStop::Refused)
            }
        }
    }

    fn bindings(
        &self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<Value>, LetterStop> {
        let mut bindings = vec![self.sample(position, ctx)?];
        if self.node.clause().trigger().is_some() {
            bindings.push(self.sample(position, ctx)?);
        }
        for capture in self.captures_bound() {
            bindings.push(copy(capture, ctx)?);
        }
        Ok(bindings)
    }
}

enum ExpressionReading {
    Defined(Value),
    Undefined(UndefinedCause),
}

/// An expression's evaluation, read: its value or undefined cause, or the
/// refused evaluation kept whole.
enum Read {
    Reading(ExpressionReading),
    Refused(Box<filament_eval::Evaluation>),
}

/// Read an expression's `evaluation`. A semantic undefined is the
/// expression's undefined cause and any other semantic or physical stop a
/// refusal; a bound or an interruption is the route's stop, carried.
fn expression_reading(
    evaluation: filament_eval::Evaluation,
    ctx: &EvalContext<'_>,
) -> Result<Read, LetterStop> {
    if let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = &evaluation.outcome {
        let outcome = fsl_eval::simulation::model::ClauseOutcome::family_refusal(
            cause.as_ref(),
            evaluation.location.as_ref(),
        );
        if outcome.allocation_stop().is_some() {
            return Err(LetterStop::NativeConstruction(Box::new(outcome)));
        }
    }
    match &evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(_)))) => {}
        FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => {
            return match ctx.portable_stop(stop.clone(), evaluation.stop.as_deref()) {
                Ok(record) => Err(LetterStop::Incomplete(record)),
                Err(_) => Ok(Read::Refused(Box::new(evaluation))),
            };
        }
        FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_)) => {
            return Ok(Read::Refused(Box::new(evaluation)));
        }
        _ => {}
    }
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => {
            Ok(Read::Reading(ExpressionReading::Defined(value)))
        }
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            undefined,
        )))) => Ok(Read::Reading(ExpressionReading::Undefined(
            UndefinedCause::Kernel(undefined),
        ))),
        FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) => Err(
            LetterStop::FamilyIncomplete(Box::new(fsl_eval::semantic_incomplete::snapshot(cause))),
        ),
        FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => Ok(Read::Reading(
            ExpressionReading::Undefined(UndefinedCause::Family(cause.undefined_record())),
        )),
        FamilyOutcome::Evaluated(Outcome::Stopped(_))
        | FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_)) => Err(LetterStop::Refused),
        #[cfg(seam_probe_eval_downstream)]
        FamilyOutcome::__SeamProbe => unreachable!("probe outcome is not constructed here"),
    }
}

impl TraceSubjectLetters<'_> {
    fn read_atom(
        &mut self,
        atom: SourceFormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        if let Some(letter) = self.samples.letter(position.index()) {
            let reading = letter
                .atom(atom.index())
                .map(TapeReading::reading)
                .ok_or_else(|| fault("tape-letter-reads-every-atom"))?;
            self.record(atom, position, &reading);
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
            let bindings = self.bindings(position, ctx)?;
            let (threshold_body, threshold_slots) = expressions.threshold;
            let threshold = match self.evaluate(threshold_body, threshold_slots, bindings, ctx)? {
                ExpressionReading::Defined(value) => value,
                ExpressionReading::Undefined(cause) => return Ok(AtomReading::Undefined(cause)),
            };
            let threshold = match threshold {
                Value::Integer(value) => rational(&value, ctx)?,
                Value::Rational(value) => value,
                _ => return Err(fault("aggregate-threshold-is-number")),
            };
            let aggregate =
                AggregateAtom::of_checked(checked, threshold, ctx.bounds(), ctx.builder())
                    .map_err(|error| match error {
                        TermError::Stopped(stop) => kernel(ctx, stop),
                        TermError::Refused(_) => fault("checked-aggregate-term-is-valid"),
                    })?;
            let mut source = SubjectWindowSource {
                package: self.package,
                expressions,
                samples: self.samples,
                captures: self.captures_bound(),
                subject_trigger: self.node.clause().trigger().is_some(),
            };
            let reading = aggregate.evaluate(
                &self.trace,
                &mut source,
                self.max_window_values,
                position,
                ctx,
            )?;
            self.record(atom, position, &reading);
            return Ok(reading);
        }
        let (body, slots) = self
            .node
            .conditions()
            .get(&atom.index())
            .map(|(body, slots)| (body.root(), *slots))
            .ok_or_else(|| fault("holds-condition-retained"))?;
        let bindings = self.bindings(position, ctx)?;
        let reading = match self.evaluate(body, slots, bindings, ctx)? {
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

    /// Record the `reading` of `atom` at `position`, and a data shortfall.
    fn record(
        &mut self,
        atom: SourceFormulaNodeId,
        position: TemporalPosition,
        reading: &AtomReading,
    ) {
        if matches!(
            reading,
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
    }
}

impl TemporalLetters for TraceSubjectLetters<'_> {
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let reading = self.read_atom(
            SourceFormulaNodeId::from_arena_index(atom.index()),
            position,
            ctx,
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
        ctx: &mut EvalContext<'_>,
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
        let bindings = vec![self.sample(position, ctx)?, self.sample(position, ctx)?];
        match self.evaluate(guard, slots, bindings, ctx)? {
            ExpressionReading::Defined(Value::Boolean(true)) => Ok(AtomReading::True),
            ExpressionReading::Defined(Value::Boolean(false)) => Ok(AtomReading::False),
            ExpressionReading::Defined(_) => Err(fault("activation-guard-is-boolean")),
            ExpressionReading::Undefined(cause) => Ok(AtomReading::Undefined(cause)),
        }
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, LetterStop> {
        if let Some(letter) = self.samples.letter(position.index()) {
            // The captures were fixed when the tape read this position; the
            // state carries their values (FR-860).
            return if letter.captures() {
                self.fixed.insert(position.index(), Fixed::Origin);
                self.current = Current::At(position.index());
                Ok(CaptureReading::Fixed)
            } else {
                Err(fault("tape-letter-reads-the-captures"))
            };
        }
        let mut bindings = vec![self.sample(position, ctx)?];
        if self.node.clause().trigger().is_some() {
            bindings.push(self.sample(position, ctx)?);
        }
        let count = self.node.clause().captures().len();
        let mut captured = Vec::with_capacity(count);
        for index in 0..count {
            let Some((body, slots)) = self
                .node
                .captures()
                .get(index)
                .map(|(body, slots)| (body.root(), *slots))
            else {
                return Err(fault("capture-expression-retained"));
            };
            let arguments = copy_all(&bindings, ctx)?;
            match self.evaluate(body, slots, arguments, ctx)? {
                ExpressionReading::Defined(value) => {
                    captured.push(copy(&value, ctx)?);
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
                    self.current = Current::Partial(captured);
                    return Ok(CaptureReading::Undefined { capture, cause });
                }
            }
        }
        self.fixed.insert(position.index(), Fixed::Read(captured));
        self.current = Current::At(position.index());
        Ok(CaptureReading::Fixed)
    }

    fn reads_captures(&self, atom: FormulaNodeId) -> bool {
        self.node
            .atom_reads_captures(SourceFormulaNodeId::from_arena_index(atom.index()))
    }

    fn select_activation(&mut self, activation: TemporalPosition) -> Result<(), LetterStop> {
        if !self.fixed.contains_key(&activation.index()) {
            return Err(fault("selected-activation-fixed-its-captures"));
        }
        self.current = Current::At(activation.index());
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<Value>, LetterStop> {
        let (body, slots) = expression.ok_or_else(|| fault("aggregate-expression-present"))?;
        let Some(sample) = self.samples.get(position.index()) else {
            return Ok(WindowRead::Missing);
        };
        let mut bindings = vec![copy(sample, ctx)?];
        if self.subject_trigger {
            bindings.push(copy(sample, ctx)?);
        }
        for capture in self.captures {
            bindings.push(copy(capture, ctx)?);
        }
        let predicate = Predicate { body, slots };
        let env = Default::default();
        let evaluation = fsl_eval::value::evaluate_state_predicate_with(
            self.package,
            &predicate,
            &env,
            None,
            bindings,
            ctx,
        )
        .map_err(|_| fault("aggregate-expression-call"))?;
        match expression_reading(evaluation, ctx)? {
            Read::Reading(ExpressionReading::Defined(value)) => Ok(WindowRead::Defined(value)),
            Read::Reading(ExpressionReading::Undefined(cause)) => Ok(WindowRead::Undefined(cause)),
            Read::Refused(_) => Err(LetterStop::Refused),
        }
    }
}

impl WindowSource for SubjectWindowSource<'_> {
    fn admits(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        let filter = self.expressions.filter;
        match filter {
            None => Ok(WindowRead::Defined(true)),
            Some(expression) => match self.read(Some(expression), position, ctx)? {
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<Rational>, LetterStop> {
        let expression = self.expressions.value;
        match self.read(expression, position, ctx)? {
            WindowRead::Defined(Value::Integer(value)) => {
                Ok(WindowRead::Defined(rational(&value, ctx)?))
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        let expression = self.expressions.predicate;
        match self.read(expression, position, ctx)? {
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

/// The route's kernel `stop` in a letter's own work, carried as its record.
fn kernel(ctx: &EvalContext<'_>, stop: Stop) -> LetterStop {
    ctx.portable_stop(stop, None)
        .map_or_else(|_| fault("kernel-stop-is-portable"), LetterStop::Incomplete)
}

/// A copy of `value` under the route's bounds.
fn copy(value: &Value, ctx: &EvalContext<'_>) -> Result<Value, LetterStop> {
    value
        .checked_copy(ctx.bounds(), ctx.builder())
        .map_err(|stop| kernel(ctx, stop))
}

/// Copies of `values` under the route's bounds.
fn copy_all(values: &[Value], ctx: &EvalContext<'_>) -> Result<Vec<Value>, LetterStop> {
    values.iter().map(|value| copy(value, ctx)).collect()
}

/// The exact rational `value/1`, under the route's bounds.
fn rational(value: &Integer, ctx: &EvalContext<'_>) -> Result<Rational, LetterStop> {
    Rational::from_parts(value, &Integer::one(), ctx.bounds(), ctx.builder())
        .map_err(|stop| kernel(ctx, stop))
}

/// A source input refusal before any condition is evaluated.
#[derive(Debug)]
pub enum SourceSubjectRefusal {
    /// The original source declares no such clause.
    MissingName,
    /// The selected source subject, profile or sample is not admitted.
    InvalidValue,
    /// The caller's original cancellation was already latched.
    Cancelled(filament_exact::CancelCause),
    /// The route stopped on a bound or an interruption while the subject or
    /// a sample was admitted: no evaluation ran.
    Stopped(Stop),
}

/// The native evaluation, before diagnostic work.
pub struct SourceSubjectRun<'a> {
    /// The same checked clause selected before evaluation.
    pub node: &'a CheckedTemporalClauseNode,
    /// The evaluator's original outcome or refusal.
    pub result: Result<TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
    /// Whether the closed trace had no active clause instance.
    pub inactive: bool,
    /// The actual false position of the observed-position root.
    pub observed_false: Option<u64>,
    /// The last data-shortfall atom read.
    pub undefined_atom: Option<usize>,
    /// The first undefined reading other than a data shortfall.
    pub first_undefined: Option<FirstUndefined>,
    /// Atom observations in their original node and position coordinates.
    pub atom_values: BTreeMap<(usize, u64), Option<bool>>,
    /// The original refused condition evaluation, when present.
    pub refused: Option<filament_eval::Evaluation>,
}

/// Evaluate the original source clause over its admitted finite or carried
/// input, under the caller's route context.
///
/// # Errors
///
/// A refusal of the clause or its input, the caller's latched cancellation,
/// or the route's stop while the input is admitted.
#[implements("FR-330-AC-17", "FR-283-AC-11", "FR-895-AC-72", "FR-895-AC-73")]
pub fn run_source_subject<'a>(
    package: &'a fsl_package::CheckedPackage,
    name: &str,
    subject: &ValueType,
    input: SubjectInput<'_>,
    max_window_values: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<SourceSubjectRun<'a>, SourceSubjectRefusal> {
    evaluate_source_subject(package, name, subject, input, max_window_values, false, ctx)
}

/// Evaluate an ordinary source request through its checked subject route.
///
/// # Errors
///
/// As [`run_source_subject`].
pub fn run_ordinary_source_subject<'a>(
    package: &'a fsl_package::CheckedPackage,
    name: &str,
    subject: &ValueType,
    input: SubjectInput<'_>,
    max_window_values: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<SourceSubjectRun<'a>, SourceSubjectRefusal> {
    evaluate_source_subject(package, name, subject, input, max_window_values, true, ctx)
}

fn evaluate_source_subject<'a>(
    package: &'a fsl_package::CheckedPackage,
    name: &str,
    subject: &ValueType,
    input: SubjectInput<'_>,
    max_window_values: u64,
    ordinary_temporal: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<SourceSubjectRun<'a>, SourceSubjectRefusal> {
    if let Some(cause) = ctx.bounds().cancel().cause() {
        return Err(SourceSubjectRefusal::Cancelled(cause));
    }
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
    // A semantic stop of the admission refuses the value; a bound or an
    // interruption is the route's, carried.
    let stopped = |stop: Stop| match stop {
        Stop::Semantic(_) => SourceSubjectRefusal::InvalidValue,
        stop => SourceSubjectRefusal::Stopped(stop),
    };
    let types = package.checked().scope().types();
    let record_type = match subject {
        ValueType::Composite(key) => types
            .composite(key, ctx.bounds(), ctx.builder())
            .map_err(stopped)?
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
        match types.admits(subject, sample, ctx.bounds(), ctx.builder()) {
            Ok(true) => {}
            Ok(false) | Err(EnvironmentError::Failure(_)) => {
                return Err(SourceSubjectRefusal::InvalidValue)
            }
            Err(EnvironmentError::Stopped(stop)) => return Err(stopped(stop)),
        }
    }
    let len = samples.len();
    let mut letters = TraceSubjectLetters::new(package, node, samples, max_window_values, len);
    let (result, inactive, observed_false) =
        if fsl_eval::temporal::observed_root_atom(node.clause()).is_some() {
            let (result, at) =
                fsl_eval::temporal::evaluate_observed_root(node.clause(), len, &mut letters, ctx);
            (result, false, at)
        } else if let Some(result) = ordinary_temporal
            .then(|| {
                fsl_eval::temporal::evaluate_closed_sample_origin(
                    node.clause(),
                    TemporalTrace::Finite { len },
                    &mut letters,
                    ctx,
                )
            })
            .flatten()
        {
            (result, false, None)
        } else {
            let (result, inactive) = fsl_eval::temporal::evaluate_reporting_inactive(
                node.clause(), TemporalTrace::Finite { len }, &mut letters, ctx,
            );
            (result, inactive, None)
        };
    Ok(SourceSubjectRun {
        node,
        result,
        inactive,
        observed_false,
        undefined_atom: letters.undefined_atom,
        first_undefined: letters.first_undefined.take(),
        atom_values: letters.atom_values,
        refused: letters.refused.take(),
    })
}

/// Read typed finite samples under the caller's route context.
///
/// # Errors
///
/// As [`run_source_subject`].
#[implements("FR-283-AC-11", "FR-895-AC-72", "FR-895-AC-73")]
pub fn run_source_finite_subject<'a>(
    package: &'a fsl_package::CheckedPackage,
    name: &str,
    subject: &ValueType,
    samples: &[Value],
    max_window_values: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<SourceSubjectRun<'a>, SourceSubjectRefusal> {
    run_source_subject(
        package,
        name,
        subject,
        SubjectInput::Finite(SubjectSamples::Values(samples)),
        max_window_values,
        ctx,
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
