// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-330-AC-17: run a temporal clause over caller-supplied record samples.

use fsl_replay_spine::spine::clause_request::ClauseRunSourceExt as _;
use fsl_replay_base::result::TemporalDecisiveExt as _;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::state_graph::StatePredicate;
use filament_checked::model::temporal::CheckedAggregateConditionsRef;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::FormulaNodeId as SourceFormulaNodeId;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::model::temporal::UnaryTemporal;
use filament_checked::CheckedNode;
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{
    Cancel, Meter, Origin, Outcome, Rational, Role, ScalarLimits, Value, ValueType,
};
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::declaration::CompositeShape;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::temporal::{
    AggregateAtom, AtomReading, CaptureReading, FirstUndefined, LetterStop, LetterTape,
    ObservedLocus, TapeEntry, TapeLetter, TapeReading, TemporalLetters, TemporalOutcome,
    TemporalPosition, TemporalTrace, UndefinedCause, WindowRead, WindowSource, WindowTrace,
    DEFAULT_MAX_WINDOW_VALUES,
};
use fsl_foundation::source_map::NativeLanguage;
use fsl_semantics::model::observation::{DocumentProvision, ObservationLimits, Provisions};
use ix_trace_rs::implements;

use super::{
    front_end, ClauseDisposition, ClauseRunRefusal, ClauseRunReport, ClauseRunSource,
    ClauseRunUsage, CompiledRun, TemporalUndefinedCause,
};
/// Inputs for the non-model trace-subject clause route.
pub struct TraceSubjectClauseRequest {
    /// Program source bytes or an extracted native source.
    pub source: ClauseRunSource,
    /// The package manifest's top-level name.
    pub package_name: String,
    /// FR-056 package input.
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
    /// FR-099 dependency input.
    pub dependencies: super::DependencyInput,
    /// The selected temporal clause.
    pub name: String,
    /// The caller's declared record type for the samples.
    pub subject: ValueType,
    /// Ordered samples, one record for each event position.
    pub samples: Vec<Value>,
    /// Spine stage limits.
    pub limits: super::SpineLimits,
    /// Evaluation accounting limits.
    pub accounting: ScalarLimits,
}

/// Run one temporal clause on a closed finite event-position trace of record
/// samples. Model-subject clauses continue to use [`super::run_clause`].
#[implements("NFR-141-AC-10", "FR-330-AC-17")]
pub fn run_trace_subject_clause(
    request: TraceSubjectClauseRequest,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    let unit = request.source.unit();
    let parser_context = fsl_cst::ParserContext::new();
    if unit.bytes.is_empty() {
        return Err(ClauseRunRefusal::EmptySource);
    }
    let empty_report = |disposition| ClauseRunReport {
        binding: None,
        basis: super::undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        disposition,
        usage: ClauseRunUsage::default(),
        consequent_source_events: super::ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        ledger: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    };
    if let Some(language) = unit.language {
        if NativeLanguage::of(language).is_none() {
            return Ok(empty_report(ClauseDisposition::UnknownLanguage {
                language: language.to_owned(),
            }));
        }
    }
    let cancel = Cancel::new();
    let compile = || -> Result<_, front_end::FrontEndFailure> {
        let parsed = front_end::parse_with_context(
            &front_end::ParseRequest {
                source: unit.identity,
                path: unit.path,
                bytes: unit.bytes,
            },
            request.limits.source,
            &cancel,
            &parser_context,
        )?
        .into_value();
        if let Some(actual) = super::extracted_clause_count(&unit, &parsed).filter(|n| *n > 1) {
            return Ok(Err(actual));
        }
        let temporal_selections = temporal_clock_selections(&parsed);
        let models = front_end::select(&parsed, &request.packages, request.limits.model, &cancel)?
            .into_value();
        let checked = fsl_replay_engine::spine::check(
            fsl_replay_spine::spine::CheckSubject {
                parsed: &parsed,
                execution_points: Some(&fsl_replay_spine::spine::StateClauseExecutionPoints::new()),
            },
            fsl_replay_spine::spine::UnitCheckOptions {
                temporal_selections: &temporal_selections,
                ..fsl_replay_spine::spine::UnitCheckOptions::new(
                    request.package_name.clone(),
                    &models,
                    &request.dependencies,
                    request.limits,
                    &cancel,
                )
            },
        )?
        .into_value();
        let emitted = fsl_replay_engine::spine::package_with_temporal_selections(
            &checked,
            &temporal_selections,
            request.limits.package,
            &cancel,
        )?
        .into_value();
        Ok(Ok((models, checked, emitted)))
    };
    let (_models, checked, emitted) = match compile() {
        Ok(Ok(compiled)) => compiled,
        Ok(Err(actual)) => {
            return Ok(empty_report(ClauseDisposition::ExtractionClauseCount {
                actual,
            }));
        }
        Err(failure) => {
            let disposition = match front_end::refusal_or_fault(failure) {
                Ok(refusal) => ClauseDisposition::Compile(refusal),
                Err(fault) => ClauseDisposition::EvaluateFault(fault),
            };
            return Ok(empty_report(disposition));
        }
    };
    let package = checked.package();
    let empty_snapshots = DocumentProvision::default();
    let empty_invocations = DocumentProvision::default();
    let mut sources = Vec::with_capacity(1 + checked.libraries().len());
    sources.push(checked.source().clone());
    sources.extend(checked.libraries().iter().cloned());
    let run = CompiledRun {
        consequent_limits: None,
        packages: &request.packages,
        model_limits: request.limits.model,
        provisions: Provisions {
            snapshots: &empty_snapshots,
            invocations: &empty_invocations,
        },
        observation_limits: ObservationLimits::default(),
        accounting: request.accounting,
        package,
        package_name: &request.package_name,
        sources: &sources,
        progress_capacity: request.limits.progress.covered_positions,
        emit: request.limits.package.emit(),
    };
    let mut report = run_subject_observing(
        &run,
        &request.name,
        &request.subject,
        SubjectInput::Direct(&request.samples),
        DEFAULT_MAX_WINDOW_VALUES,
        None,
        &mut None,
    );
    report.binding = Some(Box::new(super::RunBinding {
        package_id: emitted.package().identity().clone(),
        claim: super::temporal_claim(package, &request.name),
    }));
    Ok(report)
}

/// Inputs for the non-model trace-subject clause route over a checked
/// package the caller already holds (FR-283 `Samples`).
pub struct PackageTraceSubjectRequest<'a> {
    /// The checked package the clause is declared in.
    pub package: &'a fsl_package::CheckedPackage,
    /// The unit's and each library's source the package was checked from.
    pub sources: &'a [fsl_foundation::source::Source],
    /// FR-056's package input.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// The limits the domain packages are re-normalized under.
    pub model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    /// The selected temporal clause.
    pub name: &'a str,
    /// The caller's declared record type for the samples.
    pub subject: &'a ValueType,
    /// Ordered samples, one record for each event position.
    pub samples: &'a [Value],
    /// Evaluation accounting limits.
    pub accounting: ScalarLimits,
    /// FR-194's window limit, `monitor.max_window_values`.
    pub max_window_values: u64,
    /// The caller's handle, polled at every charge of the run's meter.
    pub cancel: &'a Cancel,
}

/// Run a checked package clause over FR-283 finite samples. Its profile
/// determines whether the samples are a closed trace or a finite prefix.
#[implements("FR-283-AC-11", "FR-895-AC-72", "FR-895-AC-73")]
pub fn run_package_trace_subject(request: &PackageTraceSubjectRequest<'_>) -> ClauseRunReport {
    let empty = DocumentProvision::default();
    let run = CompiledRun {
        consequent_limits: None,
        packages: request.packages,
        model_limits: request.model_limits,
        provisions: Provisions {
            snapshots: &empty,
            invocations: &empty,
        },
        observation_limits: ObservationLimits::default(),
        accounting: request.accounting,
        package: request.package,
        package_name: fsl_package::emitted_package_name(request.package).unwrap_or_default(),
        sources: request.sources,
        progress_capacity: 0,
        emit: fsl_replay_spine::spine::PackageEmissionLimits::default().emit(),
    };
    run_subject_observing(
        &run,
        request.name,
        request.subject,
        SubjectInput::Finite(SubjectSamples::Values(request.samples)),
        request.max_window_values,
        Some(request.cancel),
        &mut None,
    )
}

/// The record samples a trace-subject run reads: every sample by value, or
/// FR-820's letter tape with the samples the carried state holds by value
/// (the positions some reading still needs) and the captures fixed at the
/// clause's origin activation.
#[derive(Clone, Copy)]
pub(crate) enum SubjectSamples<'a> {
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
pub(crate) fn read_subject_letter(
    package: &fsl_package::CheckedPackage,
    node: &CheckedTemporalClauseNode,
    samples: SubjectSamples<'_>,
    position: u64,
    max_window_values: u64,
    meter: &mut Meter,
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
            match letters.activation(at, meter).ok()? {
                AtomReading::True => Some(true),
                AtomReading::False => Some(false),
                AtomReading::Undefined(_) => return None,
            }
        }
        _ => None,
    };
    let captured = clause.captures().len() > 0;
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
        match letters.captures(at, meter).ok()? {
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
            let reading = letters.read_atom(id, at, meter).ok()?;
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
pub(super) enum SubjectInput<'a> {
    Direct(&'a [Value]),
    Finite(SubjectSamples<'a>),
}

/// Evaluate a record subject, retaining the first undefined `holds` reading
/// other than a data shortfall for the counterexample (FR-330 Outputs).
#[implements("FR-330-AC-17", "FR-283-AC-11", "FR-895-AC-72", "FR-895-AC-73")]
pub(super) fn run_subject_observing(
    run: &CompiledRun<'_>,
    name: &str,
    subject: &ValueType,
    input: SubjectInput<'_>,
    max_window_values: u64,
    cancel: Option<&Cancel>,
    first_undefined: &mut Option<FirstUndefined>,
) -> ClauseRunReport {
    let package = run.package;
    let Some(node) = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
    else {
        return run.report(ClauseDisposition::MissingName {
            name: name.to_owned(),
        });
    };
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
        SubjectInput::Finite(samples)
            if super::trace_refusal::profile_reads(profile).contains(&"finite") =>
        {
            samples
        }
        SubjectInput::Direct(_) | SubjectInput::Finite(_) => {
            return run.report(refuse("invalid-value", BTreeMap::new()));
        }
    };
    if samples.len() == 0 || !record_type || !matches_subject {
        return run.report(refuse("invalid-value", BTreeMap::new()));
    }
    for sample in samples.admitted() {
        if !package
            .checked()
            .scope()
            .types()
            .admits(subject, sample)
            .is_ok_and(|admitted| admitted)
        {
            return run.report(refuse("invalid-value", BTreeMap::new()));
        }
    }
    let len = samples.len();
    let mut meter = Meter::new(run.accounting);
    if let Some(cancel) = cancel {
        meter = meter.with_cancel(cancel.clone());
    }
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
        &mut meter,
    );
    *first_undefined = letters.first_undefined.take();
    let usage = ClauseRunUsage::from_meter(&meter, Default::default());
    // FR-327 "Refused condition": a stop at a refused condition reports the
    // refusal's own record, at stage `evaluate`.
    if let (Some(evaluation), Err(fsl_eval::temporal::TemporalRefusal::ConditionRefused { at })) =
        (letters.refused.take(), &result)
    {
        let mut report = subject_report(
            node,
            Ok(fsl_eval::temporal::TemporalOutcomeView::Owned(
                TemporalOutcome::Pending,
            )),
            false,
            None,
            &BTreeMap::new(),
            usage,
        );
        report.disposition = super::temporal::refused_disposition(
            evaluation,
            package.checker_record(),
            run.sources,
            &mut meter,
        );
        report.basis = super::undecided_basis(&report.disposition);
        report.refused_at = Some(at.index());
        return report;
    }
    subject_report(
        node,
        result.map(fsl_eval::temporal::TemporalOutcomeView::Owned),
        inactive,
        letters.undefined_atom,
        &letters.atom_values,
        usage,
    )
}

/// FR-330-AC-17's report of the trace-subject clause `node` from the outcome
/// `result` of its evaluation, whether the closed trace left the clause
/// inactive, the last data-shortfall atom it read, the atom
/// values it read (by node and position) for the decisive aggregate, and
/// `usage`. The batch run and FR-820's carried state build it alike.
#[implements("FR-330-AC-17")]
pub(crate) fn subject_report(
    node: &CheckedTemporalClauseNode,
    result: Result<fsl_eval::temporal::TemporalOutcomeView, fsl_eval::temporal::TemporalRefusal>,
    inactive: bool,
    undefined_atom: Option<usize>,
    atom_values: &BTreeMap<(usize, u64), Option<bool>>,
    usage: ClauseRunUsage,
) -> ClauseRunReport {
    let (disposition, decisive) = match result {
        Ok(fsl_eval::temporal::TemporalOutcomeView::Owned(outcome)) => {
            let decisive = decisive_aggregate(node, &outcome, atom_values);
            (
                ClauseDisposition::Temporal(if inactive {
                    super::TemporalVerdict::Inactive
                } else {
                    map_outcome(outcome, undefined_atom)
                }),
                decisive,
            )
        }
        Ok(fsl_eval::temporal::TemporalOutcomeView::FamilyIncomplete(cause)) => (
            ClauseDisposition::Temporal(super::TemporalVerdict::SharedFamilyIncomplete(cause)),
            None,
        ),
        Err(_) => (
            ClauseDisposition::EvaluateFault(InternalFault::new(
                "FR-330",
                "trace-subject-temporal-evaluation",
            )),
            None,
        ),
    };
    let mut report = ClauseRunReport {
        binding: None,
        basis: super::undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        disposition,
        usage,
        consequent_source_events: super::ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        ledger: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    };
    if let Some((atom, position)) = decisive {
        let atom = u64::try_from(atom).ok();
        let Some(atom) = atom else {
            return report;
        };
        let occurrence = OccurrenceKey::new(
            node.identity().clone(),
            Origin::new(Role::new("expression"), atom),
        );
        report.decisive = Some(fsl_replay_base::result::TemporalDecisive::aggregate(
            occurrence,
            position,
            filament_semantic_value::value_path::ObservationIdentity {
                authority: "trace-subject".to_owned(),
                identity: position.to_string(),
            },
        ));
    }
    report
}

/// FR-820: what reading one record sample of a trace-subject clause into its
/// carried stream recorded besides the stream's own state.
#[derive(Debug, Default)]
pub(crate) struct SubjectRead {
    /// The last atom read short of data, when one was.
    pub(crate) undefined_atom: Option<usize>,
    /// The first undefined reading that is not a data shortfall.
    pub(crate) first_undefined: Option<FirstUndefined>,
    /// Each atom value read, by node and position.
    pub(crate) atom_values: BTreeMap<(usize, u64), Option<bool>>,
    /// The captures as the reading left them.
    pub(crate) captures: Vec<Value>,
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
/// [`StreamStop`](fsl_eval::temporal::StreamStop) when `meter` runs out; the
/// stream is unchanged.
pub(crate) fn push_subject_sample(
    package: &fsl_package::CheckedPackage,
    node: &CheckedTemporalClauseNode,
    stream: &mut fsl_eval::temporal::ClauseStream,
    values: &BTreeMap<u64, Value>,
    captures: &[Value],
    max_window_values: u64,
    meter: &mut Meter,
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
        meter,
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
pub(crate) fn reread_subject_stop(
    package: &fsl_package::CheckedPackage,
    node: &CheckedTemporalClauseNode,
    stream: &mut fsl_eval::temporal::ClauseStream,
    values: &BTreeMap<u64, Value>,
    captures: &[Value],
    max_window_values: u64,
    meter: &mut Meter,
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
        meter,
    );
    SubjectRead {
        undefined_atom: letters.undefined_atom,
        first_undefined: letters.first_undefined,
        atom_values: letters.atom_values,
        captures: letters.captures,
    }
}

/// FR-820: the positions whose atom values the decisive aggregate of a
/// violation at `at` reads: the aggregate root's own position, or the window
/// of a root `always[l, u]`; `None` when the clause reports no decisive
/// aggregate.
pub(crate) fn decisive_reach(node: &CheckedTemporalClauseNode) -> Option<(u64, u64)> {
    let formula = node.clause().formula();
    if !formula
        .nodes()
        .iter()
        .any(|formula_node| matches!(formula_node, FormulaNode::Aggregate))
    {
        return None;
    }
    match formula.nodes().get(formula.root().index())? {
        FormulaNode::Aggregate => Some((0, 0)),
        FormulaNode::Unary {
            operator: UnaryTemporal::Always,
            interval: Some(CheckedInterval::Steps(interval)),
            ..
        } => match interval.upper() {
            filament_semantic_value::bound::TemporalUpper::Finite(upper) => {
                Some((interval.lower(), upper))
            }
            _ => None,
        },
        _ => None,
    }
}

fn decisive_aggregate(
    node: &CheckedTemporalClauseNode,
    outcome: &TemporalOutcome,
    atom_values: &BTreeMap<(usize, u64), Option<bool>>,
) -> Option<(usize, u64)> {
    let TemporalOutcome::Violated { at } = outcome else {
        return None;
    };
    let formula = node.clause().formula();
    let root = formula.nodes().get(formula.root().index())?;
    let (formula_node, start, end) = match root {
        FormulaNode::Aggregate => (formula.root(), at.index(), at.index()),
        FormulaNode::Unary {
            operator: UnaryTemporal::Always,
            interval: Some(CheckedInterval::Steps(interval)),
            operand,
        } => {
            let filament_semantic_value::bound::TemporalUpper::Finite(upper) = interval.upper()
            else {
                return None;
            };
            let start = at.index().checked_add(interval.lower())?;
            let end = at.index().checked_add(upper)?;
            (*operand, start, end)
        }
        _ => return None,
    };
    let positions: BTreeSet<_> = atom_values
        .keys()
        .filter_map(|(_, position)| (*position >= start && *position <= end).then_some(*position))
        .collect();
    first_decisive_aggregate(positions.into_iter().map(|position| {
        descend_false_formula(
            node.clause().formula().nodes(),
            formula_node,
            position,
            atom_values,
        )
    }))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FormulaDecision {
    True,
    False(Option<(usize, u64)>),
    Unknown,
}

fn first_decisive_aggregate(
    decisions: impl IntoIterator<Item = FormulaDecision>,
) -> Option<(usize, u64)> {
    for decision in decisions {
        match decision {
            FormulaDecision::True | FormulaDecision::Unknown => {}
            FormulaDecision::False(Some(aggregate)) => return Some(aggregate),
            FormulaDecision::False(None) => return None,
        }
    }
    None
}

fn combine_and(left: FormulaDecision, right: FormulaDecision) -> FormulaDecision {
    match left {
        FormulaDecision::False(_) => left,
        FormulaDecision::True => right,
        FormulaDecision::Unknown => match right {
            FormulaDecision::False(_) => right,
            FormulaDecision::True | FormulaDecision::Unknown => FormulaDecision::Unknown,
        },
    }
}

fn combine_or(left: FormulaDecision, right: FormulaDecision) -> FormulaDecision {
    match left {
        FormulaDecision::True => FormulaDecision::True,
        FormulaDecision::False(left_decisive) => match right {
            FormulaDecision::True => FormulaDecision::True,
            FormulaDecision::False(_) => FormulaDecision::False(left_decisive),
            FormulaDecision::Unknown => FormulaDecision::Unknown,
        },
        FormulaDecision::Unknown => match right {
            FormulaDecision::True => FormulaDecision::True,
            FormulaDecision::False(_) | FormulaDecision::Unknown => FormulaDecision::Unknown,
        },
    }
}

fn descend_false_formula(
    nodes: &[FormulaNode],
    formula_node: SourceFormulaNodeId,
    position: u64,
    atom_values: &BTreeMap<(usize, u64), Option<bool>>,
) -> FormulaDecision {
    /// One step of the walk, on an explicit heap stack so a formula of any
    /// depth runs on a small native stack.
    enum Step {
        Decide(SourceFormulaNodeId),
        /// The left operand of an `and` is decided; enter the right one
        /// unless the left is already false.
        AndRight(SourceFormulaNodeId),
        /// The left operand of an `or` is decided; enter the right one
        /// unless the left is already true.
        OrRight(SourceFormulaNodeId),
        CombineAnd,
        CombineOr,
    }
    let mut steps = vec![Step::Decide(formula_node)];
    let mut decisions: Vec<FormulaDecision> = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Decide(id) => {
                let Some(formula) = nodes.get(id.index()) else {
                    decisions.push(FormulaDecision::Unknown);
                    continue;
                };
                match formula {
                    FormulaNode::Aggregate | FormulaNode::Holds => {
                        decisions.push(match atom_values.get(&(id.index(), position)) {
                            Some(Some(true)) => FormulaDecision::True,
                            Some(Some(false)) => FormulaDecision::False(
                                matches!(formula, FormulaNode::Aggregate)
                                    .then_some((id.index(), position)),
                            ),
                            Some(None) | None => FormulaDecision::Unknown,
                        });
                    }
                    FormulaNode::And(left, right) => {
                        steps.push(Step::AndRight(*right));
                        steps.push(Step::Decide(*left));
                    }
                    FormulaNode::Or(left, right) => {
                        steps.push(Step::OrRight(*right));
                        steps.push(Step::Decide(*left));
                    }
                    _ => decisions.push(FormulaDecision::Unknown),
                }
            }
            Step::AndRight(right) => {
                if !matches!(decisions.last(), Some(FormulaDecision::False(_))) {
                    steps.push(Step::CombineAnd);
                    steps.push(Step::Decide(right));
                }
            }
            Step::OrRight(right) => {
                if !matches!(decisions.last(), Some(FormulaDecision::True)) {
                    steps.push(Step::CombineOr);
                    steps.push(Step::Decide(right));
                }
            }
            Step::CombineAnd | Step::CombineOr => {
                let right = decisions.pop().unwrap_or(FormulaDecision::Unknown);
                let left = decisions.pop().unwrap_or(FormulaDecision::Unknown);
                decisions.push(if matches!(step, Step::CombineAnd) {
                    combine_and(left, right)
                } else {
                    combine_or(left, right)
                });
            }
        }
    }
    decisions.pop().unwrap_or(FormulaDecision::Unknown)
}

/// Builds a fault for a trace-subject temporal letter.
fn fault(invariant: &'static str) -> LetterStop {
    LetterStop::Fault(fsl_replay_base::fault::identity("FR-330.trace-subject", invariant))
}

#[cfg(test)]
mod decisive_aggregate_tests {
    use super::*;

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn a_false_aggregate_decides_after_an_undefined_holds_conjunct() {
        assert_eq!(
            combine_and(
                FormulaDecision::Unknown,
                FormulaDecision::False(Some((1, 0)))
            ),
            FormulaDecision::False(Some((1, 0))),
            "false is decisive for `undefined and false`"
        );
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn a_false_left_or_operand_precedes_a_false_right_aggregate() {
        assert_eq!(
            combine_or(
                FormulaDecision::False(None),
                FormulaDecision::False(Some((1, 0)))
            ),
            FormulaDecision::False(None),
            "the left false holds operand is selected before the right aggregate"
        );
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn an_unknown_position_does_not_hide_a_later_false_aggregate() {
        assert_eq!(
            first_decisive_aggregate([
                FormulaDecision::Unknown,
                FormulaDecision::False(Some((1, 1))),
            ]),
            Some((1, 1))
        );
    }
}

#[ix_trace_rs::string_edge]
fn temporal_clock_selections(
    parsed: &front_end::ParsedUnitSource,
) -> Vec<fsl_package_base::TemporalClockSelection> {
    use fsl_forms::DeclarationForm;
    use fsl_package::{ClockConfiguration, TemporalClockSelection};

    let profiles = &parsed.unit().selections().profiles;
    parsed
        .unit()
        .forms()
        .iter()
        .filter_map(|form| {
            let DeclarationForm::Temporal(clause) = form.form() else {
                return None;
            };
            let selected = profiles
                .iter()
                .find(|profile| profile.selection.alias == clause.profile.alias)?;
            let profile =
                fsl_semantics::check::temporal_profile_from_identity(&selected.selection.identity)?;
            let clock = match profile {
                TemporalProfile::EventPositionFalseExtension => ClockConfiguration::EventPosition {
                    sequence_authority: "caller-supplied-trace".into(),
                },
                TemporalProfile::FixedSampleFalseExtension => ClockConfiguration::FixedSample {
                    epoch: fsl_package::ClockExactNumber::Integer {
                        decimal: "0".into(),
                    },
                    period: fsl_package::ClockExactNumber::Integer {
                        decimal: "1".into(),
                    },
                    unit: "sample".into(),
                },
                TemporalProfile::TimestampedEventFiniteWindow => {
                    ClockConfiguration::TimestampedEvent {
                        timestamp_unit: "caller-supplied-time".into(),
                    }
                }
                TemporalProfile::InfiniteTrace | TemporalProfile::Timed => return None,
            };
            Some(fsl_package::temporal_clock_selection(
                parsed.source().reference().clone(),
                form.span(),
                clock,
            ))
        })
        .collect()
}

fn refuse(cause: &'static str, fields: BTreeMap<&'static str, String>) -> ClauseDisposition {
    ClauseDisposition::Admit(
        fsl_semantics::model::observation::AdmissionFailure::Refused(Box::new(
            fsl_semantics::model::observation::AdmissionRecord {
                catalog: CatalogCode::new("invalid_runtime_input", cause),
                fields,
                path: Vec::new(),
                kernel: None,
            },
        )),
    )
}

#[implements("FR-330-AC-17", "FSpec-FR-331-AC-87")]
fn map_outcome(outcome: TemporalOutcome, undefined_atom: Option<usize>) -> super::TemporalVerdict {
    use super::TemporalVerdict;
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
        meter: &mut Meter,
    ) -> Result<ExpressionReading, LetterStop> {
        let predicate = Predicate { body, slots };
        let environment = Default::default();
        let evaluation = fsl_eval::value::evaluate_state_predicate_with(
            self.package,
            &predicate,
            &environment,
            None,
            bindings,
            meter,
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
            FamilyOutcome::Evaluated(Outcome::Refused(_))
                | FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))
        ) {
            self.refused.get_or_insert(evaluation);
            return Err(LetterStop::Refused);
        }
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => {
                Ok(ExpressionReading::Defined(value))
            }
            FamilyOutcome::Evaluated(Outcome::Undefined(undefined)) => Ok(
                ExpressionReading::Undefined(UndefinedCause::Kernel(undefined)),
            ),
            FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => {
                Err(LetterStop::Incomplete(incomplete))
            }
            FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) => {
                Err(LetterStop::FamilyIncomplete(Box::new(
                    fsl_eval::semantic_incomplete::snapshot(cause),
                )))
            }
            FamilyOutcome::Evaluated(Outcome::Refused(_))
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
        meter: &mut Meter,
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
            let threshold = match self.evaluate(threshold_body, threshold_slots, bindings, meter)? {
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
                meter,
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
        let reading = match self.evaluate(body, slots, bindings, meter)? {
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
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let reading = self.read_atom(
            SourceFormulaNodeId::from_arena_index(atom.index()),
            position,
            meter,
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
        meter: &mut Meter,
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
        match self.evaluate(guard, slots, vec![sample.clone(), sample], meter)? {
            ExpressionReading::Defined(Value::Boolean(true)) => Ok(AtomReading::True),
            ExpressionReading::Defined(Value::Boolean(false)) => Ok(AtomReading::False),
            ExpressionReading::Defined(_) => Err(fault("activation-guard-is-boolean")),
            ExpressionReading::Undefined(cause) => Ok(AtomReading::Undefined(cause)),
        }
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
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
            let value = self.evaluate(body, slots, bindings.clone(), meter)?;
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
        meter: &mut Meter,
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
            meter,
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
                Err(LetterStop::FamilyIncomplete(Box::new(
                    fsl_eval::semantic_incomplete::snapshot(cause),
                )))
            }
            FamilyOutcome::Evaluated(Outcome::Refused(_))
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
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        let filter = self.expressions.filter;
        match filter {
            None => Ok(WindowRead::Defined(true)),
            Some(expression) => match self.read(Some(expression), position, meter)? {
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
        meter: &mut Meter,
    ) -> Result<WindowRead<Rational>, LetterStop> {
        let expression = self.expressions.value;
        match self.read(expression, position, meter)? {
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
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        let expression = self.expressions.predicate;
        match self.read(expression, position, meter)? {
            WindowRead::Defined(Value::Boolean(value)) => Ok(WindowRead::Defined(value)),
            WindowRead::Defined(_) => Err(fault("aggregate-predicate-is-boolean")),
            WindowRead::Undefined(cause) => Ok(WindowRead::Undefined(cause)),
            WindowRead::Missing => Ok(WindowRead::Missing),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::receiver_frames::fixture as model_fixture;
    use super::*;
    use filament_exact::FieldValue;
    use fsl_foundation::SourceIdentity;
    use fsl_semantics::model::intake::ModelPackageInput;

    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
         record Counter { level: Int[0, 9]; }\n\
         record Other { level: Int[0, 9]; }\n\
         temporal A using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] (count where holds(c.level != 2) over past[0,0] min_count 1 >= 1)\n\
         }\n\
         temporal B using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,0] (count where holds(c.level > 9) over past[0,0] min_count 0 >= 1)\n\
         }\n\
         temporal Each using t over (c: Counter) clock \"events\" on each (q: Counter) {\n\
           always[0,0] (count where holds(c.level > 9) over past[0,0] min_count 0 >= 1)\n\
         }\n\
         temporal BoundedFalse using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] ((count where holds(c.level > 9) over past[0,0] min_count 0 >= 1) and holds(c.level > 0))\n\
         }\n\
         temporal ComposedHeld using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] ((count where holds(c.level = 0) over past[0,0] min_count 0 >= 1) and holds(c.level > 0))\n\
         }\n\
         temporal ComposedOr using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] ((count where holds(c.level > 9) over past[0,0] min_count 0 >= 1) or holds(c.level > 0))\n\
         }\n\
         temporal ComposedOrReverse using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] (holds(c.level > 9) or (count where holds(c.level > 9) over past[0,0] min_count 0 >= 1))\n\
         }\n\
         temporal ComposedNested using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] (((count where holds(c.level > 9) over past[0,0] min_count 0 >= 1) and holds(c.level > 0)) and holds(c.level > 0))\n\
         }\n\
         temporal UnknownThenFalse using t over (c: Counter) clock \"events\" on each (q: Counter) {\n\
           always[0,2] (count where holds(c.level = 0) over past[1,1] min_count 1 >= 2)\n\
         }\n\
         temporal Plain using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,0] holds(c.level > 0)\n\
         }\n";

    const UNSUPPORTED_PROFILE_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile i = \"filament.temporal.fixed-sample.false-extension/v1\";\n\
         record Counter { level: Int[0, 9]; }\n\
         temporal Infinite using i over (c: Counter) clock \"sample\" on origin {\n\
           always[0,0] holds(c.level > 0)\n\
         }\n";

    fn sample(key: filament_exact::NodeKey, level: i64) -> Value {
        filament_exact::from_admitted_slots(
            key,
            vec![FieldValue::Present(Value::Integer(level.into()))].into_boxed_slice(),
        )
    }

    fn source(bytes: &str) -> ClauseRunSource {
        ClauseRunSource::Program {
            identity: SourceIdentity::new("agent-ix", "trace-subject-test"),
            path: "trace-subject.native".to_owned(),
            bytes: bytes.as_bytes().to_vec(),
        }
    }

    fn checked_types() -> (ValueType, ValueType) {
        let parser_context = fsl_cst::ParserContext::new();
        let identity = SourceIdentity::new("agent-ix", "trace-subject-test");
        let bytes = SOURCE.as_bytes();
        let limits = fsl_replay_spine::spine::SpineLimits::default();
        let cancel = Cancel::new();
        let parsed = front_end::parse_with_context(
            &front_end::ParseRequest {
                source: &identity,
                path: "trace-subject.native",
                bytes,
            },
            limits.source,
            &cancel,
            &parser_context,
        )
        .expect("source parses")
        .into_value();
        let packages = ModelPackageInput::default();
        let models = front_end::select(&parsed, &packages, limits.model, &cancel)
            .expect("no models selected")
            .into_value();
        let checked = fsl_replay_engine::spine::check(
            fsl_replay_spine::spine::CheckSubject {
                parsed: &parsed,
                execution_points: Some(&fsl_replay_spine::spine::StateClauseExecutionPoints::new()),
            },
            fsl_replay_spine::spine::UnitCheckOptions {
                temporal_selections: &[],
                ..fsl_replay_spine::spine::UnitCheckOptions::new(
                    "fixture".to_owned(),
                    &models,
                    &fsl_replay_spine::spine::DependencyInput::default(),
                    limits,
                    &cancel,
                )
            },
        )
        .expect("temporal records check")
        .into_value();
        let types = checked.package().checked().scope().types();
        let composite = |name: &str| {
            ValueType::Composite(
                types
                    .composites()
                    .find(|declaration| declaration.name() == name)
                    .expect("record declaration exists")
                    .key(),
            )
        };
        (composite("Counter"), composite("Other"))
    }

    fn model_subject() -> (String, ModelPackageInput, ValueType) {
        let parser_context = fsl_cst::ParserContext::new();
        let document = serde_json::to_vec(&model_fixture::document(&[], &[]))
            .expect("model fixture serializes");
        let packages = fsl_model_intake::package_input([document.as_slice()])
            .expect("model fixture is admitted");
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
             model Counters = {package:?};\n\
             temporal ModelPlain using t over (c: Counters::Counter) clock \"model-steps\" \
             on origin {{ always[0,0] holds(true) }}\n",
            package = model_fixture::PACKAGE,
        );
        let identity = SourceIdentity::new("agent-ix", "trace-subject-model-test");
        let limits = fsl_replay_spine::spine::SpineLimits::default();
        let cancel = Cancel::new();
        let parsed = front_end::parse_with_context(
            &front_end::ParseRequest {
                source: &identity,
                path: "trace-subject-model.native",
                bytes: text.as_bytes(),
            },
            limits.source,
            &cancel,
            &parser_context,
        )
        .expect("model source parses")
        .into_value();
        let models = front_end::select(&parsed, &packages, limits.model, &cancel)
            .expect("model selected")
            .into_value();
        let checked = fsl_replay_engine::spine::check(
            fsl_replay_spine::spine::CheckSubject {
                parsed: &parsed,
                execution_points: Some(&fsl_replay_spine::spine::StateClauseExecutionPoints::new()),
            },
            fsl_replay_spine::spine::UnitCheckOptions {
                temporal_selections: &[],
                ..fsl_replay_spine::spine::UnitCheckOptions::new(
                    "fixture".to_owned(),
                    &models,
                    &fsl_replay_spine::spine::DependencyInput::default(),
                    limits,
                    &cancel,
                )
            },
        )
        .expect("the model-subject clause checks")
        .into_value();
        let subject = checked
            .package()
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.clause().name() == "ModelPlain")
            .expect("model clause exists")
            .clause()
            .over()
            .1
            .clone();
        (text, packages, subject)
    }

    fn request(name: &str, subject: ValueType, samples: Vec<Value>) -> TraceSubjectClauseRequest {
        TraceSubjectClauseRequest {
            source: source(if name == "Infinite" {
                UNSUPPORTED_PROFILE_SOURCE
            } else {
                SOURCE
            }),
            package_name: "fixture".to_owned(),
            packages: ModelPackageInput::default(),
            dependencies: fsl_replay_spine::spine::DependencyInput::default(),
            name: name.to_owned(),
            subject,
            samples,
            limits: fsl_replay_spine::spine::SpineLimits::default(),
            accounting: fsl_replay_spine::spine::default_accounting(fsl_replay_spine::spine::DEFAULT_WORK_UNITS),
        }
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn trace_subject_aggregates_report_insufficient_data_and_decisive_occurrences() {
        let (counter, _) = checked_types();
        let ValueType::Composite(key) = &counter else {
            unreachable!("Counter is a record")
        };
        let samples = [0, 1, 2].map(|level| sample(key.clone(), level)).to_vec();

        let insufficient = run_trace_subject_clause(request("A", counter.clone(), samples.clone()))
            .expect("valid input reports");
        assert!(
            matches!(
                insufficient.disposition,
                ClauseDisposition::Temporal(super::super::TemporalVerdict::Undefined {
                    at: 2,
                    cause: TemporalUndefinedCause::InsufficientData {
                        atom: 1,
                        count: 0,
                        min_count: 1,
                    }
                })
            ),
            "{:?}",
            insufficient.disposition
        );
        assert_eq!(insufficient.disposition.category().as_str(), "undefined");
        assert_eq!(insufficient.disposition.exit_code(), 10);
        assert_eq!(insufficient.disposition.truth(), None);
        assert!(insufficient.counterexample.is_none());
        assert!(insufficient.decisive.is_none());

        let violation = run_trace_subject_clause(request("B", counter.clone(), samples))
            .expect("valid input reports");
        assert!(matches!(
            violation.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        assert_eq!(violation.disposition.exit_code(), 10);
        assert_eq!(violation.disposition.truth(), Some(false));
        let decisive = violation
            .decisive
            .expect("aggregate false decides the clause");
        assert!(decisive.aggregate.is_some());
        assert_eq!(decisive.position, Some(0));

        let each_samples = [0, 1, 2].map(|level| sample(key.clone(), level)).to_vec();
        let each = run_trace_subject_clause(request("Each", counter.clone(), each_samples.clone()))
            .expect("valid on-each input reports");
        assert!(matches!(
            each.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        assert_eq!(
            each.decisive
                .as_ref()
                .and_then(|decisive| decisive.position),
            Some(0),
            "the later false aggregate must not replace the first failing activation"
        );

        let bounded = run_trace_subject_clause(request(
            "BoundedFalse",
            counter.clone(),
            each_samples.clone(),
        ))
        .expect("valid bounded aggregate input reports");
        assert!(matches!(
            bounded.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        assert_eq!(
            bounded
                .decisive
                .as_ref()
                .and_then(|decisive| decisive.position),
            Some(0),
            "always[0,2] descends to the least eligible false aggregate position"
        );

        let unknown_then_false = run_trace_subject_clause(request(
            "UnknownThenFalse",
            counter.clone(),
            each_samples.clone(),
        ))
        .expect("valid formula with insufficient then false aggregate reports");
        assert!(matches!(
            &unknown_then_false.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 1 })
        ));
        let decisive = unknown_then_false
            .decisive
            .expect("the later false aggregate decides after earlier insufficient data");
        assert!(decisive.aggregate.is_some());
        assert_eq!(decisive.position, Some(1));

        let composed_aggregate_false = run_trace_subject_clause(request(
            "BoundedFalse",
            counter.clone(),
            each_samples.clone(),
        ))
        .expect("valid composed formula reports");
        assert!(matches!(
            composed_aggregate_false.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        let decisive = composed_aggregate_false
            .decisive
            .expect("the false aggregate is the first conjunct deciding the activation");
        assert!(decisive.aggregate.is_some());
        assert_eq!(decisive.position, Some(0));

        let composed_holds_false = run_trace_subject_clause(request(
            "ComposedHeld",
            counter.clone(),
            each_samples.clone(),
        ))
        .expect("valid composed formula reports");
        assert!(matches!(
            composed_holds_false.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        assert!(
            composed_holds_false.decisive.is_none(),
            "a false later aggregate must not replace the first failing holds conjunct"
        );

        let composed_or_false =
            run_trace_subject_clause(request("ComposedOr", counter.clone(), each_samples.clone()))
                .expect("valid composed disjunction reports");
        assert!(matches!(
            composed_or_false.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        let decisive = composed_or_false
            .decisive
            .expect("the false left aggregate is selected in the disjunction");
        assert!(decisive.aggregate.is_some());
        assert_eq!(decisive.position, Some(0));

        let composed_nested = run_trace_subject_clause(request(
            "ComposedNested",
            counter.clone(),
            each_samples.clone(),
        ))
        .expect("valid nested formula reports");
        assert!(matches!(
            composed_nested.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        let decisive = composed_nested
            .decisive
            .expect("recursive descent reaches the nested false aggregate");
        assert!(decisive.aggregate.is_some());
        assert_eq!(decisive.position, Some(0));

        let reverse_or =
            run_trace_subject_clause(request("ComposedOrReverse", counter, each_samples))
                .expect("valid reverse-order disjunction reports");
        assert!(matches!(
            reverse_or.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        assert!(
            reverse_or.decisive.is_none(),
            "the false left holds atom precedes the right aggregate"
        );
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn trace_subject_refuses_malformed_and_unsupported_requests_before_evaluation() {
        let (counter, other) = checked_types();
        let ValueType::Composite(key) = &counter else {
            unreachable!("Counter is a record")
        };
        let valid = [0, 1, 2].map(|level| sample(key.clone(), level)).to_vec();
        let ValueType::Composite(other_key) = &other else {
            unreachable!("Other is a record")
        };
        let other_samples = [0, 1, 2]
            .map(|level| sample(other_key.clone(), level))
            .to_vec();
        let requests = [
            request("A", counter.clone(), Vec::new()),
            request("A", counter.clone(), vec![Value::Boolean(true)]),
            request("A", other, other_samples),
            request("Infinite", counter.clone(), valid.clone()),
        ];
        for request in requests {
            let name = request.name.clone();
            let report = run_trace_subject_clause(request).expect("request reports");
            assert_eq!(
                report.disposition.stage(),
                super::super::ClauseRunStage::Admit,
                "{name}: {:?}",
                report.disposition
            );
            assert_eq!(report.disposition.category().as_str(), "refusal");
            assert_eq!(report.usage.evaluation_admissions, 0);
        }
        let missing = run_trace_subject_clause(request("Absent", counter, valid))
            .expect("well-formed request reports");
        assert_eq!(
            missing.disposition.stage(),
            super::super::ClauseRunStage::Select
        );
        assert!(matches!(
            missing.disposition,
            ClauseDisposition::MissingName { .. }
        ));
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17", "FR-267-AC-38")]
    #[test]
    fn trace_subject_evaluates_record_clauses_without_aggregates() {
        let (counter, _) = checked_types();
        let ValueType::Composite(key) = &counter else {
            unreachable!("Counter is a record")
        };
        let samples = [1, 2, 3].map(|level| sample(key.clone(), level)).to_vec();
        let report = run_trace_subject_clause(request("Plain", counter, samples))
            .expect("valid record trace reports");
        assert!(matches!(
            report.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Holds)
        ));
        assert!(report.decisive.is_none());
        let binding = report.binding.expect("a compiled run binds");
        let claim = binding.claim.expect("the clause is declared");
        assert_eq!(&*binding.package_id.name, "fixture");
        let lock = serde_json::to_value(&binding.package_id.lock).expect("the lock serializes");
        assert_eq!(
            lock["sources"],
            serde_json::json!([{"authority": "agent-ix", "identity": "trace-subject-test"}])
        );
        assert_eq!(
            lock["edition"],
            serde_json::json!({"role": "edition",
                "definition": {"authority": "agent-ix", "identity": "ix:native"}})
        );
        assert_eq!(
            lock["profile_selections"],
            serde_json::json!([{"role": "temporal_profile", "definition": {
                "authority": "agent-ix",
                "identity": "filament.temporal.event-position.false-extension/v1"}}])
        );
        assert_eq!(claim.node().package(), "fixture");
        assert_eq!(claim.origin().role().as_str(), "claim");
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn trace_subject_refuses_model_subject_without_aggregate_as_non_record() {
        let (text, packages, subject) = model_subject();
        let request = TraceSubjectClauseRequest {
            source: source(&text),
            package_name: "fixture".to_owned(),
            packages,
            dependencies: fsl_replay_spine::spine::DependencyInput::default(),
            name: "ModelPlain".to_owned(),
            subject,
            samples: vec![Value::Boolean(true)],
            limits: fsl_replay_spine::spine::SpineLimits::default(),
            accounting: fsl_replay_spine::spine::default_accounting(fsl_replay_spine::spine::DEFAULT_WORK_UNITS),
        };
        let report = run_trace_subject_clause(request).expect("request reports");
        assert_eq!(
            report.disposition.stage(),
            super::super::ClauseRunStage::Admit
        );
        assert_eq!(report.disposition.category().as_str(), "refusal");
        assert_eq!(report.usage.evaluation_admissions, 0);
    }
}

#[cfg(test)]
mod deep_formula_tests {
    use super::*;
    use ix_trace_rs::trace;

    /// FR-356-AC-5: `descend_false_formula` decides a 100,000-deep `and`
    /// chain on a 512 KiB stack, and short-circuits an `or` chain.
    #[trace("FR-356-AC-5")]
    #[test]
    fn descend_false_formula_walks_a_deep_formula_on_a_small_stack() {
        const LEVELS: usize = 100_000;
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                // Node 0 is a constant (unknown to the walk); node `n` is
                // `and(n - 1, 0)`, so the walk goes LEVELS deep to the left.
                let mut nodes = vec![FormulaNode::Constant(true)];
                for at in 1..=LEVELS {
                    nodes.push(FormulaNode::And(
                        SourceFormulaNodeId::from_arena_index(at - 1),
                        SourceFormulaNodeId::from_arena_index(0),
                    ));
                }
                let root = SourceFormulaNodeId::from_arena_index(LEVELS);
                let decision = descend_false_formula(&nodes, root, 0, &BTreeMap::new());
                assert_eq!(decision, FormulaDecision::Unknown);
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }
}

#[cfg(test)]
mod shared_outcome_tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[test]
    #[trace("FR-330-AC-17", "FSpec-FR-331-AC-87")]
    fn trace_subject_moves_the_original_shared_incomplete_cause() {
        let original = Arc::new(fsl_eval::semantic_incomplete::snapshot(Box::new(
            filament_semantic_value::incomplete::UnavailableObservation::new(3),
        )));
        let verdict = map_outcome(
            TemporalOutcome::FamilyIncompleteShared(Arc::clone(&original)),
            None,
        );
        assert_eq!(
            verdict.category(),
            filament_semantic_value::catalog::Category::Incomplete
        );
        let super::super::TemporalVerdict::SharedFamilyIncomplete(actual) = verdict else {
            panic!("the shared cause must remain a semantic incomplete stop");
        };
        assert!(Arc::ptr_eq(&actual, &original));
        assert_eq!(actual.occurrence_index, Some(3));
        assert!(matches!(
            actual.fields,
            fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected
        ));
    }
}
