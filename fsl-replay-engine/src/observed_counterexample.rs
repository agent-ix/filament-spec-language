// SPDX-License-Identifier: AGPL-3.0-or-later
//! Observed temporal trace candidates and their original counterexample gate.

use fsl_eval::temporal::{FirstUndefined, TemporalPosition};
use fsl_replay_spine::spine::trace_input::{TimestampedReadView, TraceInput};
use fsl_replay_spine::spine::{TemporalUndefinedCause, TemporalVerdict, SAMPLE_AUTHORITY};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

/// Leading positions and an expired deciding document in a monitor trace.
#[derive(Default)]
pub struct MonitorPrefix {
    /// The absolute position of the first retained identity.
    pub first: u64,
    /// When set, read a finite suffix of the supplied trace after this many
    /// listed documents. Otherwise the supplied trace is already the evidence.
    pub skip: Option<usize>,
    /// The actual deciding document when the undefined position was evicted.
    pub undefined_document: Option<DocumentRef>,
}

/// Preserve the observed counterexample gate of the original clause run.
#[implements("FR-330-AC-18")]
pub fn with_observed_counterexample(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    trace: &TraceInput,
    verdict: Option<&TemporalVerdict>,
    undefined: Option<FirstUndefined>,
) -> Result<
    Option<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample>,
    filament_semantic_value::catalog::InternalFault,
> {
    with_monitor_counterexample(clause, trace, verdict, undefined, MonitorPrefix::default())
}

/// Build observed evidence from a monitor's retained suffix, preserving positions.
#[implements("FSpec-FR-364-AC-30")]
pub fn with_monitor_counterexample(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    trace: &TraceInput,
    verdict: Option<&TemporalVerdict>,
    undefined: Option<FirstUndefined>,
    monitor: MonitorPrefix,
) -> Result<
    Option<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample>,
    filament_semantic_value::catalog::InternalFault,
> {
    let needed = matches!(verdict, Some(TemporalVerdict::Violated { .. }))
        || undefined_violation_at(verdict).is_some();
    if !needed {
        return Ok(None);
    }
    match counterexample_of(clause, trace, verdict, undefined, monitor) {
        Some(counterexample) => Ok(Some(counterexample)),
        None if needed => Err(filament_semantic_value::catalog::InternalFault::new(
            "temporal",
            "violation-has-its-counterexample",
        )),
        None => Ok(None),
    }
}

/// Build observed evidence directly from a borrowed timestamped view.
///
/// This keeps monitor evidence construction from materializing a second
/// timestamped input (and cloning its window) after the carried state has
/// already been edited.
#[implements("FSpec-FR-364-AC-30")]
pub fn with_timestamped_monitor_counterexample(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    view: &TimestampedReadView<'_>,
    verdict: Option<&TemporalVerdict>,
    undefined: Option<FirstUndefined>,
    monitor: MonitorPrefix,
) -> Result<
    Option<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample>,
    filament_semantic_value::catalog::InternalFault,
> {
    let needed = matches!(verdict, Some(TemporalVerdict::Violated { .. }))
        || undefined_violation_at(verdict).is_some();
    if !needed {
        return Ok(None);
    }
    match timestamped_counterexample_of(clause, view, verdict, undefined, monitor) {
        Some(counterexample) => Ok(Some(counterexample)),
        None => Err(filament_semantic_value::catalog::InternalFault::new(
            "temporal",
            "violation-has-its-counterexample",
        )),
    }
}

/// The first `Steps` interval of the clause's operators, in operator order.
/// A time-bounded operator's interval names ticks, not trace positions, and
/// FR-364's observed arm carries none.
pub fn step_interval(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
) -> Option<filament_semantic_value::bound::TemporalInterval> {
    clause.formula().nodes().iter().find_map(|node| match node {
        filament_checked::model::temporal::FormulaNode::Unary { interval, .. }
        | filament_checked::model::temporal::FormulaNode::Binary { interval, .. } => match interval
        {
            Some(filament_checked::model::temporal::CheckedInterval::Steps(interval)) => {
                Some(*interval)
            }
            _ => None,
        },
        _ => None,
    })
}

/// FR-330 Outputs: the observed-arm counterexample (FSpec FR-364) of a
/// `Completed(false)` or of an `Undefined` that is a violation, built from what
/// the entry ran: one `{document}` step per represented position (for an
/// `Undefined` result, the positions 0 to the failing position and no loop),
/// the clause's fairness set, the clause's first `Steps` interval (none for
/// an `Undefined` result) and the trace position. `None` for every other
/// disposition, and for an `Undefined` result whose first undefined reading
/// the evaluator did not record at its position.
#[ix_trace_rs::string_edge]
#[implements("FR-330-AC-18")]
fn counterexample_of(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    trace: &TraceInput,
    verdict: Option<&TemporalVerdict>,
    undefined: Option<FirstUndefined>,
    monitor: MonitorPrefix,
) -> Option<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample> {
    use fsl_replay_base::model_check::counterexample::{
        ObservedTemporalCounterexample, ObservedTemporalKind, ObservedTemporalStep,
    };
    let documents = trace.documents().skip(monitor.skip.unwrap_or(0));
    // FR-330-AC-18: a record sample is cited by its index in the trace, a
    // snapshot by its labels.
    let step = |index: usize, document: &DocumentRef| ObservedTemporalStep {
        document: if document.authority == SAMPLE_AUTHORITY {
            DocumentRef {
                authority: SAMPLE_AUTHORITY.to_owned(),
                identity: monitor
                    .first
                    .saturating_add(u64::try_from(index).unwrap_or(u64::MAX))
                    .to_string(),
            }
        } else {
            document.clone()
        },
    };
    match verdict {
        Some(TemporalVerdict::Violated { at }) => Some(ObservedTemporalCounterexample {
            omitted_prefix: std::num::NonZeroU64::new(monitor.first),
            omitted_undefined_document: None,
            prefix: documents
                .enumerate()
                .map(|(index, document)| step(index, document))
                .collect(),
            loop_start: match (monitor.skip, trace) {
                (None, TraceInput::Lasso { prefix, .. }) => Some(u64::try_from(prefix.len()).ok()?),
                _ => None,
            },
            fairness: clause.fairness().to_vec(),
            interval: step_interval(clause),
            kind: ObservedTemporalKind::Formula,
            trace_position: TemporalPosition::new(*at),
        }),
        verdict if undefined_violation_at(verdict).is_some() => {
            let at = undefined_violation_at(verdict)?;
            let first = undefined.filter(|first| first.position.index() == at)?;
            let documents: Vec<_> = documents.collect();
            // A lasso position past its represented positions re-enters the
            // loop.
            let (prefix_len, loop_len) = match (monitor.skip, trace) {
                (None, TraceInput::Lasso { prefix, repeat }) => (prefix.len(), repeat.len()),
                _ => (documents.len(), 0),
            };
            let slot = |index: usize| {
                if index < prefix_len || loop_len == 0 {
                    index
                } else {
                    prefix_len + (index - prefix_len) % loop_len
                }
            };
            let prefix = match at.checked_sub(monitor.first) {
                Some(last) => (0..=usize::try_from(last).ok()?)
                    .map(|index| {
                        let slot = slot(index);
                        documents.get(slot).map(|document| step(slot, document))
                    })
                    .collect::<Option<Vec<_>>>()?,
                None => Vec::new(),
            };
            Some(ObservedTemporalCounterexample {
                prefix,
                omitted_prefix: std::num::NonZeroU64::new(monitor.first.min(at.saturating_add(1))),
                omitted_undefined_document: monitor.undefined_document,
                loop_start: None,
                fairness: clause.fairness().to_vec(),
                interval: None,
                kind: ObservedTemporalKind::UndefinedEvaluation {
                    locus: first.locus,
                    cause: first.cause,
                },
                trace_position: TemporalPosition::new(at),
            })
        }
        _ => None,
    }
}

fn timestamped_counterexample_of(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    view: &TimestampedReadView<'_>,
    verdict: Option<&TemporalVerdict>,
    undefined: Option<FirstUndefined>,
    monitor: MonitorPrefix,
) -> Option<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample> {
    use fsl_replay_base::model_check::counterexample::{
        ObservedTemporalCounterexample, ObservedTemporalKind, ObservedTemporalStep,
    };
    let skip = monitor.skip.unwrap_or(0).min(view.len());
    let step = |index: usize| {
        let row = view.source.get(skip.checked_add(index)?)?;
        let document = if row.authority == SAMPLE_AUTHORITY {
            DocumentRef {
                authority: SAMPLE_AUTHORITY.to_owned(),
                identity: monitor
                    .first
                    .saturating_add(u64::try_from(index).unwrap_or(u64::MAX))
                    .to_string(),
            }
        } else {
            DocumentRef {
                authority: row.authority.to_owned(),
                identity: row.identity.to_owned(),
            }
        };
        Some(ObservedTemporalStep { document })
    };
    match verdict {
        Some(TemporalVerdict::Violated { at }) => {
            let count = view.len().saturating_sub(skip);
            let mut prefix = Vec::new();
            prefix.try_reserve_exact(count).ok()?;
            for index in 0..count {
                prefix.push(step(index)?);
            }
            Some(ObservedTemporalCounterexample {
                omitted_prefix: std::num::NonZeroU64::new(monitor.first),
                omitted_undefined_document: None,
                prefix,
                loop_start: None,
                fairness: clause.fairness().to_vec(),
                interval: step_interval(clause),
                kind: ObservedTemporalKind::Formula,
                trace_position: TemporalPosition::new(*at),
            })
        }
        verdict if undefined_violation_at(verdict).is_some() => {
            let at = undefined_violation_at(verdict)?;
            let first = undefined.filter(|first| first.position.index() == at)?;
            let count = match at.checked_sub(monitor.first) {
                Some(last) => usize::try_from(last).ok()?.checked_add(1)?,
                None => 0,
            };
            let mut prefix = Vec::new();
            prefix.try_reserve_exact(count).ok()?;
            for index in 0..count {
                prefix.push(step(index)?);
            }
            Some(ObservedTemporalCounterexample {
                prefix,
                omitted_prefix: std::num::NonZeroU64::new(monitor.first.min(at.saturating_add(1))),
                omitted_undefined_document: monitor.undefined_document,
                loop_start: None,
                fairness: clause.fairness().to_vec(),
                interval: None,
                kind: ObservedTemporalKind::UndefinedEvaluation {
                    locus: first.locus,
                    cause: first.cause,
                },
                trace_position: TemporalPosition::new(at),
            })
        }
        _ => None,
    }
}

#[implements("FR-330-AC-18")]
fn undefined_violation_at(verdict: Option<&TemporalVerdict>) -> Option<u64> {
    match verdict {
        Some(TemporalVerdict::Undefined { at, cause })
            if !matches!(cause, TemporalUndefinedCause::InsufficientData { .. }) =>
        {
            Some(*at)
        }
        Some(TemporalVerdict::SharedWindowUndefined(evaluation)) => evaluation.undefined_position(),
        _ => None,
    }
}
