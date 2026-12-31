// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-501 "Bounded cover and interval stamps" and "Late-data cutoff", FR-966:
//! admit a timestamped trace's interval stamps and classify its late
//! observations before the evaluator reads any position.
//!
//! A late observation is excluded from evaluation, so it takes no position:
//! the trace the evaluator reads holds the on-time observations only, and
//! the result's `late` list names each excluded one by its place in the
//! request. A superseding repair (FR-526) names late observations it admits,
//! which are then read as on-time.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use filament_checked::model::temporal::Activation;
use fsl_eval::temporal::{LateObservation, Lateness};
use ix_trace_rs::implements;

use super::temporal::{native_allocation_disposition, refused, AdmittedLate, LateEntry};
use super::ClauseDisposition;
use fsl_foundation::progress::ProgressAssertion;
use fsl_replay_spine::spine::trace_input::{
    document_identity, eval_cover, interval_at, observation_identity, LateInputs,
    TimestampedMissingValuation, TimestampedObservation, TimestampedReadView, TimestampedWindow,
    TraceInput,
};

/// A timestamped trace with its late observations taken out.
pub(super) struct Screened {
    /// The trace of the on-time observations, the admitted late ones
    /// included, in input order.
    pub(super) trace: Option<TraceInput>,
    /// The `late` list, when a late-data cutoff is selected; each entry's
    /// `anchors` are filled once canonical positions exist.
    pub(super) late: Option<Vec<LateEntry>>,
    /// The late observations a repair admitted.
    pub(super) admitted: Vec<AdmittedLate>,
    /// The `admit_late` names no late observation carries.
    pub(super) unmatched: Vec<String>,
    /// What the result identity reads of the cutoff and the classification.
    pub(super) lateness: Lateness,
    /// The input positions of the observations `trace` keeps, in input
    /// order.
    pub(super) kept: Vec<usize>,
    /// Effective arrival watermarks aligned with the compact kept rows.
    pub(super) arrivals: Vec<Option<u64>>,
}

/// Classify a borrowed timestamped view without materializing its window.
/// The retained listing positions become the source map of a compact read
/// view, while window metadata continues to use the original positions.
#[implements("FR-643-AC-29")]
pub(super) fn screen_view(
    view: &TimestampedReadView<'_>,
) -> Result<Option<Screened>, Box<ClauseDisposition>> {
    let late_inputs = &view.window.late;
    let Some(cutoff) = late_inputs.cutoff else {
        if late_inputs.admit_late.is_empty() {
            return Ok(None);
        }
        let mut kept = Vec::new();
        let mut arrivals = Vec::new();
        reserve_screen_rows(&mut kept, view.len())?;
        reserve_screen_rows(&mut arrivals, view.len())?;
        let mut inherited = view.progress.watermark;
        for index in 0..view.len() {
            if let Some(position) = view.source_index(index) {
                inherited = late_inputs
                    .arrivals
                    .get(position)
                    .copied()
                    .flatten()
                    .unwrap_or(inherited);
                kept.push(position);
                arrivals.push(Some(inherited));
            }
        }
        let mut unmatched = Vec::new();
        reserve_screen_rows(&mut unmatched, late_inputs.admit_late.len())?;
        for name in &late_inputs.admit_late {
            unmatched.push(try_clone_screen_text(name)?);
        }
        return Ok(Some(Screened {
            trace: None,
            late: None,
            admitted: Vec::new(),
            unmatched,
            lateness: Lateness::default(),
            kept,
            arrivals,
        }));
    };
    let cover = eval_cover(view.window.cover);
    let mut arrival = view.progress.watermark;
    let mut kept = Vec::new();
    let mut arrivals = Vec::new();
    let mut late = Vec::new();
    let mut excluded = Vec::new();
    let mut admitted = Vec::new();
    let mut admitted_names = Vec::new();
    reserve_screen_rows(&mut kept, view.len())?;
    reserve_screen_rows(&mut arrivals, view.len())?;
    reserve_screen_rows(&mut late, view.len())?;
    reserve_screen_rows(&mut excluded, view.len())?;
    reserve_screen_rows(&mut admitted, view.len())?;
    reserve_screen_rows(&mut admitted_names, view.len())?;
    for index in 0..view.len() {
        let Some(observed) = view.get(index) else {
            return Err(Box::new(ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal",
                    "timestamped-view-index-is-present",
                ),
            )));
        };
        let Some(position) = view.source_index(index) else {
            return Err(Box::new(ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal",
                    "timestamped-view-index-is-present",
                ),
            )));
        };
        let interval = interval_at(late_inputs, position);
        arrival = late_inputs
            .arrivals
            .get(position)
            .copied()
            .flatten()
            .unwrap_or(arrival);
        let instant = cover.latest_instant(observed.stamp, interval);
        let identity = try_screen_identity(observed.authority, observed.identity)?;
        let order_identity = try_screen_order_identity(observed.authority, observed.identity)?;
        let index = u64::try_from(position).unwrap_or(u64::MAX);
        if cutoff.is_late(instant, arrival) {
            if late_inputs.admit_late.contains(&identity) {
                admitted.push(AdmittedLate {
                    position: index,
                    observation: try_clone_screen_text(&identity)?,
                });
                admitted_names.push(identity);
            } else {
                late.push(LateEntry {
                    position: index,
                    observation: try_clone_screen_text(&identity)?,
                    stamp: instant,
                    arrival,
                    anchors: Vec::new(),
                });
                excluded.push(LateObservation {
                    observation: order_identity,
                    stamp: observed.stamp,
                    interval,
                    arrival,
                });
                continue;
            }
        }
        kept.push(position);
        arrivals.push(Some(arrival));
    }
    if kept.is_empty() {
        return Err(Box::new(refused("invalid-value", BTreeMap::new())));
    }
    let unmatched_count = late_inputs
        .admit_late
        .iter()
        .filter(|name| !admitted_names.iter().any(|admitted| admitted == *name))
        .count();
    let mut unmatched = Vec::new();
    reserve_screen_rows(&mut unmatched, unmatched_count)?;
    for name in &late_inputs.admit_late {
        if !admitted_names.iter().any(|admitted| admitted == name) {
            unmatched.push(try_clone_screen_text(name)?);
        }
    }
    Ok(Some(Screened {
        trace: None,
        late: Some(late),
        lateness: Lateness {
            cutoff: Some(cutoff),
            arrivals: Vec::new(),
            late: excluded,
            admitted: admitted_names,
        },
        admitted,
        unmatched,
        kept,
        arrivals,
    }))
}

fn try_screen_order_identity(
    authority: &str,
    document: &str,
) -> Result<String, Box<ClauseDisposition>> {
    let sample_index = (authority == fsl_replay_spine::spine::SAMPLE_AUTHORITY)
        .then(|| {
            document
                .split_once('#')
                .map_or(document, |(index, _)| index)
        })
        .and_then(|index| index.parse::<u64>().ok());
    let requested = authority
        .len()
        .saturating_add(document.len())
        .saturating_add(24)
        .saturating_add(1);
    let mut identity = String::new();
    identity
        .try_reserve_exact(requested)
        .map_err(|_| Box::new(native_allocation_disposition(requested)))?;
    if let Some(index) = sample_index {
        let digits = if index == 0 {
            1
        } else {
            usize::try_from(index.ilog10().saturating_add(1)).unwrap_or(20)
        };
        write!(identity, "{authority}\0{digits:02}:{index}")
    } else {
        write!(identity, "{authority}\0{document}")
    }
    .map_err(|_| {
        Box::new(ClauseDisposition::EvaluateFault(
            filament_semantic_value::catalog::InternalFault::new(
                "temporal",
                "screened-order-identity-is-formattable",
            ),
        ))
    })?;
    Ok(identity)
}

fn reserve_screen_rows<T>(
    rows: &mut Vec<T>,
    additional: usize,
) -> Result<(), Box<ClauseDisposition>> {
    rows.try_reserve_exact(additional).map_err(|_| {
        Box::new(native_allocation_disposition(
            additional.saturating_mul(std::mem::size_of::<T>()),
        ))
    })
}

fn try_clone_screen_text(text: &str) -> Result<String, Box<ClauseDisposition>> {
    let mut cloned = String::new();
    cloned
        .try_reserve_exact(text.len())
        .map_err(|_| Box::new(native_allocation_disposition(text.len())))?;
    cloned.push_str(text);
    Ok(cloned)
}

fn try_screen_identity(authority: &str, document: &str) -> Result<String, Box<ClauseDisposition>> {
    let index = if authority == fsl_replay_spine::spine::SAMPLE_AUTHORITY {
        document
            .split_once('#')
            .map_or(document, |(index, _)| index)
            .parse::<u64>()
            .ok()
    } else {
        None
    };
    let identity_len = index.map_or(document.len(), |index| {
        if index == 0 {
            1
        } else {
            usize::try_from(index.ilog10().saturating_add(1)).unwrap_or(20)
        }
    });
    let requested = authority
        .len()
        .saturating_mul(2)
        .saturating_add(identity_len)
        .saturating_add(32);
    let mut identity = String::new();
    identity
        .try_reserve_exact(requested)
        .map_err(|_| Box::new(native_allocation_disposition(requested)))?;
    if let Some(index) = index {
        write!(
            identity,
            "{}:{}{}:{}",
            authority.len(),
            authority,
            identity_len,
            index
        )
    } else {
        write!(
            identity,
            "{}:{}{}:{}",
            authority.len(),
            authority,
            identity_len,
            document
        )
    }
    .map_err(|_| {
        Box::new(ClauseDisposition::EvaluateFault(
            filament_semantic_value::catalog::InternalFault::new(
                "temporal",
                "screened-identity-is-formattable",
            ),
        ))
    })?;
    Ok(identity)
}

/// FR-966 "Interval stamp admission": the first observation, in input order,
/// whose interval stamp is malformed or does not hold its nominal stamp,
/// refused at stage `admit` naming member `interval` and its position.
pub(super) fn admit_intervals(
    observations: &[TimestampedObservation],
    late: &LateInputs,
) -> Result<(), Box<ClauseDisposition>> {
    for (position, (observed, interval)) in observations.iter().zip(&late.intervals).enumerate() {
        if interval.is_some_and(|interval| !interval.admits(observed.stamp)) {
            return Err(Box::new(refused(
                "invalid-value",
                BTreeMap::from([
                    ("member", "interval".to_owned()),
                    ("position", position.to_string()),
                ]),
            )));
        }
    }
    Ok(())
}

/// FR-501 "Late-data cutoff": classify every observation of the timestamped
/// trace and keep the on-time ones. `None` when the trace selects no cutoff
/// and names no observation to admit, so it is read as it is.
///
/// # Errors
///
/// The `admit` refusal of a trace whose every observation is late, which
/// has no position to evaluate (FR-966 "Positions of on-time observations").
pub(super) fn screen(
    observations: &[TimestampedObservation],
    progress: ProgressAssertion,
    window: &TimestampedWindow,
) -> Result<Option<Screened>, Box<ClauseDisposition>> {
    admit_intervals(observations, &window.late)?;
    let late_inputs = &window.late;
    let Some(cutoff) = late_inputs.cutoff else {
        if late_inputs.admit_late.is_empty() {
            return Ok(None);
        }
        return Ok(Some(Screened {
            trace: Some(TraceInput::Timestamped {
                observations: observations.to_vec(),
                progress,
                window: Box::new(window.clone()),
            }),
            late: None,
            admitted: Vec::new(),
            unmatched: late_inputs.admit_late.clone(),
            lateness: Lateness::default(),
            kept: (0..observations.len()).collect(),
            arrivals: observations
                .iter()
                .enumerate()
                .scan(progress.watermark, |arrival, (position, _)| {
                    *arrival = late_inputs
                        .arrivals
                        .get(position)
                        .copied()
                        .flatten()
                        .unwrap_or(*arrival);
                    Some(Some(*arrival))
                })
                .collect(),
        }));
    };
    let cover = eval_cover(window.cover);
    let mut arrival = progress.watermark;
    let mut kept = Vec::new();
    let mut late = Vec::new();
    let mut excluded = Vec::new();
    let mut admitted = Vec::new();
    for (position, observed) in observations.iter().enumerate() {
        let interval = interval_at(late_inputs, position);
        // An observation with no arrival watermark is admitted at the one of
        // the observation before it, or at `W` for the first.
        arrival = late_inputs
            .arrivals
            .get(position)
            .copied()
            .flatten()
            .unwrap_or(arrival);
        let instant = cover.latest_instant(observed.stamp, interval);
        let identity = document_identity(&observed.document);
        let index = u64::try_from(position).unwrap_or(u64::MAX);
        if cutoff.is_late(instant, arrival) {
            if late_inputs.admit_late.contains(&identity) {
                admitted.push(AdmittedLate {
                    position: index,
                    observation: identity,
                });
            } else {
                late.push(LateEntry {
                    position: index,
                    observation: identity,
                    stamp: instant,
                    arrival,
                    anchors: Vec::new(),
                });
                excluded.push(LateObservation {
                    observation: observation_identity(&observed.document),
                    stamp: observed.stamp,
                    interval,
                    arrival,
                });
                continue;
            }
        }
        kept.push((position, arrival));
    }
    if kept.is_empty() {
        return Err(Box::new(refused("invalid-value", BTreeMap::new())));
    }
    let unmatched = late_inputs
        .admit_late
        .iter()
        .filter(|name| !admitted.iter().any(|entry| &entry.observation == *name))
        .cloned()
        .collect();
    let renumbered: BTreeMap<u64, u64> = kept
        .iter()
        .enumerate()
        .filter_map(|(new, (old, _))| Some((u64::try_from(*old).ok()?, u64::try_from(new).ok()?)))
        .collect();
    let on_time = TimestampedWindow {
        missing_valuations: window
            .missing_valuations
            .iter()
            .filter_map(|missing| {
                Some(TimestampedMissingValuation {
                    position: *renumbered.get(&missing.position)?,
                    atom: missing.atom,
                })
            })
            .collect(),
        late: LateInputs {
            intervals: kept
                .iter()
                .map(|(position, _)| interval_at(late_inputs, *position))
                .collect(),
            arrivals: kept.iter().map(|(_, arrival)| Some(*arrival)).collect(),
            cutoff: Some(cutoff),
            ..late_inputs.clone()
        },
        ..window.clone()
    };
    Ok(Some(Screened {
        trace: Some(TraceInput::Timestamped {
            observations: kept
                .iter()
                .filter_map(|(position, _)| observations.get(*position).cloned())
                .collect(),
            progress,
            window: Box::new(on_time),
        }),
        late: Some(late),
        lateness: Lateness {
            cutoff: Some(cutoff),
            arrivals: Vec::new(),
            late: excluded,
            admitted: admitted
                .iter()
                .map(|entry| entry.observation.clone())
                .collect(),
        },
        admitted,
        unmatched,
        kept: kept.iter().map(|(position, _)| *position).collect(),
        arrivals: kept.iter().map(|(_, arrival)| Some(*arrival)).collect(),
    }))
}

/// The canonical positions of the activations whose windows hold `instant`:
/// an activation anchored at a position stamped `a` reads `[a - past, a +
/// future]` (FR-501 "Late-data cutoff"). An `on origin` clause activates at
/// position 0 only.
pub(super) fn anchors(
    activation: &Activation,
    stamps: &[u64],
    (past, future): (u64, u64),
    instant: u64,
) -> Vec<u64> {
    let count = match activation {
        Activation::Origin => stamps.len().min(1),
        Activation::Each { .. } => stamps.len(),
    };
    stamps
        .iter()
        .take(count)
        .enumerate()
        .filter(|(_, stamp)| {
            let stamp = i128::from(**stamp);
            let instant = i128::from(instant);
            stamp - i128::from(past) <= instant && instant <= stamp + i128::from(future)
        })
        .filter_map(|(position, _)| u64::try_from(position).ok())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_eval::temporal::{LateCutoff, StampInterval};
    use fsl_foundation::progress::{ProgressClosure, ProgressCompleteness};
    use fsl_replay_spine::spine::trace_input::{LateInputs, TimestampedObservationSourceRef};
    use ix_trace_rs::trace;

    fn progress(watermark: u64) -> ProgressAssertion {
        ProgressAssertion {
            watermark,
            completeness: ProgressCompleteness::Complete {
                through: watermark,
            },
            scope: ProgressClosure::Open,
            execution: ProgressClosure::Open,
        }
    }

    #[trace("FR-966-AC-1")]
    #[test]
    fn owned_screening_admits_intervals_before_cutoff_selection() {
        let observations = [TimestampedObservation {
            document: fsl_replay_spine::spine::sample_position("{\"value\":7}"),
            stamp: 7,
            order_key: None,
        }];
        let window = TimestampedWindow {
            binding: None,
            authoritative_origin: false,
            cover: None,
            missing_valuations: Vec::new(),
            late: LateInputs {
                intervals: vec![Some(StampInterval {
                    earliest: 4,
                    latest: 6,
                    earliest_open: false,
                    latest_open: false,
                })],
                ..LateInputs::default()
            },
        };

        let error = match screen(&observations, progress(0), &window) {
            Err(error) => error,
            Ok(_) => panic!("owned screening refuses an invalid interval"),
        };
        let ClauseDisposition::Admit(
            super::super::AdmissionFailure::Refused(ref refusal),
        ) = *error
        else {
            panic!("the invalid interval is an admission refusal");
        };
        assert_eq!(
            refusal.fields.get("member").map(String::as_str),
            Some("interval")
        );
        assert_eq!(
            refusal.fields.get("position").map(String::as_str),
            Some("0")
        );
    }

    #[trace("FR-643-AC-29", "FR-966-AC-4")]
    #[test]
    fn borrowed_and_owned_cutoff_screening_keep_inherited_arrivals_aligned() {
        let observations = [
            TimestampedObservation {
                document: fsl_replay_spine::spine::sample_position("{\"value\":1}"),
                stamp: 1,
                order_key: None,
            },
            TimestampedObservation {
                document: fsl_replay_spine::spine::sample_position("{\"value\":2}"),
                stamp: 5,
                order_key: None,
            },
        ];
        let progress = progress(0);
        let window = TimestampedWindow {
            binding: None,
            authoritative_origin: false,
            cover: None,
            missing_valuations: Vec::new(),
            late: LateInputs {
                arrivals: vec![Some(4)],
                cutoff: Some(LateCutoff::FixedInstant { cutoff: 2 }),
                ..LateInputs::default()
            },
        };
        let view = TimestampedReadView {
            source: TimestampedObservationSourceRef::Slice(&observations),
            progress,
            validated_prefix: 0,
            window: &window,
            source_indices: None,
            effective_arrivals: None,
        };

        let owned = screen(&observations, progress, &window)
            .expect("owned screening succeeds")
            .expect("the cutoff screens the trace");
        let borrowed = screen_view(&view)
            .expect("borrowed screening succeeds")
            .expect("the cutoff screens the trace");
        assert_eq!(owned.kept, [1]);
        assert_eq!(owned.arrivals, [Some(4)]);
        assert_eq!(borrowed.kept, owned.kept);
        assert_eq!(borrowed.arrivals, owned.arrivals);
        assert_eq!(borrowed.late, owned.late);
        assert_eq!(borrowed.lateness, owned.lateness);
        let retained = TimestampedReadView {
            source: view.source,
            progress,
            validated_prefix: 0,
            window: &window,
            source_indices: Some(&borrowed.kept),
            effective_arrivals: Some(&borrowed.arrivals),
        };
        assert_eq!(retained.get(0).map(|observation| observation.stamp), Some(5));
        assert_eq!(retained.arrival_at(0), Some(4));
        assert_eq!(retained.arrival_for_source_index(1), Some(4));
    }
}
