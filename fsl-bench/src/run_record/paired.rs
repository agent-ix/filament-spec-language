// SPDX-License-Identifier: AGPL-3.0-or-later
//! Summaries of counter-free whole-request observations from one session.

use super::{
    IdentityMode, Instrumentation, Metric, PairedObservation, PairedSummary, RunOutcome, RunRecord,
    WallScope,
};
use std::collections::BTreeSet;

const MIN_COMPLETE_PAIRS: usize = 5;

/// An external comparison of the complete exact outcomes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExactParity {
    /// The caller checked the exact verdict, evidence bytes and required witness and stop parity.
    /// The caller also verified that both intended routes ran without fallback,
    /// including when fallback counters were unavailable.
    Attested,
    /// No complete comparison established exact parity for this pair.
    Unestablished,
}

/// One alternating round, with caller-supplied parity evidence.
#[derive(Clone, Copy, Debug)]
pub struct RawPair<'a> {
    /// Baseline observation in this round.
    pub baseline: &'a RunRecord,
    /// Candidate observation in this round.
    pub candidate: &'a RunRecord,
    /// Evidence of exact outcome parity and execution without fallback.
    pub parity: ExactParity,
}

/// A collection that cannot produce a paired wall summary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SummaryError {
    /// An observation id appeared in more than one position.
    DuplicateObservationId(String),
    /// A record cannot be included in this collection.
    IncompatibleObservation {
        /// Id of the incompatible record.
        observation: String,
        /// Record field that prevents comparison.
        field: &'static str,
    },
    /// Completed observations report contradictory verdicts for the same workload and seed.
    DivergentVerdict {
        /// First completed observation in round order.
        first_observation: String,
        /// Completed observation with the contradictory verdict.
        contradictory_observation: String,
    },
    /// Too few rounds completed with attested parity.
    InsufficientCompletePairs {
        /// Total number of raw rounds supplied.
        supplied: usize,
        /// Rounds eligible for summary statistics.
        complete: usize,
        /// Minimum number of eligible rounds.
        required: usize,
    },
    /// A zero median makes relative median absolute deviation undefined.
    ZeroMedian,
    /// A timing calculation overflowed or did not fit the summary fields.
    Overflow,
}

/// Summarize complete request-wall pairs in their original round order.
/// The caller supplies pairs from one physical host and alternating session
/// and attests that the corpus row denotes the same request and inputs.
/// Statistics use complete, attested pairs with matching outcomes and no
/// recorded fallback. Every raw difference and id is retained. Censored
/// negatives count individual runs with an incomplete verdict or a fallback.
/// Contradictory completed verdicts invalidate the entire session.
pub fn summarize_pairs(raw: &[RawPair<'_>]) -> Result<PairedSummary, SummaryError> {
    let Some(first) = raw.first() else {
        return Err(insufficient(0, 0));
    };
    let mut ids = BTreeSet::new();
    let mut baseline_observations = Vec::with_capacity(raw.len());
    let mut candidate_observations = Vec::with_capacity(raw.len());
    let mut pairs = Vec::with_capacity(raw.len());
    let mut baseline_times = Vec::new();
    let mut candidate_times = Vec::new();
    let mut censored_negatives = 0;
    let mut first_completed: Option<&RunRecord> = None;
    for pair in raw {
        let RawPair {
            baseline,
            candidate,
            parity,
        } = *pair;
        for record in [baseline, candidate] {
            if !ids.insert(record.observation_id.as_str()) {
                return Err(SummaryError::DuplicateObservationId(
                    record.observation_id.clone(),
                ));
            }
            check_record(record, first.baseline)?;
            if verdict_completed(&record.outcome) {
                let prior = first_completed.get_or_insert(record);
                if prior.outcome != record.outcome {
                    return Err(SummaryError::DivergentVerdict {
                        first_observation: prior.observation_id.clone(),
                        contradictory_observation: record.observation_id.clone(),
                    });
                }
            }
        }
        for (record, cohort) in [(baseline, first.baseline), (candidate, first.candidate)] {
            if record.build != cohort.build {
                return Err(incompatible(record, "build"));
            }
            if censored(record) {
                censored_negatives += 1;
            }
        }
        let complete = parity == ExactParity::Attested
            && !censored(baseline)
            && !censored(candidate)
            && baseline.outcome == candidate.outcome;
        if complete {
            if let (
                Metric::Observed {
                    value: baseline_bytes,
                },
                Metric::Observed {
                    value: candidate_bytes,
                },
            ) = (&baseline.artifact_bytes, &candidate.artifact_bytes)
            {
                if baseline_bytes != candidate_bytes {
                    return Err(incompatible(candidate, "artifact_bytes"));
                }
            }
            baseline_times.push(baseline.request_wall_ns);
            candidate_times.push(candidate.request_wall_ns);
        }
        baseline_observations.push(baseline.observation_id.clone());
        candidate_observations.push(candidate.observation_id.clone());
        pairs.push(PairedObservation {
            baseline_observation: baseline.observation_id.clone(),
            candidate_observation: candidate.observation_id.clone(),
            paired_difference_ns: difference(baseline.request_wall_ns, candidate.request_wall_ns)?,
            exact_obligation_completed: complete,
        });
    }
    if baseline_times.len() < MIN_COMPLETE_PAIRS {
        return Err(insufficient(raw.len(), baseline_times.len()));
    }

    let baseline = statistics(&mut baseline_times)?;
    let candidate = statistics(&mut candidate_times)?;
    Ok(PairedSummary {
        baseline_observations,
        candidate_observations,
        baseline_median_ns: baseline.median,
        baseline_iqr_ns: baseline.iqr,
        candidate_median_ns: candidate.median,
        candidate_iqr_ns: candidate.iqr,
        pairs,
        session_noise_ppm: baseline.relative_mad_ppm.max(candidate.relative_mad_ppm),
        censored_negatives,
    })
}

fn insufficient(supplied: usize, complete: usize) -> SummaryError {
    SummaryError::InsufficientCompletePairs {
        supplied,
        complete,
        required: MIN_COMPLETE_PAIRS,
    }
}

fn incompatible(record: &RunRecord, field: &'static str) -> SummaryError {
    SummaryError::IncompatibleObservation {
        observation: record.observation_id.clone(),
        field,
    }
}

fn check_record(record: &RunRecord, representative: &RunRecord) -> Result<(), SummaryError> {
    let same_seed = match (&record.seed, &representative.seed) {
        (Metric::Observed { value: current }, Metric::Observed { value: first }) => {
            current == first
        }
        (Metric::NotApplicable { .. }, Metric::NotApplicable { .. }) => true,
        _ => false,
    };
    let checks = [
        (record.is_current_schema(), "schema"),
        (
            record.wall_scope == WallScope::CompleteRequest,
            "wall_scope",
        ),
        (record.identity_mode == IdentityMode::Exact, "identity_mode"),
        (
            record.instrumentation == Instrumentation::CounterFree,
            "instrumentation",
        ),
        (
            record.corpus_row == representative.corpus_row
                && record.family == representative.family,
            "corpus_row",
        ),
        (
            record.host.operating_system == representative.host.operating_system,
            "operating_system",
        ),
        (record.host.cpu == representative.host.cpu, "cpu"),
        (
            record.build.harness_revision == representative.build.harness_revision,
            "harness_revision",
        ),
        (
            record.build.toolchain == representative.build.toolchain,
            "toolchain",
        ),
        (
            record.build.build_profile == representative.build.build_profile,
            "build_profile",
        ),
        (
            record.execution_mode == representative.execution_mode,
            "execution_mode",
        ),
        (same_seed, "seed"),
    ];
    for (matches, field) in checks {
        if !matches {
            return Err(incompatible(record, field));
        }
    }
    Ok(())
}

fn verdict_completed(outcome: &RunOutcome) -> bool {
    matches!(outcome, RunOutcome::Success | RunOutcome::Violation)
}

fn censored(record: &RunRecord) -> bool {
    !verdict_completed(&record.outcome)
        || matches!(record.routes.fallbacks, Metric::Observed { value } if value != 0)
}

fn difference(baseline: u128, candidate: u128) -> Result<i128, SummaryError> {
    if candidate >= baseline {
        return i128::try_from(candidate - baseline).map_err(|_| SummaryError::Overflow);
    }
    // Subtract one before conversion so the negative endpoint remains representable.
    i128::try_from(baseline - candidate - 1)
        .map(|magnitude| -magnitude - 1)
        .map_err(|_| SummaryError::Overflow)
}

struct Statistics {
    median: u128,
    iqr: u128,
    relative_mad_ppm: u32,
}

fn statistics(values: &mut [u128]) -> Result<Statistics, SummaryError> {
    values.sort_unstable();
    let median = sorted_median(values);
    if median == 0 {
        return Err(SummaryError::ZeroMedian);
    }
    // Split sorted observations into halves, including the middle sample in both
    // halves for an odd count. Fractional nanoseconds round down.
    let middle = values.len() / 2;
    let lower = sorted_median(&values[..middle + values.len() % 2]);
    let upper = sorted_median(&values[middle..]);
    let mut deviations: Vec<_> = values.iter().map(|value| value.abs_diff(median)).collect();
    deviations.sort_unstable();
    let scaled = sorted_median(&deviations)
        .checked_mul(1_000_000)
        .ok_or(SummaryError::Overflow)?;
    let relative_mad_ppm = u32::try_from(scaled / median).map_err(|_| SummaryError::Overflow)?;
    Ok(Statistics {
        median,
        iqr: upper - lower,
        relative_mad_ppm,
    })
}

fn sorted_median(values: &[u128]) -> u128 {
    let lower = values[(values.len() - 1) / 2];
    let upper = values[values.len() / 2];
    lower + (upper - lower) / 2
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::run_record::{
        not_measured, BuildIdentity, CorpusFamily, ExecutionMode, HostConditions, RouteCounters,
        WorkCounters,
    };

    fn observation(side: &str, round: usize, wall: u128) -> RunRecord {
        RunRecord {
            schema: RunRecord::SCHEMA.to_owned(),
            version: RunRecord::VERSION,
            observation_id: format!("{side}-{round}"),
            corpus_row: "fixture-row".to_owned(),
            family: CorpusFamily::Synthetic,
            identity_mode: IdentityMode::Exact,
            instrumentation: Instrumentation::CounterFree,
            execution_mode: ExecutionMode::FreshProcessColdRequest,
            seed: Metric::Observed { value: 7 },
            build: BuildIdentity {
                fsl_revision: side.to_owned(),
                harness_revision: "harness".to_owned(),
                lockfile_sha256: "lockfile".to_owned(),
                toolchain: "compiler".to_owned(),
                build_profile: "release".to_owned(),
            },
            host: HostConditions {
                operating_system: "test os".to_owned(),
                cpu: "test cpu".to_owned(),
                load_before: not_measured("fixture"),
                load_after: not_measured("fixture"),
                competing_clients: not_measured("fixture"),
            },
            routes: RouteCounters {
                attempted: not_measured("fixture"),
                admitted: not_measured("fixture"),
                selected: 1,
                executed: Metric::Observed { value: 1 },
                fallbacks: Metric::Observed { value: 0 },
            },
            selected_backend: not_measured("fixture"),
            executed_backend: not_measured("fixture"),
            work: WorkCounters {
                candidates: not_measured("fixture"),
                edges: not_measured("fixture"),
                distinct_states: not_measured("fixture"),
                product_states: not_measured("fixture"),
                duplicates: not_measured("fixture"),
                width_histogram: not_measured("fixture"),
                materializations: not_measured("fixture"),
                logical_charges: not_measured("fixture"),
                workers_used: not_measured("fixture"),
                allocation_requests: not_measured("fixture"),
                peak_live_allocation_bytes: not_measured("fixture"),
                process_peak_rss_bytes: not_measured("fixture"),
                stored_state_bytes: not_measured("fixture"),
                evidence_bytes: not_measured("fixture"),
            },
            wall_scope: WallScope::CompleteRequest,
            request_wall_ns: wall,
            critical_path_ns: Metric::Observed { value: 1 },
            phases: Vec::new(),
            outcome: RunOutcome::Success,
            artifact_bytes: Metric::Observed { value: 42 },
        }
    }

    fn rounds(baseline: &[u128], candidate: &[u128]) -> Vec<(RunRecord, RunRecord)> {
        baseline
            .iter()
            .zip(candidate)
            .enumerate()
            .map(|(round, (&a, &b))| (observation("a", round, a), observation("b", round, b)))
            .collect()
    }

    fn borrowed(records: &[(RunRecord, RunRecord)]) -> Vec<RawPair<'_>> {
        records
            .iter()
            .map(|(baseline, candidate)| RawPair {
                baseline,
                candidate,
                parity: ExactParity::Attested,
            })
            .collect()
    }

    #[test]
    fn whole_request_summary_preserves_censored_round_and_matched_violation() {
        let mut records = rounds(
            &[120, 100, 140, 110, 130, 990],
            &[100, 85, 110, 90, 105, 2000],
        );
        for (baseline, candidate) in &mut records[..5] {
            baseline.outcome = RunOutcome::Violation;
            candidate.outcome = RunOutcome::Violation;
        }
        records[5].0.outcome = RunOutcome::Error {
            code: "timeout".to_owned(),
        };
        records[5].1.outcome = RunOutcome::Unsupported {
            code: "route".to_owned(),
            locus: not_measured("fixture"),
        };
        let mut raw = borrowed(&records);
        raw[5].parity = ExactParity::Unestablished;

        let summary = summarize_pairs(&raw).unwrap();
        assert_eq!(
            (summary.baseline_median_ns, summary.baseline_iqr_ns),
            (120, 20)
        );
        assert_eq!(
            (summary.candidate_median_ns, summary.candidate_iqr_ns),
            (100, 15)
        );
        assert_eq!(summary.session_noise_ppm, 100_000);
        assert_eq!(summary.pairs[0].paired_difference_ns, -20);
        assert!(summary.pairs[1].exact_obligation_completed);
        assert_eq!(summary.censored_negatives, 2);
        assert_eq!(summary.baseline_observations[5], "a-5");
        assert_eq!(summary.candidate_observations[5], "b-5");
        assert_eq!(summary.pairs[5].paired_difference_ns, 1010);
        assert!(!summary.pairs[5].exact_obligation_completed);
    }

    #[test]
    fn complete_pairs_require_parity_and_allow_more_than_five_rounds() {
        let records = rounds(&[100; 6], &[90; 6]);
        let mut raw = borrowed(&records);
        assert!(summarize_pairs(&raw).unwrap().pairs[5].exact_obligation_completed);
        raw[5].parity = ExactParity::Unestablished;
        assert!(!summarize_pairs(&raw).unwrap().pairs[5].exact_obligation_completed);
        raw[4].parity = ExactParity::Unestablished;
        assert_eq!(
            summarize_pairs(&raw),
            Err(SummaryError::InsufficientCompletePairs {
                supplied: 6,
                complete: 4,
                required: 5,
            })
        );
    }

    #[test]
    fn observed_fallbacks_censor_matching_runs_even_with_attested_parity() {
        let mut records = rounds(&[100; 7], &[90, 90, 90, 90, 90, 1, 2]);
        records[0].1.routes.fallbacks = not_measured("caller verified intended route");
        records[5].1.routes.fallbacks = Metric::Observed { value: 2 };
        records[6].1.routes.fallbacks = Metric::Observed { value: 1 };
        records[6].1.outcome = RunOutcome::Incomplete {
            code: "timeout".to_owned(),
            locus: not_measured("fixture"),
        };

        let summary = summarize_pairs(&borrowed(&records)).unwrap();
        assert_eq!(summary.candidate_median_ns, 90);
        assert!(summary.pairs[0].exact_obligation_completed);
        assert!(!summary.pairs[5].exact_obligation_completed);
        assert_eq!(summary.pairs[5].candidate_observation, "b-5");
        assert_eq!(summary.pairs[5].paired_difference_ns, -99);
        assert!(!summary.pairs[6].exact_obligation_completed);
        assert_eq!(summary.censored_negatives, 2);

        assert_eq!(
            summarize_pairs(&borrowed(&records)[1..]),
            Err(SummaryError::InsufficientCompletePairs {
                supplied: 6,
                complete: 4,
                required: 5,
            })
        );
    }

    #[test]
    fn scans_every_round_for_duplicate_ids_and_mixed_workloads() {
        let mut records = rounds(&[100; 6], &[90; 6]);
        records[5].1.observation_id = records[0].0.observation_id.clone();
        assert_eq!(
            summarize_pairs(&borrowed(&records)),
            Err(SummaryError::DuplicateObservationId("a-0".to_owned()))
        );
        records[5].1.observation_id = "b-5".to_owned();
        records[5].0.corpus_row = "another-fixture".to_owned();
        records[5].1.corpus_row = "another-fixture".to_owned();
        assert_eq!(
            summarize_pairs(&borrowed(&records)),
            Err(SummaryError::IncompatibleObservation {
                observation: "a-5".to_owned(),
                field: "corpus_row",
            })
        );
    }

    #[test]
    fn prepared_probes_and_changed_harness_are_incompatible() {
        let mut records = rounds(&[100; 6], &[90; 6]);
        records[5].1.wall_scope = WallScope::PreparedProbe;
        assert_eq!(
            summarize_pairs(&borrowed(&records)),
            Err(SummaryError::IncompatibleObservation {
                observation: "b-5".to_owned(),
                field: "wall_scope",
            })
        );
        records[5].1.wall_scope = WallScope::CompleteRequest;
        for (_, candidate) in &mut records {
            candidate.build.harness_revision = "different-harness".to_owned();
        }
        assert_eq!(
            summarize_pairs(&borrowed(&records)),
            Err(SummaryError::IncompatibleObservation {
                observation: "b-0".to_owned(),
                field: "harness_revision",
            })
        );
    }

    #[test]
    fn contradictory_verdicts_invalidate_sessions_even_without_attested_parity() {
        let mut records = rounds(&[100; 6], &[90; 6]);
        records[5].1.outcome = RunOutcome::Violation;
        let mut raw = borrowed(&records);
        raw[5].parity = ExactParity::Unestablished;
        assert_eq!(
            summarize_pairs(&raw),
            Err(SummaryError::DivergentVerdict {
                first_observation: "a-0".to_owned(),
                contradictory_observation: "b-5".to_owned(),
            })
        );

        records[5].0.outcome = RunOutcome::Violation;
        assert_eq!(
            summarize_pairs(&borrowed(&records)),
            Err(SummaryError::DivergentVerdict {
                first_observation: "a-0".to_owned(),
                contradictory_observation: "a-5".to_owned(),
            })
        );
    }
}
