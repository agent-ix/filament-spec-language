// SPDX-License-Identifier: AGPL-3.0-or-later
//! Release decisions from saved complete product request campaigns.

use super::{
    evaluate_campaign, has_complete_analysis_result, has_qualified_product_route,
    has_requested_item_coverage, item_backends, parse_product_outcome, product_route_evidence,
    project_outcome, requested_item_count, ProductCampaign, ProductExecutionClass,
    ProductObservation,
};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::time::Duration;

const PPM: u128 = 1_000_000;
const REGRESSION_FLOOR_PPM: u32 = 50_000;

#[derive(Deserialize)]
enum ScorecardFormat {
    #[serde(rename = "product-release-scorecard/1")]
    V1,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Scorecard {
    #[serde(rename = "format")]
    _format: ScorecardFormat,
    rows: Vec<RequiredRow>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RequiredRow {
    row_id: String,
    campaign: PathBuf,
    request: PathBuf,
    request_sha256: String,
    baseline: RequiredArm,
    candidate: RequiredArm,
    expected_exit_code: i32,
    minimum_pairs: usize,
    maximum_noise_ppm: u32,
    maximum_candidate_to_baseline_ppm: Option<u32>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RequiredArm {
    executable_sha256: String,
    backend: String,
    execution_class: ProductExecutionClass,
}

/// Qualification decision and evidence digests for the required rows.
#[derive(Debug, Serialize)]
pub struct ScorecardDecision {
    format: &'static str,
    scorecard_sha256: String,
    /// True only when every required row passed.
    pub qualified: bool,
    rows: Vec<RowDecision>,
}

#[derive(Debug, Serialize)]
struct RowDecision {
    row_id: String,
    campaign: PathBuf,
    campaign_sha256: Option<String>,
    baseline_median_ns: Option<u128>,
    candidate_median_ns: Option<u128>,
    session_noise_ppm: Option<u32>,
    failures: Vec<String>,
}

/// Evaluate every required row using the existing campaign report format.
///
/// An invalid scorecard is an input error. Missing or unusable evidence for a
/// declared row produces a failed row alongside the other results.
#[implements("NFR-141-AC-33")]
pub fn evaluate_release_scorecard(path: &Path) -> io::Result<ScorecardDecision> {
    let input = fs::read(path)?;
    let scorecard: Scorecard = serde_json::from_slice(&input)?;
    scorecard.validate()?;
    let directory = path.parent().unwrap_or_else(|| Path::new("."));
    let rows: Vec<_> = scorecard
        .rows
        .iter()
        .map(|row| row.evaluate(directory))
        .collect();
    Ok(ScorecardDecision {
        format: "product-release-scorecard-decision/1",
        scorecard_sha256: format!("{:x}", Sha256::digest(&input)),
        qualified: rows.iter().all(|row| row.failures.is_empty()),
        rows,
    })
}

impl Scorecard {
    fn validate(&self) -> io::Result<()> {
        if self.rows.is_empty() {
            return Err(io::Error::other("scorecard has no required rows"));
        }
        let mut ids = BTreeSet::new();
        for row in &self.rows {
            if row.row_id.trim().is_empty() || !ids.insert(&row.row_id) {
                return Err(io::Error::other(
                    "scorecard row IDs must be nonempty and unique",
                ));
            }
            if !is_sha256(&row.request_sha256)
                || !row.baseline.is_valid()
                || !row.candidate.is_valid()
                || row.minimum_pairs < 5
                || row.maximum_noise_ppm >= 1_000_000
                || row.maximum_candidate_to_baseline_ppm == Some(0)
            {
                return Err(io::Error::other(format!(
                    "invalid request, route, or timing declaration for row {}",
                    row.row_id
                )));
            }
        }
        Ok(())
    }
}

impl RequiredArm {
    fn is_valid(&self) -> bool {
        is_sha256(&self.executable_sha256)
            && !self.backend.trim().is_empty()
            && !matches!(
                self.execution_class,
                ProductExecutionClass::NotExposed | ProductExecutionClass::NotRun
            )
    }

    fn is_different_class(&self, class: ProductExecutionClass) -> bool {
        matches!(
            class,
            ProductExecutionClass::General
                | ProductExecutionClass::Compiled
                | ProductExecutionClass::Mixed
        ) && class != self.execution_class
    }
}

impl RequiredRow {
    fn evaluate(&self, directory: &Path) -> RowDecision {
        let mut decision = RowDecision {
            row_id: self.row_id.clone(),
            campaign: self.campaign.clone(),
            campaign_sha256: None,
            baseline_median_ns: None,
            candidate_median_ns: None,
            session_noise_ppm: None,
            failures: Vec::new(),
        };
        let input = match fs::read(directory.join(&self.campaign)) {
            Ok(input) => input,
            Err(error) => {
                decision
                    .failures
                    .push(format!("required campaign is unavailable: {error}"));
                return decision;
            }
        };
        decision.campaign_sha256 = Some(format!("{:x}", Sha256::digest(&input)));
        let mut campaign: ProductCampaign = match serde_json::from_slice(&input) {
            Ok(campaign) => campaign,
            Err(error) => {
                decision
                    .failures
                    .push(format!("invalid campaign report: {error}"));
                return decision;
            }
        };
        let item_count = match self.frozen_item_count(directory) {
            Ok(count) => count,
            Err(error) => {
                decision
                    .failures
                    .push(format!("invalid frozen request: {error}"));
                return decision;
            }
        };
        // Qualify against the release declaration and observations, not the
        // standalone command's verdict or previously derived timing summary.
        campaign.failures.clear();
        self.check_observations(&mut campaign, item_count);
        evaluate_campaign(&mut campaign, |candidate, baseline, noise| {
            self.timing_failure(candidate, baseline, noise)
        });
        decision.baseline_median_ns = campaign.baseline_median_ns;
        decision.candidate_median_ns = campaign.candidate_median_ns;
        decision.session_noise_ppm = campaign.session_noise_ppm;
        decision.failures = campaign.failures;
        decision
    }

    fn frozen_item_count(&self, directory: &Path) -> io::Result<usize> {
        let request = fs::read(directory.join(&self.request))?;
        if format!("{:x}", Sha256::digest(&request)) != self.request_sha256 {
            return Err(io::Error::other(
                "request digest differs from the release declaration",
            ));
        }
        requested_item_count(&request)
    }

    fn check_observations(&self, campaign: &mut ProductCampaign, item_count: usize) {
        if campaign.row_id != self.row_id || campaign.request_sha256 != self.request_sha256 {
            campaign
                .failures
                .push("campaign identity or request digest does not match the declared row".into());
        }
        if campaign.requested_pairs < self.minimum_pairs {
            campaign
                .failures
                .push("campaign has fewer than the declared minimum pairs".into());
        }
        if let Some((first, rest)) = campaign.observations.split_first() {
            if first.host_os.trim().is_empty()
                || rest.iter().any(|observation| {
                    observation.host_os != first.host_os || observation.host_cpu != first.host_cpu
                })
            {
                campaign
                    .failures
                    .push("campaign observations disagree on host identity".into());
            }
        }
        let mut observed_sides = BTreeSet::new();
        for observation in &mut campaign.observations {
            let (arm, is_candidate) = match observation.side.as_str() {
                "baseline" => (&self.baseline, false),
                "candidate" => (&self.candidate, true),
                _ => {
                    campaign.failures.push("unexpected campaign arm".into());
                    continue;
                }
            };
            if observation.round >= campaign.requested_pairs
                || !observed_sides.insert((observation.round, is_candidate))
            {
                campaign
                    .failures
                    .push("duplicate or out-of-range campaign observation".into());
            }
            if observation.executable_sha256.as_deref() != Some(&arm.executable_sha256) {
                campaign.failures.push(format!(
                    "{} round {}: executable digest differs from the release declaration",
                    observation.side, observation.round
                ));
            }
            self.check_outcome(observation, arm, item_count, &mut campaign.failures);
        }
        if observed_sides.len() != campaign.requested_pairs.saturating_mul(2) {
            campaign
                .failures
                .push("one or more paired observations are missing".into());
        }
    }

    fn check_outcome(
        &self,
        observation: &mut ProductObservation,
        arm: &RequiredArm,
        item_count: usize,
        failures: &mut Vec<String>,
    ) {
        let outcome = parse_product_outcome(observation.stdout.as_bytes());
        let expected_class = Some(arm.execution_class);
        observation.outcome_present = outcome.is_some();
        let item_coverage = outcome
            .as_ref()
            .is_some_and(|outcome| has_requested_item_coverage(outcome, item_count));
        observation.complete_result =
            item_coverage && outcome.as_ref().is_some_and(has_complete_analysis_result);
        observation.semantic_outcome = outcome.as_ref().map(project_outcome);
        observation.expected_exit = observation.exit_code == Some(self.expected_exit_code);
        let mut fallback = false;
        observation.route_qualified = outcome.as_ref().is_some_and(|outcome| {
            let backends = item_backends(outcome);
            let published =
                product_route_evidence(outcome, &observation.stderr, &arm.backend, expected_class);
            fallback = backends.iter().any(|backend| backend != &arm.backend)
                || published
                    .iter()
                    .any(|item| arm.is_different_class(item.execution_class));
            !fallback
                && item_coverage
                && has_qualified_product_route(
                    outcome,
                    &backends,
                    &published,
                    &arm.backend,
                    expected_class,
                )
        });
        if !observation.route_qualified {
            let reason = if fallback {
                "required route fell back to a different executed route"
            } else if !observation.outcome_present {
                "required public outcome is missing"
            } else if !item_coverage {
                "public outcome does not cover all frozen request items"
            } else {
                "required route receipt is missing or incomplete"
            };
            failures.push(format!(
                "{} round {}: {reason}",
                observation.side, observation.round
            ));
        }
        if !observation.expected_exit
            || !(1..=Duration::MAX.as_nanos()).contains(&observation.wall_ns)
        {
            failures.push(format!(
                "{} round {}: unexpected exit or invalid wall time",
                observation.side, observation.round
            ));
        }
    }

    fn timing_failure(&self, candidate: u128, baseline: u128, noise: u32) -> Option<&'static str> {
        // Real process wall values fit in Duration, so multiplying by PPM or
        // any u32 ratio cannot overflow u128.
        if candidate > Duration::MAX.as_nanos() || baseline > Duration::MAX.as_nanos() {
            return Some("invalid paired wall distribution");
        }
        if self
            .maximum_candidate_to_baseline_ppm
            .is_some_and(|limit| candidate * PPM > baseline * u128::from(limit))
        {
            return Some("candidate median exceeds the declared timing threshold");
        }
        if candidate.saturating_sub(baseline) * PPM
            > baseline * u128::from(noise.max(REGRESSION_FLOOR_PPM))
        {
            return Some("candidate slowdown exceeds five percent and measured session noise");
        }
        if noise > self.maximum_noise_ppm {
            return Some("measured session noise exceeds the declared ceiling");
        }
        None
    }
}

fn is_sha256(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}
