// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-751: the core's check of a hybrid provider's certificate by FSpec
//! FR-652's rule tables, in exact rational interval arithmetic. The reader
//! ([`read_certificate`]) turns the member into a [`HybridCertificate`] or a
//! [`CertificateRefusal`]; [`check_certificate`] applies the rules of the
//! certificate's form rule by rule in table order, each over every element
//! it applies to, and reports the first failing rule and the pointer of the
//! box or step it failed at.

use std::collections::BTreeSet;

use filament_exact::Rational;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{CheckedHybridClaim, CheckedHybridModel, HybridClock, HybridHorizon};
use ix_trace_rs::implements;

use super::{
    ExactInterval, HybridCheck, HybridCheckBounds, HybridCounterexampleKind, HybridReplayRefusal,
    HybridTrace,
};
use fsl_replay_base::proof_result::bound_dimension::BoundDimension;

mod claim;
mod flowpipe;
mod inductive;
mod machine;
mod reader;
mod wire;
mod witness;

pub(crate) use reader::{box_advance, box_tube};
pub use reader::{Fired, HybridBox, InitialHull, ModelReader, ReadStop};
pub use wire::{read_certificate, CertificateRefusal, Expect, HybridCertificate, RefusalCode};
pub use wire::{
    Body as HybridCertificateBody, WireBox as HybridCertificateBox,
    WireStep as HybridCertificateStep,
};

pub use fsl_replay_base::proof_result::certificate_rule::Rule;
use machine::{Machine, Stop};

/// The first failing rule and the pointer it failed at, rooted at
/// `/certificate`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Rejection {
    /// The rule.
    pub rule: Rule,
    /// The RFC 6901 pointer.
    pub at: String,
}

/// The decisive reading of an accepted witness (FSpec FR-652 "Readings and
/// the decisive box").
#[derive(Debug, Eq, PartialEq)]
pub struct Decisive {
    /// The trace state (dwell) whose position the reading is at.
    pub position: usize,
    /// The reading's instants: a point for a `box` reading, the step's
    /// `time` for an a-priori box reading.
    pub time: ExactInterval,
    /// The box the reading reads.
    pub enclosure: Vec<ExactInterval>,
    /// What the reading shows.
    pub kind: HybridCounterexampleKind,
}

/// What an accepted certificate establishes.
#[derive(Debug, Eq, PartialEq)]
pub enum Acceptance {
    /// A proof's enclosure.
    Proof,
    /// A witness, with its decisive reading.
    Witness(Box<Decisive>),
}

/// The outcome of checking a certificate.
#[derive(Debug, Eq, PartialEq)]
pub enum CertificateOutcome {
    /// Every rule of the form passes.
    Accepted(Acceptance),
    /// The first failing rule.
    Rejected(Rejection),
}

/// A `bounded-solver` proof's `horizon`, `jumps` and `exhaustive`.
#[derive(Debug, Eq, PartialEq)]
pub struct ProofCoverage {
    /// The covered duration in seconds.
    pub horizon: Rational,
    /// The covered jump count.
    pub jumps: u64,
    /// The dimensions established complete.
    pub exhaustive: BTreeSet<BoundDimension>,
}

impl ProofCoverage {
    /// Independently require coverage of every state the claim can read.
    #[implements("FR-751-AC-10")]
    fn covers_horizon(
        &self,
        clock: HybridClock,
        horizon: &HybridHorizon,
        meter: &HybridCheck<'_>,
    ) -> Result<bool, HybridReplayRefusal> {
        if self.horizon.numerator().is_negative() {
            return Ok(false);
        }
        Ok(match (clock, horizon) {
            (HybridClock::ModelTime, HybridHorizon::Seconds(required)) => {
                meter.compare(&self.horizon, required)? != std::cmp::Ordering::Less
                    && self.exhaustive.contains(&BoundDimension::Time)
            }
            (HybridClock::ModelSteps, HybridHorizon::Positions(required)) => {
                self.jumps >= *required
                    && (*required == 0 || self.exhaustive.contains(&BoundDimension::Jumps))
            }
            _ => false,
        })
    }
}

#[cfg(test)]
mod coverage_tests {
    use super::{BoundDimension, HybridClock, HybridHorizon, ProofCoverage};
    use crate::hybrid_replay::q;
    use crate::hybrid_replay::{HybridCheck, HybridReplayBounds};
    use ix_trace_rs::trace;
    use std::collections::BTreeSet;

    #[test]
    #[trace("FR-751-AC-10")]
    fn coverage_contract_requires_the_clock_dimension_and_exact_extent() {
        let exact = q;
        let bounds = HybridReplayBounds::unlimited();
        let meter = HybridCheck::replay(&bounds);
        let mut coverage = ProofCoverage {
            horizon: exact(2),
            jumps: 2,
            exhaustive: BTreeSet::from([BoundDimension::Time, BoundDimension::Jumps]),
        };
        for n in [1, 2, 3] {
            assert_eq!(
                coverage
                    .covers_horizon(
                        HybridClock::ModelTime,
                        &HybridHorizon::Seconds(exact(n)),
                        &meter
                    )
                    .unwrap(),
                n <= 2
            );
            assert_eq!(
                coverage
                    .covers_horizon(
                        HybridClock::ModelSteps,
                        &HybridHorizon::Positions(u64::try_from(n).unwrap()),
                        &meter,
                    )
                    .unwrap(),
                n <= 2
            );
        }
        assert!(!coverage
            .covers_horizon(HybridClock::ModelTime, &HybridHorizon::Positions(1), &meter)
            .unwrap());
        assert!(!coverage
            .covers_horizon(
                HybridClock::ModelSteps,
                &HybridHorizon::Seconds(exact(1)),
                &meter
            )
            .unwrap());
        coverage.exhaustive.clear();
        assert!(!coverage
            .covers_horizon(
                HybridClock::ModelTime,
                &HybridHorizon::Seconds(exact(0)),
                &meter
            )
            .unwrap());
        assert!(!coverage
            .covers_horizon(
                HybridClock::ModelSteps,
                &HybridHorizon::Positions(1),
                &meter
            )
            .unwrap());
        assert!(coverage
            .covers_horizon(
                HybridClock::ModelSteps,
                &HybridHorizon::Positions(0),
                &meter
            )
            .unwrap());
        coverage.horizon = exact(-1);
        assert!(!coverage
            .covers_horizon(
                HybridClock::ModelSteps,
                &HybridHorizon::Positions(0),
                &meter
            )
            .unwrap());
    }
}

/// A rule's failure: a rejection, or a fault of the checked model.
pub(super) enum Fail {
    Reject(Rule, String),
    Fault(HybridReplayRefusal),
}

impl From<HybridReplayRefusal> for Fail {
    fn from(fault: HybridReplayRefusal) -> Self {
        Self::Fault(fault)
    }
}

pub(super) fn reject<T>(rule: Rule, at: impl Into<String>) -> Result<T, Fail> {
    Err(Fail::Reject(rule, at.into()))
}

/// A read's stop as the failure of the element at `pointer`.
pub(super) trait At<T> {
    fn at(self, pointer: &str) -> Result<T, Fail>;
}

impl<T> At<T> for Result<T, Stop> {
    fn at(self, _pointer: &str) -> Result<T, Fail> {
        self.map_err(|Stop::Fault(fault)| Fail::Fault(fault))
    }
}

/// The pointer of `/certificate/<kind>/<k>`.
pub(super) fn step_pointer(k: usize) -> String {
    format!("/certificate/steps/{k}")
}

/// Check `certificate` against the claim's model (FR-751).
///
/// `coverage` is the `bounded-solver` proof's `horizon`, `jumps` and
/// `exhaustive` for a flowpipe; `trace` is the trace a witness accompanies.
/// Boxes, constraints and witness evaluations are counted under the limits of
/// `bounds`, and a coefficient over `hybrid.max_coefficient_bits` stops the
/// check. A stop, a deadline or a cancellation is never `Accepted` and never a
/// rejection. A semantic refusal of arithmetic on the certificate's content
/// (a zero divisor) rejects the certificate as invalid.
///
/// # Errors
///
/// [`HybridReplayRefusal`] for a fault of the checked model: a claim whose
/// model the package lacks or a call whose function cannot be expanded, or
/// [`HybridReplayRefusal::Stopped`] when a bound, the deadline or a
/// cancellation stopped the check.
pub fn check_certificate(
    graph: &SourceCheckedGraph,
    claim: &CheckedHybridClaim,
    certificate: &HybridCertificate,
    coverage: Option<&ProofCoverage>,
    trace: Option<&HybridTrace>,
    bounds: &HybridCheckBounds,
) -> Result<CertificateOutcome, HybridReplayRefusal> {
    check_certificate_for(
        super::HybridInput::source(graph, claim)?,
        certificate,
        coverage,
        trace,
        bounds,
    )
}

/// An interval claim probe's result without initial containment. It is never
/// a proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbeOutcome {
    /// The claim rule rejects the flowpipe.
    ClaimRejected,
    /// It does not (accepted by the checked rules, or another rule rejects).
    NotRejected,
}

/// Check a submitted certificate over the originally selected hybrid input.
/// The check owns its expansion, evaluation, counts and initial containment.
/// Boxes, constraints and witness evaluations count under the limits of
/// `bounds`, and a coefficient over `hybrid.max_coefficient_bits` stops the
/// check. A stop, deadline or cancellation is never `Accepted` and never a
/// rejection.
#[implements("FR-751-AC-1", "FR-751-AC-8")]
pub fn check_certificate_for(
    input: super::HybridInput<'_>,
    certificate: &HybridCertificate,
    coverage: Option<&ProofCoverage>,
    trace: Option<&HybridTrace>,
    bounds: &HybridCheckBounds,
) -> Result<CertificateOutcome, HybridReplayRefusal> {
    let meter = &HybridCheck::certificate(bounds);
    meter.poll()?;
    admit_coefficients(meter, &certificate.body)?;
    let model = input.model();
    let claim = input.claim();
    let mut machine = Machine::with_functions(input.functions(), meter);
    let mx = match machine.expand_model(model) {
        Ok(mx) => mx,
        Err(Stop::Fault(fault)) => return Err(fault),
    };
    let result = match &certificate.body {
        wire::Body::Inductive(boxes) => {
            inductive::check(&mut machine, &mx, model, claim, boxes).map(|()| Acceptance::Proof)
        }
        wire::Body::Flowpipe(steps) => {
            flowpipe::check(&mut machine, &mx, model, claim, steps, coverage, true)
                .map(|()| Acceptance::Proof)
        }
        wire::Body::Witness(dwells) => match trace {
            Some(trace) => witness::check(&mut machine, &mx, model, claim, dwells, trace)
                .map(|decisive| Acceptance::Witness(Box::new(decisive))),
            None => reject(Rule::WitnessStart, "/certificate/dwells/0/0"),
        },
    };
    match result {
        Ok(acceptance) => Ok(CertificateOutcome::Accepted(acceptance)),
        Err(Fail::Reject(rule, at)) => Ok(CertificateOutcome::Rejected(Rejection { rule, at })),
        // A semantic refusal of arithmetic on the certificate's own content
        // (a zero divisor) makes the certificate invalid; a stop of any
        // kind decides nothing and stays an incomplete check.
        Err(Fail::Fault(HybridReplayRefusal::Arithmetic(_))) => {
            Ok(CertificateOutcome::Rejected(Rejection {
                rule: Rule::BoxShape,
                at: wire::ROOT.to_owned(),
            }))
        }
        Err(Fail::Fault(fault)) => Err(fault),
    }
}

/// Admit every exact rational the certificate states against
/// `hybrid.max_coefficient_bits` before any rule reads it.
fn admit_coefficients(
    meter: &HybridCheck<'_>,
    body: &wire::Body,
) -> Result<(), HybridReplayRefusal> {
    let steps: Vec<&wire::WireStep> = match body {
        wire::Body::Inductive(boxes) => {
            for bx in boxes {
                admit_box(meter, bx)?;
            }
            return Ok(());
        }
        wire::Body::Flowpipe(steps) => steps.iter().collect(),
        wire::Body::Witness(dwells) => dwells.iter().flatten().collect(),
    };
    for step in steps {
        meter.admit_coefficient(&step.step)?;
        admit_interval(meter, &step.time)?;
        admit_box(meter, &step.bx)?;
        admit_box(meter, &step.apriori)?;
    }
    Ok(())
}

fn admit_box(meter: &HybridCheck<'_>, bx: &wire::WireBox) -> Result<(), HybridReplayRefusal> {
    for (_, interval) in &bx.0 {
        admit_interval(meter, interval)?;
    }
    Ok(())
}

fn admit_interval(
    meter: &HybridCheck<'_>,
    interval: &ExactInterval,
) -> Result<(), HybridReplayRefusal> {
    meter.admit_coefficient(&interval.lower)?;
    meter.admit_coefficient(&interval.upper)
}

/// The variable names of `model`, in declaration order.
pub(super) fn names(model: &CheckedHybridModel) -> Vec<&str> {
    model
        .variables
        .iter()
        .map(|variable| variable.name.as_str())
        .collect()
}

/// A wire box as a typed box when its keys are exactly `names` and every
/// interval has `lower <= upper` (rule `box-shape`).
pub(super) fn shaped(
    bx: &wire::WireBox,
    names: &[&str],
    meter: &HybridCheck<'_>,
) -> Result<Option<machine::Bx>, HybridReplayRefusal> {
    if bx.0.len() != names.len() {
        return Ok(None);
    }
    let mut shaped = Vec::new();
    meter.growth(&mut shaped, names.len())?;
    for name in names {
        let Some((_, interval)) = bx.0.iter().find(|(key, _)| key == name) else {
            return Ok(None);
        };
        if meter.compare(&interval.lower, &interval.upper)? == std::cmp::Ordering::Greater {
            return Ok(None);
        }
        shaped.push(super::interval::Interval {
            lower: Some(meter.copy(&interval.lower)?),
            upper: Some(meter.copy(&interval.upper)?),
        });
    }
    Ok(Some(shaped))
}
