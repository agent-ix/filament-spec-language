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
    ExactInterval, HybridCounterexampleKind, HybridReplayMeter, HybridReplayRefusal, HybridTrace,
};
use fsl_replay_base::proof_result::bound_dimension::BoundDimension;

mod claim;
mod flowpipe;
mod inductive;
mod machine;
mod reader;
mod wire;
mod witness;

pub(crate) use reader::{box_advance, box_hull, box_tube, box_within};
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
#[derive(Clone, Debug, Eq, PartialEq)]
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
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Acceptance {
    /// A proof's enclosure.
    Proof,
    /// A witness, with its decisive reading.
    Witness(Box<Decisive>),
}

/// The outcome of checking a certificate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CertificateOutcome {
    /// Every rule of the form passes.
    Accepted(Acceptance),
    /// The first failing rule.
    Rejected(Rejection),
}

/// A `bounded-solver` proof's `horizon`, `jumps` and `exhaustive`.
#[derive(Clone, Debug, Eq, PartialEq)]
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
    fn covers_horizon(&self, clock: HybridClock, horizon: &HybridHorizon) -> bool {
        if self.horizon < super::trace::zero() {
            return false;
        }
        match (clock, horizon) {
            (HybridClock::ModelTime, HybridHorizon::Seconds(required)) => {
                self.horizon >= *required && self.exhaustive.contains(&BoundDimension::Time)
            }
            (HybridClock::ModelSteps, HybridHorizon::Positions(required)) => {
                self.jumps >= *required
                    && (*required == 0 || self.exhaustive.contains(&BoundDimension::Jumps))
            }
            _ => false,
        }
    }
}

#[cfg(test)]
mod coverage_tests {
    use super::{BoundDimension, HybridClock, HybridHorizon, ProofCoverage};
    use filament_exact::{Integer, Rational};
    use ix_trace_rs::trace;
    use std::collections::BTreeSet;

    #[test]
    #[trace("FR-751-AC-10")]
    fn coverage_contract_requires_the_clock_dimension_and_exact_extent() {
        let exact = |n: i64| Rational::from_integer(Integer::from(n));
        let mut coverage = ProofCoverage {
            horizon: exact(2),
            jumps: 2,
            exhaustive: BTreeSet::from([BoundDimension::Time, BoundDimension::Jumps]),
        };
        for n in [1, 2, 3] {
            assert_eq!(
                coverage.covers_horizon(HybridClock::ModelTime, &HybridHorizon::Seconds(exact(n))),
                n <= 2
            );
            assert_eq!(
                coverage.covers_horizon(
                    HybridClock::ModelSteps,
                    &HybridHorizon::Positions(u64::try_from(n).unwrap()),
                ),
                n <= 2
            );
        }
        assert!(!coverage.covers_horizon(HybridClock::ModelTime, &HybridHorizon::Positions(1)));
        assert!(
            !coverage.covers_horizon(HybridClock::ModelSteps, &HybridHorizon::Seconds(exact(1)))
        );
        coverage.exhaustive.clear();
        assert!(!coverage.covers_horizon(HybridClock::ModelTime, &HybridHorizon::Seconds(exact(0))));
        assert!(!coverage.covers_horizon(HybridClock::ModelSteps, &HybridHorizon::Positions(1)));
        assert!(coverage.covers_horizon(HybridClock::ModelSteps, &HybridHorizon::Positions(0)));
        coverage.horizon = exact(-1);
        assert!(!coverage.covers_horizon(HybridClock::ModelSteps, &HybridHorizon::Positions(0)));
    }
}

/// A rule's failure: a rejection, or a fault of the checked model.
pub(super) enum Fail {
    Reject(Rule, String),
    Fault(HybridReplayRefusal),
}

pub(super) fn reject<T>(rule: Rule, at: impl Into<String>) -> Result<T, Fail> {
    Err(Fail::Reject(rule, at.into()))
}

/// A read's stop as the failure of the element at `pointer`.
pub(super) trait At<T> {
    fn at(self, pointer: &str) -> Result<T, Fail>;
}

impl<T> At<T> for Result<T, Stop> {
    fn at(self, pointer: &str) -> Result<T, Fail> {
        self.map_err(|stop| match stop {
            Stop::WorkLimit => Fail::Reject(Rule::WorkLimit, pointer.to_owned()),
            Stop::Fault(fault) => Fail::Fault(fault),
        })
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
/// Each evaluation of one expression over one box is charged to `meter`; a
/// check it stops is `Rejected { rule: work-limit }`.
///
/// # Errors
///
/// [`HybridReplayRefusal`] for a fault of the checked model: a claim whose
/// model the package lacks or a call whose function cannot be expanded.
pub fn check_certificate(
    graph: &SourceCheckedGraph,
    claim: &CheckedHybridClaim,
    certificate: &HybridCertificate,
    coverage: Option<&ProofCoverage>,
    trace: Option<&HybridTrace>,
    meter: &mut HybridReplayMeter,
) -> Result<CertificateOutcome, HybridReplayRefusal> {
    check_with(graph, claim, certificate, coverage, trace, meter, true)
}

/// Every rule of `flowpipe` except the containment half of rule `initial`
/// (the first box covering the initial states), for a provider that wants to
/// know whether a sub-box of the initial states still meets the claim's
/// violation. It settles nothing: a core settlement uses
/// [`check_certificate`] only.
///
/// # Errors
///
/// As [`check_certificate`].
#[doc(hidden)]
pub(crate) fn probe_flowpipe_claim(
    graph: &SourceCheckedGraph,
    claim: &CheckedHybridClaim,
    certificate: &HybridCertificate,
    coverage: &ProofCoverage,
    meter: &mut HybridReplayMeter,
) -> Result<ProbeOutcome, HybridReplayRefusal> {
    Ok(
        match check_with(
            graph,
            claim,
            certificate,
            Some(coverage),
            None,
            meter,
            false,
        )? {
            CertificateOutcome::Rejected(Rejection {
                rule: Rule::Claim, ..
            }) => ProbeOutcome::ClaimRejected,
            _ => ProbeOutcome::NotRejected,
        },
    )
}

/// What [`probe_flowpipe_claim`] found. It is never a proof: the initial
/// containment was not checked.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbeOutcome {
    /// The claim rule rejects the flowpipe.
    ClaimRejected,
    /// It does not (accepted by the checked rules, or another rule rejects).
    NotRejected,
}

fn check_with(
    graph: &SourceCheckedGraph,
    claim: &CheckedHybridClaim,
    certificate: &HybridCertificate,
    coverage: Option<&ProofCoverage>,
    trace: Option<&HybridTrace>,
    meter: &mut HybridReplayMeter,
    initial_containment: bool,
) -> Result<CertificateOutcome, HybridReplayRefusal> {
    let model: &CheckedHybridModel = graph
        .hybrid_models()
        .get(claim.model.get())
        .ok_or(HybridReplayRefusal::UnknownModel(claim.model))?;
    let mut machine = Machine::new(graph, meter);
    let mx = match machine.expand_model(model) {
        Ok(mx) => mx,
        Err(Stop::WorkLimit) => {
            return Ok(CertificateOutcome::Rejected(Rejection {
                rule: Rule::WorkLimit,
                at: "/certificate".to_owned(),
            }))
        }
        Err(Stop::Fault(fault)) => return Err(fault),
    };
    let result = match &certificate.body {
        wire::Body::Inductive(boxes) => {
            inductive::check(&mut machine, &mx, model, claim, boxes).map(|()| Acceptance::Proof)
        }
        wire::Body::Flowpipe(steps) => flowpipe::check(
            &mut machine,
            &mx,
            model,
            claim,
            steps,
            coverage,
            initial_containment,
        )
        .map(|()| Acceptance::Proof),
        wire::Body::Witness(dwells) => match trace {
            Some(trace) => witness::check(&mut machine, &mx, model, claim, dwells, trace)
                .map(|decisive| Acceptance::Witness(Box::new(decisive))),
            None => reject(Rule::WitnessStart, "/certificate/dwells/0/0"),
        },
    };
    match result {
        Ok(acceptance) => Ok(CertificateOutcome::Accepted(acceptance)),
        Err(Fail::Reject(rule, at)) => Ok(CertificateOutcome::Rejected(Rejection { rule, at })),
        Err(Fail::Fault(fault)) => Err(fault),
    }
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
pub(super) fn shaped(bx: &wire::WireBox, names: &[&str]) -> Option<machine::Bx> {
    if bx.0.len() != names.len() {
        return None;
    }
    names
        .iter()
        .map(|name| {
            let (_, interval) = bx.0.iter().find(|(key, _)| key == name)?;
            (interval.lower <= interval.upper).then(|| super::interval::Interval {
                lower: Some(interval.lower.clone()),
                upper: Some(interval.upper.clone()),
            })
        })
        .collect()
}
