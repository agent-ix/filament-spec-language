// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-450 (ADR-026 HY-2): a `HybridTrace` replayed against the claim's
//! checked hybrid model (FR-447), by FSpec FR-193 "Trace replay".
//!
//! [`static_replay`] checks every trace in exact rational interval
//! arithmetic within the trace's tolerance and settles no value.
//! [`exact_replay`] decides a point trace through modes with polynomial
//! flows exactly, with no floating-point step: each dwell's solution is a
//! vector of polynomials in time with exact rational coefficients, every atom
//! along a dwell a rational function of time whose sign FSL decides by exact
//! real root isolation, and the claim is read over the replayed behaviour by
//! FSpec FR-193 "Hybrid claims". A trace it reproduces is the item's one
//! refutation path (ADR-026 HY-2).
//!
//! Both read the checked package only: the claim's `CheckedHybridClaim`, its
//! `CheckedHybridModel` and the checked bodies of the functions its terms
//! call, by the indices the trace carries. Neither reads source.

pub(crate) mod certificate;
mod class;
pub(crate) use fsl_replay_base::hybrid_replay::counterexample;
#[cfg(test)]
pub(crate) mod deep;
mod eval;
mod exact;
mod expand;
mod flow;
mod interval;
#[cfg(test)]
use fsl_replay_base::hybrid_replay::locus;
use fsl_replay_base::hybrid_replay::poly;
mod poly2;
mod rat_func;
use fsl_replay_base::hybrid_replay::real;
use fsl_replay_base::hybrid_replay::record;
mod section;
mod signal;
#[cfg(test)]
#[path = "../../fsl-replay-base/src/hybrid_replay/stack.rs"]
pub(crate) mod stack;
mod static_replay;
pub(crate) use fsl_replay_base::hybrid_replay::trace;
use fsl_replay_base::hybrid_replay::vocabulary;

#[cfg(test)]
mod tests;

use filament_checked::model::function::CheckedFunctions;
use filament_exact::{Cancel, CancelCause, LimitKind};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{CheckedHybridClaim, CheckedHybridModel, HybridModelIndex};

pub(crate) use certificate::{box_advance, box_tube};
pub use certificate::{
    check_certificate, check_certificate_for, read_certificate, Acceptance, CertificateOutcome,
    CertificateRefusal, Decisive, Expect, Fired, HybridBox, HybridCertificate,
    HybridCertificateBody, HybridCertificateBox, HybridCertificateStep, InitialHull, ModelReader,
    ProbeOutcome, ProofCoverage, ReadStop, RefusalCode, Rejection, Rule as HybridCertificateRule,
};
pub use class::polynomial_class_gap;
pub use counterexample::{
    ExpressionLocus, ExpressionSite, HybridCounterexample, HybridCounterexampleKind, TermLocus,
    UndefinedCause, UndefinedInstant, UndefinedPackage,
};
pub use expand::ExpansionGap;
pub use fsl_foundation::diagnostic::JsonPointer;
pub use interval::{Interval, Tri};
pub use real::{ExactReal, Root};
pub use record::{ExactCheck, ExactRecord, ReplayRecord, StaticCheck, StaticReplay};
pub use trace::{
    admit, ExactInterval, HybridTrace, HybridWireRefusal, TraceBefore, TraceFault, TraceJump,
    TraceRefusal, TraceState,
};
pub use vocabulary::UnsupportedConstruct;

/// The outcome of exact replay (FR-450 "Outputs").
#[derive(Clone, Debug, PartialEq)]
pub enum ExactReplay {
    /// Not a point trace, a mode the trace dwells in without a polynomial
    /// flow, or an expression the replay evaluates that calls a recursive
    /// function.
    NotExact,
    /// The trace reproduces a violation.
    Reproduced(Box<HybridCounterexample>),
    /// The first exact check, in trace order, that fails.
    NotReproduced {
        /// The RFC 6901 pointer of the member the check reads; the empty
        /// pointer, the whole trace, for check 5.
        at: JsonPointer,
        /// Which check.
        check: ExactCheck,
    },
}

/// A claim form exact replay does not decide.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ExactGap {
    /// A recursive call reached exact evaluation.
    #[error("a recursive call reached exact evaluation")]
    RecursiveCall,
    /// A Boolean where a number is read, or a number where a Boolean is.
    #[error("a term of the wrong kind reached exact evaluation")]
    IllKindedTerm,
}

/// Why a reader cannot replay a trace.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum HybridReplayRefusal {
    /// The original caller stopped checking.
    #[error("hybrid replay cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// The real request output owner refused retaining the original certificate rejection.
    #[error("hybrid certificate rejection retention refused: {failure:?}")]
    CertificateRetention {
        /// The original rejected certificate rule and pointer, moved without reconstruction.
        rejection: Rejection,
        /// The original request's work or materialization denial.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// The trace breaks FSpec FR-193 "Hybrid trace":
    /// `invalid_result`/`invalid-value` at its member.
    #[error(transparent)]
    Trace(#[from] TraceRefusal),
    /// The claim names no model of the package.
    #[error("the claim names no hybrid model of the package: {0:?}")]
    UnknownModel(HybridModelIndex),
    /// A called function's checked body cannot be expanded.
    #[error(transparent)]
    Expansion(#[from] ExpansionGap),
    /// Exact replay does not decide this claim form.
    #[error(transparent)]
    Exact(#[from] ExactGap),
    /// The caller's accounting work limit denied the next replay step.
    #[error("hybrid replay exhausted the caller's accounting counter {counter:?}")]
    ResourceExhausted {
        /// The accounting counter whose bound was reached.
        counter: LimitKind,
    },
}

/// Caller-supplied work budget shared by static and exact hybrid replay.
/// One admitted step consumes one `accounting.work_units` unit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridReplayMeter {
    /// The caller's configured accounting bound.
    pub work_units: u64,
    /// Successfully charged work units.
    pub consumed: u64,
    cancel: Option<Cancel>,
}

impl HybridReplayMeter {
    /// Create a replay meter from the caller's `accounting.work_units` bound.
    pub const fn new(work_units: u64) -> Self {
        Self {
            work_units,
            consumed: 0,
            cancel: None,
        }
    }

    /// Observe the original cancellation handle at every replay charge.
    pub fn with_cancel(mut self, cancel: &Cancel) -> Self {
        self.cancel = Some(cancel.clone());
        self
    }

    fn check_cancel(&self) -> Result<(), HybridReplayRefusal> {
        if let Some(cancel) = &self.cancel {
            if cancel.poll() {
                return Err(HybridReplayRefusal::Cancelled(
                    cancel
                        .cause()
                        .expect("poll records the original cancellation"),
                ));
            }
        }
        Ok(())
    }

    /// The words of operand a step works on that one work unit pays for.
    const WORDS_PER_UNIT: u64 = 200;

    /// The number of admitted work units.
    pub const fn consumed(&self) -> u64 {
        self.consumed
    }

    fn charge(&mut self) -> Result<(), HybridReplayRefusal> {
        self.charge_by(1)
    }

    /// Charge one step that works on `weight` words of operand (the square
    /// of the words of each coefficient, summed), before it is taken: a
    /// unit per [`Self::WORDS_PER_UNIT`] words, at least one.
    fn charge_by(&mut self, weight: u64) -> Result<(), HybridReplayRefusal> {
        self.check_cancel()?;
        let units = weight.div_ceil(Self::WORDS_PER_UNIT).max(1);
        match self.consumed.checked_add(units) {
            Some(next) if next <= self.work_units => {
                self.consumed = next;
                Ok(())
            }
            _ => Err(HybridReplayRefusal::ResourceExhausted {
                counter: LimitKind::WorkUnits,
            }),
        }
    }
}

/// The checked hybrid claim and its owning model, with the original function
/// bodies for callable source selections or a package admission that walked a
/// complete call-free selection.
#[derive(Clone, Copy, Debug)]
pub struct HybridInput<'a> {
    model: &'a CheckedHybridModel,
    claim: &'a CheckedHybridClaim,
    origin: HybridOrigin<'a>,
}

#[derive(Clone, Copy, Debug)]
enum HybridOrigin<'a> {
    Source(&'a SourceCheckedGraph),
    Package(&'a fsl_package_read::SelectedHybrid),
}

impl<'a> HybridInput<'a> {
    /// Follow the checked source claim's model index and retain its function access.
    ///
    /// # Errors
    ///
    /// The claim names no model of this graph.
    pub fn source(
        graph: &'a SourceCheckedGraph,
        claim: &'a CheckedHybridClaim,
    ) -> Result<Self, HybridReplayRefusal> {
        Ok(Self {
            model: model_of(graph, claim)?,
            claim,
            origin: HybridOrigin::Source(graph),
        })
    }

    /// Borrow a strictly admitted, checked call-free package selection.
    pub fn package(selected: &'a fsl_package_read::source_read::SelectedHybrid) -> Self {
        Self {
            model: &selected.model().model,
            claim: selected.claim(),
            origin: HybridOrigin::Package(selected),
        }
    }

    /// The model the selected claim ranges over.
    pub fn model(self) -> &'a CheckedHybridModel {
        self.model
    }

    /// The selected claim.
    pub fn claim(self) -> &'a CheckedHybridClaim {
        self.claim
    }

    /// The checked function bodies for source selections. A complete call-free
    /// package selection requires no function access.
    pub fn functions(self) -> Option<&'a CheckedFunctions> {
        self.source_graph().map(|graph| graph.checked().functions())
    }

    /// Source provenance for retained source-specific diagnostic callers.
    pub fn source_graph(self) -> Option<&'a SourceCheckedGraph> {
        match self.origin {
            HybridOrigin::Source(graph) => Some(graph),
            HybridOrigin::Package(_) => None,
        }
    }

    /// Location authority for a package selection.
    pub(crate) fn package_selection(self) -> Option<&'a fsl_package_read::SelectedHybrid> {
        match self.origin {
            HybridOrigin::Source(_) => None,
            HybridOrigin::Package(selected) => Some(selected),
        }
    }
}

fn model_of<'g>(
    graph: &'g SourceCheckedGraph,
    claim: &CheckedHybridClaim,
) -> Result<&'g CheckedHybridModel, HybridReplayRefusal> {
    graph
        .hybrid_models()
        .get(claim.model.get())
        .ok_or(HybridReplayRefusal::UnknownModel(claim.model))
}

/// FR-450 "Static replay": `trace` against `claim`'s model in `graph`, after
/// the FSpec FR-193 "Hybrid trace" refusals ([`admit`]).
pub fn static_replay(
    graph: &SourceCheckedGraph,
    claim: &CheckedHybridClaim,
    trace: &HybridTrace,
    meter: &mut HybridReplayMeter,
) -> Result<StaticReplay, HybridReplayRefusal> {
    static_replay_for(HybridInput::source(graph, claim)?, trace, meter)
}

/// Static interval replay over a selected hybrid input.
pub fn static_replay_for(
    input: HybridInput<'_>,
    trace: &HybridTrace,
    meter: &mut HybridReplayMeter,
) -> Result<StaticReplay, HybridReplayRefusal> {
    meter.check_cancel()?;
    let model = input.model();
    admit(model, trace)?;
    let mut expander = expand::Expander::with_functions(input.functions());
    static_replay::replay(model, &mut expander, trace, meter)
}

/// FR-450 "Exact replay": `trace` against `claim` and its model in `graph`,
/// after the FSpec FR-193 "Hybrid trace" refusals ([`admit`]).
pub fn exact_replay(
    graph: &SourceCheckedGraph,
    claim: &CheckedHybridClaim,
    trace: &HybridTrace,
    meter: &mut HybridReplayMeter,
) -> Result<ExactReplay, HybridReplayRefusal> {
    exact_replay_for(HybridInput::source(graph, claim)?, trace, meter)
}

/// Exact replay over a selected hybrid input.
pub fn exact_replay_for(
    input: HybridInput<'_>,
    trace: &HybridTrace,
    meter: &mut HybridReplayMeter,
) -> Result<ExactReplay, HybridReplayRefusal> {
    meter.check_cancel()?;
    let model = input.model();
    admit(model, trace)?;
    let mut expander = expand::Expander::with_functions(input.functions());
    match exact::replay(model, input.claim(), &mut expander, trace, meter) {
        // FR-750 "Replay refusals": a recursive call is not a refusal. Exact
        // replay returns `NotExact` for it, as for a trace that is not a
        // point trace or that dwells in a mode without a polynomial flow.
        Err(HybridReplayRefusal::Exact(ExactGap::RecursiveCall)) => Ok(ExactReplay::NotExact),
        other => other,
    }
}
