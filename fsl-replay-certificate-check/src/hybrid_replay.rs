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
use filament_exact::{LimitKind, Needed, Stop};
use fsl_foundation::exec::Exec;
use fsl_foundation::setting::Setting;
use fsl_foundation::stop_record::{NotAStop, StopRecord};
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
    /// A cancel, deadline, storage or visit-count stop. It establishes nothing
    /// about the trace or certificate being replayed.
    #[error("hybrid replay stopped: {0:?}")]
    Stopped(Box<StopRecord>),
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
}

/// The hybrid stage's own discrete visit count (FR-751): checked boxes,
/// constraints, witness evaluations and replay steps, each counted once. The
/// count lives in the route's [`Exec`] under the stage's setting; this value
/// only pairs the context with that bound. It prices no work and never weighs
/// an operand: operand sizes are bounded by the value limits of the context.
#[derive(Clone, Copy, Debug)]
pub struct HybridVisits<'e, 'b> {
    exec: &'e Exec<'b>,
    bound: u64,
}

impl<'e, 'b> HybridVisits<'e, 'b> {
    /// The setting a visit stop names.
    pub const SETTING: &'static str = Setting::HybridMaxSolverSteps.name();

    /// Count this stage's visits in `exec` against `bound`.
    pub const fn new(exec: &'e Exec<'b>, bound: u64) -> Self {
        Self { exec, bound }
    }

    /// The route's execution context.
    pub const fn exec(&self) -> &'e Exec<'b> {
        self.exec
    }

    /// Poll cancellation through the context; a stop is `stopped` and
    /// establishes nothing.
    fn poll(&self) -> Result<(), HybridReplayRefusal> {
        self.exec.poll().map_err(HybridReplayRefusal::Stopped)
    }

    /// Take one visit of this stage, polling cancellation first.
    fn visit(&self) -> Result<(), HybridReplayRefusal> {
        self.poll()?;
        self.exec
            .visit(Self::SETTING, self.bound)
            .map_err(HybridReplayRefusal::Stopped)
    }

    /// Take one visit for a step whose operands or result reach `bits` bits
    /// in their largest integer part. Exact replay grows coefficients without
    /// a fixed cap, so each step is admitted against the route's integer-bit
    /// value limit before it allocates.
    fn grow(&self, bits: u64) -> Result<(), HybridReplayRefusal> {
        let bound = self.exec.bounds().limits().integer_bits;
        if bits > bound {
            let stop = Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound,
                needed: Needed::Exact(bits),
            };
            let record = self
                .exec
                .stop_record(stop)
                .unwrap_or_else(|NotAStop(_)| unreachable!("a value limit is a stop"));
            return Err(HybridReplayRefusal::Stopped(record));
        }
        self.visit()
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
    visits: &HybridVisits<'_, '_>,
) -> Result<StaticReplay, HybridReplayRefusal> {
    static_replay_for(HybridInput::source(graph, claim)?, trace, visits)
}

/// Static interval replay over a selected hybrid input.
pub fn static_replay_for(
    input: HybridInput<'_>,
    trace: &HybridTrace,
    visits: &HybridVisits<'_, '_>,
) -> Result<StaticReplay, HybridReplayRefusal> {
    visits.poll()?;
    let model = input.model();
    admit(model, trace)?;
    let mut expander = expand::Expander::with_functions(input.functions());
    static_replay::replay(model, &mut expander, trace, visits)
}

/// FR-450 "Exact replay": `trace` against `claim` and its model in `graph`,
/// after the FSpec FR-193 "Hybrid trace" refusals ([`admit`]).
pub fn exact_replay(
    graph: &SourceCheckedGraph,
    claim: &CheckedHybridClaim,
    trace: &HybridTrace,
    visits: &HybridVisits<'_, '_>,
) -> Result<ExactReplay, HybridReplayRefusal> {
    exact_replay_for(HybridInput::source(graph, claim)?, trace, visits)
}

/// Exact replay over a selected hybrid input.
pub fn exact_replay_for(
    input: HybridInput<'_>,
    trace: &HybridTrace,
    visits: &HybridVisits<'_, '_>,
) -> Result<ExactReplay, HybridReplayRefusal> {
    visits.poll()?;
    let model = input.model();
    admit(model, trace)?;
    let mut expander = expand::Expander::with_functions(input.functions());
    match exact::replay(model, input.claim(), &mut expander, trace, visits) {
        // FR-750 "Replay refusals": a recursive call is not a refusal. Exact
        // replay returns `NotExact` for it, as for a trace that is not a
        // point trace or that dwells in a mode without a polynomial flow.
        Err(HybridReplayRefusal::Exact(ExactGap::RecursiveCall)) => Ok(ExactReplay::NotExact),
        other => other,
    }
}
