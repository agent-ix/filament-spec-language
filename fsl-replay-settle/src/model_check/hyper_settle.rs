// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-182 (ADR-023 HV-1 to HV-8): the one settlement map from an EN-1 run's
//! [`HyperOutcome`] over an HP-2, HP-3 or HP-6 item to its terminal record.
//!
//! With independent checking selected, a `Violated` outcome settles `refuted`
//! after the settlement invokes
//! [`replay_hyper_trace_tuple`](fsl_replay_certificate_check::model_check::hyper_replay::replay_hyper_trace_tuple)
//! against the original checked request. A refused
//! replay settles `inconclusive` by `ReplayRefused`, or `failed` for a
//! fault, and carries no counterexample. Every other row is built by FR-127's
//! own row builders, so the two maps settle each shared row alike. Ordinary
//! native settlement retains the same concrete finding without replay.
//!
//! [`settle_hyper_smt`] settles each EN-2/EN-3 [`HyperSmtOutcome`], replaying
//! counterexamples and checking a supplied FR-183 match witness itself.
//!
//! A `Holds` or `HoldsReduced` outcome settles `proved` only after FR-163's product-closure
//! certificate checker accepts every binding's certificate using the original
//! checked request, independently of the engine's search.

use crate::model_check::settle::{
    row_failed, row_incomplete, row_inconclusive, row_proof, row_refused, row_refuted,
    row_stopped_run, row_unsupported, Execution, ResultLabel, Row, Truth, EXPLICIT_STATE,
    K_INDUCTION,
};
use filament_checked::model::hyper::HyperForm;
use fsl_eval::context::EvalContext;
use fsl_eval::smt::{Measure, Refusal as SmtRefusal, SmtEncodingRefusal};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::bounds::{BoundExceeded, ReplayLimits};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::hyper_counterexample::{HyperCounterexample, MatchWitness};
use fsl_replay_base::model_check::hyper_outcome::{BoundCovers, HyperOutcome, HyperReductionCause};
use fsl_replay_base::model_check::hyper_smt_outcome::{
    HyperSmtOutcome, HyperSmtResult, ProductMember,
};
use fsl_replay_base::model_check::outcome::UndecidedCauseExt as _;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::witness::FamilyPayload;
use fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError;
use fsl_replay_certificate_check::model_check::hyper_replay::{
    check_match_witness, replay_hyper_trace_tuple, HyperReplayRequest, MatchWitnessCheck,
};
use fsl_replay_certificate_check::model_check::replay::{
    ModelTraceObservation, ModelTraceSettlement,
};
use fsl_replay_engine::execute::ReplayRefusal;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, ProofBasis, SettlementBasis, SharedCertificateLocus,
    TerminalValue, UnavailabilityCause,
};
use fsl_replay_base::result::terminal_data::IncompleteCause;

/// Whether a limit's value came from the request or from its published
/// default (FR-184, FR-182).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LimitOrigin {
    /// The request set the limit.
    Requested,
    /// The request set none and the published default applied.
    PublishedDefault,
}

/// One limit of the run with the value it used.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UsedLimit {
    /// The limit.
    pub limit: ModelCheckLimit,
    /// Its value in the run.
    pub value: u64,
    /// Where the value came from.
    pub origin: LimitOrigin,
}

/// One hyper item's terminal record (FR-182 Outputs).
///
/// ```compile_fail,E0616
/// use fsl_replay_settle::model_check::hyper_settle::HyperRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn relabel(mut record: HyperRecord) { record.value = TerminalValue::Refuted; }
/// ```
///
/// ```compile_fail,E0616
/// use fsl_replay_settle::model_check::hyper_settle::HyperRecord;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn replace_evidence(mut record: HyperRecord) { record.counterexample = None; }
/// ```
///
/// ```
/// use fsl_replay_settle::model_check::hyper_settle::HyperRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn observe(record: &HyperRecord) -> &TerminalValue { record.value() }
/// ```
#[derive(Debug)]
#[implements("FR-289-AC-3")]
pub struct HyperRecord {
    /// The product certificates accepted for a certified proof.
    pub(crate) certificates: Vec<fsl_replay_base::model_check::outcome::ProductClosureCertificate>,
    /// Explicit-state exploration counts, absent for a solver settlement.
    pub(crate) exploration: Option<fsl_replay_base::model_check::outcome::RunStats>,
    /// The terminal value.
    pub(crate) value: TerminalValue,
    /// Its FSpec FR-360 result label.
    pub(crate) label: ResultLabel,
    /// Its FSpec FR-243 basis.
    pub(crate) basis: SettlementBasis,
    /// The execution status.
    pub(crate) execution: Execution,
    /// The truth.
    pub(crate) truth: Truth,
    /// The settlement method: [`EXPLICIT_STATE`] for an EN-1 run,
    /// [`K_INDUCTION`] for an EN-3 induction run.
    pub(crate) method: &'static str,
    /// The search horizon a V-5 record states.
    pub(crate) depth: Option<u64>,
    /// What a V-5 record's horizon covers.
    pub(crate) covers: Option<BoundCovers>,
    /// Each limit of the run, FR-126's and FR-184's, with the value it used.
    pub(crate) limits: [UsedLimit; 5],
    /// The limit the run reached, when one stopped it.
    /// The count a counted budget reached (FR-184): one past its value.
    pub(crate) count: Option<u64>,
    /// The concrete finding a `refuted` record carries. Its basis records
    /// whether replay independently reproduced it.
    pub(crate) counterexample: Option<HyperCounterexample>,
}

impl HyperRecord {
    /// The certificates accepted for this result.
    pub fn certificates(
        &self,
    ) -> &[fsl_replay_base::model_check::outcome::ProductClosureCertificate] {
        &self.certificates
    }
    /// The original exploration counts.
    pub fn exploration(&self) -> Option<fsl_replay_base::model_check::outcome::RunStats> {
        self.exploration
    }
    /// The unchanged native terminal value.
    #[implements("FR-289-AC-3")]
    pub fn value(&self) -> &TerminalValue {
        &self.value
    }
    /// Its result label.
    pub fn label(&self) -> ResultLabel {
        self.label
    }
    /// Its settlement basis.
    pub fn basis(&self) -> SettlementBasis {
        self.basis
    }
    /// Its execution status.
    pub fn execution(&self) -> Execution {
        self.execution
    }
    /// Its truth status.
    pub fn truth(&self) -> Truth {
        self.truth
    }
    /// The method actually used.
    pub fn method(&self) -> &'static str {
        self.method
    }
    /// The original search horizon.
    pub fn depth(&self) -> Option<u64> {
        self.depth
    }
    /// What that horizon covers.
    pub fn covers(&self) -> Option<BoundCovers> {
        self.covers
    }
    /// The original run limits.
    pub fn limits(&self) -> &[UsedLimit; 5] {
        &self.limits
    }
    /// The original reached limit.
    pub fn stop(&self) -> Option<&StopRecord> {
        match &self.value {
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) => Some(stop),
            _ => None,
        }
    }
    /// The counted budget's reached count.
    pub fn count(&self) -> Option<u64> {
        self.count
    }
    /// The counterexample independently reproduced for this result.
    #[implements("FR-289-AC-3")]
    pub fn counterexample(&self) -> Option<&HyperCounterexample> {
        if self.basis == SettlementBasis::DecisiveCounterexample {
            self.counterexample.as_ref()
        } else {
            None
        }
    }
    /// Move the original counterexample, consuming its native result owner.
    #[implements("FR-289-AC-3")]
    pub fn into_counterexample(self) -> Option<HyperCounterexample> {
        if self.basis == SettlementBasis::DecisiveCounterexample {
            self.counterexample
        } else {
            None
        }
    }

    /// Borrow the independently reproduced counterexample or the original native finding.
    pub fn counterexample_or_finding(&self) -> Option<&HyperCounterexample> {
        self.counterexample.as_ref()
    }

    /// Move the independently reproduced counterexample or the original native finding.
    pub fn into_counterexample_or_finding(self) -> Option<HyperCounterexample> {
        self.counterexample
    }

    /// Whether the record carries the result of an independent evidence check.
    pub fn evidence_checked(&self) -> bool {
        self.counterexample().is_some()
            || is_certified_proof(&self.value)
            || matches!(
                self.value,
                TerminalValue::Inconclusive(
                    InconclusiveCause::CertificateRejected { .. }
                        | InconclusiveCause::ReplayParity(_)
                )
            )
    }
}

/// One canonical settlement with exclusive custody of its holding evidence.
///
/// Each original certificate/reduction vector lives in the record or source
/// slot, with the original holding variant and scalar metadata kept private.
#[derive(Debug)]
pub struct SettledHyperCheck {
    record: HyperRecord,
    holding_source: Option<HyperOutcome>,
}

impl SettledHyperCheck {
    /// Borrow the settled record without releasing its evidence.
    #[implements("FR-182-AC-1", "FSpec-FR-331-AC-87")]
    pub fn record(&self) -> &HyperRecord {
        &self.record
    }

    /// Commit to the ordinary record, releasing any uncommitted source.
    #[implements("FR-182-AC-1", "FSpec-FR-331-AC-87")]
    pub fn into_record(self) -> HyperRecord {
        self.record
    }

    /// Consume the settlement and restore its original holding outcome.
    ///
    /// Returns `Some` for the original `Holds` or `HoldsReduced`, including
    /// accepted, rejected and stopped checks. Other original variants return
    /// `None`; a closed-tuple proof cannot become a product holding proof.
    #[implements("FR-182-AC-1", "FSpec-FR-331-AC-87")]
    pub fn into_source(self) -> Option<HyperOutcome> {
        let mut source = self.holding_source?;
        let certified = is_certified_proof(&self.record.value);
        match &mut source {
            HyperOutcome::Holds { certificates, .. } => {
                if certified {
                    *certificates = self.record.certificates;
                }
            }
            HyperOutcome::HoldsReduced {
                certificates,
                reductions,
                ..
            } => {
                if certified {
                    *certificates = self.record.certificates;
                }
                if let TerminalValue::Proved {
                    basis:
                        ProofBasis::Reduced {
                            reductions: retained,
                        },
                    ..
                } = self.record.value
                {
                    *reductions = retained;
                }
            }
            _ => unreachable!("the private source slot only retains holding outcomes"),
        }
        Some(source)
    }
}

/// FR-173, FR-182: a hyper item S3 classified into HP-4 settles
/// `unsupported`, `unsupported-requested-capability` at negotiation, naming its
/// rule, and no engine runs for it. `None` for every admitted form, which an
/// engine settles.
pub fn settle_hyper_form(form: &HyperForm) -> Option<TerminalValue> {
    fsl_semantics::check::hyper_unsupported_reason(form).map(|reason| {
        TerminalValue::Unsupported(UnavailabilityCause::UnsupportedHyperForm { reason })
    })
}

/// Why a hyper outcome settles no record.
#[derive(Debug, thiserror::Error)]
pub enum HyperSettleRefusal {
    /// Redundant supplied model bounds disagree with the native replay selection.
    #[error("hyper request binding refused: {0}")]
    RequestBinding(fsl_replay_base::request::ReplayRequestRefusal),
    /// The original shared settlement failure, including native replay refusal.
    #[error(transparent)]
    Settlement(Box<ModelCheckSettlementError>),
    /// The original native initial domain failed physically.
    #[error("{0:?}")]
    NativeConstruction(fsl_eval::simulation::ExpansionFailure),
    /// A holding result needs the original request for core certificate checking.
    #[error("a hyper proof needs its original product-closure request")]
    CertificateRequestMissing,
    /// The core could not reconstruct the original proof request.
    #[error(transparent)]
    Certificate(Box<fsl_replay_certificate_check::certificate::product::ProductClosureRefusal>),
    /// Sharing the original rejection locus exceeded the request's admission.
    #[error("certificate rejection retention stopped: {failure:?}")]
    CertificateRetention {
        /// The complete original rejection, returned without copying its locus.
        rejection: Box<fsl_replay_base::certificate::closure::vocabulary::CertificateRejection>,
        /// The original cumulative request-owner denial.
        failure: filament_exact::Stop,
    },
    /// A reduction whose preservation row reads "no" for a hyper form settles
    /// `ReductionNotPreserving` naming that form (ADR-023 section 5), and the
    /// cause's `form` member is a `PropertyForm`, which has no hyper member.
    ///
    /// Deferred: QSL-929. FR-182's V-6 row says this outcome is inconclusive
    /// `ReductionNotPreserving`; representing it needs an owner decision on the
    /// external `PropertyForm` type, so the refusal stands until then.
    #[error(
        "a hyper `ReductionNotPreserving` names a hyper form, which the cause's `PropertyForm` member cannot hold"
    )]
    ReductionFormNotRepresentable,
    /// An HP-2 SMT outcome whose product identity is not the item's is no
    /// evidence for the item (FR-182).
    #[error("the outcome answers another product: its {member} differs from the item's")]
    ProductMismatch {
        /// The first member that differs.
        member: ProductMember,
    },
    /// The item's own identity was refused (FR-315 "Refusals and their
    /// order").
    #[error("the item has no product identity: {0}")]
    ItemIdentity(Box<SmtEncodingRefusal>),
    /// An SMT solver was stopped by a limit that does not bound its query.
    #[error("the limit {} does not bound an SMT query", .limit.setting.unwrap_or("unknown"))]
    LimitNotApplicable {
        /// The non-applicable limit.
        limit: StopRecord,
    },
    /// FR-315 refused an EN-2 query for an HP-2 item.
    #[error("an HP-2 item has no SMT query of kind `{kind}`")]
    QueryKind {
        /// The query kind that was refused.
        kind: &'static str,
    },
}

impl From<ModelCheckSettlementError> for HyperSettleRefusal {
    fn from(error: ModelCheckSettlementError) -> Self {
        Self::Settlement(Box::new(error))
    }
}

impl From<fsl_replay_certificate_check::certificate::product::ProductClosureRefusal>
    for HyperSettleRefusal
{
    fn from(
        refusal: fsl_replay_certificate_check::certificate::product::ProductClosureRefusal,
    ) -> Self {
        Self::Certificate(Box::new(refusal))
    }
}

impl HyperSettleRefusal {
    /// The original physical request retained before hyper verdict reduction.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn allocation_requested(&self) -> Option<usize> {
        match self {
            Self::Settlement(error) => error.native_allocation_requested(),
            Self::NativeConstruction(stop) => stop.allocation_requested(),
            Self::Certificate(refusal) => refusal.allocation_requested(),
            Self::ItemIdentity(refusal) => match refusal.as_ref() {
                SmtEncodingRefusal::Allocation { requested } => Some(*requested),
                SmtEncodingRefusal::Refused(_)
                | SmtEncodingRefusal::Fault(_)
                | SmtEncodingRefusal::Stopped(_) => None,
            },
            Self::RequestBinding(_)
            | Self::CertificateRequestMissing
            | Self::CertificateRetention { .. }
            | Self::ReductionFormNotRepresentable
            | Self::ProductMismatch { .. }
            | Self::LimitNotApplicable { .. }
            | Self::QueryKind { .. } => None,
        }
    }
}

impl From<fsl_eval::simulation::ExpansionFailure> for HyperSettleRefusal {
    fn from(stop: fsl_eval::simulation::ExpansionFailure) -> Self {
        Self::NativeConstruction(stop)
    }
}

/// One native hyper selection for both certificate and counterexample checking.
/// Parameter bindings stay in this request when the checker reads a candidate.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::model_check::hyper_settle::HyperSettlementRequest;
/// use fsl_replay_certificate_check::model_check::replay::ModelTraceSettlement;
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn callback(request: &mut HyperSettlementRequest<'_, '_>, replay: fn() -> ModelTraceSettlement) {
///     request.replay = replay;
/// }
/// ```
pub struct HyperSettlementRequest<'p, 'r> {
    /// The one checked owner, claim, alias bindings and original replay resources.
    pub replay: fsl_replay_certificate_check::model_check::hyper_replay::HyperReplayRequest<'p, 'r>,
    /// The effective model-check bounds used for the original item.
    pub limits: ModelCheckLimits,
    /// The limits the caller explicitly requested.
    pub requested: &'r [ModelCheckLimit],
}

impl HyperSettlementRequest<'_, '_> {
    #[implements("FR-1051-AC-43")]
    fn validate(&self) -> Result<(), HyperSettleRefusal> {
        if self.replay.identity != self.limits.identity
            || self.replay.max_witness_set != self.limits.max_witness_set
            || self.replay.max_states
                != u64::try_from(self.limits.limits.max_states).unwrap_or(u64::MAX)
        {
            return Err(HyperSettleRefusal::RequestBinding(
                fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch,
            ));
        }
        Ok(())
    }

    fn certificate(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<
        fsl_replay_certificate_check::certificate::product::ProductClosureRequest<'_>,
        HyperSettleRefusal,
    > {
        Ok(
            fsl_replay_certificate_check::certificate::product::ProductClosureRequest {
                subject: crate::settling::copy_product_subject(&self.replay.subject, ctx)
                    .map_err(|stop| super::existential_settle::product_stop(ctx, stop))?,
            },
        )
    }

    fn replay(
        &self,
        payload: &HyperCounterexample,
        relation: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelTraceSettlement, ReplayRefusal> {
        use fsl_replay_certificate_check::model_check::hyper_replay::{
            replay_hyper_trace_tuple, replay_model_relation_tuple,
        };
        if relation {
            replay_model_relation_tuple(&self.replay, payload, ctx)
        } else {
            replay_hyper_trace_tuple(&self.replay, payload, ctx)
        }
    }
}

/// Settle through independent replay of the original native selection.
///
/// # Errors
/// Preserves the original native refusal and output-owner denial.
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_hyper_check(
    outcome: HyperOutcome,
    request: &HyperSettlementRequest<'_, '_>,
    output: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<HyperRecord, HyperSettleRefusal> {
    settle_hyper_check_with_source(outcome, request, output, ctx)
        .map(SettledHyperCheck::into_record)
        .map_err(|failure| failure.1)
}

/// Settle the native outcome without independently checking certificates or replaying traces.
///
/// # Errors
/// Preserves the original typed native refusal or settlement stop.
pub fn settle_hyper_check_unchecked(
    outcome: HyperOutcome,
    limits: &ModelCheckLimits,
    requested: &[ModelCheckLimit],
    output: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<HyperRecord, HyperSettleRefusal> {
    settle_hyper_check_with(
        outcome,
        limits,
        requested,
        None,
        output,
        ctx,
        EvidenceMode::Off,
        |_, _, _| unreachable!("native settlement does not independently replay traces"),
    )
    .map(SettledHyperCheck::into_record)
    .map_err(|failure| failure.1)
}

/// Settle through the canonical checker while retaining holding-source custody.
///
/// Borrow the result's record, then consume it into that record or its original
/// holding source. The same output owner funds settlement and materialization.
///
/// # Errors
/// Returns the untouched original outcome and [`HyperSettleRefusal`].
#[implements("FR-182-AC-1", "FSpec-FR-331-AC-87")]
#[implements("FR-1051-AC-36")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_hyper_check_with_source(
    outcome: HyperOutcome,
    request: &HyperSettlementRequest<'_, '_>,
    output: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<SettledHyperCheck, Box<(HyperOutcome, HyperSettleRefusal)>> {
    if let Err(refusal) = request.validate() {
        return Err(Box::new((outcome, refusal)));
    }
    let certificate = match request.certificate(ctx) {
        Ok(certificate) => certificate,
        Err(refusal) => return Err(Box::new((outcome, refusal))),
    };
    settle_hyper_check_with(
        outcome,
        &request.limits,
        request.requested,
        Some(CertificateInputs::Product(&certificate)),
        output,
        ctx,
        EvidenceMode::Checked,
        |payload, _, ctx| request.replay(payload, false, ctx),
    )
}

/// Settle HP-1 evidence through the same map using source-free originals.
///
/// # Errors
///
/// As [`settle_hyper_check`], using the independent relation checker.
#[implements("FR-182-AC-1")]
#[implements("FSpec-FR-331-AC-87")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_model_relation_check(
    outcome: HyperOutcome,
    request: &HyperSettlementRequest<'_, '_>,
    output: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<HyperRecord, HyperSettleRefusal> {
    request.validate()?;
    let certificate = request.certificate(ctx)?;
    settle_hyper_check_with(
        outcome,
        &request.limits,
        request.requested,
        Some(CertificateInputs::Relation(&certificate)),
        output,
        ctx,
        EvidenceMode::Checked,
        |payload, _, ctx| request.replay(payload, true, ctx),
    )
    .map(SettledHyperCheck::into_record)
    .map_err(|failure| failure.1)
}

/// Settle package universal hyper evidence through the shared certificate and replay gates.
///
/// # Errors
/// As [`settle_hyper_check`], using independently rebuilt package originals.
#[implements("FR-182-AC-1")]
#[implements("FSpec-FR-331-AC-87")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_package_hyper_check(
    outcome: HyperOutcome,
    request: &HyperSettlementRequest<'_, '_>,
    output: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<HyperRecord, HyperSettleRefusal> {
    request.validate()?;
    let certificate = request.certificate(ctx)?;
    settle_hyper_check_with(
        outcome,
        &request.limits,
        request.requested,
        Some(CertificateInputs::PackageHyper(&certificate)),
        output,
        ctx,
        EvidenceMode::Checked,
        |payload, _, ctx| request.replay(payload, false, ctx),
    )
    .map(SettledHyperCheck::into_record)
    .map_err(|failure| failure.1)
}

#[derive(Clone, Copy)]
enum CertificateInputs<'a, 'p> {
    Product(&'a fsl_replay_certificate_check::certificate::product::ProductClosureRequest<'p>),
    PackageHyper(
        &'a fsl_replay_certificate_check::certificate::product::PackageHyperClosureRequest<'p>,
    ),
    Relation(
        &'a fsl_replay_certificate_check::certificate::product::ModelRelationClosureRequest<'p>,
    ),
}

#[implements("FSpec-FR-331-AC-87")]
fn certificate_rejection_cause(
    rejection: fsl_replay_base::certificate::closure::vocabulary::CertificateRejection,
    ctx: &EvalContext<'_>,
) -> Result<InconclusiveCause, HyperSettleRefusal> {
    let fsl_replay_base::certificate::closure::vocabulary::CertificateRejection { rule, at } =
        rejection;
    match SharedCertificateLocus::try_new(at, ctx.bounds(), ctx.builder()) {
        Ok(at) => Ok(InconclusiveCause::CertificateRejected { rule, at }),
        Err((at, failure)) => Err(HyperSettleRefusal::CertificateRetention {
            rejection: Box::new(
                fsl_replay_base::certificate::closure::vocabulary::CertificateRejection {
                    rule,
                    at,
                },
            ),
            failure,
        }),
    }
}

#[implements("FR-090-AC-27")]
#[implements("FR-182-AC-1")]
#[implements("FR-1051-AC-36")]
#[implements("FSpec-FR-331-AC-87")]
fn settle_hyper_check_with(
    outcome: HyperOutcome,
    limits: &ModelCheckLimits,
    requested: &[ModelCheckLimit],
    certificate: Option<CertificateInputs<'_, '_>>,
    output: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
    evidence_mode: EvidenceMode,
    replay: impl FnOnce(
        &HyperCounterexample,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<ModelTraceSettlement, ReplayRefusal>,
) -> Result<SettledHyperCheck, Box<(HyperOutcome, HyperSettleRefusal)>> {
    let outcome = match outcome {
        HyperOutcome::Incomplete { cause, stats } => {
            match super::settle::share_incomplete_cause(cause, ctx) {
                Ok(cause) => HyperOutcome::Incomplete { cause, stats },
                Err((cause, stop)) => {
                    return Err(Box::new((
                        HyperOutcome::Incomplete { cause, stats },
                        HyperSettleRefusal::Settlement(Box::new(super::settle::settlement_stop(
                            ctx, stop,
                        ))),
                    )))
                }
            }
        }
        outcome => outcome,
    };
    let mut counterexample = None;
    let mut depth = None;
    let mut covers = None;
    let mut count = None;
    let exploration = Some(outcome.stats());
    let mut retained_certificates = Vec::new();
    let mut outcome = Some(outcome);
    let row = (|| -> Result<Row, HyperSettleRefusal> {
        let original = outcome.as_ref().expect("the unsettled outcome is present");
        Ok(match original {
            HyperOutcome::Incomplete { cause, .. } => super::settle::copied_incomplete_row(cause),
            HyperOutcome::HoldsReduced { reductions, .. }
                if reductions.iter().any(|reduction| {
                    matches!(
                        reduction,
                        fsl_replay_base::model_check::outcome::AppliedReduction::Symmetry { .. }
                    )
                }) =>
            {
                row_proof(
                    ProofBasis::Exhaustive,
                    Certification::Uncertified,
                    SettlementBasis::ClosedScope,
                )
            }
            HyperOutcome::HoldsReduced {
                scope:
                    fsl_replay_base::model_check::hyper_outcome::HyperReducedScope::ClosedExecutions,
                ..
            } => row_proof(
                ProofBasis::Exhaustive,
                Certification::Uncertified,
                SettlementBasis::ClosedScope,
            ),
            HyperOutcome::Holds { certificates, .. }
            | HyperOutcome::HoldsReduced { certificates, .. } => {
                let request = certificate.ok_or(HyperSettleRefusal::CertificateRequestMissing)?;
                match request {
                    CertificateInputs::PackageHyper(originals) => {
                        fsl_replay_certificate_check::certificate::product::complete_package_hyper_scope(
                            originals,
                            certificates,
                            ctx,
                        )?
                    }
                    CertificateInputs::Product(originals) => {
                        fsl_replay_certificate_check::certificate::product::complete_scope(originals, certificates, ctx)?
                    }
                    CertificateInputs::Relation(_)
                        if certificates.len() == 1 && certificates[0].instance.is_empty() => {}
                    CertificateInputs::Relation(_) => {
                        return Err(fsl_replay_certificate_check::certificate::product::ProductClosureRefusal::Input("certificate-scope").into())
                    }
                }
                if certificates.is_empty() {
                    return Err(fsl_replay_certificate_check::certificate::product::ProductClosureRefusal::Input("empty-certificates").into());
                }
                let mut stopped = None;
                for proof in certificates {
                    let checked = match request {
                        CertificateInputs::PackageHyper(originals) => {
                            fsl_replay_certificate_check::certificate::product::check_package_hyper_closure(originals, proof, limits, ctx)?
                        }
                        CertificateInputs::Product(originals) => {
                            fsl_replay_certificate_check::certificate::product::check_product_closure(originals, proof, limits, ctx)?
                        }
                        CertificateInputs::Relation(originals) => {
                            fsl_replay_certificate_check::certificate::product::check_model_relation_closure(originals, proof, limits, ctx)?
                        }
                    };
                    match checked {
                        fsl_replay_certificate_check::certificate::product::ProductClosureCheck::Accepted => {}
                        fsl_replay_certificate_check::certificate::product::ProductClosureCheck::Rejected(rejection) => {
                            stopped = Some(row_inconclusive(certificate_rejection_cause(
                                rejection, ctx,
                            )?));
                            break;
                        }
                        fsl_replay_certificate_check::certificate::product::ProductClosureCheck::Stopped { cause, tuple } => {
                            count = tuple.map(|detail| detail.count);
                            let reached = match &cause {
                                IncompleteCause::Stopped { stop } => Some((**stop).clone()),
                                _ => None,
                            };
                            stopped = Some(row_stopped_run(cause, reached));
                            break;
                        }
                        fsl_replay_certificate_check::certificate::product::ProductClosureCheck::FamilyIncomplete(cause) => {
                            stopped = Some(row_stopped_run(
                                IncompleteCause::FamilySemanticIncomplete(Box::new(cause)),
                                None,
                            ));
                            break;
                        }
                    }
                }
                stopped.unwrap_or_else(|| {
                    row_proof(
                        ProofBasis::Exhaustive,
                        Certification::Certified,
                        SettlementBasis::ClosedScope,
                    )
                })
            }
            HyperOutcome::HoldsClosed { .. } => row_proof(
                ProofBasis::Exhaustive,
                Certification::Uncertified,
                SettlementBasis::ClosedScope,
            ),
            HyperOutcome::HoldsProductUnchecked { .. } => {
                let HyperOutcome::HoldsProductUnchecked { reductions, .. } = outcome
                    .take()
                    .expect("the native outcome still owns its reductions")
                else {
                    unreachable!("the selected outcome owns its reductions")
                };
                let basis = match reductions {
                    Some(reductions) => ProofBasis::Reduced { reductions },
                    None => ProofBasis::Exhaustive,
                };
                row_proof(
                    basis,
                    Certification::Uncertified,
                    SettlementBasis::ClosedScope,
                )
            }
            HyperOutcome::HoldsUnchecked { .. } => {
                row_incomplete(IncompleteCause::CertificateUnchecked)
            }
            HyperOutcome::FingerprintComplete {
                fingerprint_bits,
                fingerprint_seed,
                fingerprint_key_inputs,
                ..
            } => row_inconclusive(InconclusiveCause::FingerprintCollisionBound {
                fingerprint_bits: *fingerprint_bits,
                fingerprint_seed: *fingerprint_seed,
                fingerprint_key_inputs: *fingerprint_key_inputs,
            }),
            HyperOutcome::Reduction { cause, .. } => match cause {
                HyperReductionCause::NotPreserving { .. } => {
                    return Err(HyperSettleRefusal::ReductionFormNotRepresentable);
                }
                HyperReductionCause::Unsupported { reduction } => {
                    row_unsupported(UnavailabilityCause::UnsupportedReduction {
                        reduction: *reduction,
                    })
                }
                HyperReductionCause::SymmetryBroken { population, cause } => {
                    row_inconclusive(InconclusiveCause::SymmetryBroken {
                        population: population.clone(),
                        cause: cause.clone(),
                    })
                }
                HyperReductionCause::ConstraintReached { boundary_states } => {
                    row_inconclusive(InconclusiveCause::ConstraintReached {
                        boundary_states: *boundary_states,
                    })
                }
            },
            HyperOutcome::Violated { .. } if !evidence_mode.is_checked() => {
                let HyperOutcome::Violated {
                    counterexample: finding,
                    ..
                } = outcome
                    .take()
                    .expect("the native outcome still owns its finding")
                else {
                    unreachable!("the selected outcome owns its finding")
                };
                counterexample = Some(*finding);
                row_refuted(SettlementBasis::EngineFinding)
            }
            HyperOutcome::Violated {
                counterexample: payload,
                ..
            } => match replay(payload, output, ctx).map(ModelTraceSettlement::into_observation) {
                Ok(ModelTraceObservation::Reproduced { .. }) => {
                    counterexample = Some(
                        payload
                            .copy_within(ctx.bounds(), ctx.builder())
                            .map_err(|stop| super::existential_settle::product_stop(ctx, stop))?,
                    );
                    row_refuted(SettlementBasis::DecisiveCounterexample)
                }
                Ok(ModelTraceObservation::Inconclusive(cause)) => {
                    row_inconclusive(InconclusiveCause::ReplayParity(cause))
                }
                Ok(ModelTraceObservation::FamilyIncomplete(cause)) => row_stopped_run(
                    IncompleteCause::FamilySemanticIncomplete(Box::new(cause)),
                    None,
                ),
                Ok(ModelTraceObservation::FamilyIncompleteShared(cause)) => {
                    shared_family_row(cause)
                }
                Ok(ModelTraceObservation::Stopped { stop, count: held }) => {
                    count = held;
                    row_stopped_run(IncompleteCause::ResourceExhausted, Some(stop))
                }
                Err(refusal) => replay_refused_row(refusal, ctx)?,
            },
            HyperOutcome::BoundReached {
                depth: reached,
                covers: reading,
                ..
            } => {
                depth = Some(*reached);
                covers = Some(*reading);
                row_inconclusive(InconclusiveCause::BoundReached { depth: *reached })
            }
            HyperOutcome::Undecided { cause, .. } => row_inconclusive(cause.inconclusive()),
            HyperOutcome::Stopped { .. } => {
                let HyperOutcome::Stopped { stop, .. } = outcome
                    .take()
                    .expect("the stopped outcome still owns its cause")
                else {
                    unreachable!("the selected stopped outcome owns its cause")
                };
                count = stop.needed.map(|needed| match needed.amount {
                    filament_exact::Needed::Exact(value)
                    | filament_exact::Needed::AtLeast(value) => value,
                    filament_exact::Needed::Unrepresentable => u64::MAX,
                });
                row_stopped_run(IncompleteCause::ResourceExhausted, Some(stop))
            }
        })
    })();
    let mut row = match row {
        Ok(row) => row,
        Err(refusal) => {
            return Err(Box::new((
                outcome.expect("fallible checks precede source moves"),
                refusal,
            )))
        }
    };
    // Complete evidence custody only after the checker releases its borrows.
    let holding_source = match outcome.as_mut() {
        Some(HyperOutcome::Holds { certificates, .. }) => {
            if is_certified_proof(&row.value) {
                retained_certificates = std::mem::take(certificates);
            }
            outcome.take()
        }
        Some(HyperOutcome::HoldsReduced {
            certificates,
            reductions,
            ..
        }) => {
            if let TerminalValue::Proved { basis, .. } = &mut row.value {
                *basis = ProofBasis::Reduced {
                    reductions: std::mem::take(reductions),
                };
                if is_certified_proof(&row.value) {
                    retained_certificates = std::mem::take(certificates);
                }
            }
            outcome.take()
        }
        _ => None,
    };
    Ok(SettledHyperCheck {
        record: HyperRecord {
            certificates: retained_certificates,
            exploration,
            value: row.value,
            label: row.label,
            basis: row.basis,
            execution: row.execution,
            truth: row.truth,
            method: EXPLICIT_STATE,
            depth,
            covers,
            limits: used(limits, requested),
            count,
            counterexample,
        },
        holding_source,
    })
}

/// Whether the native verdict permits retaining its checked certificates.
#[implements("FR-182-AC-1", "FSpec-FR-331-AC-87")]
#[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
fn is_certified_proof(value: &TerminalValue) -> bool {
    matches!(value.proof_view(), Some((_, Certification::Certified)))
}

/// Move an already retained semantic source directly into its terminal row.
#[implements("FSpec-FR-331-AC-87")]
fn shared_family_row(cause: fsl_foundation::semantic_incomplete::SharedSemanticIncomplete) -> Row {
    row_stopped_run(IncompleteCause::SharedFamilySemanticIncomplete(cause), None)
}

/// Each limit of the run with its value and origin, in member order.
fn used(limits: &ModelCheckLimits, requested: &[ModelCheckLimit]) -> [UsedLimit; 5] {
    let [states, transitions, automaton] = limits.used();
    let origin = |limit| {
        if requested.contains(&limit) {
            LimitOrigin::Requested
        } else {
            LimitOrigin::PublishedDefault
        }
    };
    [
        states,
        transitions,
        automaton,
        (ModelCheckLimit::MaxWitnessSet, limits.max_witness_set),
        (
            ModelCheckLimit::MaxRelationTuples,
            limits.max_relation_tuples,
        ),
    ]
    .map(|(limit, value)| UsedLimit {
        limit,
        value,
        origin: origin(limit),
    })
}

/// FR-182: settle `outcome`, an EN-2 unrolling or EN-3 induction run over the
/// HP-2 `item`, as one terminal record.
///
/// The outcome must carry the item's own product identity. An
/// `Inductive{depth}` settles V-3 only after each subject's initial-state
/// guard and, for a non-empty `μ_U`, replay of the supplied match witness.
/// `Violated` evidence is replayed against this item's clause and subjects.
/// All other result arms follow FR-182's mapping.
///
/// # Errors
///
/// Native request and projection refusals retain their cause. A foreign or
/// absent product identity is refused before any terminal record is published.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::model_check::hyper_settle::settle_hyper_smt;
/// use fsl_replay_base::model_check::hyper_smt_outcome::{HyperQueryRequest, HyperSmtOutcome};
/// use fsl_foundation::budget::OutputAdmission;
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn producer_request(item: &HyperQueryRequest<'_>, outcome: &HyperSmtOutcome, owner: &mut OutputAdmission) {
///     settle_hyper_smt(item, outcome, None, Default::default(), owner);
/// }
/// ```
#[implements("FR-182-AC-11", "FR-182-AC-12")]
#[implements("FSpec-FR-331-AC-87")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_hyper_smt(
    request: &HyperSettlementRequest<'_, '_>,
    outcome: &HyperSmtOutcome,
    witness: Option<&MatchWitness>,
    replay_limits: ReplayLimits,
    output: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<HyperRecord, HyperSettleRefusal> {
    request.validate()?;
    let mut row_counterexample = None;
    let mut replay_count = None;
    let mut depth_record = None;
    let mut covers_record = None;
    let record_method = match &outcome.result {
        HyperSmtResult::Violated { method, .. }
        | HyperSmtResult::Unknown { method, .. }
        | HyperSmtResult::TimedOut { method }
        | HyperSmtResult::LimitStopped { method, .. }
        | HyperSmtResult::BackendFault { method }
        | HyperSmtResult::Cancelled { method, .. } => method.as_str(),
        HyperSmtResult::BoundReached { .. } => "smt-unrolling",
        HyperSmtResult::Inductive { .. }
        | HyperSmtResult::InductionNotClosed { .. }
        | HyperSmtResult::EncodingRefused { .. } => K_INDUCTION,
    };
    let named = outcome
        .product
        .as_ref()
        .map_err(|_| HyperSettleRefusal::ProductMismatch {
            member: ProductMember::Clause,
        })?;
    let row =
        match fsl_replay_certificate_check::model_check::hyper_replay::check_smt_product_binding(
            &request.replay,
            named,
            output,
            ctx,
        ) {
            Err(refusal) => replay_refused_row(refusal, ctx)?,
            Ok(Some(member)) => return Err(HyperSettleRefusal::ProductMismatch { member }),
            Ok(None) => match &outcome.result {
                HyperSmtResult::InductionNotClosed { depth } => {
                    row_inconclusive(InconclusiveCause::InductionNotClosed { depth: *depth })
                }
                HyperSmtResult::Inductive { depth } => {
                    inductive_row(&request.replay, *depth, witness, replay_limits, ctx)?
                }
                HyperSmtResult::Violated { counterexample, .. } => {
                    if counterexample.instance != request.replay.instance {
                        return Err(HyperSettleRefusal::ProductMismatch {
                            member: ProductMember::Instance,
                        });
                    }
                    match replay_smt_counterexample(
                        &request.replay,
                        counterexample,
                        replay_limits,
                        ctx,
                    )
                    .map(ModelTraceSettlement::into_observation)
                    {
                        Ok(ModelTraceObservation::Reproduced { .. }) => {
                            row_counterexample = Some(
                                counterexample
                                    .copy_within(ctx.bounds(), ctx.builder())
                                    .map_err(|stop| {
                                        super::existential_settle::product_stop(ctx, stop)
                                    })?,
                            );
                            row_refuted(SettlementBasis::DecisiveCounterexample)
                        }
                        Ok(ModelTraceObservation::Inconclusive(cause)) => {
                            row_inconclusive(InconclusiveCause::ReplayParity(cause))
                        }
                        Ok(ModelTraceObservation::FamilyIncomplete(cause)) => row_stopped_run(
                            IncompleteCause::FamilySemanticIncomplete(Box::new(cause)),
                            None,
                        ),
                        Ok(ModelTraceObservation::FamilyIncompleteShared(cause)) => {
                            shared_family_row(cause)
                        }
                        Ok(ModelTraceObservation::Stopped { stop, count }) => {
                            replay_count = count;
                            row_stopped_run(IncompleteCause::ResourceExhausted, Some(stop))
                        }
                        Err(refusal) => replay_refused_row(refusal, ctx)?,
                    }
                }
                HyperSmtResult::BoundReached { depth } => {
                    depth_record = Some(*depth);
                    covers_record = Some(BoundCovers::JointSteps);
                    row_inconclusive(InconclusiveCause::BoundReached { depth: *depth })
                }
                HyperSmtResult::Unknown { depth, .. } => {
                    row_inconclusive(InconclusiveCause::InductionNotClosed { depth: *depth })
                }
                HyperSmtResult::TimedOut { .. } => row_incomplete(IncompleteCause::TimedOut),
                HyperSmtResult::LimitStopped { limit, .. } => {
                    if ![
                        ModelCheckLimit::SmtMaxSolverSteps,
                        ModelCheckLimit::SmtMaxSolverTime,
                    ]
                    .into_iter()
                    .any(|kind| limit.setting == Some(kind.setting()))
                    {
                        return Err(HyperSettleRefusal::LimitNotApplicable {
                            limit: limit.clone(),
                        });
                    }
                    row_stopped_run(IncompleteCause::ResourceExhausted, Some(limit.clone()))
                }
                HyperSmtResult::BackendFault { .. } => row_failed(),
                HyperSmtResult::Cancelled { source, .. } => {
                    row_incomplete(IncompleteCause::Stopped {
                        stop: Box::new(crate::settling::cancellation_stop(*source)),
                    })
                }
                HyperSmtResult::EncodingRefused { refusal } => encoding_refusal(refusal, ctx)?,
            },
        };
    Ok(HyperRecord {
        certificates: Vec::new(),
        exploration: None,
        value: row.value,
        label: row.label,
        basis: row.basis,
        execution: row.execution,
        truth: row.truth,
        method: record_method,
        depth: depth_record,
        covers: covers_record,
        limits: used(&request.limits, request.requested),
        count: replay_count,
        counterexample: row_counterexample,
    })
}

/// V-3 and its guards for an `Inductive{depth}` outcome, in FR-182's order. A
/// subject whose `ModelSystem::new` fails settles `failed`.
#[implements("FR-182-AC-7", "FR-182-AC-10")]
fn inductive_row(
    request: &HyperReplayRequest<'_, '_>,
    depth: u64,
    witness: Option<&MatchWitness>,
    replay_limits: ReplayLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<Row, HyperSettleRefusal> {
    use fsl_replay_certificate_check::settlement_diagnostics::{hyper_initials, HyperInitials};
    let universal_match = match hyper_initials(&request.subject, ctx) {
        Err(refusal) => return replay_refused_row(refusal, ctx),
        Ok(HyperInitials::Empty) => return Ok(row_inconclusive(InconclusiveCause::NoInitialState)),
        Ok(HyperInitials::Stopped(stop)) => {
            return Err(HyperSettleRefusal::NativeConstruction(stop))
        }
        Ok(HyperInitials::Present { universal_match }) => universal_match,
    };
    let checked_witness =
        witness.map(|witness| check_match_witness(request, witness, replay_limits, ctx));
    let witness_accepted = match checked_witness {
        Some(MatchWitnessCheck::Accepted) => true,
        Some(MatchWitnessCheck::Refused(
            refusal @ (ReplayRefusal::Stopped(_)
            | ReplayRefusal::NativeExpansion(_)
            | ReplayRefusal::ValueMaterialization(_)
            | ReplayRefusal::Admission(AdmissionFailure::Stopped(_))),
        )) => return replay_refused_row(refusal, ctx),
        Some(MatchWitnessCheck::Refused(_)) | None => false,
    };
    if universal_match && !witness_accepted {
        return Ok(row_inconclusive(InconclusiveCause::VacuousMatch));
    }
    Ok(row_proof(
        ProofBasis::Inductive { depth },
        Certification::Uncertified,
        SettlementBasis::DecisiveWitness,
    ))
}

fn encoding_refusal(
    refusal: &SmtEncodingRefusal,
    ctx: &EvalContext<'_>,
) -> Result<Row, HyperSettleRefusal> {
    match refusal {
        SmtEncodingRefusal::Stopped(stop) => {
            match fsl_replay_certificate_check::certificate::product::ProductClosureRefusal::Stopped(IncompleteCause::Stopped {
                stop: Box::new(stop.clone()),
            }) {
                fsl_replay_certificate_check::certificate::product::ProductClosureRefusal::Stopped(
                    cause,
                ) => Ok(row_stopped_run(cause, None)),
                refusal => Err(refusal.into()),
            }
        }
        SmtEncodingRefusal::Allocation { .. } => {
            Err(HyperSettleRefusal::ItemIdentity(Box::new(refusal.clone())))
        }
        SmtEncodingRefusal::Fault(_) => Ok(row_failed()),
        SmtEncodingRefusal::Refused(SmtRefusal::MatchConjunct { .. }) => {
            Ok(row_inconclusive(InconclusiveCause::MatchUndetermined))
        }
        SmtEncodingRefusal::Refused(SmtRefusal::TooLarge {
            measure,
            value: _,
            limit,
            ..
        }) => {
            let limit_kind = match measure {
                Measure::Constants => ModelCheckLimit::SmtEncodingMaxConstants,
                Measure::Applications => ModelCheckLimit::SmtEncodingMaxApplications,
                Measure::MonitorAtoms => ModelCheckLimit::SmtEncodingMaxMonitorAtoms,
                Measure::MonitorStates => ModelCheckLimit::SmtEncodingMaxMonitorStates,
                Measure::Candidates => ModelCheckLimit::SmtEncodingMaxCandidates,
                Measure::ScriptBytes => ModelCheckLimit::SmtEncodingMaxScriptBytes,
            };
            let reached = limit_kind.stop_record(*limit, None);
            Ok(row_stopped_run(
                IncompleteCause::ResourceExhausted,
                Some(reached),
            ))
        }
        SmtEncodingRefusal::Refused(SmtRefusal::HyperBody { .. })
        | SmtEncodingRefusal::Refused(SmtRefusal::FieldSort { .. })
        | SmtEncodingRefusal::Refused(SmtRefusal::OutOfFragment { .. })
        | SmtEncodingRefusal::Refused(SmtRefusal::ExactScalar { .. }) => {
            Ok(row_unsupported(UnavailabilityCause::UnsupportedSmtFragment))
        }
        SmtEncodingRefusal::Refused(SmtRefusal::QueryKind { kind, .. }) => {
            Err(HyperSettleRefusal::QueryKind { kind })
        }
        SmtEncodingRefusal::Refused(_) => {
            Err(HyperSettleRefusal::ItemIdentity(Box::new(refusal.clone())))
        }
    }
}

fn replay_refused_row(
    refusal: ReplayRefusal,
    ctx: &EvalContext<'_>,
) -> Result<Row, HyperSettleRefusal> {
    match refusal {
        ReplayRefusal::Stopped(stop) => {
            Ok(row_stopped_run(IncompleteCause::Stopped { stop }, None))
        }
        ReplayRefusal::NativeExpansion(stop) => Err(HyperSettleRefusal::NativeConstruction(stop)),
        ReplayRefusal::ValueMaterialization(stop) => {
            match super::existential_settle::product_stop(ctx, stop) {
                fsl_replay_certificate_check::certificate::product::ProductClosureRefusal::Stopped(
                    cause,
                ) => Ok(row_stopped_run(cause, None)),
                refusal => Err(refusal.into()),
            }
        }
        ReplayRefusal::Admission(AdmissionFailure::Stopped(stop)) => {
            Ok(super::settle::stop_row(ctx, stop))
        }
        ReplayRefusal::Admission(AdmissionFailure::Recorded(record)) => Ok(row_stopped_run(
            IncompleteCause::Stopped {
                stop: Box::new(record),
            },
            None,
        )),
        refusal => row_refused(refusal).map_err(Into::into),
    }
}

#[implements("FR-182-AC-12")]
fn replay_smt_counterexample(
    request: &HyperReplayRequest<'_, '_>,
    counterexample: &HyperCounterexample,
    replay_limits: ReplayLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    BoundExceeded::check(FamilyPayload::measured_bytes(counterexample), replay_limits).map_err(
        |bound| {
            ReplayRefusal::Request(
                fsl_replay_base::request::ReplayRequestRefusal::BoundExceeded(bound),
            )
        },
    )?;
    replay_hyper_trace_tuple(request, counterexample, ctx)
}

#[cfg(test)]
mod replay_refusal_tests {
    use super::*;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use fsl_replay_base::model_check::hyper_counterexample::{HyperCounterexampleKind, HyperTrace};
    use fsl_replay_base::test_support::prelude::FixtureContext;
    use ix_trace_rs::trace;

    #[test]
    fn native_product_settlement_preserves_proof_scope_and_original_finding() {
        let fixture = FixtureContext::new();
        let mut ctx = EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let mut output = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 0 });
        let limits = ModelCheckLimits::default();
        let held = settle_hyper_check_unchecked(
            HyperOutcome::HoldsProductUnchecked {
                reductions: Some(Vec::new()),
                stats: Default::default(),
            },
            &limits,
            &[],
            &mut output,
            &mut ctx,
        )
        .expect("native proof requires no checker subject");
        assert!(matches!(
            held.value(),
            TerminalValue::Proved {
                basis: ProofBasis::Reduced { .. },
                certification: Certification::Uncertified,
            }
        ));
        assert!(held.certificates().is_empty());
        assert!(!held.evidence_checked());

        let counterexample = Box::new(HyperCounterexample {
            kind: HyperCounterexampleKind::Projected,
            instance: Vec::new(),
            traces: vec![HyperTrace {
                variable: String::from("trace"),
                alias: String::from("model"),
                initial: 0,
                steps: Vec::new(),
                results: Vec::new(),
                marks: Vec::new(),
            }],
            trace_position: 3,
        });
        let trace_name = counterexample.traces[0].variable.as_ptr();
        let refuted = settle_hyper_check_unchecked(
            HyperOutcome::Violated {
                counterexample,
                stats: Default::default(),
            },
            &limits,
            &[],
            &mut output,
            &mut ctx,
        )
        .expect("native finding requires no independent replay");
        assert_eq!(refuted.basis(), SettlementBasis::EngineFinding);
        assert!(!refuted.evidence_checked());
        assert!(refuted.counterexample().is_none());
        let finding = refuted
            .into_counterexample_or_finding()
            .expect("concrete finding");
        assert_eq!(finding.trace_position, 3);
        assert_eq!(finding.traces[0].variable.as_ptr(), trace_name);
    }

    #[test]
    #[trace("FR-182-AC-1")]
    fn checker_fault_row_has_no_refuting_evidence() {
        let fixture = FixtureContext::new();
        let mut ctx = EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: u64::MAX,
        });
        let settled = settle_hyper_check_with(
            HyperOutcome::Violated {
                counterexample: Box::new(HyperCounterexample {
                    kind: HyperCounterexampleKind::Projected,
                    instance: Vec::new(),
                    traces: Vec::new(),
                    trace_position: 0,
                }),
                stats: Default::default(),
            },
            &ModelCheckLimits::default(),
            &[],
            None,
            &mut output,
            &mut ctx,
            EvidenceMode::Checked,
            |_, _, _| {
                Err(ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new("test", "replay-faults"),
                ))
            },
        )
        .expect("the private mapper retains a checker fault row")
        .into_record();
        assert!(matches!(settled.value, TerminalValue::Failed));
        assert_eq!(settled.label, ResultLabel::Failed);
        assert!(settled.counterexample.is_none());
    }

    #[test]
    #[trace("FR-182-AC-1", "FSpec-FR-331-AC-87")]
    fn hyper_replay_owner_denial_returns_the_original_refusal() {
        let fixture = FixtureContext::new();
        let mut ctx = EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let first = HyperTrace {
            variable: "first".to_owned(),
            alias: "model".to_owned(),
            initial: 0,
            steps: Vec::new(),
            results: Vec::new(),
            marks: Vec::new(),
        };
        let original_variable = first.variable.as_ptr();
        let payload = HyperCounterexample {
            kind: HyperCounterexampleKind::Projected,
            instance: Vec::new(),
            traces: vec![
                first,
                HyperTrace {
                    variable: "second".to_owned(),
                    alias: "model".to_owned(),
                    initial: 0,
                    steps: Vec::new(),
                    results: Vec::new(),
                    marks: Vec::new(),
                },
            ],
            trace_position: 0,
        };
        let mut output = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 0 });
        let original_owner = std::ptr::from_mut(&mut output);
        let payload = Box::new(payload);
        let original_payload = std::ptr::from_ref(payload.as_ref());
        let result = settle_hyper_check_with(
            HyperOutcome::Violated {
                counterexample: payload,
                stats: Default::default(),
            },
            &ModelCheckLimits::default(),
            &[],
            None,
            &mut output,
            &mut ctx,
            EvidenceMode::Checked,
            |payload, loan, _| {
                assert_eq!(std::ptr::from_mut(loan), original_owner);
                assert_eq!(payload.traces[0].variable.as_ptr(), original_variable);
                loan.admit_projected_nodes(1)
                    .map_err(ReplayRefusal::OutputAdmission)?;
                panic!("the originating projected-node owner must refuse this copy")
            },
        );
        let Err(failure) = result else {
            panic!("hyper settlement must preserve its materialization refusal")
        };
        let (source, HyperSettleRefusal::Settlement(error)) = *failure else {
            panic!("hyper settlement must preserve its settlement error")
        };
        let HyperOutcome::Violated { counterexample, .. } = source else {
            panic!("denial must return the original native outcome")
        };
        assert_eq!(
            std::ptr::from_ref(counterexample.as_ref()),
            original_payload
        );
        assert_eq!(
            counterexample.traces[0].variable.as_ptr(),
            original_variable
        );
        assert_eq!(
            error.admission_failure(),
            Some(&OutputAdmissionFailure::ProjectedNodes {
                limit: 0,
                consumed: 0,
                requested: 1,
            })
        );
        assert!(matches!(
            error.replay_refusal(),
            Some(ReplayRefusal::OutputAdmission(
                OutputAdmissionFailure::ProjectedNodes {
                    limit: 0,
                    consumed: 0,
                    requested: 1
                }
            ))
        ));
        assert_eq!(error.native_allocation_requested(), None);
        assert_eq!(output.projected_nodes(), 0);
    }
}

#[cfg(test)]
mod shared_family_tests {
    use super::*;
    use fsl_eval::temporal::TemporalOutcome;
    use fsl_foundation::semantic_incomplete::{IncompleteFields, SemanticIncomplete};
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn temporal_family_source_moves_into_the_terminal_without_another_owner_charge() {
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Retained, 4096);
        let outcome = TemporalOutcome::FamilyIncomplete(Box::new(SemanticIncomplete {
            code: "semantic_incomplete".to_owned(),
            cause: "missing-value".to_owned(),
            fields: IncompleteFields::Projected(None),
            occurrence_index: Some(2),
            value_path: None,
            source: None,
        }))
        .try_share_family(fsl_replay_base::test_support::fixture_bounds(), &storage)
        .unwrap();
        let TemporalOutcome::FamilyIncompleteShared(cause) = outcome else {
            panic!("the temporal provider retains its original source")
        };
        let original = Arc::as_ptr(&cause);
        let charged = storage.live();
        assert!(charged > 0);
        assert_eq!(Arc::strong_count(&cause), 1);
        let row = shared_family_row(cause);
        assert_eq!(row.execution, Execution::ResourceIncomplete);
        let TerminalValue::Incomplete(IncompleteCause::SharedFamilySemanticIncomplete(cause)) =
            row.value.native_value()
        else {
            panic!("the canonical terminal retains the authentic family stop")
        };
        assert_eq!(Arc::as_ptr(cause), original);
        assert_eq!(Arc::strong_count(cause), 1);
        assert_eq!(cause.code, "semantic_incomplete");
        assert_eq!(cause.cause, "missing-value");
        assert_eq!(cause.occurrence_index, Some(2));
        assert_eq!(storage.live(), charged);
    }
}

#[cfg(test)]
mod holding_source_tests {
    use super::*;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use fsl_replay_base::model_check::hyper_outcome::HyperReducedScope;
    use fsl_replay_base::model_check::outcome::AppliedReduction;
    use fsl_replay_base::model_check::outcome::RunStats;
    use fsl_replay_base::test_support::prelude::FixtureContext;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-182-AC-1", "FR-1051-AC-36", "FSpec-FR-331-AC-87")]
    fn committed_closed_proof_moves_its_original_reductions_into_the_record() {
        let fixture = FixtureContext::new();
        let mut ctx = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let reductions = vec![AppliedReduction::CopySwap {
            classes: vec![vec!["left".to_owned(), "right".to_owned()]],
        }];
        let original = reductions.as_ptr();
        let AppliedReduction::CopySwap { classes } = &reductions[0] else {
            unreachable!("the fixture selects copy-swap")
        };
        let original_name = classes[0][0].as_ptr();
        let stats = RunStats {
            product_states: 7,
            ..RunStats::default()
        };
        let mut output = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 0 });
        let settled = settle_hyper_check_with(
            HyperOutcome::HoldsReduced {
                certificates: Vec::new(),
                scope: HyperReducedScope::ClosedExecutions,
                reductions,
                stats,
            },
            &ModelCheckLimits::default(),
            &[],
            None,
            &mut output,
            &mut ctx,
            EvidenceMode::Checked,
            |_, _, _| unreachable!("a closed proof has no counterexample"),
        )
        .expect("closed execution scope settles uncertified without a product certificate");
        let record = settled.record();
        assert_eq!(record.exploration, Some(stats));
        assert!(matches!(
            record.value.native_value(),
            TerminalValue::Proved {
                basis: ProofBasis::Reduced { .. },
                certification: Certification::Uncertified,
            }
        ));
        let restored = settled
            .into_source()
            .expect("consuming the holder restores its original reduced source");
        let HyperOutcome::HoldsReduced {
            reductions,
            scope,
            stats: restored_stats,
            ..
        } = restored
        else {
            panic!("restoration keeps the original holding variant")
        };
        assert_eq!(scope, HyperReducedScope::ClosedExecutions);
        assert_eq!(restored_stats, stats);
        assert_eq!(reductions.as_ptr(), original);
        let AppliedReduction::CopySwap { classes } = &reductions[0] else {
            panic!("the original reduction must survive settlement")
        };
        assert_eq!(classes[0][0], "left");
        assert_eq!(classes[0][0].as_ptr(), original_name);
    }

    #[test]
    #[trace("FR-182-AC-1", "FSpec-FR-331-AC-87")]
    fn closed_tuple_proof_does_not_restore_as_an_infinite_product_proof() {
        let fixture = FixtureContext::new();
        let mut ctx = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let mut output = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 0 });
        let settled = settle_hyper_check_with(
            HyperOutcome::HoldsClosed {
                stats: RunStats::default(),
            },
            &ModelCheckLimits::default(),
            &[],
            None,
            &mut output,
            &mut ctx,
            EvidenceMode::Checked,
            |_, _, _| unreachable!("a closed proof has no counterexample"),
        )
        .expect("the complete closed tuple scope holds");
        let record = settled.record();
        assert_eq!(record.label, ResultLabel::Proved);
        assert!(record.certificates.is_empty());
        assert!(matches!(
            record.value.native_value(),
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                ..
            }
        ));
        assert!(settled.into_source().is_none());
    }

    #[test]
    #[trace("FR-182-AC-1", "FSpec-FR-331-AC-87")]
    fn refused_holding_settlement_returns_the_original_source_untouched() {
        let fixture = FixtureContext::new();
        let mut ctx = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let certificates = vec![
            fsl_replay_base::model_check::outcome::ProductClosureCertificate {
                form: HyperForm::Universal,
                instance: vec![("v".to_owned(), "original".to_owned())],
                reduction: None,
                closure: fsl_replay_base::model_check::outcome::ProductClosure::Product(Vec::new()),
                components: None,
            },
        ];
        let original_certificates = certificates.as_ptr();
        let original_key = certificates[0].instance[0].1.as_ptr();
        let reductions = vec![AppliedReduction::CopySwap {
            classes: vec![vec!["left".to_owned(), "right".to_owned()]],
        }];
        let original = reductions.as_ptr();
        let stats = RunStats {
            product_states: 9,
            ..RunStats::default()
        };
        let mut output = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 0 });
        let (source, refusal) = *settle_hyper_check_with(
            HyperOutcome::HoldsReduced {
                certificates,
                scope: HyperReducedScope::Product,
                reductions,
                stats,
            },
            &ModelCheckLimits::default(),
            &[],
            None,
            &mut output,
            &mut ctx,
            EvidenceMode::Checked,
            |_, _, _| unreachable!("a holding source has no counterexample"),
        )
        .expect_err("the original product request is required");
        assert!(matches!(
            refusal,
            HyperSettleRefusal::CertificateRequestMissing
        ));
        let HyperOutcome::HoldsReduced {
            reductions,
            scope,
            stats: returned_stats,
            certificates,
        } = source
        else {
            panic!("the exact original holding source must return")
        };
        assert_eq!(reductions.as_ptr(), original);
        assert_eq!(scope, HyperReducedScope::Product);
        assert_eq!(returned_stats, stats);
        assert_eq!(certificates.as_ptr(), original_certificates);
        assert_eq!(certificates[0].instance[0].1, "original");
        assert_eq!(certificates[0].instance[0].1.as_ptr(), original_key);
        let AppliedReduction::CopySwap { classes } = &reductions[0] else {
            panic!("the original reduction is retained")
        };
        assert_eq!(classes[0], ["left", "right"]);
    }
}

#[cfg(test)]
mod certified_proof_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace(
        "FR-182-AC-1",
        "FR-529-AC-12",
        "FSpec-FR-492-AC-8",
        "FSpec-FR-331-AC-87"
    )]
    fn byte_read_proof_cap_never_passes_certificate_retention() {
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Retained, 4096);
        let original = TerminalValue::Proved {
            basis: ProofBasis::Reduced {
                reductions: vec![
                    fsl_replay_base::model_check::outcome::AppliedReduction::CopySwap {
                        classes: vec![vec!["original".to_owned()]],
                    },
                ],
            },
            certification: Certification::Certified,
        };
        let (original, to_cap) = original
            .try_split_for_retention(bounds, &storage)
            .expect("the actual owner funds the original proof source");
        let (basis, certification) = original.proof_view().expect("original proof");
        assert_eq!(certification, Certification::Certified);
        assert!(is_certified_proof(&original));
        let capped = to_cap.cap_certification_from_bytes();
        let (capped_basis, certification) = capped.proof_view().expect("capped proof");
        assert!(std::ptr::eq(capped_basis, basis));
        assert_eq!(certification, Certification::Uncertified);
        assert!(!is_certified_proof(&capped));
        let (retained, terminal) = capped
            .try_split_for_retention(bounds, &storage)
            .expect("both readers preserve the original certification ceiling");
        for value in [&retained, &terminal] {
            let (effective_basis, certification) = value.proof_view().expect("shared capped proof");
            assert!(std::ptr::eq(effective_basis, basis));
            assert_eq!(certification, Certification::Uncertified);
            assert!(!is_certified_proof(value));
        }
        assert!(is_certified_proof(&original));
    }

    #[test]
    #[trace("FR-182-AC-1", "FSpec-FR-331-AC-87")]
    fn certificate_retention_observes_original_certification_through_shared_storage() {
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Retained, 4096);
        for certification in [Certification::Certified, Certification::Uncertified] {
            let original = TerminalValue::Proved {
                basis: ProofBasis::Reduced {
                    reductions: Vec::new(),
                },
                certification,
            };
            let expected = certification == Certification::Certified;
            assert_eq!(is_certified_proof(&original), expected);
            let (retained, terminal) = original
                .try_split_for_retention(bounds, &storage)
                .expect("the request funds both original noncopy proof sources");
            assert!(matches!(&retained, TerminalValue::Shared(_)));
            assert!(std::ptr::eq(
                retained.native_value(),
                terminal.native_value()
            ));
            assert_eq!(is_certified_proof(&retained), expected);
            assert_eq!(is_certified_proof(&terminal), expected);
        }
    }
}

#[cfg(test)]
mod rejection_retention_tests {
    use super::*;
    use ix_trace_rs::trace;

    fn eval(builder_bytes: u64) -> EvalContext<'static> {
        EvalContext::route_root(
            fsl_replay_base::test_support::fixture_bounds(),
            filament_eval::StorageLimits {
                pending_bytes: 1 << 20,
                builder_bytes,
            },
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        )
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn certificate_rejection_retention_keeps_the_owner_and_original_on_denial() {
        let point = "/proof/first".to_owned();
        // The retained locus owns the shared header and the pointer's buffer.
        let bytes = u64::try_from(SharedCertificateLocus::fixture_retained_bytes() + point.capacity())
            .unwrap();
        let mut ctx = eval(bytes);
        let original = point.as_ptr();
        let cause = certificate_rejection_cause(
            fsl_replay_base::certificate::closure::vocabulary::CertificateRejection {
                rule: fsl_replay_base::proof_result::certificate_rule::CertificateRule::ShapeMismatch,
                at: fsl_replay_base::proof_result::certificate_locus::CertificateLocus::CertificatePointer(point),
            },
            &ctx,
        )
        .expect("the request funds exactly one retained locus");
        let InconclusiveCause::CertificateRejected { rule, at } = cause else {
            panic!("the original certificate rejection must be retained")
        };
        assert_eq!(
            rule,
            fsl_replay_base::proof_result::certificate_rule::CertificateRule::ShapeMismatch
        );
        let fsl_replay_base::proof_result::certificate_locus::CertificateLocus::CertificatePointer(
            point,
        ) = at.as_locus()
        else {
            panic!("retention must preserve the native locus kind")
        };
        assert_eq!(point.as_ptr(), original);
        assert_eq!(ctx.builder().live(), bytes);

        let point = "/proof/second".to_owned();
        let original = point.as_ptr();
        let refusal = certificate_rejection_cause(
            fsl_replay_base::certificate::closure::vocabulary::CertificateRejection {
                rule: fsl_replay_base::proof_result::certificate_rule::CertificateRule::ShapeMismatch,
                at: fsl_replay_base::proof_result::certificate_locus::CertificateLocus::CertificatePointer(point),
            },
            &ctx,
        )
        .expect_err("the same request owner cannot fund a second locus");
        let HyperSettleRefusal::CertificateRetention { rejection, failure } = refusal else {
            panic!("the owner denial must retain the original rejection")
        };
        let fsl_replay_base::certificate::closure::vocabulary::CertificateRejection { rule, at } =
            *rejection;
        assert_eq!(
            rule,
            fsl_replay_base::proof_result::certificate_rule::CertificateRule::ShapeMismatch
        );
        let fsl_replay_base::proof_result::certificate_locus::CertificateLocus::CertificatePointer(
            point,
        ) = at
        else {
            panic!("denial must preserve the original native locus")
        };
        assert_eq!(point, "/proof/second");
        assert_eq!(point.as_ptr(), original);
        assert!(matches!(failure, filament_exact::Stop::Physical(_)));
        assert_eq!(ctx.builder().live(), bytes);
    }

    #[test]
    #[trace("FR-182-AC-1")]
    fn request_binding_message_uses_the_underlying_public_text() {
        let refusal = HyperSettleRefusal::RequestBinding(
            fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch,
        );
        let message = refusal.to_string();
        assert_eq!(
            message,
            "hyper request binding refused: invalid_runtime_input/invalid-value: replay route or limit differs from admission"
        );
        assert!(!message.contains('{'), "{message}");
        assert!(!message.contains("AdmissionMismatch"), "{message}");
    }
}
