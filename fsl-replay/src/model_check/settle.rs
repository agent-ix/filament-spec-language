// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-127 (ADR-018 V-1, V-4 to V-7, LA-3): the one settlement map from an
//! EN-1 outcome to an FSpec FR-331 terminal record.
//!
//! A `Violated` outcome settles `refuted` only on a replay result (ADR-018
//! SM-7) that reproduced it against the package the run checked: the
//! caller's `replay` (in production [`replay_model_trace`]) supplies the
//! result. A `Holds` outcome settles only through the core's own checker of
//! its closure or component certificate, [`check_closure`] or
//! [`check_components`], which the map runs itself on the outcome's
//! certificate (ADR-018 PC-3, PC-4): accepted is
//! `Proved{basis, Certified}`, unchecked proof steps are
//! `Proved{basis, Uncertified}`, rejected is
//! `Inconclusive(CertificateRejected{rule, at})`, and a stopped check is
//! `Incomplete` with its exact limit or cancellation source.
//! An SMT temporal proof settles through [`settle_smt_proof`], which invokes
//! FR-314's [`check_smt_proof`] only when the outcome carries a certificate.

use filament_semantic_value::catalog::Category;
use fsl_foundation::{
    budget::{OutputAdmission, OutputAdmissionFailure},
    BackendId, RequestIndex,
};
use ix_trace_rs::implements;

use filament_exact::{Cancel, Value, ValueType};

use crate::certificate::closure::{
    check_closure, check_components, check_components_over_stutter_closure, check_protocol_closure,
    check_protocol_components, CertificateRejection, CertificateRequest, ClosureRefusal,
    ProtocolCertificateRequest, TemporalCertificateCheck,
};
use crate::certificate::scc::ProofCertificate;
use crate::certificate::smt::{
    check_smt_proof, validate_smt_proof_basis, SmtProofCheck, SmtProofOutcome,
};
use crate::execute::ReplayRefusal;
use crate::model_check::counterexample::TemporalCounterexample;
use crate::model_check::limits::{ModelCheckLimit, ModelCheckLimits, ReachedLimit};
use crate::model_check::outcome::{MemoryCause, ModelCheckOutcome, ReductionCause, RunStats};
use crate::model_check::replay::{
    no_value_cause, ModelTraceRefusal, ModelTraceReplayResult, ModelTraceSettlement,
    StrongFairnessHint,
};
use crate::proof_result::{
    Certification, IncompleteCause, InconclusiveCause, InstanceBound, MemoryBound,
    MemoryBoundMember, ProofBasis, RecordWarnings, SettlementBasis, SharedCertificateLocus,
    StaleIdentity, StatedInstanceBound, StatedMemoryBound, TerminalRecord, TerminalRecordRefusal,
    TerminalValue, UnavailabilityCause, WeakAccessFailure as OutcomeWeakAccessFailure,
};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::model::ProtocolDefinition;
use fsl_eval::simulation::protocol::{
    live_instance_bound, load_buffering_shapes, package_load_buffering_shapes,
    PackageProtocolProgram, ProtocolRefusal, ProtocolTransition, SubjectMemory, WeakAccessShape,
};
use fsl_eval::simulation::{ExpansionStop, SubjectTransition};

/// The settlement method every EN-1 record states (FR-127).
pub const EXPLICIT_STATE: &str = "explicit-state";

/// The settlement method of an EN-3 induction record (FR-182).
pub const K_INDUCTION: &str = "k-induction";

/// FSpec FR-360's result label.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ResultLabel {
    /// `proved`.
    Proved,
    /// `refuted`.
    Refuted,
    /// `inconclusive`.
    Inconclusive,
    /// `unsupported`.
    Unsupported,
    /// `failed`.
    Failed,
}

impl ResultLabel {
    /// The result's FSpec FR-360 spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Proved => "proved",
            Self::Refuted => "refuted",
            Self::Inconclusive => "inconclusive",
            Self::Unsupported => "unsupported",
            Self::Failed => "failed",
        }
    }

    /// The ADR-013 O-16 category a backend's result settles in (FR-332,
    /// ADR-014 A-5): `proved` is success, `refuted` violation, `inconclusive`
    /// inconclusive, `unsupported` unsupported, `failed` with execution
    /// `resource-incomplete` incomplete, and every other `failed` an
    /// internal failure.
    pub fn category(self, execution: Execution) -> Category {
        match (self, execution) {
            (Self::Proved, _) => Category::Success,
            (Self::Refuted, _) => Category::Violation,
            (Self::Inconclusive, _) => Category::Inconclusive,
            (Self::Unsupported, _) => Category::Unsupported,
            (Self::Failed, Execution::ResourceIncomplete) => Category::Incomplete,
            (Self::Failed, Execution::Completed | Execution::Failed | Execution::Unsupported) => {
                Category::InternalFailure
            }
        }
    }
}

/// The record's execution status.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Execution {
    /// The method completed.
    Completed,
    /// A limit or a cancellation stopped it: `resource-incomplete`.
    ResourceIncomplete,
    /// The tool failed.
    Failed,
    /// The provider does not decide the item: `unsupported` (FSpec FR-241).
    Unsupported,
}

/// The record's truth.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Truth {
    /// The item holds.
    Satisfied,
    /// The item does not hold.
    Violated,
    /// Execution completed and the truth is still pending.
    Pending,
    /// No truth was settled.
    Unavailable,
}

/// A warning on an EN-1 terminal record's `warnings` (FSpec FR-331).
pub type RecordWarning = fsl_foundation::diagnostic::LoadBufferingWarning<ModelTransition>;

/// One EN-1 item's terminal record (FR-127 Outputs). Only the settlement maps
/// of this crate construct one, so a `refuted` record always came from a
/// reproduced replay.
#[derive(Debug)]
#[non_exhaustive]
pub struct ModelCheckRecord<
    T: SubjectTransition = ModelTransition,
    D = crate::RecordedDiagnosticStream,
> {
    /// Structured canonical refusal from the independent certificate checker.
    pub canonical_refusal: Option<fsl_eval::simulation::EncodingRefusal>,
    /// The terminal value.
    pub value: TerminalValue,
    /// Its FSpec FR-360 label.
    pub label: ResultLabel,
    /// Its FSpec FR-243 basis.
    pub basis: SettlementBasis,
    /// The execution status.
    pub execution: Execution,
    /// The truth.
    pub truth: Truth,
    /// The settlement method, optionally naming the selected state constraint.
    pub method: String,
    /// The search horizon a V-5 record states.
    pub depth: Option<u64>,
    /// Each limit of the run with the value it used.
    pub limits: [(ModelCheckLimit, u64); 3],
    /// The limit the run reached, when one stopped it.
    pub limit_reached: Option<ReachedLimit>,
    /// The counterexample a `refuted` record carries.
    pub counterexample: Option<Box<TemporalCounterexample<T>>>,
    /// The strong constraints that would exclude a `refuted` liveness
    /// lasso (FR-133), each a warning diagnostic beside the counterexample.
    /// They are outside it, its replay identity and the obligation
    /// identity, and change no verdict.
    pub hints: Vec<StrongFairnessHint>,
    /// The warnings EN-1's pre-check raised (FR-226): each beside the
    /// value, outside the counterexample, its replay identity and the
    /// obligation identity, and changing no verdict.
    pub warnings: RecordWarnings,
    /// The independently owned diagnostic stream, when generated.
    /// Absence establishes neither completion nor route applicability.
    pub load_buffering_diagnostics: Option<D>,
    /// The native verdict-phase cancellation snapshot, before diagnostics.
    pub(crate) verdict_cancellation: Option<fsl_foundation::budget::VerdictCancellation>,
    /// The memory bound the run used and whether it was reached (ADR-025
    /// MB-2, FR-225); `None` for a subject whose memory model has no bound,
    /// such as one under `sc`.
    pub memory_bound: Option<StatedMemoryBound>,
    /// The instance bound the run used and whether it was reached (ADR-027
    /// AE-4, FR-209); `None` for a protocol that does not activate `on each`
    /// and for a model subject.
    pub instance_bound: Option<StatedInstanceBound>,
    /// The run's exploration counts (FR-621 `exploration`); `None` for a
    /// record no explicit-state run produced.
    pub exploration: Option<RunStats>,
    /// The qualified-core checker that accepted the proof's certificate
    /// (FR-282), present exactly on a `proved` record whose certificate a
    /// core checker accepted.
    pub checker: Option<CertificateChecker>,
}

/// A borrowed view of the original model-check outcome retained by a
/// [`SettledModelCheck`].
#[cfg(feature = "test-support")]
#[derive(Debug)]
pub enum ModelCheckOutcomeView<'a, T: SubjectTransition = ModelTransition> {
    /// The original proof certificate and run counts.
    Holds {
        /// The certificate checked during settlement.
        certificate: &'a ProofCertificate,
        /// The original run counts.
        stats: &'a RunStats,
    },
    /// The original violated witness and run counts.
    Violated {
        /// The original counterexample.
        counterexample: &'a TemporalCounterexample<T>,
        /// The original run counts.
        stats: &'a RunStats,
    },
}

/// The record and source custody for a retained model-check settlement.
///
/// The source stays in one owner: a reproduced counterexample is held by the
/// record, while a non-reproduced counterexample and a proof certificate stay
/// in the source slot. [`into_source`](Self::into_source) restores the original
/// outcome by moving its native fields without cloning or allocating. Outcomes
/// other than `Holds` and `Violated` do not have a retained source.
#[cfg(feature = "test-support")]
#[must_use = "the holder retains the original model-check source"]
#[derive(Debug)]
pub struct SettledModelCheck<
    T: SubjectTransition = ModelTransition,
    D = crate::RecordedDiagnosticStream,
> {
    inner: SettlementProduct<T, D>,
}

#[cfg(feature = "test-support")]
impl<T: SubjectTransition, D> SettledModelCheck<T, D> {
    /// Borrow the settled record.
    pub fn record(&self) -> &ModelCheckRecord<T, D> {
        &self.inner.record
    }

    /// Borrow the complete original source fields from their current owner.
    pub fn original_view(&self) -> Option<ModelCheckOutcomeView<'_, T>> {
        match &self.inner.source {
            RetainedModelCheckSource::Holds { certificate, stats } => {
                Some(ModelCheckOutcomeView::Holds { certificate, stats })
            }
            RetainedModelCheckSource::ViolatedInRecord { stats } => self
                .inner
                .record
                .counterexample
                .as_deref()
                .map(|counterexample| ModelCheckOutcomeView::Violated {
                    counterexample,
                    stats,
                }),
            RetainedModelCheckSource::ViolatedInSource {
                counterexample,
                stats,
            } => Some(ModelCheckOutcomeView::Violated {
                counterexample,
                stats,
            }),
            RetainedModelCheckSource::Unavailable => None,
        }
    }

    /// Consume the holder and restore the original Holds or Violated outcome.
    pub fn into_source(self) -> Option<ModelCheckOutcome<T>> {
        let SettlementProduct { mut record, source } = self.inner;
        match source {
            RetainedModelCheckSource::Holds { certificate, stats } => {
                Some(ModelCheckOutcome::Holds { certificate, stats })
            }
            RetainedModelCheckSource::ViolatedInRecord { stats } => record
                .counterexample
                .take()
                .map(|counterexample| ModelCheckOutcome::Violated {
                    counterexample,
                    stats,
                }),
            RetainedModelCheckSource::ViolatedInSource {
                counterexample,
                stats,
            } => Some(ModelCheckOutcome::Violated {
                counterexample,
                stats,
            }),
            RetainedModelCheckSource::Unavailable => None,
        }
    }
}

#[derive(Debug)]
struct SettlementProduct<T: SubjectTransition, D = crate::RecordedDiagnosticStream> {
    record: ModelCheckRecord<T, D>,
    source: RetainedModelCheckSource<T>,
}

#[derive(Debug)]
enum RetainedModelCheckSource<T: SubjectTransition> {
    Holds {
        certificate: ProofCertificate,
        stats: RunStats,
    },
    ViolatedInRecord {
        stats: RunStats,
    },
    ViolatedInSource {
        counterexample: Box<TemporalCounterexample<T>>,
        stats: RunStats,
    },
    Unavailable,
}

impl<T: SubjectTransition, D> SettlementProduct<T, D> {
    fn into_record(self) -> ModelCheckRecord<T, D> {
        self.record
    }

    fn clear_counterexample(&mut self) {
        let source = std::mem::replace(&mut self.source, RetainedModelCheckSource::Unavailable);
        self.source = match source {
            RetainedModelCheckSource::ViolatedInRecord { stats } => {
                self.record.counterexample.take().map_or(
                    RetainedModelCheckSource::Unavailable,
                    |counterexample| RetainedModelCheckSource::ViolatedInSource {
                        counterexample,
                        stats,
                    },
                )
            }
            source => {
                self.record.counterexample = None;
                source
            }
        };
    }
}

/// A model-check settlement failure that preserves either the native stop or
/// the complete certificate rejection when request-owned retention is refused.
#[derive(Debug, thiserror::Error)]
pub enum ModelCheckSettlementError {
    /// Native certificate construction stopped before the terminal record.
    #[error("native certificate construction stopped: {0:?}")]
    NativeConstruction(ExpansionStop),
    /// The original rejection, including its rule and typed locus, could not
    /// be retained under the request's output owner.
    #[error("request output admission refused certificate locus retention: {failure:?}")]
    OutputAdmission {
        /// The original typed rejection returned with its locus intact.
        rejection: CertificateRejection,
        /// The original typed output-admission denial.
        failure: OutputAdmissionFailure,
    },
    /// The original refinement replay result could not be retained under the
    /// request's output owner.
    #[error("request output admission refused refinement replay retention: {failure:?}")]
    ReplayRetention {
        /// The original replay settlement returned unchanged on denial.
        original: crate::model_check::refinement_replay::RefinementTraceSettlement,
        /// The original typed output-admission denial.
        failure: OutputAdmissionFailure,
    },
    /// Replay could not materialize its request-owned output and did not
    /// produce a terminal result.
    #[error("replay output materialization failed: {0}")]
    ReplayMaterialization(ReplayRefusal),
    /// The shared run-end record could not be retained under the request owner.
    #[error("request output admission refused run-end retention: {failure:?}")]
    RunEndAdmission {
        /// The original typed output-admission denial.
        failure: OutputAdmissionFailure,
    },
}

impl ModelCheckSettlementError {
    /// Borrow the native replay refusal whose output materialization prevented
    /// settlement, when one did.
    pub fn replay_refusal(&self) -> Option<&ReplayRefusal> {
        match self {
            Self::ReplayMaterialization(refusal) => Some(refusal),
            Self::NativeConstruction(_)
            | Self::OutputAdmission { .. }
            | Self::ReplayRetention { .. }
            | Self::RunEndAdmission { .. } => None,
        }
    }

    /// Borrow the output-admission failure, when settlement stopped because
    /// retained output could not be admitted.
    pub fn admission_failure(&self) -> Option<&OutputAdmissionFailure> {
        match self {
            Self::OutputAdmission { failure, .. }
            | Self::ReplayRetention { failure, .. }
            | Self::RunEndAdmission { failure } => Some(failure),
            Self::ReplayMaterialization(refusal) => refusal.output_admission_failure(),
            Self::NativeConstruction(_) => None,
        }
    }

    /// The original host-allocation request, when settlement preserved one.
    pub fn native_allocation_requested(&self) -> Option<usize> {
        match self {
            Self::NativeConstruction(stop) => stop.allocation_requested,
            Self::ReplayMaterialization(
                ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested },
            ) => Some(*requested),
            Self::ReplayMaterialization(refusal) => refusal.native_allocation_requested(),
            Self::OutputAdmission { .. }
            | Self::ReplayRetention { .. }
            | Self::RunEndAdmission { .. } => None,
        }
    }
}

impl From<ExpansionStop> for ModelCheckSettlementError {
    fn from(stop: ExpansionStop) -> Self {
        Self::NativeConstruction(stop)
    }
}

impl<T: SubjectTransition, D> ModelCheckRecord<T, D> {
    /// Consume a settlement when only its terminal value remains relevant.
    pub(crate) fn into_value(self) -> TerminalValue {
        self.value
    }

    /// Move this diagnostic field into an already prepared terminal record.
    /// Return this model record with the field absent, the target owning the
    /// original field, and the target's previous field. All verdict and evidence
    /// fields stay in their original holders. This move allocates nothing and
    /// does not establish that the two supplied records describe the same run.
    /// The caller prepares the terminal record through the ordinary settlement
    /// route before diagnostic production can stop.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    #[must_use]
    pub fn move_load_buffering_diagnostics_to_terminal<E>(
        self,
        terminal: crate::TerminalRecord<E>,
    ) -> (ModelCheckRecord<T>, crate::TerminalRecord<D>, Option<E>) {
        let mut diagnostic = None;
        let model = match self.try_map_load_buffering_diagnostics(|original| {
            diagnostic = original;
            Ok::<_, (Option<D>, core::convert::Infallible)>(None::<crate::RecordedDiagnosticStream>)
        }) {
            Ok(model) => model,
            Err((_, never)) => match never {},
        };
        let mut previous = None;
        let terminal = match terminal.try_map_load_buffering_diagnostics(|original| {
            previous = original;
            Ok::<_, (Option<E>, core::convert::Infallible)>(diagnostic)
        }) {
            Ok(terminal) => terminal,
            Err((_, never)) => match never {},
        };
        (model, terminal, previous)
    }

    /// Convert the independently owned diagnostic field while moving all verdict
    /// and evidence fields unchanged. On refusal, return this original holder
    /// and the converter's original failure; no pair, point or cause is copied.
    /// The converter retains its own admission policy. This transfer allocates
    /// nothing and supplies no diagnostic completion or provenance authority.
    ///
    /// # Errors
    /// The converter returns the original diagnostic field and failure by move.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    #[allow(
        clippy::result_large_err,
        reason = "Return the original native holder by move without allocating after a diagnostic denial"
    )]
    pub fn try_map_load_buffering_diagnostics<E, F>(
        self,
        convert: impl FnOnce(Option<D>) -> Result<Option<E>, (Option<D>, F)>,
    ) -> Result<ModelCheckRecord<T, E>, (Self, F)> {
        let Self {
            canonical_refusal,
            value,
            label,
            basis,
            execution,
            truth,
            method,
            depth,
            limits,
            limit_reached,
            counterexample,
            hints,
            warnings,
            load_buffering_diagnostics,
            verdict_cancellation,
            memory_bound,
            instance_bound,
            exploration,
            checker,
        } = self;
        match convert(load_buffering_diagnostics) {
            Ok(load_buffering_diagnostics) => Ok(ModelCheckRecord {
                canonical_refusal,
                value,
                label,
                basis,
                execution,
                truth,
                method,
                depth,
                limits,
                limit_reached,
                counterexample,
                hints,
                warnings,
                load_buffering_diagnostics,
                verdict_cancellation,
                memory_bound,
                instance_bound,
                exploration,
                checker,
            }),
            Err((load_buffering_diagnostics, original)) => Err((
                Self {
                    canonical_refusal,
                    value,
                    label,
                    basis,
                    execution,
                    truth,
                    method,
                    depth,
                    limits,
                    limit_reached,
                    counterexample,
                    hints,
                    warnings,
                    load_buffering_diagnostics,
                    verdict_cancellation,
                    memory_bound,
                    instance_bound,
                    exploration,
                    checker,
                },
                original,
            )),
        }
    }
}

/// A model record could not be split into its terminal and native views.
#[derive(Debug)]
pub enum ModelCheckTerminalRetentionError<T: SubjectTransition> {
    /// The original record's refuted result has no reproduced counterexample.
    Terminal {
        /// The unchanged record that failed validation.
        original: ModelCheckRecord<T>,
        /// The typed terminal-record refusal.
        refusal: TerminalRecordRefusal,
    },
    /// The request owner refused the value's shared-storage materialization.
    OutputAdmission {
        /// The original record restored with its original value.
        original: ModelCheckRecord<T>,
        /// The original typed output-admission failure.
        failure: OutputAdmissionFailure,
    },
}

/// A qualified-core certificate checker of an EN-1 proof (FR-282).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CertificateChecker {
    /// The independent hyper product-closure and component checker.
    ProductClosure,
    /// The EN-1 closure checker of a safety claim (ADR-018 PC-3).
    Closure,
    /// The SCC and ranking checker of a liveness claim (ADR-018 PC-4).
    Component,
    /// The EN-6 FR-245 zone-certificate checker.
    Zone,
    /// The EN-5 probability-certificate checker (FR-201).
    ProbabilityCertificate,
    /// The FR-314 Alethe checker of an SMT temporal proof.
    SmtProof,
}

impl CertificateChecker {
    /// The checker's FR-621 `certificate.checker` spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ProductClosure => "product-closure",
            Self::Closure => "en-1-closure",
            Self::Component => "scc-ranking",
            Self::Zone => "zone-certificate",
            Self::ProbabilityCertificate => "probability-certificate",
            Self::SmtProof => "smt-proof",
        }
    }
}

impl<T: SubjectTransition> ModelCheckRecord<T> {
    /// The request cancellation captured before late diagnostic work, when
    /// this settlement has a separate diagnostic phase.
    #[implements("FR-226-AC-13")]
    pub fn verdict_cancellation(&self) -> Option<fsl_foundation::budget::VerdictCancellation> {
        self.verdict_cancellation
    }

    /// Enforce genuine verdict-phase cancellation while moving its independent
    /// diagnostics. This performs no replay, point projection or pair copy.
    #[implements("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-82")]
    pub fn into_cancelled_terminal(
        self,
        request_index: RequestIndex,
        backend: BackendId,
        source: filament_exact::CancelCause,
    ) -> TerminalRecord {
        let mut terminal = TerminalRecord::incomplete(
            request_index,
            backend,
            IncompleteCause::Cancelled { source },
        );
        if let Some(snapshot) = self.verdict_cancellation {
            terminal = terminal.with_verdict_cancellation(snapshot);
        }
        if let Some(stream) = self.load_buffering_diagnostics {
            terminal = terminal.with_load_buffering_diagnostics(stream);
        }
        terminal
    }

    /// Split the terminal's value from this source record under `output_owner`.
    /// The terminal receives one admitted value handle; the returned native
    /// record keeps its metadata and the sibling handle. Its diagnostics name
    /// the terminal through `diagnostic_link`, while the original diagnostic
    /// stream moves only to the terminal. Load-buffering warnings share one
    /// source admitted with the terminal value; other warnings keep their
    /// existing owned projection.
    ///
    /// # Errors
    /// Returns the original record and typed failure if its refuted value
    /// lacks reproduced evidence or the request owner refuses shared storage.
    #[implements("FR-226-AC-6", "FR-226-AC-13", "FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Return the original model record unchanged on validation or output admission failure"
    )]
    pub fn into_terminal_retaining<DLink>(
        mut self,
        request_index: RequestIndex,
        backend: BackendId,
        output_owner: &mut OutputAdmission,
        diagnostic_link: impl FnOnce(Option<&crate::RecordedDiagnosticStream>) -> Option<DLink>,
    ) -> Result<(TerminalRecord, ModelCheckRecord<T, DLink>), ModelCheckTerminalRetentionError<T>>
    {
        if matches!(self.value.native_value(), TerminalValue::Refuted)
            && self.counterexample.is_none()
        {
            return Err(ModelCheckTerminalRetentionError::Terminal {
                original: self,
                refusal: TerminalRecordRefusal::RefutedWithoutCounterexample,
            });
        }

        let (native_warnings, record_value, terminal_value, retained_warnings) =
            match self.warnings.try_split_with_value(self.value, output_owner) {
                Ok(parts) => parts,
                Err((warnings, value, failure)) => {
                    return Err(ModelCheckTerminalRetentionError::OutputAdmission {
                        original: Self {
                            warnings,
                            value,
                            ..self
                        },
                        failure,
                    });
                }
            };
        self.warnings = native_warnings;
        self.value = record_value;
        let diagnostic_link = diagnostic_link(self.load_buffering_diagnostics.as_ref());
        let Self {
            canonical_refusal,
            value,
            label,
            basis,
            execution,
            truth,
            method,
            depth,
            limits,
            limit_reached,
            counterexample,
            hints,
            warnings,
            load_buffering_diagnostics,
            verdict_cancellation,
            memory_bound,
            instance_bound,
            exploration,
            checker,
        } = self;

        let terminal = TerminalRecord::with_backend(request_index, backend, terminal_value);
        let mut terminal = match retained_warnings {
            Some(source) => terminal.with_retained_warnings(source),
            None => terminal,
        };
        if let Some(snapshot) = &verdict_cancellation {
            terminal = terminal.with_verdict_cancellation(*snapshot);
        }
        if let Some(stream) = load_buffering_diagnostics {
            terminal = terminal.with_load_buffering_diagnostics(stream);
        }

        Ok((
            terminal,
            ModelCheckRecord {
                canonical_refusal,
                value,
                label,
                basis,
                execution,
                truth,
                method,
                depth,
                limits,
                limit_reached,
                counterexample,
                hints,
                warnings,
                load_buffering_diagnostics: diagnostic_link,
                verdict_cancellation,
                memory_bound,
                instance_bound,
                exploration,
                checker,
            },
        ))
    }

    /// This record as the FR-331 terminal record of the item at
    /// `request_index`, produced by `backend` (FR-280, FR-281). Its
    /// counterexample stays on this record: the terminal record carries the
    /// value alone.
    ///
    /// # Errors
    ///
    /// [`TerminalRecordRefusal::RefutedWithoutCounterexample`] for a
    /// `refuted` value with no counterexample: the settlement keeps one only
    /// when replay reproduced it.
    #[implements("FR-226-AC-6")]
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    pub fn into_terminal(
        self,
        request_index: RequestIndex,
        backend: BackendId,
    ) -> Result<TerminalRecord, TerminalRecordRefusal> {
        let Self {
            value,
            counterexample,
            verdict_cancellation,
            load_buffering_diagnostics,
            warnings,
            ..
        } = self;
        let terminal = TerminalRecord::of_model_settlement(
            request_index,
            backend,
            value,
            counterexample.as_deref(),
        )?;
        let terminal = warnings.attach_to_terminal(terminal);
        let terminal = match verdict_cancellation {
            Some(snapshot) => terminal.with_verdict_cancellation(snapshot),
            None => terminal,
        };
        if let Some(stream) = load_buffering_diagnostics {
            return Ok(terminal.with_load_buffering_diagnostics(stream));
        }
        Ok(terminal)
    }
}

impl<T: SubjectTransition, D> ModelCheckRecord<T, D> {
    /// Split this record's terminal value under the request owner and return
    /// the admitted handle for its terminal row. The native record keeps the
    /// sibling handle and all of its replay evidence.
    ///
    /// # Errors
    /// Returns the original owner refusal without changing this record.
    pub fn to_terminal_with_owner(
        &mut self,
        request_index: RequestIndex,
        backend: BackendId,
        output_owner: &mut OutputAdmission,
    ) -> Result<TerminalRecord, OutputAdmissionFailure> {
        let original = std::mem::replace(&mut self.value, TerminalValue::Failed);
        let (terminal_value, record_value) = match original.try_split_for_retention(output_owner) {
            Ok(values) => values,
            Err((value, failure)) => {
                self.value = value;
                return Err(failure);
            }
        };
        self.value = record_value;
        let mut terminal = TerminalRecord::with_backend(request_index, backend, terminal_value);
        if let Some(snapshot) = self.verdict_cancellation {
            terminal = terminal.with_verdict_cancellation(snapshot);
        }
        Ok(terminal)
    }
}

/// FR-127: settle `outcome`, a run under `limits`, as one terminal record. A
/// `Holds` outcome settles only after its certificate is checked for `certificate` under `limits` and `cancel`:
/// a closure by [`check_closure`], a component certificate (a liveness proof)
/// by [`check_components`], and a closure offered for a TP-4 clause is
/// refused, which settles `failed`; a refused check settles
/// `inconclusive` by `NoInstance` or `NoInitialState` and `failed`
/// otherwise, `clause-root-unresolved` among the causes. A `Violated` outcome's
/// counterexample is handed to `replay` (FR-128) and settles by its result:
/// reproduced is `Refuted`; a disagreement is `Inconclusive(ReplayParity)`; a refusal is
/// `Inconclusive(ReplayRefused)`, except an internal fault, which is
/// `Failed`.
///
/// [`replay_model_trace`]: crate::model_check::replay::replay_model_trace
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed locus and output-owner denial before publishing a terminal record; a
/// configured limit keeps its existing settlement rule.
#[implements("FR-259-AC-7")]
pub fn settle_model_check(
    outcome: ModelCheckOutcome,
    limits: &ModelCheckLimits,
    certificate: &CertificateRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelCheckRecord, ModelCheckSettlementError> {
    settle_model_check_product(outcome, limits, certificate, output_owner, cancel, replay)
        .map_err(|(_, error)| error)
        .map(SettlementProduct::into_record)
}

/// Settle a model outcome while retaining its original Holds or Violated
/// source for inspection and a later settlement.
///
/// This uses the same checker and row machine as [`settle_model_check`]. The
/// holder returns the original proof certificate or witness after the caller
/// inspects the record. On failure, the error pair contains the untouched
/// outcome and the original typed settlement error.
///
/// # Errors
///
/// Returns the original outcome with the typed settlement error when checking,
/// replay, or request-owned output admission fails.
#[cfg(feature = "test-support")]
pub fn settle_model_check_with_source(
    outcome: ModelCheckOutcome,
    limits: &ModelCheckLimits,
    certificate: &CertificateRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<SettledModelCheck, (ModelCheckOutcome, ModelCheckSettlementError)> {
    settle_model_check_product(outcome, limits, certificate, output_owner, cancel, replay)
        .map(|inner| SettledModelCheck { inner })
}

fn settle_model_check_product(
    outcome: ModelCheckOutcome,
    limits: &ModelCheckLimits,
    certificate: &CertificateRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<SettlementProduct<ModelTransition>, (ModelCheckOutcome, ModelCheckSettlementError)> {
    settle_with_source(
        outcome,
        limits,
        output_owner,
        |proof, output_owner| match proof {
            ProofCertificate::Closure(closure) => Row::of_check(
                check_closure(certificate, closure, limits, cancel),
                || {
                    Ok(Row::proved(
                        ProofBasis::Exhaustive,
                        SettlementBasis::ClosedScope,
                    ))
                },
                output_owner,
            ),
            ProofCertificate::Component(components) => Row::of_check(
                check_components(certificate, components, limits, cancel),
                || {
                    Ok(Row::proved(
                        ProofBasis::Exhaustive,
                        SettlementBasis::ClosedScope,
                    ))
                },
                output_owner,
            ),
        },
        replay,
    )
}

/// Settle an SMT backend's temporal proof through FR-314. A missing
/// certificate still requires an admissible bounded-complete horizon, then
/// settles Uncertified without invoking the checker or spending its limits.
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed locus and output-owner denial before publishing a terminal record; a
/// configured limit keeps its existing settlement rule.
#[implements("FR-259-AC-7")]
pub fn settle_smt_proof(
    request: &CertificateRequest<'_>,
    outcome: &SmtProofOutcome,
    limits: &crate::CertificateCheckLimits,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<TerminalValue, ModelCheckSettlementError> {
    settle_smt_proof_with_evidence(request, outcome, None, limits, output_owner, cancel)
        .map(|settlement| settlement.value)
}

/// The terminal result and FR-621 checker evidence of an SMT proof settlement.
///
/// `checker` is present only when FR-314 verified the supplied certificate.
#[must_use = "the settlement carries the FR-621 checker evidence"]
#[derive(Debug)]
pub struct SmtProofSettlement {
    /// The FR-331 terminal result.
    value: TerminalValue,
    /// The qualified-core checker that accepted the certificate, if any.
    checker: Option<CertificateChecker>,
    /// The domain-separated digests of the canonical queries FR-314 checked.
    query_digests: Option<Vec<[u8; 32]>>,
    /// The SMT backend's cross-check run CG handed beside the outcome
    /// (FR-290-AC-16); `None` when CG handed none.
    cross_check: Option<crate::CrossCheckRun>,
}

impl SmtProofSettlement {
    /// Consume the settlement into its terminal result and retained proof evidence.
    #[implements("FR-290-AC-16", "FR-290-AC-17")]
    #[must_use]
    pub fn into_parts(
        self,
    ) -> (
        TerminalValue,
        Option<CertificateChecker>,
        Option<Vec<[u8; 32]>>,
        Option<crate::CrossCheckRun>,
    ) {
        (
            self.value,
            self.checker,
            self.query_digests,
            self.cross_check,
        )
    }

    /// The cross-check run CG handed beside the outcome, for FR-290's table.
    #[must_use]
    pub fn cross_check(&self) -> Option<&crate::CrossCheckRun> {
        self.cross_check.as_ref()
    }

    /// The native FR-331 terminal result, borrowing through any shared storage.
    #[must_use]
    pub fn value(&self) -> &TerminalValue {
        self.value.native_value()
    }

    /// The qualified-core checker that accepted the certificate, if any.
    #[must_use]
    pub const fn checker(&self) -> Option<CertificateChecker> {
        self.checker
    }

    /// The query digests accepted by FR-314, in certificate order.
    #[must_use]
    pub fn query_digests(&self) -> Option<&[[u8; 32]]> {
        self.query_digests.as_deref()
    }
}

/// SHA-256 digest for a canonical FR-315 query, domain-separated from other
/// uses of the digest type.
#[must_use]
pub fn smt_query_digest(query: &[u8]) -> [u8; 32] {
    use sha2::Digest;

    let mut digest = sha2::Sha256::new();
    digest.update(b"FSL-FR315-SMT-QUERY\0");
    digest.update(query);
    digest.finalize().into()
}

/// Settle an SMT proof and retain the FR-621 checker evidence for its writer.
///
/// This is the production entry point for callers that write an FR-621 item:
/// it runs FR-314 once, keeping CG's `cross_check` run for FR-290's table and returning the settled terminal and the checker identity
/// only when that check accepted the certificate.
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed rejection and output-owner denial before publishing a terminal
/// record; a configured limit keeps its existing settlement rule.
#[implements("FR-290-AC-16")]
#[implements("FR-259-AC-7")]
pub fn settle_smt_proof_with_evidence(
    request: &CertificateRequest<'_>,
    outcome: &SmtProofOutcome,
    cross_check: Option<crate::CrossCheckRun>,
    limits: &crate::CertificateCheckLimits,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<SmtProofSettlement, ModelCheckSettlementError> {
    let basis = outcome.basis.proof_basis();
    if let Err(rejection) = validate_smt_proof_basis(request, &outcome.basis) {
        return Ok(SmtProofSettlement {
            value: Row::of_smt_check(Err(rejection), basis, output_owner)?.value,
            checker: None,
            query_digests: None,
            cross_check,
        });
    }
    let Some(certificate) = &outcome.certificate else {
        return Ok(SmtProofSettlement {
            value: TerminalValue::Proved {
                basis,
                certification: Certification::Uncertified,
            },
            checker: None,
            query_digests: None,
            cross_check,
        });
    };
    let check = check_smt_proof(request, &outcome.basis, certificate, limits, cancel);
    let checker =
        matches!(&check, Ok(SmtProofCheck::Verified)).then_some(CertificateChecker::SmtProof);
    let query_digests = checker.map(|_| match certificate {
        crate::SmtProofCertificate::BoundedComplete { unrolling, .. } => {
            vec![crate::smt_query_digest(&unrolling.query)]
        }
        crate::SmtProofCertificate::Inductive { base, step, .. } => vec![
            crate::smt_query_digest(&base.query),
            crate::smt_query_digest(&step.query),
        ],
    });
    Ok(SmtProofSettlement {
        value: Row::of_smt_check(check, basis, output_owner)?.value,
        checker,
        query_digests,
        cross_check,
    })
}

/// [`settle_model_check`] for an outcome of EN-1's run over the item's
/// stutter closure (FSpec FR-380): a liveness proof's component certificate is
/// checked over the same closure the run explored, so a `certified` proof is
/// one the core checked for the claimed property.
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed rejection and output-owner denial before publishing a terminal
/// record; a configured limit keeps its existing settlement rule.
#[implements("FR-259-AC-7")]
pub fn settle_model_check_over_stutter_closure(
    outcome: ModelCheckOutcome,
    limits: &ModelCheckLimits,
    certificate: &CertificateRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelCheckRecord, ModelCheckSettlementError> {
    settle(
        outcome,
        limits,
        output_owner,
        |proof, output_owner| match proof {
            ProofCertificate::Closure(closure) => Row::of_check(
                check_closure(certificate, closure, limits, cancel),
                || {
                    Ok(Row::proved(
                        ProofBasis::Exhaustive,
                        SettlementBasis::ClosedScope,
                    ))
                },
                output_owner,
            ),
            ProofCertificate::Component(components) => Row::of_check(
                check_components_over_stutter_closure(certificate, components, limits, cancel),
                || {
                    Ok(Row::proved(
                        ProofBasis::Exhaustive,
                        SettlementBasis::ClosedScope,
                    ))
                },
                output_owner,
            ),
        },
        replay,
    )
}

/// FR-215 and FR-217 (ADR-027 TS-6, PX-1): [`settle_model_check`]'s one
/// settlement map over an outcome of a protocol subject. A `Holds` outcome's
/// certificate is checked over `certificate` by [`check_protocol_closure`] (a
/// closure) or [`check_protocol_components`] (a component certificate, the
/// only proof of a TP-4 clause);
/// a `Violated` outcome's counterexample is handed to `replay` (in
/// production [`replay_protocol_trace`]).
///
/// [`replay_protocol_trace`]: crate::model_check::replay::replay_protocol_trace
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed rejection and output-owner denial before publishing a terminal
/// record; a configured limit keeps its existing settlement rule.
#[implements("FR-226-AC-13")]
#[implements("FR-1048-AC-5")]
#[implements("FR-226-AC-9")]
#[implements("FR-259-AC-7")]
pub fn settle_protocol_check(
    outcome: ModelCheckOutcome<ProtocolTransition>,
    limits: &ModelCheckLimits,
    certificate: &ProtocolCertificateRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample<ProtocolTransition>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelCheckRecord<ProtocolTransition>, ModelCheckSettlementError> {
    settle_protocol_check_using(
        outcome,
        limits,
        certificate,
        output_owner,
        cancel,
        replay,
        true,
    )
}

/// Settle a protocol outcome while retaining its original Holds or Violated
/// source for inspection and a later settlement.
///
/// This uses the same protocol checks, row mapper, diagnostic policy, output
/// owner, cancellation token, and replay callback as [`settle_protocol_check`].
/// On failure, the error pair returns the untouched protocol outcome and the
/// original typed settlement error.
///
/// # Errors
///
/// Returns the original protocol outcome with the typed settlement error when
/// checking, replay, or request-owned output admission fails.
#[cfg(feature = "test-support")]
pub fn settle_protocol_check_with_source(
    outcome: ModelCheckOutcome<ProtocolTransition>,
    limits: &ModelCheckLimits,
    certificate: &ProtocolCertificateRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample<ProtocolTransition>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<
    SettledModelCheck<ProtocolTransition>,
    (
        ModelCheckOutcome<ProtocolTransition>,
        ModelCheckSettlementError,
    ),
> {
    settle_protocol_check_product(
        outcome,
        limits,
        certificate,
        output_owner,
        cancel,
        replay,
        true,
    )
    .map(|inner| SettledModelCheck { inner })
}

/// Settle the original semantic verdict before the actual native diagnostic
/// producer consumes its retained protocol system. This shares the ordinary
/// settlement core but does not reconstruct a second model to collect warnings.
/// The caller must run the real producer and retain its Complete/Incomplete
/// stream; an absent field here is pending production, not completion evidence.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
#[implements("FR-259-AC-7")]
pub fn settle_protocol_verdict_before_diagnostics(
    outcome: ModelCheckOutcome<ProtocolTransition>,
    limits: &ModelCheckLimits,
    certificate: &ProtocolCertificateRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample<ProtocolTransition>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelCheckRecord<ProtocolTransition>, ModelCheckSettlementError> {
    settle_protocol_check_using(
        outcome,
        limits,
        certificate,
        output_owner,
        cancel,
        replay,
        false,
    )
}

#[implements("FR-226-AC-13")]
fn settle_protocol_check_using(
    outcome: ModelCheckOutcome<ProtocolTransition>,
    limits: &ModelCheckLimits,
    certificate: &ProtocolCertificateRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample<ProtocolTransition>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
    legacy_warnings: bool,
) -> Result<ModelCheckRecord<ProtocolTransition>, ModelCheckSettlementError> {
    settle_protocol_check_product(
        outcome,
        limits,
        certificate,
        output_owner,
        cancel,
        replay,
        legacy_warnings,
    )
    .map_err(|(_, error)| error)
    .map(SettlementProduct::into_record)
}

fn settle_protocol_check_product(
    outcome: ModelCheckOutcome<ProtocolTransition>,
    limits: &ModelCheckLimits,
    certificate: &ProtocolCertificateRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample<ProtocolTransition>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
    legacy_warnings: bool,
) -> Result<
    SettlementProduct<ProtocolTransition>,
    (
        ModelCheckOutcome<ProtocolTransition>,
        ModelCheckSettlementError,
    ),
> {
    let stopped = matches!(
        &outcome,
        ModelCheckOutcome::Stopped { .. } | ModelCheckOutcome::StoppedShared { .. }
    );
    let stats = outcome.stats();
    let mut product = settle_with_source(
        outcome,
        limits,
        output_owner,
        |proof, output_owner| match proof {
            ProofCertificate::Closure(closure) => Row::of_check(
                check_protocol_closure(certificate, closure, limits, cancel),
                || {
                    Ok(Row::proved(
                        ProofBasis::Exhaustive,
                        SettlementBasis::ClosedScope,
                    ))
                },
                output_owner,
            ),
            ProofCertificate::Component(components) => Row::of_check(
                check_protocol_components(certificate, components, limits, cancel),
                || {
                    Ok(Row::proved(
                        ProofBasis::Exhaustive,
                        SettlementBasis::ClosedScope,
                    ))
                },
                output_owner,
            ),
        },
        replay,
    )?;
    product.record.verdict_cancellation =
        Some(fsl_foundation::budget::VerdictCancellation::capture(cancel));
    let bound = match SubjectMemory::of(
        &certificate.subject.memory,
        certificate.max_store_buffer,
        certificate.max_messages,
    ) {
        SubjectMemory::Sc => certificate
            .subject
            .model
            .simulation()
            .input
            .protocol_definition(&certificate.subject.protocol)
            .is_some_and(|definition| match definition {
                ProtocolDefinition::Source(protocol) => !protocol.channels.is_empty(),
                ProtocolDefinition::Package(form) => !form.channels.is_empty(),
            })
            .then_some(MemoryBound {
                member: MemoryBoundMember::MaxMessages,
                value: certificate
                    .max_messages
                    .unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND),
            }),
        SubjectMemory::Tso(tso) => Some(MemoryBound {
            member: MemoryBoundMember::MaxStoreBuffer,
            value: tso.max_store_buffer(),
        }),
        SubjectMemory::Ra(ra) => Some(MemoryBound {
            member: MemoryBoundMember::MaxMessages,
            value: ra.max_messages(),
        }),
    };
    if legacy_warnings {
        match load_buffering_warnings(&crate::certificate::subject::protocol_subject(
            &certificate.subject,
        )) {
            Ok(warnings) => product.record.warnings = warnings.into(),
            // FR-220, FR-126: the pre-check stopped on the budget the run's own
            // construction stopped on, before any state was explored. It decided
            // no shared location, so FR-226 has no shape to warn of, and the
            // record is the run's `Stopped`.
            Err(Some(_)) if stopped => {}
            Err(_) => {
                // The pre-check could not classify a subject the run explored:
                // an internal fault, so the item fails rather than settle
                // without the warnings it owes.
                let failed = Row::failed();
                product.clear_counterexample();
                product.record.value = failed.value;
                product.record.label = failed.label;
                product.record.basis = failed.basis;
                product.record.execution = failed.execution;
                product.record.truth = failed.truth;
                product.record.limit_reached = failed.limit_reached;
                product.record.hints = Vec::new();
            }
        }
    }
    product.record.memory_bound = bound.map(|bound| StatedMemoryBound {
        bound,
        // Reached whenever a memory-bound step was cut. `max_messages` also
        // records channel cuts separately from RA message cuts.
        reached: stats.bound_limited > 0
            || (bound.member == MemoryBoundMember::MaxMessages && stats.message_bound_limited > 0)
            || matches!(
                product.record.value.native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::MemoryBoundReached { .. })
            ),
    });
    // ADR-027 AE-4: every verdict over an `on each` protocol states the
    // instance bound it ran under and whether a state of the run reached it,
    // by the engine's run, whatever it settled, or by the closure checker's
    // re-expansion.
    let input = &certificate.subject.model.simulation().input;
    let on_each = input
        .protocol_definition(&certificate.subject.protocol)
        .is_some_and(|definition| input.protocol_activates_on_each(&definition));
    product.record.instance_bound = on_each.then(|| StatedInstanceBound {
        bound: InstanceBound {
            value: live_instance_bound(certificate.max_live_instances),
        },
        reached: stats.instance_limited > 0
            || matches!(
                product.record.value.native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::InstanceBoundReached { .. })
            ),
    });
    Ok(product)
}

/// FR-226: EN-1's pre-check warnings for `subject`, one per load-buffering
/// shape of a `parallel` resolved to `ra`.
///
/// # Errors
///
/// The stop when the pre-check stops on a budget (FR-220), and `None` when
/// it cannot classify the subject otherwise, which the run already did.
fn load_buffering_warnings(
    subject: &ProtocolSubject<'_>,
) -> Result<Vec<RecordWarning>, Option<ExpansionStop>> {
    let model = ModelSystem::new(subject.model.simulation.clone()).map_err(|_| None)?;
    let input = &subject.model.simulation.input;
    let definition = input.protocol_definition(&subject.protocol).ok_or(None)?;
    let shapes = match definition {
        ProtocolDefinition::Source(protocol) => load_buffering_shapes(
            &model,
            protocol,
            &subject.memory,
            &subject.over,
            &subject.capacities,
        ),
        ProtocolDefinition::Package(form) => {
            let package = PackageProtocolProgram::with_memory(input, *form, subject.memory.clone())
                .map_err(|_| None)?;
            let capacities = fsl_eval::simulation::protocol::Capacities::admit_input(
                input,
                &subject.protocol,
                &subject.capacities,
            )
            .map_err(|_| None)?;
            // FR-882-AC-3: a scalar `over` ranges over its bounded domain, so
            // the engine enumerates it; a reference `over` is the subject's own.
            let over = match &package.over_type {
                ValueType::Reference(object_type) => Some(Value::Reference(
                    model
                        .written_reference(object_type.clone(), &subject.over)
                        .map_err(|_| None)?,
                )),
                _ => None,
            };
            package_load_buffering_shapes(&model, &package, over.as_ref(), &capacities)
        }
    }
    .map_err(|refusal| match refusal {
        ProtocolRefusal::InitialStop(stop) if !stop.is_internal_failure() => Some(stop),
        _ => None,
    })?;
    Ok(shapes
        .into_iter()
        .map(|shape| RecordWarning::LoadBufferingShape {
            load: shape.load,
            store: shape.store,
        })
        .collect())
}

/// FR-439's `weak-access-shape` cause of `shape`: its site, its
/// transition's and its shape's canonical texts; `None` when either has no
/// canonical text.
fn weak_access_shape(shape: &WeakAccessShape) -> Option<UnavailabilityCause> {
    let limits = filament_canonical::Limits::new(u64::MAX);
    let failures = shape
        .failures
        .iter()
        .map(|failure| {
            let transition = match &failure.transition {
                Some(transition) => Some(
                    filament_canonical::to_vec(transition, limits)
                        .ok()
                        .and_then(|bytes| String::from_utf8(bytes).ok())?,
                ),
                None => None,
            };
            Some(OutcomeWeakAccessFailure {
                site: failure.site.clone(),
                transition,
                shape: failure.shape_text().ok()?,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some(UnavailabilityCause::WeakAccessShape { failures })
}

#[implements("FR-159-AC-3", "FR-159-AC-4")]
#[implements("FR-259-AC-7")]
#[implements("FSpec-FR-331-AC-81")]
#[implements("FR-169-AC-8")]
fn settle<T: SubjectTransition>(
    outcome: ModelCheckOutcome<T>,
    limits: &ModelCheckLimits,
    output_owner: &mut OutputAdmission,
    check: impl FnOnce(
        &ProofCertificate,
        &mut OutputAdmission,
    ) -> Result<Row, ModelCheckSettlementError>,
    replay: impl FnOnce(
        &TemporalCounterexample<T>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelCheckRecord<T>, ModelCheckSettlementError> {
    settle_with_source(outcome, limits, output_owner, check, replay)
        .map_err(|(_, error)| error)
        .map(SettlementProduct::into_record)
}

fn settle_with_source<T: SubjectTransition>(
    outcome: ModelCheckOutcome<T>,
    limits: &ModelCheckLimits,
    output_owner: &mut OutputAdmission,
    check: impl FnOnce(
        &ProofCertificate,
        &mut OutputAdmission,
    ) -> Result<Row, ModelCheckSettlementError>,
    replay: impl FnOnce(
        &TemporalCounterexample<T>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<
    SettlementProduct<T, crate::RecordedDiagnosticStream>,
    (ModelCheckOutcome<T>, ModelCheckSettlementError),
> {
    let stats = outcome.stats();
    let has_exploration = !matches!(
        &outcome,
        ModelCheckOutcome::Reduction {
            cause: ReductionCause::NotPreserving { .. } | ReductionCause::Unsupported { .. },
            ..
        }
    );
    let outcome = match outcome {
        ModelCheckOutcome::Stopped { cause, limit, .. } => {
            return Ok(SettlementProduct {
                record: stopped_record(
                    Row::stopped_run(cause, limit),
                    limits,
                    has_exploration.then_some(stats),
                ),
                source: RetainedModelCheckSource::Unavailable,
            });
        }
        ModelCheckOutcome::StoppedShared { cause, limit, .. } => {
            return Ok(SettlementProduct {
                record: stopped_record(
                    Row::stopped_shared_run(&cause, limit),
                    limits,
                    has_exploration.then_some(stats),
                ),
                source: RetainedModelCheckSource::Unavailable,
            });
        }
        outcome => outcome,
    };
    let mut counterexample_reproduced = false;
    let mut hints = Vec::new();
    let mut depth = None;
    let row_result = (|| -> Result<Row, ModelCheckSettlementError> {
        Ok(match &outcome {
            ModelCheckOutcome::Holds { certificate, .. } => check(certificate, output_owner)?,
            // ADR-021 RV-1: a reduced proof is its own technique, and a
            // constraint-only proof explored the subject without a certificate.
            ModelCheckOutcome::HoldsReduced { reductions, .. } => Row::proof(
                if reductions.is_empty() {
                    ProofBasis::Exhaustive
                } else {
                    ProofBasis::Reduced {
                        reductions: reductions.clone(),
                    }
                },
                Certification::Uncertified,
                SettlementBasis::ClosedScope,
            ),
            ModelCheckOutcome::FingerprintComplete {
                fingerprint_bits,
                fingerprint_seed,
                fingerprint_key_inputs,
                ..
            } => Row::inconclusive(InconclusiveCause::FingerprintCollisionBound {
                fingerprint_bits: *fingerprint_bits,
                fingerprint_seed: *fingerprint_seed,
                fingerprint_key_inputs: *fingerprint_key_inputs,
            }),
            ModelCheckOutcome::Reduction { cause, .. } => match cause {
                ReductionCause::Unsupported { reduction } => {
                    Row::unsupported(UnavailabilityCause::UnsupportedReduction {
                        reduction: *reduction,
                    })
                }
                ReductionCause::NotPreserving { reduction, form } => {
                    Row::inconclusive(InconclusiveCause::ReductionNotPreserving {
                        reduction: *reduction,
                        form: *form,
                    })
                }
                ReductionCause::SymmetryBroken { population, cause } => {
                    Row::inconclusive(InconclusiveCause::SymmetryBroken {
                        population: population.clone(),
                        cause: cause.clone(),
                    })
                }
                ReductionCause::ConstraintReached { boundary_states } => {
                    Row::inconclusive(InconclusiveCause::ConstraintReached {
                        boundary_states: *boundary_states,
                    })
                }
                ReductionCause::Horizon { max_depth } => {
                    Row::inconclusive(InconclusiveCause::ReductionHorizon {
                        max_depth: *max_depth,
                    })
                }
            },
            ModelCheckOutcome::Memory { cause, .. } => match cause {
                // A transition or shape with no canonical text is a broken
                // invariant: the item fails rather than settle a degraded cause.
                MemoryCause::WeakAccessShape(shape) => match weak_access_shape(shape) {
                    Some(cause) => Row {
                        value: TerminalValue::Unsupported(cause),
                        label: ResultLabel::Unsupported,
                        basis: SettlementBasis::Unavailable,
                        execution: Execution::Completed,
                        truth: Truth::Unavailable,
                        limit_reached: None,
                        canonical_refusal: None,
                    },
                    None => Row::failed(),
                },
                MemoryCause::BoundReached { bound, states } => {
                    Row::inconclusive(InconclusiveCause::MemoryBoundReached {
                        bound: *bound,
                        states: *states,
                    })
                }
                MemoryCause::ChannelBoundReached { bound, .. } => {
                    let limit = ModelCheckLimit::ProtocolMaxMessages;
                    Row::incomplete(
                        IncompleteCause::LimitReached {
                            limit,
                            value: bound.value,
                            required: None,
                        },
                        Some(ReachedLimit {
                            limit,
                            value: bound.value,
                        }),
                    )
                }
            },
            ModelCheckOutcome::RecoveryView { predicate, .. } => {
                Row::unsupported(UnavailabilityCause::RecoveryView {
                    predicate: predicate.clone(),
                })
            }
            ModelCheckOutcome::BoundReached { depth: reached, .. } => {
                depth = Some(*reached);
                Row::inconclusive(InconclusiveCause::BoundReached { depth: *reached })
            }
            ModelCheckOutcome::Undecided { cause, .. } => Row::inconclusive(cause.inconclusive()),
            ModelCheckOutcome::RefutedIgnoringConstraints { .. } => {
                Row::inconclusive(InconclusiveCause::RefutedIgnoringConstraints)
            }
            ModelCheckOutcome::Stopped { .. } | ModelCheckOutcome::StoppedShared { .. } => {
                unreachable!("stopped outcomes are moved above")
            }
            ModelCheckOutcome::Violated {
                counterexample: payload,
                ..
            } => match replay(payload, output_owner) {
                Ok(ModelTraceReplayResult {
                    settlement: ModelTraceSettlement::Reproduced { .. },
                    hints: replayed_hints,
                    ..
                }) => {
                    hints = replayed_hints;
                    counterexample_reproduced = true;
                    Row::refuted(SettlementBasis::DecisiveCounterexample)
                }
                Ok(ModelTraceReplayResult {
                    settlement: ModelTraceSettlement::Inconclusive(cause),
                    ..
                }) => Row::inconclusive(InconclusiveCause::ReplayParity(cause)),
                Ok(ModelTraceReplayResult {
                    settlement: ModelTraceSettlement::FamilyIncomplete(cause),
                    ..
                }) => Row::stopped_run(
                    IncompleteCause::FamilySemanticIncomplete(Box::new(cause)),
                    None,
                ),
                Ok(ModelTraceReplayResult {
                    settlement: ModelTraceSettlement::FamilyIncompleteShared(cause),
                    ..
                }) => {
                    Row::stopped_run(IncompleteCause::SharedFamilySemanticIncomplete(cause), None)
                }
                Ok(ModelTraceReplayResult {
                    settlement: ModelTraceSettlement::Stopped { reached, .. },
                    ..
                }) => Row::stopped_run(IncompleteCause::ResourceExhausted, Some(reached)),
                // EN-1 builds only fair lassos (ADR-019 FS-7), so replay's refusal
                // of one as unfair is a disagreement between the two (SV-4).
                Err(ReplayRefusal::UnfairLasso { .. }) => {
                    Row::inconclusive(InconclusiveCause::ReplayParity(no_value_cause()))
                }
                Err(ReplayRefusal::ModelTrace(refusal))
                    if matches!(*refusal, ModelTraceRefusal::UnfairProtocolLasso { .. }) =>
                {
                    Row::inconclusive(InconclusiveCause::ReplayParity(no_value_cause()))
                }
                Err(refusal) => Row::refused(refusal)?,
            },
        })
    })();
    let row = match row_result {
        Ok(row) => row,
        Err(error) => return Err((outcome, error)),
    };
    let checker = match (&outcome, &row.value) {
        (
            ModelCheckOutcome::Holds { certificate, .. },
            TerminalValue::Proved {
                certification: Certification::Certified,
                ..
            },
        ) => match certificate {
            ProofCertificate::Closure(_) => Some(CertificateChecker::Closure),
            ProofCertificate::Component(_) => Some(CertificateChecker::Component),
        },
        _ => None,
    };
    let mut record = ModelCheckRecord {
        canonical_refusal: row.canonical_refusal,
        value: row.value,
        label: row.label,
        basis: row.basis,
        execution: row.execution,
        truth: row.truth,
        method: EXPLICIT_STATE.to_owned(),
        depth,
        limits: limits.used(),
        limit_reached: row.limit_reached,
        counterexample: None,
        hints,
        warnings: Vec::new().into(),
        load_buffering_diagnostics: None,
        verdict_cancellation: None,
        memory_bound: None,
        instance_bound: None,
        exploration: has_exploration.then_some(stats),
        checker,
    };
    let source = match outcome {
        ModelCheckOutcome::Holds { certificate, stats } => {
            RetainedModelCheckSource::Holds { certificate, stats }
        }
        ModelCheckOutcome::Violated {
            counterexample,
            stats,
        } if counterexample_reproduced => {
            record.counterexample = Some(counterexample);
            RetainedModelCheckSource::ViolatedInRecord { stats }
        }
        ModelCheckOutcome::Violated {
            counterexample,
            stats,
        } => RetainedModelCheckSource::ViolatedInSource {
            counterexample,
            stats,
        },
        _ => RetainedModelCheckSource::Unavailable,
    };
    Ok(SettlementProduct { record, source })
}

fn stopped_record<T: SubjectTransition>(
    row: Row,
    limits: &ModelCheckLimits,
    exploration: Option<RunStats>,
) -> ModelCheckRecord<T> {
    ModelCheckRecord {
        canonical_refusal: row.canonical_refusal,
        value: row.value,
        label: row.label,
        basis: row.basis,
        execution: row.execution,
        truth: row.truth,
        method: EXPLICIT_STATE.to_owned(),
        depth: None,
        limits: limits.used(),
        limit_reached: row.limit_reached,
        counterexample: None,
        hints: Vec::new(),
        warnings: Vec::new().into(),
        load_buffering_diagnostics: None,
        verdict_cancellation: None,
        memory_bound: None,
        instance_bound: None,
        exploration,
        checker: None,
    }
}

/// One row of an EN-1 settlement map: the terminal value with its label,
/// basis, execution and truth, and the limit a stopped row names. FR-127's
/// map and FR-169's build their records from it, so the two settle each
/// shared row alike.
pub(super) struct Row {
    pub(super) canonical_refusal: Option<fsl_eval::simulation::EncodingRefusal>,
    pub(super) value: TerminalValue,
    pub(super) label: ResultLabel,
    pub(super) basis: SettlementBasis,
    pub(super) execution: Execution,
    pub(super) truth: Truth,
    pub(super) limit_reached: Option<ReachedLimit>,
}

impl Row {
    /// `proved` on `basis`, `Certified`: a core check stands behind it.
    pub(super) fn proved(basis: ProofBasis, settlement: SettlementBasis) -> Self {
        Self::proof(basis, Certification::Certified, settlement)
    }

    /// `proved` on `basis` with `certification`.
    pub(super) fn proof(
        basis: ProofBasis,
        certification: Certification,
        settlement: SettlementBasis,
    ) -> Self {
        Self {
            value: TerminalValue::Proved {
                basis,
                certification,
            },
            label: ResultLabel::Proved,
            basis: settlement,
            execution: Execution::Completed,
            truth: Truth::Satisfied,
            limit_reached: None,
            canonical_refusal: None,
        }
    }

    /// `refuted` on `basis`.
    pub(super) fn refuted(basis: SettlementBasis) -> Self {
        Self {
            value: TerminalValue::Refuted,
            label: ResultLabel::Refuted,
            basis,
            execution: Execution::Completed,
            truth: Truth::Violated,
            limit_reached: None,
            canonical_refusal: None,
        }
    }

    /// `unsupported`, `unavailable`, for `cause`.
    pub(super) fn unsupported(cause: UnavailabilityCause) -> Self {
        Self {
            value: TerminalValue::Unsupported(cause),
            label: ResultLabel::Unsupported,
            basis: SettlementBasis::Unavailable,
            execution: Execution::Completed,
            truth: Truth::Unavailable,
            limit_reached: None,
            canonical_refusal: None,
        }
    }

    /// `inconclusive`, `unsettled`, for `cause`.
    pub(super) fn inconclusive(cause: InconclusiveCause) -> Self {
        Self {
            value: TerminalValue::Inconclusive(cause),
            label: ResultLabel::Inconclusive,
            basis: SettlementBasis::Unsettled,
            execution: Execution::Completed,
            truth: Truth::Pending,
            limit_reached: None,
            canonical_refusal: None,
        }
    }

    /// `failed`, `resource-incomplete`, for `cause`, naming the limit
    /// reached.
    pub(super) fn incomplete(cause: IncompleteCause, limit_reached: Option<ReachedLimit>) -> Self {
        Self {
            value: TerminalValue::Incomplete(cause),
            label: ResultLabel::Failed,
            basis: SettlementBasis::Unavailable,
            execution: Execution::ResourceIncomplete,
            truth: Truth::Unavailable,
            limit_reached,
            canonical_refusal: None,
        }
    }

    /// `failed`: the tool itself failed.
    pub(super) fn failed() -> Self {
        Self {
            value: TerminalValue::Failed,
            label: ResultLabel::Failed,
            basis: SettlementBasis::Unavailable,
            execution: Execution::Failed,
            truth: Truth::Unavailable,
            limit_reached: None,
            canonical_refusal: None,
        }
    }

    /// A refinement certificate names another refinement than its request.
    pub(super) fn stale_refinement(requested: String, recompiled: String) -> Self {
        Self::inconclusive(InconclusiveCause::StaleDependency {
            requested: StaleIdentity::Refinement(requested),
            recompiled: StaleIdentity::Refinement(recompiled),
        })
    }

    /// A refused replay: `ReplayRefused` with its code, or `failed` for a
    /// fault.
    pub(super) fn refused(refusal: ReplayRefusal) -> Result<Self, ModelCheckSettlementError> {
        if refusal.output_admission_failure().is_some()
            || matches!(
                &refusal,
                ReplayRefusal::ReplayMaterializationHostAllocationFailed { .. }
                    | ReplayRefusal::ReplayMaterializationReservationSizeOverflow
            )
        {
            return Err(ModelCheckSettlementError::ReplayMaterialization(refusal));
        }
        if let Some(requested) = refusal.native_allocation_requested() {
            return Err(ModelCheckSettlementError::NativeConstruction(
                ExpansionStop::allocation(requested),
            ));
        }
        Ok(match &refusal {
            ReplayRefusal::Fault(_) => Self::failed(),
            refusal => Self::inconclusive(InconclusiveCause::from_replay_refusal(refusal)),
        })
    }

    /// A run that `cause` stopped at `limit`: a limit stop names it as
    /// `LimitReached`, any other stop keeps its cause.
    pub(super) fn stopped_run(cause: IncompleteCause, limit: Option<ReachedLimit>) -> Self {
        let cause = match (cause, limit) {
            (IncompleteCause::ResourceExhausted, Some(reached)) => IncompleteCause::LimitReached {
                limit: reached.limit,
                value: reached.value,
                required: None,
            },
            (cause, _) => cause,
        };
        Self::incomplete(cause, limit)
    }

    /// Forward a retained run-end cause, projecting only an ordinary named
    /// resource stop into its terminal limit row.
    #[implements("FR-169-AC-8", "FSpec-FR-331-AC-87")]
    pub(super) fn stopped_shared_run(
        cause: &std::sync::Arc<IncompleteCause>,
        limit: Option<ReachedLimit>,
    ) -> Self {
        if matches!(cause.as_ref(), IncompleteCause::ResourceExhausted) && limit.is_some() {
            return Self::stopped_run(IncompleteCause::ResourceExhausted, limit);
        }
        Self {
            value: TerminalValue::IncompleteShared(std::sync::Arc::clone(cause)),
            label: ResultLabel::Failed,
            basis: SettlementBasis::Unavailable,
            execution: Execution::ResourceIncomplete,
            truth: Truth::Unavailable,
            limit_reached: limit,
            canonical_refusal: None,
        }
    }

    /// The row of a certificate check: `accepted`'s when the core accepts
    /// the certificate, `CertificateRejected{rule, at}` when it rejects it,
    /// an `Incomplete` row naming the limit when a limit or cancellation
    /// stops it; a refused check settles `NoInstance` or `NoInitialState`,
    /// and `failed` otherwise.
    #[implements("FR-090-AC-27")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn of_check(
        check: Result<TemporalCertificateCheck, ClosureRefusal>,
        accepted: impl FnOnce() -> Result<Self, ExpansionStop>,
        output_owner: &mut OutputAdmission,
    ) -> Result<Self, ModelCheckSettlementError> {
        if let Err(ClosureRefusal::Admission(failure)) = &check {
            if let Some(requested) = failure.allocation_requested() {
                return Err(ModelCheckSettlementError::NativeConstruction(
                    ExpansionStop::allocation(requested),
                ));
            }
        }
        if let Err(ClosureRefusal::NotSimulated(refusal)) = &check {
            if let Some(requested) = refusal.allocation_requested() {
                return Err(ModelCheckSettlementError::NativeConstruction(
                    ExpansionStop::allocation(requested),
                ));
            }
        }
        Ok(match check {
            Ok(TemporalCertificateCheck::Accepted) => {
                return accepted().map_err(ModelCheckSettlementError::NativeConstruction)
            }
            Ok(TemporalCertificateCheck::Rejected(rejection)) => {
                let CertificateRejection { rule, at } = rejection;
                let at = match SharedCertificateLocus::try_new(at, output_owner) {
                    Ok(at) => at,
                    Err((at, failure)) => {
                        return Err(ModelCheckSettlementError::OutputAdmission {
                            rejection: CertificateRejection { rule, at },
                            failure,
                        });
                    }
                };
                Self::inconclusive(InconclusiveCause::CertificateRejected { rule, at })
            }
            Ok(TemporalCertificateCheck::Stopped(cause)) => {
                let limit_reached = match cause {
                    IncompleteCause::LimitReached { limit, value, .. } => {
                        Some(ReachedLimit { limit, value })
                    }
                    IncompleteCause::TimedOut
                    | IncompleteCause::Cancelled { .. }
                    | IncompleteCause::ResourceExhausted
                    | IncompleteCause::UnresolvedDynamics
                    | IncompleteCause::CertificateUnchecked
                    | IncompleteCause::RouteUnavailableRegionMdp
                    | IncompleteCause::PrecisionBudget { .. }
                    | IncompleteCause::IdleTailUndecided(_) => None,
                    IncompleteCause::FamilySemanticIncomplete(_)
                    | IncompleteCause::SharedFamilySemanticIncomplete(_)
                    | IncompleteCause::RetainedFamilySemanticIncomplete(_) => None,
                };
                Self::incomplete(cause, limit_reached)
            }
            Ok(TemporalCertificateCheck::FamilyIncomplete(cause)) => Self::incomplete(
                IncompleteCause::FamilySemanticIncomplete(Box::new(cause)),
                None,
            ),
            Ok(TemporalCertificateCheck::MemoryBoundReached { bound, states }) => {
                Self::inconclusive(InconclusiveCause::MemoryBoundReached { bound, states })
            }
            Ok(TemporalCertificateCheck::InstanceBoundReached { bound, states }) => {
                Self::inconclusive(InconclusiveCause::InstanceBoundReached { bound, states })
            }
            Err(ClosureRefusal::Canonical(error))
            | Err(ClosureRefusal::Key(fsl_eval::automaton::KeyRefusal::Canonical(error)))
            | Err(ClosureRefusal::Item(crate::ItemRefusal::Translation(
                fsl_eval::automaton::TranslationRefusal::Key(
                    fsl_eval::automaton::KeyRefusal::Canonical(error),
                ),
            ))) => {
                let mut row = match &error {
                    fsl_eval::simulation::EncodingRefusal::Limit(limit) => Self::incomplete(
                        IncompleteCause::LimitReached {
                            limit: ModelCheckLimit::IdentityInputBytes,
                            value: limit.configured_bound(),
                            required: None,
                        },
                        Some(ReachedLimit {
                            limit: ModelCheckLimit::IdentityInputBytes,
                            value: limit.configured_bound(),
                        }),
                    ),
                    fsl_eval::simulation::EncodingRefusal::Allocation { requested } => {
                        return Err(ModelCheckSettlementError::NativeConstruction(
                            ExpansionStop::allocation(*requested),
                        ));
                    }
                    fsl_eval::simulation::EncodingRefusal::NoEncoding(_) => Self::failed(),
                };
                row.canonical_refusal = Some(error);
                row
            }
            Err(ClosureRefusal::NoInstance) => Self::inconclusive(InconclusiveCause::NoInstance),
            Err(ClosureRefusal::NoInitialState) => {
                Self::inconclusive(InconclusiveCause::NoInitialState)
            }
            Err(_) => Self::failed(),
        })
    }

    /// FR-127's FR-314 settlement map for an SMT proof check.
    pub(super) fn of_smt_check(
        check: Result<SmtProofCheck, CertificateRejection>,
        basis: ProofBasis,
        output_owner: &mut OutputAdmission,
    ) -> Result<Self, ModelCheckSettlementError> {
        Ok(match check {
            Ok(SmtProofCheck::NativeConstruction(stop)) => {
                return Err(ModelCheckSettlementError::NativeConstruction(stop))
            }
            Ok(SmtProofCheck::Verified) => Self::proved(basis, SettlementBasis::ClosedScope),
            Ok(SmtProofCheck::Unverifiable { .. } | SmtProofCheck::Unencodable { .. }) => {
                Self::proof(
                    basis,
                    Certification::Uncertified,
                    SettlementBasis::ClosedScope,
                )
            }
            Ok(SmtProofCheck::Stopped(cause)) => {
                let limit = match &cause {
                    IncompleteCause::LimitReached { limit, value, .. } => Some(ReachedLimit {
                        limit: *limit,
                        value: *value,
                    }),
                    _ => None,
                };
                Self::incomplete(cause, limit)
            }
            Ok(SmtProofCheck::Fault(_)) => Self::failed(),
            Err(rejection) => {
                let CertificateRejection { rule, at } = rejection;
                let at = match SharedCertificateLocus::try_new(at, output_owner) {
                    Ok(at) => at,
                    Err((at, failure)) => {
                        return Err(ModelCheckSettlementError::OutputAdmission {
                            rejection: CertificateRejection { rule, at },
                            failure,
                        });
                    }
                };
                Self::inconclusive(InconclusiveCause::CertificateRejected { rule, at })
            }
        })
    }
}

/// The binding a run's `simulation` request carries: its provisions,
/// initial states and universes, as plain data (FR-1051 "No producer
/// objects").
#[implements("FR-1051-AC-4")]
pub fn subject_binding<'a>(
    simulation: &fsl_eval::simulation::model::ModelSimulationRequest<'a>,
) -> crate::certificate::subject::SubjectBinding<'a> {
    crate::certificate::subject::SubjectBinding {
        packages: simulation.packages,
        snapshots: simulation.snapshots,
        initial: simulation.initial.clone(),
        universes: simulation.universes.clone(),
    }
}

/// The limits a run's `simulation` request runs under, as plain data.
#[implements("FR-1051-AC-4")]
pub fn subject_run_limits(
    simulation: &fsl_eval::simulation::model::ModelSimulationRequest<'_>,
) -> crate::certificate::subject::SubjectRunLimits {
    crate::certificate::subject::SubjectRunLimits {
        normalization: simulation.normalization,
        observation: simulation.observation,
        expansion: simulation.expansion,
        meter: simulation.meter,
        emit: simulation.emit,
    }
}

/// The checked subject of a run's `simulation` request (FR-1051 "No
/// producer objects"): the package its input names (the source package with
/// the run's held read, or the package route's owner), its binding, its
/// limits and `proof_bounds`. The input itself, with its evaluator and
/// tables, is not kept: the checker reads its own from the package. `None`
/// when the input names no package.
#[implements("FR-1051-AC-4")]
pub fn checked_subject<'a>(
    simulation: &fsl_eval::simulation::model::ModelSimulationRequest<'a>,
    proof_bounds: Vec<fsl_foundation::bound::ProofBound>,
) -> Option<crate::certificate::subject::CheckedSubject<'a>> {
    use crate::certificate::subject::{CheckedSubject, SubjectPackage};
    let input = &simulation.input;
    let package = match input.source {
        Some(package) => SubjectPackage::Source {
            package,
            read: input.source_read,
        },
        None => SubjectPackage::Package(input.package_owner()?),
    };
    Some(CheckedSubject {
        package,
        binding: subject_binding(simulation),
        limits: subject_run_limits(simulation),
        proof_bounds,
        reference_budget: input
            .reference_budget()
            .map(|(budget, identity)| (std::sync::Arc::clone(budget), identity)),
    })
}

#[cfg(test)]
fn unlimited_test_output_owner() -> OutputAdmission {
    OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        work_units: u64::MAX,
        output_bytes: u64::MAX,
    })
}

#[cfg(test)]
mod replay_materialization_settlement_tests {
    use super::{ModelCheckSettlementError, ReplayRefusal, Row};
    use fsl_foundation::budget::OutputAdmissionFailure;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-259-AC-7")]
    fn replay_materialization_refusals_remain_typed_settlement_errors() {
        let failure = OutputAdmissionFailure::OutputBytes {
            limit: 12,
            consumed: 8,
            requested: 5,
        };
        let Err(ModelCheckSettlementError::ReplayMaterialization(ReplayRefusal::OutputAdmission(
            actual,
        ))) = Row::refused(ReplayRefusal::OutputAdmission(failure))
        else {
            panic!("output admission must retain the original replay refusal")
        };
        assert_eq!(actual, failure);

        assert!(matches!(
            Row::refused(ReplayRefusal::ReplayMaterializationHostAllocationFailed {
                requested: 4096,
            }),
            Err(ModelCheckSettlementError::ReplayMaterialization(
                ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested: 4096 }
            ))
        ));
        assert!(matches!(
            Row::refused(ReplayRefusal::ReplayMaterializationReservationSizeOverflow),
            Err(ModelCheckSettlementError::ReplayMaterialization(
                ReplayRefusal::ReplayMaterializationReservationSizeOverflow
            ))
        ));
    }
}

#[cfg(test)]
mod family_incomplete_settlement_tests {
    use super::{
        ClosureRefusal, Execution, ModelCheckSettlementError, Row, SharedCertificateLocus,
    };
    use crate::proof_result::{IncompleteCause, SettlementBasis, TerminalValue};
    use crate::CertificateRejection;
    use crate::TemporalCertificateCheck;
    use fsl_foundation::semantic_incomplete::SemanticIncomplete;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    fn output_owner() -> fsl_foundation::budget::OutputAdmission {
        fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: u64::MAX,
                output_bytes: u64::MAX,
            },
        )
    }

    #[test]
    #[trace("FR-090-AC-27", "FR-259-AC-7")]
    fn rejected_locus_denial_keeps_rule_locus_and_typed_owner_failure() {
        use crate::certificate::{CertificateLocus, CertificateRule};
        use crate::model_check::settle::ModelCheckSettlementError;
        use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};

        let locus = "/proof/rejected".to_owned();
        let original_ptr = locus.as_ptr();
        let mut owner = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        let result = Row::of_check(
            Ok(TemporalCertificateCheck::Rejected(CertificateRejection {
                rule: CertificateRule::ShapeMismatch,
                at: CertificateLocus::CertificatePointer(locus),
            })),
            || panic!("a rejected certificate cannot be accepted"),
            &mut owner,
        );
        let Err(ModelCheckSettlementError::OutputAdmission { rejection, failure }) = result else {
            panic!("the original output-owner denial must remain typed")
        };
        assert_eq!(rejection.rule, CertificateRule::ShapeMismatch);
        let CertificateLocus::CertificatePointer(locus) = rejection.at else {
            panic!("the original native locus kind must be retained")
        };
        assert_eq!(locus, "/proof/rejected");
        assert_eq!(locus.as_ptr(), original_ptr);
        assert_eq!(
            failure,
            OutputAdmissionFailure::OutputBytes {
                limit: 0,
                consumed: 0,
                requested: u64::try_from(SharedCertificateLocus::retained_bytes()).unwrap(),
            }
        );
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn temporal_settlement_preserves_family_cause_without_a_meter_limit() {
        let cause = SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "missing-required-valuation".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(2),
            value_path: None,
            source: None,
        };
        let code_ptr = cause.code.as_ptr();
        let mut owner = output_owner();
        let row = Row::of_check(
            Ok(TemporalCertificateCheck::FamilyIncomplete(cause)),
            || panic!("an incomplete certificate is not accepted"),
            &mut owner,
        )
        .expect("a semantic incomplete report needs no native construction");

        assert_eq!(row.basis, SettlementBasis::Unavailable);
        assert_eq!(row.limit_reached, None);
        let TerminalValue::Incomplete(IncompleteCause::FamilySemanticIncomplete(actual)) =
            &row.value
        else {
            panic!("the original semantic incomplete remains the terminal cause");
        };
        assert_eq!(actual.code, "unavailable_observation");
        assert_eq!(actual.code.as_ptr(), code_ptr);
        assert_eq!(actual.cause, "missing-required-valuation");
        assert!(matches!(
            &actual.fields,
            fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None)
        ));
        assert_eq!(actual.occurrence_index, Some(2));
        assert!(actual.value_path.is_none());
        assert!(actual.source.is_none());
    }
    #[trace("FR-259-AC-7", "FR-259-AC-8")]
    #[test]
    fn checker_identity_resources_never_settle_certified_or_failed() {
        use fsl_eval::automaton::{KeyRefusal, TranslationRefusal};
        use fsl_eval::simulation::EncodingRefusal;
        for error in [
            EncodingRefusal::Limit(fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                1000,
                1001,
            )),
            EncodingRefusal::Allocation { requested: 4096 },
        ] {
            for refusal in [
                ClosureRefusal::Canonical(error.clone()),
                ClosureRefusal::Key(KeyRefusal::Canonical(error.clone())),
                ClosureRefusal::Item(crate::ItemRefusal::Translation(TranslationRefusal::Key(
                    KeyRefusal::Canonical(error.clone()),
                ))),
            ] {
                let mut owner = output_owner();
                let settled = Row::of_check(
                    Err(refusal),
                    || panic!("a resource stop cannot accept"),
                    &mut owner,
                );
                if let EncodingRefusal::Allocation { requested } = &error {
                    let Err(ModelCheckSettlementError::NativeConstruction(stop)) = settled else {
                        panic!("a physical allocator failure publishes no record");
                    };
                    assert_eq!(stop.allocation_requested, Some(*requested));
                    assert_eq!(stop.cause, fsl_foundation::diagnostic::ALLOCATION_FAILED);
                    assert_eq!(stop.limit, None);
                    continue;
                }
                let row = settled.expect("canonical byte limits retain their structured cause");
                assert!(matches!(row.value, TerminalValue::Incomplete(_)));
                assert_eq!(row.execution, Execution::ResourceIncomplete);
                assert_eq!(row.canonical_refusal, Some(error.clone()));
            }
        }
    }
}

#[cfg(test)]
mod diagnostic_handoff_tests {
    use super::*;
    use filament_exact::{CancelCause, Charge, ChargePoint, Integer, ScalarLimits};
    use fsl_foundation::budget::{
        BudgetStop, DiagnosticCause, DiagnosticGrant, DiagnosticStop, DiagnosticWarningStream,
        VerdictCancellation,
    };
    use ix_trace_rs::trace;

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    #[test]
    fn native_model_terminal_handoff_keeps_stream_storage_and_verdict_phase() {
        let outcome = ModelCheckOutcome::<ModelTransition>::BoundReached {
            depth: 0,
            stats: RunStats::default(),
        };
        let mut request_owner = unlimited_test_output_owner();
        let mut record = settle(
            outcome,
            &ModelCheckLimits::default(),
            &mut request_owner,
            |_, _| panic!("a bound-reached verdict has no certificate to check"),
            |_, _| panic!("a bound-reached verdict has no counterexample to replay"),
        )
        .expect("bound-reached outcome settles");
        let caller = Cancel::new();
        let _counting = caller.count_charges();
        let snapshot = VerdictCancellation::capture(&caller);
        record.verdict_cancellation = Some(snapshot);
        let limits = filament_canonical::Limits::new(1024);
        let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
            .expect("canonical native transition");
        let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
            .expect("canonical native transition");
        record.warnings = vec![RecordWarning::LoadBufferingShape {
            load: load.clone(),
            store: store.clone(),
        }]
        .into();
        let pair_bytes = u64::try_from(
            std::mem::size_of::<RecordWarning>() + load.retained_bytes() + store.retained_bytes(),
        )
        .expect("finite fixture payload");
        let retained_bytes = crate::DiagnosticStreamReservation::retained_bytes() + pair_bytes;
        let grant = DiagnosticGrant {
            retained_bytes,
            scalar_limits: ScalarLimits {
                integer_bits: 0,
                decimal_digits: 0,
                scale_expansion: 0,
                text_input_bytes: 0,
                text_scalars: 0,
                normalized_scalars: 0,
                unit_edges: 0,
                value_occurrences: 0,
                work_units: 0,
                result_units: 0,
                projection_bytes: 0,
            },
            max_candidates: 0,
        };
        let owner = grant.budget(&caller);
        let reservation = crate::DiagnosticStreamReservation::new(&owner)
            .expect("admit the shared envelope before diagnostic work");
        owner
            .retain(pair_bytes)
            .expect("admit pair storage before retaining it");
        let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
        let pair_storage = warnings.as_ptr();
        let stop = owner
            .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one()))
            .expect_err("the actual diagnostic work grant denies its first charge");
        assert!(matches!(&stop, BudgetStop::Accounting(denied)
            if denied.limit == 0 && denied.consumed == 0));
        let cause = DiagnosticCause::from_native(DiagnosticStop::Budget(stop), None, &grant)
            .expect("preserve the actual native denial by move");
        record.load_buffering_diagnostics =
            Some(reservation.finish(DiagnosticWarningStream::Incomplete {
                warnings,
                cause,
                usage: owner.usage(),
            }));
        owner.cancel(CancelCause::Deadline);
        assert!(matches!(
            owner.charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one())),
            Err(BudgetStop::Cancelled(CancelCause::Deadline))
        ));
        let usage_before = owner.usage();
        let terminal = record
            .into_terminal(RequestIndex::new(7), BackendId::new("en-1"))
            .expect("actual native record projects to its terminal record");
        assert!(matches!(
            terminal.value(),
            TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 0 })
        ));
        assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
        assert_eq!(
            terminal
                .verdict_cancellation()
                .expect("phase authority")
                .cause(),
            None
        );
        assert_eq!(
            terminal.warnings().count(),
            1,
            "stream pairs are not duplicated into legacy warnings"
        );
        assert!(matches!(
            terminal.warnings().next(),
            Some(crate::RecordedWarningView::LoadBufferingShape { .. })
        ));
        let stream = terminal
            .load_buffering_diagnostics()
            .expect("original stream");
        let DiagnosticWarningStream::Incomplete {
            warnings,
            cause,
            usage,
        } = stream.native()
        else {
            panic!("an incomplete prefix cannot become complete");
        };
        assert_eq!(
            warnings.as_ptr(),
            pair_storage,
            "terminal projection does not clone the pair vector"
        );
        assert!(
            matches!(cause.native_stop(), Some(DiagnosticStop::Budget(BudgetStop::Accounting(denied)))
            if denied.limit == 0 && denied.consumed == 0)
        );
        assert_eq!(*usage, usage_before);
        assert_eq!(
            owner.usage(),
            usage_before,
            "projection consumes no new diagnostic allowance"
        );
        assert_eq!(usage.retained_bytes, retained_bytes);
        assert_eq!(caller.tripped(), None);
        assert_eq!(caller.charges(), 0);
    }

    #[trace("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-82")]
    #[test]
    fn native_model_terminal_handoff_moves_zero_grant_stream_on_genuine_cancellation() {
        let caller = Cancel::new();
        let limits = ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
            projection_bytes: 0,
        };
        let grant = DiagnosticGrant {
            retained_bytes: 0,
            scalar_limits: limits,
            max_candidates: 0,
        };
        let owner = grant.budget(&caller);
        caller.cancel(CancelCause::Requested);
        let mut verdict_meter = filament_exact::Meter::new(limits).with_cancel(caller.clone());
        verdict_meter
            .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one()))
            .expect_err("actual verdict work polls its cancelled caller");
        let source = caller.tripped().expect("actual verdict cancellation");
        let snapshot = VerdictCancellation::capture(&caller);
        let outcome = ModelCheckOutcome::<ModelTransition>::Stopped {
            cause: IncompleteCause::Cancelled { source },
            limit: None,
            stats: RunStats::default(),
        };
        let mut request_owner = unlimited_test_output_owner();
        let mut record = settle(
            outcome,
            &ModelCheckLimits::default(),
            &mut request_owner,
            |_, _| panic!("cancelled work has no proof"),
            |_, _| panic!("cancelled work has no counterexample"),
        )
        .expect("cancelled outcome settles");
        record.verdict_cancellation = Some(snapshot);
        let diagnostic_stop = owner
            .retain(1)
            .expect_err("diagnostics observe the actual request cancellation without polling it");
        let cause =
            DiagnosticCause::from_native(DiagnosticStop::Budget(diagnostic_stop), None, &grant)
                .expect("move the original fixed native cause");
        let usage = owner.usage();
        record.load_buffering_diagnostics = Some(
            crate::RecordedDiagnosticStream::from_inline(DiagnosticWarningStream::Incomplete {
                warnings: vec![],
                cause,
                usage,
            })
            .expect("zero-grant cancellation needs no shared allocation"),
        );
        let terminal =
            record.into_cancelled_terminal(RequestIndex::new(4), BackendId::new("en-1"), source);
        assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
        assert!(matches!(
            terminal.value(),
            TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested
            })
        ));
        let stream = terminal
            .load_buffering_diagnostics()
            .expect("cancellation cannot drop the stream");
        let DiagnosticWarningStream::Incomplete {
            warnings,
            cause,
            usage: actual,
        } = stream.native()
        else {
            panic!("a denied diagnostic charge cannot become complete");
        };
        assert!(warnings.is_empty());
        assert!(matches!(
            cause.native_stop(),
            Some(DiagnosticStop::Budget(BudgetStop::Cancelled(
                CancelCause::Requested
            )))
        ));
        assert_eq!(*actual, usage);
        assert_eq!(owner.usage(), usage);
        assert_eq!(usage.retained_bytes, 0);
    }

    #[trace("FR-226-AC-13", "FR-276-AC-4")]
    #[test]
    fn native_model_terminal_handoff_keeps_genuine_verdict_cancellation() {
        let caller = Cancel::new();
        caller.cancel(CancelCause::Requested);
        let mut meter = filament_exact::Meter::new(ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
            projection_bytes: 0,
        })
        .with_cancel(caller.clone());
        meter
            .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one()))
            .expect_err("the genuine verdict charge polls its cancelled caller");
        let source = caller.tripped().expect("original verdict-phase denial");
        let outcome = ModelCheckOutcome::<ModelTransition>::Stopped {
            cause: IncompleteCause::Cancelled { source },
            limit: None,
            stats: RunStats::default(),
        };
        let mut request_owner = unlimited_test_output_owner();
        let mut record = settle(
            outcome,
            &ModelCheckLimits::default(),
            &mut request_owner,
            |_, _| panic!("cancelled work produced no proof"),
            |_, _| panic!("cancelled work produced no counterexample"),
        )
        .expect("cancelled outcome settles");
        let snapshot = VerdictCancellation::capture(&caller);
        record.verdict_cancellation = Some(snapshot);
        let terminal = record
            .into_terminal(RequestIndex::new(2), BackendId::new("en-1"))
            .expect("cancelled native settlement projects unchanged");
        assert!(matches!(
            terminal.value(),
            TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested
            })
        ));
        assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
        assert_eq!(
            terminal
                .verdict_cancellation()
                .expect("actual snapshot")
                .cause(),
            Some(CancelCause::Requested)
        );
        assert!(
            terminal.load_buffering_diagnostics().is_none(),
            "the model-only settlement has no protocol diagnostic producer"
        );
    }
}

#[cfg(test)]
mod shared_stop_outcome_tests {
    use super::*;
    use filament_exact::CancelCause;
    use ix_trace_rs::trace;

    #[trace("FR-126-AC-26", "FR-169-AC-8", "FSpec-FR-331-AC-87")]
    #[test]
    fn shared_stop_outcome_updates_stats_and_forwards_original_cause_handle() {
        let cause = std::sync::Arc::new(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        });
        let stats = RunStats {
            product_states: 3,
            ..RunStats::default()
        };
        let outcome = ModelCheckOutcome::<ModelTransition>::StoppedShared {
            cause: std::sync::Arc::clone(&cause),
            limit: None,
            stats: RunStats::default(),
        }
        .with_stats(stats);
        assert_eq!(outcome.stats(), stats);

        let mut request_owner = unlimited_test_output_owner();
        let record = settle(
            outcome,
            &ModelCheckLimits::default(),
            &mut request_owner,
            |_, _| panic!("a stopped run has no certificate to check"),
            |_, _| panic!("a stopped run has no counterexample to replay"),
        )
        .expect("sharing an already admitted stop cannot fail settlement");
        assert_eq!(record.exploration, Some(stats));
        let TerminalValue::IncompleteShared(retained) = record.value else {
            panic!("a non-limit shared cause remains shared in the terminal row");
        };
        assert!(std::sync::Arc::ptr_eq(&cause, &retained));
    }
}

#[cfg(test)]
mod retained_terminal_tests {
    use super::*;
    use crate::ExactRational;
    use filament_exact::{CancelCause, Integer, Rational};
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use ix_trace_rs::trace;

    fn record_with(value: TerminalValue) -> ModelCheckRecord {
        let mut request_owner = unlimited_test_output_owner();
        let mut record = settle(
            ModelCheckOutcome::<ModelTransition>::BoundReached {
                depth: 1,
                stats: RunStats::default(),
            },
            &ModelCheckLimits::default(),
            &mut request_owner,
            |_, _| panic!("a bound-reached run has no certificate"),
            |_, _| panic!("a bound-reached run has no counterexample"),
        )
        .expect("bound-reached settlement");
        record.value = value;
        record
    }

    fn dynamically_retained_cause() -> IncompleteCause {
        IncompleteCause::PrecisionBudget {
            lower: Box::new(ExactRational::new(Rational::from_integer(Integer::from(
                0_i64,
            )))),
            upper: Box::new(ExactRational::new(Rational::from_integer(Integer::from(
                1_i64,
            )))),
        }
    }

    #[trace("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    #[test]
    fn model_terminal_retention_splits_value_and_returns_original_on_denial() {
        let cause = dynamically_retained_cause();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::MAX,
        });
        let (terminal, native) = record_with(TerminalValue::Incomplete(cause))
            .into_terminal_retaining(
                RequestIndex::new(3),
                BackendId::new("en-1"),
                &mut owner,
                |_| None::<()>,
            )
            .expect("the owner admits one shared source");
        let crate::TerminalValue::IncompleteShared(terminal_cause) = terminal.storage_value()
        else {
            panic!("the terminal keeps its funded shared native cause")
        };
        let crate::TerminalValue::IncompleteShared(native_cause) = native.value.native_value()
        else {
            panic!("the model view keeps the sibling handle")
        };
        assert!(std::sync::Arc::ptr_eq(terminal_cause, native_cause));

        let mut denied_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        let denied_cause = dynamically_retained_cause();
        let denied_lower = match &denied_cause {
            IncompleteCause::PrecisionBudget { lower, .. } => lower.as_ref() as *const _,
            _ => unreachable!("the dynamic retention fixture has a precision source"),
        };
        let error = record_with(TerminalValue::Incomplete(denied_cause))
            .into_terminal_retaining(
                RequestIndex::new(3),
                BackendId::new("en-1"),
                &mut denied_owner,
                |_| None::<()>,
            )
            .expect_err("the owner refuses an unfunded source");
        let ModelCheckTerminalRetentionError::OutputAdmission { original, failure } = error else {
            panic!("the owner denial retains the source record")
        };
        assert!(matches!(
            &original.value,
            TerminalValue::Incomplete(IncompleteCause::PrecisionBudget { .. })
        ));
        let TerminalValue::Incomplete(IncompleteCause::PrecisionBudget { lower, .. }) =
            &original.value
        else {
            unreachable!("the denied source remains the original precision cause")
        };
        assert!(std::ptr::eq(denied_lower, lower.as_ref()));
        assert!(matches!(
            failure,
            OutputAdmissionFailure::OutputBytes { limit: 0, .. }
        ));
        assert_eq!(denied_owner.output_bytes(), 0);

        let mut invalid_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::MAX,
        });
        let error = record_with(TerminalValue::Refuted)
            .into_terminal_retaining(
                RequestIndex::new(3),
                BackendId::new("en-1"),
                &mut invalid_owner,
                |_| None::<()>,
            )
            .expect_err("a refuted value needs reproduced evidence before splitting");
        assert!(matches!(
            error,
            ModelCheckTerminalRetentionError::Terminal {
                refusal: TerminalRecordRefusal::RefutedWithoutCounterexample,
                ..
            }
        ));
        assert_eq!(invalid_owner.output_bytes(), 0);
    }

    #[trace("FR-226-AC-6", "FR-226-AC-13", "FSpec-FR-331-AC-87")]
    #[test]
    fn model_terminal_retention_shares_original_warnings_and_restores_them_on_denial() {
        let limits = filament_canonical::Limits::new(1024);
        let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
            .expect("canonical load transition");
        let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
            .expect("canonical store transition");
        let load_operation = load.operation().as_ptr();
        let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
        let warnings_storage = warnings.as_ptr();
        let mut record = record_with(TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        }));
        record.warnings = warnings.into();

        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::MAX,
        });
        let (terminal, native) = record
            .into_terminal_retaining(
                RequestIndex::new(3),
                BackendId::new("en-1"),
                &mut owner,
                |_| None::<()>,
            )
            .expect("the original warning list and value share one admitted source transaction");
        assert_eq!(native.warnings.as_ptr(), warnings_storage);
        let [RecordWarning::LoadBufferingShape { load, .. }] = &native.warnings[..] else {
            panic!("the native record retains its original warning");
        };
        assert_eq!(load.operation().as_ptr(), load_operation);
        assert_eq!(terminal.warnings().count(), 1);

        let mut value_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::MAX,
        });
        record_with(TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        }))
        .into_terminal_retaining(
            RequestIndex::new(3),
            BackendId::new("en-1"),
            &mut value_owner,
            |_| None::<()>,
        )
        .expect("the value-only baseline is admitted");
        let value_only_bytes = value_owner.output_bytes();

        let limits = filament_canonical::Limits::new(1024);
        let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
            .expect("canonical load transition");
        let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
            .expect("canonical store transition");
        let load_operation = load.operation().as_ptr();
        let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
        let warnings_storage = warnings.as_ptr();
        let mut record = record_with(TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        }));
        record.warnings = warnings.into();
        let mut denied_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: value_only_bytes,
        });
        let error = record
            .into_terminal_retaining(
                RequestIndex::new(3),
                BackendId::new("en-1"),
                &mut denied_owner,
                |_| None::<()>,
            )
            .expect_err("the same owner must admit the extra warning source too");
        let ModelCheckTerminalRetentionError::OutputAdmission { original, failure } = error else {
            panic!("the denial returns the original full native record");
        };
        assert_eq!(denied_owner.output_bytes(), 0);
        assert!(matches!(
            failure,
            OutputAdmissionFailure::OutputBytes { .. }
        ));
        assert_eq!(original.warnings.as_ptr(), warnings_storage);
        let [RecordWarning::LoadBufferingShape { load, .. }] = &original.warnings[..] else {
            panic!("warning denial keeps the original warning");
        };
        assert_eq!(load.operation().as_ptr(), load_operation);
        assert!(matches!(
            original.value,
            TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested
            })
        ));
    }
}

#[cfg(test)]
mod diagnostic_ownership_tests;
