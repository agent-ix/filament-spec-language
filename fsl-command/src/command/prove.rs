// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-833's `native-prove/1` lifecycle, over the shared FR-520 request
//! members and the existing analyze/provider settlement path.

use std::{
    path::{Path, PathBuf},
    time::Duration,
};

use filament_exact::{Cancel, StorageBudget, StorageLease};
pub use fsl_analyze::analyze::document::prove_recovery::{
    AcknowledgedRecovery, AdmittedRecovery, EncodedRecovery, RecoveredProof, RecoveryBinding,
    RecoveryCommitment, RecoveryLimits, RecoveryRefusal, VerifiedProof,
};
pub use fsl_analyze::analyze::document::ProveMember;
use fsl_analyze::analyze::document::{AnalyzeSelection, Negotiate, SettledRun};
use fsl_analyze::analyze::Engine;
use fsl_analyze::provider::ProviderOptions;
use fsl_replay::OutcomeDocumentRead;
use ix_trace_rs::implements;

use super::{CommandLimits, RunError, RunLimits};

mod terminal;
pub use fsl_analyze::analyze::document::prove_recovery::{NativeTerminalCommitment, ProofProjectionLimit};
pub use terminal::{
    verify_native_prove_terminal, NativeProofError, NativeProofTerminal, VerifiedNativeProof,
};

/// The supervisor's request bytes, interpreted by the native prove decoder
/// without opening any paths named by the request.
#[doc(hidden)]
pub struct RecoveryRequest {
    binding: RecoveryBinding,
    explicit_members: usize,
}

impl RecoveryRequest {
    /// Read a framed raw request's deadline with the same decoder as the worker.
    /// The supervisor supplies bytes already admitted by its channel limit.
    pub fn request_milliseconds(request: &[u8]) -> Result<Option<u64>, Box<RunError>> {
        super::analyze::deadline::request_milliseconds(request)
            .map_err(|cause| RunError::unlocated(fsl_replay::Operation::Prove, cause))
    }

    /// Bind the retained raw bytes and original explicit member count.
    pub fn from_retained(
        request: &[u8],
        run: [u8; 32],
        limits: RecoveryLimits,
        exec: &fsl_analyze::analyze::document::EvalContext<'_>,
    ) -> Result<Self, RecoveryRefusal> {
        use fsl_analyze::analyze::document::prove_recovery::reserve_workspace;
        use sha2::{Digest, Sha256};

        let bytes = u64::try_from(request.len()).map_err(|_| RecoveryRefusal::Limit)?;
        let _storage = reserve_workspace(bytes, limits, exec)?;
        let explicit_members = super::analyze::prove_explicit_member_count(request)
            .map_err(|_| RecoveryRefusal::Malformed)?;
        if explicit_members == 0 {
            return Err(RecoveryRefusal::Inventory);
        }
        Ok(Self {
            binding: RecoveryBinding {
                run,
                request_sha256: Sha256::digest(request).into(),
            },
            explicit_members,
        })
    }

    pub fn binding(&self) -> RecoveryBinding {
        self.binding
    }

    /// Validate against the original producer's independently supplied commitment.
    pub fn admit(
        &self,
        receipt: &[u8],
        expected: RecoveryCommitment,
        limits: RecoveryLimits,
        exec: &fsl_analyze::analyze::document::EvalContext<'_>,
    ) -> Result<AdmittedRecovery, RecoveryRefusal> {
        AdmittedRecovery::from_worker(
            receipt,
            self.binding,
            self.explicit_members,
            expected,
            limits,
            exec,
        )
    }
}

/// A one-shot, bounded request acquisition for the supervised native prove
/// worker. It holds the original byte buffer and its request directory.
#[doc(hidden)]
pub struct OpenedProve {
    directory: PathBuf,
    bytes: Vec<u8>,
    limits: RunLimits,
    deadline: super::analyze::deadline::PreparedDeadline,
    request_milliseconds: Option<u64>,
    _storage: StorageLease,
}

impl OpenedProve {
    /// Open the request before reading its dependent files or starting providers.
    /// `cancel` is the existing supervised worker's effective cancellation.
    pub fn open(
        path: &Path,
        limits: RunLimits,
        caller: &CommandLimits,
        cancel: &Cancel,
        storage: &StorageBudget,
    ) -> Result<Self, Box<RunError>> {
        super::analyze::require_prove_limits(caller)?;
        let operation = fsl_replay::Operation::Prove;
        let error = |cause| RunError::unlocated(operation, cause);
        let deadline = super::analyze::deadline::PreparedDeadline::supervised(
            cancel,
            Duration::from_millis(limits.deadline_ms(caller.deadline_ms())),
        );
        let path =
            std::path::absolute(path).map_err(|source| error(super::input_io(path, source)))?;
        let directory = path.parent().unwrap_or(Path::new(".")).to_owned();
        // The reader grows its byte vector and probes one extra byte. Admit
        // capacity before the file is opened, and retain the actual allocation.
        let capacity = filament_exact::length_amount(limits.request_bytes)
            .checked_add(1)
            .and_then(|bytes| bytes.checked_mul(2))
            .and_then(|bytes| {
                bytes.checked_add(filament_exact::length_amount(directory.capacity()))
            })
            .ok_or_else(|| {
                error(super::RunCause::Limit(
                    super::IntakeLimitKind::RequestBytes {
                        maximum: limits.request_bytes,
                    },
                ))
            })?;
        let mut storage = storage
            .reserve(capacity)
            .map_err(|stop| error(super::native_join_stop(stop)))?;
        let bytes = super::read_request(operation, &path, limits.request_bytes, cancel)?;
        let retained = filament_exact::length_amount(bytes.capacity())
            .saturating_add(filament_exact::length_amount(directory.capacity()));
        storage
            .resize(retained)
            .map_err(|stop| error(super::native_join_stop(stop)))?;
        let request_milliseconds = RecoveryRequest::request_milliseconds(&bytes)?;
        super::runtime_sources::validate_bytes(&bytes).map_err(error)?;
        Ok(Self {
            directory,
            bytes,
            limits,
            deadline,
            request_milliseconds,
            _storage: storage,
        })
    }

    pub fn request_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn request_milliseconds(&self) -> Option<u64> {
        self.request_milliseconds
    }

    /// Consume the acquired bytes using the existing native prove path.
    pub fn settle_with_admission_observer(
        self,
        caller: &CommandLimits,
        negotiate: &mut dyn Negotiate,
        providers: Vec<Engine>,
        options: &ProviderOptions,
        require_certified: Option<bool>,
        observer: &mut dyn FnMut(ProveAdmission<'_, '_>) -> bool,
    ) -> Result<ProveResult, Box<RunError>> {
        let (run, sources) = self.settle_run(
            caller,
            negotiate,
            providers,
            options,
            require_certified,
            observer,
        )?;
        finish_prove(run, sources)
    }

    fn settle_run(
        self,
        caller: &CommandLimits,
        negotiate: &mut dyn Negotiate,
        providers: Vec<Engine>,
        options: &ProviderOptions,
        require_certified: Option<bool>,
        observer: &mut dyn FnMut(ProveAdmission<'_, '_>) -> bool,
    ) -> Result<(SettledRun, crate::Sources), Box<RunError>> {
        super::analyze::require_prove_limits(caller)?;
        let certification = require_certified.map(certification_override);
        self.deadline
            .run_supervised(|deadline| {
                deadline.shorten(Some(caller.deadline_ms()));
                super::analyze::run_prove_bytes(
                    &self.directory,
                    &self.bytes,
                    self.limits,
                    caller,
                    negotiate,
                    providers,
                    options,
                    certification,
                    Some(observer),
                    deadline,
                    self.request_milliseconds,
                )
            })
            .map_err(|cause| RunError::unlocated(fsl_replay::Operation::Prove, cause))
            .map_err(prove_request_refusal)
    }
}

/// A settled `prove` request with its schema-validated FR-286 document.
#[derive(Debug)]
pub struct ProveResult {
    /// FR-285's exit code for the outcome category.
    pub exit_code: u8,
    /// The complete `prove` result document.
    pub outcome: OutcomeDocumentRead,
    /// Sources admitted while producing this outcome.
    pub sources: crate::Sources,
}

/// Caller-selected controls for one provider-backed `prove` run.
pub struct ProveRunControls<'a> {
    /// Optional override for the request's certification policy.
    pub require_certified: Option<bool>,
    /// Cancellation shared with the underlying analyze settlement.
    pub cancel: &'a Cancel,
}

/// The resolved members and original selection presented for approval before
/// a supervised prove execution.
pub struct ProveAdmission<'a, 'run> {
    pub members: &'a [ProveMember],
    pub selection: &'a AnalyzeSelection<'run>,
    pub(super) execution: &'a super::analyze::AnalyzeExecution<'run>,
    pub(super) ledger: &'a fsl_analyze::analyze::document::SettledLedger,
}

impl ProveAdmission<'_, '_> {
    /// Borrow the bounded raw request retained by this native acquisition.
    /// The private supervisor can check these bytes against the binding and
    /// the independently vouched receipt commitment from the authenticated
    /// worker. The borrow lasts only for this admission.
    #[doc(hidden)]
    pub fn opened_request_bytes(&self) -> &[u8] {
        self.execution.opened_request_bytes()
    }

    /// Bind the private session to the exact bytes this native worker read.
    #[doc(hidden)]
    pub fn recovery_binding(&self, run: [u8; 32]) -> RecoveryBinding {
        self.execution.prove_recovery_binding(run)
    }

    /// Produce the private receipt before acknowledging a supervised proof.
    /// The supplied execution context funds receipt projection and retention.
    #[doc(hidden)]
    pub fn project_recovery(
        &self,
        binding: RecoveryBinding,
        limits: RecoveryLimits,
        exec: &fsl_analyze::analyze::document::EvalContext<'_>,
    ) -> Result<EncodedRecovery, RecoveryRefusal> {
        self.execution
            .project_prove_recovery(self.ledger, binding, limits, exec)
    }
}

/// Read and settle a `native-prove/1` request with the linked FSL engines.
pub fn prove(
    path: &Path,
    negotiate: &mut dyn Negotiate,
    cancel: &Cancel,
) -> Result<ProveResult, Box<RunError>> {
    prove_with_limits(
        path,
        RunLimits::default(),
        &CommandLimits::prove(),
        negotiate,
        cancel,
    )
}

/// [`prove`] with caller-selected request and dependent-file byte limits.
pub fn prove_with_limits(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    cancel: &Cancel,
) -> Result<ProveResult, Box<RunError>> {
    prove_with_providers_and_limits(
        path,
        limits,
        caller,
        negotiate,
        Vec::new(),
        &ProviderOptions::default(),
        cancel,
    )
}

/// [`prove`] with caller-started process providers and their FSpec FR-462
/// configuration.
pub fn prove_with_providers(
    path: &Path,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    cancel: &Cancel,
) -> Result<ProveResult, Box<RunError>> {
    prove_with_providers_and_limits(
        path,
        RunLimits::default(),
        &CommandLimits::prove(),
        negotiate,
        providers,
        options,
        cancel,
    )
}

/// [`prove_with_providers`] with caller-selected request and dependent-file
/// byte limits and operation-specific setting limits.
#[implements("FSpec-FR-833-AC-1", "FSpec-FR-833-AC-2")]
pub fn prove_with_providers_and_limits(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    cancel: &Cancel,
) -> Result<ProveResult, Box<RunError>> {
    prove_with_providers_and_limits_and_certification(
        path,
        limits,
        caller,
        negotiate,
        providers,
        options,
        ProveRunControls {
            require_certified: None,
            cancel,
        },
    )
}

/// [`prove_with_providers_and_limits`] with a caller-selected
/// `require_certified` override. `None` preserves the request member and
/// assurance-profile default; `Some` has the same precedence as the native
/// request's explicit member.
#[implements("FSpec-FR-833-AC-14")]
#[implements("FSpec-FR-331-AC-81", "FSpec-FR-833-AC-20")]
#[implements("FR-287-AC-15")]
pub fn prove_with_providers_and_limits_and_certification(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    controls: ProveRunControls<'_>,
) -> Result<ProveResult, Box<RunError>> {
    prove_with_admission(
        path, limits, caller, negotiate, providers, options, controls, None,
    )
}

/// Run native prove after a supervisor accepts the whole admitted inventory.
/// The observer is called once on successful admission, before proof execution.
/// Returning false refuses execution.
#[implements("FSpec-FR-833-AC-2")]
pub fn prove_with_admission_observer(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    controls: ProveRunControls<'_>,
    observer: &mut dyn FnMut(ProveAdmission<'_, '_>) -> bool,
) -> Result<ProveResult, Box<RunError>> {
    prove_with_admission(
        path,
        limits,
        caller,
        negotiate,
        providers,
        options,
        controls,
        Some(observer),
    )
}

fn prove_with_admission(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    controls: ProveRunControls<'_>,
    observer: Option<&mut dyn FnMut(ProveAdmission<'_, '_>) -> bool>,
) -> Result<ProveResult, Box<RunError>> {
    let certification = controls.require_certified.map(certification_override);
    let (run, sources) = super::analyze::run_prove(
        path,
        limits,
        caller,
        negotiate,
        providers,
        options,
        controls.cancel,
        certification,
        observer,
    )
    .map_err(prove_request_refusal)?;
    finish_prove(run, sources)
}

fn certification_override(required: bool) -> fsl_replay::CertificationPolicy {
    if required {
        fsl_replay::CertificationPolicy::RequireCertified
    } else {
        fsl_replay::CertificationPolicy::AdmitAny
    }
}

fn finish_prove(run: SettledRun, sources: crate::Sources) -> Result<ProveResult, Box<RunError>> {
    let bytes = crate::outcome_format::settled_run_bytes(&run).map_err(|_| {
        Box::new(RunError {
            operation: fsl_replay::Operation::Prove,
            recording_retained: None,
            cause: super::RunCause::AnalyzeFault,
            sources: sources.clone(),
        })
    })?;
    let outcome = read_prove_outcome(&run, &bytes, sources.clone())?;
    Ok(ProveResult {
        exit_code: run.exit_code,
        outcome,
        sources,
    })
}

#[implements("FSpec-FR-833-AC-20")]
fn read_prove_outcome(
    run: &SettledRun,
    bytes: &[u8],
    sources: crate::Sources,
) -> Result<OutcomeDocumentRead, Box<RunError>> {
    run.read_outcome(bytes)
        .map_err(|error| prove_outcome_read_error(error, sources))
}

#[implements("FSpec-FR-833-AC-20")]
fn prove_outcome_read_error(
    error: fsl_replay::OutcomeReadError,
    sources: crate::Sources,
) -> Box<RunError> {
    Box::new(RunError {
        operation: fsl_replay::Operation::Prove,
        recording_retained: None,
        cause: super::RunCause::AnalyzeOutcomeRead(super::AnalyzeReadError::Outcome(error)),
        sources,
    })
}

/// A refusal of the analyze reader that prove shares, named as the prove
/// request's own.
fn prove_request_refusal(mut error: Box<RunError>) -> Box<RunError> {
    error.cause = match std::mem::replace(&mut error.cause, super::RunCause::AnalyzeFault) {
        super::RunCause::AnalyzeRequest { member, reason } => {
            super::RunCause::ProveRequest { member, reason }
        }
        cause => cause,
    };
    error
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay::read_outcome_document;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-833-AC-20")]
    fn a_typed_shared_analyze_refusal_keeps_the_prove_operation_and_root_members() {
        let error = RunError::new(
            fsl_replay::Operation::Prove,
            super::super::RunCause::AnalyzeRefused(Box::new(
                fsl_analyze::analyze::AnalyzeRefusal::InvocationRequired,
            )),
            crate::Sources::default(),
        );
        let document = error.outcome_document();
        let bytes = crate::outcome_format::outcome_document_bytes(&document).unwrap();
        let read = read_outcome_document(&bytes).expect("the prove refusal matches the schema");
        assert_eq!(read.operation(), fsl_replay::Operation::Prove);
        assert!(read
            .registry()
            .expect("prove registry is present")
            .is_empty());
        assert_eq!(
            read.aggregate().expect("prove aggregate is present"),
            &serde_json::json!({"status":"incomplete", "gaps":[]})
        );
        assert_eq!(read.diagnostics()[0]["code"], "invalid-request");
    }

    #[test]
    #[trace("FSpec-FR-833-AC-20")]
    fn a_prove_disposition_has_no_invented_terminal_result() {
        let mut document = serde_json::json!({
            "format": "filament-outcome/1",
            "operation": "prove",
            "last_stage": "S4",
            "category": "refusal",
            "items": [{
                "request_index": 0,
                "category": "refusal",
                "record": {"settled_by": "disposition"},
                "accounting": {"request_index": 0, "settled_by": "disposition"}
            }],
            "diagnostics": [],
            "artifacts": [],
            "result": null,
            "registry": [],
            "aggregate": {"status": "incomplete", "gaps": []}
        });
        let read = OutcomeDocumentRead::prove(document.clone())
            .expect("a disposition has no terminal result member");
        assert!(read.items()[0].get("result").is_none());

        document["items"][0]["result"] = serde_json::json!("invalid-request");
        assert!(OutcomeDocumentRead::prove(document).is_err());
    }

    #[test]
    #[trace("FSpec-FR-833-AC-20")]
    fn a_prove_result_without_its_fr331_record_is_rejected() {
        let document = serde_json::json!({
            "format": "filament-outcome/1",
            "operation": "prove",
            "last_stage": "S4",
            "category": "success",
            "items": [{
                "request_index": 0,
                "category": "success",
                "result": "proved",
                "accounting": {"request_index": 0, "settled_by": "result"}
            }],
            "diagnostics": [],
            "artifacts": [],
            "result": null,
            "registry": [],
            "aggregate": {"status": "complete", "gaps": []}
        });
        assert!(OutcomeDocumentRead::prove(document).is_err());
    }

    #[test]
    #[trace("FSpec-FR-833-AC-20")]
    fn a_result_settled_prove_item_keeps_its_fr331_record_and_result() {
        let document = serde_json::json!({
            "format": "filament-outcome/1",
            "operation": "prove",
            "last_stage": "S4",
            "category": "success",
            "items": [{
                "request_index": 0,
                "category": "success",
                "result": "proved",
                "record": {"settled_by": "result", "result": "proved"},
                "accounting": {"request_index": 0, "settled_by": "result"}
            }],
            "diagnostics": [],
            "artifacts": [],
            "result": null,
            "registry": [],
            "aggregate": {"status": "complete", "gaps": []}
        });
        let read = OutcomeDocumentRead::prove(document)
            .expect("a result-settled prove item retains its FR-331 record");
        assert_eq!(read.items()[0]["result"], "proved");
        assert_eq!(read.items()[0]["record"]["settled_by"], "result");
    }

    #[test]
    #[trace("FSpec-FR-833-AC-20")]
    fn a_prove_reread_keeps_missing_stream_index_and_writes_a_canonical_refusal() {
        let mut run = super::super::analyze::actual_missing_stream_prove_run();
        assert_eq!(run.document["items"][0]["result"], "proved");
        assert!(run.document["items"][0]
            .get("load_buffering_diagnostics")
            .is_some());
        run.document["items"][0]
            .as_object_mut()
            .unwrap()
            .remove("load_buffering_diagnostics");
        let bytes = crate::outcome_format::settled_run_bytes(&run)
            .expect("the mutated actual Prove run encodes canonically");
        let error = read_prove_outcome(&run, &bytes, crate::Sources::default())
            .expect_err("the final Prove reader rejects the missing native stream");
        assert!(matches!(
            error.cause,
            super::super::RunCause::AnalyzeOutcomeRead(
                super::super::AnalyzeReadError::Outcome(
                    fsl_replay::OutcomeReadError::Diagnostics(
                        fsl_replay::DiagnosticReadError::MissingStream(index)
                    )
                )
            ) if index == fsl_foundation::RequestIndex::new(0)
        ));
        assert_eq!(error.cause.code(), fsl_foundation::Code::InvalidResult);
        let document = error.outcome_document();
        let bytes = crate::outcome_format::outcome_document_bytes(&document).unwrap();
        let read = read_outcome_document(&bytes)
            .expect("the refused Prove document round-trips through the canonical reader");
        assert_eq!(read.operation(), fsl_replay::Operation::Prove);
        assert_eq!(read.category(), "refusal");
    }

    #[test]
    #[trace("FSpec-FR-833-AC-14")]
    fn caller_false_overrides_a_true_request_member() {
        use fsl_replay::CertificationPolicy::{AdmitAny, RequireCertified};

        assert_eq!(
            super::super::analyze::apply_certification_override(
                Some(AdmitAny),
                Some(RequireCertified)
            ),
            Some(AdmitAny)
        );
    }
}
