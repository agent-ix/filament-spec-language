// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-833's `native-prove/1` lifecycle, over the shared FR-520 request
//! members and the existing analyze/provider settlement path.

use std::path::Path;

use filament_exact::Cancel;
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::Engine;
use fsl_analyze::provider::ProviderOptions;
use fsl_replay::OutcomeDocumentRead;
use ix_trace_rs::implements;

use super::{CommandLimits, RunError, RunLimits};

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

/// Read and settle a `native-prove/1` request with the linked FSL engines.
pub fn prove(
    path: &Path,
    negotiate: &dyn Negotiate,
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
    negotiate: &dyn Negotiate,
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
    negotiate: &dyn Negotiate,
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
    negotiate: &dyn Negotiate,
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
pub fn prove_with_providers_and_limits_and_certification(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    controls: ProveRunControls<'_>,
) -> Result<ProveResult, Box<RunError>> {
    let certification = controls.require_certified.map(|required| {
        if required {
            fsl_replay::CertificationPolicy::RequireCertified
        } else {
            fsl_replay::CertificationPolicy::AdmitAny
        }
    });
    let (run, sources) = super::analyze::run_prove(
        path,
        limits,
        caller,
        negotiate,
        providers,
        options,
        controls.cancel,
        certification,
    )
    .map_err(prove_request_refusal)?;
    let bytes = crate::outcome_format::settled_run_bytes(&run).map_err(|_| {
        Box::new(RunError {
            recording_retained: None,
            cause: super::RunCause::AnalyzeFault,
            sources: sources.clone(),
        })
    })?;
    let outcome = run
        .read_outcome(&bytes)
        .map_err(|error| prove_outcome_read_error(error, sources.clone()))?;
    Ok(ProveResult {
        exit_code: run.exit_code,
        outcome,
        sources,
    })
}

#[implements("FSpec-FR-833-AC-20")]
fn prove_outcome_read_error(
    error: fsl_replay::OutcomeReadError,
    sources: crate::Sources,
) -> Box<RunError> {
    Box::new(RunError {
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

    fn actual_missing_stream() -> fsl_replay::OutcomeReadError {
        let document = serde_json::json!({
            "format": "filament-outcome/1",
            "operation": "prove",
            "last_stage": "S4",
            "category": "success",
            "items": [{
                "request_index": 7,
                "category": "success",
                "result": "proved",
                "record": {"settled_by": "result", "result": "proved"},
                "accounting": {"request_index": 7, "settled_by": "result"}
            }],
            "diagnostics": [], "artifacts": [], "result": null,
            "registry": [], "aggregate": {"status": "complete", "gaps": []}
        });
        let bytes = serde_json::to_vec(&document).unwrap();
        let grant = fsl_foundation::budget::DiagnosticGrant {
            retained_bytes: 1_000_000,
            scalar_limits: fsl_replay::spine::default_accounting(1_000_000),
            max_candidates: 1_000_000,
        };
        let items = [fsl_replay::DiagnosticItemContext {
            request_index: fsl_foundation::RequestIndex::new(7),
            applicable: true,
            disposition_settled: false,
        }];
        fsl_replay::read_outcome_document_with_diagnostics(
            &bytes,
            fsl_replay::ReplayLimits::default(),
            &fsl_replay::DiagnosticReadContext {
                grant: Some(&grant),
                items: &items,
            },
        )
        .expect_err("an applicable Prove result with its stream removed is rejected")
    }

    #[test]
    #[trace("FSpec-FR-833-AC-20")]
    fn a_typed_shared_analyze_refusal_keeps_the_prove_operation_and_root_members() {
        let error = RunError::new(
            super::super::RunCause::AnalyzeRefused(Box::new(
                fsl_analyze::analyze::AnalyzeRefusal::InvocationRequired,
            )),
            crate::Sources::default(),
        );
        let document = error.outcome_document(fsl_replay::Operation::Prove);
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
        let read_error = actual_missing_stream();
        let error = prove_outcome_read_error(read_error, crate::Sources::default());
        assert!(matches!(
            error.cause,
            super::super::RunCause::AnalyzeOutcomeRead(
                super::super::AnalyzeReadError::Outcome(
                    fsl_replay::OutcomeReadError::Diagnostics(
                        fsl_replay::DiagnosticReadError::MissingStream(index)
                    )
                )
            ) if index == fsl_foundation::RequestIndex::new(7)
        ));
        assert_eq!(error.cause.code(), fsl_foundation::Code::InvalidResult);
        let document = error.outcome_document(fsl_replay::Operation::Prove);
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
