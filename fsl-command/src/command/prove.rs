// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-833's `native-prove/1` lifecycle, over the shared FR-520 request
//! members and the existing analyze/provider settlement path.

use std::path::Path;

use filament_exact::Cancel;
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::Engine;
use fsl_analyze::provider::ProviderOptions;
use fsl_replay::{read_outcome_document, OutcomeDocumentRead};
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
        path, limits, caller, negotiate, providers, options, None, cancel,
    )
}

/// [`prove_with_providers_and_limits`] with a caller-selected
/// `require_certified` override. `None` preserves the request member and
/// assurance-profile default; `Some` has the same precedence as the native
/// request's explicit member.
#[implements("FSpec-FR-833-AC-14")]
pub fn prove_with_providers_and_limits_and_certification(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    require_certified: Option<bool>,
    cancel: &Cancel,
) -> Result<ProveResult, Box<RunError>> {
    let certification = require_certified.map(|required| {
        if required {
            fsl_replay::CertificationPolicy::RequireCertified
        } else {
            fsl_replay::CertificationPolicy::AdmitAny
        }
    });
    let run = super::analyze::run_with_operation(
        path,
        limits,
        caller,
        negotiate,
        providers,
        options,
        cancel,
        fsl_replay::Operation::Prove,
        certification,
    )?;
    let bytes = run.value.to_bytes().map_err(|_| {
        Box::new(RunError {
            cause: super::RunCause::AnalyzeFault,
            sources: run.sources.clone(),
        })
    })?;
    let outcome = read_outcome_document(&bytes).map_err(|_| {
        Box::new(RunError {
            cause: super::RunCause::AnalyzeFault,
            sources: run.sources.clone(),
        })
    })?;
    Ok(ProveResult {
        exit_code: run.exit_code,
        outcome,
        sources: run.sources,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-833-AC-20")]
    fn a_typed_shared_analyze_refusal_keeps_the_prove_operation_and_root_members() {
        let error = RunError {
            cause: super::super::RunCause::AnalyzeRefused(Box::new(
                fsl_analyze::analyze::AnalyzeRefusal::InvocationRequired,
            )),
            sources: crate::Sources::default(),
        };
        let document = error.outcome_document(fsl_replay::Operation::Prove);
        let bytes = fsl_foundation::canonical_json::encode(&document).unwrap();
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
                "record": {"settled_by": "disposition"}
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
                "result": "proved"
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
                "record": {"settled_by": "result", "result": "proved"}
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
    #[trace("FSpec-FR-833-AC-14")]
    fn caller_certification_override_matches_the_explicit_request_member() {
        let (case, path) = prepare_source_case();
        let mut explicit: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&path).expect("prove request")).unwrap();
        explicit["request"]["require_certified"] = serde_json::Value::Bool(true);
        let explicit_path = case.json("prove-require-certified.json", &explicit);

        let overridden = prove_with_providers_and_limits_and_certification(
            &path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &crate::negotiation::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            Some(true),
            &Cancel::new(),
        )
        .expect("the caller override is admitted");
        let explicit = prove(&explicit_path, &crate::negotiation::Fr290, &Cancel::new())
            .expect("the explicit request member is admitted");
        assert_eq!(overridden.exit_code, explicit.exit_code);
        assert_eq!(
            overridden.outcome.to_bytes().unwrap(),
            explicit.outcome.to_bytes().unwrap()
        );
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

    #[test]
    #[trace("FSpec-FR-833-AC-15")]
    fn invalid_request_certification_is_refused_before_the_caller_override() {
        let (case, path) = prepare_source_case();
        let mut request: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&path).expect("prove request")).unwrap();
        request["request"]["require_certified"] = serde_json::json!("yes");
        let path = case.json("prove-invalid-certification.json", &request);

        let error = prove_with_providers_and_limits_and_certification(
            &path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &crate::negotiation::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            Some(true),
            &Cancel::new(),
        )
        .expect_err("a non-boolean request member remains a refusal");
        let document = serde_json::to_value(error.outcome_document(fsl_replay::Operation::Prove))
            .expect("the refusal document is JSON");
        assert_eq!(document["category"], "refusal");
        assert_eq!(document["diagnostics"][0]["code"], "invalid-request");
        assert!(document["diagnostics"][0]["message"]
            .as_str()
            .is_some_and(|message| message.contains("require_certified")));
    }
}
