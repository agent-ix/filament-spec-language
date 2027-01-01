// SPDX-License-Identifier: AGPL-3.0-or-later
//! Context-bearing terminal output of the authenticated native proof worker.

use std::collections::BTreeMap;

use filament_exact::StorageLease;
use fsl_analyze::analyze::{
    document::{
        prove_recovery::{reserve_native_terminal, reserve_terminal_read, resize_terminal_workspace},
        EvalContext,
    },
    Counterexample,
};
use fsl_foundation::canonical_json;
use fsl_inspect::{CounterexampleOperations, RenderSources};
use serde_json::Value;

use super::*;

const RENDER_BYTES: u64 = 64 * 1024;

#[derive(Debug, thiserror::Error)]
pub enum NativeProofError {
    #[error(transparent)]
    Run(#[from] Box<RunError>),
    #[error(transparent)]
    Recovery(#[from] RecoveryRefusal),
}

/// Bytes generated only after the retained worker's native run settles.
pub struct NativeProofTerminal {
    outcome: Vec<u8>,
    render: Vec<u8>,
    commitment: NativeTerminalCommitment,
    _storage: StorageLease,
    _render_storage: StorageLease,
}

impl NativeProofTerminal {
    pub fn outcome_bytes(&self) -> &[u8] {
        &self.outcome
    }

    pub fn render_bytes(&self) -> &[u8] {
        &self.render
    }

    pub fn commitment(&self) -> NativeTerminalCommitment {
        self.commitment
    }
}

impl OpenedProve {
    /// The observer returns the exact commitment accepted by the private
    /// supervisor. Returning no commitment keeps providers from running.
    #[ix_trace_rs::implements("FR-621-AC-55")]
    #[allow(
        clippy::too_many_arguments,
        reason = "The native prove route retains its original inputs and observes the private ACK."
    )]
    pub fn settle_native_terminal(
        self,
        caller: &CommandLimits,
        negotiate: &mut dyn Negotiate,
        providers: Vec<Engine>,
        options: &ProviderOptions,
        require_certified: Option<bool>,
        observer: &mut dyn FnMut(ProveAdmission<'_, '_>) -> Option<RecoveryCommitment>,
        limits: RecoveryLimits,
        exec: &EvalContext<'_>,
    ) -> Result<NativeProofTerminal, NativeProofError> {
        let mut accepted = None;
        let run = self.settle_run(
            caller,
            negotiate,
            providers,
            options,
            require_certified,
            &mut |admission| {
                let Some(commitment) = observer(ProveAdmission {
                    members: admission.members,
                    selection: admission.selection,
                    execution: admission.execution,
                    ledger: admission.ledger,
                }) else {
                    return false;
                };
                if admission.recovery_binding(commitment.binding().run) != commitment.binding() {
                    return false;
                }
                accepted = Some(commitment);
                true
            },
        );
        let (run, sources) = run.map_err(|error| {
            if accepted.is_some() {
                if let Some(failure) = error
                    .cause
                    .codec_failure()
                    .and_then(fsl_replay::CauseCodecError::output_admission_failure)
                {
                    return NativeProofError::Recovery(RecoveryRefusal::ChargedProjection((*failure).into()));
                }
            }
            NativeProofError::Run(error)
        })?;
        let accepted = accepted.ok_or(RecoveryRefusal::Association)?;
        for item in run.items() {
            let index = item["request_index"].as_u64();
            if item["certificate"]["checker"] == fsl_replay::CertificateChecker::Closure.as_str()
                && (item["request"]["kind"] != "temporal-satisfaction"
                    || !run.records.iter().any(|record| {
                        u64::try_from(record.request_index().get()).ok() == index
                            && record
                                .backend()
                                .is_some_and(|backend| backend.as_str() == "en-1")
                            && matches!(
                                record.value(),
                                fsl_replay::TerminalValue::Proved {
                                    basis: fsl_replay::ProofBasis::Exhaustive,
                                    certification: fsl_replay::Certification::Certified,
                                }
                            )
                    }))
            {
                return Err(
                    RecoveryRefusal::UnavailableProjection("native EN-1 closure summary").into(),
                );
            }
            if item.get("counterexample").is_some() {
                let protocol = item["counterexample"]["subject"]["type"] == "protocol-subject";
                let retained = run.records.iter().any(|record| {
                    u64::try_from(record.request_index().get()).ok() == index
                        && record.backend().is_some_and(|backend| backend.as_str() == "en-1")
                        && matches!(record.value().native_value(), fsl_replay::TerminalValue::Refuted)
                });
                let checked = item["replay"]["reproduced"] == true
                    && run.counterexamples.iter().any(|evidence| {
                        u64::try_from(evidence.request_index.get()).ok() == index
                            && evidence.backend.as_str() == "en-1"
                            && matches!(
                                (&evidence.counterexample, protocol),
                                (Counterexample::Temporal { .. }, false)
                                    | (Counterexample::Protocol { .. }, true)
                            )
                    });
                let ordinary = ordinary_native_refutation(item, retained);
                if item["record"]["backend"] != "en-1"
                    || item["request"]["kind"] != "temporal-satisfaction"
                    || !(checked || ordinary)
                {
                    return Err(RecoveryRefusal::UnavailableProjection(
                        "native temporal finding",
                    )
                    .into());
                }
            }
        }
        let storage = reserve_native_terminal(&run.document, limits, exec)?;
        let replay_bytes = run.replay_input_bytes();
        let outcome = canonical_json::encode_value_with_limit(&run.document, limits.bytes.min(replay_bytes))
            .map_err(|error| match error {
                canonical_json::CanonicalJsonError::Encode(filament_canonical::Error::Limit(limit))
                    if limit.kind == filament_canonical::LimitKind::CanonicalBytes && limit.bound == replay_bytes =>
                {
                    RecoveryRefusal::ChargedProjection(ProofProjectionLimit::ReplayBytes {
                        bound: replay_bytes, needed: limit.required,
                    })
                }
                canonical_json::CanonicalJsonError::Encode(filament_canonical::Error::Limit(_)) => RecoveryRefusal::Limit,
                _ => RecoveryRefusal::Malformed,
            })?;
        let verified = read_prove_outcome(&run, &outcome, sources.clone())?;
        let mut render_storage = exec.builder().reserve(0).map_err(RecoveryRefusal::Stopped)?;
        let operations = sources.counterexample_operations();
        let mut signatures = BTreeMap::new();
        let mut remaining = RENDER_BYTES.min(limits.bytes);
        let mut allocated = 4096_u64;
        resize_terminal_workspace(&mut render_storage, Some(allocated), storage.bytes(), limits)?;
        for (operation, arity) in used_operations(verified.items()) {
            if let Some(parameters) = operations.checked_parameters(operation, arity) {
                if signatures.contains_key(operation) {
                    continue;
                }
                for label in std::iter::once(operation).chain(parameters.iter().map(String::as_str))
                {
                    let bytes = u64::try_from(label.len()).map_err(|_| RecoveryRefusal::Limit)?;
                    let cost = bytes
                        .checked_mul(6)
                        .and_then(|bytes| bytes.checked_add(32))
                        .ok_or(RecoveryRefusal::Limit)?;
                    remaining = remaining.checked_sub(cost).ok_or(RecoveryRefusal::Limit)?;
                    // Retain room for the map entry, its serialization
                    // tree, and the canonical output buffer before insertion.
                    allocated = allocated
                        .checked_add(cost.saturating_mul(3).saturating_add(256))
                        .ok_or(RecoveryRefusal::Limit)?;
                }
                resize_terminal_workspace(
                    &mut render_storage,
                    Some(allocated),
                    storage.bytes(),
                    limits,
                )?;
                signatures.insert(operation, parameters);
            }
        }
        let render = canonical_json::encode(&signatures).map_err(|_| RecoveryRefusal::Malformed)?;
        if u64::try_from(render.len()).map_or(true, |size| size > RENDER_BYTES.min(limits.bytes)) {
            return Err(RecoveryRefusal::Limit.into());
        }
        let commitment = NativeTerminalCommitment::for_verified_native(accepted, &outcome, &render);
        Ok(NativeProofTerminal {
            outcome,
            render,
            commitment,
            _storage: storage,
            _render_storage: render_storage,
        })
    }
}

#[implements("FR-127-AC-21")]
fn ordinary_native_refutation(item: &serde_json::Value, retained: bool) -> bool {
    retained
        && item["checking"] == "not-checked"
        && matches!(
            item["axes"]["settlement"].as_str(),
            Some("engine-finding" | "decisive-counterexample")
        )
        && item["counterexample"]["trace"] == "model"
        && item.get("replay").is_none()
}

#[cfg(test)]
mod tests {
    use super::ordinary_native_refutation;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FR-127-AC-21")]
    fn authenticated_prove_accepts_decisive_ordinary_model_witness() {
        let item = json!({
            "checking": "not-checked",
            "axes": {"settlement": "decisive-counterexample"},
            "counterexample": {"trace": "model"}
        });
        assert!(ordinary_native_refutation(&item, true));
        assert!(!ordinary_native_refutation(&item, false));

        let mut replayed = item.clone();
        replayed["replay"] = json!({"reproduced": true});
        assert!(!ordinary_native_refutation(&replayed, true));

        let mut checked = item;
        checked["checking"] = json!("checked");
        assert!(!ordinary_native_refutation(&checked, true));
    }
}

/// Parent-side accepted terminal and its bounded checked renderer provision.
pub struct VerifiedNativeProof<'a> {
    proof: VerifiedProof<'a>,
    render_sources: RenderSources,
    _render_storage: StorageLease,
}

impl VerifiedNativeProof<'_> {
    pub fn outcome(&self) -> &OutcomeDocumentRead {
        self.proof.outcome()
    }

    pub fn render_sources(&self) -> &RenderSources {
        &self.render_sources
    }
}

/// Read the native terminal after the supervisor authenticates its post-ACK
/// frame and before the final authoritative publication stop check.
pub fn verify_native_prove_terminal<'a>(
    admission: &'a AcknowledgedRecovery,
    outcome: &[u8],
    render: &[u8],
    expected: NativeTerminalCommitment,
    limits: RecoveryLimits,
    exec: &EvalContext<'_>,
) -> Result<VerifiedNativeProof<'a>, RecoveryRefusal> {
    let size = u64::try_from(render.len()).map_err(|_| RecoveryRefusal::Limit)?;
    if size > RENDER_BYTES.min(limits.bytes) {
        return Err(RecoveryRefusal::Limit);
    }
    let proof = admission.verify_native_worker(outcome, render, expected, exec)?;
    let storage = reserve_terminal_read(
        render,
        limits.projected_nodes,
        proof.retained_workspace_bytes(),
        limits,
        exec,
    )?;
    let signatures: BTreeMap<String, Vec<String>> =
        serde_json::from_slice(render).map_err(|_| RecoveryRefusal::Malformed)?;
    if canonical_json::encode(&signatures).map_err(|_| RecoveryRefusal::Malformed)? != render {
        return Err(RecoveryRefusal::Malformed);
    }
    for (operation, names) in &signatures {
        if names
            .iter()
            .any(|name| name.is_empty() || name.chars().any(char::is_control))
            || !used_operations(proof.outcome().items())
                .any(|(used, arity)| used == operation && arity == names.len())
        {
            return Err(RecoveryRefusal::Association);
        }
    }
    let operations =
        CounterexampleOperations::from_private_signatures(signatures.into_iter().collect());
    let render_sources = RenderSources::from_sources([]).with_counterexample_operations(operations);
    Ok(VerifiedNativeProof {
        proof,
        render_sources,
        _render_storage: storage,
    })
}

fn used_operations(items: &[Value]) -> impl Iterator<Item = (&str, usize)> {
    items
        .iter()
        .filter(|item| item["counterexample"]["subject"]["type"] != "protocol-subject")
        .flat_map(|item| {
            let counterexample = &item["counterexample"];
            ["prefix", "loop"]
                .into_iter()
                .flat_map(move |name| counterexample[name].as_array().into_iter().flatten())
        })
        .filter_map(|step| {
            let transition = &step["transition"];
            Some((
                transition["operation"].as_str()?,
                transition["arguments"].as_array()?.len(),
            ))
        })
}
