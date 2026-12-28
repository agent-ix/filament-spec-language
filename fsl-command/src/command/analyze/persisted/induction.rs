// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reproduce a stored induction assignment against the independently selected declaration.

use super::{replay_stop, AnalyzeReadError};
use filament_semantic_value::supplied_stop::SuppliedCause;
use fsl_analyze::value_check::ValueCounterexample;
use fsl_eval::context::EvalContext;
use fsl_replay::value_check::{InductionObligation, ValueTarget};
use fsl_replay::ReplayRefusal;
use ix_trace_rs::implements;
use serde_json::Value;
use std::collections::BTreeMap;

const INVALID_VALUE: AnalyzeReadError = AnalyzeReadError::Context("/items/counterexample/value");

/// Recheck a proof only after the parent admitted its exact item and basis.
#[implements("FR-621-AC-48")]
#[implements("FR-621-AC-51")]
pub(super) fn verify_certificate(
    inputs: &super::AnalyzeInputs<'_>,
    selection: &super::AnalyzeSelection<'_>,
    target: &ValueTarget<'_>,
    index: fsl_foundation::RequestIndex,
    certificate: &Value,
    graph: &fsl_package_base::wire_id::WireGraph,
    ctx: &mut EvalContext<'_>,
) -> Result<(), AnalyzeReadError> {
    use fsl_analyze::provider::{
        induction_check_limits, AuthoredInductionDocument, AuthoredInductionScope,
        InductionEvidenceRefusal,
    };
    use serde::Deserialize;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Certificate {
        identity: Value,
        checker: String,
        accepted: bool,
        document: AuthoredInductionDocument,
    }

    fn evidence_error(error: InductionEvidenceRefusal) -> AnalyzeReadError {
        match error {
            InductionEvidenceRefusal::Stopped(stop)
            | InductionEvidenceRefusal::Encoding(
                fsl_analyze::provider::InductionEncodingRefusal::Stopped(stop),
            ) => AnalyzeReadError::from(stop),
            InductionEvidenceRefusal::Unverified(fsl_replay::SmtProofCheck::Stopped(
                fsl_replay::IncompleteCause::Stopped { stop },
            )) => replay_stop(fsl_replay_base::outcome::Stop::Stopped(stop)),
            refusal => AnalyzeReadError::InductionCertificate(Box::new(refusal)),
        }
    }

    let certificate = Certificate::deserialize(certificate)?;
    if certificate.checker != fsl_replay::CertificateChecker::SmtProof.as_str()
        || !certificate.accepted
    {
        return Err(AnalyzeReadError::Context("/items/certificate"));
    }
    let scope = match &inputs.package {
        super::Package::Source(package) => {
            let emission = selection
                .source_emission()
                .ok_or(AnalyzeReadError::Context(
                    "/items/certificate/document/scope",
                ))?;
            AuthoredInductionScope::from_source(
                target,
                index,
                package,
                emission,
                inputs.limits.subject.emit,
                graph,
                ctx,
            )
        }
        super::Package::Admitted(package, bytes, supply, _) => AuthoredInductionScope::from_input(
            target,
            index,
            package.name(),
            bytes,
            supply
                .dependencies
                .iter()
                .map(|dependency| (dependency.identity.as_str(), dependency.bytes.as_ref())),
            graph,
            ctx,
        ),
    }
    .map_err(evidence_error)?;
    if certificate.identity != scope.certificate_identity(target).map_err(evidence_error)? {
        return Err(AnalyzeReadError::Context("/items/certificate/identity"));
    }
    let limits = induction_check_limits(&inputs.limits.engines);
    let domain = target
        .induction()
        .ok_or_else(|| evidence_error(InductionEvidenceRefusal::Scope))?
        .domain();
    if certificate.document.is_exact() {
        use filament_exact::{RoundingMode, ValueType};
        let exact_domain = match domain {
            ValueType::Rational(_) => true,
            ValueType::Decimal(decimal) => decimal.rounding() == RoundingMode::Exact,
            _ => false,
        };
        if !exact_domain {
            return Err(evidence_error(InductionEvidenceRefusal::Response));
        }
        let original = inputs
            .authored_induction_handoff()
            .or_else(|| selection.source_authored_induction_handoff())
            .ok_or_else(|| evidence_error(InductionEvidenceRefusal::Scope))?;
        return certificate
            .document
            .verify_exact(&scope, original, target, &limits, ctx)
            .map_err(evidence_error);
    }
    if !matches!(domain, filament_exact::ValueType::Integer) {
        return Err(evidence_error(InductionEvidenceRefusal::Response));
    }
    let admitted = match &inputs.package {
        super::Package::Source(_) => selection.source_admitted_package(),
        super::Package::Admitted(admitted, _, _, _) => Some(*admitted),
    }
    .ok_or(AnalyzeReadError::Context(
        "/items/certificate/document/scope",
    ))?;
    certificate
        .document
        .verify(&scope, admitted, target.claim(), &limits, ctx)
        .map_err(evidence_error)
}

#[implements("FSpec-FR-347-AC-3")]
fn conversion_error(refusal: ReplayRefusal) -> AnalyzeReadError {
    match refusal {
        ReplayRefusal::Stopped(record) => {
            replay_stop(fsl_replay_base::outcome::Stop::Stopped(record))
        }
        ReplayRefusal::ValueMaterialization(stop) => AnalyzeReadError::Stopped(stop),
        ReplayRefusal::Fault(fault) => AnalyzeReadError::Evaluation(fault),
        ReplayRefusal::Storage { .. } => AnalyzeReadError::ReplayLimit,
        ReplayRefusal::UnsupportedHelper(_) => {
            AnalyzeReadError::Unsupported("/items/counterexample/value")
        }
        ReplayRefusal::Supplied(stop) => match stop.cause {
            SuppliedCause::Cancelled(cause) => AnalyzeReadError::Cancelled(cause),
            SuppliedCause::Limit(_) | SuppliedCause::Storage(_) | SuppliedCause::Capacity(_) => {
                AnalyzeReadError::ReplayLimit
            }
            SuppliedCause::Input { .. } => INVALID_VALUE,
        },
        _ => INVALID_VALUE,
    }
}

/// Translate FR-120 names to structural witness identities at every depth.
/// Only checked package declarations supply keys. Typed argument admission
/// then checks each key against its particular slot in the induction domain.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
fn resolve_names(
    target: &ValueTarget<'_>,
    counterexample: &mut Value,
    ctx: &EvalContext<'_>,
) -> Result<(), AnalyzeReadError> {
    let cancel = ctx.bounds().cancel();
    let Some(entries) = counterexample
        .get_mut("values")
        .and_then(Value::as_array_mut)
    else {
        // Leave malformed envelopes to the authoritative assignment reader.
        return Ok(());
    };
    let mut pending: Vec<_> = entries
        .iter_mut()
        .filter_map(|entry| entry.get_mut("value"))
        .collect();
    let mut names = Vec::new();
    while let Some(value) = pending.pop() {
        if let Some(cause) = cancel.tripped() {
            return Err(AnalyzeReadError::Cancelled(cause));
        }
        match value {
            Value::Array(values) => pending.extend(values),
            Value::Object(fields) => {
                let named = matches!(
                    fields.get("type").and_then(Value::as_str),
                    Some("enum" | "record" | "tuple" | "union")
                );
                for (key, child) in fields {
                    if named && key == "name" {
                        names.push(child);
                    } else {
                        pending.push(child);
                    }
                }
            }
            _ => {}
        }
    }
    if names.is_empty() {
        return Ok(());
    }
    let mut declarations = BTreeMap::new();
    let keys = target
        .induction_declarations(ctx)
        .map_err(conversion_error)?;
    for key in &keys {
        if let Some(cause) = cancel.tripped() {
            return Err(AnalyzeReadError::Cancelled(cause));
        }
        let Some(name) = fsl_eval::simulation::model::run_declaration_name(key) else {
            continue;
        };
        declarations
            .entry(name)
            .and_modify(|prior| {
                if *prior != Some(key) {
                    *prior = None;
                }
            })
            .or_insert(Some(key));
    }
    for name in names {
        let key = declarations
            .get(name.as_str().ok_or(INVALID_VALUE)?)
            .copied()
            .flatten()
            .ok_or(INVALID_VALUE)?;
        *name = Value::String(
            fsl_foundation::node_wire::node_key_to_text(key, ctx.bounds(), ctx.builder())?
                .as_str()
                .to_owned(),
        );
    }
    Ok(())
}

#[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
pub(super) fn replay(
    target: &ValueTarget<'_>,
    obligation: &InductionObligation,
    counterexample: &mut Value,
    ctx: &mut EvalContext<'_>,
    remaining: &mut u64,
) -> Result<ValueCounterexample, AnalyzeReadError> {
    resolve_names(target, counterexample, ctx)?;
    let mut assignments =
        fsl_replay::read_assignment_counterexample(counterexample, ctx.bounds(), ctx.builder())??;
    let parameters = match assignments.len() {
        1 => obligation.base_parameters(),
        2 => obligation.step_parameters(),
        _ => return Err(AnalyzeReadError::Context("/items/counterexample/values")),
    };
    // The wire reader already rejected duplicate keys. Resolve by declaration
    // identity so reversed wire order never reverses the induction step.
    let mut witnesses = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let node = parameter.node();
        let index = assignments
            .iter()
            .position(|entry| entry.parameter == node)
            .ok_or(AnalyzeReadError::Context("/items/counterexample/parameter"))?;
        witnesses.push(assignments.swap_remove(index).value);
    }
    let values = target
        .induction_values(&witnesses, ctx)
        .map_err(conversion_error)?;
    let ordered: Vec<_> = parameters
        .iter()
        .map(|parameter| parameter.node())
        .zip(values)
        .collect();
    let (result, cases, exhausted) = target
        .replay_induction(&ordered, ctx, *remaining)
        .map_err(AnalyzeReadError::Evaluation)?;
    *remaining = remaining
        .checked_sub(cases)
        .ok_or(AnalyzeReadError::ReplayLimit)?;
    let reproduced = match result {
        Err(stop) => return Err(replay_stop(stop)),
        Ok(_) if exhausted => return Err(AnalyzeReadError::ReplayLimit),
        Ok(None) => return Err(AnalyzeReadError::Context("/items/counterexample/replay")),
        Ok(Some(found)) => found,
    };
    Ok(ValueCounterexample {
        claim: target.claim().clone(),
        parameters: ordered.into_iter().map(|(node, _)| node).collect(),
        reproduced,
    })
}
