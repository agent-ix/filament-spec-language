// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-290 `solver-inconclusive{trace}`: the `trace` member of a plugin's
//! cause read in FSpec FR-193's "Hybrid trace" form, its names resolved to
//! indices against the claim's `CheckedHybridModel`, and the correspondence
//! failures FR-250 lists refused `Malformed` at their member.

use fsl_replay_base::proof_result::plugin_refusal::{read_hybrid_kind, read_trace};
use serde_json::{Map, Value};

use super::{
    child, first_undefined, invalid, member, read_plugin_inconclusive_cause, settled,
    unknown_member, wrong_kind, PluginRead, ReadFailure,
};
use fsl_foundation::identity_text::WireLimits;
use crate::hybrid_replay::{HybridCounterexample, UndefinedPackage};
use crate::proof_result::vocabulary::PluginResultRefusal;
use crate::proof_result::InconclusiveCause;
use fsl_semantics::check::CheckedHybridModel;

/// Read a provider's FR-331 `hybrid-counterexample` for a hybrid claim.
pub(crate) fn read_hybrid_counterexample(
    entry: &Value,
    model: Option<&CheckedHybridModel>,
    context: Option<UndefinedPackage<'_>>,
) -> PluginRead<HybridCounterexample> {
    settled(counterexample_read(entry, model, context))
}

/// A lower reader's nested result as one read failure.
fn nested<T>(
    read: Result<Result<T, PluginResultRefusal>, filament_exact::Stop>,
) -> Result<T, ReadFailure> {
    match read {
        Ok(Ok(value)) => Ok(value),
        Ok(Err(refusal)) => Err(ReadFailure::Refused(refusal)),
        Err(stop) => Err(ReadFailure::Stopped(stop)),
    }
}

fn counterexample_read(
    entry: &Value,
    model: Option<&CheckedHybridModel>,
    context: Option<UndefinedPackage<'_>>,
) -> Result<HybridCounterexample, ReadFailure> {
    const BASE: &str = "/counterexample";
    let Value::Object(members) = entry else {
        return Err(wrong_kind(String::new()).into());
    };
    if let Some(extra) = first_undefined(members, &["backend", "counterexample", "request_index"]) {
        return Err(unknown_member(child("", extra)).into());
    }
    let Some(counterexample) = members.get("counterexample") else {
        return Err(PluginResultRefusal::MissingCounterexample {
            pointer: BASE.to_owned(),
            cause: crate::proof_result::vocabulary::ValueFault::MissingMember,
        }
        .into());
    };
    let Some(model) = model else {
        return Err(PluginResultRefusal::MissingCounterexample {
            pointer: child(BASE, "type"),
            cause: crate::proof_result::vocabulary::ValueFault::InvalidValue,
        }
        .into());
    };
    let pointer = BASE.to_owned();
    let fields = object(counterexample, &["kind", "trace", "type"], &pointer)?;
    let type_value = member(fields, "type", &pointer)?;
    match type_value.as_str() {
        Some("hybrid-counterexample") => {}
        Some(_) => {
            return Err(PluginResultRefusal::MissingCounterexample {
                pointer: child(BASE, "type"),
                cause: crate::proof_result::vocabulary::ValueFault::InvalidValue,
            }
            .into());
        }
        None => {
            return Err(PluginResultRefusal::MissingCounterexample {
                pointer: child(BASE, "type"),
                cause: crate::proof_result::vocabulary::ValueFault::WrongValueKind,
            }
            .into());
        }
    }
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    let w = WireLimits { bounds, storage };
    let kind_pointer = child(BASE, "kind");
    let kind_value = member(fields, "kind", &pointer)?;
    let kind = nested(read_hybrid_kind(
        kind_value,
        &kind_pointer,
        context.as_ref(),
        &w,
    ))?;
    let trace_pointer = child(BASE, "trace");
    let trace = nested(read_trace(
        model,
        member(fields, "trace", &pointer)?,
        &trace_pointer,
        &w,
    ))?;
    Ok(HybridCounterexample { kind, trace })
}

/// A plugin's `inconclusive` `cause` over an item whose claim is a hybrid
/// claim over `model`, or over any other item when `model` is `None`
/// (FR-290, "Basis and cause"). A `solver-inconclusive` `trace` reads as
/// `Some(HybridTrace)` on a hybrid claim and is `Malformed` at
/// `/cause/trace` on any other item; `insufficient-horizon` is `Malformed`
/// at `/cause/type` on any other item. The trace is kept, neither replayed
/// nor settled from.
///
/// # Errors
///
/// The stop the wire's bounds raised; inside it, [`PluginResultRefusal`], as
/// for [`read_plugin_inconclusive_cause`], with the trace's own shape and
/// correspondence refusals.
#[ix_trace_rs::string_edge]
pub fn read_plugin_inconclusive_cause_over(
    cause: &Value,
    model: Option<&CheckedHybridModel>,
) -> PluginRead<InconclusiveCause> {
    const BASE: &str = "/cause";
    let kind = cause
        .as_object()
        .and_then(|members| members.get("type"))
        .and_then(Value::as_str);
    match (kind, model) {
        (Some("insufficient-horizon"), None) => Ok(Err(invalid(child(BASE, "type")))),
        (Some("solver-inconclusive"), _) => {
            let Some(members) = cause.as_object() else {
                return read_plugin_inconclusive_cause(cause);
            };
            let Some(trace) = members.get("trace") else {
                return read_plugin_inconclusive_cause(cause);
            };
            let mut rest = members.clone();
            rest.remove("trace");
            if let Err(refusal) = read_plugin_inconclusive_cause(&Value::Object(rest))? {
                return Ok(Err(refusal));
            }
            let pointer = child(BASE, "trace");
            let Some(model) = model else {
                return Ok(Err(invalid(pointer)));
            };
            let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
            let w = WireLimits { bounds, storage };
            Ok(read_trace(model, trace, &pointer, &w)?.map(|trace| {
                InconclusiveCause::SolverInconclusive {
                    trace: Some(Box::new(trace)),
                    replay: None,
                }
            }))
        }
        _ => read_plugin_inconclusive_cause(cause),
    }
}

fn object<'a>(
    value: &'a Value,
    allowed: &[&str],
    pointer: &str,
) -> Result<&'a Map<String, Value>, PluginResultRefusal> {
    let Value::Object(members) = value else {
        return Err(wrong_kind(pointer.to_owned()));
    };
    if let Some(extra) = first_undefined(members, allowed) {
        return Err(unknown_member(child(pointer, extra)));
    }
    Ok(members)
}
