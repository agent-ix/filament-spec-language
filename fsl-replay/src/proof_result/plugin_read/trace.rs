// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-290 `solver-inconclusive{trace}`: the `trace` member of a plugin's
//! cause read in FSpec FR-193's "Hybrid trace" form, its names resolved to
//! indices against the claim's `CheckedHybridModel`, and the correspondence
//! failures FR-250 lists refused `Malformed` at their member.

use serde_json::{Map, Value};

use super::{
    child, first_undefined, invalid, member, missing, read_plugin_inconclusive_cause,
    unknown_member, wrong_kind,
};
use crate::hybrid_replay::{
    HybridCounterexample, HybridCounterexampleKind, HybridTrace, HybridWireRefusal,
    UndefinedPackage,
};
use crate::proof_result::plugin_refusal::PluginResultRefusal;
use crate::proof_result::InconclusiveCause;
use fsl_semantics::check::wire_id::WireGraph;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{CheckedHybridClaim, CheckedHybridModel};

/// Read a provider's FR-331 `hybrid-counterexample` for a hybrid claim.
pub(super) fn read_hybrid_counterexample(
    entry: &Value,
    model: Option<&CheckedHybridModel>,
    context: Option<(&SourceCheckedGraph, &CheckedHybridClaim, &WireGraph)>,
) -> Result<HybridCounterexample, PluginResultRefusal> {
    const BASE: &str = "/counterexample";
    let Value::Object(members) = entry else {
        return Err(wrong_kind(String::new()));
    };
    if let Some(extra) = first_undefined(members, &["backend", "counterexample", "request_index"]) {
        return Err(unknown_member(child("", extra)));
    }
    let Some(counterexample) = members.get("counterexample") else {
        return Err(PluginResultRefusal::MissingCounterexample {
            pointer: BASE.to_owned(),
            cause: crate::proof_result::plugin_refusal::ValueFault::MissingMember,
        });
    };
    let Some(model) = model else {
        return Err(PluginResultRefusal::MissingCounterexample {
            pointer: child(BASE, "type"),
            cause: crate::proof_result::plugin_refusal::ValueFault::InvalidValue,
        });
    };
    let pointer = BASE.to_owned();
    let fields = object(counterexample, &["kind", "trace", "type"], &pointer)?;
    let type_value = member(fields, "type", &pointer)?;
    match type_value.as_str() {
        Some("hybrid-counterexample") => {}
        Some(_) => {
            return Err(PluginResultRefusal::MissingCounterexample {
                pointer: child(BASE, "type"),
                cause: crate::proof_result::plugin_refusal::ValueFault::InvalidValue,
            });
        }
        None => {
            return Err(PluginResultRefusal::MissingCounterexample {
                pointer: child(BASE, "type"),
                cause: crate::proof_result::plugin_refusal::ValueFault::WrongValueKind,
            });
        }
    }
    let kind_pointer = child(BASE, "kind");
    let kind_value = member(fields, "kind", &pointer)?;
    let package = context
        .map(|(graph, claim, wire)| {
            graph
                .hybrid_claims()
                .iter()
                .position(|candidate| candidate == claim)
                .map(|claim| UndefinedPackage { graph, claim, wire })
                .ok_or_else(|| invalid(kind_pointer.clone()))
        })
        .transpose()?;
    // The `undefined-evaluation` envelope's pointers are rooted at the kind
    // (`/kind/where/locus`), the rest at the counterexample.
    let undefined = kind_value.get("type").and_then(Value::as_str) == Some("undefined-evaluation");
    let kind_text = if undefined {
        "/kind"
    } else {
        kind_pointer.as_str()
    };
    let kind_at = kind_text
        .parse()
        .map_err(|_| invalid(kind_pointer.clone()))?;
    let kind = HybridCounterexampleKind::from_wire(kind_value, &kind_at, package.as_ref())
        .map_err(refusal)?;
    let trace_pointer = child(BASE, "trace");
    let trace = read_trace(model, member(fields, "trace", &pointer)?, &trace_pointer)?;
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
/// [`PluginResultRefusal`], as for [`read_plugin_inconclusive_cause`], with
/// the trace's own shape and correspondence refusals.
#[ix_trace_rs::string_edge]
pub fn read_plugin_inconclusive_cause_over(
    cause: &Value,
    model: Option<&CheckedHybridModel>,
) -> Result<InconclusiveCause, PluginResultRefusal> {
    const BASE: &str = "/cause";
    let kind = cause
        .as_object()
        .and_then(|members| members.get("type"))
        .and_then(Value::as_str);
    match (kind, model) {
        (Some("insufficient-horizon"), None) => Err(invalid(child(BASE, "type"))),
        (Some("solver-inconclusive"), _) => {
            let Some(members) = cause.as_object() else {
                return read_plugin_inconclusive_cause(cause);
            };
            let Some(trace) = members.get("trace") else {
                return read_plugin_inconclusive_cause(cause);
            };
            let mut rest = members.clone();
            rest.remove("trace");
            read_plugin_inconclusive_cause(&Value::Object(rest))?;
            let pointer = child(BASE, "trace");
            let Some(model) = model else {
                return Err(invalid(pointer));
            };
            Ok(InconclusiveCause::SolverInconclusive {
                trace: Some(Box::new(read_trace(model, trace, &pointer)?)),
                replay: None,
            })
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

/// A plugin refusal for a [`HybridWireRefusal`]: the one hybrid decoder's
/// member-level defects, as FR-290 spells them.
fn refusal(error: HybridWireRefusal) -> PluginResultRefusal {
    use crate::shared_wire::WireDefectKind as Kind;
    match error {
        HybridWireRefusal::Shape { pointer, kind } => {
            let pointer = pointer.as_str().to_owned();
            match kind {
                Kind::Missing => missing(pointer),
                Kind::UnknownMember => unknown_member(pointer),
                Kind::WrongKind => wrong_kind(pointer),
                Kind::Invalid | Kind::UnknownVariant => invalid(pointer),
            }
        }
        HybridWireRefusal::Trace(refusal) => invalid(refusal.pointer.as_str().to_owned()),
    }
}

/// A `HybridTrace` in FSpec FR-193's wire form over `model`, after the
/// correspondence refusals of "Hybrid trace".
fn read_trace(
    model: &CheckedHybridModel,
    value: &Value,
    pointer: &str,
) -> Result<HybridTrace, PluginResultRefusal> {
    let at = pointer.parse().map_err(|_| invalid(pointer.to_owned()))?;
    HybridTrace::from_wire_at(value, &at, model).map_err(refusal)
}
