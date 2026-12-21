// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1062 fixture observations; these are not native result/error envelopes.

use crate::runtime_authority::PlanAuthorityQualificationError;
use filament_checked::model::temporal::TimeSourceKind;
use filament_contract_model::{CheckedMonitorClockReadErrorCode, CheckedPackageLimit};
use filament_exact::{Bounds, NodeKey, Rational, StorageBudget};
use filament_observation::authority::{
    self,
    admission::{AdmissionCause, AdmissionStage},
};
use fsl_analyze::monitor_root::{AdmittedPlanAuthority, PlanAuthorityRefusal};
use fsl_foundation::node_wire;
use fsl_foundation::unique_json::Deep;
use fsl_semantics::check::{TimeNominalNode, TimeNominalOrigin};
use fsl_semantics::value::{nominal_payload::NominalPayload, NodeOwner};
use ix_trace_rs::implements;
use serde_json::{json, Value};

use super::runtime_authority::OwnerRefusal;
use super::Failure;

fn unmapped() -> Failure {
    Failure::decode(
        "/fixture/comparison",
        "this native owner payload has no complete fixture observation mapping",
    )
}

#[implements("FR-1062-AC-3")]
fn text(bytes: &[u8]) -> Result<&str, Failure> {
    std::str::from_utf8(bytes)
        .map_err(|error| Failure::decode("/fixture/comparison", error.to_string()))
}

#[implements("FR-1062-AC-3")]
fn node(key: &NodeKey, bounds: &Bounds, storage: &StorageBudget) -> Result<Value, Failure> {
    node_wire::node_key_to_json(key, bounds, storage).map_err(Failure::unclassified_kernel_stop)
}

#[implements("FR-1062-AC-3")]
fn ratio(value: &Rational, bounds: &Bounds, storage: &StorageBudget) -> Result<Value, Failure> {
    let numerator = value
        .numerator()
        .to_decimal_text(bounds, storage)
        .map_err(Failure::unclassified_kernel_stop)?;
    let denominator = value
        .denominator()
        .to_decimal_text(bounds, storage)
        .map_err(Failure::unclassified_kernel_stop)?;
    Ok(json!({
        "numerator": numerator.as_str(),
        "denominator": denominator.as_str()
    }))
}

#[implements("FR-1062-AC-3")]
fn limit(value: CheckedPackageLimit) -> &'static str {
    match value {
        CheckedPackageLimit::Bytes => "bytes",
        CheckedPackageLimit::Nodes => "nodes",
        CheckedPackageLimit::Edges => "edges",
        CheckedPackageLimit::Occurrences => "occurrences",
        CheckedPackageLimit::Diagnostics => "diagnostics",
        CheckedPackageLimit::Work => "work",
    }
}

#[implements("FR-1062-AC-3")]
fn clock_code(value: CheckedMonitorClockReadErrorCode) -> &'static str {
    match value {
        CheckedMonitorClockReadErrorCode::WrongClause => "wrong-clause",
        CheckedMonitorClockReadErrorCode::WrongRole => "wrong-role",
        CheckedMonitorClockReadErrorCode::UnknownOccurrence => "unknown-occurrence",
        CheckedMonitorClockReadErrorCode::MissingClock => "missing-clock",
        _ => "other",
    }
}

#[implements("FR-1062-AC-3")]
fn authority_error(error: &authority::Error) -> Value {
    json!({"code":error.code().as_str(),"detail":error.detail(),"usage":error.usage()})
}

#[implements("FR-1062-AC-3")]
fn owner(value: &NodeOwner) -> Value {
    match value {
        NodeOwner::Source(value) => {
            json!({"variant":"source","authority":value.authority,"identity":value.identity,"package_name":value.package_name})
        }
        NodeOwner::Definition(value) => {
            json!({"variant":"definition","authority":value.authority,"identity":value.identity,"package_name":value.package_name})
        }
        NodeOwner::Model(value) => {
            json!({"variant":"model","identity":value.identity,"node":value.node})
        }
    }
}

#[implements("FR-1062-AC-3")]
fn nominal(
    value: &TimeNominalNode,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, Failure> {
    let origin = match &value.origin {
        TimeNominalOrigin::Source {
            owner,
            qualified_declaration,
            name_span,
        } => {
            json!({"variant":"source","owner":{"authority":owner.authority,"identity":owner.identity,"package_name":owner.package_name},"qualified_declaration":qualified_declaration,"name_span":name_span})
        }
        TimeNominalOrigin::Model(value) => {
            json!({"variant":"model","identity":value.identity,"node":value.node})
        }
    };
    let payload = value.nominal_payload().map(|payload| -> Result<Value, Failure> {
        let original_owner = payload.owner().map(owner);
        Ok(match payload {
            NominalPayload::Enum(value) => json!({"variant":"enum","ordered":value.is_ordered(),"members":value.members(),"owner":original_owner}),
            NominalPayload::Dimension(value) => {
                let terms = value
                    .terms()
                    .iter()
                    .map(|(key, exponent)| {
                        let exponent = exponent
                            .to_decimal_text(bounds, storage)
                            .map_err(Failure::unclassified_kernel_stop)?;
                        Ok(json!({
                            "node": node(key, bounds, storage)?,
                            "exponent": exponent.as_str()
                        }))
                    })
                    .collect::<Result<Vec<_>, Failure>>()?;
                json!({"variant":"dimension","base":value.is_base(),"terms":terms,"owner":original_owner})
            }
            NominalPayload::Unit(value) => json!({"variant":"unit","dimension":node(value.dimension(), bounds, storage)?,"target":value.target().map(|key| node(key, bounds, storage)).transpose()?,"factor":ratio(value.factor(), bounds, storage)?,"offset":ratio(value.offset(), bounds, storage)?,"owner":original_owner}),
            NominalPayload::DimensionEquivalence(value) => json!({"variant":"dimension-equivalence","dimensions":[node(&value.dimensions()[0], bounds, storage)?,node(&value.dimensions()[1], bounds, storage)?],"scale":ratio(value.scale(), bounds, storage)?,"owner":original_owner}),
        })
    }).transpose()?;
    let dependencies = value
        .dependencies
        .iter()
        .map(|key| node(key, bounds, storage))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(
        json!({"key":node(&value.key, bounds, storage)?,"form":value.form.as_str(),"origin":origin,"dependencies":dependencies,"nominal":payload}),
    )
}

#[implements("FR-1062-AC-3")]
fn admitted(
    value: &AdmittedPlanAuthority,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, Failure> {
    let time = value.checked_time_source();
    let source = match &time.source {
        TimeSourceKind::Dense => json!({"variant":"dense"}),
        TimeSourceKind::Tick { operation, period } => {
            json!({"variant":"tick","operation":operation,"period":ratio(period, bounds, storage)?})
        }
    };
    Ok(json!({
        "original_source":value.root().checked_unit().source().identity(),
        "package_bytes":text(value.root().emission().package().bytes())?,
        "order_bytes":text(value.admitted_order())?,
        "progress_bytes":text(value.progress().bytes())?,
        "association_bytes":text(value.progress_context())?,
        "checked_tick_period":value.checked_tick_period().map(|tick|json!({"numerator":tick.numerator,"denominator":tick.denominator})),
        "checked_time_source":{
            "model":time.model,"span":time.span,"declared_in":time.declared_in,
            "model_node":node(&time.model_node, bounds, storage)?,
            "tick_operation_key":time.tick_operation_key.as_ref().map(|key|json!({"package":key.package,"node":key.node})),
            "tick_operation_span":time.tick_operation_span,
            "tick_operation_anchor":time.tick_operation_anchor.as_ref().map(|key| node(key, bounds, storage)).transpose()?,
            "source":source,"unit":time.unit,"unit_node":node(&time.unit_node, bounds, storage)?,
            "time_dimension":node(&time.time_dimension, bounds, storage)?,
            "nominal_nodes":time.nominal_nodes.iter().map(|node| nominal(node, bounds, storage)).collect::<Result<Vec<_>,_>>()?
        }
    }))
}

#[implements("FR-1062-AC-3")]
fn refusal(value: &OwnerRefusal) -> Result<(&'static str, Value), Failure> {
    match value {
        OwnerRefusal::Model(_) | OwnerRefusal::Root(_) => Err(unmapped()),
        OwnerRefusal::Authority(PlanAuthorityQualificationError::ProgressAdmission(error)) => {
            let stage = match error.stage() {
                AdmissionStage::Request => json!({"variant":"request"}),
                AdmissionStage::Events => json!({"variant":"events"}),
                AdmissionStage::Event { line } => json!({"variant":"event","line":line}),
                AdmissionStage::Producer => json!({"variant":"producer"}),
                AdmissionStage::Qualification => json!({"variant":"qualification"}),
                AdmissionStage::Progress => json!({"variant":"progress"}),
            };
            let cause = match error.cause() {
                AdmissionCause::Authority(error) => {
                    json!({"variant":"authority","payload":authority_error(error)})
                }
                AdmissionCause::Producer(error) => {
                    json!({"variant":"producer","payload":error.to_string()})
                }
                AdmissionCause::Observation(_) => return Err(unmapped()),
            };
            Ok(("progress-admission", json!({"stage":stage,"cause":cause})))
        }
        OwnerRefusal::Authority(PlanAuthorityQualificationError::PlanAuthority(error)) => {
            let (variant, payload) = match error {
                PlanAuthorityRefusal::MissingProgress => ("missing-progress", Value::Null),
                PlanAuthorityRefusal::Source => ("source", Value::Null),
                PlanAuthorityRefusal::Claim => ("claim", Value::Null),
                PlanAuthorityRefusal::FinalEmission => ("final-emission", Value::Null),
                PlanAuthorityRefusal::Selection(cause) => ("selection", json!(cause.as_str())),
                PlanAuthorityRefusal::Progress(error) => ("progress", authority_error(error)),
                PlanAuthorityRefusal::ReadRefused(error) => (
                    "read-refused",
                    serde_json::to_value(error).map_err(|_| unmapped())?,
                ),
                PlanAuthorityRefusal::ReadIncomplete(error) => (
                    "read-incomplete",
                    json!({"limit_kind":limit(error.limit_kind),"limit":error.limit,"consumed":error.consumed,"path":error.path}),
                ),
                PlanAuthorityRefusal::Stopped(stop) => {
                    ("stopped", json!({"stop":format!("{stop:?}")}))
                }
                PlanAuthorityRefusal::ClockRead(error) => (
                    "clock-read",
                    json!({"code":clock_code(error.code),"at":format!("{:?}", error.at),"occurrence":format!("{:?}", error.occurrence)}),
                ),
                PlanAuthorityRefusal::Order(_)
                | PlanAuthorityRefusal::ReadCatalogUnavailable(_)
                | PlanAuthorityRefusal::Allocation(_) => return Err(unmapped()),
            };
            Ok((variant, payload))
        }
    }
}

/// Observe the actual typed native result without consuming or replacing it.
/// Existing Partition::Result compares the entire independent expected value.
#[implements("FR-1062-AC-3")]
pub(super) fn observe(
    native: &Result<AdmittedPlanAuthority, OwnerRefusal>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Deep, Failure> {
    let (variant, payload) = match native {
        Ok(value) => ("admitted", admitted(value, bounds, storage)?),
        Err(error) => refusal(error)?,
    };
    Ok(Deep::new(
        json!({"owner":"plan-authority","variant":variant,"payload":payload}),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn expected_claim() -> Value {
        json!({"owner":"plan-authority","variant":"claim","payload":null})
    }

    #[test]
    #[trace("FR-1062-AC-3")]
    fn original_unit_refusal_uses_complete_comparison() {
        let limits = fsl_replay::CallerLimits::default();
        let cancel = fsl_replay::Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(limits.value, &cancel);
        let exec = fsl_replay_spine::route::route_ctx(
            &bounds,
            filament_eval::StorageLimits::default(),
        );
        let native = Err(OwnerRefusal::Authority(
            PlanAuthorityQualificationError::PlanAuthority(PlanAuthorityRefusal::Claim),
        ));
        let actual = observe(&native, &bounds, exec.builder()).unwrap_or_else(|failure| {
            panic!(
                "fixture ingress: {}",
                serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
            )
        });
        let expected = expected_claim();
        assert!(super::super::super::json_equal(&expected, &actual));
        for pointer in ["/owner", "/variant", "/payload"] {
            let mut changed = expected.clone();
            *changed.pointer_mut(pointer).unwrap() = json!("different-native-field");
            assert!(
                !super::super::super::json_equal(&changed, &actual),
                "{pointer}"
            );
        }
        let other = Err(OwnerRefusal::Authority(
            PlanAuthorityQualificationError::PlanAuthority(PlanAuthorityRefusal::Source),
        ));
        assert!(!super::super::super::json_equal(
            &expected,
            &observe(&other, &bounds, exec.builder()).unwrap_or_else(|failure| panic!(
                "fixture ingress: {}",
                serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
            ))
        ));
    }
}
