// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1062 fixture observations; these are not native result/error envelopes.

use crate::runtime_authority::PlanAuthorityQualificationError;
use filament_checked::model::temporal::TimeSourceKind;
use filament_contract_model::{
    CheckedMonitorClockReadErrorCode, CheckedPackageLimit, CheckedPackagePendingOutcome,
    NativeJoinBudget, NativeJoinCharge, NativeJoinChargeKind, NativeJoinDeniedCharge,
    NativeJoinLocus, NativeJoinLocusSource, PackageReadDeniedCharge, PackageReadResource,
    PackageReadStage,
};
use filament_exact::{NodeKey, Rational};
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
fn node(key: &NodeKey) -> Result<Value, Failure> {
    node_wire::node_key_to_json(key)
        .map_err(|error| Failure::decode("/fixture/comparison", error.to_string()))
}

#[implements("FR-1062-AC-3")]
fn ratio(value: &Rational) -> Value {
    json!({"numerator":value.numerator().to_string(), "denominator":value.denominator().to_string()})
}

#[implements("FR-1062-AC-3")]
fn charge(value: NativeJoinCharge) -> Value {
    json!({"work":value.work,"storage":value.storage})
}

#[implements("FR-1062-AC-3")]
fn denial(value: NativeJoinDeniedCharge) -> Value {
    let kind = match value.kind {
        NativeJoinChargeKind::Work => "work",
        NativeJoinChargeKind::Storage => "storage",
    };
    json!({"kind":kind,"amount":value.amount.to_string()})
}

#[implements("FR-1062-AC-3")]
fn locus(value: NativeJoinLocus) -> Value {
    use NativeJoinLocusSource as S;
    let source = match value.source {
        S::Package => json!({"variant":"package"}),
        S::AuthorityRow => json!({"variant":"authority-row"}),
        S::MonitorAuthority => json!({"variant":"monitor-authority"}),
        S::MonitorSeed(index) => json!({"variant":"monitor-seed","index":index}),
        S::ReachedRow(index) => json!({"variant":"reached-row","index":index}),
        S::GraphNode(index) => json!({"variant":"graph-node","index":index}),
        S::SelectedDeclaration(index) => json!({"variant":"selected-declaration","index":index}),
        S::IdentityDeclaration(index) => json!({"variant":"identity-declaration","index":index}),
        S::TupleRow(index) => json!({"variant":"tuple-row","index":index}),
        S::ModelTupleRow(index) => json!({"variant":"model-tuple-row","index":index}),
        S::ModelUnionRow(index) => json!({"variant":"model-union-row","index":index}),
        S::SourceUnitRow(index) => json!({"variant":"source-unit-row","index":index}),
        S::AdapterRow(index) => json!({"variant":"adapter-row","index":index}),
        S::PreparationSelection(index) => json!({"variant":"preparation-selection","index":index}),
        S::PreparationOutput(index) => json!({"variant":"preparation-output","index":index}),
        S::PackageRead(stage, index) => {
            let stage = match stage {
                PackageReadStage::Envelope => "envelope",
                PackageReadStage::Canonical => "canonical",
                PackageReadStage::WireDecode => "wire-decode",
                PackageReadStage::WireChecks => "wire-checks",
                PackageReadStage::NodeIndex => "node-index",
                PackageReadStage::Lock => "lock",
                PackageReadStage::ModelDocument => "model-document",
                PackageReadStage::Graph => "graph",
                PackageReadStage::SourceMap => "source-map",
                PackageReadStage::Equivalence => "equivalence",
                PackageReadStage::Extension => "extension",
                PackageReadStage::Capabilities => "capabilities",
                PackageReadStage::Diagnostics => "diagnostics",
                PackageReadStage::OperationEffects => "operation-effects",
                PackageReadStage::OperationBodies => "operation-bodies",
                PackageReadStage::CheckedTermData => "checked-term-data",
                PackageReadStage::TypeInvariantForms => "type-invariant-forms",
                PackageReadStage::Retained => "retained",
            };
            json!({"variant":"package-read","stage":stage,"index":index})
        }
    };
    json!({"source":source,"form":value.form})
}

#[implements("FR-1062-AC-3")]
fn budget(value: &NativeJoinBudget) -> Value {
    json!({
        "work_limit":value.work_limit(), "storage_limit":value.storage_limit(),
        "read_storage_limit":value.read_storage_limit(), "consumed":charge(value.consumed()),
        "read_storage_consumed":value.read_storage_consumed(),
        "last_success_delta":value.last_success_delta().map(charge),
        "last_success_read_storage_delta":value.last_success_read_storage_delta(),
        "first_unpaid":value.first_unpaid().map(denial),
        "first_unpaid_read_storage":value.first_unpaid_read_storage().map(|amount|amount.to_string()),
        "first_unpaid_locus":value.first_unpaid_locus().map(locus)
    })
}

#[implements("FR-1062-AC-3")]
fn read_denial(value: PackageReadDeniedCharge) -> Value {
    let resource = match value.resource {
        PackageReadResource::Work => "work",
        PackageReadResource::ReadStorage => "read-storage",
    };
    json!({"resource":resource,"amount":value.amount.to_string()})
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
        CheckedMonitorClockReadErrorCode::WorkLimit => "work-limit",
        CheckedMonitorClockReadErrorCode::StorageLimit => "storage-limit",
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
fn nominal(value: &TimeNominalNode) -> Result<Value, Failure> {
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
                let terms = value.terms().iter().map(|(key, exponent)|Ok(json!({"node":node(key)?,"exponent":exponent.to_string()}))).collect::<Result<Vec<_>,Failure>>()?;
                json!({"variant":"dimension","base":value.is_base(),"terms":terms,"owner":original_owner})
            }
            NominalPayload::Unit(value) => json!({"variant":"unit","dimension":node(value.dimension())?,"target":value.target().map(node).transpose()?,"factor":ratio(value.factor()),"offset":ratio(value.offset()),"owner":original_owner}),
            NominalPayload::DimensionEquivalence(value) => json!({"variant":"dimension-equivalence","dimensions":[node(&value.dimensions()[0])?,node(&value.dimensions()[1])?],"scale":ratio(value.scale()),"owner":original_owner}),
        })
    }).transpose()?;
    let dependencies = value
        .dependencies
        .iter()
        .map(node)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(
        json!({"key":node(&value.key)?,"form":value.form.as_str(),"origin":origin,"dependencies":dependencies,"nominal":payload}),
    )
}

#[implements("FR-1062-AC-3")]
fn admitted(value: &AdmittedPlanAuthority) -> Result<Value, Failure> {
    let time = value.checked_time_source();
    let source = match &time.source {
        TimeSourceKind::Dense => json!({"variant":"dense"}),
        TimeSourceKind::Tick { operation, period } => {
            json!({"variant":"tick","operation":operation,"period":ratio(period)})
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
            "model_node":node(&time.model_node)?,
            "tick_operation_key":time.tick_operation_key.as_ref().map(|key|json!({"package":key.package,"node":key.node})),
            "tick_operation_span":time.tick_operation_span,
            "tick_operation_anchor":time.tick_operation_anchor.as_ref().map(node).transpose()?,
            "source":source,"unit":time.unit,"unit_node":node(&time.unit_node)?,
            "time_dimension":node(&time.time_dimension)?,
            "nominal_nodes":time.nominal_nodes.iter().map(nominal).collect::<Result<Vec<_>,_>>()?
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
                PlanAuthorityRefusal::Budget {
                    denied,
                    locus: location,
                    configured_bound,
                    consumed,
                } => (
                    "budget",
                    json!({"denied":denial(*denied),"locus":location.map(locus),"configured_bound":configured_bound,"consumed":charge(*consumed)}),
                ),
                PlanAuthorityRefusal::ClockRead(error) => (
                    "clock-read",
                    json!({"code":clock_code(error.code),"at":error.at,"occurrence":error.occurrence,"work":error.work,"attempted_work":error.attempted_work,"denied":error.denied.map(denial)}),
                ),
                PlanAuthorityRefusal::ReadBudgetIncomplete(error) => (
                    "read-budget-incomplete",
                    json!({"denied":read_denial(error.denied),"limit":error.limit,"consumed":error.consumed,"path":error.path}),
                ),
                PlanAuthorityRefusal::ReadExhausted(error) => {
                    let pending = error.pending.map(|pending| match pending {
                        CheckedPackagePendingOutcome::Refused(code) => {
                            json!({"variant":"refused","code":code})
                        }
                        CheckedPackagePendingOutcome::Incomplete(kind) => {
                            json!({"variant":"incomplete","limit_kind":limit(kind)})
                        }
                    });
                    (
                        "read-exhausted",
                        json!({"denied":read_denial(error.denied),"configured_bound":error.configured_bound,"locus":locus(error.locus),"pending":pending}),
                    )
                }
                PlanAuthorityRefusal::Order(_)
                | PlanAuthorityRefusal::ReadCatalogUnavailable(_)
                | PlanAuthorityRefusal::ReadHostAllocationFailed(_)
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
    ledger: &NativeJoinBudget,
) -> Result<Deep, Failure> {
    let (variant, payload) = match native {
        Ok(value) => ("admitted", admitted(value)?),
        Err(error) => refusal(error)?,
    };
    Ok(Deep::new(
        json!({"owner":"plan-authority","variant":variant,"payload":payload,"budget":budget(ledger)}),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn expected_claim() -> Value {
        json!({"owner":"plan-authority","variant":"claim","payload":null,"budget":{
            "work_limit":7,"storage_limit":11,"read_storage_limit":13,
            "consumed":{"work":0,"storage":0},"read_storage_consumed":0,
            "last_success_delta":null,"last_success_read_storage_delta":null,
            "first_unpaid":null,"first_unpaid_read_storage":null,"first_unpaid_locus":null
        }})
    }

    #[test]
    #[trace("FR-1062-AC-3")]
    fn original_unit_refusal_and_every_ledger_field_use_complete_comparison() {
        let ledger = NativeJoinBudget::new(7, 11).with_read_storage_limit(13);
        let native = Err(OwnerRefusal::Authority(
            PlanAuthorityQualificationError::PlanAuthority(PlanAuthorityRefusal::Claim),
        ));
        let actual = observe(&native, &ledger).unwrap_or_else(|failure| {
            panic!(
                "fixture ingress: {}",
                serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
            )
        });
        let expected = expected_claim();
        assert!(super::super::super::json_equal(&expected, &actual));
        for pointer in [
            "/owner",
            "/variant",
            "/payload",
            "/budget/work_limit",
            "/budget/storage_limit",
            "/budget/read_storage_limit",
            "/budget/consumed/work",
            "/budget/consumed/storage",
            "/budget/read_storage_consumed",
            "/budget/last_success_delta",
            "/budget/last_success_read_storage_delta",
            "/budget/first_unpaid",
            "/budget/first_unpaid_read_storage",
            "/budget/first_unpaid_locus",
        ] {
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
            &observe(&other, &ledger).unwrap_or_else(|failure| panic!(
                "fixture ingress: {}",
                serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
            ))
        ));
    }

    #[test]
    #[trace("FR-1062-AC-3")]
    fn original_denial_amount_and_locus_are_observed_without_replenishing_budget() {
        let mut ledger = NativeJoinBudget::new(7, 11).with_read_storage_limit(13);
        let at = NativeJoinLocus {
            source: NativeJoinLocusSource::ReachedRow(37),
            form: "fsl_authority_selection",
        };
        assert!(ledger
            .accounted_charge(NativeJoinChargeKind::Storage, 14, at)
            .is_err());
        let native = Err(OwnerRefusal::Authority(
            PlanAuthorityQualificationError::PlanAuthority(PlanAuthorityRefusal::Budget {
                denied: NativeJoinDeniedCharge {
                    kind: NativeJoinChargeKind::Storage,
                    amount: 14,
                },
                locus: Some(at),
                configured_bound: 11,
                consumed: NativeJoinCharge {
                    work: 0,
                    storage: 0,
                },
            }),
        ));
        let actual = observe(&native, &ledger).unwrap_or_else(|failure| {
            panic!(
                "fixture ingress: {}",
                serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
            )
        });
        let mut expected = expected_claim();
        let denial = json!({"kind":"storage","amount":"14"});
        let location =
            json!({"source":{"variant":"reached-row","index":37},"form":"fsl_authority_selection"});
        expected["variant"] = json!("budget");
        expected["payload"] = json!({"denied":denial,"locus":location,"configured_bound":11,"consumed":{"work":0,"storage":0}});
        expected["budget"]["first_unpaid"] = denial;
        expected["budget"]["first_unpaid_locus"] = location;
        assert!(super::super::super::json_equal(&expected, &actual));
        for pointer in [
            "/payload/denied/amount",
            "/payload/locus/source/index",
            "/payload/configured_bound",
            "/budget/first_unpaid/amount",
            "/budget/first_unpaid_locus/source/index",
        ] {
            let mut changed = expected.clone();
            *changed.pointer_mut(pointer).unwrap() = json!("15");
            assert!(
                !super::super::super::json_equal(&changed, &actual),
                "{pointer}"
            );
        }
        assert_eq!(ledger.storage_limit(), 11);
        assert_eq!(ledger.consumed().storage, 0);
    }
}
