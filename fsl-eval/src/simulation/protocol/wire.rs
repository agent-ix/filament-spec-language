// SPDX-License-Identifier: AGPL-3.0-or-later
//! The JSON a protocol counterexample's members are written as (FSpec FR-433,
//! FR-426, FR-429, FR-430, FR-438): each is the member's typed canonical
//! form, written through the one canonical writer.

use crate::context::EvalContext;
use filament_exact::{ObjectReference, Value, ValueType};
use serde_json::Value as Json;

use super::access::location_enc;
use super::fairness::ProtocolFairness;
use super::identity::{BlockedThread, ProtocolTransition, SendRecord, WaitCause};
use super::over_value;
use crate::model_subject::ModelInstance;
use crate::simulation::model::encode::Enc;
use crate::simulation::model::{ModelSimulationRequest, ModelSystem};
use crate::simulation::Location;
use ix_trace_rs::implements;

use crate::simulation::model::canonical_json as json;

/// A protocol step's transition identity (FSpec FR-426).
pub fn transition_json(transition: &ProtocolTransition) -> Option<Json> {
    json(transition)
}

/// A `send` step's send record (FSpec FR-426).
pub fn send_record_json(record: &SendRecord) -> Option<Json> {
    json(record)
}

/// A member of the resolved fairness set over a protocol subject, with its
/// target and origin (FSpec FR-430).
pub fn fairness_json(fairness: &ProtocolFairness) -> Option<Json> {
    json(fairness)
}

/// A shared location (FSpec FR-438's `race.location`).
pub fn location_json(location: &Location) -> Option<Json> {
    json(&location_enc(location, None))
}

/// One waiting thread of a deadlocked state (FSpec FR-429 "Blocked threads").
pub fn blocked_json(blocked: &BlockedThread) -> Option<Json> {
    let paths = |threads: &[super::identity::ThreadPath]| {
        Enc::Array(threads.iter().map(|thread| thread.enc()).collect())
    };
    let channel = |kind: &str, channel: &String| {
        Enc::tagged(kind, vec![("channel", Enc::text(channel.clone()))])
    };
    let cause = match &blocked.cause {
        WaitCause::Precondition { clause } => {
            Enc::tagged("precondition", vec![("clause", Enc::text(clause.clone()))])
        }
        WaitCause::NoPostState => Enc::tagged("no-post-state", Vec::new()),
        WaitCause::Constraint => Enc::tagged("constraint", Vec::new()),
        WaitCause::EmptyQueue { channel: name } => channel("empty-queue", name),
        WaitCause::HeadBlocked { channel: name } => channel("head-blocked", name),
        WaitCause::FullQueue { channel: name } => channel("full-queue", name),
        WaitCause::Displaced { channel: name } => channel("displaced", name),
        WaitCause::CheckFalse { node } => {
            Enc::tagged("check-false", vec![("node", Enc::text(node.clone()))])
        }
        WaitCause::JoinWaiting { threads } => {
            Enc::tagged("join-waiting", vec![("threads", paths(threads))])
        }
        WaitCause::FinishWaiting { threads } => {
            Enc::tagged("finish-waiting", vec![("threads", paths(threads))])
        }
        WaitCause::CommitClosed { template } => Enc::tagged(
            "commit-closed",
            vec![("template", Enc::text(template.clone()))],
        ),
        WaitCause::NoRoleInstance { role } => {
            Enc::tagged("no-role-instance", vec![("role", Enc::text(role.clone()))])
        }
        WaitCause::Gate => Enc::tagged("gate", Vec::new()),
    };
    json(&Enc::Object(vec![
        ("thread", blocked.path.enc()),
        ("rest", blocked.rest_point.enc()),
        ("cause", cause),
    ]))
}

/// The reference the protocol clause `protocol`'s `over` parameter is bound
/// to under `over`, over the model `simulation` describes (FSpec FR-433's
/// `subject.over`), or `None` when the model refuses it.
///
/// # Errors
/// The stop of admitting the model or binding `over` under `ctx`.
#[implements("FR-125-AC-9")]
pub fn over_reference(
    simulation: ModelSimulationRequest<'_>,
    protocol: &str,
    over: &ModelInstance,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ObjectReference>, super::ProtocolRefusal> {
    use fsl_semantics::model::observation::AdmissionFailure;
    let input = simulation.input.clone();
    let evaluator = input.evaluator;
    let model = match ModelSystem::new(simulation, ctx) {
        Ok(model) => model,
        Err(AdmissionFailure::Stopped(stop)) => {
            return Err(super::ProtocolRefusal::from(stop));
        }
        Err(AdmissionFailure::Recorded(record)) => {
            return Err(super::ProtocolRefusal::Stopped(record));
        }
        Err(_) => return Ok(None),
    };
    if let Some(protocol) = evaluator.protocol(protocol) {
        return match over_value(&model, protocol, over, ctx) {
            Ok(Value::Reference(reference)) => Ok(Some(reference)),
            Err(refusal) => Err(refusal),
            Ok(_) => Ok(None),
        };
    }
    if input.evaluator.package_protocol(protocol).is_none() {
        return Ok(None);
    }
    let program = match super::PackageProtocolProgram::new(&input, protocol, &[], ctx) {
        Ok(program) => program,
        Err(super::PackageProgramRefusal::Stopped(stop)) => {
            return Err(super::ProtocolRefusal::Stopped(stop));
        }
        Err(super::PackageProgramRefusal::Allocation { requested_bytes }) => {
            return Err(super::ProtocolRefusal::Allocation { requested_bytes });
        }
        Err(super::PackageProgramRefusal::Fault(fault)) => {
            return Err(super::ProtocolRefusal::Fault(fault));
        }
        Err(super::PackageProgramRefusal::CatalogFault(code)) => {
            return Err(super::ProtocolRefusal::CatalogFault(code));
        }
        Err(_) => return Ok(None),
    };
    let ValueType::Reference(object_type) = &program.over_type else {
        return Ok(None);
    };
    let instances = match model.instances(&program.over_type, ctx.bounds(), ctx.builder()) {
        Ok(instances) => instances,
        Err(crate::simulation::NotSimulated::Stopped(record)) => {
            return Err(super::ProtocolRefusal::Stopped(record));
        }
        Err(crate::simulation::NotSimulated::Extent(
            fsl_semantics::family::ClassifyFailure::Stopped(stop),
        )) => return Err(super::ProtocolRefusal::from_kernel_stop(stop)),
        Err(_) => return Ok(None),
    };
    if !instances.contains(over) {
        return Ok(None);
    }
    Ok(model
        .written_reference(object_type.clone(), over, ctx.bounds(), ctx.builder())
        .map_err(super::ProtocolRefusal::from)?
        .ok())
}

/// A native transition identity through its original borrowed codec and controls.
///
/// # Errors
/// Original resource, representation and cancellation refusals.
#[implements("FR-120-AC-42")]
pub fn transition_bytes_with_budget(
    transition: &ProtocolTransition,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    ctx: &EvalContext<'_>,
) -> Result<Vec<u8>, crate::simulation::model::ModelKeyError> {
    let scope = super::ProtocolKeyScope::new(identity, ctx);
    scope.canonical(|writer| {
        super::ProtocolWireEncode::encode_protocol_wire_into(transition, writer, &mut |reason| {
            scope.fail(crate::simulation::model::ModelKeyError::Unsupported(reason))
        })
    })
}

/// A native send record through its original borrowed codec and controls.
///
/// # Errors
/// Original resource, representation and cancellation refusals.
#[implements("FR-120-AC-42")]
pub fn send_record_bytes_with_budget(
    record: &SendRecord,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    ctx: &EvalContext<'_>,
) -> Result<Vec<u8>, crate::simulation::model::ModelKeyError> {
    let scope = super::ProtocolKeyScope::new(identity, ctx);
    scope.canonical(|writer| {
        super::ProtocolWireEncode::encode_protocol_wire_into(record, writer, &mut |reason| {
            scope.fail(crate::simulation::model::ModelKeyError::Unsupported(reason))
        })
    })
}

impl<M: super::MemoryModel> super::ProtocolSystem<'_, M> {
    /// Project only an actual retained binder Value through this original
    /// model's admitted typing/value owner. Absent unread binders stay absent.
    #[implements("FR-120-AC-42", "FSpec-FR-737-AC-7")]
    pub fn recording_bound_record_bytes_with_budget(
        &self,
        transition: &ProtocolTransition,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Vec<u8>>, crate::simulation::model::ModelKeyError> {
        let Some(value) = transition.binder_record() else {
            return Ok(None);
        };
        let scope = super::ProtocolKeyScope::new(identity, ctx);
        scope
            .canonical(|writer| {
                crate::simulation::model::encode::write_value_into(
                    value,
                    self.model.typing(),
                    identity,
                    ctx,
                    writer,
                )
                .map_err(|error| scope.fail(error))
            })
            .map(Some)
    }
}
