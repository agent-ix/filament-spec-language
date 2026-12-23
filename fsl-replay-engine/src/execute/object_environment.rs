// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-098 "The object environment": the unused-environment check, the
//! admission of the environment document by FR-106, and FR-364's `resolve`
//! of each reference argument, in that order, before the call.

use fsl_replay_base::request::ByteProvisionExt as _;
use std::collections::BTreeSet;

use filament_exact::{Bounds, NodeKey, ObjectReference, Stop, StorageBudget, ValueType};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::relationship_extent::Resolution;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    admit_object_environment, AdmissionFailure, BundleKey, DocumentRef, ObservationOrigin,
    ObservationRole, ResolveBundle,
};

use super::argument::ReferenceModel;
use super::refusal::fault;
use super::{
    stop_refusal, Declaring, ObjectEnvironmentFailure, Recompiled, ReplayRefusal, Unresolved,
};
use fsl_eval::context::EvalContext;
use fsl_replay_certificate_check::request::ReplayRequest;

/// Whether a parameter of `declared` holds a `Reference`, directly or nested
/// in an `Option`, record, tuple, union or collection.
pub(super) fn holds_reference(
    types: &TypeEnvironment,
    declared: &[ValueType],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    let mut pending: Vec<&ValueType> = declared.iter().collect();
    let mut entered = BTreeSet::new();
    while let Some(value_type) = pending.pop() {
        match value_type {
            ValueType::Reference(_) => return Ok(true),
            ValueType::Option(payload) => pending.push(payload),
            ValueType::Collection(collection) => pending.push(collection.element()),
            ValueType::Map(map) => pending.push(map.values()),
            ValueType::Composite(declaration) => {
                if !entered.insert(declaration.clone()) {
                    continue;
                }
                let Some(composite) = types.composite(declaration, bounds, storage)? else {
                    continue;
                };
                match composite.shape() {
                    CompositeShape::Record(fields) => {
                        pending.extend(fields.iter().map(|field| field.value_type()));
                    }
                    CompositeShape::Tuple(positions) => pending.extend(positions.iter()),
                    CompositeShape::Union(members) => {
                        pending.extend(members.iter().flat_map(|member| member.positions()));
                    }
                }
            }
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::String
            | ValueType::Text(_)
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::Enum(_)
            | ValueType::ClockReference
            | ValueType::Population(_)
            | ValueType::Uuid
            | ValueType::Timestamp => {}
        }
    }
    Ok(false)
}

/// FR-106's refusal or incomplete record is the environment's; a broken
/// admission invariant stays a fault (ADR-013 C-09), as every other admission
/// does. A stop of the caller's bounds is carried as the route's stop.
pub(super) fn environment_refusal(
    failure: AdmissionFailure,
    ctx: &EvalContext<'_>,
) -> ReplayRefusal {
    environment_refusal_or_stop(failure).unwrap_or_else(|stop| match stop {
        AdmissionStop::Kernel(stop) => stop_refusal(ctx, stop),
        AdmissionStop::Recorded(record) => ReplayRefusal::Stopped(Box::new(record)),
    })
}

/// The stop an admission ended on: the kernel's, or one FSL holds only as
/// its record.
pub(super) enum AdmissionStop {
    Kernel(filament_exact::Stop),
    Recorded(fsl_foundation::stop_record::StopRecord),
}

/// [`environment_refusal`] for a caller that carries the stop itself.
pub(super) fn environment_refusal_or_stop(
    failure: AdmissionFailure,
) -> Result<ReplayRefusal, AdmissionStop> {
    match failure {
        AdmissionFailure::Stopped(stop) => Err(AdmissionStop::Kernel(stop)),
        AdmissionFailure::Recorded(record) => Err(AdmissionStop::Recorded(record)),
        AdmissionFailure::Fault(_) => Ok(ReplayRefusal::Admission(failure)),
        AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_) => Ok(
            ReplayRefusal::ObjectEnvironment(ObjectEnvironmentFailure::Admission(failure)),
        ),
    }
}

/// FR-098 steps 3 and 4: admit the environment document `request` names,
/// then decide `resolve` for each of `references`, the reference arguments
/// as converted: `(position, reference)` in parameter and walk order.
pub(super) fn admit(
    request: &ReplayRequest,
    compiled: &Recompiled,
    declaring: Declaring<'_>,
    function: NodeKey,
    references: &[(usize, ObjectReference)],
    limits: &fsl_replay_base::limits::CallerLimits,
    ctx: &EvalContext<'_>,
) -> Result<ObjectEnvironment, ReplayRefusal> {
    if request.object_environment().is_none() {
        return Err(fault("environment-admitted-only-when-named"));
    }
    // The environment resolves in the package that declares the function.
    let package = declaring.package;
    admit_from_projection(
        request,
        package.checked().scope().types(),
        &super::argument::reference_model(compiled, package),
        function,
        references,
        limits,
        ctx,
    )
}

/// Admit the same request environment when the function and its model
/// selections came from strict checked-v2 package projections.
pub(super) fn admit_from_projection(
    request: &ReplayRequest,
    types: &TypeEnvironment,
    model: &ReferenceModel<'_>,
    function: NodeKey,
    references: &[(usize, ObjectReference)],
    limits: &fsl_replay_base::limits::CallerLimits,
    ctx: &EvalContext<'_>,
) -> Result<ObjectEnvironment, ReplayRefusal> {
    let Some(named) = request.object_environment() else {
        return Err(fault("environment-admitted-only-when-named"));
    };
    let provision = request.byte_provision().snapshots();
    let labels = named.identity();
    let selected = DocumentRef {
        authority: labels.authority.clone(),
        identity: labels.identity.clone(),
    };
    let held: Vec<ObjectReference> = references
        .iter()
        .map(|(_, reference)| reference.clone())
        .collect();
    let (environment, _usage) = admit_object_environment(
        model.selections(),
        types,
        model.packages(),
        model.limits(),
        &provision,
        &selected,
        limits.observation,
        &held,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|failure| environment_refusal(failure, ctx))?;

    let unit = request
        .sources()
        .first()
        .ok_or_else(|| fault("decoded-request-names-a-source"))?;
    let source = RawSourceRef::new(unit.authority(), unit.identity())
        .map_err(|_| fault("package-source-names-a-source-document"))?;
    let key = BundleKey {
        source,
        clause: function,
        documents: vec![selected.clone()],
        role: ObservationRole::Current,
        origin: ObservationOrigin::Document(selected),
    };
    let bundle = ResolveBundle::over(&environment, &key, types, ctx.bounds(), ctx.builder())
        .map_err(|failure| environment_refusal(failure, ctx))?;
    for (position, reference) in references {
        let resolution = match bundle.resolve(reference) {
            Resolution::Present => continue,
            Resolution::Dangling => Unresolved::Dangling,
            Resolution::Undecidable => Unresolved::Undecidable,
        };
        return Err(ReplayRefusal::ObjectEnvironment(
            ObjectEnvironmentFailure::Reference {
                position: *position,
                reference: Box::new(reference.clone()),
                resolution,
            },
        ));
    }
    Ok(environment)
}
