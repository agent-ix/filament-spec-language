// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed preparation over the native replay owners.

use super::*;
use crate::request::decoder::{
    decoded_dependency, measured_encoded_bytes_with, validate_wire_target, ReplayRequestWire,
};
use fsl_replay_base::identity::DefinitionSourceRefExt as _;
use fsl_replay_base::limits::spine_limits::StageLimitsExt as _;
use fsl_replay_base::request::package;
use fsl_replay_base::target::{ReplayEntry, ReplayTarget, TargetMember};
use fsl_semantics::model::intake::{parse_neutral_document, ModelPackageInput};
use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};
use ix_trace_rs::implements;

/// Prepare the original borrowed frame request with genuine native evidence.
/// This internal service does not admit requested proving grants or execute it.
#[doc(hidden)]
#[implements(
    "FR-121-AC-40",
    "FR-121-AC-41",
    "FR-121-AC-42",
    "FR-121-AC-43",
    "FR-121-AC-45"
)]
pub fn prepare_frame_source<W: SourceWriter>(
    wire: &ReplayRequestWire,
    caller: &CallerLimits,
    cancel: &Cancel,
) -> Result<(Recompiled, Box<filament_contract_model::CheckedPackageV2>), ReplayRefusal> {
    let encoded_input_bytes = measured_encoded_bytes_with(wire, || {
        cancel.poll();
        cancel.cause().map_or(Ok(()), Err)
    })
    .map_err(ReplayRefusal::Cancelled)?;
    BoundExceeded::check(encoded_input_bytes, caller.replay)
        .map_err(ReplayRequestRefusal::BoundExceeded)?;
    let (target, _) = validate_wire_target(wire, None)?;
    match target {
        Some(ReplayTarget::FrameOperation(_)) => {}
        Some(target) => {
            return Err(ReplayRefusal::WrongReplayTarget {
                target: Box::new(target),
                entry: ReplayEntry::ReplayFrame,
                member: TargetMember::FrameOperation,
            })
        }
        None => return Err(ReplayRequestRefusal::MissingReplayTarget.into()),
    }
    // Validate settings without applying their counter replacements or grants.
    StageLimits::decode(wire.stage_limits.clone(), false)
        .map_err(|error| ReplayRequestRefusal::StageLimitEntry { name: error.name })?;
    let package::Descriptor {
        name,
        sources,
        refinement_internals,
    } = wire.package.descriptor()?;
    let sources = sources
        .into_iter()
        .map(DefinitionSourceRef::from_wire)
        .collect::<Vec<_>>();
    let dependencies = wire
        .dependencies
        .iter()
        .enumerate()
        .map(|(index, entry)| {
            let identity = LibraryName::new(entry.identity.clone())
                .map_err(|_| ReplayRequestRefusal::EmptyDependencySelection { index })?;
            Ok::<_, ReplayRequestRefusal>(decoded_dependency(
                identity,
                entry
                    .sources
                    .iter()
                    .cloned()
                    .map(DefinitionSourceRef::from_wire)
                    .collect(),
                entry.refinement_internals.clone(),
            ))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut provision = std::collections::BTreeMap::new();
    for (authority, identity, bytes) in &wire.byte_provision {
        crate::model_check::replay::poll_cancel(cancel)?;
        if provision
            .insert((authority.as_str(), identity.as_str()), bytes.as_slice())
            .is_some()
        {
            return Err(ReplayRequestRefusal::IdentityContentConflict.into());
        }
    }
    for (named_by, source) in
        sources
            .iter()
            .map(|source| ("sources", source))
            .chain(dependencies.iter().flat_map(|entry| {
                entry
                    .sources()
                    .iter()
                    .map(|source| ("dependencies", source))
            }))
    {
        crate::model_check::replay::poll_cancel(cancel)?;
        if !provision.contains_key(&(source.authority(), source.identity())) {
            return Err(ReplayRequestRefusal::IncompleteByteProvision {
                requested: format!("{} {}", source.authority(), source.identity()),
                named_by: named_by.to_owned(),
            }
            .into());
        }
    }
    let mut packages = ModelPackageInput::new();
    let mut states = BTreeSet::new();
    for bytes in &wire.documents {
        crate::model_check::replay::poll_cancel(cancel)?;
        if fsl_semantics::model::observation::document_format(bytes).is_some() {
            let reference = fsl_semantics::model::observation::document_reference(bytes)
                .ok_or(ReplayRequestRefusal::IdentityContentConflict)?;
            if !states.insert((reference.authority.clone(), reference.identity.clone()))
                || provision
                    .get(&(reference.authority.as_str(), reference.identity.as_str()))
                    .is_some_and(|provisioned| *provisioned != bytes.as_slice())
                || wire
                    .byte_provision
                    .iter()
                    .any(|(authority, identity, content)| {
                        content == bytes
                            && (authority != &reference.authority
                                || identity != &reference.identity)
                    })
            {
                return Err(ReplayRequestRefusal::IdentityContentConflict.into());
            }
            continue;
        }
        let document = parse_neutral_document(bytes)
            .map_err(|error| ReplayRefusal::DomainPackages(Box::new(error)))?;
        let identity = document
            .tree()
            .get("package")
            .and_then(|package| package.get("identity"))
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                ReplayRefusal::DomainPackages(Box::new(ModelRefusal {
                    code: fsl_foundation::Code::InvalidModelBinding,
                    cause: ModelRefusalCause::MalformedDeclaration,
                    detail: "package document has no package.identity".to_owned(),
                }))
            })?
            .to_owned();
        packages
            .insert(identity.clone(), document, bytes.len() as u64)
            .map_err(|_| {
                ReplayRefusal::DomainPackages(Box::new(ModelRefusal {
                    code: fsl_foundation::Code::InvalidPackage,
                    cause: ModelRefusalCause::ConflictingPackage {
                        identity: identity.clone(),
                    },
                    detail: format!("two supplied domain packages declare identity {identity:?}"),
                }))
            })?;
    }
    let provide = |source: &DefinitionSourceRef| {
        provision
            .get(&(source.authority(), source.identity()))
            .copied()
    };
    let input = RecompileInput {
        package: &wire.package,
        package_name: &name,
        sources: &sources,
        dependencies: &dependencies,
        refinement_internals: refinement_internals.as_deref(),
        documents: wire.documents.iter().map(Vec::as_slice).collect(),
        provide: &provide,
        encoded_input_bytes,
        replay_limits: caller.replay,
        preparation: true,
    };
    recompile_input::<W, NoopParseCallCounter>(
        &input,
        &packages,
        caller,
        &[],
        &mut NoopParseCallCounter,
        cancel,
    )
}
