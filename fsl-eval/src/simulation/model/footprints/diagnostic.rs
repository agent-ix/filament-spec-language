// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original static footprint owner under one actual diagnostic constructor.

use filament_checked::model::protocol::CheckedProtocol;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(test)]
use std::sync::Arc;

use filament_exact::{EffectiveId, NodeKey, ObjectReference, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_semantics::model::footprint::{
    FootprintDerivationError, FootprintObject, PackageOperation, ReferenceLiterals,
};

use filament_checked::CheckedBody;

use ix_trace_rs::implements;

use super::super::domain::values::Values;
use super::super::walk::{prepare_diagnostic_metadata, DiagnosticValueConstructor};
use super::super::{Application, BodyReads, ModelKeyError, OperationRef, ReferenceBinding};
use super::{
    DiagnosticFootprintError, Footprint, FootprintBuildError, FootprintError, Location, ModelSystem,
};

enum OperationFootprintRoute<'a> {
    Source(&'a fsl_package_base::CheckedPackage),
    Package {
        world: &'a fsl_package_read::BareWorld,
        clauses: &'a [crate::value::ProjectedClause],
    },
}

enum NodeReadsRoute<'a> {
    Source {
        name: &'a str,
        package: &'a fsl_package_base::CheckedPackage,
        protocol: &'a CheckedProtocol,
        body: &'a CheckedBody,
    },
    Package {
        name: &'a str,
        world: &'a fsl_package_read::BareWorld,
        slot: &'a fsl_package_read::BareSlot,
        projection: &'a fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
        over_key: &'a NodeKey,
    },
}

impl ModelSystem<'_> {
    #[implements("FR-226-AC-13")]
    fn with_diagnostic_footprint<T>(
        &self,
        construct: &DiagnosticValueConstructor<'_>,
        build: &mut impl FnMut(&mut Values<'_>) -> Result<T, FootprintBuildError>,
    ) -> Result<T, DiagnosticFootprintError> {
        let mut semantic = None;
        let mut fault = None;
        let result =
            prepare_diagnostic_metadata(self, construct, &mut |values| match build(values) {
                Ok(value) => Ok(Some(value)),
                Err(FootprintBuildError::Footprint(original)) => {
                    semantic = Some(original);
                    Ok(None)
                }
                Err(FootprintBuildError::Fault(original)) => {
                    fault = Some(original);
                    Ok(None)
                }
                Err(FootprintBuildError::Derivation(FootprintDerivationError::Refused(
                    original,
                ))) => {
                    semantic = Some(FootprintError::Refused(original));
                    Ok(None)
                }
                Err(FootprintBuildError::Derivation(FootprintDerivationError::Denied)) => {
                    Err(ModelKeyError::Denied.into())
                }
                Err(FootprintBuildError::Derivation(FootprintDerivationError::SizeOverflow)) => {
                    Err(ModelKeyError::SizeOverflow.into())
                }
                Err(FootprintBuildError::Derivation(FootprintDerivationError::Allocation {
                    requested,
                })) => Err(ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                )
                .into()),
                Err(FootprintBuildError::Key(original)) => Err(original),
            })
            .map_err(DiagnosticFootprintError::Expansion)?;
        if let Some(original) = semantic {
            return Err(DiagnosticFootprintError::Footprint(original));
        }
        if let Some(original) = fault {
            return Err(DiagnosticFootprintError::Fault(original));
        }
        result.ok_or_else(|| {
            DiagnosticFootprintError::Fault(InternalFault::new(
                "diagnostic-footprint",
                "constructor-completes-the-original-footprint-build",
            ))
        })
    }

    /// Native source operation footprint. The original graph and field cache
    /// stay borrowed; only the actual symbolic/instantiated outputs are copied.
    #[cfg(test)]
    #[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
    pub(crate) fn diagnostic_operation_footprint(
        &self,
        operation: &OperationRef<'_>,
        receiver: &ObjectReference,
        arguments: &[(String, Value)],
        selected: &Arc<BTreeSet<NodeKey>>,
        identity: IdentityLimits,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<Footprint, DiagnosticFootprintError> {
        self.diagnostic_operation_footprint_selecting(
            operation,
            receiver,
            arguments,
            Some(selected.as_ref()),
            identity,
            construct,
        )
    }

    /// Same native footprint, with None selecting all operation clauses.
    #[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
    pub(crate) fn diagnostic_operation_footprint_selecting(
        &self,
        operation: &OperationRef<'_>,
        receiver: &ObjectReference,
        arguments: &[(String, Value)],
        selected: Option<&BTreeSet<NodeKey>>,
        _identity: IdentityLimits,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<Footprint, DiagnosticFootprintError> {
        let package = self
            .source_package()
            .ok_or(DiagnosticFootprintError::Fault(
                super::super::input::SOURCE_FORM,
            ))?;
        self.diagnostic_operation_footprint_for_route(
            operation,
            receiver,
            arguments,
            selected,
            OperationFootprintRoute::Source(package),
            construct,
        )
    }

    #[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
    fn diagnostic_operation_footprint_for_route(
        &self,
        operation: &OperationRef<'_>,
        receiver: &ObjectReference,
        arguments: &[(String, Value)],
        selected: Option<&BTreeSet<NodeKey>>,
        route: OperationFootprintRoute<'_>,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<Footprint, DiagnosticFootprintError> {
        self.with_diagnostic_footprint(construct, &mut |values| {
            if let OperationFootprintRoute::Package { world, .. } = &route {
                work(values, 1)?;
                if !self
                    .input
                    .package_owner()
                    .is_some_and(|owner| std::ptr::eq(*world, owner.refinement_world()))
                {
                    return Err(FootprintBuildError::Fault(InternalFault::new(
                        "FR-533",
                        "native-footprint-world-is-the-original-prepared-model-world",
                    )));
                }
            }
            let application = self.footprint_application(operation, receiver, values)?;
            let types = argument_types(arguments, values)?;
            let literals = self.footprint_literals(values)?;
            let receiver_type = values.effective_copy(receiver.object_type());
            let receiver_type = values.required(receiver_type)?;
            let declaring = values.effective_copy(&application.declaring);
            let declaring = values.required(declaring)?;
            let operation = PackageOperation {
                receiver_type,
                declaring,
                operation: &application.declaration,
                arguments: &types,
            };
            let symbolic = match route {
                OperationFootprintRoute::Source(package) => {
                    fsl_semantics::model::footprint::derive_footprint_selecting_with_budget(
                        package,
                        &self.model,
                        &self.fields,
                        operation,
                        &literals,
                        selected,
                        values.budget,
                    )?
                }
                OperationFootprintRoute::Package { world, clauses } => match selected {
                    Some(selected) => crate::value::package_operation_footprint_diagnostic(
                        world.types(),
                        &self.model,
                        clauses,
                        &self.fields,
                        &literals,
                        operation,
                        selected,
                        values.budget,
                    ),
                    None => crate::value::package_operation_footprint_diagnostic_selecting(
                        world.types(),
                        &self.model,
                        clauses,
                        &self.fields,
                        &literals,
                        operation,
                        None,
                        values.budget,
                    ),
                }?,
            };
            super::instantiate_diagnostic(&symbolic, receiver, arguments, values)
        })
    }

    /// Same native operation rules over already prepared package clause bodies.
    #[cfg(test)]
    #[allow(
        clippy::too_many_arguments,
        reason = "the actual operation and its existing prepared authority are explicit"
    )]
    #[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
    pub(crate) fn diagnostic_package_operation_footprint(
        &self,
        operation: &OperationRef<'_>,
        receiver: &ObjectReference,
        arguments: &[(String, Value)],
        selected: &Arc<BTreeSet<NodeKey>>,
        world: &fsl_package_read::BareWorld,
        clauses: &[crate::value::ProjectedClause],
        identity: IdentityLimits,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<Footprint, DiagnosticFootprintError> {
        self.diagnostic_package_operation_footprint_selecting(
            operation,
            receiver,
            arguments,
            Some(selected.as_ref()),
            world,
            clauses,
            identity,
            construct,
        )
    }

    /// Same native footprint, with None selecting all operation clauses.
    #[allow(
        clippy::too_many_arguments,
        reason = "original package authority and optional borrowed selection are explicit"
    )]
    #[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
    pub(crate) fn diagnostic_package_operation_footprint_selecting(
        &self,
        operation: &OperationRef<'_>,
        receiver: &ObjectReference,
        arguments: &[(String, Value)],
        selected: Option<&BTreeSet<NodeKey>>,
        world: &fsl_package_read::BareWorld,
        clauses: &[crate::value::ProjectedClause],
        _identity: IdentityLimits,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<Footprint, DiagnosticFootprintError> {
        self.diagnostic_operation_footprint_for_route(
            operation,
            receiver,
            arguments,
            selected,
            OperationFootprintRoute::Package { world, clauses },
            construct,
        )
    }

    #[implements("FR-226-AC-13")]
    pub(crate) fn diagnostic_source_node_reads(
        &self,
        name: &str,
        protocol: &CheckedProtocol,
        body: &CheckedBody,
        over: Option<&ObjectReference>,
        identity: IdentityLimits,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<Option<BTreeSet<Location>>, DiagnosticFootprintError> {
        let package = self
            .source_package()
            .ok_or(DiagnosticFootprintError::Fault(
                super::super::input::SOURCE_FORM,
            ))?;
        self.diagnostic_node_reads_for_route(
            NodeReadsRoute::Source {
                name,
                package,
                protocol,
                body,
            },
            over,
            identity,
            construct,
        )
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "the original prepared package slot/world and native over binding are explicit"
    )]
    #[implements("FR-226-AC-13")]
    pub(crate) fn diagnostic_package_node_reads(
        &self,
        name: &str,
        world: &fsl_package_read::BareWorld,
        slot: &fsl_package_read::BareSlot,
        projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
        over_key: &NodeKey,
        over: Option<&ObjectReference>,
        identity: IdentityLimits,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<Option<BTreeSet<Location>>, DiagnosticFootprintError> {
        self.diagnostic_node_reads_for_route(
            NodeReadsRoute::Package {
                name,
                world,
                slot,
                projection,
                over_key,
            },
            over,
            identity,
            construct,
        )
    }

    #[implements("FR-226-AC-13")]
    fn diagnostic_node_reads_for_route(
        &self,
        route: NodeReadsRoute<'_>,
        over: Option<&ObjectReference>,
        identity: IdentityLimits,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<Option<BTreeSet<Location>>, DiagnosticFootprintError> {
        self.with_diagnostic_footprint(construct, &mut |values| {
            let body = match route {
                NodeReadsRoute::Source {
                    name,
                    package,
                    protocol,
                    body,
                } => {
                    let mut parameters = Vec::new();
                    for binder in protocol.slots().scopes().binders() {
                        work(values, 1)?;
                        push(
                            values,
                            &mut parameters,
                            (binder.name(), binder.value_type()),
                        )?;
                    }
                    let reads =
                        fsl_semantics::model::footprint::derive_node_reads_over_with_budget(
                            package.checked().scope().types(),
                            &self.model,
                            Some(package),
                            name,
                            &parameters,
                            &[0],
                            body.root(),
                            values.budget,
                        )?;
                    let literals =
                        fsl_semantics::model::footprint::reference_literals_of_with_budget(
                            body.root(),
                            values.budget,
                        )?;
                    BodyReads { reads, literals }
                }
                NodeReadsRoute::Package {
                    name,
                    world,
                    slot,
                    projection,
                    over_key,
                } => {
                    work(values, 1)?;
                    if !self
                        .input
                        .package_owner()
                        .is_some_and(|owner| std::ptr::eq(world, owner.refinement_world()))
                    {
                        return Err(FootprintBuildError::Fault(InternalFault::new(
                            "FR-533",
                            "native-footprint-world-is-the-original-prepared-model-world",
                        )));
                    }
                    self.evaluator()
                        .package_protocol_node_reads_diagnostic(
                            &self.model,
                            name,
                            world,
                            slot,
                            projection,
                            over_key,
                            values.budget,
                        )
                        .map_err(FootprintBuildError::Fault)??
                }
            };
            self.node_locations_diagnostic(body, over, identity, values)
        })
    }

    #[implements("FR-226-AC-13")]
    fn footprint_application<'system>(
        &'system self,
        operation: &OperationRef<'_>,
        receiver: &ObjectReference,
        values: &mut Values<'_>,
    ) -> Result<&'system Application, FootprintBuildError> {
        if !self.types.conforms_with_work_ref(
            receiver.object_type(),
            &operation.receiver,
            &mut || work(values, 1),
        )? {
            return Err(FootprintError::UnknownTransition.into());
        }
        for (object_type, applications) in &self.applications {
            work(values, 1)?;
            if !effective_equal(values, object_type, receiver.object_type())? {
                continue;
            }
            for application in applications {
                work(values, 1)?;
                if effective_equal(values, &application.declaring, &operation.declaring)?
                    && text_equal(values, &application.name, operation.name)?
                {
                    return Ok(application);
                }
            }
            break;
        }
        Err(FootprintError::UnknownTransition.into())
    }

    #[implements("FR-226-AC-13")]
    fn footprint_literals(
        &self,
        values: &mut Values<'_>,
    ) -> Result<ReferenceLiterals, FootprintBuildError> {
        let mut result = BTreeMap::new();
        let values = RefCell::new(values);
        self.reference_bindings
            .try_for_each_created_for_footprints(
                &mut |units| {
                    let mut values = values.borrow_mut();
                    work(&mut values, units)
                },
                &mut |object_type, identity, populations| {
                    let mut values = values.borrow_mut();
                    let object_type = values.effective_copy(object_type);
                    let object_type = values.required(object_type)?;
                    let identity = bytes(&mut values, identity)?;
                    let mut copied = Vec::new();
                    for population in populations {
                        work(&mut values, 1)?;
                        let population = super::declaration_diagnostic(&mut values, population)?;
                        push(&mut values, &mut copied, population)?;
                    }
                    let key = (object_type, identity);
                    for candidate in result.keys() {
                        literal_key_admission(&mut values, candidate, &key)?;
                    }
                    let present = result.contains_key(&key);
                    if !present {
                        let admitted = values.storage(256);
                        values.required(admitted)?;
                    }
                    for candidate in result.keys() {
                        literal_key_admission(&mut values, candidate, &key)?;
                    }
                    result.insert(key, copied);
                    Ok::<(), FootprintBuildError>(())
                },
            )?;
        Ok(result)
    }

    #[implements("FR-226-AC-13")]
    fn node_locations_diagnostic(
        &self,
        body: BodyReads,
        over: Option<&ObjectReference>,
        identity: IdentityLimits,
        values: &mut Values<'_>,
    ) -> Result<Option<BTreeSet<Location>>, FootprintBuildError> {
        let BodyReads { reads, literals } = body;
        let mut populations = Vec::new();
        for (object_type, literal) in &literals {
            let binding =
                self.reference_bindings
                    .get_with_work(object_type, literal, &mut |units| work(values, units))?;
            if let Some(ReferenceBinding::CreatedObject {
                populations: created,
                ..
            }) = binding
            {
                for population in created {
                    work(values, 1)?;
                    push(values, &mut populations, population)?;
                }
            }
        }
        if over.is_none() && (!reads.is_empty() || !populations.is_empty()) {
            return Ok(None);
        }
        let mut found = BTreeSet::new();
        for location in &reads {
            work(values, 1)?;
            let location = super::lower_using(
                location,
                values,
                &mut |values, object| match object {
                    FootprintObject::Receiver => match over {
                        Some(over) => {
                            let copied = values.reference_copy(over);
                            Ok(Some(values.required(copied)?))
                        }
                        None => Ok(None),
                    },
                    FootprintObject::Param(_) => Ok(None),
                },
                &mut |values, key| super::declaration_diagnostic(values, key),
            )?;
            let Some(location) = location else {
                continue;
            };
            match location {
                Location::AnyField { field } => {
                    match super::universe::declaring(self, &field, values, identity)? {
                        Some(objects) => {
                            for object in objects {
                                let field = super::declaration_diagnostic(values, &field)?;
                                super::insert_diagnostic(
                                    values,
                                    &mut found,
                                    Location::Field { object, field },
                                )?;
                            }
                        }
                        None => super::insert_diagnostic(
                            values,
                            &mut found,
                            Location::AnyField { field },
                        )?,
                    }
                }
                other => super::insert_diagnostic(values, &mut found, other)?,
            }
        }
        for population in populations {
            let population = super::declaration_diagnostic(values, population)?;
            super::insert_diagnostic(values, &mut found, Location::AnyMembership { population })?;
        }
        Ok(Some(found))
    }
}

#[implements("FR-226-AC-13")]
fn work(values: &mut Values<'_>, units: u64) -> Result<(), FootprintBuildError> {
    let charged = values.work(units);
    values.required(charged)?;
    Ok(())
}
#[implements("FR-226-AC-13")]
fn push<T>(
    values: &mut Values<'_>,
    list: &mut Vec<T>,
    value: T,
) -> Result<(), FootprintBuildError> {
    work(values, 1)?;
    let bytes = std::mem::size_of::<T>();
    let requested = list
        .len()
        .checked_add(1)
        .and_then(|n| n.checked_mul(bytes))
        .ok_or(ModelKeyError::SizeOverflow)?;
    let admitted = values.storage(bytes);
    values.required(admitted)?;
    list.try_reserve_exact(1).map_err(|_| {
        ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
            requested,
        })
    })?;
    list.push(value);
    Ok(())
}
#[implements("FR-226-AC-13")]
fn bytes(values: &mut Values<'_>, input: &[u8]) -> Result<Vec<u8>, FootprintBuildError> {
    work(
        values,
        u64::try_from(input.len()).map_err(|_| ModelKeyError::SizeOverflow)?,
    )?;
    let admitted = values.storage(input.len());
    values.required(admitted)?;
    let mut output = Vec::new();
    output.try_reserve_exact(input.len()).map_err(|_| {
        ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
            requested: input.len(),
        })
    })?;
    output.extend_from_slice(input);
    Ok(output)
}
#[implements("FR-226-AC-13")]
fn text_equal(
    values: &mut Values<'_>,
    left: &str,
    right: &str,
) -> Result<bool, FootprintBuildError> {
    for value in [left, right] {
        work(
            values,
            u64::try_from(value.len()).map_err(|_| ModelKeyError::SizeOverflow)?,
        )?;
    }
    Ok(left == right)
}
#[implements("FR-226-AC-13")]
fn effective_admission(
    values: &mut Values<'_>,
    left: &EffectiveId,
    right: &EffectiveId,
) -> Result<(), FootprintBuildError> {
    for value in [left, right] {
        work(values, 1)?;
        for part in value.owner_chain() {
            work(values, 1)?;
            work(
                values,
                u64::try_from(part.package().len()).map_err(|_| ModelKeyError::SizeOverflow)?,
            )?;
            work(
                values,
                u64::try_from(part.node().len()).map_err(|_| ModelKeyError::SizeOverflow)?,
            )?;
        }
    }
    Ok(())
}
#[implements("FR-226-AC-13")]
fn effective_equal(
    values: &mut Values<'_>,
    left: &EffectiveId,
    right: &EffectiveId,
) -> Result<bool, FootprintBuildError> {
    effective_admission(values, left, right)?;
    Ok(left == right)
}
#[implements("FR-226-AC-13")]
fn literal_key_admission(
    values: &mut Values<'_>,
    left: &(EffectiveId, Vec<u8>),
    right: &(EffectiveId, Vec<u8>),
) -> Result<(), FootprintBuildError> {
    // Admission covers original tuple Eq/Ord. Its result is never substituted.
    effective_admission(values, &left.0, &right.0)?;
    work(
        values,
        u64::try_from(left.1.len()).map_err(|_| ModelKeyError::SizeOverflow)?,
    )?;
    work(
        values,
        u64::try_from(right.1.len()).map_err(|_| ModelKeyError::SizeOverflow)?,
    )?;
    Ok(())
}
#[implements("FR-226-AC-13")]
fn argument_types(
    arguments: &[(String, Value)],
    values: &mut Values<'_>,
) -> Result<Vec<(String, EffectiveId)>, FootprintBuildError> {
    let mut types = Vec::new();
    for (name, value) in arguments {
        work(values, 1)?;
        if let Some(reference) = super::referenced(value) {
            let name = values.text(name);
            let name = values.required(name)?;
            let object_type = values.effective_copy(reference.object_type());
            let object_type = values.required(object_type)?;
            push(values, &mut types, (name, object_type))?;
        }
    }
    Ok(types)
}
