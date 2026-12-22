// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: what the operation-contract arm reads of a package refinement
//! beside its mapping rows: each step row's concrete operation and each
//! generated occurrence's FR-146 extent. No checker reads either.

use filament_checked::model::operation::OperationLookup;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::node::NodeKind;
use filament_contract_model::{
    CheckedNodeId, RefinementKey, RefinementStepArgument, RefinementStepTarget,
};
use filament_exact::{Bounds, EffectiveId, StorageBudget, ValueType};
use filament_semantic_value::bound::DomainKey;
use fsl_engine_kernel::model_check::refinement_kernel::read::object_mappings;
use fsl_eval::simulation::model::{PackageModelInput, StateClauseEntry};
use fsl_foundation::bound::DomainKind;
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use fsl_package::{BarePackage, ReaderProtocolProjection, RefinementView};
use fsl_replay_base::contract_check::vocabulary::ContractOperationIdentity;
use fsl_replay_base::refinement::read::vocabulary::RefinementRead;
use fsl_semantics::family::ClaimExtent;

use fsl_semantics::model::state::StateModel;
use ix_trace_rs::implements;

use super::{OperationContractFact, PackageInputError};

type Domains = BTreeMap<DomainKey, DomainKind>;

/// The facts of one package refinement's generated occurrences.
pub(super) struct SimulationFacts {
    /// Each step row's concrete operation, in declaration order.
    pub operations: Vec<Option<ContractOperationIdentity>>,
    /// Each generated occurrence's extent: the initial-state rule, then one
    /// per step row.
    pub extents: Vec<ClaimExtent>,
}

/// Read the facts of `view`, whose mapping rows `refinement` holds, under the
/// caller's type-walk limit.
///
/// # Errors
/// Names the admitted fact that is unavailable.
#[implements("FR-940-AC-54")]
pub(super) fn simulation_facts(
    view: RefinementView<'_>,
    input: &PackageModelInput<'_>,
    refinement: &dyn RefinementRead,
    position_limit: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<SimulationFacts, PackageInputError> {
    let package = input.package();
    let model = input.refinement_model();
    let lifting = object_mappings(refinement)
        .map(|object| {
            let abstract_type = model
                .type_identity(object.abstract_type())
                .ok_or(OperationContractFact::AbstractObjectTypeIdentity)?;
            let concrete_type = model
                .type_identity(object.concrete_type())
                .ok_or(OperationContractFact::ConcreteObjectTypeIdentity)?;
            Ok((abstract_type, concrete_type))
        })
        .collect::<Result<BTreeMap<_, _>, OperationContractFact>>()?;
    let mut operations = Vec::new();
    let mut open = Vec::new();
    for row in view.steps() {
        let source = row
            .source_node
            .as_ref()
            .ok_or(OperationContractFact::ProtocolStep)?;
        let (declaring, name) = operation_of(package, model, source, bounds, storage)?;
        let anchor = package
            .node_key(source, bounds, storage)?
            .ok_or(OperationContractFact::ConcreteOperationAnchor)?;
        operations.push(Some(ContractOperationIdentity {
            declaring,
            name,
            anchor,
        }));
        open.push(open_argument_types(
            input,
            &lifting,
            &row.target,
            bounds,
            storage,
        )?);
    }
    let shared = shared_domains(view, input, refinement, bounds, storage)?;
    let mut extents = vec![ClaimExtent::from_domains(shared.clone())];
    for (identity, open) in operations.iter().zip(&open) {
        let Some(identity) = identity else {
            continue;
        };
        let mut domains = shared.clone();
        operation_type_domains(
            input,
            identity,
            open,
            position_limit,
            &mut domains,
            bounds,
            storage,
        )?;
        extents.push(ClaimExtent::from_domains(domains));
    }
    Ok(SimulationFacts {
        operations,
        extents,
    })
}

/// The declaring type and name of the operation anchor `node`.
#[implements("FR-940-AC-54")]
fn operation_of(
    package: &BarePackage<'_>,
    model: &StateModel,
    node: &CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(EffectiveId, String), PackageInputError> {
    let (context, name) = package
        .operation_anchor(node, bounds, storage)?
        .ok_or(OperationContractFact::SelectedOperationDeclaration)?;
    let owner = package
        .object_declaration_key(context)
        .ok_or(OperationContractFact::SelectedObjectIdentity)?;
    let declaring = model
        .type_identity(&owner)
        .ok_or(OperationContractFact::OperationOwnerTypeIdentity)?;
    Ok((declaring, name))
}

/// The abstract parameter types a step row leaves open, lifted to the
/// concrete types the object rows map.
#[implements("FR-940-AC-54")]
fn open_argument_types(
    input: &PackageModelInput<'_>,
    lifting: &BTreeMap<EffectiveId, EffectiveId>,
    target: &RefinementStepTarget,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<ValueType>, PackageInputError> {
    let RefinementStepTarget::Operation {
        operation,
        arguments,
        ..
    } = target
    else {
        return Ok(Vec::new());
    };
    if !arguments
        .iter()
        .any(|argument| matches!(argument, RefinementStepArgument::Open(_)))
    {
        return Ok(Vec::new());
    }
    let RefinementKey::Local(node) = operation else {
        return Err(OperationContractFact::ExternalAbstractOwner.into());
    };
    let (declaring, name) = operation_of(
        input.package(),
        input.refinement_model(),
        node,
        bounds,
        storage,
    )?;
    let model_input = input.input();
    let OperationLookup::Declared { operation, .. } =
        model_input
            .operations
            .resolve(model_input.types, declaring, &name, bounds, storage)?
    else {
        return Err(OperationContractFact::AbstractOperationSignature.into());
    };
    arguments
        .iter()
        .zip(operation.parameters())
        .filter(|(argument, _)| matches!(argument, RefinementStepArgument::Open(_)))
        .map(|(_, (_, parameter_type))| lift(lifting, parameter_type, bounds, storage))
        .collect()
}

/// `value_type` with every reference to an abstract object type replaced by
/// the concrete type `lifting` maps it to.
#[implements("FR-940-AC-54")]
fn lift(
    lifting: &BTreeMap<EffectiveId, EffectiveId>,
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ValueType, PackageInputError> {
    fold(
        &mut Lift {
            lifting,
            bounds,
            storage,
        },
        value_type,
    )
}

/// [`lift`] on an explicit heap stack, so a type nested to any depth lifts in
/// constant native stack. An `Option`, collection or map is rebuilt from its
/// lifted parts after them, as a recursive rebuild would.
struct Lift<'v> {
    lifting: &'v BTreeMap<EffectiveId, EffectiveId>,
    bounds: &'v Bounds,
    storage: &'v StorageBudget,
}

impl<'v> Fold for Lift<'v> {
    type Node = &'v ValueType;
    /// The container being rebuilt.
    type Frame = &'v ValueType;
    type Out = ValueType;
    type Err = PackageInputError;

    fn enter(
        &mut self,
        value_type: &'v ValueType,
        kids: &mut Kids<'_, '_, &'v ValueType>,
    ) -> Result<Entered<&'v ValueType, ValueType>, PackageInputError> {
        match value_type {
            ValueType::Reference(object) => Ok(Entered::Done(ValueType::Reference(
                self.lifting.get(object).unwrap_or(object).clone(),
            ))),
            ValueType::Option(payload) => {
                kids.push(payload);
                Ok(Entered::Open(value_type))
            }
            ValueType::Collection(collection) => {
                kids.push(collection.element());
                Ok(Entered::Open(value_type))
            }
            ValueType::Map(map) => {
                kids.extend([map.key(), map.values()]);
                Ok(Entered::Open(value_type))
            }
            other => Ok(Entered::Done(
                other.checked_copy(self.bounds, self.storage)?,
            )),
        }
    }

    fn exit(
        &mut self,
        value_type: &'v ValueType,
        kids: &mut [ValueType],
    ) -> Result<ValueType, PackageInputError> {
        let mut parts = kids
            .iter_mut()
            .map(|kid| std::mem::replace(kid, ValueType::Boolean));
        let mut part = || parts.next().ok_or(OperationContractFact::LiftedTypePart);
        match value_type {
            ValueType::Option(_) => Ok(ValueType::option(part()?, self.bounds, self.storage)?),
            ValueType::Collection(collection) => Ok(ValueType::collection(
                filament_exact::CollectionType::new(collection.kind(), part()?, collection.bound()),
                self.bounds,
                self.storage,
            )?),
            ValueType::Map(map) => {
                let key = part()?;
                let values = part()?;
                let lifted = filament_exact::MapType::new(key, values, map.bound())
                    .map_err(|_| OperationContractFact::OpenArgumentMapKey)?;
                Ok(ValueType::map(lifted, self.bounds, self.storage)?)
            }
            other => Ok(other.checked_copy(self.bounds, self.storage)?),
        }
    }
}

/// The domains every occurrence reads: each mapped concrete type's covering
/// population, each mapping expression's and each concrete invariant's.
#[implements("FR-940-AC-54")]
fn shared_domains(
    view: RefinementView<'_>,
    input: &PackageModelInput<'_>,
    refinement: &dyn RefinementRead,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Domains, PackageInputError> {
    let package = input.package();
    let model = input.refinement_model();
    let region = view
        .declaration_region()
        .ok_or(OperationContractFact::RefinementDeclarationSource)?;
    let mut mapped_types = BTreeSet::new();
    let mut projection_types = BTreeSet::new();
    for object in object_mappings(refinement) {
        let abstract_type = model
            .type_identity(object.abstract_type())
            .ok_or(OperationContractFact::SimulationAbstractObjectIdentity)?;
        let concrete_type = model
            .type_identity(object.concrete_type())
            .ok_or(OperationContractFact::SimulationConcreteObjectIdentity)?;
        mapped_types.insert(concrete_type.checked_copy(bounds, storage)?);
        projection_types.extend([abstract_type, concrete_type]);
    }
    let mut shared = Domains::new();
    for concrete_type in &mapped_types {
        add_covering_population(model, concrete_type, &mut shared, bounds, storage)?;
    }
    for field in view.objects().iter().flat_map(|object| &object.fields) {
        let projection = package
            .project_refinement_row(
                &field.expression,
                region,
                input.refinement_world(),
                bounds,
                storage,
            )
            .map_err(|failure| {
                use fsl_package::RefinementRowRefusal;
                match failure {
                    RefinementRowRefusal::Preparation(failure) => failure
                        .stop()
                        .map(|stop| PackageInputError::Stopped(stop.clone()))
                        .unwrap_or_else(|| {
                            PackageInputError::Fact(
                                OperationContractFact::SimulationMappingProjection,
                            )
                        }),
                    RefinementRowRefusal::Projection(failure) => failure
                        .stop()
                        .map(|stop| PackageInputError::Stopped(stop.clone()))
                        .unwrap_or_else(|| {
                            PackageInputError::Fact(
                                OperationContractFact::SimulationMappingProjection,
                            )
                        }),
                    _ => {
                        PackageInputError::Fact(OperationContractFact::SimulationMappingProjection)
                    }
                }
            })?;
        add_projection_populations(
            &projection,
            model,
            &projection_types,
            &mut shared,
            bounds,
            storage,
        )?;
    }
    for clause in input.state_clauses() {
        let Some(context) = model.type_key(clause.context.clone()) else {
            continue;
        };
        let context_identity = model
            .type_identity(context)
            .ok_or(OperationContractFact::SimulationInvariantContextIdentity)?;
        if clause.invariant
            && context.package == refinement.concrete_model()
            && !mapped_types.contains(&context_identity)
        {
            add_clause_populations(package, clause, model, &mut shared, bounds, storage)?;
        }
    }
    Ok(shared)
}

#[implements("FR-940-AC-54")]
fn add_covering_population(
    model: &StateModel,
    object: &EffectiveId,
    domains: &mut Domains,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), PackageInputError> {
    let population = model
        .covering_population(object, bounds, storage)?
        .map_err(|_| OperationContractFact::AmbiguousSimulationPopulation)?;
    let Some(population) = population else {
        return Ok(());
    };
    if population.maximum().is_some() {
        return Ok(());
    }
    let key = model
        .population_domain_key(&population, bounds, storage)?
        .ok_or(OperationContractFact::SimulationPopulationIdentity)?;
    domains.insert(key, DomainKind::Population);
    Ok(())
}

#[implements("FR-940-AC-54")]
fn add_projection_populations(
    projection: &ReaderProtocolProjection,
    model: &StateModel,
    excluded: &BTreeSet<EffectiveId>,
    domains: &mut Domains,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), PackageInputError> {
    let mut pending = vec![projection.root()];
    let mut visited = BTreeSet::new();
    while let Some(index) = pending.pop() {
        if !visited.insert(index) {
            continue;
        }
        match projection
            .kind(index)
            .ok_or(OperationContractFact::SimulationProjectionNode)?
        {
            NodeKind::Reaches { edge, .. } => {
                if !excluded.contains(&edge.owner) {
                    add_covering_population(model, &edge.owner, domains, bounds, storage)?;
                }
            }
            NodeKind::ReachesEnd {
                relationship, near, ..
            } => {
                let object = model
                    .relationship_end_object(relationship, *near)
                    .ok_or(OperationContractFact::SimulationRelationshipEndIdentity)?;
                if !excluded.contains(&object) {
                    add_covering_population(model, &object, domains, bounds, storage)?;
                }
            }
            _ => {}
        }
        pending.extend(
            projection
                .children(index)
                .ok_or(OperationContractFact::SimulationProjectionChildren)?
                .iter()
                .copied(),
        );
    }
    Ok(())
}

#[implements("FR-940-AC-54")]
fn add_clause_populations(
    package: &BarePackage<'_>,
    clause: &StateClauseEntry,
    model: &StateModel,
    domains: &mut Domains,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), PackageInputError> {
    let context = clause.context.clone();
    add_covering_population(model, &context, domains, bounds, storage)?;
    let projected = package
        .project_state_clause(&clause.identity, &clause.name, bounds, storage)
        .map_err(|failure| {
            failure
                .stop()
                .map(|stop| PackageInputError::Stopped(stop.clone()))
                .unwrap_or_else(|| {
                    PackageInputError::Fact(OperationContractFact::SimulationClauseProjection)
                })
        })?;
    add_projection_populations(
        projected.projection(),
        model,
        &BTreeSet::<EffectiveId>::new(),
        domains,
        bounds,
        storage,
    )
}

#[implements("FR-940-AC-54")]
fn operation_type_domains(
    input: &PackageModelInput<'_>,
    identity: &ContractOperationIdentity,
    open_parameter_types: &[ValueType],
    position_limit: u64,
    domains: &mut Domains,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), PackageInputError> {
    let model_input = input.input();
    let OperationLookup::Declared {
        declaring: _,
        operation,
    } = model_input.operations.resolve(
        model_input.types,
        identity.declaring.clone(),
        &identity.name,
        bounds,
        storage,
    )?
    else {
        return Err(OperationContractFact::SimulationOperationSignature.into());
    };
    let mut types = Vec::new();
    if let Some(result) = operation.result() {
        types.push(result.checked_copy(bounds, storage)?);
    }
    types.extend(
        operation
            .parameters()
            .iter()
            .map(|(_, value_type)| value_type.checked_copy(bounds, storage))
            .collect::<Result<Vec<_>, _>>()?,
    );
    types.extend(
        open_parameter_types
            .iter()
            .map(|value_type| value_type.checked_copy(bounds, storage))
            .collect::<Result<Vec<_>, _>>()?,
    );
    let roots = types
        .iter()
        .enumerate()
        .map(|(position, value_type)| {
            let position = u32::try_from(position)
                .map_err(|_| OperationContractFact::SimulationOperationTypePosition)?;
            Ok((identity.anchor.clone(), vec![position], value_type))
        })
        .collect::<Result<Vec<_>, OperationContractFact>>()?;
    let extent = fsl_semantics::family::classify_extent_at(
        &roots,
        model_input.types,
        position_limit,
        bounds,
        storage,
    )
    .map_err(|failure| match failure {
        fsl_semantics::family::ClassifyFailure::Stopped(stop) => PackageInputError::Stopped(stop),
        _ => PackageInputError::Fact(OperationContractFact::SimulationOperationTypeExtent),
    })?;
    if let ClaimExtent::Unbounded(unbounded) = extent {
        domains.extend(unbounded.iter().map(|(key, kind)| (key.clone(), kind)));
    }
    Ok(())
}

#[cfg(test)]
mod lift_tests {
    // Preserve the original moved fixtures' structural identity bytes.
    fn effective_id(seed: impl AsRef<[u8]>) -> filament_exact::EffectiveId {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let original = filament_exact::OriginalDeclarationKey::construct(
            "fixture".to_owned(),
            format!("{:?}", seed.as_ref()),
            exec.bounds(),
            exec.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        filament_exact::EffectiveId::construct(None, original, exec.bounds(), exec.builder())
            .unwrap_or_else(|error| std::panic::panic_any(error))
    }
    use std::collections::BTreeMap;

    use filament_exact::{CollectionKind, CollectionType, EffectiveId, MapType, ValueType};
    use ix_trace_rs::trace;

    use super::{lift, OperationContractFact, PackageInputError};

    /// The recursive rebuild [`lift`] replaced, kept as its oracle.
    fn recursive(
        lifting: &BTreeMap<EffectiveId, EffectiveId>,
        value_type: &ValueType,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ValueType, PackageInputError> {
        match value_type {
            ValueType::Reference(object) => Ok(ValueType::Reference(
                lifting.get(object).unwrap_or(object).clone(),
            )),
            ValueType::Option(payload) => Ok(ValueType::option(
                recursive(lifting, payload, bounds, storage)?,
                bounds,
                storage,
            )?),
            ValueType::Collection(collection) => Ok(ValueType::collection(
                CollectionType::new(
                    collection.kind(),
                    recursive(lifting, collection.element(), bounds, storage)?,
                    collection.bound(),
                ),
                bounds,
                storage,
            )?),
            ValueType::Map(map) => {
                let key = recursive(lifting, map.key(), bounds, storage)?;
                let values = recursive(lifting, map.values(), bounds, storage)?;
                let lifted = MapType::new(key, values, map.bound())
                    .map_err(|_| OperationContractFact::OpenArgumentMapKey)?;
                Ok(ValueType::map(lifted, bounds, storage)?)
            }
            other => Ok(other.checked_copy(bounds, storage)?),
        }
    }

    fn lifting() -> BTreeMap<EffectiveId, EffectiveId> {
        BTreeMap::from([(effective_id([1]), effective_id([2]))])
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
        }
    }

    /// A random type of at most `depth` levels over references (one lifted,
    /// one not), scalars, options, collections and maps.
    fn random(
        rng: &mut Rng,
        depth: usize,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> ValueType {
        let choice = if depth == 0 {
            rng.below(3)
        } else {
            rng.below(7)
        };
        match choice {
            0 => ValueType::Reference(effective_id([1])),
            1 => ValueType::Reference(effective_id([3])),
            2 => ValueType::Boolean,
            3 | 4 => ValueType::option(random(rng, depth - 1, bounds, storage), bounds, storage)
                .unwrap_or_else(|error| std::panic::panic_any(error)),
            5 => ValueType::collection(
                CollectionType::new(
                    CollectionKind::Sequence,
                    random(rng, depth - 1, bounds, storage),
                    None,
                ),
                bounds,
                storage,
            )
            .unwrap_or_else(|error| std::panic::panic_any(error)),
            _ => {
                let key = if rng.below(2) == 0 {
                    ValueType::Reference(effective_id([1]))
                } else {
                    ValueType::Integer
                };
                ValueType::map(
                    MapType::new(key, random(rng, depth - 1, bounds, storage), None)
                        .unwrap_or_else(|error| std::panic::panic_any(error)),
                    bounds,
                    storage,
                )
                .unwrap_or_else(|error| std::panic::panic_any(error))
            }
        }
    }

    /// On random types, the lifted type equals the recursive rebuild's.
    #[trace("FR-940-AC-54", "TC-902")]
    #[test]
    fn lift_matches_the_recursive_rebuild() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let lifting = lifting();
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        for _ in 0..2000 {
            let depth = 1 + rng.below(8);
            let value_type = random(&mut rng, depth, exec.bounds(), exec.builder());
            let lifted = match lift(&lifting, &value_type, exec.bounds(), exec.builder()) {
                Ok(value_type) => value_type,
                Err(PackageInputError::Stopped(stop)) => std::panic::panic_any(stop),
                Err(failure) => std::panic::panic_any(failure),
            };
            let rebuilt = match recursive(&lifting, &value_type, exec.bounds(), exec.builder()) {
                Ok(value_type) => value_type,
                Err(PackageInputError::Stopped(stop)) => std::panic::panic_any(stop),
                Err(failure) => std::panic::panic_any(failure),
            };
            assert_eq!(lifted, rebuilt,);
        }
    }

    /// A 100,000-deep `Option` chain around a lifted reference lifts on a
    /// 512 KiB stack, to the same chain around the concrete reference.
    #[trace("FR-940-AC-54", "TC-902")]
    #[test]
    fn a_deep_option_type_lifts_on_a_small_stack() {
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let lifting = lifting();
                let root = crate::test_context::TestRoot::new();
                let exec = root.exec();
                let mut value_type = ValueType::Reference(effective_id([1]));
                let mut expected = ValueType::Reference(effective_id([2]));
                for _ in 0..100_000 {
                    value_type = ValueType::option(value_type, exec.bounds(), exec.builder())
                        .unwrap_or_else(|error| std::panic::panic_any(error));
                    expected = ValueType::option(expected, exec.bounds(), exec.builder())
                        .unwrap_or_else(|error| std::panic::panic_any(error));
                }
                let lifted = match lift(&lifting, &value_type, exec.bounds(), exec.builder()) {
                    Ok(value_type) => value_type,
                    Err(PackageInputError::Stopped(stop)) => std::panic::panic_any(stop),
                    Err(failure) => std::panic::panic_any(failure),
                };
                assert_eq!(lifted, expected);
            })
            .unwrap_or_else(|error| std::panic::panic_any(error));
        match handle.join() {
            Ok(()) => {}
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }
}
