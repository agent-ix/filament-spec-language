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
use filament_exact::{EffectiveId, ValueType};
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

use super::OperationContractFact;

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
) -> Result<SimulationFacts, OperationContractFact> {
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
        let (declaring, name) = operation_of(package, model, source)?;
        let anchor = package
            .node_key(source)
            .ok_or(OperationContractFact::ConcreteOperationAnchor)?;
        operations.push(Some(ContractOperationIdentity {
            declaring,
            name,
            anchor,
        }));
        open.push(open_argument_types(input, &lifting, &row.target)?);
    }
    let shared = shared_domains(view, input, refinement)?;
    let mut extents = vec![ClaimExtent::from_domains(shared.clone())];
    for (identity, open) in operations.iter().zip(&open) {
        let Some(identity) = identity else {
            continue;
        };
        let mut domains = shared.clone();
        operation_type_domains(input, identity, open, position_limit, &mut domains)?;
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
) -> Result<(EffectiveId, String), OperationContractFact> {
    let (context, name) = package
        .operation_anchor(node)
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
) -> Result<Vec<ValueType>, OperationContractFact> {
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
        return Err(OperationContractFact::ExternalAbstractOwner);
    };
    let (declaring, name) = operation_of(input.package(), input.refinement_model(), node)?;
    let model_input = input.input();
    let OperationLookup::Declared { operation, .. } =
        model_input
            .operations
            .resolve(model_input.types, declaring, &name)
    else {
        return Err(OperationContractFact::AbstractOperationSignature);
    };
    arguments
        .iter()
        .zip(operation.parameters())
        .filter(|(argument, _)| matches!(argument, RefinementStepArgument::Open(_)))
        .map(|(_, (_, parameter_type))| lift(lifting, parameter_type))
        .collect()
}

/// `value_type` with every reference to an abstract object type replaced by
/// the concrete type `lifting` maps it to.
#[implements("FR-940-AC-54")]
fn lift(
    lifting: &BTreeMap<EffectiveId, EffectiveId>,
    value_type: &ValueType,
) -> Result<ValueType, OperationContractFact> {
    fold(&mut Lift { lifting }, value_type)
}

/// [`lift`] on an explicit heap stack, so a type nested to any depth lifts in
/// constant native stack. An `Option`, collection or map is rebuilt from its
/// lifted parts after them, as a recursive rebuild would.
struct Lift<'v> {
    lifting: &'v BTreeMap<EffectiveId, EffectiveId>,
}

impl<'v> Fold for Lift<'v> {
    type Node = &'v ValueType;
    /// The container being rebuilt.
    type Frame = &'v ValueType;
    type Out = ValueType;
    type Err = OperationContractFact;

    fn enter(
        &mut self,
        value_type: &'v ValueType,
        kids: &mut Kids<'_, '_, &'v ValueType>,
    ) -> Result<Entered<&'v ValueType, ValueType>, OperationContractFact> {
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
            other => Ok(Entered::Done(other.clone())),
        }
    }

    fn exit(
        &mut self,
        value_type: &'v ValueType,
        kids: &mut [ValueType],
    ) -> Result<ValueType, OperationContractFact> {
        let mut parts = kids
            .iter_mut()
            .map(|kid| std::mem::replace(kid, ValueType::Boolean));
        let mut part = || parts.next().ok_or(OperationContractFact::LiftedTypePart);
        match value_type {
            ValueType::Option(_) => Ok(ValueType::option(part()?)),
            ValueType::Collection(collection) => Ok(ValueType::collection(
                filament_exact::CollectionType::new(collection.kind(), part()?, collection.bound()),
            )),
            ValueType::Map(map) => {
                let key = part()?;
                let values = part()?;
                let lifted = filament_exact::MapType::new(key, values, map.bound())
                    .map_err(|_| OperationContractFact::OpenArgumentMapKey)?;
                Ok(ValueType::Map(std::sync::Arc::new(lifted)))
            }
            other => Ok(other.clone()),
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
) -> Result<Domains, OperationContractFact> {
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
        mapped_types.insert(concrete_type.clone());
        projection_types.extend([abstract_type, concrete_type]);
    }
    let mut shared = Domains::new();
    for concrete_type in &mapped_types {
        add_covering_population(model, concrete_type.clone(), &mut shared)?;
    }
    for field in view.objects().iter().flat_map(|object| &object.fields) {
        let projection = package
            .project_refinement_row(&field.expression, region, input.refinement_world())
            .map_err(|_| OperationContractFact::SimulationMappingProjection)?;
        add_projection_populations(&projection, model, &projection_types, &mut shared)?;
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
            add_clause_populations(package, clause, model, &mut shared)?;
        }
    }
    Ok(shared)
}

#[implements("FR-940-AC-54")]
fn add_covering_population(
    model: &StateModel,
    object: EffectiveId,
    domains: &mut Domains,
) -> Result<(), OperationContractFact> {
    let population = model
        .covering_population(object.clone())
        .map_err(|_| OperationContractFact::AmbiguousSimulationPopulation)?;
    let Some(population) = population else {
        return Ok(());
    };
    if population.maximum().is_some() {
        return Ok(());
    }
    let key = model
        .population_domain_key(&population)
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
) -> Result<(), OperationContractFact> {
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
                    add_covering_population(model, edge.owner.clone(), domains)?;
                }
            }
            NodeKind::ReachesEnd {
                relationship, near, ..
            } => {
                let object = model
                    .relationship_end_object(relationship, *near)
                    .ok_or(OperationContractFact::SimulationRelationshipEndIdentity)?;
                if !excluded.contains(&object) {
                    add_covering_population(model, object, domains)?;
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
) -> Result<(), OperationContractFact> {
    add_covering_population(model, clause.context.clone(), domains)?;
    let projected = package
        .project_state_clause(&clause.identity, &clause.name)
        .map_err(|_| OperationContractFact::SimulationClauseProjection)?;
    add_projection_populations(
        projected.projection(),
        model,
        &BTreeSet::<EffectiveId>::new(),
        domains,
    )
}

#[implements("FR-940-AC-54")]
fn operation_type_domains(
    input: &PackageModelInput<'_>,
    identity: &ContractOperationIdentity,
    open_parameter_types: &[ValueType],
    position_limit: u64,
    domains: &mut Domains,
) -> Result<(), OperationContractFact> {
    let model_input = input.input();
    let OperationLookup::Declared {
        declaring: _,
        operation,
    } = model_input.operations.resolve(
        model_input.types,
        identity.declaring.clone(),
        &identity.name,
    )
    else {
        return Err(OperationContractFact::SimulationOperationSignature);
    };
    let mut types = Vec::new();
    if let Some(result) = operation.result() {
        types.push(result.clone());
    }
    types.extend(
        operation
            .parameters()
            .iter()
            .map(|(_, value_type)| value_type.clone()),
    );
    types.extend(open_parameter_types.iter().cloned());
    let roots = types
        .iter()
        .enumerate()
        .map(|(position, value_type)| {
            let position = u32::try_from(position)
                .map_err(|_| OperationContractFact::SimulationOperationTypePosition)?;
            Ok((identity.anchor.clone(), vec![position], value_type))
        })
        .collect::<Result<Vec<_>, OperationContractFact>>()?;
    let extent =
        fsl_semantics::family::classify_extent_at(&roots, model_input.types, position_limit)
            .map_err(|_| OperationContractFact::SimulationOperationTypeExtent)?;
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
        .expect("a fixture declaration key");
        filament_exact::EffectiveId::construct(None, original, exec.bounds(), exec.builder())
            .expect("a fixture effective identity")
    }
    use std::collections::BTreeMap;

    use filament_exact::{CollectionKind, CollectionType, EffectiveId, MapType, ValueType};
    use ix_trace_rs::trace;

    use super::{lift, OperationContractFact};

    /// The recursive rebuild [`lift`] replaced, kept as its oracle.
    fn recursive(
        lifting: &BTreeMap<EffectiveId, EffectiveId>,
        value_type: &ValueType,
    ) -> Result<ValueType, OperationContractFact> {
        match value_type {
            ValueType::Reference(object) => Ok(ValueType::Reference(
                lifting.get(object).unwrap_or(object).clone(),
            )),
            ValueType::Option(payload) => Ok(ValueType::option(recursive(lifting, payload)?)),
            ValueType::Collection(collection) => Ok(ValueType::collection(CollectionType::new(
                collection.kind(),
                recursive(lifting, collection.element())?,
                collection.bound(),
            ))),
            ValueType::Map(map) => {
                let key = recursive(lifting, map.key())?;
                let values = recursive(lifting, map.values())?;
                let lifted = MapType::new(key, values, map.bound())
                    .map_err(|_| OperationContractFact::OpenArgumentMapKey)?;
                Ok(ValueType::Map(std::sync::Arc::new(lifted)))
            }
            other => Ok(other.clone()),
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
    fn random(rng: &mut Rng, depth: usize) -> ValueType {
        let choice = if depth == 0 {
            rng.below(3)
        } else {
            rng.below(7)
        };
        match choice {
            0 => ValueType::Reference(effective_id([1])),
            1 => ValueType::Reference(effective_id([3])),
            2 => ValueType::Boolean,
            3 | 4 => ValueType::option(random(rng, depth - 1)),
            5 => ValueType::collection(CollectionType::new(
                CollectionKind::Sequence,
                random(rng, depth - 1),
                None,
            )),
            _ => {
                let key = if rng.below(2) == 0 {
                    ValueType::Reference(effective_id([1]))
                } else {
                    ValueType::Integer
                };
                ValueType::Map(std::sync::Arc::new(
                    MapType::new(key, random(rng, depth - 1), None).expect("a leaf key"),
                ))
            }
        }
    }

    /// On random types, the lifted type equals the recursive rebuild's.
    #[trace("FR-940-AC-54", "TC-902")]
    #[test]
    fn lift_matches_the_recursive_rebuild() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let lifting = lifting();
        for _ in 0..2000 {
            let depth = 1 + rng.below(8);
            let value_type = random(&mut rng, depth);
            assert_eq!(
                lift(&lifting, &value_type),
                recursive(&lifting, &value_type)
            );
        }
    }

    /// A 100,000-deep `Option` chain around a lifted reference lifts on a
    /// 512 KiB stack, to the same chain around the concrete reference.
    #[trace("FR-940-AC-54", "TC-902")]
    #[test]
    fn a_deep_option_type_lifts_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let lifting = lifting();
                let mut value_type = ValueType::Reference(effective_id([1]));
                let mut expected = ValueType::Reference(effective_id([2]));
                for _ in 0..100_000 {
                    value_type = ValueType::option(value_type);
                    expected = ValueType::option(expected);
                }
                assert!(lift(&lifting, &value_type) == Ok(expected));
            })
            .expect("the thread starts")
            .join()
            .expect("the lift does not overflow the stack");
    }
}
