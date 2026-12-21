// SPDX-License-Identifier: AGPL-3.0-or-later
//! The front end of the planner (FSL FR-529, FR-530): build a
//! [`PlannerDeclaration`] from the checked package that carries the
//! declaration.
//!
//! The S3 slot types ([`GuaranteeSlot`], [`CompositionSlot`]) become
//! [`DerivedSlot`]s whose [`SlotKey`]s are exactly the item-shaped members
//! `fsl-route` writes into the premise's request item, so the `identity` of
//! a request slot is what [`read_premise_item`](super::read_premise_item)
//! reads back from the item.
//!
//! The request item's `subject` member is the producer's, not the checked
//! package's, so the key spells it from the subject identity text the slot
//! carries ([`subject_text`]); a producer that writes the premise's request
//! item writes the same member.

use filament_checked::model::capability::Capability;
use filament_exact::{EffectiveId, NodeKey, Origin, OriginalDeclarationKey, Role, Stop};
use filament_semantic_value::fairness::{
    FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation, PropertyForm,
};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::{Code, Span};
use fsl_package::CheckedPackage;
use fsl_semantics::check::{
    CheckedComposition, CheckedImplementationGuarantee, ClauseConstraint, ClauseRef,
    ComponentGuaranteeKey, CompositionRule, CompositionSlot, CompositionSlotKey,
    Correspondence as SemCorrespondence, ExtentClass, GuaranteeSlot, ItemPlacement,
    SlotBacking as SemBacking, SlotKey as SemSlotKey, SlotRole as SemRole, Supplies,
};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

use super::declaration::{
    ClauseFacts, ClauseForm, Contracts, DerivedSlot, EnvSupplies, EnvironmentMember, ItemRole,
    PlannerDeclaration, SchedulingPremise, SlotBacking, SlotRole,
};
use super::json::canonical_text;
use super::key::{
    ClaimKind, Correspondence, CorrespondenceRole, FairnessKey, ItemKey, KeyWireError, LocalKey,
    OperationRef, SlotKey,
};
use super::interface_mismatch;

/// Why a checked package yields no planner declaration for a node.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DeclarationRefusal {
    /// The node is no implementation guarantee or composition of the
    /// package.
    #[error("the node is no implementation guarantee or composition of the package")]
    NoDeclaration,
    /// The declaration's item is refused: an unbound model element
    /// (`missing_declaration`/`missing-name`). No other item of the package is
    /// affected.
    #[error("the item is refused: {code:?}/{cause}")]
    ItemRefused {
        /// The refusal's code.
        code: Code,
        /// The refusal's cause.
        cause: &'static str,
    },
    /// The composition's dependency graph holds a cycle, which no rule settles
    /// (FSpec FR-489 "Cycles"): its item is `unsupported`, and no premise is
    /// derived for it.
    #[error("the composition's dependency graph holds a cycle")]
    Cyclic,
    /// The composition's rule is not settled by the planner; its item is a
    /// request item routed to a composition-capable provider (FSpec
    /// FR-491 "Derived item and slots").
    #[error("the rule `{0}` is not settled by the planner")]
    NotPlannerLocal(&'static str),
    /// The guarantee's abstraction relation is not bound in the package.
    #[error("the guarantee's abstraction relation is not bound in the package")]
    NoRelation,
    /// A slot carries a capability kind no premise item has.
    #[error("a slot carries a capability kind no premise item has")]
    NotAPremiseKind,
    /// A source span lies outside the source it names.
    #[error("a source span is not a region of the package source")]
    SourceRegion,
    /// A key member could not be written.
    #[error(transparent)]
    Key(#[from] KeyWireError),
    /// The fixed wire bounds or storage of the declaration reader stopped an
    /// identity it builds; the kernel stop is kept as it arose.
    #[error("the declaration reader stopped: {0:?}")]
    Stopped(Stop),
}

/// The claim occurrence `claim#ordinal`, built under the declaration
/// reader's fixed wire bounds.
fn claim_origin(ordinal: u64) -> Result<Origin, DeclarationRefusal> {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    Role::construct("claim".to_owned(), bounds, storage)
        .and_then(|role| Origin::construct(role, ordinal, bounds, storage))
        .map_err(DeclarationRefusal::Stopped)
}

/// The canonical text of the `subject` member a premise's request item
/// carries for the subject `identity` (the S3 slot key's subject text),
/// with empty snapshot, universe and proof-bound selections. Component peer
/// assumptions are separate members of the slot identity.
#[implements("FSpec-FR-492-AC-18")]
pub fn subject_text(identity: &str) -> Result<String, KeyWireError> {
    super::key_build::subject_text(identity)
}

impl PlannerDeclaration {
    /// The planner declaration of the implementation guarantee or the
    /// `assume-guarantee` composition at `node` in `package`. The package
    /// identity text is the checked package's own (`SourceCheckedGraph::package_name`),
    /// never a caller's string.
    ///
    /// # Errors
    ///
    /// [`DeclarationRefusal`] when `node` names no such declaration, the
    /// declaration's item is refused, or its rule is not planner-local.
    pub fn from_package(
        package: &CheckedPackage,
        node: &NodeKey,
    ) -> Result<Self, DeclarationRefusal> {
        let graph = package.checker_record();
        let identity = graph.checked().package_name();
        let regions = Regions {
            source: graph.source(),
        };
        if let Some(guarantee) = graph
            .implementation_guarantees()
            .iter()
            .find(|guarantee| guarantee.node() == node)
        {
            return guarantee_declaration(package, guarantee, identity, &regions);
        }
        if let Some(composition) = graph
            .compositions()
            .iter()
            .find(|composition| composition.node() == node)
        {
            return composition_declaration(composition, identity, &regions)
                .map(|declaration| with_contracts(package, declaration));
        }
        Err(DeclarationRefusal::NoDeclaration)
    }
}

/// `declaration` with the effective operation contracts of each
/// `component-guarantee` slot's component package among `package`'s
/// dependencies (FSpec FR-176 "Shared subject").
#[implements("FSpec-FR-176-AC-10")]
fn with_contracts(
    package: &CheckedPackage,
    mut declaration: PlannerDeclaration,
) -> PlannerDeclaration {
    for (index, derived) in declaration.slots.iter().enumerate() {
        let component = super::ag1::component_key(derived)
            .and_then(|key| key.component_package.as_deref())
            .and_then(|identity| LibraryName::new(identity).ok())
            .and_then(|library| package.dependencies().get(&library));
        let Some(component) = component else {
            continue;
        };
        let clauses = component.checker_record().checked().state_clauses();
        let contracts = super::ag1::contracts_of(
            clauses
                .iter()
                .map(|clause| (clause.kind(), clause.identity().clone())),
        );
        declaration.contracts.insert(index, contracts);
    }
    declaration
}

/// One slot of a composition's derived slot list (FSpec FR-491 "Derived item
/// and slots"): the checked slot and the slot key the planner and a request's
/// `premises` member spell it with.
#[derive(Clone, Debug)]
pub struct CompositionPremise {
    /// The slot as the checker derived it.
    pub slot: CompositionSlot,
    /// The slot's role and key.
    pub derived: DerivedSlot,
}

/// Every slot the composition declared at `node` derives, in FSpec FR-491's
/// order, under any rule: the keys a routed composition item's `premises`
/// member holds.
///
/// # Errors
///
/// [`DeclarationRefusal`] when `node` names no composition, or its
/// dependency graph holds a cycle.
#[implements("FSpec-FR-492-AC-18")]
pub fn composition_premises(
    package: &CheckedPackage,
    node: &NodeKey,
) -> Result<Vec<CompositionPremise>, DeclarationRefusal> {
    let graph = package.checker_record();
    let composition = graph
        .compositions()
        .iter()
        .find(|composition| composition.node() == node)
        .ok_or(DeclarationRefusal::NoDeclaration)?;
    if !composition.cycles().is_empty() {
        return Err(DeclarationRefusal::Cyclic);
    }
    let regions = Regions {
        source: graph.source(),
    };
    let slots = composition.slots();
    let context = CompositionContext {
        composition,
        regions: &regions,
        slots: &slots,
    };
    slots
        .iter()
        .map(|slot| {
            let derived = context.slot(slot)?;
            Ok(CompositionPremise {
                slot: slot.clone(),
                derived,
            })
        })
        .collect()
}

/// Turns S3 spans into regions of the package source.
struct Regions<'a> {
    source: &'a fsl_foundation::source::provenance::RawSourceRef,
}

impl Regions<'_> {
    fn region(&self, span: Span) -> Result<SourceRegion, DeclarationRefusal> {
        let (start, end) = (
            u64::try_from(span.start).map_err(|_| DeclarationRefusal::SourceRegion)?,
            u64::try_from(span.end).map_err(|_| DeclarationRefusal::SourceRegion)?,
        );
        SourceRegion::new(self.source.clone(), start, end)
            .map_err(|_| DeclarationRefusal::SourceRegion)
    }
}

fn assumption_slot_indices(
    peers: &[ClauseRef],
    slots: &[CompositionSlot],
) -> Result<Vec<u64>, DeclarationRefusal> {
    let mut assumptions = Vec::with_capacity(peers.len());
    for peer in peers {
        let slot = slots
            .iter()
            .find(|slot| {
                slot.role == SemRole::ComponentGuarantee && slot.guarantee.as_ref() == Some(peer)
            })
            .ok_or(DeclarationRefusal::NoDeclaration)?;
        assumptions
            .push(u64::try_from(slot.index).map_err(|_| DeclarationRefusal::Key(KeyWireError))?);
    }
    assumptions.sort_unstable();
    Ok(assumptions)
}

fn slot_role(role: SemRole) -> Option<SlotRole> {
    Some(match role {
        SemRole::ModelClaim => SlotRole::ModelClaim,
        SemRole::Initialization => SlotRole::Initialization,
        SemRole::TransitionSimulation => SlotRole::TransitionSimulation,
        SemRole::Frame => SlotRole::Frame,
        SemRole::Environment => SlotRole::Environment,
        SemRole::NoDivergence => SlotRole::NoDivergence,
        SemRole::FairnessCorrespondence => SlotRole::FairnessCorrespondence,
        SemRole::ComponentGuarantee => SlotRole::ComponentGuarantee,
        SemRole::Rely => SlotRole::Rely,
        SemRole::LivenessDependency => SlotRole::LivenessDependency,
        SemRole::Fairness => SlotRole::Fairness,
        SemRole::Guarantee | SemRole::Composition => return None,
    })
}

fn correspondence_role(role: SemRole) -> Option<CorrespondenceRole> {
    Some(match role {
        SemRole::Initialization => CorrespondenceRole::Initialization,
        SemRole::TransitionSimulation => CorrespondenceRole::TransitionSimulation,
        SemRole::Frame => CorrespondenceRole::Frame,
        SemRole::NoDivergence => CorrespondenceRole::NoDivergence,
        _ => return None,
    })
}

fn operation_ref(context: &NodeKey, operation: &str) -> OperationRef {
    OperationRef {
        context: context.clone(),
        operation: operation.to_owned(),
    }
}

fn fairness_keys(constraints: &[FairnessConstraint]) -> Result<Vec<FairnessKey>, KeyWireError> {
    constraints.iter().map(FairnessKey::of).collect()
}

/// Neutral request identity inputs shared by source and admitted adapters.
pub(super) struct ItemKeyInput<'a> {
    pub claim: OccurrenceKey,
    pub kind: ClaimKind,
    pub subject_identity: &'a str,
    pub assumptions: &'a [u64],
    pub fairness: Vec<FairnessKey>,
    pub stutter_closure: bool,
    pub correspondence: Option<Correspondence>,
    pub extent: ExtentClass,
}

#[implements("FSpec-FR-492-AC-18")]
pub(super) fn item_key_from_input(input: ItemKeyInput<'_>) -> Result<ItemKey, KeyWireError> {
    super::key_build::item_key(input, None).map_err(|_| KeyWireError)
}

/// The text of a constraint as a local slot key member.
fn constraint_member(constraint: &FairnessConstraint) -> Result<String, KeyWireError> {
    Ok(canonical_text(&FairnessKey::of(constraint)?.to_value()?))
}

/// The item key of an S3 item-backed slot key, checked under `assumptions`.
#[implements("FSpec-FR-492-AC-18")]
fn item_key(key: &SemSlotKey, assumptions: &[u64]) -> Result<ItemKey, DeclarationRefusal> {
    let kind = match key.kind {
        Capability::OperationContract => ClaimKind::OperationContract,
        Capability::TemporalSatisfaction => ClaimKind::TemporalSatisfaction,
        Capability::Composition => ClaimKind::Composition,
        _ => return Err(DeclarationRefusal::NotAPremiseKind),
    };
    let fairness = if kind == ClaimKind::TemporalSatisfaction {
        fairness_keys(&key.fairness)?
    } else {
        Vec::new()
    };
    let correspondence = key
        .correspondence
        .as_ref()
        .and_then(|c: &SemCorrespondence| {
            Some(Correspondence {
                role: correspondence_role(c.role)?,
                operation: c
                    .operation
                    .as_ref()
                    .map(|(context, name)| operation_ref(context, name.as_str())),
            })
        });
    Ok(item_key_from_input(ItemKeyInput {
        claim: OccurrenceKey::new(key.claim.clone(), claim_origin(u64::from(key.ordinal))?),
        kind,
        subject_identity: &key.subject,
        assumptions,
        fairness,
        stutter_closure: key.stutter_closure,
        correspondence,
        extent: key.extent,
    })?)
}

fn local(role: SlotRole, members: Vec<String>) -> SlotKey {
    SlotKey::Local(LocalKey { role, members })
}

/// The effective identity a supplied scheduling constraint's operation is
/// spelled with: the clause's own constraint on the same operation when it
/// has one, else the context node's.
fn supplied_constraint(
    clause: &[ClauseConstraint],
    kind: FairnessKind,
    granularity: FairnessGranularity,
    context: &NodeKey,
    operation: &str,
) -> Result<FairnessConstraint, DeclarationRefusal> {
    let declaring = match clause
        .iter()
        .find(|entry| entry.context == *context && entry.operation.as_str() == operation)
    {
        Some(entry) => entry.constraint.operation().declaring_type(),
        None => {
            let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
            context
                .to_identity_text(bounds, storage)
                .and_then(|node| {
                    OriginalDeclarationKey::construct(
                        context.package().to_owned(),
                        node.as_str().to_owned(),
                        bounds,
                        storage,
                    )
                })
                .and_then(|original| EffectiveId::construct(None, original, bounds, storage))
                .map_err(DeclarationRefusal::Stopped)?
        }
    };
    Ok(FairnessConstraint::new(
        kind,
        FairnessOperation::new(declaring, operation.to_owned()),
        granularity,
    ))
}

/// One environment member of a declaration, its supplied scheduling
/// constraint spelled against `clause`.
fn environment_member(
    member: &fsl_semantics::check::EnvironmentMember,
    clause: &[ClauseConstraint],
) -> Result<EnvironmentMember, DeclarationRefusal> {
    Ok(EnvironmentMember {
        name: member.name.as_str().to_owned(),
        supplier: member.supplier.clone(),
        supplies: match &member.supplies {
            Supplies::Fairness {
                kind,
                granularity,
                context,
                operation,
            } => EnvSupplies::Fairness(SchedulingPremise {
                constraint: supplied_constraint(
                    clause,
                    *kind,
                    *granularity,
                    context,
                    operation.as_str(),
                )?,
                operation: operation_ref(context, operation.as_str()),
            }),
            Supplies::Assumption(node) => EnvSupplies::Assumption(node.clone()),
        },
    })
}

fn guarantee_declaration(
    package: &CheckedPackage,
    guarantee: &CheckedImplementationGuarantee,
    identity: &str,
    regions: &Regions<'_>,
) -> Result<PlannerDeclaration, DeclarationRefusal> {
    if let Some(refusal) = guarantee.item_refusal() {
        return Err(DeclarationRefusal::ItemRefused {
            code: refusal.code(),
            cause: refusal.cause(),
        });
    }
    let relation = package
        .abstraction()
        .ok_or(DeclarationRefusal::NoRelation)?;
    let clause = guarantee.clause();
    let environment = guarantee
        .environment()
        .iter()
        .map(|member| environment_member(member, &clause.fairness))
        .collect::<Result<Vec<_>, _>>()?;
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    let slots = guarantee
        .slots(identity, bounds, storage)
        .map_err(DeclarationRefusal::Stopped)?
        .iter()
        .map(|slot| guarantee_slot(slot, &clause.fairness, regions))
        .collect::<Result<Vec<_>, _>>()?;
    let spans = guarantee.spans();
    Ok(PlannerDeclaration {
        original_requests: Default::default(),
        public_original_requests: Default::default(),
        role: ItemRole::Guarantee,
        node: guarantee.node().clone(),
        package: identity.to_owned(),
        rule: None,
        composition_profile: None,
        cyclic: false,
        cycle_guarantees: Vec::new(),
        cycle_guarantee_slots: Vec::new(),
        clause: Some(ClauseFacts {
            node: clause.node.clone(),
            form: if clause.form == PropertyForm::Liveness {
                ClauseForm::Liveness
            } else {
                ClauseForm::Safety
            },
            fairness: clause
                .fairness
                .iter()
                .map(|entry| entry.constraint.clone())
                .collect(),
            fragment_operator: guarantee.fragment_operator(),
            clause_text_span: Some(regions.region(spans.clause)?),
        }),
        relation_sources: guarantee
            .rust_paths(relation)
            .iter()
            .map(|path| path.as_str().to_owned())
            .collect(),
        relation_node: Some(guarantee.relation().clone()),
        environment,
        slots,
        supplies: Vec::new(),
        mismatch: None,
        contracts: Contracts::new(),
    })
}

fn guarantee_slot(
    slot: &GuaranteeSlot,
    clause: &[ClauseConstraint],
    regions: &Regions<'_>,
) -> Result<DerivedSlot, DeclarationRefusal> {
    let role = slot_role(slot.role).ok_or(DeclarationRefusal::NotAPremiseKind)?;
    // A fairness-correspondence slot names its constraint; its operation is
    // the one the clause's constraint is over.
    let operation = slot
        .operation
        .as_ref()
        .map(|(context, name)| operation_ref(context, name.as_str()))
        .or_else(|| {
            let constraint = slot.constraint.as_ref()?;
            let entry = clause
                .iter()
                .find(|entry| entry.constraint == *constraint)?;
            Some(operation_ref(&entry.context, entry.operation.as_str()))
        });
    let constraint_text = || {
        slot.constraint
            .as_ref()
            .map(constraint_member)
            .transpose()
            .map(Option::unwrap_or_default)
    };
    let operation_text = operation
        .as_ref()
        .map(|operation| operation.operation.clone())
        .unwrap_or_default();
    let (key, backing) = match (slot.backing, role) {
        (SemBacking::Item, _) => {
            let key = slot
                .key
                .as_ref()
                .ok_or(DeclarationRefusal::NotAPremiseKind)?;
            (SlotKey::Item(item_key(key, &[])?), SlotBacking::Item)
        }
        (SemBacking::Environment, _) => {
            let name = slot
                .environment
                .as_ref()
                .map(|name| name.as_str().to_owned())
                .unwrap_or_default();
            (
                local(role, vec![name.clone()]),
                SlotBacking::Environment { member: Some(name) },
            )
        }
        (SemBacking::PlannerLocal, _) => (
            local(role, vec![operation_text, constraint_text()?]),
            SlotBacking::PlannerLocal,
        ),
        (SemBacking::Unfilled, SlotRole::Environment) => (
            local(role, vec![constraint_text()?]),
            SlotBacking::Environment { member: None },
        ),
        (SemBacking::Unfilled, _) => (local(role, vec![operation_text]), SlotBacking::Unfilled),
    };
    Ok(DerivedSlot {
        role,
        key,
        backing,
        constraint: slot.constraint.clone(),
        operation,
        premise_subject: None,
        peer_clause: None,
        peer_occurrence: None,
        source: Some(regions.region(slot.source)?),
    })
}

#[implements("FR-530-AC-11", "FR-530-AC-12")]
#[implements("FSpec-FR-492-AC-18")]
fn composition_declaration(
    composition: &CheckedComposition,
    identity: &str,
    regions: &Regions<'_>,
) -> Result<PlannerDeclaration, DeclarationRefusal> {
    if composition.rule() != CompositionRule::AssumeGuarantee {
        return Err(DeclarationRefusal::NotPlannerLocal(
            composition.rule().as_str(),
        ));
    }
    if !composition.cycles().is_empty() && !composition.has_selected_fixed_point_profile() {
        return Err(DeclarationRefusal::Cyclic);
    }
    let item = composition.item();
    debug_assert_eq!(item.placement, ItemPlacement::PlannerLocal);
    let clause_constraints: Vec<ClauseConstraint> = composition
        .clauses()
        .iter()
        .flat_map(|facts| facts.fairness.iter().cloned())
        .collect();
    let environment = composition
        .environment()
        .iter()
        .map(|member| environment_member(member, &clause_constraints))
        .collect::<Result<Vec<_>, _>>()?;
    let supplies = composition
        .supplies()
        .iter()
        .map(|supply| {
            supplied_constraint(
                &clause_constraints,
                supply.kind,
                supply.granularity,
                &supply.context,
                supply.operation.as_str(),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let context = CompositionContext {
        composition,
        regions,
        slots: &item.premises,
    };
    let slots = item
        .premises
        .iter()
        .map(|slot| context.slot(slot))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(PlannerDeclaration {
        original_requests: Default::default(),
        public_original_requests: Default::default(),
        role: ItemRole::Composition,
        node: composition.node().clone(),
        package: identity.to_owned(),
        rule: Some(composition.rule().as_str().to_owned()),
        composition_profile: composition.composition_profile().cloned(),
        cyclic: !composition.cycles().is_empty(),
        cycle_guarantees: composition
            .cycles()
            .iter()
            .map(|cycle| cycle.guarantees.iter().map(ToString::to_string).collect())
            .collect(),
        cycle_guarantee_slots: composition
            .cycles()
            .iter()
            .map(|cycle| {
                cycle
                    .guarantees
                    .iter()
                    .map(|reference| {
                        composition
                            .guarantees()
                            .iter()
                            .position(|guarantee| guarantee.reference == *reference)
                            .ok_or(DeclarationRefusal::NoDeclaration)
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?,
        clause: None,
        relation_sources: Vec::new(),
        relation_node: None,
        environment,
        slots,
        supplies,
        mismatch: interface_mismatch(composition),
        contracts: Contracts::new(),
    })
}

struct CompositionContext<'a> {
    composition: &'a CheckedComposition,
    regions: &'a Regions<'a>,
    slots: &'a [CompositionSlot],
}

impl CompositionContext<'_> {
    /// The subject identity text of the component `reference` names.
    fn peer_subject(&self, reference: &ClauseRef) -> Result<String, DeclarationRefusal> {
        let component = self
            .composition
            .components()
            .iter()
            .find(|component| component.name == reference.component)
            .ok_or(DeclarationRefusal::NoDeclaration)?;
        Ok(subject_text(&component.subject.to_string())?)
    }

    /// The item occurrence of the declared peer guarantee, when that clause
    /// has a component-guarantee slot in this composition.
    #[implements("FR-530-AC-2")]
    fn peer_occurrence(
        &self,
        reference: &ClauseRef,
    ) -> Result<Option<OccurrenceKey>, DeclarationRefusal> {
        let ordinal = self.slots.iter().find_map(|slot| {
            if slot.role != SemRole::ComponentGuarantee {
                return None;
            }
            let Some(CompositionSlotKey::ComponentGuarantee(key)) = &slot.key else {
                return None;
            };
            (key.key.claim == reference.node).then_some(key.key.ordinal)
        });
        ordinal
            .map(|ordinal| {
                Ok(OccurrenceKey::new(
                    reference.node.clone(),
                    claim_origin(u64::from(ordinal))?,
                ))
            })
            .transpose()
    }

    #[implements("FSpec-FR-491-AC-9")]
    fn guarantee_item(&self, key: &ComponentGuaranteeKey) -> Result<ItemKey, DeclarationRefusal> {
        let assumptions = assumption_slot_indices(&key.peers, self.slots)?;
        let mut item = item_key(&key.key, &assumptions)?;
        let reference = self
            .slots
            .iter()
            .find_map(|slot| match &slot.key {
                Some(CompositionSlotKey::ComponentGuarantee(candidate)) if candidate == key => {
                    slot.guarantee.as_ref()
                }
                _ => None,
            })
            .ok_or(DeclarationRefusal::NoDeclaration)?;
        item.component_package = Some(
            self.composition
                .component_packages()
                .of_component(&reference.component)
                .ok_or(DeclarationRefusal::NoDeclaration)?
                .to_owned(),
        );
        Ok(item)
    }

    fn slot(&self, slot: &CompositionSlot) -> Result<DerivedSlot, DeclarationRefusal> {
        let role = slot_role(slot.role).ok_or(DeclarationRefusal::NotAPremiseKind)?;
        let guarantee_text = slot
            .guarantee
            .as_ref()
            .map(ToString::to_string)
            .unwrap_or_default();
        let mut derived = DerivedSlot {
            role,
            key: local(role, Vec::new()),
            backing: SlotBacking::Pool,
            constraint: None,
            operation: None,
            premise_subject: None,
            peer_clause: None,
            peer_occurrence: None,
            source: Some(self.regions.region(slot.source)?),
        };
        match (slot.role, &slot.key) {
            (SemRole::ComponentGuarantee, Some(CompositionSlotKey::ComponentGuarantee(key))) => {
                derived.key = SlotKey::Item(self.guarantee_item(key)?);
                derived.backing = SlotBacking::Item;
            }
            (SemRole::Rely | SemRole::LivenessDependency, _) => {
                let (Some(guarantee), Some(on)) = (&slot.guarantee, &slot.on) else {
                    return Err(DeclarationRefusal::NotAPremiseKind);
                };
                derived.key = local(role, vec![guarantee.to_string(), on.to_string()]);
                derived.premise_subject = Some(self.peer_subject(on)?);
                derived.peer_clause = Some(on.node.clone());
                derived.peer_occurrence = self.peer_occurrence(on)?;
            }
            (SemRole::Fairness, _) => {
                let constraint = slot
                    .constraint
                    .clone()
                    .ok_or(DeclarationRefusal::NotAPremiseKind)?;
                derived.key = local(role, vec![guarantee_text, constraint_member(&constraint)?]);
                derived.constraint = Some(constraint);
            }
            (SemRole::Environment, _) => {
                let name = slot
                    .environment
                    .as_ref()
                    .map(|name| name.as_str().to_owned())
                    .unwrap_or_default();
                derived.key = local(role, vec![name.clone()]);
                derived.backing = SlotBacking::Environment { member: Some(name) };
            }
            _ => return Err(DeclarationRefusal::NotAPremiseKind),
        }
        Ok(derived)
    }
}

#[cfg(test)]
mod tests {
    use super::super::admitted_fixture::{AdmittedCompositionFixture, CompositionCase};
    use super::*;
    use serde_json::Value;

    #[ix_trace_rs::trace("FSpec-FR-491-AC-9")]
    #[test]
    fn planner_slot_subjects_encode_derived_assumption_indices() {
        let fixture = AdmittedCompositionFixture::new(CompositionCase::Acyclic);
        let composition = fixture
            .source
            .checker_record()
            .compositions()
            .iter()
            .find(|composition| composition.name() == "Sys")
            .expect("the source fixture has its composition");
        let declaration = PlannerDeclaration::from_package(&fixture.source, composition.node())
            .expect("the source composition derives its planner declaration");
        let subjects = declaration
            .slots
            .iter()
            .filter(|slot| slot.role == SlotRole::ComponentGuarantee)
            .filter_map(|slot| match &slot.key {
                SlotKey::Item(item) => item.temporal.as_ref().map(|temporal| {
                    serde_json::from_str::<Value>(&temporal.subject).expect("canonical subject")
                }),
                SlotKey::Local(_) => None,
            })
            .collect::<Vec<_>>();

        assert_eq!(
            subjects.len(),
            4,
            "all four authored component guarantees are item-backed"
        );
        let source_slots = composition.slots();
        let expected_assumptions = source_slots
            .iter()
            .filter_map(|slot| {
                let Some(CompositionSlotKey::ComponentGuarantee(key)) = slot.key.as_ref() else {
                    return None;
                };
                (slot.role == SemRole::ComponentGuarantee).then(|| {
                    let mut indices = key
                        .peers
                        .iter()
                        .map(|peer| {
                            let peer_slot = source_slots
                                .iter()
                                .find(|candidate| {
                                    candidate.role == SemRole::ComponentGuarantee
                                        && candidate.guarantee.as_ref() == Some(peer)
                                })
                                .expect("each full peer identity has a derived slot");
                            u64::try_from(peer_slot.index).expect("slot index fits u64")
                        })
                        .collect::<Vec<_>>();
                    indices.sort_unstable();
                    indices
                })
            })
            .collect::<Vec<_>>();
        let actual_assumptions = declaration
            .slots
            .iter()
            .filter_map(|slot| match &slot.key {
                SlotKey::Item(key) => Some(key.assumptions.clone()),
                SlotKey::Local(_) => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(actual_assumptions, expected_assumptions);
        assert!(actual_assumptions
            .iter()
            .any(|assumptions| !assumptions.is_empty()));
        assert!(actual_assumptions
            .iter()
            .any(|assumptions| assumptions.is_empty()));
        assert!(actual_assumptions
            .iter()
            .all(|assumptions| assumptions.windows(2).all(|pair| pair[0] < pair[1])));
    }

    #[ix_trace_rs::trace("FSpec-FR-491-AC-9")]
    #[test]
    fn assumption_slots_keep_distinct_peers_with_the_same_node_key() {
        let node = super::super::test_values::node_key(
            "shared",
            vec![filament_exact::PathSegment::Text("peer".into())],
            0,
        );
        let peer_a = ClauseRef {
            component: "A".to_owned(),
            name: "G".to_owned(),
            node: node.clone(),
        };
        let peer_b = ClauseRef {
            component: "B".to_owned(),
            name: "G".to_owned(),
            node,
        };
        let slots = [
            CompositionSlot {
                index: 5,
                role: SemRole::ComponentGuarantee,
                backing: SemBacking::Item,
                key: None,
                guarantee: Some(peer_a.clone()),
                on: None,
                constraint: None,
                environment: None,
                source: Span { start: 0, end: 0 },
            },
            CompositionSlot {
                index: 2,
                role: SemRole::ComponentGuarantee,
                backing: SemBacking::Item,
                key: None,
                guarantee: Some(peer_b.clone()),
                on: None,
                constraint: None,
                environment: None,
                source: Span { start: 0, end: 0 },
            },
        ];

        assert_eq!(
            assumption_slot_indices(&[peer_a, peer_b], &slots).expect("derived indices"),
            [2, 5],
            "full component identity distinguishes peers even when their clause node is equal"
        );
    }
}
