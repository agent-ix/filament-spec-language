// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1044: the items a `compose` declaration selects through `analyze`.
//!
//! An item naming a `compose` declaration with `kind` `composition` selects
//! the declaration's composition, under every rule. Its premise items, the
//! component guarantees, are derived from the declaration, never supplied,
//! and settle in the same request after the caller's items. A component
//! guarantee is a clause of the component's own package, so its item is
//! resolved and run over that package ([`CompositionClaim::owner`]).
//!
//! One analysis serves both routes (FR-940): the source route reads the
//! declaration's [`CompositionFacts`] from its checked composition, the
//! `package` route from the admitted composition view, and everything after
//! that (the cycle answer, the derived slot list, the routed item, the
//! premise items and the restated `premises`) is read from those facts alone.
//! Each route resolves a premise clause over the component package it holds
//! ([`CompositionFront`]).
//!
//! No registered backend advertises `composition` by default, so a routed
//! composition settles `unsupported` at negotiation. An `assume-guarantee`
//! composition is never routed: the native backend settles it after its
//! premise items (`composition_native`). A declaration whose dependency graph
//! holds a cycle settles `unsupported` before any premise is read or any
//! request is written (FSpec FR-489 "Cycles").

use fsl_semantics::check::{capability_from_wire, capability_wire};
use std::collections::{BTreeMap, HashMap};

use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_exact::{Bounds, NodeKey, StorageBudget};
use filament_semantic_value::catalog::CatalogCode;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::RequestIndex;
use fsl_package::{BarePackage, CheckedPackage, CompositionMemberValue, CompositionView};
use fsl_package_base::wire_id::WireGraph;
use fsl_replay::planner::{
    composition_premises, scope_of, AdmittedDeclarationRefusal, DerivedSlot, DocumentDigest,
    ItemKey, PackageComposition, PackageCompositionRefusal, PlannerDeclaration, ScopeAnswer,
    SlotBacking, SlotKey, SlotRole,
};
use fsl_replay::{DeclineCode, ProofRefusalCause, TerminalRecord};
use fsl_route::request::ExtentClassification;
use fsl_route::Registry;
use fsl_semantics::check::{CheckedComposition, ComponentPackages, CompositionRule};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

use super::{
    candidate_list, invalid_kind, resolve_one, unknown_option, ItemSelection, ResolvedClaim,
    ResolvedItem, SubjectSelection,
};
use super::{ItemKindSelection, TemporalSelection};
use crate::analyze::{
    AnalyzeLimits, ClaimItem, CompositionItem, DispositionDiagnostic, GraphUnavailable, ItemForm,
    ItemOptions, Payload, SubjectBinding,
};
use fsl_eval::context::EvalContext;

/// A claim item the composition selection derives or settles (FR-1044),
/// beside the ordinary [`ResolvedItem::Claim`].
pub struct CompositionClaim {
    /// The claim item and its candidates.
    pub claim: ResolvedClaim,
    /// The component package the claim is a clause of, which the item is
    /// analyzed over; `None` for a claim of the request's own package.
    pub owner: Option<ComponentOwner>,
    /// The record the item settles with before negotiation (FR-621 `S4`);
    /// `None` when negotiation settles it.
    pub settled: Option<Box<TerminalRecord>>,
    /// For a composition, each of its component-guarantee premises with the
    /// request index of its item, as assigned by `premise_items`: the items
    /// whose own settlements decide whether a provider's `proved` for the
    /// composition stands. Empty for every other claim.
    pub required: Vec<Guarantee>,
    /// For a composition, the package of each of its `components` entries by
    /// name and of the component of each guarantee clause: the graphs the ids
    /// of its component slots index (FSpec FR-322 "Scope"). Empty for every
    /// other claim.
    pub components: ComponentPackages,
    /// For an `assume-guarantee` composition, what its native settlement
    /// reads (FR-1044 "Native assume-guarantee settlement"); `None` for a
    /// routed composition and every other claim.
    pub(super) native: Option<Box<super::composition_native::NativePlan>>,
}

/// What negotiation and the writer read of the component package a premise
/// item is analyzed over, as each route reads it from the package it holds.
#[derive(Clone, Debug)]
pub struct ComponentOwner {
    /// The component package's identity: the item's `package` member and the
    /// graph its node ids index (FSpec FR-322).
    pub identity: String,
    /// The model package owning the claim within the component, which the
    /// certificate identity names (FSpec FR-412).
    pub owning_model: Option<String>,
    /// The declaration family of the claim within the component (FR-507).
    pub family: Option<DeclarationFamily>,
}

/// A component-guarantee entry of a composition's `premises` and the item
/// that settles it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Guarantee {
    /// The entry's index in the composition's `premises`.
    pub premise: u64,
    /// The request index of the item whose typed slot key (assumptions
    /// included) is the entry's.
    pub item: RequestIndex,
    /// The checked implementation guarantee associated with this temporal
    /// clause, and the item-backed slots of that guarantee in declaration
    /// order. `None` for a premise which is not an implementation guarantee.
    pub(super) implementation: Option<ImplementationGuaranteePlan>,
}

/// The child declaration and its already numbered item-backed slots.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ImplementationGuaranteePlan {
    /// The checked implementation guarantee declaration.
    pub declaration: PlannerDeclaration,
    /// The exact temporal item key which names the implementation guarantee's
    /// checked clause.
    pub root: ItemKey,
    /// Item-backed FR-488 slots as `(declaration slot, exact item key,
    /// request item)` in declaration order. Other slot kinds remain in
    /// `declaration`.
    pub slots: Vec<(usize, ItemKey, RequestIndex)>,
}

/// The facts of one `compose` declaration the composition analysis reads
/// (FSpec FR-491): the same on both routes, built from the checked
/// declaration ([`Self::of_checked`]) or from the admitted package's
/// composition view ([`Self::of_admitted`]).
pub(super) struct CompositionFacts {
    /// The declared name `S`.
    name: String,
    /// The declaration's node: the item's anchor.
    node: NodeKey,
    /// Each dependency cycle's guarantees, in edge order, as
    /// `Component::Clause`.
    cycles: Vec<Vec<String>>,
    /// The derived slot list in FSpec FR-491 order; `Err` when the
    /// declaration derives none (a cycle, or a broken invariant).
    slots: Result<Vec<SlotFacts>, ()>,
    /// The item's `assumptions` member: per `component-guarantee` entry, the
    /// `premises` indices of the peer guarantees it is checked under.
    assumptions: Vec<Vec<usize>>,
    /// The package of each `components` entry and of each named clause.
    components: ComponentPackages,
    /// The first interface mismatch the declaration gives, recomputed from
    /// checked or admitted facts for provider counterexample admission.
    pub(super) declared_mismatch: Option<fsl_replay::planner::InterfaceMismatch>,
    /// How the composition settles: routed, or natively under its planner
    /// declaration.
    settlement: Settlement,
}

/// How a selected composition settles (FR-1044).
pub(super) enum Settlement {
    /// A `protocol-refinement`, `refinement-transfer` or `interface`
    /// composition: the routed provider path.
    Routed,
    /// An acyclic `assume-guarantee` composition: the native backend, under
    /// the planner declaration of the checked declaration.
    Native(Box<PlannerDeclaration>),
    /// An `assume-guarantee` composition with no planner declaration to settle
    /// under: a cycle (answered before this is read), or a declaration this
    /// route does not derive one for, settled as a broken invariant.
    Unavailable,
}

/// One derived slot.
pub(super) struct SlotFacts {
    /// The slot's role and key, as the shared planner derives them.
    derived: DerivedSlot,
    /// The guarantee of a `component-guarantee` slot; `None` for every other
    /// role.
    guarantee: Option<GuaranteeClause>,
}

/// A guarantee clause a composition names: `component::name`.
pub(super) struct GuaranteeClause {
    /// The `components` entry's name.
    pub component: String,
    /// The clause's name in the component's package.
    pub name: String,
    /// The clause's node in the component's package.
    pub node: NodeKey,
    /// The identity of the component package that owns the clause: the
    /// package of its `components` entry; `None` when no entry names the
    /// component.
    pub owner: Option<String>,
}

impl CompositionFacts {
    /// The facts of the checked declaration `composition` of `package`.
    pub(super) fn of_checked(package: &CheckedPackage, composition: &CheckedComposition) -> Self {
        let components = composition.component_packages();
        let cycles = composition
            .cycles()
            .iter()
            .map(|cycle| cycle.guarantees.iter().map(ToString::to_string).collect())
            .collect();
        let slots = if composition.cycles().is_empty() {
            composition_premises(package, composition.node())
                .map(|premises| {
                    premises
                        .into_iter()
                        .map(|premise| SlotFacts {
                            guarantee: premise
                                .slot
                                .guarantee
                                .filter(|_| premise.derived.role == SlotRole::ComponentGuarantee)
                                .map(|clause| GuaranteeClause {
                                    owner: components
                                        .of_component(&clause.component)
                                        .map(str::to_owned),
                                    component: clause.component,
                                    name: clause.name,
                                    node: clause.node,
                                }),
                            derived: premise.derived,
                        })
                        .collect()
                })
                .map_err(|_| ())
        } else {
            Err(())
        };
        Self {
            name: composition.name().to_owned(),
            node: composition.node().clone(),
            cycles,
            slots,
            assumptions: composition.item().assumptions,
            components,
            declared_mismatch: None,
            settlement: match composition.rule() {
                CompositionRule::AssumeGuarantee => {
                    PlannerDeclaration::from_package(package, composition.node())
                        .map_or(Settlement::Unavailable, |declaration| {
                            Settlement::Native(Box::new(declaration))
                        })
                }
                _ => Settlement::Routed,
            },
        }
    }

    /// The facts of the admitted composition `view` of `root`, read with the
    /// component packages `root` retains under the invocation's cumulative
    /// native `budget` (FR-940).
    ///
    /// # Errors
    ///
    /// The original projection refusal; no missing package fact is replaced.
    #[implements("FR-1044-AC-14")]
    pub(super) fn of_admitted(
        root: &BarePackage<'_>,
        view: &CompositionView<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Box<PackageCompositionRefusal>> {
        let projected = PackageComposition::from_view(root, view, bounds, storage)?;
        let declared_mismatch = if projected.cycles().is_empty() {
            projected.interface_mismatch_bounded(bounds, storage)?
        } else {
            None
        };
        let clause_at = |at: usize| {
            projected
                .clauses()
                .get(at)
                .map(|clause| GuaranteeClause {
                    component: clause.component.to_owned(),
                    name: clause.name.name.as_ref().to_owned(),
                    node: clause.node.clone(),
                    // The owner `from_view` authenticated for the clause.
                    owner: Some(clause.owner.package().name().to_owned()),
                })
                .ok_or_else(|| Box::new(PackageCompositionRefusal::Member))
        };
        let mut cycles = Vec::with_capacity(projected.cycles().len());
        for cycle in projected.cycles() {
            let mut guarantees = Vec::with_capacity(cycle.guarantees.len());
            for at in &cycle.guarantees {
                let clause = clause_at(*at)?;
                guarantees.push(format!("{}::{}", clause.component, clause.name));
            }
            cycles.push(guarantees);
        }
        let slots = if projected.cycles().is_empty() {
            let mut slots = Vec::with_capacity(projected.slots().len());
            for slot in projected.slots() {
                let guarantee = if slot.derived.role == SlotRole::ComponentGuarantee {
                    Some(clause_at(
                        slot.guarantee.ok_or(PackageCompositionRefusal::Member)?,
                    )?)
                } else {
                    None
                };
                slots.push(SlotFacts {
                    derived: slot.derived.clone(),
                    guarantee,
                });
            }
            Ok(slots)
        } else {
            Err(())
        };
        let mut by_name = BTreeMap::new();
        for member in view.members(bounds, storage) {
            if let CompositionMemberValue::Component(component) =
                member.map_err(PackageCompositionRefusal::from)?.value()
            {
                by_name.insert(
                    component.name.as_ref().to_owned(),
                    component.package.as_ref().to_owned(),
                );
            }
        }
        let by_clause = projected
            .clauses()
            .iter()
            .filter_map(|clause| {
                let package = by_name.get(clause.component)?;
                Some((clause.node.clone(), package.clone()))
            })
            .collect();
        let node = projected.node().clone();
        let assumptions = projected.assumptions().to_vec();
        let settlement = match projected.rule() {
            CompositionRule::AssumeGuarantee if cycles.is_empty() => {
                // The declaration moves the admitted facts; a native denial or
                // an authenticated refusal refuses the request as the
                // projection's own refusal does.
                match PlannerDeclaration::from_admitted(projected, bounds, storage) {
                    Ok(declaration) => Settlement::Native(Box::new(declaration)),
                    Err(AdmittedDeclarationRefusal::Composition(refusal)) => return Err(refusal),
                    Err(_) => Settlement::Unavailable,
                }
            }
            CompositionRule::AssumeGuarantee => Settlement::Unavailable,
            _ => Settlement::Routed,
        };
        Ok(Self {
            // The row's declared name, as the source route names it.
            name: view.name().name.to_string(),
            node,
            cycles,
            slots,
            assumptions,
            components: ComponentPackages::new(by_name, by_clause),
            declared_mismatch,
            settlement,
        })
    }

    /// The identity of each component package a premise item of the
    /// composition is analyzed over, in slot order; empty when the
    /// declaration derives no slot.
    pub(super) fn guarantee_packages(&self) -> Vec<&str> {
        self.slots
            .iter()
            .flatten()
            .filter_map(|slot| slot.guarantee.as_ref())
            .filter_map(|clause| clause.owner.as_deref())
            .collect()
    }

    /// The declaration-derived peer slot indices for the slot at `at`
    /// (FSpec FR-491 "Assumption binding"); empty
    /// for a slot of another role.
    #[implements("FR-530-AC-10")]
    fn assumed_at<'a>(&'a self, slots: &[SlotFacts], at: usize) -> &'a [usize] {
        let Some(slot) = slots.get(at) else {
            return &[];
        };
        if slot.derived.role != SlotRole::ComponentGuarantee {
            return &[];
        }
        let entry = slots[..at]
            .iter()
            .filter(|slot| slot.derived.role == SlotRole::ComponentGuarantee)
            .count();
        self.assumptions.get(entry).map_or(&[], Vec::as_slice)
    }
}

/// What each route supplies to the shared composition analysis: its
/// registry and subject, and what it reads of a component package.
pub(super) trait CompositionFront {
    /// Why a premise item could not be resolved over the route's package.
    type Error;

    /// The route's execution context: the bounds and storage owner the
    /// identities a composition item builds are retained under.
    fn exec(&self) -> &EvalContext<'_>;

    /// The request's registry.
    fn registry(&self) -> &Registry;

    /// The request's default subject.
    fn subject(&self) -> &SubjectSelection;

    /// The graph of the component package `identity`, which the ids of the
    /// component's slots index (FSpec FR-322 "Scope"), or why it has none.
    fn component_graph(&self, identity: &str) -> Result<WireGraph, Unavailable>;

    /// The `temporal-satisfaction` item, at `index`, of the guarantee
    /// `clause` resolved over its component package `identity`.
    ///
    /// # Errors
    ///
    /// As the route refuses the item's package form.
    fn guarantee_item(
        &mut self,
        index: RequestIndex,
        clause: &GuaranteeClause,
        identity: &str,
    ) -> Result<GuaranteeResolution, Self::Error>;

    /// Resolve one item-backed slot of a checked component implementation
    /// guarantee, using the exact derived slot identity.
    fn implementation_slot_item(
        &mut self,
        index: RequestIndex,
        identity: &str,
        declaration: &PlannerDeclaration,
        slot: &DerivedSlot,
    ) -> Result<ResolvedItem, Self::Error> {
        let _ = identity;
        let _ = slot;
        Ok(failed(index, declaration.package()))
    }

    /// The content digest of each snapshot and universe document the
    /// request's default subject names, each once, in subject order.
    fn documents(&self) -> Vec<DocumentDigest>;
}

/// How a route resolved a component guarantee's clause over its component
/// package.
pub(super) enum GuaranteeResolution {
    /// The item settled as that package's resolution settles it.
    Settled(ResolvedItem),
    /// The clause's claim item over the component package.
    Claim {
        /// The claim item and its candidates.
        claim: Box<ResolvedClaim>,
        /// The model package owning the claim within the component.
        owning_model: Option<String>,
        /// The checked implementation guarantee's declaration, when the
        /// component clause is admitted by that declaration.
        implementation: Option<PlannerDeclaration>,
    },
}

/// What resolving one selection of a composition gives.
pub(super) struct Selected {
    /// The composition's item.
    pub item: ResolvedItem,
    /// The premise items the selection derives, in FSpec FR-491 slot order;
    /// empty when the selection settled before its slots were derived.
    pub premises: Vec<Premise>,
}

/// One premise item a selected composition derives.
pub(super) struct Premise {
    /// The slot's index in the composition's `premises`.
    slot: u64,
    /// The slot's key, which identifies the item within the request.
    key: ItemKey,
    kind: PremiseKind,
}

enum PremiseKind {
    /// A `component-guarantee` slot.
    Guarantee {
        clause: GuaranteeClause,
        /// The component package's identity.
        identity: String,
    },
    /// A slot whose component or key the declaration does not resolve: an
    /// invariant break, settled as a typed `failed` record.
    Unresolved { composition: String },
}

/// The source route's front end: the checked package and what the request
/// reads beside it.
pub(super) struct Context<'a> {
    pub package: &'a CheckedPackage,
    pub subject: &'a SubjectSelection,
    pub registry: &'a Registry,
    pub binding: &'a SubjectBinding<'a>,
    pub limits: &'a AnalyzeLimits,
    /// The route's execution context the guarantee items resolve under.
    pub exec: &'a EvalContext<'a>,
}

impl CompositionFront for Context<'_> {
    type Error = std::convert::Infallible;

    fn exec(&self) -> &EvalContext<'_> {
        self.exec
    }

    fn registry(&self) -> &Registry {
        self.registry
    }

    fn subject(&self) -> &SubjectSelection {
        self.subject
    }

    fn component_graph(&self, identity: &str) -> Result<WireGraph, Unavailable> {
        let Some(dependency) = LibraryName::new(identity)
            .ok()
            .and_then(|library| self.package.dependencies().get(&library).cloned())
        else {
            return Err(Unavailable::NotDependency);
        };
        let graph = match crate::provider::read_package(
            &dependency,
            self.binding.packages,
            self.limits.subject.emit,
            self.limits.read,
            self.exec.bounds().cancel(),
        ) {
            Ok(read) => crate::analyze::DocumentGraphs::of_bytes(
                read.emission().package().bytes(),
                super::super::reference_output::identity_limits(self.limits),
                self.exec.bounds(),
                self.exec.builder(),
            )
            .map_err(|error| match error {
                fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop) => {
                    Unavailable::Stopped(stop.into())
                }
                fsl_package_base::wire_id::BoundedWireGraphError::Graph(error) => {
                    Unavailable::Emission(GraphUnavailable::Unreadable(error.to_string()))
                }
            }),
            Err(crate::provider::NotAdmitted::Refused(refusal)) => {
                Err(Unavailable::Refused(refusal))
            }
            Err(crate::provider::NotAdmitted::Stopped(stop)) => {
                Err(Unavailable::Stopped(stop.into()))
            }
            Err(crate::provider::NotAdmitted::EmitterCancelled(cause)) => Err(
                Unavailable::Stopped(filament_exact::Stop::Cancelled { cause }.into()),
            ),
            Err(crate::provider::NotAdmitted::Other(refusal)) => Err(Unavailable::Emission(
                GraphUnavailable::of_not_admitted(refusal),
            )),
        };
        graph
    }

    fn guarantee_item(
        &mut self,
        index: RequestIndex,
        clause: &GuaranteeClause,
        identity: &str,
    ) -> Result<GuaranteeResolution, Self::Error> {
        let Some(component) = LibraryName::new(identity)
            .ok()
            .and_then(|library| self.package.dependencies().get(&library).cloned())
        else {
            return Ok(GuaranteeResolution::Settled(failed(index, &clause.name)));
        };
        let implementation = component
            .checker_record()
            .implementation_guarantees()
            .iter()
            .find(|guarantee| guarantee.clause().node == clause.node)
            .and_then(|guarantee| {
                PlannerDeclaration::from_package(&component, guarantee.node()).ok()
            });
        let resolved = resolve_one(
            &component,
            self.subject,
            index,
            &guarantee_selection(clause),
            self.registry,
            self.binding,
            self.exec,
        );
        let ResolvedItem::Claim(claim) = resolved else {
            return Ok(GuaranteeResolution::Settled(resolved));
        };
        let owning_model = component
            .checker_record()
            .owning_model(claim.item.claim.node())
            .map(str::to_owned);
        Ok(GuaranteeResolution::Claim {
            claim,
            owning_model,
            implementation,
        })
    }

    fn implementation_slot_item(
        &mut self,
        index: RequestIndex,
        identity: &str,
        declaration: &PlannerDeclaration,
        slot: &DerivedSlot,
    ) -> Result<ResolvedItem, Self::Error> {
        let Some(component) = LibraryName::new(identity)
            .ok()
            .and_then(|library| self.package.dependencies().get(&library).cloned())
        else {
            return Ok(failed(index, declaration.package()));
        };
        let SlotKey::Item(key) = &slot.key else {
            return Ok(failed(index, declaration.package()));
        };
        if slot.backing != SlotBacking::Item
            || key
                .component_package
                .as_deref()
                .is_some_and(|package| package != declaration.package())
            || declaration.package() != identity
        {
            return Ok(failed(index, declaration.package()));
        }
        let Some(name) = super::declarations(&component)
            .into_iter()
            .find_map(|(name, node)| (node == *key.claim.node()).then_some(name))
        else {
            return Ok(failed(index, declaration.package()));
        };
        let wire = match key.to_wire() {
            Ok(wire) => wire,
            Err(_) => return Ok(failed(index, &name)),
        };
        let temporal = key.temporal.as_ref().and_then(|temporal| {
            let subject = serde_json::from_str(&temporal.subject).ok()?;
            let item_kind = match temporal.item_kind {
                fsl_replay::planner::TemporalItemKind::Formula => ItemKindSelection::Formula,
                fsl_replay::planner::TemporalItemKind::DeadlockFreedom => {
                    ItemKindSelection::DeadlockFreedom
                }
                fsl_replay::planner::TemporalItemKind::TimeLockFreedom => {
                    ItemKindSelection::TimeLockFreedom
                }
                fsl_replay::planner::TemporalItemKind::RaceFreedom => {
                    ItemKindSelection::RaceFreedom
                }
                fsl_replay::planner::TemporalItemKind::Refinement => ItemKindSelection::Refinement,
            };
            Some(TemporalSelection {
                item_kind: Some(item_kind),
                subject: Some(subject),
                stutter_closure: temporal.stutter_closure.then_some(true),
                ..TemporalSelection::default()
            })
        });
        if key.temporal.is_some() && temporal.is_none() {
            return Ok(failed(index, &name));
        }
        let selection = ItemSelection {
            claim: Some(name.clone()),
            kind: Some(key.kind.as_str().to_owned()),
            temporal,
            correspondence: wire.get("correspondence").cloned(),
            ..ItemSelection::default()
        };
        let resolved = super::resolve_item::resolve_one_at_occurrence(
            &component,
            self.subject,
            index,
            &selection,
            self.registry,
            self.binding,
            Some(key.claim.clone()),
            self.exec,
        );
        match resolved {
            ResolvedItem::Claim(claim) if claim.item.claim == key.claim => {
                Ok(ResolvedItem::Claim(claim))
            }
            _ => Ok(failed(index, &name)),
        }
    }

    #[implements("FR-1044-AC-18", "FSpec-FR-176-AC-10")]
    fn documents(&self) -> Vec<DocumentDigest> {
        subject_documents(self.binding)
    }
}

/// The content digest of each snapshot and universe document `binding`'s
/// default subject names, each once, in subject order.
#[implements("FR-1044-AC-18", "FSpec-FR-176-AC-10")]
pub(super) fn subject_documents(binding: &SubjectBinding<'_>) -> Vec<DocumentDigest> {
    let mut documents: Vec<DocumentDigest> = Vec::new();
    for reference in binding.initial.iter().chain(&binding.universe_selectors) {
        let wire = json!({"authority": reference.authority, "identity": reference.identity});
        if documents.iter().any(|entry| entry.reference == wire) {
            continue;
        }
        if let Some(bytes) = binding.snapshots.get(reference) {
            documents.push(DocumentDigest {
                reference: wire,
                digest: fsl_replay::planner::content_digest(bytes),
            });
        }
    }
    documents
}

/// The selection a premise item of the guarantee `clause` is resolved from.
pub(super) fn guarantee_selection(clause: &GuaranteeClause) -> ItemSelection {
    ItemSelection {
        claim: Some(clause.name.clone()),
        kind: Some(capability_wire(Capability::TemporalSatisfaction).to_owned()),
        ..ItemSelection::default()
    }
}

#[implements("FR-1044-AC-1")]
fn composition_named<'p>(
    package: &'p CheckedPackage,
    name: &str,
) -> Option<&'p CheckedComposition> {
    package
        .checker_record()
        .compositions()
        .iter()
        .find(|composition| composition.name() == name)
}

/// The composition of `package` declared at `node`.
pub(super) fn composition_at<'p>(
    package: &'p CheckedPackage,
    node: &filament_exact::NodeKey,
) -> Option<&'p CheckedComposition> {
    package
        .checker_record()
        .compositions()
        .iter()
        .find(|composition| composition.node() == node)
}

pub(super) fn failed(index: RequestIndex, name: &str) -> ResolvedItem {
    ResolvedItem::Settled {
        claim_name: Some(name.to_owned()),
        scoped: true,
        record: Box::new(TerminalRecord::disposition_failed(
            index,
            filament_semantic_value::catalog::InternalFault::new(
                "composition-selection",
                "slots-are-derived",
            )
            .catalog_code(),
        )),
    }
}

/// The record of a composition whose dependency graph holds a cycle (FSpec
/// FR-489 "Cycles"): `unsupported`, naming the kind `composition`, the form
/// `fixed-point` and every cycle's guarantees in edge order.
fn cyclic(index: RequestIndex, facts: &CompositionFacts) -> TerminalRecord {
    let mut detail = Map::new();
    detail.insert(
        "kind".to_owned(),
        json!(capability_wire(Capability::Composition)),
    );
    detail.insert("form".to_owned(), json!("fixed-point"));
    detail.insert("cycles".to_owned(), json!(facts.cycles));
    TerminalRecord::disposition_unsupported(
        index,
        fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
        detail,
    )
}

/// Resolve `selection` when it names a checked `compose` declaration of
/// `ctx.package`; `None` for any other name.
pub(super) fn resolve(
    ctx: &Context<'_>,
    index: RequestIndex,
    selection: &ItemSelection,
) -> Option<Selected> {
    let name = selection.claim.as_deref()?;
    let composition = composition_named(ctx.package, name)?;
    Some(select(
        ctx,
        &CompositionFacts::of_checked(ctx.package, composition),
        index,
        selection,
    ))
}

/// Resolve `selection` of the composition `facts` describe, on either route.
/// A composition settled here has an activation scope, so it carries FR-622's
/// `axes` though no request echo is written for it.
#[implements("FR-622-AC-5", "FSpec-FR-521-AC-2")]
pub(super) fn select<F: CompositionFront>(
    front: &F,
    facts: &CompositionFacts,
    index: RequestIndex,
    selection: &ItemSelection,
) -> Selected {
    let name = facts.name.as_str();
    let settled = |item: ResolvedItem| Selected {
        item,
        premises: Vec::new(),
    };
    let Some(label) = selection.kind.as_deref() else {
        return settled(invalid_kind(index, Some(name), "absent-kind"));
    };
    let kind = match capability_from_wire(label) {
        Ok(kind) => kind,
        Err(_) => return settled(invalid_kind(index, Some(name), "unknown-kind")),
    };
    if kind != Capability::Composition {
        // FR-507: only a composition applies to its own claim, whose
        // declaration family is `protocol` (FSpec FR-290's node table).
        let diagnostic = DispositionDiagnostic {
            code: CatalogCode::new("invalid_capability", "inapplicable-kind"),
            payload: Payload::Inapplicable {
                request_index: index,
                capability: kind,
                family: Some(DeclarationFamily::Protocol),
            },
        };
        return settled(ResolvedItem::Settled {
            claim_name: Some(name.to_owned()),
            scoped: false,
            record: Box::new(TerminalRecord::disposition_invalid_request(
                index,
                diagnostic.code,
                diagnostic.payload.detail(),
            )),
        });
    }
    if !facts.cycles.is_empty() {
        return settled(ResolvedItem::Settled {
            claim_name: Some(name.to_owned()),
            scoped: true,
            record: Box::new(cyclic(index, facts)),
        });
    }
    let Ok(slots) = facts.slots.as_ref() else {
        return settled(failed(index, name));
    };
    let Ok(listed) = list(slots) else {
        return settled(failed(index, name));
    };
    if let Some(caller) = selection.premises.as_ref() {
        let restated = match restate(front, facts, slots, index, caller) {
            Ok(restated) => restated,
            Err(refused) => return settled(*refused),
        };
        if restated != Value::Array(listed.clone()) {
            let mut detail = Map::new();
            detail.insert("member".to_owned(), json!("premises"));
            detail.insert(
                "pointer".to_owned(),
                json!(format!("/items/{}/premises", index.get())),
            );
            return settled(ResolvedItem::Settled {
                claim_name: Some(name.to_owned()),
                scoped: true,
                record: Box::new(TerminalRecord::disposition_invalid_request(
                    index,
                    CatalogCode::new("invalid_runtime_input", "invalid-value"),
                    detail,
                )),
            });
        }
    }
    let declaration = match &facts.settlement {
        Settlement::Routed => {
            let item = routed(front, index, selection, facts, listed);
            return Selected {
                item,
                premises: premises_of(facts, slots),
            };
        }
        Settlement::Unavailable => return settled(failed(index, name)),
        Settlement::Native(declaration) => declaration,
    };
    // No premise item has run yet, so no request item names extent bounds:
    // the planner compares them when it settles the premise records.
    if let Some(answer) = scope_of(declaration, &|_| None) {
        return settled(ResolvedItem::Settled {
            claim_name: Some(name.to_owned()),
            scoped: true,
            record: Box::new(out_of_scope(index, &clause_names(slots), answer)),
        });
    }
    let mut item = routed(front, index, selection, facts, listed);
    if let ResolvedItem::Composition(claim) = &mut item {
        // The native backend is no negotiation candidate, and the item is
        // never negotiated or sent to a provider.
        claim.claim.item.candidates.clear();
        claim.native = Some(Box::new(super::composition_native::NativePlan::new(
            (**declaration).clone(),
            front.documents(),
            clause_names(slots),
        )));
    }
    Selected {
        item,
        premises: premises_of(facts, slots),
    }
}

/// The record of an `assume-guarantee` composition outside rule AG-1
/// (FSpec FR-176 "Scope"): `unsupported` by disposition, naming the kind
/// `composition`, the form `assume-guarantee`, the deciding slot and reason,
/// and the guarantee (`item-kind`) or edge (`subject`, `extent`) it is about
/// as `Component::Clause`.
#[implements("FR-1044-AC-17", "FSpec-FR-176-AC-9")]
pub(super) fn out_of_scope(
    index: RequestIndex,
    names: &[Option<String>],
    answer: ScopeAnswer,
) -> TerminalRecord {
    let named = |at: usize| names.get(at).cloned().flatten();
    let mut detail = Map::new();
    detail.insert(
        "kind".to_owned(),
        json!(capability_wire(Capability::Composition)),
    );
    detail.insert("form".to_owned(), json!("assume-guarantee"));
    detail.insert("slot".to_owned(), json!(answer.slot));
    detail.insert("reason".to_owned(), json!(answer.reason.as_str()));
    match answer.peer {
        None => {
            detail.insert("guarantee".to_owned(), json!(named(answer.guarantee)));
        }
        Some(peer) => {
            detail.insert(
                "edge".to_owned(),
                json!([named(answer.guarantee), named(peer)]),
            );
        }
    }
    TerminalRecord::disposition_unsupported(
        index,
        fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
        detail,
    )
}

/// Each slot's guarantee as `Component::Clause`; `None` for a slot of
/// another role.
fn clause_names(slots: &[SlotFacts]) -> Vec<Option<String>> {
    slots
        .iter()
        .map(|slot| {
            slot.guarantee
                .as_ref()
                .map(|clause| format!("{}::{}", clause.component, clause.name))
        })
        .collect()
}

/// The derived slot list a request's `premises` member spells, as
/// `{role, key}`.
fn list(slots: &[SlotFacts]) -> Result<Vec<Value>, fsl_replay::planner::KeyWireError> {
    slots
        .iter()
        .map(|slot| {
            Ok(json!({
                "role": slot.derived.role.as_str(),
                "key": slot.derived.key.to_wire()?,
            }))
        })
        .collect()
}

/// The routed composition item (FSpec FR-331 `composition`).
#[implements("FR-1044-AC-10", "FR-1044-AC-11")]
fn routed<F: CompositionFront>(
    front: &F,
    index: RequestIndex,
    selection: &ItemSelection,
    facts: &CompositionFacts,
    listed: Vec<Value>,
) -> ResolvedItem {
    let name = facts.name.as_str();
    let named = selection
        .backend
        .as_deref()
        .map(fsl_foundation::BackendId::new);
    let backend_options = selection.options.clone().unwrap_or_default();
    if let Some(refused) = unknown_option(
        index,
        Some(name),
        front.registry(),
        named.as_ref(),
        &backend_options,
        selection.prove_pointer_index,
    ) {
        return refused;
    }
    let unrouted = ItemSelection {
        premises: None,
        ..selection.clone()
    }
    .unrouted_routing_options(false, false);
    claim_item(
        front,
        index,
        (name, &facts.node),
        named,
        (backend_options, selection.required.unwrap_or(true)),
        CompositionItem {
            premises: listed,
            assumptions: facts.assumptions.clone(),
            components: facts.components.clone(),
        },
        unrouted,
    )
}

/// A composition item anchored at `node`.
#[implements("FR-1044-AC-1")]
fn claim_item<F: CompositionFront>(
    front: &F,
    index: RequestIndex,
    (name, node): (&str, &filament_exact::NodeKey),
    named: Option<fsl_foundation::BackendId>,
    (backend_options, required): (BTreeMap<String, String>, bool),
    form: CompositionItem,
    unrouted: bool,
) -> ResolvedItem {
    let claim = match super::occurrence_key(node.clone(), "claim", 0, front.exec()) {
        Ok(claim) => claim,
        Err(stop) => return ResolvedItem::SelectionStopped(stop.into(), None),
    };
    let candidates = front
        .registry()
        .candidates(Capability::Composition, named.as_ref());
    let components = form.components.clone();
    let item = ClaimItem {
        request_index: index,
        claim,
        kind: Capability::Composition,
        extent: ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        backend: named,
        candidates: candidate_list(&candidates),
        options: ItemOptions {
            required,
            max_cases: None,
            max_check_work: None,
            max_states: None,
            max_transitions: None,
            trace: None,
            traces: None,
            recording: None,
            assessed_root: None,
            assessed_root_draft: None,
            execution_instance: None,
            workflow_bindings: None,
            population: None,
            assessment: None,
            backend_options,
            protocol_analysis: None,
            prove_authored_options: None,
            prove_pointer_index: None,
        },
        form: Some(ItemForm::Composition(form)),
    };
    ResolvedItem::Composition(Box::new(CompositionClaim {
        claim: ResolvedClaim {
            item,
            claim_name: name.to_owned(),
            candidates,
            subject: front.subject().clone(),
            unrouted,
        },
        owner: None,
        settled: None,
        required: Vec::new(),
        components,
        native: None,
    }))
}

/// The premise items of the composition `facts` describe, in FSpec FR-491
/// order: each `component-guarantee` slot.
fn premises_of(facts: &CompositionFacts, slots: &[SlotFacts]) -> Vec<Premise> {
    slots
        .iter()
        .enumerate()
        .filter_map(|(at, slot)| premise_of(facts, at, slot))
        .collect()
}

/// The premise item the slot at `at` derives, `None` for a slot no item
/// backs.
fn premise_of(facts: &CompositionFacts, at: usize, slot: &SlotFacts) -> Option<Premise> {
    let SlotKey::Item(key) = &slot.derived.key else {
        return None;
    };
    if slot.derived.role != SlotRole::ComponentGuarantee {
        return None;
    }
    let kind = slot
        .guarantee
        .as_ref()
        .and_then(|clause| {
            let identity = clause.owner.as_deref()?;
            LibraryName::new(identity).ok()?;
            Some(PremiseKind::Guarantee {
                clause: GuaranteeClause {
                    component: clause.component.clone(),
                    name: clause.name.clone(),
                    node: clause.node.clone(),
                    owner: clause.owner.clone(),
                },
                identity: identity.to_owned(),
            })
        })
        .unwrap_or_else(|| PremiseKind::Unresolved {
            composition: facts.name.clone(),
        });
    Some(Premise {
        slot: u64::try_from(at).ok()?,
        key: key.clone(),
        kind,
    })
}

/// The premise items of `groups`, one group per selected composition at the
/// request index it is paired with, each written once however many
/// selections derive it and numbered after `resolved`. Every premise item
/// runs under the empty assumption set (FR-1044 "Outputs"), so two slots
/// whose keys differ only in `assumptions` share one item. A composition's
/// item in `resolved` records the request index of the item each of its
/// component guarantees is filled by.
///
/// # Errors
///
/// As `front` refuses a premise item's package form.
#[implements("FR-1044-AC-8")]
pub(super) fn premise_items<F: CompositionFront>(
    front: &mut F,
    groups: Vec<(RequestIndex, Vec<Premise>)>,
    resolved: &mut [ResolvedItem],
    first: usize,
) -> Result<Vec<ResolvedItem>, F::Error> {
    let mut written: HashMap<ItemKey, RequestIndex> = HashMap::new();
    let mut implementation_by_item: HashMap<RequestIndex, Option<ImplementationGuaranteePlan>> =
        HashMap::new();
    let mut items = Vec::new();
    for (composition, premises) in groups {
        let mut required = Vec::new();
        for premise in premises {
            let slot = premise.slot;
            let mut run = premise.key.clone();
            run.assumptions.clear();
            let index = match written.get(&run) {
                Some(index) => *index,
                None => {
                    let index = RequestIndex::new(first + items.len());
                    let root_key = run.clone();
                    written.insert(run.clone(), index);
                    let (item, implementation) = premise_item(front, index, premise)?;
                    items.push(item);
                    let implementation = if let Some((identity, declaration)) = implementation {
                        let mut child_slots = Vec::new();
                        for (slot_index, child_slot) in declaration.slots().iter().enumerate() {
                            if child_slot.backing != SlotBacking::Item {
                                continue;
                            }
                            let SlotKey::Item(child_key) = &child_slot.key else {
                                continue;
                            };
                            let mut child_run = child_key.clone();
                            child_run.assumptions.clear();
                            let child_index = match written.get(&child_run) {
                                Some(child_index) => *child_index,
                                None => {
                                    let child_index = RequestIndex::new(first + items.len());
                                    let child_item = front.implementation_slot_item(
                                        child_index,
                                        &identity,
                                        &declaration,
                                        child_slot,
                                    )?;
                                    written.insert(child_run, child_index);
                                    items.push(child_item);
                                    child_index
                                }
                            };
                            child_slots.push((slot_index, child_key.clone(), child_index));
                        }
                        Some(ImplementationGuaranteePlan {
                            declaration,
                            root: root_key,
                            slots: child_slots,
                        })
                    } else {
                        None
                    };
                    implementation_by_item.insert(index, implementation);
                    index
                }
            };
            required.push(Guarantee {
                premise: slot,
                item: index,
                implementation: implementation_by_item.get(&index).cloned().flatten(),
            });
        }
        if let Some(ResolvedItem::Composition(claim)) = resolved.get_mut(composition.get()) {
            claim.required = required;
        }
    }
    Ok(items)
}

#[implements("FR-1044-AC-4", "FR-1044-AC-5")]
fn premise_item<F: CompositionFront>(
    front: &mut F,
    index: RequestIndex,
    premise: Premise,
) -> Result<(ResolvedItem, Option<(String, PlannerDeclaration)>), F::Error> {
    match premise.kind {
        PremiseKind::Unresolved { composition } => Ok((failed(index, &composition), None)),
        PremiseKind::Guarantee { clause, identity } => {
            let (claim, owning_model, implementation) =
                match front.guarantee_item(index, &clause, &identity)? {
                    GuaranteeResolution::Settled(settled) => return Ok((settled, None)),
                    GuaranteeResolution::Claim {
                        claim,
                        owning_model,
                        implementation,
                    } => (claim, owning_model, implementation),
                };
            Ok((
                ResolvedItem::Composition(Box::new(CompositionClaim {
                    claim: *claim,
                    owner: Some(ComponentOwner {
                        identity: identity.clone(),
                        owning_model,
                        // FSpec FR-491: a component guarantee is a temporal
                        // clause (the checker admits no other guarantee), so its
                        // family is `temporal-trace` on either route.
                        family: Some(DeclarationFamily::TemporalTrace),
                    }),
                    settled: None,
                    required: Vec::new(),
                    components: ComponentPackages::default(),
                    native: None,
                })),
                implementation.map(|declaration| (identity, declaration)),
            ))
        }
    }
}

/// Why a component package has no graph to resolve a key against.
pub(super) enum Unavailable {
    /// The strict reader refused the package the run emitted for it.
    Refused(fsl_package::PackageAdmissionRefusal),
    /// A bound or the caller's cancel stopped the strict read or the read of
    /// the graph.
    Stopped(fsl_eval::simulation::ExpansionFailure),
    /// The package emitted no complete admitted bytes, or they hold no
    /// readable graph.
    Emission(GraphUnavailable),
    /// The component's package is no dependency of the request's package, so
    /// there is none to emit.
    NotDependency,
}

/// A code FSpec FR-272-AC-22 gives no cause: the cause is the empty string,
/// which writes no `cause` member.
fn without_cause(code: &'static str) -> CatalogCode {
    CatalogCode::new(code, "")
}

/// The settled item that reports the typed cause of an unavailable component
/// graph: the emit limit is the limit cause, every other failure its own
/// (FSL FR-621-AC-17).
fn unavailable(index: RequestIndex, name: &str, failure: &Unavailable) -> Box<ResolvedItem> {
    let record = match failure {
        Unavailable::Refused(refusal) => TerminalRecord::disposition_declined(
            index,
            if refusal.code == Code::ResourceExhausted {
                ProofRefusalCause::IncompleteInput
            } else {
                ProofRefusalCause::InvalidInput
            },
            DeclineCode::Fsl(refusal.code),
            // FSpec FR-272-AC-22: only the reader-vocabulary codes carry no
            // cause, and `Code` names none of them, so a reader refusal keeps
            // its catalog cause.
            CatalogCode::new(refusal.code.as_str(), refusal.catalog_cause()),
        ),
        Unavailable::Stopped(stop) => {
            return Box::new(ResolvedItem::SelectionStopped(stop.clone(), None));
        }
        Unavailable::Emission(GraphUnavailable::EmitRefused(refusal)) => {
            TerminalRecord::disposition_declined(
                index,
                if refusal.code() == Code::StageLimitExceeded {
                    ProofRefusalCause::IncompleteInput
                } else {
                    ProofRefusalCause::InvalidInput
                },
                DeclineCode::Fsl(refusal.code()),
                refusal.cause().map_or_else(
                    || without_cause(refusal.code().as_str()),
                    |cause| CatalogCode::new(refusal.code().as_str(), cause),
                ),
            )
        }
        Unavailable::Emission(GraphUnavailable::NotEmitted) => {
            TerminalRecord::disposition_declined(
                index,
                ProofRefusalCause::InvalidInput,
                DeclineCode::Fsl(Code::InvalidPackage),
                CatalogCode::new("invalid_package", "invalid-value"),
            )
        }
        Unavailable::NotDependency => TerminalRecord::disposition_declined(
            index,
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(Code::MissingImport),
            CatalogCode::new("missing_import", "missing-selection"),
        ),
        Unavailable::Emission(GraphUnavailable::Unreadable(_)) => {
            TerminalRecord::disposition_declined(
                index,
                ProofRefusalCause::InvalidInput,
                DeclineCode::Fsl(Code::InvalidPackage),
                CatalogCode::new("invalid_package", "invalid-value"),
            )
        }
    };
    Box::new(ResolvedItem::Settled {
        claim_name: Some(name.to_owned()),
        scoped: true,
        record: Box::new(record),
    })
}

/// The caller's `premises` with the node ids of each `component-guarantee`
/// key that holds index segments resolved to their structural form against
/// the graph of the slot's component package (FSpec FR-322 "Scope"), so that
/// the list a result wrote can be restated as written. The key's `assumptions`
/// stays the peer slot vector derived from the owning declaration.
///
/// # Errors
///
/// The settled item that refuses the key: `invalid_runtime_input`
/// `invalid-value` at the key for a key of another package or of a guarantee
/// naming no component (every `component-guarantee` key, with or without an
/// index segment), `malformed_wire`, with no cause, at the `node` member of an
/// index segment the component graph does not hold; or the typed cause of a
/// component package that has no graph.
#[implements("FR-1044-AC-15")]
fn restate<F: CompositionFront>(
    front: &F,
    facts: &CompositionFacts,
    slots: &[SlotFacts],
    index: RequestIndex,
    caller: &Value,
) -> Result<Value, Box<ResolvedItem>> {
    use fsl_package_base::wire_id::{
        check_component_key_package, component_key_out_of_range_pointer,
        component_key_structural_bounded, key_holds_index_segment,
    };
    let Value::Array(entries) = caller else {
        return Ok(caller.clone());
    };
    let packages = &facts.components;
    let refuse = |code: CatalogCode, pointer: String| {
        let mut detail = Map::new();
        detail.insert("member".to_owned(), json!("premises"));
        detail.insert("pointer".to_owned(), json!(pointer));
        Box::new(ResolvedItem::Settled {
            claim_name: Some(facts.name.clone()),
            scoped: true,
            record: Box::new(TerminalRecord::disposition_invalid_request(
                index, code, detail,
            )),
        })
    };
    let mut restated = entries.clone();
    let mut graphs: BTreeMap<String, Result<WireGraph, Unavailable>> = BTreeMap::new();
    for (at, entry) in restated.iter_mut().enumerate() {
        let key_pointer = format!("/items/{}/premises/{at}/key", index.get());
        let invalid = || {
            refuse(
                CatalogCode::new("invalid_runtime_input", "invalid-value"),
                key_pointer.clone(),
            )
        };
        if entry.get("role").and_then(Value::as_str) != Some(SlotRole::ComponentGuarantee.as_str())
        {
            continue;
        }
        let Some(key) = entry.get_mut("key") else {
            continue;
        };
        let package = slots
            .get(at)
            .and_then(|slot| slot.guarantee.as_ref())
            .and_then(|clause| packages.of_component(&clause.component));
        check_component_key_package(package, key).map_err(|_| invalid())?;
        let Some(package) = package else {
            return Err(invalid());
        };
        if !key_holds_index_segment(key) {
            continue;
        }
        let assumed = facts.assumed_at(slots, at);
        if !graphs.contains_key(package) {
            graphs.insert(package.to_owned(), front.component_graph(package));
        }
        let graph_of = |package: &str| match graphs.get(package) {
            Some(Ok(graph)) => Ok(Some(graph)),
            Some(Err(failure)) => Err(unavailable(index, &facts.name, failure)),
            None => Ok(None),
        };
        let Some(graph) = graph_of(package)? else {
            return Err(invalid());
        };
        let expected: Vec<Value> = assumed.iter().map(|slot| (*slot).into()).collect();
        if key.pointer("/assumptions") != Some(&Value::Array(expected)) {
            return Err(invalid());
        }
        *key = component_key_structural_bounded(
            graph,
            Some(package),
            key,
            assumed,
            front.exec().bounds(),
            front.exec().builder(),
        )
        .map_err(|error| match error {
            fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop) => {
                unavailable(index, &facts.name, &Unavailable::Stopped(stop.into()))
            }
            _ => match component_key_out_of_range_pointer(graph, key) {
                // FSpec FR-272: `malformed_wire` carries no cause.
                Some(pointer) => refuse(
                    without_cause("malformed_wire"),
                    format!("{key_pointer}{pointer}"),
                ),
                None => invalid(),
            },
        })?;
    }
    Ok(Value::Array(restated))
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_package::{EmitRefusal, PackageAdmissionRefusal};
    use ix_trace_rs::trace;

    /// The code and cause the item settled with.
    fn settled(failure: &Unavailable) -> (&'static str, &'static str) {
        let item = unavailable(RequestIndex::new(0), "Sys", failure);
        let ResolvedItem::Settled { record, .. } = *item else {
            panic!("an unavailable graph settles the item");
        };
        let code = record.diagnostic().expect("a typed diagnostic");
        (code.code(), code.cause())
    }

    fn reader_refusal(
        code: Code,
        cause: Option<filament_contract_model::CheckedPackageRefusalCause>,
    ) -> PackageAdmissionRefusal {
        PackageAdmissionRefusal {
            limit: None,
            code,
            cause,
            pointer: None,
            identity: None,
            reader_failure: None,
        }
    }

    /// FR-1044-AC-15, no-graph clause: a component package whose emission
    /// reaches the emit limit settles with the emitter's own
    /// `stage_limit_exceeded` and the limit kind's cause; no other cause is
    /// written (FSpec FR-272's `insufficient-next-charge` has a payload the
    /// record does not carry).
    #[trace("TC-3155", "FR-1044-AC-15")]
    #[test]
    fn a_component_package_over_the_emit_limit_settles_with_the_emitters_limit_cause() {
        let limit = fsl_foundation::diagnostic::LimitExceeded::new(
            fsl_foundation::Setting::EmitOutputBytes,
            1,
            2,
        );
        let kind_cause = limit.kind().catalog_cause();
        let refusal = EmitRefusal::OutputLimit(limit);
        let failure = Unavailable::Emission(GraphUnavailable::of_not_admitted(Some(Box::new(
            refusal.clone(),
        ))));
        let (code, cause) = settled(&failure);
        assert_eq!(code, "stage_limit_exceeded");
        assert_eq!(cause, kind_cause);
        assert_eq!(refusal.cause(), Some(kind_cause));
        assert_ne!(cause, "insufficient-next-charge");
    }

    /// FR-1044-AC-15: an emission that ended with no refusal of its own is no
    /// limit stop and writes no cause.
    #[trace("TC-3155", "FR-1044-AC-15")]
    #[test]
    fn an_emission_without_a_refusal_is_no_limit_stop() {
        let (code, cause) = settled(&Unavailable::Emission(GraphUnavailable::of_not_admitted(
            None,
        )));
        assert_eq!(code, "invalid_package");
        assert_eq!(cause, "invalid-value");
    }

    /// FR-1044-AC-15: an `invalid_package` reader refusal without a cause keeps
    /// `invalid-value`; a reader cause is written as read.
    #[trace("TC-3155", "FR-1044-AC-15")]
    #[test]
    fn a_reader_refusal_without_a_cause_keeps_its_catalog_cause() {
        let none = reader_refusal(Code::InvalidPackage, None);
        assert_eq!(
            settled(&Unavailable::Refused(none)),
            ("invalid_package", "invalid-value")
        );
        let named = reader_refusal(
            Code::InvalidPackage,
            Some(filament_contract_model::CheckedPackageRefusalCause::AmbiguousName),
        );
        assert_eq!(
            settled(&Unavailable::Refused(named)),
            ("invalid_package", "ambiguous-name")
        );
    }

    /// FR-1044-AC-15: a component package that is no dependency of the
    /// request's package is the catalog's `missing_import`/`missing-selection`.
    #[trace("TC-3155", "FR-1044-AC-15")]
    #[test]
    fn a_component_package_that_is_no_dependency_settles_missing_import() {
        assert_eq!(
            settled(&Unavailable::NotDependency),
            ("missing_import", "missing-selection")
        );
    }
}
