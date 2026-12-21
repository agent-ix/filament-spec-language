// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-529 and FR-530 "Authoring and compile": the request items an
//! implementation-guarantee declaration and a component-composition
//! declaration derive (FSpec FR-490 "Derived items", FR-491 "Derived item
//! and slots").
//!
//! [`RequestWriter::declaration_items`] writes one item for every
//! item-backed premise slot of a checked package, in the declarations' order
//! and, within one declaration, in derived slot order:
//!
//! - an `operation-contract` item carries FSpec FR-331's `correspondence`
//!   member ([`RequestItem::correspondence`]);
//! - the model-claim `temporal-satisfaction` item of a liveness clause
//!   carries `stutter_closure` ([`RequestItem::stutter_closure`]);
//! - a `composition` item carries `premises`, its premise slots in order
//!   ([`RequestItem::premises`]), and `assumptions`, the peer
//!   component-guarantee indices each component guarantee assumes
//!   ([`RequestItem::assumptions`]).
//!
//! A declaration whose item is refused (FSpec FR-490-AC-6) or that holds a
//! dependency cycle (FSpec FR-489 "Cycles") writes no item. Routing is unchanged: an item is
//! negotiated by its [`kind`](RequestItem::kind) as every other item is, so a
//! `composition` item with no composition-capable backend registered has an
//! empty candidate set (FSpec FR-348-AC-4).

use filament_checked::model::capability::Capability;
use filament_exact::{Bounds, NodeKey, Origin, Role, Stop, StorageBudget};
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    CheckedComposition, CheckedImplementationGuarantee, ComponentGuaranteeKey, CompositionRule,
    CompositionSlot, CompositionSlotKey, Correspondence, ExtentClass, SlotBacking, SlotKey,
    SlotRole,
};

use crate::request::{ItemKind, RequestItem, RequestWriter};

/// One entry of a `composition` item's `premises` member (FSpec FR-331
/// "Items"): a premise slot, spelled as FSpec FR-492's `slots`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ItemPremise {
    /// A `component-guarantee` slot, by its slot key.
    ComponentGuarantee(ComponentGuaranteeKey),
    /// Any other premise slot (`rely`, `liveness-dependency`, `fairness` or
    /// `environment`): not item-backed, so its key is its role and the
    /// members that produced it.
    Slot(Box<CompositionSlot>),
}

impl ItemPremise {
    /// The premise slot's role.
    pub fn role(&self) -> SlotRole {
        match self {
            Self::ComponentGuarantee(_) => SlotRole::ComponentGuarantee,
            Self::Slot(slot) => slot.role,
        }
    }

    fn of(slot: &CompositionSlot) -> Self {
        match &slot.key {
            Some(CompositionSlotKey::ComponentGuarantee(key)) => {
                Self::ComponentGuarantee(key.clone())
            }
            None => Self::Slot(Box::new(slot.clone())),
        }
    }
}

/// A request item written for a declaration (FR-529, FR-530).
#[derive(Debug, Eq, PartialEq)]
pub struct DeclaredItem {
    /// The declaration's node.
    pub declaration: NodeKey,
    /// The declaration's derived slot the item answers; `None` for the
    /// `composition` item of a rule other than `assume-guarantee`, which is
    /// the declaration's own item.
    pub slot: Option<usize>,
    /// The request item.
    pub item: RequestItem,
}

/// The members of a declared item beside the claim's.
pub(crate) struct Declared {
    pub(crate) occurrence: OccurrenceKey,
    pub(crate) kind: Capability,
    pub(crate) extent: ExtentClass,
    pub(crate) item_kind: Option<ItemKind>,
    pub(crate) property_form: Option<PropertyForm>,
    pub(crate) correspondence: Option<Correspondence>,
    pub(crate) stutter_closure: bool,
    pub(crate) premises: Vec<ItemPremise>,
    pub(crate) assumptions: Vec<Vec<usize>>,
}

impl Declared {
    /// The item an S3 slot key derives.
    fn of_key(
        key: &SlotKey,
        property_form: Option<PropertyForm>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let temporal = key.kind == Capability::TemporalSatisfaction;
        Ok(Self {
            occurrence: claim_occurrence(
                key.claim.clone(),
                u64::from(key.ordinal),
                bounds,
                storage,
            )?,
            kind: key.kind,
            extent: key.extent,
            item_kind: temporal.then_some(ItemKind::Formula),
            property_form: temporal.then_some(property_form).flatten(),
            correspondence: key.correspondence.clone(),
            stutter_closure: key.stutter_closure,
            premises: Vec::new(),
            assumptions: Vec::new(),
        })
    }

    /// A `composition` item anchored at `node`.
    fn composition(
        node: &NodeKey,
        (premises, assumptions): (Vec<ItemPremise>, Vec<Vec<usize>>),
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self {
            occurrence: claim_occurrence(node.clone(), 0, bounds, storage)?,
            kind: Capability::Composition,
            extent: ExtentClass::Unbounded,
            item_kind: None,
            property_form: None,
            correspondence: None,
            stutter_closure: false,
            premises,
            assumptions,
        })
    }
}

/// The `claim` occurrence of `node` at `ordinal`, its role and origin built
/// under the caller's bounds and live storage owner.
fn claim_occurrence(
    node: NodeKey,
    ordinal: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<OccurrenceKey, Stop> {
    let role = Role::construct("claim".to_owned(), bounds, storage)?;
    Ok(OccurrenceKey::new(
        node,
        Origin::construct(role, ordinal, bounds, storage)?,
    ))
}

impl RequestWriter {
    /// Write the items the guarantee and composition declarations of `graph`
    /// derive, each with its own [`fsl_foundation::RequestIndex`], and return them in write
    /// order. The package identity that fixes each slot key is the checked
    /// package's own (`SourceCheckedGraph::package_name`).
    ///
    /// # Errors
    ///
    /// The caller's stop, unchanged, from `bounds`, its cancellation handle
    /// or `storage`.
    pub fn declaration_items(
        &mut self,
        graph: &SourceCheckedGraph,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<DeclaredItem>, Stop> {
        let package = graph.checked().package_name();
        let mut written = Vec::new();
        for guarantee in graph.implementation_guarantees() {
            self.guarantee_items(guarantee, package, &mut written, (bounds, storage))?;
        }
        for composition in graph.compositions() {
            self.composition_items(composition, &mut written, (bounds, storage))?;
        }
        Ok(written)
    }

    fn guarantee_items(
        &mut self,
        guarantee: &CheckedImplementationGuarantee,
        package: &str,
        written: &mut Vec<DeclaredItem>,
        (bounds, storage): (&Bounds, &StorageBudget),
    ) -> Result<(), Stop> {
        if guarantee.item_refusal().is_some() {
            return Ok(());
        }
        let form = Some(guarantee.form());
        for slot in guarantee.slots(package, bounds, storage)? {
            let (SlotBacking::Item, Some(key)) = (slot.backing, &slot.key) else {
                continue;
            };
            let item = self.declared_item(
                Declared::of_key(key, form, bounds, storage)?,
                bounds,
                storage,
            )?;
            written.push(DeclaredItem {
                declaration: guarantee.node().clone(),
                slot: Some(slot.index),
                item,
            });
        }
        Ok(())
    }

    fn composition_items(
        &mut self,
        composition: &CheckedComposition,
        written: &mut Vec<DeclaredItem>,
        (bounds, storage): (&Bounds, &StorageBudget),
    ) -> Result<(), Stop> {
        if !composition.cycles().is_empty() {
            return Ok(());
        }
        let declaration = composition.node().clone();
        let item = composition.item();
        if composition.rule() != CompositionRule::AssumeGuarantee {
            let premises = item.premises.iter().map(ItemPremise::of).collect();
            let own = self.declared_item(
                Declared::composition(
                    &declaration,
                    (premises, item.assumptions.clone()),
                    bounds,
                    storage,
                )?,
                bounds,
                storage,
            )?;
            written.push(DeclaredItem {
                declaration: declaration.clone(),
                slot: None,
                item: own,
            });
        }
        for slot in composition.slots() {
            let declared = match &slot.key {
                Some(CompositionSlotKey::ComponentGuarantee(key)) => {
                    let form = composition
                        .clauses()
                        .iter()
                        .find(|facts| facts.reference.node == key.key.claim)
                        .map(|facts| facts.form);
                    Declared::of_key(&key.key, form, bounds, storage)?
                }
                None => continue,
            };
            let item = self.declared_item(declared, bounds, storage)?;
            written.push(DeclaredItem {
                declaration: declaration.clone(),
                slot: Some(slot.index),
                item,
            });
        }
        Ok(())
    }
}
