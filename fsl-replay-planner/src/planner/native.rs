// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL's native planner settlement for implementation guarantees and their
//! `assume-guarantee` composition items. Both settle through the same route
//! as a planner settlement request, retaining typed slot outcomes alongside
//! native premise records.

use std::collections::BTreeMap;

use fsl_replay_base::proof_result::CertificationPolicy;
use fsl_replay_settle::TerminalRecord;
use ix_trace_rs::implements;
use serde_json::{Map, Value};

use super::ag1::RunBinding;
use super::declaration::{EnvSupplies, ItemRole, PlannerDeclaration, SlotBacking};
use super::item::PremiseItem;
use super::key::{ItemKey, SlotKey};
use super::request::{
    EnvironmentRecord, ItemRef, PremiseRecord, PremiseResult, RecordSupplies, RequestSlot,
    SettlementRequest, SlotFill,
};
use super::settle::{settle_declared_under, Budget, PlannerResult, SettleRefusal};

/// The backend that answers an `assume-guarantee` composition item natively.
pub const NATIVE_COMPOSITION_BACKEND: &str = "fsl-composition";

/// The native settlement output, including the typed planner slots that
/// produced the item's terminal result. The fields are private so consumers
/// can retain a result from this route but cannot replace its slot evidence
/// with a rendered label.
#[derive(Debug)]
pub struct NativeSettlementReceipt {
    declaration: PlannerDeclaration,
    result: PlannerResult,
    records: BTreeMap<usize, TerminalRecord>,
    root: Option<(u64, ItemKey)>,
    slot_keys: BTreeMap<usize, ItemKey>,
    children: BTreeMap<usize, NativeSettlementReceipt>,
}

impl NativeSettlementReceipt {
    /// The exact planner result and its slots in checked declaration order.
    pub fn result(&self) -> &PlannerResult {
        &self.result
    }

    /// The checked declaration whose slots this result consumed.
    pub fn declaration(&self) -> &PlannerDeclaration {
        &self.declaration
    }

    /// Native terminal records returned to their original slot positions.
    pub fn records(&self) -> &BTreeMap<usize, TerminalRecord> {
        &self.records
    }

    /// Return the original native records so the analyze writer can place
    /// them back at their request positions while retaining this receipt.
    pub fn take_records(&mut self) -> BTreeMap<usize, TerminalRecord> {
        std::mem::take(&mut self.records)
    }

    /// Typed implementation settlements attached to component-guarantee
    /// premise slots, in declaration order.
    pub fn children(&self) -> &BTreeMap<usize, NativeSettlementReceipt> {
        &self.children
    }

    fn matches_component(
        &self,
        request_index: u64,
        root: &ItemKey,
        expected_slots: &BTreeMap<usize, ItemKey>,
    ) -> bool {
        self.root.as_ref() == Some(&(request_index, root.clone()))
            && self.declaration.role == ItemRole::Guarantee
            && self.declaration.package == root.component_package.clone().unwrap_or_default()
            && self.declaration.node == *root.claim.node()
            && self.result.value == super::settle::PlannerValue::Proved
            && self.slot_keys == *expected_slots
    }
}

/// One premise item's record, by the `component-guarantee` slot it fills.
#[derive(Debug)]
pub struct NativePremise {
    /// The premise item's FR-331 request position in the run.
    pub request_index: u64,
    /// The record the premise item settled with.
    pub record: TerminalRecord,
    /// The `ProofBound`s of the premise item's `bounded` extent, as its
    /// request wrote them; empty for an `unbounded` extent.
    pub bounds: Vec<Value>,
    /// A `refuted` premise item's FR-331 `counterexamples` entry, whose
    /// counterexample the run replayed: the real-counterexample test reads
    /// it (FSpec FR-176 "Failed component check").
    pub counterexamples: Option<Value>,
    /// The `subject` member of the premise item as the run wrote it, with
    /// the snapshot and universe selections the declaration's slot key leaves
    /// empty: the discharge record names the premise by this key and its
    /// documents by the references it holds.
    pub subject: Option<String>,
    /// Typed native settlement for a component guarantee. Only a receipt
    /// produced by [`settle_native`] can establish its FR-488 slot results.
    settlement: Option<NativeSettlementReceipt>,
    /// Exact source-derived key for this request item, when the caller has
    /// it. Used to bind child slots to the item that actually ran.
    item_key: Option<ItemKey>,
    /// Child settlement required for this implementation guarantee. The
    /// exact root and item-backed slot keys are retained from derivation.
    required_settlement: Option<(ItemKey, BTreeMap<usize, ItemKey>)>,
}

impl NativePremise {
    /// A native premise result read from the existing analyze run.
    pub fn new(
        request_index: u64,
        record: TerminalRecord,
        bounds: Vec<Value>,
        counterexamples: Option<Value>,
        subject: Option<String>,
    ) -> Self {
        Self {
            request_index,
            record,
            bounds,
            counterexamples,
            subject,
            settlement: None,
            item_key: None,
            required_settlement: None,
        }
    }

    /// Bind the exact item key selected by the checked front end.
    pub fn with_item_key(mut self, key: ItemKey) -> Self {
        self.item_key = Some(key);
        self
    }

    /// Attach the typed settlement produced for this component guarantee.
    pub fn with_settlement(mut self, settlement: NativeSettlementReceipt) -> Self {
        self.settlement = Some(settlement);
        self
    }

    /// Require an exact successful FR-488 settlement for this component
    /// guarantee, including all item-backed children in declaration order.
    pub fn requiring_settlement(mut self, root: ItemKey, slots: BTreeMap<usize, ItemKey>) -> Self {
        self.required_settlement = Some((root, slots));
        self
    }

    fn settlement_is_admitted(&self) -> bool {
        let Some((root, expected_slots)) = &self.required_settlement else {
            return true;
        };
        self.item_key.as_ref() == Some(root)
            && self.settlement.as_ref().is_some_and(|settlement| {
                settlement.matches_component(self.request_index, root, expected_slots)
            })
    }

    /// The result the slot is filled with: the record, beside the members
    /// of the premise's FR-331 result pair the composition reads.
    fn into_result(self, key: super::key::ItemKey) -> PremiseResult {
        let settlement_required = self.required_settlement.is_some();
        let settlement_admitted = self.settlement_is_admitted()
            && self
                .item_key
                .as_ref()
                .is_none_or(|item_key| item_key == &key);
        let mut wire = Map::new();
        if let Some(counterexamples) = self.counterexamples {
            wire.insert("counterexamples".to_owned(), counterexamples);
        }
        let mut premise = PremiseResult::from_record(
            PremiseItem {
                key,
                request_index: self.request_index,
                bounds: self.bounds,
            },
            self.record,
        );
        premise.wire = (!wire.is_empty()).then_some(Value::Object(wire));
        premise.native_settlement_required = settlement_required;
        premise.native_settlement_admitted = settlement_admitted;
        premise.native_settlement = self.settlement;
        premise
    }
}

/// Settle `declaration` from the records of its premise items, keyed by slot
/// index. This is the shared route for implementation guarantees and their
/// `assume-guarantee` compositions. `run` binds the analyze request's digest
/// and the subject documents' digests. The premise records are handed back,
/// by slot index, beside the result: the run still writes each as its own
/// item.
///
/// # Errors
///
/// The planner's settlement refusal, or [`SettleRefusal::UnsupportedRule`]
/// for a declaration outside the guarantee and composition roles.
#[implements("FR-1044-AC-2", "FR-1044-AC-19", "FSpec-FR-489-AC-15")]
#[implements("FR-289-AC-3")]
pub fn settle_native(
    mut declaration: PlannerDeclaration,
    root: Option<(u64, ItemKey)>,
    mut premises: BTreeMap<usize, NativePremise>,
    run: RunBinding,
    policy: CertificationPolicy,
) -> Result<NativeSettlementReceipt, SettleRefusal> {
    if !matches!(
        declaration.role,
        ItemRole::Guarantee | ItemRole::Composition
    ) {
        return Err(SettleRefusal::UnsupportedRule);
    }
    // Each subject the run wrote replaces the declaration's spelling of it,
    // wherever a slot names it: a slot key, or a `rely` slot's premise
    // subject.
    let mut written = BTreeMap::new();
    for (index, premise) in &mut premises {
        let subject = premise.subject.take();
        if let (Some(subject), Some(SlotKey::Item(key))) =
            (subject, declaration.slots.get(*index).map(|slot| &slot.key))
        {
            if let Some(temporal) = key.temporal.as_ref() {
                written.insert(temporal.subject.clone(), subject);
            }
        }
    }
    for slot in &mut declaration.slots {
        if let SlotKey::Item(key) = &mut slot.key {
            if let Some(temporal) = key.temporal.as_mut() {
                if let Some(subject) = written.get(&temporal.subject) {
                    temporal.subject.clone_from(subject);
                }
            }
        }
        if let Some(subject) = slot
            .premise_subject
            .as_ref()
            .and_then(|own| written.get(own))
        {
            slot.premise_subject = Some(subject.clone());
        }
    }
    let slots = declaration
        .slots
        .iter()
        .enumerate()
        .map(|(index, derived)| {
            let fill = match (&derived.backing, &derived.key, premises.remove(&index)) {
                (SlotBacking::Item, SlotKey::Item(key), Some(premise)) => {
                    SlotFill::Result(Box::new(premise.into_result(key.clone())))
                }
                (SlotBacking::Environment { member: Some(name) }, _, None)
                    if declaration.role == ItemRole::Guarantee =>
                {
                    declaration
                        .environment
                        .iter()
                        .find(|member| member.name == *name)
                        .map(environment_record)
                        .map(SlotFill::Record)
                        .unwrap_or(SlotFill::Unfilled)
                }
                _ => SlotFill::Unfilled,
            };
            RequestSlot {
                role: derived.role,
                fill,
            }
        })
        .collect();
    let mut request = SettlementRequest {
        context: None,
        held_scope: None,
        package: declaration.package.clone(),
        original_request: Value::Null,
        item: ItemRef {
            role: declaration.role,
            node: declaration.node.clone(),
        },
        slots,
        guarantees: Vec::new(),
        fixed_point: None,
        fixed_point_comparisons: 0,
        fixed_point_exhausted: false,
        discharges: Vec::new(),
        max_steps: None,
        admission_budget: Budget::default().max_steps,
        run,
        declaration,
    };
    let slot_keys = request
        .slots
        .iter()
        .enumerate()
        .filter_map(|(index, slot)| match &slot.fill {
            SlotFill::Result(premise) => Some((index, premise.item.key.clone())),
            _ => None,
        })
        .collect();
    let result = settle_declared_under(&request.declaration, &request, Budget::default(), policy)?;
    let children = request
        .slots
        .iter_mut()
        .enumerate()
        .filter_map(|(index, slot)| match &mut slot.fill {
            SlotFill::Result(premise) => premise
                .native_settlement
                .take()
                .map(|settlement| (index, settlement)),
            _ => None,
        })
        .collect();
    let returned_records = request
        .slots
        .into_iter()
        .enumerate()
        .filter_map(|(index, slot)| match slot.fill {
            SlotFill::Result(premise) => match premise.record {
                PremiseRecord::Native(record) => Some(Ok((index, record))),
                PremiseRecord::Supplied(_) => Some(Err(SettleRefusal::Mismatch)),
            },
            _ => None,
        })
        .collect::<Result<_, _>>()?;
    Ok(NativeSettlementReceipt {
        declaration: request.declaration.clone(),
        result,
        records: returned_records,
        root,
        slot_keys,
        children,
    })
}

fn environment_record(member: &super::declaration::EnvironmentMember) -> EnvironmentRecord {
    let supplies = match &member.supplies {
        EnvSupplies::Fairness(premise) => RecordSupplies::Fairness {
            kind: premise.constraint.kind(),
            granularity: premise.constraint.granularity(),
            context: premise.operation.context.clone(),
            operation: premise.operation.operation.clone(),
        },
        EnvSupplies::Assumption(node) => RecordSupplies::Assumption(node.clone()),
    };
    EnvironmentRecord {
        name: member.name.clone(),
        supplier: member.supplier.clone(),
        supplies,
    }
}
