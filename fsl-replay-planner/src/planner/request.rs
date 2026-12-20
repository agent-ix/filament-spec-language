// SPDX-License-Identifier: AGPL-3.0-or-later
//! `planner::read_settlement_request` (FSL FR-529, FSpec FR-492 "Request" and
//! "Admission"): the strict reader of one `filament.planner-settlement/v1`
//! request against the declaration it settles.
//!
//! The reader refuses at the first defect, in FR-492's order, and settles no
//! slot: (1) the document, its members and their JSON kinds; (2) the format,
//! package, item role and node; (3) the slots against the derived slots;
//! (4) which slots are filled; (5) each premise result against its slot key;
//! (6) each environment record against its declaration member; (7) each
//! discharge entry.

use std::collections::{BTreeMap, BTreeSet};

use filament_contract_model::NativeJoinBudget;
use filament_exact::NodeKey;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use fsl_foundation::exec::Exec;
use fsl_package::CheckedPackage;
use fsl_package_base::wire_id::WireGraph;
use fsl_semantics::check::{composition_components, ComponentPackages, CompositionSlot};
use ix_trace_rs::implements;
use serde_json::{Map, Value};

use super::accounting::AccountingContext;
use super::declaration::{
    DerivedSlot, EnvSupplies, EnvironmentMember, ItemRole, PlannerDeclaration, SlotBacking,
    SlotRole,
};
use super::entry::{read_result_entry, LimitFacts, ProviderParty, ResultEntry, ResultEntryRefusal};
use super::item::{read_premise_item, PremiseItem};
use super::json::{
    array, check_members, count, object, parse_strict, require, string, Cause, Fault, Parsed,
};
use super::key::{read_node, ItemKey, KeyWireError, SlotKey};
use super::result_pair::retain_original;
use super::settle::Budget;
use fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES;
use fsl_replay_base::outcome::label::ItemLabel;
use fsl_replay_base::proof_result::{child, Certification, TerminalValue};
use fsl_replay_settle::TerminalRecord;

/// The request format.
pub const FORMAT: &str = "filament.planner-settlement/v1";

/// The planner's published default of `planner.max_work` (FSpec FR-461).
pub const DEFAULT_MAX_WORK: u64 = 100_000;

/// The reader's limits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadLimits {
    /// The most encoded bytes a request may hold (`replay.input_bytes`).
    pub input_bytes: u64,
}

impl Default for ReadLimits {
    fn default() -> Self {
        Self {
            input_bytes: DEFAULT_REPLAY_INPUT_BYTES,
        }
    }
}

/// A premise result: the item answered, its result as a terminal record and
/// the record's certification (FSpec FR-492 "Request").
#[derive(Debug)]
pub struct PremiseResult {
    /// The premise request item as read.
    pub(crate) item: PremiseItem,
    /// The result entry as a terminal record.
    pub(crate) record: PremiseRecord,
    /// The record's FR-354 certification when `proved`. An entry read from
    /// request bytes is never `certified`; only [`Self::from_record`] keeps
    /// it.
    pub(crate) certification: Option<Certification>,
    /// The names of the assumptions a `model-claim` result was proved under.
    /// FR-331 carries them in no result member, so a result read from bytes
    /// has none; an in-process producer sets them.
    pub(crate) model_claim_assumptions: BTreeSet<String>,
    /// The used set `U(G)` of a `component-guarantee` result (FSpec FR-176).
    pub(crate) assumptions_used: Vec<u64>,
    /// The entry's FR-272 diagnostic, kept as written.
    pub(crate) diagnostic: Option<Value>,
    /// The limit an `incomplete` entry's `limit-reached` cause names.
    pub(crate) limit_reached: Option<LimitFacts>,
    /// Exact request/result pair when read from a settlement request.
    pub(crate) wire: Option<Value>,
}

/// Keep native custody distinct from an immutable decoded observation.
#[derive(Debug)]
pub(crate) enum PremiseRecord {
    Native(TerminalRecord),
    Supplied(fsl_replay_base::proof_result::TerminalRecord),
}

impl PremiseRecord {
    #[implements("FR-289-AC-3")]
    pub(crate) fn value(&self) -> &TerminalValue {
        match self {
            Self::Native(record) => record.value(),
            Self::Supplied(record) => record.value(),
        }
    }

    #[implements("FR-289-AC-3")]
    pub(super) fn cause_value(&self) -> Option<Value> {
        match self {
            Self::Native(record) => fsl_replay_outcome::outcome::cause_value(record),
            Self::Supplied(record) => fsl_replay_outcome::outcome::cause_value(record),
        }
    }
}

impl PremiseResult {
    /// The slot key of the item.
    pub fn key(&self) -> &ItemKey {
        &self.item.key
    }

    /// A premise result built in process from FSL's own terminal record: its
    /// certification, `certified` included, is the record's.
    #[implements("FR-530-AC-12", "FR-289-AC-3")]
    pub fn from_record(item: PremiseItem, record: TerminalRecord) -> Self {
        let certification = record.value().certification();
        Self {
            item,
            record: PremiseRecord::Native(record),
            certification,
            model_claim_assumptions: BTreeSet::new(),
            assumptions_used: Vec::new(),
            diagnostic: None,
            limit_reached: None,
            wire: None,
        }
    }

    /// A premise result read from request bytes: the entry's certification
    /// is capped, so `certified` is read as `uncertified`.
    #[implements("FR-530-AC-12")]
    pub fn from_entry(item: PremiseItem, entry: ResultEntry, wire: Value) -> Self {
        let entry = entry.read_from_bytes();
        Self {
            item,
            certification: entry.certification,
            model_claim_assumptions: BTreeSet::new(),
            assumptions_used: Vec::new(),
            diagnostic: entry.diagnostic,
            limit_reached: entry.limit_reached,
            record: PremiseRecord::Supplied(entry.record),
            wire: Some(wire),
        }
    }
}

/// What an environment record supplies, as the request spells it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RecordSupplies {
    /// A scheduling premise.
    Fairness {
        /// The fairness kind.
        kind: FairnessKind,
        /// The granularity.
        granularity: FairnessGranularity,
        /// The operation's context node.
        context: NodeKey,
        /// The operation name.
        operation: String,
    },
    /// An assumption: the `predicate` node.
    Assumption(NodeKey),
}

/// An environment record: an assumption that carries no certification and is
/// never `trusted` (FSpec FR-492 "Request").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnvironmentRecord {
    /// The member's name.
    pub(crate) name: String,
    /// The supplier.
    pub(crate) supplier: String,
    /// What it supplies.
    pub(crate) supplies: RecordSupplies,
}

impl EnvironmentRecord {
    /// Whether this record is `member` exactly.
    fn matches(&self, member: &EnvironmentMember) -> bool {
        let supplies = match (&self.supplies, &member.supplies) {
            (
                RecordSupplies::Fairness {
                    kind,
                    granularity,
                    context,
                    operation,
                },
                EnvSupplies::Fairness(premise),
            ) => {
                *kind == premise.constraint.kind()
                    && *granularity == premise.constraint.granularity()
                    && *context == premise.operation.context
                    && *operation == premise.operation.operation
            }
            (RecordSupplies::Assumption(node), EnvSupplies::Assumption(declared)) => {
                node == declared
            }
            _ => false,
        };
        supplies && self.name == member.name && self.supplier == member.supplier
    }
}

/// What fills a slot.
#[derive(Debug)]
pub enum SlotFill {
    /// Nothing: the slot is unfilled, or settled by the planner.
    Unfilled,
    /// A premise result.
    Result(Box<PremiseResult>),
    /// An environment record.
    Record(EnvironmentRecord),
}

/// One slot of a request, after admission equal to the derived slot of the
/// same index in role and key.
#[derive(Debug)]
pub struct RequestSlot {
    /// The slot's role.
    pub(crate) role: SlotRole,
    /// What fills it.
    pub(crate) fill: SlotFill,
}

/// What discharges a composition slot (FSpec FR-492 `discharges`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Discharger {
    /// A `guarantees` pool entry, by index.
    Guarantee(usize),
    /// A filled `environment` slot, by slot index: a premise supplied only
    /// as an assumption.
    Environment(usize),
}

/// One `discharges` entry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Discharge {
    /// The slot index claimed discharged.
    pub(crate) slot: usize,
    /// What is claimed to discharge it.
    pub(crate) by: Discharger,
}

/// The item a request settles.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ItemRef {
    /// `guarantee` or `composition`.
    pub(crate) role: ItemRole,
    /// The declaration node.
    pub(crate) node: NodeKey,
}

/// One admitted `filament.planner-settlement/v1` request. Built only by
/// [`read_settlement_request`]; its slots equal the derived slots in count,
/// order, role and key.
#[derive(Debug)]
pub struct SettlementRequest {
    pub(super) context: Option<super::accounting::AccountingContext>,
    /// The original admitted declaration, including its bound request settings.
    pub(crate) declaration: PlannerDeclaration,
    /// The original source component scope, after held-slot normalization.
    pub(crate) held_scope: Option<(ComponentPackages, Vec<CompositionSlot>, Vec<Vec<usize>>)>,
    /// The checked package's identity.
    pub(crate) package: String,
    /// The complete request document as supplied, before held-identity rewrite.
    pub(crate) original_request: Value,
    /// The item settled.
    pub(crate) item: ItemRef,
    /// The slots, in derived order.
    pub(crate) slots: Vec<RequestSlot>,
    /// The pool of supplied component guarantee results (composition only).
    pub(crate) guarantees: Vec<PremiseResult>,
    /// SCC groups in deterministic dependency-first order.
    pub(crate) fixed_point: Option<Vec<FixedPointGroup>>,
    /// Pool entries compared while admitting the exact SCC result keys.
    pub(crate) fixed_point_comparisons: u64,
    /// Admission reached the request work limit before resolving every SCC key.
    pub(crate) fixed_point_exhausted: bool,
    /// The explicit discharge claims (composition only).
    pub(crate) discharges: Vec<Discharge>,
    /// `limits.max_work`, when the request sets it.
    pub(crate) max_work: Option<u64>,
    /// The caller's fallback work budget used during request admission.
    pub(crate) admission_budget: u64,
    /// The run digest and `documents` entries (FSpec FR-492 step 8).
    pub(crate) run: super::ag1::RunBinding,
}

impl SettlementRequest {
    /// Admit with the original checked source owner's held component scope.
    ///
    /// # Errors
    /// A foreign declaration or the original FR-492 admission refusal.
    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-18")]
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn read_bound_source(
        package: &CheckedPackage,
        dependencies: &DependencyGraphs,
        declaration: PlannerDeclaration,
        bytes: &[u8],
        limits: &ReadLimits,
        budget: Budget,
        accounting: AccountingContext,
    ) -> Result<Self, RequestRefusal> {
        let context = accounting;
        context.poll()?;
        let (bounds, storage) = context.read_context()?;
        let exec = Exec::route_root(&bounds, storage);
        if declaration.package != package.checked().package_name() {
            return Err(Fault::invalid("/package".to_owned()).into());
        }
        for request in declaration.original_requests.values() {
            context.json(request, "planner_source_scope")?;
        }
        let scope = held_scope(package, &declaration, dependencies)
            .ok_or_else(|| Fault::invalid("/item/node".to_owned()))?;
        let document = parse_document_accounted(bytes, limits, &context)?;
        let top = object(&document, "")?;
        admit_parsed(
            declaration,
            top,
            Some(&scope),
            Some(dependencies),
            budget,
            Some(&context),
            &exec,
        )
    }

    /// Admit against the retained authenticated package owner, resolving held
    /// component keys with the original dependency graphs.
    ///
    /// # Errors
    /// Foreign ownership, unresolved held identities or the FR-492 refusal.
    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-18", "FSpec-FR-492-AC-20")]
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn read_bound_admitted(
        owner: &fsl_package::BarePackage<'_>,
        dependencies: &DependencyGraphs,
        declaration: PlannerDeclaration,
        bytes: &[u8],
        limits: &ReadLimits,
        budget: Budget,
        accounting: AccountingContext,
    ) -> Result<Self, RequestRefusal> {
        let context = accounting;
        context.poll()?;
        let (bounds, storage) = context.read_context()?;
        let exec = Exec::route_root(&bounds, storage);
        if declaration.package != owner.package().name() {
            return Err(Fault::invalid("/package".to_owned()).into());
        }
        let document = parse_document_accounted(bytes, limits, &context)?;
        context.json(&document, "planner_admission_copy")?;
        let mut top = object(&document, "")?.clone();
        admit_header(true, &top, &declaration.package)?;
        admit_item(&declaration, &top)?;
        admit_limits(&top)?;
        let slots = array(require(&top, "slots", "")?, "/slots")?;
        context.json(slots, "planner_slot_copy")?;
        let mut resolved = slots.clone();
        for (index, (slot, derived)) in resolved.iter_mut().zip(&declaration.slots).enumerate() {
            context.json(slot, "planner_slot_normalize")?;
            if derived.role != SlotRole::ComponentGuarantee {
                continue;
            }
            let SlotKey::Item(key) = &derived.key else {
                return Err(Fault::invalid(format!("/slots/{index}")).into());
            };
            let pointer = format!("/slots/{index}");
            let invalid = || Fault::invalid(pointer.clone());
            let identity = slot.get_mut("identity").ok_or_else(invalid)?;
            let package = key.component_package.as_deref().ok_or_else(invalid)?;
            let assumptions = source_assumptions(key).map_err(|_| invalid())?;
            fsl_package_base::wire_id::check_component_key_package(Some(package), identity)
                .map_err(|_| invalid())?;
            if fsl_package_base::wire_id::key_holds_index_segment(identity) {
                let graph = dependencies.get(package).ok_or_else(invalid)?;
                *identity = context.component_key(
                    graph,
                    Some(package),
                    identity,
                    &assumptions,
                    &pointer,
                )?;
            }
        }
        top.insert("slots".to_owned(), Value::Array(resolved));
        Ok(admit_parsed(
            declaration,
            &top,
            None,
            Some(dependencies),
            budget,
            Some(&context),
            &exec,
        )?
        .with_original(document))
    }

    /// Settle using the exact declaration retained during admission.
    ///
    /// # Errors
    /// The original planner settlement refusal.
    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-18")]
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn settle_bound(
        &self,
        budget: Budget,
        policy: fsl_replay_base::proof_result::CertificationPolicy,
    ) -> Result<super::PlannerResult, super::SettleRefusal> {
        self.account_step("planner_settle_entry")?;
        if let Some((packages, slots, assumptions)) = &self.held_scope {
            let mut peers = assumptions.iter();
            for (slot, derived) in slots.iter().zip(&self.declaration.slots) {
                self.account_step("planner_held_scope_check")?;
                if derived.role != SlotRole::ComponentGuarantee {
                    continue;
                }
                let SlotKey::Item(key) = &derived.key else {
                    return Err(super::SettleRefusal::Mismatch);
                };
                let owner = slot
                    .guarantee
                    .as_ref()
                    .and_then(|reference| packages.of_component(&reference.component));
                let expected = peers.next().ok_or(super::SettleRefusal::Mismatch)?;
                if key.component_package.as_deref() != owner
                    || source_assumptions(key).map_err(|_| super::SettleRefusal::Mismatch)?
                        != *expected
                {
                    return Err(super::SettleRefusal::Mismatch);
                }
            }
        }
        super::settle::settle_declared_under(&self.declaration, self, budget, policy)
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn account_step(&self, form: &'static str) -> Result<(), super::SettleRefusal> {
        if let Some(context) = &self.context {
            context.charge(1, 0, form)?;
        }
        Ok(())
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn account_buffer<T>(&self, count: usize) -> Result<(), super::SettleRefusal> {
        if let Some(context) = &self.context {
            context.charge(
                count as u128,
                (count as u128) * std::mem::size_of::<T>() as u128,
                "planner_settlement_buffer",
            )?;
        }
        Ok(())
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub(super) fn account_json<T: serde::Serialize + ?Sized>(
        &self,
        value: &T,
        form: &'static str,
    ) -> Result<(), super::SettleRefusal> {
        if let Some(context) = &self.context {
            context.json(value, form)?;
        }
        Ok(())
    }

    #[implements("FR-530-AC-13")]
    pub(super) fn effective_max_work(&self, budget: Budget) -> u64 {
        self.max_work
            .unwrap_or(budget.max_work.min(self.admission_budget))
    }
}

/// Inspect an original JSON value without allocating a serialized copy:
/// serialization visits every original member and value, observing the
/// caller's cancellation and the original operation's bounds at each write,
/// and the written size is held to `identity_limit` when one is given.
#[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
pub fn charge_original_json(
    value: &Value,
    budget: &NativeJoinBudget,
    identity_limit: Option<u64>,
    cancel: &filament_exact::Cancel,
) -> Result<(), RequestRefusal> {
    use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
    struct BudgetedWriter<'a> {
        budget: &'a NativeJoinBudget,
        failure: Option<RequestRefusal>,
        bytes: u64,
        limit: Option<u64>,
        cancel: &'a filament_exact::Cancel,
    }
    impl std::io::Write for BudgetedWriter<'_> {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            if self.cancel.poll() {
                self.failure = Some(RequestRefusal::Cancelled(
                    self.cancel
                        .cause()
                        .unwrap_or(filament_exact::CancelCause::Requested),
                ));
                return Err(std::io::Error::other("original planner stopped"));
            }
            if let Err(stop) = self.budget.bounds().poll() {
                let locus = NativeJoinLocus {
                    source: NativeJoinLocusSource::Package,
                    form: "planner_original_request",
                };
                self.failure = Some(RequestRefusal::stopped(stop, Some(locus)));
                return Err(std::io::Error::other("original planner stopped"));
            }
            self.bytes = self
                .bytes
                .saturating_add(u64::try_from(bytes.len()).unwrap_or(u64::MAX));
            if let Some(limit) = self.limit {
                if self.bytes > limit {
                    self.failure = Some(RequestRefusal::IdentityLimit {
                        configured_bound: limit,
                    });
                    return Err(std::io::Error::other("planner identity ceiling reached"));
                }
            }
            Ok(bytes.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let mut meter = BudgetedWriter {
        budget,
        failure: None,
        bytes: 0,
        limit: identity_limit,
        cancel,
    };
    serde_json::to_writer(&mut meter, value).map_err(|_| {
        meter
            .failure
            .unwrap_or_else(|| Fault::invalid("/item".to_owned()).into())
    })
}

impl PlannerDeclaration {
    /// Bind checked component identities to the original effective analyze
    /// requests. Supplied premise results are never an authority for this call.
    /// The caller retains the original native ledger and identity ceiling.
    ///
    /// # Errors
    /// Missing or ambiguous original component requests, or an unchanged native
    /// accounting/identity-limit refusal.
    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn bind_original_requests(
        &mut self,
        requests: &[Value],
        graphs: &DependencyGraphs,
        native: &NativeJoinBudget,
        identity_limits: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<(), RequestRefusal> {
        let mut parsed = Vec::new();
        for request in requests {
            charge_original_json(request, native, None, cancel)?;
            if request.get("kind").and_then(Value::as_str)
                == Some(super::ClaimKind::TemporalSatisfaction.as_str())
            {
                parsed.push((request, read_premise_item(request)?));
            }
        }
        let mut originals = BTreeMap::new();
        for (index, slot) in self.slots.iter_mut().enumerate() {
            if slot.role != SlotRole::ComponentGuarantee {
                continue;
            }
            let SlotKey::Item(original) = &slot.key else {
                return Err(Fault::invalid(format!("/slots/{index}")).into());
            };
            if original.component_package.is_none() {
                return Err(Fault::invalid(format!("/slots/{index}")).into());
            }
            let mut matching = None;
            for (request, item) in &parsed {
                charge_original_json(request, native, None, cancel)?;
                if item.key.claim != original.claim || item.key.kind != original.kind {
                    continue;
                }
                if matching.replace((*request, item)).is_some() {
                    return Err(Fault::invalid(format!("/slots/{index}")).into());
                }
            }
            let (request, item) =
                matching.ok_or_else(|| Fault::invalid(format!("/slots/{index}")))?;
            let mut item = item.clone();
            item.key.component_package = original.component_package.clone();
            item.key.assumptions = original.assumptions.clone();
            let wire = item
                .key
                .to_wire()
                .map_err(|_| Fault::invalid(format!("/slots/{index}")))?;
            charge_original_json(&wire, native, Some(identity_limits.input_bytes), cancel)?;
            charge_original_json(request, native, None, cancel)?;
            originals.insert(index, request.clone());
            slot.key = SlotKey::Item(item.key);
        }
        for slot in &mut self.slots {
            let Some(occurrence) = &slot.peer_occurrence else {
                continue;
            };
            let mut matching = None;
            for request in originals.values() {
                charge_original_json(request, native, None, cancel)?;
                let item = read_premise_item(request)?;
                if item.key.claim == *occurrence
                    && item.key.kind == super::ClaimKind::TemporalSatisfaction
                {
                    if matching.is_some_and(|prior| prior != request) {
                        return Err(Fault::invalid("/slots".to_owned()).into());
                    }
                    matching = Some(request);
                }
            }
            let request = matching.ok_or_else(|| Fault::invalid("/slots".to_owned()))?;
            slot.premise_subject =
                Some(super::json::canonical_text(&request["temporal"]["subject"]));
        }
        let mut public = BTreeMap::new();
        for (&index, request) in &originals {
            let pointer = format!("/slots/{index}/result");
            let graph = original_component_graph(&self.slots[index], graphs, &pointer)?;
            charge_original_json(request, native, None, cancel)?;
            let wire = graph
                .document_value_accounted(request, native, identity_limits, cancel)
                .map_err(|error| {
                    super::accounting::AccountingContext::graph_error(
                        error,
                        &pointer,
                        identity_limits.input_bytes,
                    )
                })?;
            let normalized = graph
                .structural_value_accounted(&wire, native, identity_limits, cancel)
                .map_err(|error| {
                    super::accounting::AccountingContext::graph_error(
                        error,
                        &pointer,
                        identity_limits.input_bytes,
                    )
                })?;
            if normalized != *request {
                return Err(Fault::invalid(pointer).into());
            }
            public.insert(index, wire);
        }
        self.original_requests = originals;
        self.public_original_requests = public;
        Ok(())
    }

    /// Public FR-331 requests, keyed by their original component slot.
    /// Each was projected under the original native allowance and dependency graph.
    #[implements("FSpec-FR-492-AC-17")]
    pub fn public_component_requests(&self) -> &BTreeMap<usize, Value> {
        &self.public_original_requests
    }
}

#[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-18")]
fn original_component_graph<'a>(
    slot: &DerivedSlot,
    graphs: &'a DependencyGraphs,
    pointer: &str,
) -> Result<&'a fsl_package_base::wire_id::WireGraph, Fault> {
    let SlotKey::Item(key) = &slot.key else {
        return Err(Fault::invalid(pointer.to_owned()));
    };
    let owner = key
        .component_package
        .as_deref()
        .ok_or_else(|| Fault::invalid(pointer.to_owned()))?;
    graphs
        .get(owner)
        .ok_or_else(|| Fault::invalid(pointer.to_owned()))
}

#[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-18")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn normalize_bound_pair(
    pair: &Value,
    original: &Value,
    graph: &fsl_package_base::wire_id::WireGraph,
    pointer: &str,
    context: Option<&super::accounting::AccountingContext>,
) -> Result<Value, RequestRefusal> {
    if let Some(context) = context {
        context.json(pair, "planner_pair_copy")?;
    }
    let request = pair
        .get("request")
        .ok_or_else(|| Fault::invalid(pointer.to_owned()))?;
    let normalized = match context {
        Some(context) => context.structural_value(graph, request, pointer)?,
        None => unbound_structural_value(graph, request, pointer)?,
    };
    compare_bound_pair(pair, original, normalized, pointer).map_err(Into::into)
}

/// `value` in its structural form under the context-free reader's native
/// context.
fn unbound_structural_value(
    graph: &fsl_package_base::wire_id::WireGraph,
    value: &Value,
    pointer: &str,
) -> Result<Value, RequestRefusal> {
    let (native, identity) = super::accounting::unbound_native();
    graph
        .structural_value_accounted(value, &native, identity, native.bounds().cancel())
        .map_err(|error| AccountingContext::graph_error(error, pointer, identity.input_bytes))
}

#[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-18")]
fn compare_bound_pair(
    pair: &Value,
    original: &Value,
    normalized: Value,
    pointer: &str,
) -> Result<Value, Fault> {
    if normalized != *original {
        return Err(Fault::invalid(pointer.to_owned()));
    }
    let mut pair = pair.clone();
    pair["request"] = normalized;
    Ok(pair)
}

#[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-18")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn normalize_bound_pool_pair(
    declaration: &PlannerDeclaration,
    pair: &Value,
    graphs: &DependencyGraphs,
    pointer: &str,
    context: Option<&super::accounting::AccountingContext>,
) -> Result<Value, RequestRefusal> {
    let request = pair
        .get("request")
        .ok_or_else(|| Fault::invalid(pointer.to_owned()))?;
    let mut selected = None;
    for (&slot, original) in &declaration.original_requests {
        if let Some(context) = context {
            context.json(pair, "planner_pool_normalize")?;
        }
        let graph = original_component_graph(&declaration.slots[slot], graphs, pointer)?;
        let normalized = match context {
            Some(context) => context.structural_value(graph, request, pointer),
            None => unbound_structural_value(graph, request, pointer),
        };
        let normalized = match normalized {
            Ok(value) => value,
            Err(RequestRefusal::Invalid(_)) => continue,
            Err(error) => return Err(error),
        };
        if normalized.get("claim") != original.get("claim")
            || normalized.get("kind") != original.get("kind")
        {
            continue;
        }
        let normalized = compare_bound_pair(pair, original, normalized, pointer)?;
        if selected
            .as_ref()
            .is_some_and(|previous| previous != &normalized)
        {
            return Err(Fault::invalid(pointer.to_owned()).into());
        }
        selected = Some(normalized);
    }
    selected.ok_or_else(|| Fault::invalid(pointer.to_owned()).into())
}

/// One SCC group in deterministic dependency-first order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct FixedPointGroup {
    /// The zero-based group marker.
    pub(crate) scc: usize,
    /// Whether this SCC has multiple members or a self-edge.
    pub(crate) cyclic: bool,
    /// The component-guarantee slots in ascending declaration order.
    pub(crate) component_guarantees: Vec<usize>,
    /// The group's local rounds (one for an acyclic singleton).
    pub(crate) rounds: Vec<FixedPointRound>,
}

/// One round of a source-selected composition fixed point.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct FixedPointRound {
    /// The zero-based round number.
    pub(crate) round: usize,
    /// Proved component-guarantee slot indices before this round.
    pub(crate) assumptions: Vec<usize>,
    /// The exact guarantees-pool result for each component-guarantee slot.
    pub(crate) results: Vec<FixedPointResult>,
}

/// An exact group and slot binding to one premise result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct FixedPointResult {
    /// The SCC group marker.
    pub(crate) scc: usize,
    /// The component-guarantee slot.
    pub(crate) slot: usize,
    /// The exact guarantees-pool index.
    pub(crate) pool_index: usize,
}

/// A request the planner refuses; nothing is settled and no planner result is
/// written.
#[derive(Debug, thiserror::Error)]
pub enum RequestRefusal {
    /// The original operation stopped before another work unit.
    #[error("contextual planner stopped: {0:?}")]
    Cancelled(filament_exact::CancelCause),
    /// The original native accounting owner is unavailable.
    #[error("the original native accounting owner is poisoned")]
    BudgetPoisoned,
    /// The original operation's bounds or live storage owner stopped the
    /// request: a value or storage bound, or a physical failure. A
    /// cancellation is [`Self::Cancelled`].
    #[error("native planner binding stopped: {stop:?} at {locus:?}")]
    Stopped {
        /// The kernel stop, as it arose.
        stop: filament_exact::Stop,
        /// The planner step the stop refused, when known.
        locus: Option<filament_contract_model::NativeJoinLocus>,
    },
    /// The original operation's discrete visit limit refused a planner step.
    #[error("native planner binding visit limit {limit} reached at {locus:?}")]
    Visits {
        /// The configured visit limit.
        limit: u64,
        /// The planner step the limit refused.
        locus: filament_contract_model::NativeJoinLocus,
    },
    /// The original invocation's canonical identity ceiling was reached.
    #[error("planner identity exceeded identity.input_bytes={configured_bound}")]
    IdentityLimit {
        /// Original canonical identity byte ceiling.
        configured_bound: u64,
    },
    /// The request itself is malformed, forged or mismatched
    /// (`invalid_runtime_input`).
    #[error("{0}")]
    Invalid(Fault),
    /// A premise's result entry is refused by FR-331's reader, at the slot
    /// (`invalid_result`).
    #[error("{refusal} under `{pointer}`")]
    Entry {
        /// The pointer of the entry within the request.
        pointer: String,
        /// The entry reader's refusal.
        refusal: Box<ResultEntryRefusal>,
    },
}

impl RequestRefusal {
    /// The refusal of a kernel `stop` at `locus`: a cancellation keeps its
    /// cause as [`Self::Cancelled`]; every other stop is [`Self::Stopped`].
    pub(crate) fn stopped(
        stop: filament_exact::Stop,
        locus: Option<filament_contract_model::NativeJoinLocus>,
    ) -> Self {
        match stop {
            filament_exact::Stop::Cancelled { cause } => Self::Cancelled(cause),
            stop => Self::Stopped { stop, locus },
        }
    }

    /// The FR-272 code.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn code(&self) -> &'static str {
        match self {
            Self::Cancelled(_) => "cancelled",
            Self::BudgetPoisoned => "runtime_invariant",
            Self::Stopped { stop, .. } => stop_catalog(stop).0,
            Self::Visits { .. } | Self::IdentityLimit { .. } => "stage_limit_exceeded",
            Self::Invalid(fault) => fault.cause.code(),
            Self::Entry { refusal, .. } => refusal.cause.code(),
        }
    }

    /// The FR-272 cause spelling.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn cause(&self) -> &'static str {
        match self {
            Self::Cancelled(_) => "cancelled",
            Self::BudgetPoisoned => "broken-authority",
            Self::Stopped { stop, .. } => stop_catalog(stop).1,
            Self::Visits { .. } => fsl_foundation::stop_record::StopCause::SearchLimit.as_str(),
            Self::IdentityLimit { .. } => "input-bytes-exceeded",
            Self::Invalid(fault) => fault.cause.as_str(),
            Self::Entry { refusal, .. } => refusal.cause.as_str(),
        }
    }

    /// The offending member's RFC 6901 pointer within the request.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn pointer(&self) -> String {
        match self {
            Self::Cancelled(_)
            | Self::BudgetPoisoned
            | Self::Stopped { .. }
            | Self::Visits { .. }
            | Self::IdentityLimit { .. } => String::new(),
            Self::Invalid(fault) => fault.pointer.clone(),
            Self::Entry { pointer, refusal } => format!("{pointer}{}", refusal.pointer),
        }
    }
}

/// The FR-272 code and cause of a kernel stop that ended a request: a
/// storage bound is the logical-storage stage limit, a value bound its own
/// stop cause, an interruption its cancel cause, and a failed allocation or
/// an established invariant its runtime code.
fn stop_catalog(stop: &filament_exact::Stop) -> (&'static str, &'static str) {
    use filament_exact::{PhysicalStop, Stop};
    use fsl_foundation::stop_record::StopCause;
    match stop {
        Stop::Cancelled { cause } => ("cancelled", StopCause::from(*cause).as_str()),
        Stop::ValueLimit {
            limit: filament_exact::LimitKind::LiveOccurrences,
            ..
        } => ("stage_limit_exceeded", StopCause::LiveFrames.as_str()),
        Stop::ValueLimit { .. } => ("stage_limit_exceeded", StopCause::ValueLimit.as_str()),
        Stop::Physical(PhysicalStop::WorkspaceLimit { .. }) => {
            ("stage_limit_exceeded", "logical-storage-exceeded")
        }
        Stop::Physical(PhysicalStop::Allocation { .. } | PhysicalStop::Capacity { .. }) => {
            ("resource_exhausted", "allocation-failed")
        }
        Stop::Semantic(_) => ("runtime_invariant", "established-invariant-broken"),
    }
}

impl From<Fault> for RequestRefusal {
    fn from(fault: Fault) -> Self {
        Self::Invalid(fault)
    }
}

type Refusal = RequestRefusal;

/// Read and admit one settlement request against `package` (FSL FR-529,
/// FSpec FR-492 "Admission"). The package identity that fixes the relation
/// revision, and the declaration the request settles, are the checked
/// package's own; the request names the declaration by its item node.
///
/// This default reader uses [`Budget::default`]. Use
/// [`read_settlement_request_with_budget`] when settlement will use a
/// non-default caller budget.
///
/// # Errors
///
/// [`RequestRefusal`] naming the first defect in FSpec FR-492's admission
/// order. An item node that names no planner-local guarantee or composition
/// of the package is `invalid-value` at `/item/node`.
#[ix_trace_rs::string_edge]
pub fn read_settlement_request(
    package: &CheckedPackage,
    dependencies: &DependencyGraphs,
    bytes: &[u8],
    limits: &ReadLimits,
    exec: &Exec<'_>,
) -> Result<SettlementRequest, RequestRefusal> {
    read_settlement_request_with_budget(
        package,
        dependencies,
        bytes,
        limits,
        Budget::default(),
        exec,
    )
}

/// Read and admit one settlement request under the caller's fallback planner
/// budget. Pass the same budget to [`super::settle`] so admission comparisons
/// and settlement work share one `planner.max_work` cap. A request's explicit
/// `limits.max_work` takes precedence over this fallback.
#[ix_trace_rs::string_edge]
#[implements("FR-530-AC-13")]
pub fn read_settlement_request_with_budget(
    package: &CheckedPackage,
    dependencies: &DependencyGraphs,
    bytes: &[u8],
    limits: &ReadLimits,
    budget: Budget,
    exec: &Exec<'_>,
) -> Result<SettlementRequest, RequestRefusal> {
    exec.bounds()
        .poll()
        .map_err(|stop| RequestRefusal::stopped(stop, None))?;
    let document = parse_document(bytes, limits)?;
    let Value::Object(top) = &document else {
        return Err(Fault::new(Cause::MalformedJson, "").into());
    };
    let composition = top
        .get("item")
        .and_then(|item| item.get("role"))
        .and_then(Value::as_str)
        .and_then(ItemRole::parse)
        == Some(ItemRole::Composition);
    admit_header(composition, top, package.checked().package_name())?;
    let declaration = declare(package, top)?;
    let scope = held_scope(package, &declaration, dependencies);
    admit_parsed(declaration, top, scope.as_ref(), None, budget, None, exec)
}

/// Read and admit one settlement request for `declaration`.
#[cfg(test)]
#[ix_trace_rs::string_edge]
pub(crate) fn read_declared(
    declaration: &PlannerDeclaration,
    bytes: &[u8],
    limits: &ReadLimits,
) -> Result<SettlementRequest, RequestRefusal> {
    read_declared_with_budget(declaration, bytes, limits, Budget::default())
}

#[cfg(test)]
pub(crate) fn read_declared_with_budget(
    declaration: &PlannerDeclaration,
    bytes: &[u8],
    limits: &ReadLimits,
    budget: Budget,
) -> Result<SettlementRequest, RequestRefusal> {
    let document = parse_document(bytes, limits)?;
    let Value::Object(top) = &document else {
        return Err(Fault::new(Cause::MalformedJson, "").into());
    };
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    admit_parsed(declaration.clone(), top, None, None, budget, None, &exec)
}

#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn parse_document_accounted(
    bytes: &[u8],
    limits: &ReadLimits,
    context: &super::accounting::AccountingContext,
) -> Result<Value, RequestRefusal> {
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.input_bytes {
        return Err(Fault::new(Cause::InputBytesExceeded, "").into());
    }
    match super::json::parse_strict_accounted(bytes, Some(context))? {
        Parsed::Document(document) => Ok(document),
        Parsed::Malformed => Err(Fault::new(Cause::MalformedJson, "").into()),
        Parsed::Duplicate(pointer) => Err(Fault::new(Cause::DuplicateMember, pointer).into()),
    }
}

fn parse_document(bytes: &[u8], limits: &ReadLimits) -> Result<Value, Refusal> {
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.input_bytes {
        return Err(Fault::new(Cause::InputBytesExceeded, "").into());
    }
    match parse_strict(bytes) {
        Parsed::Document(document) => Ok(document),
        Parsed::Malformed => Err(Fault::new(Cause::MalformedJson, "").into()),
        Parsed::Duplicate(pointer) => Err(Fault::new(Cause::DuplicateMember, pointer).into()),
    }
}

/// Steps 1 and 2 up to the item: members and kinds, format and package.
#[ix_trace_rs::string_edge]
fn admit_header(composition: bool, top: &Map<String, Value>, package: &str) -> Result<(), Fault> {
    let optional: &[&str] = if composition {
        &["discharges", "guarantees", "limits"]
    } else {
        &["limits"]
    };
    check_members(top, "", super::ag1::required_members(composition), optional)?;
    check_shapes(top)?;
    if string(require(top, "format", "")?, "/format")? != FORMAT {
        return Err(Fault::invalid("/format".to_owned()));
    }
    if string(require(top, "package", "")?, "/package")? != package {
        return Err(Fault::invalid("/package".to_owned()));
    }
    Ok(())
}

/// The package's declaration the request's item names.
fn declare(
    package: &CheckedPackage,
    top: &Map<String, Value>,
) -> Result<PlannerDeclaration, Fault> {
    let item = object(require(top, "item", "")?, "/item")?;
    let role = string(require(item, "role", "/item")?, "/item/role")?;
    ItemRole::parse(role).ok_or_else(|| Fault::invalid("/item/role".to_owned()))?;
    let node = read_node(require(item, "node", "/item")?, "/item/node")?;
    PlannerDeclaration::from_package(package, &node)
        .map_err(|_| Fault::invalid("/item/node".to_owned()))
}

#[implements("FSpec-FR-491-AC-9")]
#[implements("FSpec-FR-492-AC-2")]
#[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-18", "FSpec-FR-492-AC-20")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn admit_parsed(
    owned_declaration: PlannerDeclaration,
    top: &Map<String, Value>,
    held: Option<&HeldScope<'_>>,
    bound_graphs: Option<&DependencyGraphs>,
    budget: Budget,
    context: Option<&super::accounting::AccountingContext>,
    exec: &Exec<'_>,
) -> Result<SettlementRequest, RequestRefusal> {
    let declaration = &owned_declaration;
    exec.bounds()
        .poll()
        .map_err(|stop| RequestRefusal::stopped(stop, None))?;
    if let Some(context) = context {
        context.json(top, "planner_request_admit")?;
    }
    // Steps 1 and 2: members, kinds, format, package, item.
    // Another rule is refused at its item, not for `documents`.
    admit_header(
        declaration.role == ItemRole::Composition
            && declaration.rule.as_deref() == Some("assume-guarantee"),
        top,
        &declaration.package,
    )?;
    let item = admit_item(declaration, top)?;
    let max_work = admit_limits(top)?;
    if !declaration.original_requests.is_empty() && bound_graphs.is_none() {
        return Err(Fault::invalid("/item/node".to_owned()).into());
    }

    // Step 3: the slots are exactly the derived slots, a held component slot
    // identity read in its structural form first.
    let slots = array(require(top, "slots", "")?, "/slots")?;
    let resolved;
    let slots = match held {
        Some(scope) => {
            resolved = resolve_held_slots(scope, declaration, slots, context)?;
            &resolved
        }
        None => {
            admit_slot_keys(declaration, slots)?;
            slots
        }
    };

    // Step 4: which slots are filled.
    admit_fill(declaration, slots)?;

    // Step 5: each premise result, then the pool.
    let mut request_slots = Vec::with_capacity(slots.len());
    for (index, (slot, derived)) in slots.iter().zip(&declaration.slots).enumerate() {
        if let Some(context) = context {
            context.json(slot, "planner_slot_admit")?;
        }
        request_slots.push(read_slot_result(
            index,
            slot,
            derived,
            declaration.original_requests.get(&index),
            bound_graphs,
            context,
            exec,
        )?);
    }
    let mut guarantees = Vec::new();
    if let Some(pool) = top.get("guarantees") {
        for (index, entry) in array(pool, "/guarantees")?.iter().enumerate() {
            if let Some(context) = context {
                context.json(entry, "planner_pool_admit")?;
            }
            let pointer = format!("/guarantees/{index}");
            let normalized;
            let entry = match bound_graphs.filter(|_| !declaration.original_requests.is_empty()) {
                Some(graphs) => {
                    normalized =
                        normalize_bound_pool_pair(declaration, entry, graphs, &pointer, context)?;
                    &normalized
                }
                None => entry,
            };
            let (mut item, entry_value, wire) = read_premise_parts(entry, &pointer, exec)?;
            for (slot, original) in &declaration.original_requests {
                let SlotKey::Item(key) = &declaration.slots[*slot].key else {
                    continue;
                };
                if item.key.claim == key.claim && item.key.kind == key.kind {
                    if entry.get("request") != Some(original) {
                        return Err(Fault::invalid(pointer.clone()).into());
                    }
                    item.key.component_package = key.component_package.clone();
                    item.key.assumptions = key.assumptions.clone();
                }
            }
            read_assumptions(entry, &pointer, false)?;
            let mut premise = PremiseResult::from_entry(item, entry_value, wire);
            premise.assumptions_used = super::ag1::read_used(entry, &pointer, None)?;
            guarantees.push(premise);
        }
    }

    // Step 6: each environment record against its member.
    for (index, (slot, derived)) in slots.iter().zip(&declaration.slots).enumerate() {
        if let Some(record) = slot.get("record") {
            let pointer = format!("/slots/{index}/record");
            let read = read_environment_record(record, &pointer)?;
            let member = match &derived.backing {
                SlotBacking::Environment { member: Some(name) } => declaration
                    .environment
                    .iter()
                    .find(|member| member.name == *name),
                _ => None,
            };
            if !member.is_some_and(|member| read.matches(member)) {
                return Err(Fault::invalid(pointer).into());
            }
            request_slots[index].fill = SlotFill::Record(read);
        }
    }

    // Step 7: each discharge entry.
    let discharges = admit_discharges(declaration, top, &request_slots, &guarantees)?;
    super::ag1::admit_peer_discharges(declaration, top)?;
    let run = super::ag1::admit_documents(declaration, top, context)?; // Step 8: `documents`.
    let (fixed_point, fixed_point_comparisons, fixed_point_exhausted) = admit_fixed_point(
        declaration,
        &guarantees,
        max_work.unwrap_or(budget.max_work),
        context,
    )?;
    Ok(SettlementRequest {
        context: context.cloned(),
        held_scope: held.map(|scope| {
            (
                scope.packages.clone(),
                scope.slots.clone(),
                scope.assumptions.clone(),
            )
        }),
        package: declaration.package.clone(),
        original_request: retain_original(top, held.is_none() && bound_graphs.is_some(), context)?,
        item,
        slots: request_slots,
        fixed_point,
        fixed_point_comparisons,
        fixed_point_exhausted,
        guarantees,
        discharges,
        max_work,
        admission_budget: budget.max_work,
        run,
        declaration: owned_declaration,
    })
}

/// Step 1's nested kind checks: the slot list, each slot, each result and
/// record, the pool and the discharges are objects and arrays, never a
/// Boolean success flag.
#[ix_trace_rs::string_edge]
fn check_shapes(top: &Map<String, Value>) -> Result<(), Fault> {
    let mut names: Vec<&String> = top.keys().collect();
    names.sort_by(|left, right| fsl_replay_base::proof_result::name_order(left, right));
    for name in names {
        let pointer = child("", name);
        let value = require(top, name, "")?;
        match name.as_str() {
            "format" | "package" => {
                string(value, &pointer)?;
            }
            "item" => check_item_shape(value)?,
            "limits" => {
                let limits = object(value, &pointer)?;
                check_members(limits, &pointer, &["max_work"], &[])?;
                let max_work = require(limits, "max_work", &pointer)?;
                if !(max_work.is_u64() || max_work.is_i64()) {
                    return Err(Fault::wrong_kind(child(&pointer, "max_work")));
                }
            }
            "slots" => {
                for (index, slot) in array(value, &pointer)?.iter().enumerate() {
                    check_slot_shape(slot, &format!("{pointer}/{index}"))?;
                }
            }
            "guarantees" => {
                for (index, entry) in array(value, &pointer)?.iter().enumerate() {
                    check_premise_result_shape(entry, &format!("{pointer}/{index}"))?;
                }
            }
            "discharges" => {
                for (index, entry) in array(value, &pointer)?.iter().enumerate() {
                    check_discharge_shape(entry, &format!("{pointer}/{index}"))?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn check_item_shape(value: &Value) -> Result<(), Fault> {
    let members = object(value, "/item")?;
    check_members(members, "/item", &["node", "role"], &[])?;
    string(require(members, "role", "/item")?, "/item/role")?;
    object(require(members, "node", "/item")?, "/item/node")?;
    Ok(())
}

fn check_slot_shape(slot: &Value, pointer: &str) -> Result<(), Fault> {
    let members = object(slot, pointer)?;
    check_members(
        members,
        pointer,
        &["identity", "role"],
        &["record", "result"],
    )?;
    string(require(members, "role", pointer)?, &child(pointer, "role"))?;
    object(
        require(members, "identity", pointer)?,
        &child(pointer, "identity"),
    )?;
    if let Some(result) = members.get("result") {
        check_premise_result_shape(result, &child(pointer, "result"))?;
    }
    if let Some(record) = members.get("record") {
        object(record, &child(pointer, "record"))?;
    }
    Ok(())
}

fn check_premise_result_shape(value: &Value, pointer: &str) -> Result<(), Fault> {
    let members = object(value, pointer)?;
    check_members(
        members,
        pointer,
        &["request", "result"],
        &["assumptions", "assumptions_used", "counterexamples"],
    )?;
    object(
        require(members, "request", pointer)?,
        &child(pointer, "request"),
    )?;
    object(
        require(members, "result", pointer)?,
        &child(pointer, "result"),
    )?;
    if let Some(counterexamples) = members.get("counterexamples") {
        object(counterexamples, &child(pointer, "counterexamples"))?;
    }
    if let Some(assumptions) = members.get("assumptions") {
        let pointer = child(pointer, "assumptions");
        for (index, name) in array(assumptions, &pointer)?.iter().enumerate() {
            string(name, &format!("{pointer}/{index}"))?;
        }
    }
    Ok(())
}

/// The names of the environment assumptions a `model-claim` result was
/// proved under: the premise result's optional `assumptions` member, absent
/// meaning none. Only a `model-claim` slot's result carries it (FSpec FR-492
/// "Slot outcome").
fn read_assumptions(
    value: &Value,
    pointer: &str,
    allowed: bool,
) -> Result<BTreeSet<String>, Fault> {
    let Some(assumptions) = value.get("assumptions") else {
        return Ok(BTreeSet::new());
    };
    let pointer = child(pointer, "assumptions");
    if !allowed {
        return Err(Fault::invalid(pointer));
    }
    let mut names = BTreeSet::new();
    for (index, name) in array(assumptions, &pointer)?.iter().enumerate() {
        let member = format!("{pointer}/{index}");
        let name = string(name, &member)?;
        if name.is_empty() || !names.insert(name.to_owned()) {
            return Err(Fault::invalid(member));
        }
    }
    Ok(names)
}

fn check_discharge_shape(value: &Value, pointer: &str) -> Result<(), Fault> {
    let members = object(value, pointer)?;
    check_members(members, pointer, &["slot"], &["environment", "guarantee"])?;
    if members.contains_key("environment") && members.contains_key("guarantee") {
        return Err(Fault::unknown(child(pointer, "guarantee")));
    }
    if !members.contains_key("environment") && !members.contains_key("guarantee") {
        return Err(Fault::missing(child(pointer, "guarantee")));
    }
    for name in ["environment", "guarantee", "slot"] {
        if let Some(index) = members.get(name) {
            if !(index.is_u64() || index.is_i64()) {
                return Err(Fault::wrong_kind(child(pointer, name)));
            }
        }
    }
    Ok(())
}

fn admit_item(
    declaration: &PlannerDeclaration,
    top: &Map<String, Value>,
) -> Result<ItemRef, Fault> {
    let item = object(require(top, "item", "")?, "/item")?;
    let role = string(require(item, "role", "/item")?, "/item/role")?;
    let role = ItemRole::parse(role).ok_or_else(|| Fault::invalid("/item/role".to_owned()))?;
    if role != declaration.role {
        return Err(Fault::invalid("/item/role".to_owned()));
    }
    let node = read_node(require(item, "node", "/item")?, "/item/node")?;
    if node != declaration.node {
        return Err(Fault::invalid("/item/node".to_owned()));
    }
    if role == ItemRole::Composition && declaration.rule.as_deref() != Some("assume-guarantee") {
        return Err(Fault::invalid("/item/role".to_owned()));
    }
    Ok(ItemRef { role, node })
}

fn admit_limits(top: &Map<String, Value>) -> Result<Option<u64>, Fault> {
    let Some(limits) = top.get("limits") else {
        return Ok(None);
    };
    let members = object(limits, "/limits")?;
    count(require(members, "max_work", "/limits")?, "/limits/max_work").map(Some)
}

#[implements("FSpec-FR-492-AC-2")]
fn admit_slot_keys(declaration: &PlannerDeclaration, slots: &[Value]) -> Result<(), Fault> {
    for (index, (slot, derived)) in slots.iter().zip(&declaration.slots).enumerate() {
        admit_slot_key(index, slot, derived)?;
    }
    admit_slot_count(declaration, slots)
}

#[implements("FSpec-FR-492-AC-2")]
fn admit_slot_key(index: usize, slot: &Value, derived: &DerivedSlot) -> Result<(), Fault> {
    let pointer = format!("/slots/{index}");
    let members = object(slot, &pointer)?;
    let role = string(
        require(members, "role", &pointer)?,
        &child(&pointer, "role"),
    )?;
    let identity = require(members, "identity", &pointer)?;
    let derived_identity = derived
        .key
        .to_wire()
        .map_err(|_| Fault::invalid(pointer.clone()))?;
    if role != derived.role.as_str()
        || super::json::canonical_text(identity) != super::json::canonical_text(&derived_identity)
    {
        return Err(Fault::invalid(pointer));
    }
    Ok(())
}

#[implements("FSpec-FR-492-AC-2")]
fn admit_slot_count(declaration: &PlannerDeclaration, slots: &[Value]) -> Result<(), Fault> {
    match slots.len().cmp(&declaration.slots.len()) {
        std::cmp::Ordering::Less => Err(Fault::invalid(format!("/slots/{}", slots.len()))),
        std::cmp::Ordering::Greater => Err(Fault::invalid(format!(
            "/slots/{}",
            declaration.slots.len()
        ))),
        std::cmp::Ordering::Equal => Ok(()),
    }
}

fn admit_fill(declaration: &PlannerDeclaration, slots: &[Value]) -> Result<(), Fault> {
    for (index, (slot, derived)) in slots.iter().zip(&declaration.slots).enumerate() {
        let members = object(slot, "")?;
        let (result, record) = (
            members.contains_key("result"),
            members.contains_key("record"),
        );
        let admitted = match &derived.backing {
            SlotBacking::Item
                if declaration.cyclic && derived.role == SlotRole::ComponentGuarantee =>
            {
                !result && !record
            }
            SlotBacking::Item => result && !record,
            SlotBacking::Environment { member: Some(_) } => record && !result,
            SlotBacking::Environment { member: None }
            | SlotBacking::PlannerLocal
            | SlotBacking::Unfilled
            | SlotBacking::Pool => !result && !record,
        };
        if !admitted {
            return Err(Fault::invalid(format!("/slots/{index}")));
        }
    }
    Ok(())
}

#[implements("FR-530-AC-12", "FR-530-AC-13")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn admit_fixed_point(
    declaration: &PlannerDeclaration,
    guarantees: &[PremiseResult],
    max_comparisons: u64,
    context: Option<&super::accounting::AccountingContext>,
) -> Result<(Option<Vec<FixedPointGroup>>, u64, bool), RequestRefusal> {
    if !declaration.cyclic {
        return Ok((None, 0, false));
    }
    let Some(profile) = declaration.composition_profile.as_ref() else {
        return Err(Fault::invalid("/item/node".to_owned()).into());
    };
    if profile.authority() != "agent-ix"
        || profile.identity() != fsl_semantics::check::GUARANTEE_POWERSET_COMPOSITION_PROFILE
    {
        return Err(Fault::invalid("/item/node".to_owned()).into());
    }
    if declaration.mismatch.is_some() {
        return Ok((Some(Vec::new()), 0, false));
    }

    let layout = source_sccs(declaration, context)?;
    // More than one selected slot can derive to the same item key. Keep the
    // authorized source-assumption sets for each normalized key so a provider
    // result for a sibling slot does not fail against the first slot examined.
    let candidate_sources = declaration
        .slots
        .iter()
        .filter(|slot| slot.role == SlotRole::ComponentGuarantee)
        .try_fold(
            BTreeMap::<String, Vec<BTreeSet<u64>>>::new(),
            |mut sources, slot| -> Result<_, RequestRefusal> {
                let SlotKey::Item(key) = &slot.key else {
                    return Err(Fault::invalid("/item/node".to_owned()).into());
                };
                let normalized = normalized_fixed_point_key(key)
                    .map_err(|_| Fault::invalid("/item/node".to_owned()))?;
                let authorized = key.assumptions.iter().copied().collect();
                sources.entry(normalized).or_default().push(authorized);
                Ok(sources)
            },
        )?;
    let mut global_proved = BTreeSet::new();
    let mut groups = Vec::with_capacity(layout.len());
    let mut comparisons = 0u64;
    let mut exhausted = false;
    for (scc, layout) in layout.into_iter().enumerate() {
        if let Some(context) = context {
            context.charge(
                1,
                (layout.slots.len() * std::mem::size_of::<usize>()) as u128,
                "planner_scc_group",
            )?;
        }
        let mut group = FixedPointGroup {
            scc,
            cyclic: layout.cyclic,
            component_guarantees: layout.slots.clone(),
            rounds: Vec::new(),
        };
        let mut local_prior = BTreeSet::new();
        let max_rounds = if layout.cyclic {
            layout.slots.len().saturating_add(1)
        } else {
            1
        };
        let mut group_terminal = false;
        for round in 0..max_rounds {
            if let Some(context) = context {
                context.charge(
                    layout.slots.len() as u128 + 1,
                    ((layout.slots.len() + local_prior.len()) * 128) as u128,
                    "planner_fixed_point_round",
                )?;
            }
            let mut results = Vec::with_capacity(layout.slots.len());
            let mut next = local_prior.clone();
            for slot_index in &layout.slots {
                let slot = declaration
                    .slots
                    .get(*slot_index)
                    .ok_or_else(|| Fault::invalid("/item/node".to_owned()))?;
                let SlotKey::Item(base) = &slot.key else {
                    return Err(Fault::invalid(format!("/slots/{slot_index}/identity")).into());
                };
                let mut proved = global_proved.clone();
                if layout.cyclic {
                    proved.extend(local_prior.iter().copied());
                }
                let expected = if layout.cyclic {
                    fixed_point_item_key(base, &proved)
                        .map_err(|_| Fault::invalid("/guarantees".to_owned()))?
                } else {
                    base.clone()
                };
                let pool_index = match find_fixed_point_result(
                    base,
                    &expected,
                    guarantees,
                    &candidate_sources,
                    &mut comparisons,
                    max_comparisons,
                    context,
                )? {
                    PoolResultSearch::Found(pool_index) => pool_index,
                    PoolResultSearch::WorkLimit => {
                        group_terminal = true;
                        exhausted = true;
                        break;
                    }
                };
                let result = guarantees
                    .get(pool_index)
                    .ok_or_else(|| Fault::invalid("/guarantees".to_owned()))?;
                results.push(FixedPointResult {
                    scc,
                    slot: *slot_index,
                    pool_index,
                });
                if ItemLabel::of(result.record.value()) == ItemLabel::Proved {
                    next.insert(*slot_index);
                }
            }
            if exhausted {
                break;
            }
            group.rounds.push(FixedPointRound {
                round,
                assumptions: local_prior.iter().copied().collect(),
                results,
            });

            // Every member has been read and validated before this precedence
            // is applied to the round.
            let round_labels = group
                .rounds
                .last()
                .into_iter()
                .flat_map(|round| &round.results)
                .filter_map(|result| guarantees.get(result.pool_index))
                .map(|result| ItemLabel::of(result.record.value()))
                .collect::<Vec<_>>();
            let refuted = super::compose::real_round(declaration, group.rounds.last(), guarantees);
            let typed_terminal = round_labels
                .iter()
                .any(|label| matches!(label, ItemLabel::Unsupported | ItemLabel::Incomplete));
            if refuted || typed_terminal {
                group_terminal = true;
                break;
            }
            if !layout.cyclic {
                if round_labels.first() == Some(&ItemLabel::Proved) {
                    global_proved.insert(layout.slots[0]);
                } else {
                    group_terminal = true;
                }
                break;
            }
            if next == local_prior {
                let complete = layout.slots.iter().all(|slot| next.contains(slot));
                group_terminal = !complete;
                if complete {
                    global_proved.extend(layout.slots.iter().copied());
                }
                break;
            }
            local_prior = next;
        }
        if group.rounds.is_empty() && !exhausted {
            return Err(Fault::invalid("/guarantees".to_owned()).into());
        }
        groups.push(group);
        if group_terminal {
            break;
        }
    }
    Ok((Some(groups), comparisons, exhausted))
}

struct SourceScc {
    slots: Vec<usize>,
    cyclic: bool,
}

#[implements("FR-530-AC-12")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn source_sccs(
    declaration: &PlannerDeclaration,
    context: Option<&super::accounting::AccountingContext>,
) -> Result<Vec<SourceScc>, RequestRefusal> {
    if let Some(context) = context {
        context.charge(
            declaration.slots.len() as u128,
            (declaration.slots.len() * 256) as u128,
            "planner_scc_layout",
        )?;
    }
    let component_slots = declaration
        .slots
        .iter()
        .enumerate()
        .filter_map(|(index, slot)| (slot.role == SlotRole::ComponentGuarantee).then_some(index))
        .collect::<Vec<_>>();
    let slot_to_row = component_slots
        .iter()
        .enumerate()
        .map(|(row, slot)| (*slot, row))
        .collect::<BTreeMap<_, _>>();
    let mut successors = vec![Vec::new(); component_slots.len()];
    for (row, slot_index) in component_slots.iter().enumerate() {
        let slot = declaration
            .slots
            .get(*slot_index)
            .ok_or_else(|| Fault::invalid("/item/node".to_owned()))?;
        let SlotKey::Item(base) = &slot.key else {
            return Err(Fault::invalid(format!("/slots/{slot_index}/identity")).into());
        };
        let assumptions = source_assumptions(base)
            .map_err(|_| Fault::invalid(format!("/slots/{slot_index}/identity")))?;
        let peers = successors
            .get_mut(row)
            .ok_or_else(|| Fault::invalid("/item/node".to_owned()))?;
        for assumption in assumptions {
            if let Some(context) = context {
                context.charge(1, 64, "planner_scc_edge")?;
            }
            let peer_row = slot_to_row
                .get(&assumption)
                .copied()
                .ok_or_else(|| Fault::invalid(format!("/slots/{slot_index}/identity")))?;
            peers.push(peer_row);
        }
        peers.sort_unstable();
        peers.dedup();
    }
    let graph_refusal = |error: fsl_semantics::check::CompositionGraphRefusal| match error {
        fsl_semantics::check::CompositionGraphRefusal::Visits { limit, locus } => {
            RequestRefusal::Visits { limit, locus }
        }
        fsl_semantics::check::CompositionGraphRefusal::Storage { stop, locus } => {
            RequestRefusal::stopped(stop, Some(locus))
        }
        _ => Fault::invalid("/item/node".to_owned()).into(),
    };
    let components = if let Some(context) = context {
        context.poll()?;
        let mut ledger = context
            .original
            .0
            .lock()
            .map_err(|_| RequestRefusal::BudgetPoisoned)?;
        context.poll()?;
        let components = composition_components(&successors, &mut ledger).map_err(graph_refusal)?;
        context.poll()?;
        components
    } else {
        let (mut ledger, _) = super::accounting::unbound_native();
        composition_components(&successors, &mut ledger).map_err(graph_refusal)?
    };
    let mut groups = components
        .into_iter()
        .map(|mut rows| {
            rows.sort_unstable();
            let slots = rows
                .iter()
                .filter_map(|row| component_slots.get(*row).copied())
                .collect::<Vec<_>>();
            let cyclic = rows.len() > 1
                || rows.first().is_some_and(|row| {
                    successors
                        .get(*row)
                        .is_some_and(|peers| peers.contains(row))
                });
            (rows, SourceScc { slots, cyclic })
        })
        .collect::<Vec<_>>();
    let mut group_of = BTreeMap::new();
    for (group_index, (rows, _)) in groups.iter().enumerate() {
        for row in rows {
            group_of.insert(*row, group_index);
        }
    }
    let mut dependencies = vec![BTreeSet::new(); groups.len()];
    for (row, peers) in successors.iter().enumerate() {
        let group = group_of[&row];
        for peer in peers {
            let dependency = group_of[peer];
            if group != dependency {
                dependencies[group].insert(dependency);
            }
        }
    }
    let mut ordered = Vec::with_capacity(groups.len());
    let mut emitted = BTreeSet::new();
    while ordered.len() < groups.len() {
        if let Some(context) = context {
            context.charge(
                groups.len() as u128,
                (groups.len() * 64) as u128,
                "planner_scc_order",
            )?;
        }
        let ready = groups
            .iter()
            .enumerate()
            .filter(|(index, _)| {
                !emitted.contains(index)
                    && dependencies[*index]
                        .iter()
                        .all(|dependency| emitted.contains(dependency))
            })
            .min_by(|(_, left), (_, right)| left.1.slots.cmp(&right.1.slots));
        let Some((index, (_, group))) = ready else {
            return Err(Fault::invalid("/item/node".to_owned()).into());
        };
        emitted.insert(index);
        ordered.push(SourceScc {
            slots: group.slots.clone(),
            cyclic: group.cyclic,
        });
    }
    groups.clear();
    Ok(ordered)
}

#[implements("FR-530-AC-12")]
fn source_assumptions(base: &ItemKey) -> Result<Vec<usize>, KeyWireError> {
    base.assumptions
        .iter()
        .map(|index| usize::try_from(*index).map_err(|_| KeyWireError))
        .collect()
}

enum PoolResultSearch {
    Found(usize),
    WorkLimit,
}

#[implements("FR-530-AC-12", "FR-530-AC-13")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn find_fixed_point_result(
    base: &ItemKey,
    expected: &ItemKey,
    guarantees: &[PremiseResult],
    candidate_sources: &BTreeMap<String, Vec<BTreeSet<u64>>>,
    comparisons: &mut u64,
    max_comparisons: u64,
    context: Option<&super::accounting::AccountingContext>,
) -> Result<PoolResultSearch, RequestRefusal> {
    let mut matched = None;
    for (pool_index, result) in guarantees.iter().enumerate() {
        if *comparisons >= max_comparisons {
            return Ok(PoolResultSearch::WorkLimit);
        }
        if let Some(context) = context {
            context.charge(1, 0, "planner_pool_comparison")?;
            if let Some(wire) = &result.wire {
                context.json(wire, "planner_pool_comparison")?;
            }
        }
        *comparisons = (*comparisons)
            .checked_add(1)
            .ok_or_else(|| Fault::invalid("/guarantees".to_owned()))?;
        validate_fixed_point_candidate(base, result.key(), candidate_sources, pool_index)?;
        if result.key() == expected && matched.replace(pool_index).is_some() {
            return Err(Fault::invalid(format!("/guarantees/{pool_index}")).into());
        }
    }
    matched
        .map(PoolResultSearch::Found)
        .ok_or_else(|| Fault::invalid("/guarantees".to_owned()).into())
}

#[implements("FR-530-AC-12")]
fn fixed_point_item_key(base: &ItemKey, prior: &BTreeSet<usize>) -> Result<ItemKey, KeyWireError> {
    let mut expected = base.clone();
    expected.assumptions = base
        .assumptions
        .iter()
        .copied()
        .filter(|index| usize::try_from(*index).is_ok_and(|index| prior.contains(&index)))
        .collect::<Vec<_>>();
    Ok(expected)
}

#[implements("FR-530-AC-12")]
fn validate_fixed_point_candidate(
    base: &ItemKey,
    candidate: &ItemKey,
    candidate_sources: &BTreeMap<String, Vec<BTreeSet<u64>>>,
    pool_index: usize,
) -> Result<(), Fault> {
    if candidate.claim != base.claim || candidate.kind != base.kind {
        return Ok(());
    }
    let pointer = format!("/guarantees/{pool_index}/request");
    let actual = candidate
        .assumptions
        .iter()
        .copied()
        .collect::<BTreeSet<_>>();
    let normalized =
        normalized_fixed_point_key(candidate).map_err(|_| Fault::invalid(pointer.clone()))?;
    let Some(authorized_sets) = candidate_sources.get(&normalized) else {
        return Err(Fault::invalid(pointer));
    };
    if authorized_sets
        .iter()
        .any(|authorized| actual.is_subset(authorized))
    {
        Ok(())
    } else {
        Err(Fault::invalid(format!("{pointer}/assumptions")))
    }
}

#[implements("FR-530-AC-12")]
fn normalized_fixed_point_key(key: &ItemKey) -> Result<String, KeyWireError> {
    let mut normalized = key.clone();
    normalized.assumptions.clear();
    Ok(super::json::canonical_text(&normalized.to_wire()?))
}

/// A slot's premise result, read and matched against the slot key.
#[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-18")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn read_slot_result(
    index: usize,
    slot: &Value,
    derived: &DerivedSlot,
    original_request: Option<&Value>,
    bound_graphs: Option<&DependencyGraphs>,
    context: Option<&super::accounting::AccountingContext>,
    exec: &Exec<'_>,
) -> Result<RequestSlot, Refusal> {
    let fill = match slot.get("result") {
        None => SlotFill::Unfilled,
        Some(result) => {
            let pointer = format!("/slots/{index}/result");
            let normalized;
            let result = match (bound_graphs, original_request) {
                (Some(graphs), Some(original)) => {
                    normalized = normalize_bound_pair(
                        result,
                        original,
                        original_component_graph(derived, graphs, &pointer)?,
                        &pointer,
                        context,
                    )?;
                    &normalized
                }
                _ => result,
            };
            let (mut item, entry, wire) = read_premise_parts(result, &pointer, exec)?;
            if let SlotKey::Item(key) = &derived.key {
                if item.key.component_package.is_some()
                    && (item.key.component_package != key.component_package
                        || item.key.assumptions != key.assumptions)
                {
                    return Err(Fault::invalid(pointer).into());
                }
                item.key.component_package = key.component_package.clone();
                item.key.assumptions = key.assumptions.clone();
            }
            if original_request.is_some_and(|original| result.get("request") != Some(original)) {
                return Err(Fault::invalid(pointer).into());
            }
            if SlotKey::Item(item.key.clone()) != derived.key {
                return Err(Fault::invalid(pointer).into());
            }
            let assumptions =
                read_assumptions(result, &pointer, derived.role == SlotRole::ModelClaim)?;
            let mut premise = PremiseResult::from_entry(item, entry, wire);
            premise.model_claim_assumptions = assumptions;
            premise.assumptions_used = super::ag1::read_used(result, &pointer, Some(derived))?;
            SlotFill::Result(Box::new(premise))
        }
    };
    Ok(RequestSlot {
        role: derived.role,
        fill,
    })
}

/// Read a premise result `{request, result}` with FR-331's strict readers.
#[ix_trace_rs::string_edge]
#[implements("FR-530-AC-12")]
#[implements("FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
pub(super) fn read_premise_parts(
    value: &Value,
    pointer: &str,
    exec: &Exec<'_>,
) -> Result<(PremiseItem, ResultEntry, Value), RequestRefusal> {
    exec.bounds()
        .poll()
        .map_err(|stop| Refusal::stopped(stop, None))?;
    let members = object(value, pointer)?;
    let request_pointer = child(pointer, "request");
    let item = read_premise_item(require(members, "request", pointer)?)
        .map_err(|fault| fault.under(&request_pointer))?;
    let entry_pointer = child(pointer, "result");
    let entry_value = require(members, "result", pointer)?;
    // FR-331 assigns plugin origin by trusted certification alone.
    // A self-declared backend label grants no authority.
    let origin = match entry_value.get("certification").and_then(Value::as_str) {
        Some("trusted") => ProviderParty::ThirdParty,
        _ => ProviderParty::FirstParty,
    };
    let entry = read_result_entry(
        entry_value,
        usize::try_from(item.request_index).unwrap_or(0),
        origin,
        exec,
    )
    .map_err(|stop| Refusal::stopped(stop, None))?
    .map_err(|refusal| Refusal::Entry {
        pointer: entry_pointer.clone(),
        refusal: Box::new(refusal),
    })?;
    if entry.request_index != item.request_index {
        return Err(Fault::invalid(child(&entry_pointer, "request_index")).into());
    }
    if entry.kind != item.key.kind {
        return Err(Fault::invalid(child(&entry_pointer, "kind")).into());
    }
    super::item::bind_search(&members["request"], &item, &entry, pointer)?;
    let refuted = matches!(entry.record.value(), TerminalValue::Refuted);
    if refuted != members.contains_key("counterexamples") {
        return Err(Fault::invalid(child(pointer, "counterexamples")).into());
    }
    Ok((item, entry, value.clone()))
}

#[ix_trace_rs::string_edge]
fn read_environment_record(value: &Value, pointer: &str) -> Result<EnvironmentRecord, Fault> {
    let members = object(value, pointer)?;
    check_members(members, pointer, &["name", "supplier", "supplies"], &[])?;
    let text = |name: &str| -> Result<String, Fault> {
        let member_pointer = child(pointer, name);
        let text = string(require(members, name, pointer)?, &member_pointer)?;
        if text.is_empty() {
            return Err(Fault::invalid(member_pointer));
        }
        Ok(text.to_owned())
    };
    let name = text("name")?;
    let supplier = text("supplier")?;
    let supplies_pointer = child(pointer, "supplies");
    let supplies = object(require(members, "supplies", pointer)?, &supplies_pointer)?;
    let supplies = if let Some(fairness) = supplies.get("fairness") {
        if supplies.len() != 1 {
            return Err(Fault::unknown(supplies_pointer));
        }
        read_scheduling(fairness, &child(&supplies_pointer, "fairness"))?
    } else if let Some(node) = supplies.get("assumption") {
        if supplies.len() != 1 {
            return Err(Fault::unknown(supplies_pointer));
        }
        RecordSupplies::Assumption(read_node(node, &child(&supplies_pointer, "assumption"))?)
    } else {
        return Err(Fault::missing(child(&supplies_pointer, "fairness")));
    };
    Ok(EnvironmentRecord {
        name,
        supplier,
        supplies,
    })
}

#[ix_trace_rs::string_edge]
fn read_scheduling(value: &Value, pointer: &str) -> Result<RecordSupplies, Fault> {
    let members = object(value, pointer)?;
    check_members(
        members,
        pointer,
        &["context", "granularity", "kind", "operation"],
        &[],
    )?;
    let kind_pointer = child(pointer, "kind");
    let kind = match string(require(members, "kind", pointer)?, &kind_pointer)? {
        "weak" => FairnessKind::Weak,
        "strong" => FairnessKind::Strong,
        _ => return Err(Fault::invalid(kind_pointer)),
    };
    let granularity_pointer = child(pointer, "granularity");
    let granularity = match string(
        require(members, "granularity", pointer)?,
        &granularity_pointer,
    )? {
        "whole" => FairnessGranularity::Whole,
        "each" => FairnessGranularity::Each,
        _ => return Err(Fault::invalid(granularity_pointer)),
    };
    let context = read_node(
        require(members, "context", pointer)?,
        &child(pointer, "context"),
    )?;
    let operation_pointer = child(pointer, "operation");
    let operation = string(require(members, "operation", pointer)?, &operation_pointer)?;
    if operation.is_empty() {
        return Err(Fault::invalid(operation_pointer));
    }
    Ok(RecordSupplies::Fairness {
        kind,
        granularity,
        context,
        operation: operation.to_owned(),
    })
}

/// Step 7: each `discharges` entry names a `rely` or `liveness-dependency`
/// slot, and a pool entry about the slot's subject or a filled environment
/// slot.
fn admit_discharges(
    declaration: &PlannerDeclaration,
    top: &Map<String, Value>,
    slots: &[RequestSlot],
    pool: &[PremiseResult],
) -> Result<Vec<Discharge>, Fault> {
    let Some(entries) = top.get("discharges") else {
        return Ok(Vec::new());
    };
    let mut discharges = Vec::new();
    for (index, entry) in array(entries, "/discharges")?.iter().enumerate() {
        let pointer = format!("/discharges/{index}");
        let members = object(entry, &pointer)?;
        let index_of = |name: &str| -> Result<Option<usize>, Fault> {
            members
                .get(name)
                .map(|value| {
                    let at = count(value, &child(&pointer, name))?;
                    usize::try_from(at).map_err(|_| Fault::invalid(pointer.clone()))
                })
                .transpose()
        };
        let slot = index_of("slot")?.ok_or_else(|| Fault::missing(child(&pointer, "slot")))?;
        let derived = declaration
            .slots
            .get(slot)
            .filter(|derived| matches!(derived.role, SlotRole::Rely | SlotRole::LivenessDependency))
            .ok_or_else(|| Fault::invalid(pointer.clone()))?;
        let by = if let Some(guarantee) = index_of("guarantee")? {
            let entry = pool
                .get(guarantee)
                .ok_or_else(|| Fault::invalid(pointer.clone()))?;
            let subject = entry
                .item
                .key
                .temporal
                .as_ref()
                .map(|temporal| &temporal.subject);
            if derived.premise_subject.as_ref() != subject {
                return Err(Fault::invalid(pointer));
            }
            Discharger::Guarantee(guarantee)
        } else {
            let environment = index_of("environment")?
                .ok_or_else(|| Fault::missing(child(&pointer, "guarantee")))?;
            let filled = slots.get(environment).is_some_and(|candidate| {
                candidate.role == SlotRole::Environment
                    && matches!(candidate.fill, SlotFill::Record(_))
            });
            if !filled {
                return Err(Fault::invalid(pointer));
            }
            Discharger::Environment(environment)
        };
        discharges.push(Discharge { slot, by });
    }
    Ok(discharges)
}

/// The graphs of the admitted packages of a checked package's dependency
/// closure, by package identity: the graphs the node ids of a composition's
/// component slots resolve against (FSpec FR-492 "Inputs", FR-322 "Scope").
pub type DependencyGraphs = BTreeMap<String, WireGraph>;

/// Why the graphs of a package's dependency closure could not be built.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DependencyGraphsRefusal {
    /// A dependency did not emit; the emit limit is
    /// [`fsl_package_base::EmitRefusal::OutputLimit`].
    #[error("the dependency {package} did not emit: {refusal}")]
    Emission {
        /// The dependency's package identity.
        package: String,
        /// Why it did not emit.
        refusal: Box<fsl_package_base::EmitRefusal>,
    },
    /// A dependency's emission holds no readable `semantic_graph`.
    #[error("the dependency {package} holds no readable graph: {message}")]
    Unreadable {
        /// The dependency's package identity.
        package: String,
        /// The reader's message.
        message: String,
    },
    /// The original operation's bounds, storage owner or cancellation
    /// stopped reading a dependency's graph.
    #[error("reading the dependency {package}'s graph stopped: {stop:?}")]
    Stopped {
        /// The dependency's package identity.
        package: String,
        /// The kernel stop, as it arose.
        stop: filament_exact::Stop,
    },
}

/// The graphs of `package`'s dependency closure, each emitted under its own
/// `emit` limit (`emit.output_bytes`), never the request's `input_bytes`, and
/// read under the original operation's storage owner, identity ceiling and
/// cancellation.
///
/// # Errors
///
/// [`DependencyGraphsRefusal`] for the first dependency that has no graph, or
/// [`DependencyGraphsRefusal::Stopped`] when reading one stopped.
pub fn dependency_graphs(
    package: &CheckedPackage,
    emit: fsl_package_base::EmitLimits,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
) -> Result<DependencyGraphs, DependencyGraphsRefusal> {
    let mut graphs = DependencyGraphs::new();
    let request = fsl_package::EmitRequest::new(emit);
    for (identity, dependency) in package.dependencies() {
        let name = dependency.checked().package_name().to_owned();
        let linked = fsl_package::emit(package, &request.linked(identity))
            .unwrap_or_else(|| fsl_package::emit(dependency, &request));
        let emission = linked.map_err(|refusal| DependencyGraphsRefusal::Emission {
            package: name.clone(),
            refusal: Box::new(refusal),
        })?;
        let graph = read_context_dependency_graph(emission.package().bytes(), original, cancel)
            .map_err(|refusal| match refusal {
                RequestRefusal::Cancelled(cause) => DependencyGraphsRefusal::Stopped {
                    package: name.clone(),
                    stop: filament_exact::Stop::Cancelled { cause },
                },
                RequestRefusal::Stopped { stop, .. } => DependencyGraphsRefusal::Stopped {
                    package: name.clone(),
                    stop,
                },
                other => DependencyGraphsRefusal::Unreadable {
                    package: name.clone(),
                    message: other.to_string(),
                },
            })?;
        graphs.insert(name, graph);
    }
    Ok(graphs)
}

/// What a request's held component slot identities resolve against.
struct HeldScope<'a> {
    packages: ComponentPackages,
    slots: Vec<CompositionSlot>,
    assumptions: Vec<Vec<usize>>,
    graphs: &'a DependencyGraphs,
}

/// The scope of the composition `declaration` names in `package`, when it
/// names one.
#[implements("FR-530-AC-10")]
fn held_scope<'a>(
    package: &CheckedPackage,
    declaration: &PlannerDeclaration,
    graphs: &'a DependencyGraphs,
) -> Option<HeldScope<'a>> {
    let composition = package
        .checker_record()
        .compositions()
        .iter()
        .find(|composition| composition.node() == declaration.node())?;
    let item = composition.item();
    Some(HeldScope {
        packages: composition.component_packages(),
        slots: item.premises,
        assumptions: item.assumptions,
        graphs,
    })
}

/// FSpec FR-322 "Scope", FR-492 "Request": the `identity` of a
/// `component-guarantee` slot holds its node ids as index segments of the
/// graph of the package of the slot's component, a dependency of the checked
/// package; its `assumptions` stays the declaration-derived peer slot vector. Write
/// each such identity in its structural form, so that step 3 compares the form
/// the declaration derives.
///
/// # Errors
///
/// `invalid-value` at `/slots/{i}` (as step 3 refuses a slot that is not the
/// derived one) for an identity of another package than its component's,
/// whose component package has no graph among `graphs`, or whose ids do not
/// resolve in it.
#[implements("FR-530-AC-8", "FR-530-AC-10")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
#[implements("FSpec-FR-492-AC-2")]
fn resolve_held_slots(
    scope: &HeldScope<'_>,
    declaration: &PlannerDeclaration,
    slots: &[Value],
    context: Option<&super::accounting::AccountingContext>,
) -> Result<Vec<Value>, RequestRefusal> {
    if let Some(context) = context {
        context.json(slots, "planner_held_slot_copy")?;
    }
    use fsl_package_base::wire_id::{
        check_component_key_package, component_key_structural_accounted, key_holds_index_segment,
    };
    let mut resolved = slots.to_vec();
    let mut assumed = scope.assumptions.iter();
    for (at, slot) in resolved.iter_mut().enumerate() {
        let pointer = format!("/slots/{at}");
        if let Some(context) = context {
            context.json(slot, "planner_held_slot")?;
        }
        let Some(derived) = scope.slots.get(at) else {
            if let Some(derived) = declaration.slots.get(at) {
                admit_slot_key(at, slot, derived)?;
            }
            continue;
        };
        let expected = if derived.role == fsl_semantics::check::SlotRole::ComponentGuarantee {
            Some(
                assumed
                    .next()
                    .ok_or_else(|| Fault::invalid(pointer.clone()))?,
            )
        } else {
            None
        };
        if let Some(identity) = slot
            .as_object_mut()
            .filter(|slot| {
                slot.get("role").and_then(Value::as_str)
                    == Some(SlotRole::ComponentGuarantee.as_str())
            })
            .and_then(|slot| slot.get_mut("identity"))
        {
            let package = derived
                .guarantee
                .as_ref()
                .and_then(|clause| scope.packages.of_component(&clause.component));
            check_component_key_package(package, identity)
                .map_err(|_| Fault::invalid(pointer.clone()))?;
            let Some(package) = package else {
                return Err(Fault::invalid(pointer).into());
            };
            if key_holds_index_segment(identity) {
                let graph = scope
                    .graphs
                    .get(package)
                    .ok_or_else(|| Fault::invalid(pointer.clone()))?;
                *identity = match context {
                    Some(context) => context.component_key(
                        graph,
                        Some(package),
                        identity,
                        expected.map_or(&[], Vec::as_slice),
                        &pointer,
                    )?,
                    None => {
                        let (native, limits) = super::accounting::unbound_native();
                        component_key_structural_accounted(
                            graph,
                            Some(package),
                            identity,
                            expected.map_or(&[], Vec::as_slice),
                            &native,
                            limits,
                            native.bounds().cancel(),
                        )
                        .map_err(|error| {
                            AccountingContext::graph_error(error, &pointer, limits.input_bytes)
                        })?
                    }
                };
            }
        }
        if let Some(derived) = declaration.slots.get(at) {
            admit_slot_key(at, slot, derived)?;
        }
    }
    admit_slot_count(declaration, &resolved)?;
    Ok(resolved)
}

#[cfg(test)]
mod original_context_tests {
    use super::super::admitted_fixture::{AdmittedCompositionFixture, CompositionCase};
    use super::super::tests::proved_entry;
    use super::super::PlannerValue;
    use super::*;
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_replay_base::proof_result::CertificationPolicy;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn ledger() -> NativeJoinBudget {
        NativeJoinBudget::new(100_000_000, 100_000_000)
    }

    /// The fixture package's dependency graphs, read under a test root
    /// reference context.
    fn graphs_of(fixture: &AdmittedCompositionFixture) -> DependencyGraphs {
        let original = (
            std::sync::Arc::new(std::sync::Mutex::new(ledger())),
            IdentityLimits::default(),
        );
        dependency_graphs(
            &fixture.source,
            fsl_package_base::EmitLimits::fixture(),
            &original,
            &filament_exact::Cancel::new(),
        )
        .expect("original dependency graphs")
    }

    fn source_declaration(fixture: &AdmittedCompositionFixture) -> PlannerDeclaration {
        let node = fixture
            .source
            .checker_record()
            .compositions()
            .iter()
            .find(|composition| composition.name() == "Sys")
            .expect("authored Sys")
            .node();
        PlannerDeclaration::from_package(&fixture.source, node).expect("actual source declaration")
    }

    fn original_requests(declaration: &PlannerDeclaration) -> Vec<Value> {
        declaration
            .slots
            .iter()
            .enumerate()
            .filter_map(|(index, slot)| {
                let SlotKey::Item(key) = &slot.key else {
                    return None;
                };
                let mut request = key.to_wire().expect("checked key");
                let members = request.as_object_mut().expect("item");
                members.remove("component_package");
                members.remove("assumptions");
                request["request_index"] = json!(index);
                request["candidates"] = json!({"type":"set","backends":["local"]});
                request["options"] = json!({"depth":7});
                request["temporal"]["limits"] = json!({"max_states":17});
                request["temporal"]["subject"]["initial_states"] = json!([
                    {"authority":"test","identity":"snapshot-original"}
                ]);
                request["temporal"]["subject"]["universes"] = json!([
                    {"authority":"test","identity":"universe-original"}
                ]);
                request["temporal"]["subject"]
                    .as_object_mut()
                    .expect("native subject")
                    .remove("identity");
                Some(request)
            })
            .collect()
    }

    fn full_request(declaration: &PlannerDeclaration) -> Value {
        let pair = |index: usize, key: &ItemKey| {
            json!({
                "request": declaration.public_original_requests[&index],
                "result": proved_entry(key, index),
            })
        };
        let slots = declaration
            .slots
            .iter()
            .enumerate()
            .map(|(index, slot)| {
                let mut wire =
                    json!({"role":slot.role.as_str(),"identity":slot.key.to_wire().expect("key")});
                if let SlotKey::Item(key) = &slot.key {
                    wire["result"] = pair(index, key);
                }
                wire
            })
            .collect::<Vec<_>>();
        let pool = declaration
            .slots
            .iter()
            .enumerate()
            .filter_map(|(index, slot)| match &slot.key {
                SlotKey::Item(key) => Some(pair(index, key)),
                SlotKey::Local(_) => None,
            })
            .collect::<Vec<_>>();
        json!({"format":FORMAT,"package":declaration.package,
            "item":{"role":"composition","node":super::super::tests::node_key_json(&declaration.node)},
            "slots":slots,"guarantees":pool,"documents":super::super::ag1::tests::documents_for(declaration)})
    }

    #[trace("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-18")]
    #[test]
    fn source_and_admitted_settlement_retain_full_original_context_and_held_keys() {
        let fixture = AdmittedCompositionFixture::new(CompositionCase::Acyclic);
        let graphs = graphs_of(&fixture);
        let mut native = ledger();
        let mut source = source_declaration(&fixture);
        let originals = original_requests(&source);
        assert!(originals
            .iter()
            .all(|request| request["temporal"]["subject"].get("identity").is_none()));
        source
            .bind_original_requests(
                &originals,
                &graphs,
                &mut native,
                IdentityLimits::default(),
                &filament_exact::Cancel::new(),
            )
            .expect("original source binding");
        let bare = fixture.bare(&mut native).expect("actual admitted owner");
        let mut admitted =
            PlannerDeclaration::from_admitted_node(&bare, source.node(), &mut native)
                .expect("actual admitted declaration");
        admitted
            .bind_original_requests(
                &originals,
                &graphs,
                &mut native,
                IdentityLimits::default(),
                &filament_exact::Cancel::new(),
            )
            .expect("original package binding");
        assert_eq!(
            source
                .slots
                .iter()
                .map(|slot| &slot.key)
                .collect::<Vec<_>>(),
            admitted
                .slots
                .iter()
                .map(|slot| &slot.key)
                .collect::<Vec<_>>()
        );
        let request = full_request(&source);
        let structural = serde_json::to_vec(&request).expect("request bytes");
        let mut held = request.clone();
        let held_native = NativeJoinBudget::new(10_000_000, 10_000_000);
        let held_identity = IdentityLimits::default();
        let held_cancel = filament_exact::Cancel::new();
        for (index, slot) in source.slots.iter().enumerate() {
            let SlotKey::Item(key) = &slot.key else {
                continue;
            };
            let package = key
                .component_package
                .as_ref()
                .expect("checked component owner");
            held["slots"][index]["identity"] = fsl_package_base::wire_id::component_key_held(
                &graphs[package],
                &key.to_wire().expect("key"),
                &source_assumptions(key).expect("slot indices"),
                &held_native,
                held_identity,
                &held_cancel,
            )
            .expect("held original component key");
            assert!(held["slots"][index]["identity"]["temporal"]["subject"]
                .get("assumptions")
                .is_none());
        }
        let held = serde_json::to_vec(&held).expect("held request bytes");
        let original = (
            std::sync::Arc::new(std::sync::Mutex::new(native)),
            IdentityLimits::default(),
        );
        for bytes in [&structural, &held] {
            let source_request = SettlementRequest::read_bound_source(
                &fixture.source,
                &graphs,
                source.clone(),
                bytes,
                &ReadLimits::default(),
                Budget::default(),
                AccountingContext::new(&original, &filament_exact::Cancel::new()),
            )
            .expect("source bound admission");
            let admitted_request = SettlementRequest::read_bound_admitted(
                &bare,
                &graphs,
                admitted.clone(),
                bytes,
                &ReadLimits::default(),
                Budget::default(),
                AccountingContext::new(&original, &filament_exact::Cancel::new()),
            )
            .expect("package bound admission");
            for request in [&source_request, &admitted_request] {
                let result = request
                    .settle_bound(Budget::default(), CertificationPolicy::AdmitAny)
                    .expect("retained declaration settlement");
                assert_eq!(result.value, PlannerValue::Proved);
                assert!(result
                    .discharge
                    .as_ref()
                    .expect("discharge record")
                    .entries
                    .iter()
                    .any(|entry| entry.role == SlotRole::Rely));
            }
        }
    }

    #[trace("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-18")]
    #[test]
    fn bound_premises_refuse_changed_settings_references_and_component_metadata() {
        let fixture = AdmittedCompositionFixture::new(CompositionCase::Acyclic);
        let graphs = graphs_of(&fixture);
        let mut declaration = source_declaration(&fixture);
        let mut native = ledger();
        let originals = original_requests(&declaration);
        declaration
            .bind_original_requests(
                &originals,
                &graphs,
                &mut native,
                IdentityLimits::default(),
                &filament_exact::Cancel::new(),
            )
            .expect("original binding");
        let original = (
            std::sync::Arc::new(std::sync::Mutex::new(native)),
            IdentityLimits::default(),
        );
        let request = full_request(&declaration);
        let index = declaration
            .original_requests
            .keys()
            .copied()
            .next()
            .expect("component slot");
        let read = |value: &Value| {
            SettlementRequest::read_bound_source(
                &fixture.source,
                &graphs,
                declaration.clone(),
                &serde_json::to_vec(value).expect("bytes"),
                &ReadLimits::default(),
                Budget::default(),
                AccountingContext::new(&original, &filament_exact::Cancel::new()),
            )
        };
        for (pointer, value) in [
            ("/options/depth", json!(8)),
            ("/temporal/limits/max_states", json!(18)),
            (
                "/temporal/subject/initial_states/0/identity",
                json!("snapshot-foreign"),
            ),
            (
                "/temporal/subject/initial_states/0/authority",
                json!("foreign-authority"),
            ),
            (
                "/temporal/subject/universes/0/identity",
                json!("universe-foreign"),
            ),
            ("/temporal/subject/proof_bounds", json!([{"max_depth":3}])),
        ] {
            let mut changed = request.clone();
            *changed["slots"][index]["result"]["request"]
                .pointer_mut(pointer)
                .expect("original member") = value;
            let refusal = read(&changed).expect_err("changed original request");
            assert_eq!(refusal.pointer(), format!("/slots/{index}/result"));
        }
        let mut foreign = request.clone();
        foreign["slots"][index]["identity"]["component_package"] = json!("foreign/component");
        assert_eq!(
            read(&foreign).expect_err("foreign owner").pointer(),
            format!("/slots/{index}")
        );
        let mut peers = request.clone();
        peers["slots"][index]["identity"]["assumptions"] = json!([999]);
        assert_eq!(
            read(&peers).expect_err("unauthorized peer").pointer(),
            format!("/slots/{index}")
        );
        let assumed = declaration
            .slots
            .iter()
            .enumerate()
            .find_map(|(index, slot)| match &slot.key {
                SlotKey::Item(key) if !key.assumptions.is_empty() => Some(index),
                _ => None,
            })
            .expect("authored dependency has a peer assumption");
        let mut unassumed = request.clone();
        unassumed["slots"][assumed]["identity"]["assumptions"] = json!([]);
        assert_eq!(
            read(&unassumed)
                .expect_err("missing authorized peer")
                .pointer(),
            format!("/slots/{assumed}")
        );
        let mut ambiguous = originals.clone();
        let mut other_binding = ambiguous[0].clone();
        other_binding["temporal"]["subject"]["initial_states"][0]["identity"] =
            json!("other-component-binding");
        ambiguous.push(other_binding);
        assert_eq!(
            source_declaration(&fixture)
                .bind_original_requests(
                    &ambiguous,
                    &graphs,
                    &mut ledger(),
                    IdentityLimits::default(),
                    &filament_exact::Cancel::new()
                )
                .expect_err("a component occurrence needs one original binding")
                .pointer(),
            format!("/slots/{index}")
        );
        let mut pool = request.clone();
        pool["guarantees"][0]["request"]["options"]["depth"] = json!(8);
        assert_eq!(
            read(&pool).expect_err("changed pool settings").pointer(),
            "/guarantees/0"
        );
        let mut duplicate = request.clone();
        let reference = duplicate["slots"][index]["result"]["request"]["temporal"]["subject"]
            ["initial_states"][0]
            .clone();
        duplicate["slots"][index]["result"]["request"]["temporal"]["subject"]["initial_states"]
            .as_array_mut()
            .unwrap()
            .push(reference);
        assert_eq!(
            read(&duplicate)
                .expect_err("an extra duplicate reference changes the complete original request")
                .pointer(),
            format!("/slots/{index}/result")
        );
        let mut authority = request.clone();
        authority["guarantees"][0]["request"]["temporal"]["subject"]["initial_states"][0]
            ["authority"] = json!("foreign-authority");
        assert_eq!(
            read(&authority)
                .expect_err("the pool retains original document authority")
                .pointer(),
            "/guarantees/0"
        );
        let mut foreign_pool = request.clone();
        foreign_pool["guarantees"][0]["request"]["claim"]["node"]["package"] =
            json!("foreign/component");
        assert_eq!(
            read(&foreign_pool)
                .expect_err("the pool cannot select an owner from its own node package")
                .pointer(),
            "/guarantees/0"
        );
        let no_owner = SettlementRequest::read_bound_source(
            &fixture.source,
            &DependencyGraphs::new(),
            declaration.clone(),
            &serde_json::to_vec(&request).unwrap(),
            &ReadLimits::default(),
            Budget::default(),
            AccountingContext::new(&original, &filament_exact::Cancel::new()),
        )
        .expect_err(
            "bound requests cannot fall back to the root graph when the component owner is absent",
        );
        assert_eq!(no_owner.pointer(), format!("/slots/{index}/result"));
    }

    #[trace("FSpec-FR-492-AC-19")]
    #[test]
    fn original_stop_and_identity_ceiling_are_preserved() {
        let fixture = AdmittedCompositionFixture::new(CompositionCase::Acyclic);
        let graphs = graphs_of(&fixture);
        let declaration = source_declaration(&fixture);
        let originals = original_requests(&declaration);
        // A cancelled original operation stops the binding with its cause,
        // and stays stopped on a second binding.
        let cancel = filament_exact::Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Deadline);
        for _ in 0..2 {
            let error = declaration
                .clone()
                .bind_original_requests(
                    &originals,
                    &graphs,
                    &ledger(),
                    IdentityLimits::default(),
                    &cancel,
                )
                .expect_err("cancelled original operation");
            assert!(
                matches!(
                    error,
                    RequestRefusal::Cancelled(filament_exact::CancelCause::Deadline)
                ),
                "{error:?}"
            );
        }
        let error = declaration
            .clone()
            .bind_original_requests(
                &originals,
                &graphs,
                &mut ledger(),
                IdentityLimits::default().with_input_bytes(1),
                &filament_exact::Cancel::new(),
            )
            .expect_err("original identity ceiling");
        assert!(matches!(
            error,
            RequestRefusal::IdentityLimit {
                configured_bound: 1
            }
        ));
        let mut paid = ledger();
        declaration
            .clone()
            .bind_original_requests(
                &originals,
                &graphs,
                &mut paid,
                IdentityLimits::default(),
                &filament_exact::Cancel::new(),
            )
            .expect("bound original requests");
    }
}

#[cfg(test)]
mod held_slot_tests {
    //! FSpec FR-322 "Scope", FR-492 "Admission": a held `component-guarantee`
    //! slot identity is read in its structural form at step 3, after the
    //! step 1 shape checks.

    use filament_semantic_value::{identity_limits::IdentityLimits, provenance::OccurrenceKey};
    use fsl_foundation::node_wire::node_key_from_json;
    use fsl_semantics::check::{
        ClauseRef, CompositionSlot, SlotBacking as SemBacking, SlotRole as SemRole,
    };
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    use super::super::key::{ClaimKind, ExtentClass, TemporalItemKind, TemporalKey};
    use super::super::tests::{item_json, proved_entry, slot as derived_slot, PACKAGE};
    use super::*;

    const PRODUCER: &str = "producer@1";
    const CONSUMER: &str = "consumer@1";

    /// `label` of `package`, wrapped: an id with one operand segment.
    fn wrapped(package: &str, label: &str) -> Value {
        json!({"package": package, "ordinal": 0, "path": [
            "wrap", {"package": package, "path": [label], "ordinal": 0}]})
    }

    /// The graph of `package`: `label`, then its wrapper holding `{"node": 0}`.
    fn graph(package: &str, label: &str) -> WireGraph {
        let (bounds, storage) = super::super::test_values::wire();
        WireGraph::of_package_value(
            &json!({"semantic_graph": {"nodes": [
                {"node_id": {"package": package, "path": [label], "ordinal": 0}},
                {"node_id": {"package": package, "path": ["wrap", {"node": 0}], "ordinal": 0}}
            ]}}),
            bounds,
            storage,
        )
        .expect("a graph")
    }

    fn key(package: &str, label: &str) -> ItemKey {
        let (bounds, storage) = super::super::test_values::wire();
        let node =
            node_key_from_json(&wrapped(package, label), bounds, storage).expect("a node key");
        ItemKey {
            component_package: Some(package.to_owned()),
            assumptions: Vec::new(),
            claim: OccurrenceKey::new(node, super::super::test_values::origin("claim", 0)),
            kind: ClaimKind::TemporalSatisfaction,
            temporal: Some(TemporalKey {
                subject: super::super::json::canonical_text(
                    &json!({"identity": format!("{package} using Model")}),
                ),
                item_kind: TemporalItemKind::Formula,
                fairness: Vec::new(),
                stutter_closure: true,
            }),
            correspondence: None,
            premises: Vec::new(),
            extent: ExtentClass::Unbounded,
        }
    }

    fn declaration() -> PlannerDeclaration {
        let slot = |package, label, start| {
            derived_slot(
                SlotRole::ComponentGuarantee,
                SlotKey::Item(key(package, label)),
                SlotBacking::Item,
                start,
            )
        };
        PlannerDeclaration {
            original_requests: Default::default(),
            public_original_requests: Default::default(),
            role: ItemRole::Composition,
            node: super::super::tests::node("S"),
            package: PACKAGE.to_owned(),
            rule: Some("assume-guarantee".to_owned()),
            composition_profile: None,
            cyclic: false,
            cycle_guarantees: Vec::new(),
            cycle_guarantee_slots: Vec::new(),
            clause: None,
            relation_sources: Vec::new(),
            relation_node: None,
            environment: Vec::new(),
            mismatch: None,
            contracts: Default::default(),
            slots: vec![slot(PRODUCER, "Sends", 0), slot(CONSUMER, "Done", 10)],
            supplies: Vec::new(),
        }
    }

    fn clause_slot(index: usize, component: &str, package: &str, label: &str) -> CompositionSlot {
        CompositionSlot {
            index,
            role: SemRole::ComponentGuarantee,
            backing: SemBacking::Item,
            key: None,
            guarantee: Some(ClauseRef {
                component: component.to_owned(),
                name: label.to_owned(),
                node: super::super::tests::node_in(package, label),
            }),
            on: None,
            constraint: None,
            environment: None,
            source: fsl_foundation::Span { start: 0, end: 0 },
        }
    }

    fn scope(graphs: &DependencyGraphs) -> HeldScope<'_> {
        HeldScope {
            packages: ComponentPackages::new(
                BTreeMap::from([
                    ("Producer".to_owned(), PRODUCER.to_owned()),
                    ("Consumer".to_owned(), CONSUMER.to_owned()),
                ]),
                BTreeMap::new(),
            ),
            slots: vec![
                clause_slot(0, "Producer", PRODUCER, "Sends"),
                clause_slot(1, "Consumer", CONSUMER, "Done"),
            ],
            assumptions: vec![vec![], vec![]],
            graphs,
        }
    }

    fn graphs() -> DependencyGraphs {
        BTreeMap::from([
            (PRODUCER.to_owned(), graph(PRODUCER, "Sends")),
            (CONSUMER.to_owned(), graph(CONSUMER, "Done")),
        ])
    }

    /// The request for `declaration`, each slot's identity held in its
    /// component's graph and its result proved.
    fn held_request(declaration: &PlannerDeclaration, graphs: &DependencyGraphs) -> Value {
        let native = NativeJoinBudget::new(10_000_000, 10_000_000);
        let identity_limits = IdentityLimits::default();
        let cancel = filament_exact::Cancel::new();
        let slots: Vec<Value> = declaration
            .slots
            .iter()
            .enumerate()
            .map(|(at, derived)| {
                let SlotKey::Item(key) = &derived.key else {
                    panic!("an item slot");
                };
                let identity = derived.key.to_wire().expect("an identity");
                let package = if at == 0 { PRODUCER } else { CONSUMER };
                json!({
                    "role": derived.role.as_str(),
                    "identity": graphs[package]
                        .document_value_in_row(at, &identity, &native, identity_limits, &cancel)
                        .expect("held"),
                    "result": {"request": item_json(key, at), "result": proved_entry(key, at)},
                })
            })
            .collect();
        json!({
            "format": FORMAT,
            "package": PACKAGE,
            "item": {"role": "composition",
                "node": super::super::tests::node_key_json(&declaration.node)},
            "slots": slots,
            "documents": [],
        })
    }

    fn read_held(
        declaration: &PlannerDeclaration,
        graphs: &DependencyGraphs,
        request: &Value,
    ) -> Result<SettlementRequest, RequestRefusal> {
        let bytes = serde_json::to_vec(request).expect("bytes");
        let document = parse_document(&bytes, &ReadLimits::default())?;
        let Value::Object(top) = &document else {
            panic!("an object");
        };
        let bounds = filament_exact::Bounds::new(
            fsl_replay_spine::route::test_limits(),
            filament_exact::Cancel::new(),
        );
        let storage = fsl_foundation::exec::StorageOwner::new(
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 10_000_000),
            "storage.builder_bytes",
        );
        let exec = Exec::route_root(&bounds, storage);
        admit_parsed(
            declaration.clone(),
            top,
            Some(&scope(graphs)),
            None,
            Budget::default(),
            None,
            &exec,
        )
    }

    fn refusal(
        declaration: &PlannerDeclaration,
        graphs: &DependencyGraphs,
        request: &Value,
    ) -> (&'static str, &'static str, String) {
        let refusal = read_held(declaration, graphs, request).expect_err("refused");
        (refusal.code(), refusal.cause(), refusal.pointer())
    }

    fn invalid(pointer: &str) -> (&'static str, &'static str, String) {
        ("invalid_runtime_input", "invalid-value", pointer.to_owned())
    }

    /// FR-492 "Request": held component slot identities, written in the
    /// graphs of their components' packages, are admitted as the derived
    /// slots.
    #[trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
    #[test]
    fn a_held_component_slot_identity_round_trips() {
        let (declaration, graphs) = (declaration(), graphs());
        let request = held_request(&declaration, &graphs);
        assert_eq!(
            request["slots"][0]["identity"]["claim"]["node"]["path"][1],
            json!({"node": 0})
        );
        read_held(&declaration, &graphs, &request).expect("admitted");
    }

    /// The held route binds assumptions to the declaration's slots and
    /// requires the supplied proof to carry the same assumption context.
    #[trace("FR-530-AC-8", "FR-530-AC-10")]
    #[test]
    fn a_held_assumed_slot_requires_its_derived_vector_and_proof_context() {
        let (mut declaration, graphs) = (declaration(), graphs());
        let SlotKey::Item(key) = &mut declaration.slots[1].key else {
            panic!("an item slot");
        };
        key.assumptions = vec![0];
        let mut owner = scope(&graphs);
        owner.assumptions[1] = vec![0];
        let read = |request: &Value| {
            let bytes = serde_json::to_vec(request).expect("bytes");
            let document = parse_document(&bytes, &ReadLimits::default())?;
            let Value::Object(top) = &document else {
                panic!("an object");
            };
            let bounds = filament_exact::Bounds::new(
                fsl_replay_spine::route::test_limits(),
                filament_exact::Cancel::new(),
            );
            let storage = fsl_foundation::exec::StorageOwner::new(
                filament_exact::StorageBudget::new(
                    filament_exact::StorageClass::Workspace,
                    10_000_000,
                ),
                "storage.builder_bytes",
            );
            let exec = Exec::route_root(&bounds, storage);
            admit_parsed(
                declaration.clone(),
                top,
                Some(&owner),
                None,
                Budget::default(),
                None,
                &exec,
            )
        };
        let request = held_request(&declaration, &graphs);
        read(&request).expect("assumed held key and proof are admitted");
        for forged in [
            json!([1]),
            json!([100_000]),
            json!([0, 0]),
            json!([1, 0]),
            json!([-1]),
            json!([0.5]),
            json!(["0"]),
            json!(null),
        ] {
            let mut changed = request.clone();
            changed["slots"][1]["identity"]["assumptions"] = forged;
            let error = read(&changed).expect_err("forged assumption vector");
            assert_eq!(
                (error.code(), error.cause(), error.pointer()),
                invalid("/slots/1")
            );
        }
        let mut unassumed = request.clone();
        unassumed["slots"][1]["result"]["request"]["temporal"]["subject"]["identity"] =
            json!("foreign using Model");
        let error = read(&unassumed).expect_err("an unassumed proof is not this proof");
        assert_eq!(
            (error.code(), error.cause(), error.pointer()),
            invalid("/slots/1/result")
        );
    }

    /// NI-27: an index the component's graph does not hold refuses at the
    /// slot.
    #[trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
    #[test]
    fn a_held_slot_identity_index_out_of_range_refuses_at_the_slot() {
        let (declaration, graphs) = (declaration(), graphs());
        let mut request = held_request(&declaration, &graphs);
        request["slots"][1]["identity"]["claim"]["node"]["path"][1] = json!({"node": 99});
        assert_eq!(
            refusal(&declaration, &graphs, &request),
            invalid("/slots/1")
        );
    }

    /// NI-28: an identity of another package refuses at the slot.
    #[trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
    #[test]
    fn a_held_slot_identity_of_a_foreign_package_refuses_at_the_slot() {
        let (declaration, graphs) = (declaration(), graphs());
        let mut request = held_request(&declaration, &graphs);
        request["slots"][0]["identity"]["temporal"]["subject"]["identity"] =
            json!("other@1 using Model");
        assert_eq!(
            refusal(&declaration, &graphs, &request),
            invalid("/slots/0")
        );
    }

    /// FR-492 "Admission": step 1's shape checks precede the identity
    /// resolution, so a foreign identity in slot 0 does not mask a later
    /// slot's wrong value kind.
    #[trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
    #[test]
    fn a_foreign_identity_does_not_mask_a_later_wrong_value_kind() {
        let (declaration, graphs) = (declaration(), graphs());
        let mut request = held_request(&declaration, &graphs);
        request["slots"][0]["identity"]["temporal"]["subject"]["identity"] =
            json!("other@1 using Model");
        request["slots"][1]["result"] = json!(true);
        assert_eq!(
            refusal(&declaration, &graphs, &request),
            (
                "invalid_runtime_input",
                "wrong-value-kind",
                "/slots/1/result".to_owned()
            )
        );
    }

    /// FR-492 "Admission" 3: a foreign identity in an earlier slot is the
    /// first defect, ahead of a later slot's wrong identity.
    #[trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
    #[trace("FSpec-FR-492-AC-2")]
    #[test]
    fn the_first_differing_slot_is_named() {
        let (declaration, graphs) = (declaration(), graphs());
        let mut request = held_request(&declaration, &graphs);
        request["slots"][0]["identity"]["temporal"]["subject"]["identity"] =
            json!("other@1 using Model");
        request["slots"][1]["identity"]["claim"]["node"]["path"][1] = json!({"node": 99});
        assert_eq!(
            refusal(&declaration, &graphs, &request),
            invalid("/slots/0")
        );
    }
}

/// Build one original dependency graph under the invocation's existing allowance.
///
/// # Errors
/// Preserves native unpaid charges, identity ceilings and the original stop cause.
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
pub fn read_context_dependency_graph(
    bytes: &[u8],
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_package_base::wire_id::WireGraph, RequestRefusal> {
    super::accounting::AccountingContext::new(original, cancel).graph(bytes)
}
