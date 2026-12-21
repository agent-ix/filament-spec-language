// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared helpers of TC-1329 and TC-1330: compile a unit from real source
//! through S1 to S4, derive the planner declaration, write the request items
//! with `fsl-route`'s writer, and build FSpec FR-492 settlement requests
//! from them.
//!
//! The request item JSON is built from the route-written [`RequestItem`]:
//! its kind, claim, extent classification, `correspondence`,
//! `stutter_closure` and `premises` are the route item's. The `subject` and
//! the fairness set are the producer's, not the checked package's, so they
//! come from the derived slot key.

use filament_exact::NodeKey;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_foundation::node_wire::node_key_to_json;
use fsl_package::CheckedPackage;
use fsl_replay::planner::{
    dependency_graphs, read_settlement_request, settle, subject_text, Budget, PlannerDeclaration,
    PlannerResult, ReadLimits, RequestRefusal, SettlementRequest,
};
use fsl_route::declaration::{DeclaredItem, ItemPremise};
use fsl_route::request::RequestItem;
use fsl_semantics::check::capability_wire;
use fsl_semantics::check::{
    ClauseRef, ComponentGuaranteeKey, CompositionSlot, PackageDeclarations, SlotKey, SlotRole,
};
use serde_json::{json, Value};

use fsl_replay::CertificationPolicy;

/// The checked package identity text every fixture unit is assembled under.
pub(crate) const PACKAGE: &str = "pkg";

/// Why a unit does not compile to a checked package.
#[derive(Debug)]
#[allow(
    dead_code,
    reason = "the refusal is read through `Debug` in a failure message"
)]
pub(crate) enum Failure {
    Syntax(Vec<fsl_cst::CompleteDiagnostic>),
    Assembly(fsl_semantics::check::AssemblyRefusal),
    Check(Vec<fsl_semantics::check::SemanticCheckRefusal>),
}

/// Compile `unit` over the domain package `documents` through S1 to S4.
pub(crate) fn compile_with(unit: &str, documents: &[Value]) -> Result<CheckedPackage, Failure> {
    let bytes: Vec<Vec<u8>> = documents
        .iter()
        .map(|document| serde_json::to_vec(document).expect("the fixture serializes"))
        .collect();
    let packages = fsl_model_intake::package_input(
        bytes.iter().map(Vec::as_slice),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:planner-chain"),
        "program.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    if !parsed.is_admissible() {
        return Err(Failure::Syntax(parsed.diagnostics().to_vec()));
    }
    let raw = parsed.source().reference().clone();
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = fsl_semantics::model::intake::admit_unit(
        &built.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the models are admitted");
    let assembled = PackageDeclarations::assemble(
        raw,
        PACKAGE.to_owned(),
        built,
        models,
        Vec::new(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .map_err(Failure::Assembly)?;
    assembled
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .map(CheckedPackage::link)
        .map_err(Failure::Check)
}

/// The FR-331 `fairness` entries of `constraints`, as the canonical writer
/// spells them.
fn fairness_wire(constraints: &[FairnessConstraint]) -> Vec<Value> {
    let mut entries: Vec<Value> = constraints
        .iter()
        .map(|constraint| {
            let bytes =
                filament_canonical::to_vec(constraint, filament_canonical::Limits::new(u64::MAX))
                    .expect("a constraint writes");
            serde_json::from_slice(&bytes).expect("canonical JSON")
        })
        .collect();
    entries.sort_by_key(ToString::to_string);
    entries
}

fn node_wire(node: &NodeKey) -> Value {
    node_key_to_json(
        node,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("a node writes")
}

/// The FR-331 request item of the route-written `item`, whose derived slot
/// key is `key`, paired with the ascending component-guarantee slot indices
/// its assumptions bind to (FSpec FR-491 "Assumption binding"). `slots` are the
/// composition's derived slots, which name each premise peer's index.
pub(crate) fn item_wire(
    item: &RequestItem,
    key: Option<(&SlotKey, &[u64])>,
    slots: &[CompositionSlot],
) -> Value {
    let mut wire = json!({
        "request_index": item.index().get(),
        "kind": capability_wire(item.kind()),
        "claim": {
            "node": node_wire(item.node()),
            "occurrence": {
                "role": item.occurrence().origin().role().as_str(),
                "ordinal": item.occurrence().origin().ordinal(),
            },
        },
        "extent": {"classification": item.extent().to_wire()},
        "candidates": {"type": "set", "backends": ["verus"]},
        "options": {},
    });
    if let (Some(kind), Some((key, _assumptions))) = (item.item_kind(), key) {
        let subject = subject_text(&key.subject).expect("a subject");
        let mut temporal = json!({
            "subject": serde_json::from_str::<Value>(&subject).expect("a subject"),
            "item_kind": kind.to_wire(),
            "fairness": fairness_wire(&key.fairness),
        });
        if item.stutter_closure() {
            temporal["stutter_closure"] = json!(true);
        }
        wire["temporal"] = temporal;
    }
    if let Some(correspondence) = item.correspondence() {
        let mut members = json!({"role": correspondence.role.as_str()});
        if let Some((context, operation)) = &correspondence.operation {
            members["operation"] =
                json!({"context": node_wire(context), "operation": operation.as_str()});
        }
        wire["correspondence"] = members;
    }
    if !item.premises().is_empty() {
        wire["premises"] = Value::Array(
            item.premises()
                .iter()
                .map(
                    |premise| json!({"role": premise.role().as_str(), "key": premise_key(premise, slots)}),
                )
                .collect(),
        );
    }
    wire
}

/// The `key` of a `premises` entry: the FR-492 slot key of a
/// component-guarantee premise.
fn premise_key(premise: &ItemPremise, slots: &[CompositionSlot]) -> Value {
    match premise {
        ItemPremise::ComponentGuarantee(key) => guarantee_key_wire(key, slots),
        ItemPremise::Slot(slot) => json!({"role": slot.role.as_str()}),
    }
}

/// The slot key of a component-guarantee slot as item-shaped members.
pub(crate) fn guarantee_key_wire(key: &ComponentGuaranteeKey, slots: &[CompositionSlot]) -> Value {
    let assumptions = assumption_slot_indices(&key.peers, slots);
    let subject = subject_text(&key.key.subject).expect("a subject");
    let mut temporal = json!({
        "subject": serde_json::from_str::<Value>(&subject).expect("a subject"),
        "item_kind": "formula",
        "fairness": fairness_wire(&key.key.fairness),
    });
    if key.key.stutter_closure {
        temporal["stutter_closure"] = json!(true);
    }
    json!({
        "kind": capability_wire(key.key.kind),
        "claim": {
            "node": node_wire(&key.key.claim),
            "occurrence": {"role": "claim", "ordinal": key.key.ordinal},
        },
        "extent": {"classification": "unbounded"},
        "component_package": key.key.claim.package(),
        "assumptions": assumptions,
        "temporal": temporal,
    })
}

/// The component-guarantee slot indices the peer clauses `peers` bind to, in
/// ascending order (FSpec FR-491 "Assumption binding").
fn assumption_slot_indices(peers: &[ClauseRef], slots: &[CompositionSlot]) -> Vec<u64> {
    let mut indices: Vec<u64> = peers
        .iter()
        .map(|peer| {
            let slot = slots
                .iter()
                .find(|slot| {
                    slot.role == SlotRole::ComponentGuarantee
                        && slot.guarantee.as_ref() == Some(peer)
                })
                .expect("a peer guarantee has a slot");
            u64::try_from(slot.index).expect("a slot index")
        })
        .collect();
    indices.sort_unstable();
    indices
}

/// A proved result entry for the item at `index` of kind `kind`.
pub(crate) fn proved_entry(kind: &str, index: usize) -> Value {
    json!({
        "request_index": index,
        "backend": "verus",
        "kind": kind,
        "result": "proved",
        "basis": {"type": "inductive", "depth": 1},
        "certification": "certified",
    })
}

/// An entry for the item at `index` of kind `kind` with `extra` members.
pub(crate) fn entry_of(kind: &str, index: usize, extra: Value) -> Value {
    let mut entry = json!({"request_index": index, "backend": "verus", "kind": kind});
    for (name, value) in extra.as_object().expect("members").clone() {
        entry[name] = value;
    }
    entry
}

/// One declaration of a compiled package, with its planner declaration and
/// the request items `fsl-route` wrote for it.
pub(crate) struct Chain {
    pub(crate) package: CheckedPackage,
    pub(crate) declaration: PlannerDeclaration,
    /// The route-written items of every declaration, in write order.
    pub(crate) items: Vec<DeclaredItem>,
    /// The derived slots' S3 keys with their component-guarantee
    /// assumptions, by slot index.
    keys: Vec<Option<(SlotKey, Vec<u64>)>>,
    /// The composition's derived slots, which name each peer's index.
    slots: Vec<CompositionSlot>,
}

impl Chain {
    /// The chain of the declaration at `node`.
    pub(crate) fn of(
        package: CheckedPackage,
        node: &NodeKey,
    ) -> Result<Self, Box<dyn std::error::Error>> {
        let declaration = PlannerDeclaration::from_package(&package, node)?;
        let mut writer = fsl_route::request::RequestWriter::new();
        let items = writer
            .declaration_items(
                package.checker_record(),
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("planner declaration writing succeeds");
        let (keys, slots) = declared_keys(&package, node);
        Ok(Self {
            package,
            declaration,
            items,
            keys,
            slots,
        })
    }

    /// The route-written item of the declaration's slot `slot`.
    pub(crate) fn item(&self, slot: usize) -> &DeclaredItem {
        self.items
            .iter()
            .find(|written| {
                written.declaration == *self.declaration.node() && written.slot == Some(slot)
            })
            .unwrap_or_else(|| panic!("slot {slot} has a route item"))
    }

    /// The FR-331 request item of slot `slot`.
    pub(crate) fn item_json(&self, slot: usize) -> Value {
        let key = self.keys[slot]
            .as_ref()
            .map(|(key, assumptions)| (key, assumptions.as_slice()));
        item_wire(&self.item(slot).item, key, &self.slots)
    }

    /// The `kind` spelling of slot `slot`'s item.
    pub(crate) fn kind(&self, slot: usize) -> &'static str {
        capability_wire(self.item(slot).item.kind())
    }

    /// A proved entry for slot `slot`.
    pub(crate) fn proved(&self, slot: usize) -> Value {
        proved_entry(self.kind(slot), self.item(slot).item.index().get())
    }

    /// An entry for slot `slot` with `extra` members.
    pub(crate) fn entry(&self, slot: usize, extra: Value) -> Value {
        entry_of(self.kind(slot), self.item(slot).item.index().get(), extra)
    }

    /// The request settling the declaration with every item slot `proved`
    /// and the record of every listed environment member.
    pub(crate) fn request(&self, environment: &dyn Fn(&str) -> Value) -> Value {
        let slots: Vec<Value> = self
            .declaration
            .slots()
            .iter()
            .enumerate()
            .map(|(index, derived)| {
                let mut wire = json!({
                    "role": derived.role.as_str(),
                    "identity": derived.key.to_wire().expect("an identity"),
                });
                match &derived.backing {
                    fsl_replay::planner::SlotBacking::Item => {
                        wire["result"] = json!({
                            "request": self.item_json(index),
                            "result": self.proved(index),
                        });
                    }
                    fsl_replay::planner::SlotBacking::Environment { member: Some(name) } => {
                        wire["record"] = environment(name.as_str());
                    }
                    _ => {}
                }
                wire
            })
            .collect();
        let mut request = json!({
            "format": fsl_replay::planner::FORMAT,
            "package": self.package.checked().package_name(),
            "item": {
                "role": self.declaration.role().as_str(),
                "node": node_wire(self.declaration.node()),
            },
            "slots": slots,
        });
        if self.declaration.role() == fsl_replay::planner::ItemRole::Composition {
            request["documents"] = json!([]);
        }
        request
    }

    /// Admit `request`.
    pub(crate) fn read(&self, request: &Value) -> Result<SettlementRequest, RequestRefusal> {
        self.read_with(request, &ReadLimits::default())
    }

    /// Admit `request` under `limits`.
    pub(crate) fn read_with(
        &self,
        request: &Value,
        limits: &ReadLimits,
    ) -> Result<SettlementRequest, RequestRefusal> {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let dependencies = dependency_graphs(
            &self.package,
            fsl_package::EmitLimits::new(1 << 26),
            fixture.bounds(),
            fixture.storage(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .expect("the dependency closure has graphs");
        read_settlement_request(
            &self.package,
            &dependencies,
            &serde_json::to_vec(request).expect("bytes"),
            limits,
            &fixture.exec(),
        )
    }

    /// Admit and settle `request`.
    pub(crate) fn settled(&self, request: &Value) -> PlannerResult {
        let read = self.read(request).expect("the request is admitted");
        settle(
            &self.package,
            &read,
            Budget::default(),
            CertificationPolicy::AdmitAny,
        )
        .expect("the item settles")
    }

    /// The refusal of `request`: code, cause and pointer.
    pub(crate) fn refusal(&self, request: &Value) -> (&'static str, &'static str, String) {
        let refusal = self.read(request).expect_err("the request is refused");
        (refusal.code(), refusal.cause(), refusal.pointer())
    }
}

/// The S3 slot keys of the declaration at `node`, by slot index, and the
/// composition's slots.
fn declared_keys(
    package: &CheckedPackage,
    node: &NodeKey,
) -> (Vec<Option<(SlotKey, Vec<u64>)>>, Vec<CompositionSlot>) {
    let graph = package.checker_record();
    if let Some(guarantee) = graph
        .implementation_guarantees()
        .iter()
        .find(|guarantee| guarantee.node() == node)
    {
        let keys = guarantee
            .slots(
                PACKAGE,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("the guarantee slots form within bounds")
            .into_iter()
            .map(|slot| slot.key.map(|key| (key, Vec::new())))
            .collect();
        return (keys, Vec::new());
    }
    let Some(composition) = graph
        .compositions()
        .iter()
        .find(|composition| composition.node() == node)
    else {
        return (Vec::new(), Vec::new());
    };
    let slots = composition.slots();
    let keys = slots
        .iter()
        .map(|slot| match &slot.key {
            Some(fsl_semantics::check::CompositionSlotKey::ComponentGuarantee(key)) => {
                Some((key.key.clone(), assumption_slot_indices(&key.peers, &slots)))
            }
            _ => None,
        })
        .collect();
    (keys, slots)
}
