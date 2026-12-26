// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2113: arbitrary state snapshot JSON through FR-106 snapshot admission
//! and, when a snapshot is admitted, through every state clause of a fixed
//! checked model.
//!
//! The model is the shop example (`tests/corpus/models/shop.semantic-ir.json`):
//! four object kinds (`Order`, `Charge`, `Refund`, `Staff`) in four closed
//! populations, bounded integers, a variant field, a required and an optional
//! reference, and two bounded reference collections. [`UNIT`] declares an
//! invariant over every kind and a pre and a post clause on `Order::charge`,
//! whose frame is run too.
//!
//! The bytes steer both halves of a case. [`generate`] builds three
//! well-formed documents from the model's kinds (object counts, keys, bounded
//! field values, variant cases, optional and collection members): a current
//! snapshot for the invariants, and the pre and post snapshots of one
//! `charge` invocation. Up to three [`MutationClass`] mutations then break the
//! documents the leading bytes choose. [`run`] compiles the unit once and runs
//! every selection over the case; [`oracle`] accepts a report only when it is
//! a typed refusal or an evaluated result, never an internal fault.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use filament_exact::Identifier;
use filament_semantic_value::catalog::Category;
use fsl_replay::spine::{
    run_clause_batch, ClauseRunBatchOutcome, ClauseRunBatchRefusal, ClauseRunRequest,
    ClauseRunSource, ClauseRunStage, DependencyInput, OperationName, SpineLimits,
};
use fsl_replay_clause::spine::clause::ClauseRunReport;
use fsl_replay_spine::spine::ClauseRunSelection;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{
    AnchorKind, ClauseSelection, ClauseSelectionInput, DocumentProvision, DocumentRef,
    ObservationLimits, SelectedAnchor, SelectedObject,
};
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

/// The shop domain package the unit selects.
const SHOP_DOCUMENT: &[u8] = include_bytes!("../../tests/corpus/models/shop.semantic-ir.json");

/// The shop package's identity prefix.
const SHOP: &str = "ix://example/shop";

/// The checked unit: an invariant over every object kind, and a pre and post
/// clause on `Order::charge`.
pub const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
profile v = \"filament.model.complete/v1\";\n\
model Shop = \"example/shop\";\n\
invariant OrderWithinTotal using v on Shop::Order at current { self.charged <= self.total }\n\
invariant OrderOpenUncharged using v on Shop::Order at current { self.status != Shop::OrderStatus::Cancelled or self.charged = 0 }\n\
invariant ChargePositive using v on Shop::Charge at current { self.amount >= 0 }\n\
invariant RefundApproved using v on Shop::Refund at current { deref(self.approvedBy).badge >= 0 }\n\
invariant StaffBadge using v on Shop::Staff at current { self.badge <= 1000000 }\n\
pre ChargeFits using v on Shop::Order::charge { amount <= self.total }\n\
post ChargeAdds using v on Shop::Order::charge { pre(self.charged) <= self.charged and self.charged - pre(self.charged) = amount }\n";

/// The unit's invariants with the population and type each one's self object
/// lives in.
const INVARIANTS: [(&str, &str); 5] = [
    ("OrderWithinTotal", "orders"),
    ("OrderOpenUncharged", "orders"),
    ("ChargePositive", "charges"),
    ("RefundApproved", "refunds"),
    ("StaffBadge", "staff"),
];

/// The unit's operation clauses, run over the invocation.
const OPERATION_CLAUSES: [&str; 2] = ["ChargeFits", "ChargeAdds"];

/// The largest `Cents` and `Key` value.
const MAX_BOUNDED: i64 = 1_000_000;

/// Why a case could not be run: a defect of this harness, never of the
/// snapshot under test.
#[derive(Debug)]
pub enum SnapshotRunError {
    /// The shop package was not admitted as model input.
    Package(String),
    /// The fixed unit did not compile.
    Compile(String),
    /// The batch was refused as a whole.
    Batch(ClauseRunBatchRefusal),
    /// The harness identifier exceeded its bounded construction context.
    Stopped(filament_exact::Stop),
}

impl std::fmt::Display for SnapshotRunError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Package(detail) => write!(formatter, "shop package: {detail}"),
            Self::Compile(detail) => write!(formatter, "fixed unit compile: {detail}"),
            Self::Batch(refusal) => refusal.fmt(formatter),
            Self::Stopped(stop) => write!(formatter, "snapshot harness stopped: {stop:?}"),
        }
    }
}

impl std::error::Error for SnapshotRunError {}

/// One kind of damage a case applies to its generated documents.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum MutationClass {
    /// A field removed from an object.
    RemoveField,
    /// An undeclared field, or an unknown object member, added.
    AddField,
    /// A field's value replaced by a value of another kind.
    SwapKind,
    /// A bounded integer outside its range, or a malformed spelling.
    OutOfRange,
    /// A JSON object that spells one key twice.
    DuplicateJsonKey,
    /// A `Text`, `Rational` or `Decimal` payload, well-formed or not.
    NativeValue,
    /// A reference collection nested, resized, retagged or repeated.
    NestedCollection,
    /// An object listed twice, in its own population or in another one.
    DuplicateObject,
    /// An object's key changed, emptied or made a non-string.
    ChangeKey,
    /// A population renamed, dropped, repeated or made incomplete, or an
    /// object's type changed.
    Population,
    /// A document header member changed or removed.
    Header,
    /// A reference to a missing object or another population.
    Reference,
    /// A variant with an unknown case, another type or components.
    Variant,
    /// An object, its fields or a population replaced by a non-object.
    NotAnObject,
}

/// Every class, in the order the steering byte selects it.
pub const CLASSES: [MutationClass; 14] = [
    MutationClass::RemoveField,
    MutationClass::AddField,
    MutationClass::SwapKind,
    MutationClass::OutOfRange,
    MutationClass::DuplicateJsonKey,
    MutationClass::NativeValue,
    MutationClass::NestedCollection,
    MutationClass::DuplicateObject,
    MutationClass::ChangeKey,
    MutationClass::Population,
    MutationClass::Header,
    MutationClass::Reference,
    MutationClass::Variant,
    MutationClass::NotAnObject,
];

/// The most mutations one case applies.
const MAX_MUTATIONS: u8 = 3;

/// One mutation: its class, the documents it applies to, and two parameter
/// bytes that pick the object, field and replacement.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Mutation {
    /// The mutation's class.
    pub class: MutationClass,
    /// The documents it applies to.
    pub target: Target,
    /// Picks the object or member.
    pub at: u8,
    /// Picks the replacement.
    pub with: u8,
}

/// The documents a mutation applies to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Target {
    /// The current snapshot the invariants read.
    Current,
    /// The invocation's pre snapshot.
    Pre,
    /// The invocation's post snapshot.
    Post,
    /// All three snapshots.
    All,
}

impl Target {
    fn of(byte: u8) -> Self {
        match byte % 4 {
            0 => Self::Current,
            1 => Self::Pre,
            2 => Self::Post,
            _ => Self::All,
        }
    }

    fn covers(self, document: Document) -> bool {
        matches!(
            (self, document),
            (Self::All, _)
                | (Self::Current, Document::Current)
                | (Self::Pre, Document::Pre)
                | (Self::Post, Document::Post)
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Document {
    Current,
    Pre,
    Post,
}

impl Document {
    const ALL: [Self; 3] = [Self::Current, Self::Pre, Self::Post];

    fn label(self) -> DocumentRef {
        let identity = match self {
            Self::Current => "now",
            Self::Pre => "pre",
            Self::Post => "post",
        };
        reference(identity)
    }

    fn observation(self) -> &'static str {
        match self {
            Self::Current => "current",
            Self::Pre => "pre",
            Self::Post => "post",
        }
    }
}

fn reference(identity: &str) -> DocumentRef {
    DocumentRef {
        authority: "bench".to_owned(),
        identity: identity.to_owned(),
    }
}

/// Reads the input bytes in order; past the end every byte is 0, so every
/// input, the empty one included, is a complete case.
struct Steer<'a> {
    data: &'a [u8],
    at: usize,
}

impl Steer<'_> {
    fn byte(&mut self) -> u8 {
        let byte = self.data.get(self.at).copied().unwrap_or(0);
        self.at = self.at.saturating_add(1);
        byte
    }

    fn below(&mut self, bound: usize) -> usize {
        usize::from(self.byte()) % bound.max(1)
    }

    /// A value in `[lower, upper]`: either end or a byte-steered point.
    fn bounded(&mut self, lower: i64, upper: i64) -> i64 {
        let span = upper.saturating_sub(lower);
        let offset = match self.byte() % 4 {
            0 => 0,
            1 => span,
            2 => i64::from(self.byte()),
            _ => i64::from(self.byte()) * i64::from(self.byte()),
        };
        lower.saturating_add(offset.min(span))
    }
}

/// The mutations the leading bytes select: byte 0 is their count (0 to
/// [`MAX_MUTATIONS`]), then three bytes each for the class and target, the
/// object or member, and the replacement.
#[implements("FR-106-AC-3")]
pub fn mutations(data: &[u8]) -> Vec<Mutation> {
    plan(&mut Steer { data, at: 0 })
}

fn plan(steer: &mut Steer<'_>) -> Vec<Mutation> {
    let count = steer.byte() % (MAX_MUTATIONS + 1);
    (0..count)
        .map(|_| {
            let selector = steer.byte();
            let class = CLASSES[usize::from(selector) % CLASSES.len()];
            let target = Target::of(selector / 16);
            Mutation {
                class,
                target,
                at: steer.byte(),
                with: steer.byte(),
            }
        })
        .collect()
}

/// One case: the documents a run provides, by label.
pub struct Case {
    /// The snapshot provision: current, pre and post.
    pub snapshots: DocumentProvision,
    /// The invocation provision.
    pub invocations: DocumentProvision,
    /// The self object of each population's invariants, by population name.
    pub selves: BTreeMap<&'static str, String>,
    /// The mutations applied.
    pub mutations: Vec<Mutation>,
}

/// The generated state before serialization: one object list per population.
struct State {
    populations: Vec<(&'static str, &'static str, Vec<Value>)>,
}

fn id(suffix: &str) -> String {
    format!("{SHOP}/{suffix}")
}

fn integer(value: i64) -> Value {
    json!({ "integer": value.to_string() })
}

fn object_ref(population: &str, key: &str) -> Value {
    json!({ "reference": { "population": id(population), "key": key } })
}

fn object(kind: &str, key: &str, fields: Value) -> Value {
    json!({ "key": key, "type": id(kind), "fields": fields })
}

fn keys(prefix: &str, count: usize) -> Vec<String> {
    (0..count).map(|index| format!("{prefix}{index}")).collect()
}

/// A set of references to the members of `keys` the steering bits keep.
fn subset(steer: &mut Steer<'_>, population: &str, keys: &[String]) -> Value {
    let bits = steer.byte();
    let members: Vec<Value> = keys
        .iter()
        .enumerate()
        .filter(|(index, _)| bits & (1 << (index % 8)) != 0)
        .map(|(_, key)| object_ref(population, key))
        .collect();
    json!({ "set": members })
}

const STATUSES: [&str; 4] = ["Open", "Paid", "Shipped", "Cancelled"];

fn status(case: &str) -> Value {
    json!({ "variant": { "type": id("OrderStatus"), "case": case } })
}

/// A well-formed state from the model's kinds: one to two staff, one to
/// three charges, one to two refunds and one to two orders, every value in
/// range and every reference resolved.
fn generate(steer: &mut Steer<'_>) -> State {
    let staff_keys = keys("s", 1 + steer.below(2));
    let charge_keys = keys("h", 1 + steer.below(3));
    let refund_keys = keys("r", 1 + steer.below(2));
    let order_keys = keys("o", 1 + steer.below(2));
    let staff = staff_keys
        .iter()
        .map(|key| {
            let badge = steer.bounded(0, MAX_BOUNDED);
            object("Staff", key, json!({ "badge": integer(badge) }))
        })
        .collect();
    let charges = charge_keys
        .iter()
        .map(|key| {
            let fields = json!({
                "key": integer(steer.bounded(0, MAX_BOUNDED)),
                "amount": integer(steer.bounded(0, MAX_BOUNDED)),
            });
            object("Charge", key, fields)
        })
        .collect();
    let refunds = refund_keys
        .iter()
        .map(|key| {
            let approver = &staff_keys[steer.below(staff_keys.len())];
            let second = if steer.byte() & 1 == 0 {
                json!({ "absent": {} })
            } else {
                let other = &staff_keys[steer.below(staff_keys.len())];
                json!({ "present": object_ref("staff", other) })
            };
            let fields = json!({
                "amount": integer(steer.bounded(0, MAX_BOUNDED)),
                "approvedBy": object_ref("staff", approver),
                "secondApprover": second,
            });
            object("Refund", key, fields)
        })
        .collect();
    let orders = order_keys
        .iter()
        .map(|key| {
            let total = steer.bounded(0, MAX_BOUNDED);
            let charged = steer.bounded(0, total);
            let fields = json!({
                "total": integer(total),
                "charged": integer(charged),
                "status": status(STATUSES[steer.below(STATUSES.len())]),
                "charges": subset(steer, "charges", &charge_keys),
                "refunds": subset(steer, "refunds", &refund_keys),
            });
            object("Order", key, fields)
        })
        .collect();
    State {
        populations: vec![
            ("orders", "Order", orders),
            ("charges", "Charge", charges),
            ("refunds", "Refund", refunds),
            ("staff", "Staff", staff),
        ],
    }
}

fn snapshot(state: &State, document: Document) -> Value {
    let populations: Vec<Value> = state
        .populations
        .iter()
        .map(|(population, _, objects)| {
            json!({ "population": id(population), "complete": true, "objects": objects })
        })
        .collect();
    let label = document.label();
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": { "authority": label.authority, "identity": label.identity },
        "observation": document.observation(),
        "model": { "identity": "example/shop" },
        "anchor": { "kind": "initialization", "name": "start" },
        "populations": populations,
    })
}

/// Field `name` of the first order as an integer, or 0.
fn first_order_field(state: &State, name: &str) -> i64 {
    state.populations[0].2[0]["fields"][name]["integer"]
        .as_str()
        .and_then(|spelling| spelling.parse().ok())
        .unwrap_or(0)
}

/// The post state of `charge(amount)` on the first order: `charged` grows by
/// `amount` and the status becomes `Paid`.
fn charged(state: &State, amount: i64) -> State {
    let mut post = State {
        populations: state.populations.clone(),
    };
    let charged = first_order_field(state, "charged").saturating_add(amount);
    let fields = &mut post.populations[0].2[0]["fields"];
    fields["charged"] = integer(charged);
    fields["status"] = status("Paid");
    post
}

fn invocation(amount: i64) -> Value {
    let label = reference("call");
    let side = |document: Document| {
        let label = document.label();
        json!({ "identity": { "authority": label.authority, "identity": label.identity } })
    };
    json!({
        "format": "filament.state.invocation/v1",
        "identity": { "authority": label.authority, "identity": label.identity },
        "model": { "identity": "example/shop" },
        "context": id("Order"),
        "operation": "charge",
        "self": { "population": id("orders"), "key": "o0" },
        "pre": side(Document::Pre),
        "post": side(Document::Post),
        "parameters": { "amount": integer(amount) },
        "result": { "boolean": true },
        "created": [],
        "deleted": [],
    })
}

/// Generate one case from `data`: the mutation plan, then the state, then
/// the `charge` amount, every one steered by the bytes in that order.
#[implements("FR-106-AC-3")]
pub fn case(data: &[u8]) -> Case {
    let mut steer = Steer { data, at: 0 };
    let mutations = plan(&mut steer);
    let state = generate(&mut steer);
    let room = MAX_BOUNDED - first_order_field(&state, "charged");
    let amount = steer.bounded(0, room);
    let post = charged(&state, amount);
    let selves = state
        .populations
        .iter()
        .map(|(population, _, objects)| {
            let key = objects[0]["key"].as_str().unwrap_or_default().to_owned();
            (*population, key)
        })
        .collect();
    let mut snapshots = DocumentProvision::new();
    for document in Document::ALL {
        let source = if document == Document::Post {
            &post
        } else {
            &state
        };
        let mut value = snapshot(source, document);
        let mut duplicates = Vec::new();
        for mutation in &mutations {
            if mutation.target.covers(document) {
                mutate(&mut value, *mutation, &mut duplicates);
            }
        }
        let mut text = value.to_string();
        for duplicate in duplicates {
            text = duplicate.apply(text);
        }
        snapshots.insert(document.label(), text.into_bytes());
    }
    let mut invocations = DocumentProvision::new();
    invocations.insert(
        reference("call"),
        invocation(amount).to_string().into_bytes(),
    );
    Case {
        snapshots,
        invocations,
        selves,
        mutations,
    }
}

/// A key spelled twice, applied to the serialized text because a JSON value
/// cannot hold one.
enum Duplicate {
    /// After the `nth` `"fields":{`, a first spelling of `field`.
    /// A record value an earlier mutation wrote adds its own `"fields":{`,
    /// which shifts the count; the duplicate then lands in another object,
    /// still a duplicate key.
    Field { nth: usize, field: String },
    /// A header member spelled twice.
    Header(&'static str),
}

impl Duplicate {
    fn apply(self, text: String) -> String {
        match self {
            Self::Field { nth, field } => {
                let marker = "\"fields\":{";
                let Some((at, _)) = text.match_indices(marker).nth(nth) else {
                    return text;
                };
                let split = at + marker.len();
                format!(
                    "{}\"{field}\":{{\"integer\":\"1\"}},{}",
                    &text[..split],
                    &text[split..]
                )
            }
            Self::Header(member) => {
                let marker = format!("\"{member}\":");
                match text.find(&marker) {
                    Some(at) => format!("{}{marker}null,{}", &text[..at], &text[at..]),
                    None => text,
                }
            }
        }
    }
}

/// The objects of every population, flattened, as `(population index,
/// object index)` pairs.
fn object_slots(document: &Value) -> Vec<(usize, usize)> {
    let Some(populations) = document["populations"].as_array() else {
        return Vec::new();
    };
    populations
        .iter()
        .enumerate()
        .flat_map(|(population, entry)| {
            let count = entry["objects"].as_array().map_or(0, Vec::len);
            (0..count).map(move |object| (population, object))
        })
        .collect()
}

/// The object `at` picks, if any.
fn pick_object(document: &mut Value, at: u8) -> Option<&mut Value> {
    let slots = object_slots(document);
    if slots.is_empty() {
        return None;
    }
    let (population, object) = slots[usize::from(at) % slots.len()];
    document["populations"][population]["objects"].get_mut(object)
}

/// The fields map of the object `at` picks and the name of one of its
/// fields, if any.
fn pick_field(document: &mut Value, at: u8) -> Option<(&mut Map<String, Value>, String)> {
    let fields = pick_object(document, at)?
        .get_mut("fields")?
        .as_object_mut()?;
    let names: Vec<String> = fields.keys().cloned().collect();
    if names.is_empty() {
        return None;
    }
    let name = names[usize::from(at / 8) % names.len()].clone();
    Some((fields, name))
}

/// Values of other kinds than the field's own.
fn foreign(with: u8) -> Value {
    let values = [
        json!({ "boolean": true }),
        json!({ "integer": "7" }),
        object_ref("orders", "o0"),
        object_ref("staff", "s0"),
        status("Open"),
        json!({ "absent": {} }),
        json!({ "present": { "integer": "1" } }),
        json!({ "set": [] }),
        json!({ "sequence": [{ "integer": "1" }] }),
        json!({ "record": { "type": id("Charge"), "fields": {} } }),
        json!({ "tuple": { "type": id("Cents"), "components": [] } }),
        json!({ "kind": "string", "value": "s" }),
        json!({ "kind": "uuid", "value": "not-a-uuid" }),
        json!({ "unknown": 1 }),
        json!(1),
        json!(null),
    ];
    values[usize::from(with) % values.len()].clone()
}

/// `Text`, `Rational` and `Decimal` payloads, well-formed and broken.
fn native(with: u8) -> Value {
    let values = [
        json!({ "kind": "text", "text": "hello" }),
        json!({ "kind": "text", "text": "" }),
        json!({ "kind": "text" }),
        json!({ "kind": "text", "text": 5 }),
        json!({ "kind": "rational", "numerator": "1", "denominator": "2" }),
        json!({ "kind": "rational", "numerator": "1", "denominator": "0" }),
        json!({ "kind": "rational", "numerator": "2", "denominator": "4" }),
        json!({ "kind": "rational", "numerator": "x" }),
        json!({ "kind": "decimal", "coefficient": "15", "scale": "1" }),
        json!({ "kind": "decimal", "coefficient": "15", "scale": "-1" }),
        json!({ "kind": "decimal", "coefficient": "1e9", "scale": "0" }),
        json!({ "kind": "decimal", "coefficient": "3", "scale": 0 }),
        json!({ "kind": "rational", "numerator": "1", "denominator": "2", "extra": "1" }),
        json!({ "kind": "nope", "text": "x" }),
        json!({ "sequence": [{ "kind": "decimal", "coefficient": "1", "scale": "1" }] }),
        json!({ "present": { "kind": "text", "text": "t" } }),
    ];
    values[usize::from(with) % values.len()].clone()
}

/// Integer spellings outside every shop range, or not canonical.
fn out_of_range(with: u8) -> Value {
    let spellings = [
        "-1",
        "1000001",
        "99999999999999999999999999999999",
        "-99999999999999999999999999999999",
        "01",
        "+1",
        "",
        "1.0",
        "0x10",
        " 1",
        "-0",
        "1e3",
    ];
    json!({ "integer": spellings[usize::from(with) % spellings.len()] })
}

/// Nested, retagged, oversized and repeated reference collections.
fn collection(with: u8) -> Value {
    let charge = object_ref("charges", "h0");
    let values = [
        json!({ "set": [{ "set": [charge.clone()] }] }),
        json!({ "sequence": [charge.clone()] }),
        json!({ "bag": [charge.clone(), charge.clone()] }),
        json!({ "set": [charge.clone(), charge.clone()] }),
        json!({ "ordered-set": [charge.clone()] }),
        json!({ "set": vec![charge.clone(); 9] }),
        json!({ "set": [{ "sequence": [{ "set": [charge.clone()] }] }] }),
        json!({ "set": [{ "integer": "1" }] }),
        json!({ "set": [object_ref("orders", "o0")] }),
        json!({ "set": {} }),
        json!({ "set": [charge, json!(null)] }),
        json!({ "set": [{ "kind": "text", "text": "x" }] }),
    ];
    values[usize::from(with) % values.len()].clone()
}

const ORDER_COLLECTIONS: [&str; 2] = ["charges", "refunds"];

/// Apply `mutation` to `document`; a duplicate key is recorded in
/// `duplicates` for the serialized text.
#[implements("FR-106-AC-3")]
fn mutate(document: &mut Value, mutation: Mutation, duplicates: &mut Vec<Duplicate>) {
    let Mutation { at, with, .. } = mutation;
    match mutation.class {
        MutationClass::RemoveField => {
            if let Some((fields, name)) = pick_field(document, at) {
                fields.remove(&name);
            }
        }
        MutationClass::AddField => add_member(document, at, with),
        MutationClass::SwapKind => replace_field(document, at, foreign(with)),
        MutationClass::OutOfRange => replace_field(document, at, out_of_range(with)),
        MutationClass::NativeValue => replace_field(document, at, native(with)),
        MutationClass::DuplicateJsonKey => duplicate_key(document, at, with, duplicates),
        MutationClass::NestedCollection => {
            let orders = document["populations"][0]["objects"]
                .as_array()
                .map_or(1, Vec::len);
            let order = usize::from(at) % orders.max(1);
            let name = ORDER_COLLECTIONS[usize::from(with) % 2];
            if let Some(fields) = document["populations"][0]["objects"]
                .get_mut(order)
                .and_then(|object| object.get_mut("fields"))
                .and_then(Value::as_object_mut)
            {
                fields.insert(name.to_owned(), collection(with / 2));
            }
        }
        MutationClass::DuplicateObject => duplicate_object(document, at, with),
        MutationClass::ChangeKey => {
            let keys = [json!("o0"), json!("h0"), json!(""), json!("zz"), json!(1)];
            if let Some(object) = pick_object(document, at) {
                object["key"] = keys[usize::from(with) % keys.len()].clone();
            }
        }
        MutationClass::Population => population(document, at, with),
        MutationClass::Header => header(document, at, with),
        MutationClass::Reference => {
            let targets = [
                object_ref("staff", "s9"),
                object_ref("orders", "o0"),
                object_ref("nowhere", "s0"),
                json!({ "reference": { "population": id("staff") } }),
                json!({ "present": object_ref("staff", "s9") }),
            ];
            replace_field(
                document,
                at,
                targets[usize::from(with) % targets.len()].clone(),
            );
        }
        MutationClass::Variant => {
            let variants = [
                status("Lost"),
                json!({ "variant": { "type": id("Cents"), "case": "Open" } }),
                json!({ "variant": { "type": id("OrderStatus"), "case": "Open",
                    "components": [{ "integer": "1" }] } }),
                json!({ "variant": { "case": "Open" } }),
                json!({ "variant": "Open" }),
            ];
            replace_field(
                document,
                at,
                variants[usize::from(with) % variants.len()].clone(),
            );
        }
        MutationClass::NotAnObject => not_an_object(document, at, with),
    }
}

fn replace_field(document: &mut Value, at: u8, value: Value) {
    if let Some((fields, name)) = pick_field(document, at) {
        fields.insert(name, value);
    }
}

fn add_member(document: &mut Value, at: u8, with: u8) {
    let Some(object) = pick_object(document, at) else {
        return;
    };
    match with % 3 {
        0 => {
            if let Some(fields) = object.get_mut("fields").and_then(Value::as_object_mut) {
                fields.insert("extra".to_owned(), json!({ "boolean": true }));
            }
        }
        1 => {
            // A field another kind declares.
            if let Some(fields) = object.get_mut("fields").and_then(Value::as_object_mut) {
                fields.insert("badge".to_owned(), integer(1));
            }
        }
        _ => {
            if let Some(members) = object.as_object_mut() {
                members.insert("extra".to_owned(), json!(true));
            }
        }
    }
}

fn duplicate_key(document: &Value, at: u8, with: u8, duplicates: &mut Vec<Duplicate>) {
    const HEADERS: [&str; 4] = ["observation", "format", "identity", "populations"];
    if with % 2 == 0 {
        duplicates.push(Duplicate::Header(
            HEADERS[usize::from(with / 2) % HEADERS.len()],
        ));
        return;
    }
    let slots = object_slots(document);
    if slots.is_empty() {
        return;
    }
    let nth = usize::from(at) % slots.len();
    let (population, object) = slots[nth];
    let names: Vec<String> = document["populations"][population]["objects"][object]["fields"]
        .as_object()
        .map(|fields| fields.keys().cloned().collect())
        .unwrap_or_default();
    if let Some(field) = names.get(usize::from(with / 2) % names.len().max(1)) {
        duplicates.push(Duplicate::Field {
            nth,
            field: field.clone(),
        });
    }
}

fn duplicate_object(document: &mut Value, at: u8, with: u8) {
    let Some(copy) = pick_object(document, at).map(|object| object.clone()) else {
        return;
    };
    let Some(populations) = document["populations"].as_array_mut() else {
        return;
    };
    let index = if with % 2 == 0 {
        // Its own population, read back from the copy's type.
        populations
            .iter()
            .position(|entry| {
                entry["objects"]
                    .as_array()
                    .is_some_and(|objects| objects.contains(&copy))
            })
            .unwrap_or(0)
    } else {
        usize::from(with / 2) % populations.len().max(1)
    };
    if let Some(objects) = populations
        .get_mut(index)
        .and_then(|entry| entry["objects"].as_array_mut())
    {
        objects.push(copy);
    }
}

fn population(document: &mut Value, at: u8, with: u8) {
    let Some(populations) = document["populations"].as_array_mut() else {
        return;
    };
    if populations.is_empty() {
        return;
    }
    let index = usize::from(at) % populations.len();
    match with % 6 {
        0 => populations[index]["population"] = json!(id("nowhere")),
        1 => {
            populations.remove(index);
        }
        2 => {
            let copy = populations[index].clone();
            populations.push(copy);
        }
        3 => populations[index]["complete"] = json!(false),
        4 => {
            if let Some(object) = populations[index]["objects"]
                .as_array_mut()
                .and_then(|objects| objects.first_mut())
            {
                object["type"] = json!(id("Staff"));
            }
        }
        _ => populations[index]["population"] = json!(id("charges")),
    }
}

fn header(document: &mut Value, at: u8, with: u8) {
    const MEMBERS: [&str; 6] = [
        "format",
        "identity",
        "observation",
        "model",
        "anchor",
        "populations",
    ];
    let member = MEMBERS[usize::from(at) % MEMBERS.len()];
    let Some(members) = document.as_object_mut() else {
        return;
    };
    match with % 4 {
        0 => {
            members.remove(member);
        }
        1 => {
            members.insert(member.to_owned(), json!("other"));
        }
        2 => {
            members.insert(member.to_owned(), json!({}));
        }
        _ => {
            members.insert("unexpected".to_owned(), json!(true));
        }
    }
}

fn not_an_object(document: &mut Value, at: u8, with: u8) {
    let replacement = [json!(null), json!([]), json!(1), json!("x")][usize::from(with) % 4].clone();
    match with / 4 % 3 {
        0 => {
            if let Some(object) = pick_object(document, at) {
                *object = replacement;
            }
        }
        1 => {
            if let Some(object) = pick_object(document, at) {
                object["fields"] = replacement;
            }
        }
        _ => {
            if let Some(entry) = document["populations"]
                .as_array_mut()
                .and_then(|populations| populations.first_mut())
            {
                entry["objects"] = replacement;
            }
        }
    }
}

/// The checked shop package input, admitted once per process.
fn packages() -> Result<&'static ModelPackageInput, SnapshotRunError> {
    static PACKAGES: OnceLock<Result<ModelPackageInput, String>> = OnceLock::new();
    PACKAGES
        .get_or_init(|| {
            let bounds = crate::route::bounds(crate::world::AMPLE);
            let storage = crate::route::builder();
            fsl_model_intake::package_input([SHOP_DOCUMENT], &bounds, &storage)
                .map_err(|refusal| format!("{refusal:?}"))
        })
        .as_ref()
        .map_err(|detail| SnapshotRunError::Package(detail.clone()))
}

fn identifier(
    name: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Identifier, filament_exact::Stop> {
    Identifier::construct(name.to_owned(), bounds, storage)
}

/// Every selection the case runs: each invariant over the current snapshot
/// (an invariant reads only a `current` observation), the pre and post
/// clauses over the invocation, whose pre and post snapshots admission reads,
/// and the operation's frame over the same invocation.
fn selections(
    case: &Case,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<ClauseRunSelection>, filament_exact::Stop> {
    let mut selections = Vec::new();
    for (name, population) in INVARIANTS {
        let key = case.selves.get(population).cloned().unwrap_or_default();
        selections.push(ClauseRunSelection::Clause(ClauseSelection {
            name: name.to_owned(),
            input: ClauseSelectionInput::Current {
                snapshot: Document::Current.label(),
                anchor: SelectedAnchor {
                    kind: AnchorKind::Initialization,
                    name: "start".to_owned(),
                },
                self_object: Some(SelectedObject {
                    population: PopulationKey::decode(id(population)),
                    key,
                }),
            },
        }));
    }
    for name in OPERATION_CLAUSES {
        selections.push(ClauseRunSelection::Clause(ClauseSelection {
            name: name.to_owned(),
            input: ClauseSelectionInput::Invocation {
                invocation: reference("call"),
            },
        }));
    }
    selections.push(ClauseRunSelection::Frame {
        operation: OperationName {
            model: identifier("Shop", bounds, storage)?,
            object: identifier("Order", bounds, storage)?,
            operation: identifier("charge", bounds, storage)?,
        },
        invocation: reference("call"),
    });
    Ok(selections)
}

fn request(
    case: &Case,
    packages: &ModelPackageInput,
    selection: ClauseRunSelection,
) -> ClauseRunRequest {
    ClauseRunRequest {
        source: ClauseRunSource::Program {
            identity: fsl_foundation::SourceIdentity::new("agent-ix", "fsl-bench-snapshot"),
            path: "snapshot-fuzz.native".to_owned(),
            bytes: UNIT.as_bytes().to_vec(),
        },
        package_name: "fuzz/snapshot".to_owned(),
        packages: packages.clone(),
        dependencies: DependencyInput::default(),
        snapshots: case.snapshots.clone(),
        invocations: case.invocations.clone(),
        selection,
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: crate::world::AMPLE,
        cancel: filament_exact::Cancel::new(),
        clocks: Default::default(),
    }
}

/// Run every selection of `case` through one compile of [`UNIT`].
///
/// # Errors
/// [`SnapshotRunError`] for a harness defect: the shop package or the fixed
/// unit refused, never the snapshot under test.
pub fn run_case(case: &Case) -> Result<Vec<ClauseRunReport>, SnapshotRunError> {
    let packages = packages()?;
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let storage = crate::route::builder();
    let requests = selections(case, &bounds, &storage)
        .map_err(SnapshotRunError::Stopped)?
        .into_iter()
        .map(|selection| request(case, packages, selection))
        .collect();
    match run_clause_batch(requests).map_err(SnapshotRunError::Batch)? {
        ClauseRunBatchOutcome::Reports(reports) => Ok(reports),
        ClauseRunBatchOutcome::CompileRefusal(report) => Err(SnapshotRunError::Compile(format!(
            "{:?}",
            report.disposition
        ))),
    }
}

/// Generate the case `data` steers and run every selection over it.
///
/// # Errors
/// [`SnapshotRunError`] for a harness defect (see [`run_case`]).
pub fn run(data: &[u8]) -> Result<Vec<ClauseRunReport>, SnapshotRunError> {
    run_case(&case(data))
}

/// What the oracle accepts for one report.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// Admission refused the input with a typed record, or a later stage
    /// ended in another non-internal, non-truth category (refusal,
    /// unsupported, incomplete and the rest), with its exit code.
    Refused {
        /// The report's stage.
        stage: ClauseRunStage,
        /// The report's exit code.
        exit: u8,
    },
    /// The snapshot was admitted and the clause produced a truth value:
    /// category `Success` (exit 0) or `Violation` (exit 10).
    Evaluated {
        /// The report's exit code.
        exit: u8,
    },
}

/// A report the oracle does not accept.
#[derive(Clone, Debug)]
pub struct OracleViolation(pub String);

/// Classify one report. A report whose category is an internal failure
/// (`RuntimeInvariant`, exit 30, among them) is a violation wherever it
/// arose, as in [`crate::grammar_generator::oracle`] (FR-275: an internal
/// fault is never a refusal of the input). A compile or select report is a
/// violation too: the unit and the selection names are fixed and checked,
/// so only a snapshot can be at fault. A `Success` or `Violation` category
/// is an evaluated truth value; every other category is a typed refusal of
/// the input.
#[implements("FR-106-AC-3")]
pub fn oracle(report: &ClauseRunReport) -> Result<Verdict, OracleViolation> {
    let disposition = &report.disposition;
    let exit = disposition.exit_code();
    let category = disposition.category();
    if category == Category::InternalFailure {
        return Err(OracleViolation(format!(
            "an internal fault (exit {exit}) reported for a snapshot: {disposition:?}"
        )));
    }
    match disposition.stage() {
        ClauseRunStage::Compile | ClauseRunStage::Select => Err(OracleViolation(format!(
            "the fixed unit refused before admission: {disposition:?}"
        ))),
        _ if matches!(category, Category::Success | Category::Violation) => {
            Ok(Verdict::Evaluated { exit })
        }
        stage => Ok(Verdict::Refused { stage, exit }),
    }
}

#[cfg(test)]
mod tests {
    use super::{case, mutations, oracle, run, MutationClass, Verdict, CLASSES};
    use fsl_replay::spine::ClauseDisposition;
    use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};
    use ix_trace_rs::trace;
    use std::collections::BTreeSet;

    /// Bytes for one mutation of `class` on the current snapshot, at `at`,
    /// with `with`; the state bytes are all 0.
    fn one(class: MutationClass, at: u8, with: u8) -> Vec<u8> {
        let index = CLASSES.iter().position(|item| *item == class).unwrap();
        vec![1, u8::try_from(index).unwrap(), at, with]
    }

    fn refusal(disposition: &ClauseDisposition) -> &AdmissionRecord {
        match disposition {
            ClauseDisposition::SnapshotAdmission {
                failure: AdmissionFailure::Refused(record),
                ..
            }
            | ClauseDisposition::Admit(AdmissionFailure::Refused(record)) => record,
            other => panic!("expected a typed snapshot admission refusal: {other:?}"),
        }
    }

    #[trace("TC-465")]
    #[test]
    fn a_valid_snapshot_is_admitted() {
        // The empty input: every value 0, status `Open`, amount 0, post
        // status `Paid` (inside `charge`'s frame). Every clause holds.
        let reports = run(&[]).expect("the fixed unit compiles");
        assert_eq!(reports.len(), 8, "five invariants, pre, post and frame");
        for report in &reports {
            assert_eq!(
                oracle(report).expect("the oracle accepts a valid snapshot"),
                Verdict::Evaluated { exit: 0 },
                "{:?}",
                report.disposition
            );
        }
        // Other unmutated inputs evaluate every clause to a truth value.
        for data in [
            &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12][..],
            &[4, 200, 3, 17, 99, 255, 1, 2, 64, 128, 7, 33, 5, 9][..],
        ] {
            for report in &run(data).expect("the fixed unit compiles") {
                let verdict = oracle(report).expect("the oracle accepts a valid snapshot");
                assert!(
                    matches!(verdict, Verdict::Evaluated { exit: 0 | 10 }),
                    "a valid snapshot is admitted and evaluated: {:?}",
                    report.disposition
                );
            }
        }
    }

    #[trace("TC-465", "FR-106-AC-3")]
    #[test]
    fn an_out_of_range_integer_is_refused_typed() {
        // `at` 0 picks the first order and its first field, `charged`;
        // `with` 1 spells 1000001, one past `Cents`' maximum.
        let reports = run(&one(MutationClass::OutOfRange, 0, 1)).expect("reports");
        let record = refusal(&reports[0].disposition);
        assert_eq!(record.catalog.code(), "invalid_runtime_input");
        assert_eq!(record.catalog.cause(), "invalid-value");
        assert_eq!(
            record.fields.get("field").map(String::as_str),
            Some("charged")
        );
        assert_eq!(record.fields.get("object").map(String::as_str), Some("o0"));
        assert_eq!(reports[0].disposition.exit_code(), 20);
    }

    #[trace("TC-465", "FR-106-AC-3")]
    #[test]
    fn a_duplicate_json_key_is_refused_typed() {
        // `with` 0 spells the header member `observation` twice.
        let reports = run(&one(MutationClass::DuplicateJsonKey, 0, 0)).expect("reports");
        let record = refusal(&reports[0].disposition);
        assert_eq!(record.catalog.code(), "invalid_runtime_input");
        assert_eq!(record.catalog.cause(), "invalid-value");
        // A duplicate field key inside an object is refused the same way.
        let reports = run(&one(MutationClass::DuplicateJsonKey, 0, 1)).expect("reports");
        let record = refusal(&reports[0].disposition);
        assert_eq!(record.catalog.code(), "invalid_runtime_input");
    }

    #[trace("TC-465")]
    #[test]
    fn generated_inputs_meet_the_oracle() {
        let mut refused = 0;
        let mut evaluated = 0;
        for seed in 0..512_u32 {
            let bytes: Vec<u8> = (0..24_u32)
                .map(|index| {
                    let mixed = seed
                        .wrapping_mul(2_654_435_761)
                        .rotate_left(index * 5)
                        .wrapping_add(index.wrapping_mul(97));
                    mixed.to_le_bytes()[0]
                })
                .collect();
            let reports = run(&bytes).expect("the fixed unit compiles");
            for report in &reports {
                match oracle(report) {
                    Ok(Verdict::Refused { .. }) => refused += 1,
                    Ok(Verdict::Evaluated { .. }) => evaluated += 1,
                    Err(violation) => panic!("{bytes:?}: {violation:?}"),
                }
            }
        }
        assert!(refused > 0, "some generated inputs are refused");
        assert!(evaluated > 0, "some generated inputs are evaluated");
    }

    #[trace("TC-465")]
    #[test]
    fn distinct_bytes_reach_distinct_mutation_classes() {
        let reached: BTreeSet<MutationClass> = (0..=u8::MAX)
            .flat_map(|selector| mutations(&[3, selector, 0, 0, selector / 2, 1, 1]))
            .map(|mutation| mutation.class)
            .collect();
        assert_eq!(reached.len(), CLASSES.len(), "every class is reachable");
        assert!(
            mutations(&[0, 5, 5, 5]).is_empty(),
            "byte 0 of 0 mutates nothing"
        );
        for (index, class) in CLASSES.iter().enumerate() {
            let selected = mutations(&[1, u8::try_from(index).unwrap(), 0, 0]);
            assert_eq!(selected[0].class, *class);
        }
        // The generated state depends on the bytes after the plan.
        let small = case(&[0, 0, 0, 0, 0]);
        let large = case(&[0, 1, 2, 1, 1]);
        assert_ne!(small.snapshots, large.snapshots);
    }

    /// The `code/cause` of the first refused report: an admission record's
    /// catalog code and cause, or the category and exit of another refusal.
    fn first_refusal(
        reports: &[fsl_replay_clause::spine::clause::ClauseRunReport],
    ) -> Option<String> {
        reports.iter().find_map(|report| match &report.disposition {
            ClauseDisposition::SnapshotAdmission {
                failure: AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
                ..
            }
            | ClauseDisposition::Admit(
                AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
            ) => Some(format!(
                "{}/{}",
                record.catalog.code(),
                record.catalog.cause()
            )),
            other => match oracle(report) {
                Ok(Verdict::Refused { exit, .. }) => {
                    Some(format!("{}/{exit}", other.category_label()))
                }
                _ => None,
            },
        })
    }

    /// The seed corpus holds a valid case and one case per mutation class,
    /// every one accepted by the oracle, and each mutated seed is refused
    /// with the code and cause its name states.
    #[trace("TC-465")]
    #[test]
    fn the_seed_corpus_reaches_every_class() {
        const EXPECTED: [(&str, Option<&str>); 18] = [
            ("00-valid", None),
            (
                "01-missing-field",
                Some("invalid_runtime_input/missing-member"),
            ),
            (
                "02-extra-field",
                Some("invalid_runtime_input/unknown-member"),
            ),
            (
                "03-wrong-kind",
                Some("invalid_runtime_input/wrong-value-kind"),
            ),
            (
                "04-out-of-range",
                Some("invalid_runtime_input/invalid-value"),
            ),
            (
                "05-duplicate-key",
                Some("invalid_runtime_input/invalid-value"),
            ),
            (
                "06-text-value",
                Some("invalid_runtime_input/wrong-value-kind"),
            ),
            (
                "07-rational-value",
                Some("invalid_runtime_input/wrong-value-kind"),
            ),
            (
                "08-decimal-value",
                Some("invalid_runtime_input/wrong-value-kind"),
            ),
            (
                "09-nested-collection",
                Some("invalid_runtime_input/wrong-value-kind"),
            ),
            (
                "10-duplicate-object",
                Some("duplicate_object/duplicate-identity"),
            ),
            (
                "11-changed-key",
                Some("invalid_runtime_input/wrong-role-mapping"),
            ),
            (
                "12-population-identity",
                Some("invalid_runtime_input/wrong-role-mapping"),
            ),
            ("13-header", Some("unknown_wire/unsupported-wire")),
            (
                "14-dangling-reference",
                Some("dangling_reference/absent-target-in-complete-population"),
            ),
            (
                "15-unknown-variant",
                Some("invalid_runtime_input/invalid-value"),
            ),
            (
                "16-not-an-object",
                Some("invalid_runtime_input/wrong-value-kind"),
            ),
            (
                "17-three-mutations",
                Some("duplicate_object/duplicate-identity"),
            ),
        ];
        let directory = concat!(env!("CARGO_MANIFEST_DIR"), "/../fuzz/corpus/snapshot_json");
        let mut names: Vec<String> = std::fs::read_dir(directory)
            .expect("the seed corpus exists")
            .map(|entry| {
                entry
                    .expect("a corpus entry")
                    .file_name()
                    .into_string()
                    .unwrap()
            })
            .collect();
        names.sort();
        let listed: Vec<&str> = EXPECTED.iter().map(|(name, _)| *name).collect();
        assert_eq!(names, listed, "the table lists every seed");
        let mut reached = BTreeSet::new();
        let mut mismatches = Vec::new();
        for (name, expected) in EXPECTED {
            let bytes = std::fs::read(format!("{directory}/{name}")).expect("a seed");
            assert!(
                !bytes.contains(&0),
                "a seed is NUL-free text for the binary check"
            );
            let planned = mutations(&bytes);
            assert_eq!(planned.is_empty(), expected.is_none(), "{name}");
            reached.extend(planned.iter().map(|mutation| mutation.class));
            let reports = run(&bytes).expect("the fixed unit compiles");
            for report in &reports {
                if let Err(violation) = oracle(report) {
                    panic!("{name} {bytes:?}: {violation:?}");
                }
            }
            let actual = first_refusal(&reports);
            if actual.as_deref() != expected {
                mismatches.push(format!("{name}: expected {expected:?}, got {actual:?}"));
            }
        }
        assert!(mismatches.is_empty(), "{mismatches:#?}");
        assert_eq!(reached.len(), CLASSES.len(), "every class has a seed");
    }
}
