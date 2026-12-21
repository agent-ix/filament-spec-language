// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-176 rule AG-1 for an acyclic `assume-guarantee` composition, the
//! parts the planner route and the native analyze route share: content
//! digests (FR-176 "Shared subject"), the `documents` member (FSpec FR-492
//! admission step 8), the used set of a `component-guarantee` result (FR-176
//! "Filling a slot by weakening", FR-492 admission step 5), the peer-slot
//! discharge rule (FR-492 admission step 7), the scope answer (FR-176
//! "Scope"), the topological slot order and the run members of the
//! discharge record (FSpec FR-489 "Outputs").

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{NodeKey, PathSegmentView};
use filament_semantic_value::temporal::StateClauseKind;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};
use sha2::{Digest as _, Sha256};

use super::declaration::{DerivedSlot, EnvSupplies, ItemRole, PlannerDeclaration, SlotRole};
use super::json::{array, check_members, count, object, require, string, Fault};
use super::key::{ClaimKind, ExtentClass, ItemKey, KeyWireError, SlotKey, TemporalItemKind};
use super::settle::fairness_value;

/// The temporal profile rule AG-1 governs (FR-176 "Scope").
const INFINITE_TRACE: &str = "filament.temporal.infinite-trace/v1";

/// The operation identity that heads a temporal clause node's path.
const TEMPORAL_CLAUSE: &str = "filament.op.temporal.clause";

/// FR-176's content digest: `sha256:` and the 64 lowercase hexadecimal
/// digits of the SHA-256 digest of `bytes`.
#[implements("FSpec-FR-176-AC-10")]
pub fn content_digest(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    // `sha256:` and two digits per byte.
    let mut text = String::with_capacity(71);
    text.push_str("sha256:");
    for nibble in digest.iter().flat_map(|byte| [byte >> 4, byte & 0x0f]) {
        // A nibble is below 16, so it always has a hexadecimal digit.
        text.push(char::from_digit(u32::from(nibble), 16).unwrap_or('0'));
    }
    text
}

/// The content digest of the canonical RFC 8785 bytes of `value`.
///
/// # Errors
///
/// [`KeyWireError`] when `value` has no canonical form.
pub fn canonical_digest(value: &Value) -> Result<String, KeyWireError> {
    canonical_bytes(value).map(|bytes| content_digest(&bytes))
}

fn canonical_bytes(value: &Value) -> Result<Vec<u8>, KeyWireError> {
    filament_canonical::to_vec(value, filament_canonical::Limits::new(u64::MAX))
        .map_err(|_| KeyWireError)
}

/// Whether `text` is a content digest as FR-176 spells it.
#[ix_trace_rs::string_edge]
fn is_content_digest(text: &str) -> bool {
    text.strip_prefix("sha256:").is_some_and(|hex| {
        hex.len() == 64
            && hex
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
    })
}

/// One `documents` entry: a snapshot or universe reference as the premise
/// requests spell it and the content digest of its bytes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DocumentDigest {
    /// The reference, as written.
    pub reference: Value,
    /// Its content digest.
    pub digest: String,
}

impl DocumentDigest {
    /// The entry as FR-492 writes it.
    #[implements("FSpec-FR-489-AC-17", "FSpec-FR-492-AC-26")]
    fn to_wire(&self) -> Value {
        json!({"reference": self.reference, "digest": self.digest})
    }
}

/// The digests of an operation's retained snapshot and universe bytes, keyed
/// by the canonical text of each document reference: what a context-bound
/// settlement compares a supplied `documents` digest with.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct RetainedDocuments(BTreeMap<Vec<u8>, String>);

impl RetainedDocuments {
    fn digest(&self, reference: &[u8]) -> Option<&str> {
        self.0.get(reference).map(String::as_str)
    }
}

/// What admission binds an `assume-guarantee` composition request to: the
/// digest of the request's canonical bytes and its `documents` entries.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RunBinding {
    /// The content digest of the request's canonical RFC 8785 bytes.
    pub run: String,
    /// The `documents` entries, in request order.
    pub documents: Vec<DocumentDigest>,
}

impl RunBinding {
    /// The entries of the documents a subject text names, in `documents`
    /// order.
    #[implements("FSpec-FR-492-AC-26", "FSpec-FR-489-AC-17")]
    pub(super) fn of_subject(&self, subject: &str) -> Vec<DocumentDigest> {
        let names: Vec<Value> = subject_references(subject);
        self.documents
            .iter()
            .filter(|entry| names.contains(&entry.reference))
            .cloned()
            .collect()
    }
}

/// The snapshot and universe references a request item's `subject` member
/// names (its `initial_states` and `universes`), without duplicates.
#[implements("FSpec-FR-492-AC-24")]
fn subject_references(subject: &str) -> Vec<Value> {
    let Ok(Value::Object(members)) = serde_json::from_str::<Value>(subject) else {
        return Vec::new();
    };
    let mut references = Vec::new();
    for name in ["initial_states", "universes"] {
        for reference in members
            .get(name)
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            if !references.contains(reference) {
                references.push(reference.clone());
            }
        }
    }
    references
}

/// FSpec FR-492 admission step 8 over a composition request: every entry is
/// `{reference, digest}` with a content digest, the entries ascend strictly
/// by the canonical bytes of `reference`, every reference a
/// `component-guarantee` slot's subject names has an entry, and on a
/// context-bound settlement each digest is the retained bytes' digest.
///
/// # Errors
///
/// `invalid-value` at the first offending entry, or at `/documents` for a
/// reference with no entry.
#[implements("FSpec-FR-492-AC-24")]
pub(super) fn admit_documents(
    declaration: &PlannerDeclaration,
    top: &Map<String, Value>,
    context: Option<&super::accounting::AccountingContext>,
) -> Result<RunBinding, Fault> {
    let retained = context.and_then(|context| context.documents.as_ref());
    let run =
        canonical_digest(&Value::Object(top.clone())).map_err(|_| Fault::invalid(String::new()))?;
    if declaration.role != ItemRole::Composition {
        return Ok(RunBinding {
            run,
            documents: Vec::new(),
        });
    }
    let entries = array(require(top, "documents", "")?, "/documents")?;
    let mut documents = Vec::with_capacity(entries.len());
    let mut previous: Option<Vec<u8>> = None;
    for (index, entry) in entries.iter().enumerate() {
        let pointer = format!("/documents/{index}");
        let members = object(entry, &pointer)?;
        check_members(members, &pointer, &["digest", "reference"], &[])?;
        let digest = string(
            require(members, "digest", &pointer)?,
            &format!("{pointer}/digest"),
        )?;
        let reference = require(members, "reference", &pointer)?;
        let key = canonical_bytes(reference).map_err(|_| Fault::invalid(pointer.clone()))?;
        let ordered = previous.as_ref().is_none_or(|before| *before < key);
        let retained_differs = retained
            .is_some_and(|retained| retained.digest(&key).is_some_and(|held| held != digest));
        if !is_content_digest(digest) || !ordered || retained_differs {
            return Err(Fault::invalid(pointer));
        }
        documents.push(DocumentDigest {
            reference: reference.clone(),
            digest: digest.to_owned(),
        });
        previous = Some(key);
    }
    for derived in &declaration.slots {
        let Some(key) = component_key(derived) else {
            continue;
        };
        let Some(temporal) = &key.temporal else {
            continue;
        };
        for reference in subject_references(&temporal.subject) {
            if !documents.iter().any(|entry| entry.reference == reference) {
                return Err(Fault::invalid("/documents".to_owned()));
            }
        }
    }
    Ok(RunBinding { run, documents })
}

/// The required top-level members of a settlement request: a composition
/// request also carries `documents` (FSpec FR-492 "Request").
#[implements("FSpec-FR-492-AC-24")]
pub(super) fn required_members(composition: bool) -> &'static [&'static str] {
    if composition {
        &["documents", "format", "item", "package", "slots"]
    } else {
        &["format", "item", "package", "slots"]
    }
}

/// The slot key of a `component-guarantee` slot.
pub(super) fn component_key(derived: &DerivedSlot) -> Option<&ItemKey> {
    match (&derived.role, &derived.key) {
        (SlotRole::ComponentGuarantee, SlotKey::Item(key)) => Some(key),
        _ => None,
    }
}

/// A premise result's `assumptions_used` (FSpec FR-492 "Premise result"):
/// absent is the empty set. On a slot, `derived` is the slot it fills: the
/// member is admitted only on a `component-guarantee` slot and only as a
/// strictly ascending subset of the slot key's `assumptions`. On a pool
/// entry (`derived` `None`) it is admitted as any strictly ascending set.
///
/// # Errors
///
/// `invalid-value` at `<pointer>/assumptions_used`.
#[implements("FSpec-FR-492-AC-23", "FSpec-FR-176-AC-11")]
pub(super) fn read_used(
    value: &Value,
    pointer: &str,
    derived: Option<&DerivedSlot>,
) -> Result<Vec<u64>, Fault> {
    let Some(used) = value.get("assumptions_used") else {
        return Ok(Vec::new());
    };
    let pointer = format!("{pointer}/assumptions_used");
    let allowed = match derived {
        Some(derived) => component_key(derived).map(|key| key.assumptions.as_slice()),
        None => Some(&[] as &[u64]),
    };
    let Some(allowed) = allowed else {
        return Err(Fault::invalid(pointer));
    };
    let mut set: Vec<u64> = Vec::new();
    for (index, member) in array(used, &pointer)?.iter().enumerate() {
        let at = count(member, &format!("{pointer}/{index}"))?;
        let ascending = set.last().is_none_or(|last| *last < at);
        if !ascending || (derived.is_some() && !allowed.contains(&at)) {
            return Err(Fault::invalid(pointer));
        }
        set.push(at);
    }
    Ok(set)
}

/// The peer's own `component-guarantee` slot of a `rely` or
/// `liveness-dependency` slot: the slot whose key claims the peer occurrence
/// over the premise's subject (FR-176 AG-1 condition 3).
pub(super) fn peer_slot(declaration: &PlannerDeclaration, index: usize) -> Option<usize> {
    let derived = declaration.slots.get(index)?;
    if !matches!(derived.role, SlotRole::Rely | SlotRole::LivenessDependency) {
        return None;
    }
    let occurrence = derived.peer_occurrence.as_ref()?;
    declaration.slots.iter().position(|candidate| {
        component_key(candidate).is_some_and(|key| {
            key.claim == *occurrence
                && key.temporal.as_ref().map(|temporal| &temporal.subject)
                    == derived.premise_subject.as_ref()
        })
    })
}

/// FSpec FR-492 admission step 7 under `assume-guarantee`: a `discharges`
/// entry that names a pool entry for a slot whose peer has its own
/// `component-guarantee` slot names a pool entry whose complete premise
/// result equals that slot's result.
///
/// # Errors
///
/// `invalid-value` at the `discharges` entry.
#[implements("FSpec-FR-492-AC-26")]
pub(super) fn admit_peer_discharges(
    declaration: &PlannerDeclaration,
    top: &Map<String, Value>,
) -> Result<(), Fault> {
    let Some(entries) = top.get("discharges").and_then(Value::as_array) else {
        return Ok(());
    };
    let slots = top.get("slots").and_then(Value::as_array);
    let pool = top.get("guarantees").and_then(Value::as_array);
    for (index, entry) in entries.iter().enumerate() {
        let (Some(slot), Some(guarantee)) = (
            entry.get("slot").and_then(Value::as_u64),
            entry.get("guarantee").and_then(Value::as_u64),
        ) else {
            continue;
        };
        let Some(peer) = usize::try_from(slot)
            .ok()
            .and_then(|slot| peer_slot(declaration, slot))
        else {
            continue;
        };
        let own = slots
            .and_then(|slots| slots.get(peer))
            .and_then(|slot| slot.get("result"));
        let offered =
            pool.and_then(|pool| usize::try_from(guarantee).ok().and_then(|at| pool.get(at)));
        if own.is_none() || own != offered {
            return Err(Fault::invalid(format!("/discharges/{index}")));
        }
    }
    Ok(())
}

/// Why a composition is outside rule AG-1 (FR-176 "Scope").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScopeReason {
    /// A guarantee is not an infinite-trace temporal formula item.
    ItemKind,
    /// An edge's two ends are not one shared subject.
    Subject,
    /// An edge's bounded peer is not proved over the same extent.
    Extent,
}

impl ScopeReason {
    /// The reason as the diagnostic spells it.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ItemKind => "item-kind",
            Self::Subject => "subject",
            Self::Extent => "extent",
        }
    }
}

/// The temporal profile a temporal clause node names, when the node is one.
#[implements("FSpec-FR-176-AC-9")]
fn clause_profile(node: &NodeKey) -> Option<String> {
    let mut path = node.view().path().skip_while(
        |segment| !matches!(segment, PathSegmentView::Text(text) if *text == TEMPORAL_CLAUSE),
    );
    path.next()?;
    match path.next()? {
        PathSegmentView::Text(profile) => Some(profile.to_owned()),
        PathSegmentView::Node(_) => None,
    }
}

/// The first slot, in slot order, that puts the composition outside rule
/// AG-1, with its reason (FR-176 "Scope"), from the declaration's facts and
/// `bounds`, the extent bounds of each `component-guarantee` slot's request
/// item.
#[implements("FSpec-FR-176-AC-9", "FSpec-FR-492-AC-27")]
pub(super) fn scope_answer(
    declaration: &PlannerDeclaration,
    bounds: &dyn Fn(usize) -> Option<Vec<Value>>,
) -> Option<(usize, ScopeReason)> {
    scope_of(declaration, bounds).map(|answer| (answer.slot, answer.reason))
}

/// What puts a composition outside rule AG-1 (FR-176 "Scope").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScopeAnswer {
    /// The first slot, in slot order, that decides.
    pub slot: usize,
    /// Why.
    pub reason: ScopeReason,
    /// The `component-guarantee` slot of the guarantee that is out of scope,
    /// or of the edge's assuming end.
    pub guarantee: usize,
    /// The edge's peer `component-guarantee` slot; `None` for `item-kind`.
    pub peer: Option<usize>,
}

/// [`scope_answer`] with the deciding slots. An edge's two guarantees are
/// over one shared subject when their slot keys show one subject and their
/// component packages hold the same effective operation contracts; a
/// package whose contracts were not read shares no subject. A bounded peer
/// is proved over the same extent only by a bounded guarantee whose request
/// item has the same bounds. `bounds` is `None` for a slot with no request
/// item: such a slot is unfilled, so its guarantee is never proved and the
/// composition is never `proved` through the edge.
#[implements("FSpec-FR-176-AC-9", "FSpec-FR-176-AC-10", "FR-1044-AC-17")]
#[ix_trace_rs::string_edge]
pub fn scope_of(
    declaration: &PlannerDeclaration,
    bounds: &dyn Fn(usize) -> Option<Vec<Value>>,
) -> Option<ScopeAnswer> {
    for (index, derived) in declaration.slots.iter().enumerate() {
        if let Some(key) = component_key(derived) {
            let formula = key.kind == ClaimKind::TemporalSatisfaction
                && key
                    .temporal
                    .as_ref()
                    .is_some_and(|temporal| temporal.item_kind == TemporalItemKind::Formula);
            let profile = clause_profile(key.claim.node());
            if !formula || profile.is_some_and(|profile| profile != INFINITE_TRACE) {
                return Some(ScopeAnswer {
                    slot: index,
                    reason: ScopeReason::ItemKind,
                    guarantee: index,
                    peer: None,
                });
            }
            continue;
        }
        let Some(peer) = peer_slot(declaration, index) else {
            continue;
        };
        let Some(peer_key) = declaration.slots.get(peer).and_then(component_key) else {
            continue;
        };
        for guarantee in guarantees_on(declaration, peer) {
            let Some(own) = declaration.slots.get(guarantee).and_then(component_key) else {
                continue;
            };
            let edge = |reason| ScopeAnswer {
                slot: index,
                reason,
                guarantee,
                peer: Some(peer),
            };
            let contracts = |slot| declaration.contracts.get(&slot);
            let same_contracts = matches!(
                (contracts(guarantee), contracts(peer)),
                (Some(own), Some(theirs)) if own == theirs
            );
            if !shared_subject(own, peer_key) || !same_contracts {
                return Some(edge(ScopeReason::Subject));
            }
            let other_bounds = matches!(
                (bounds(guarantee), bounds(peer)),
                (Some(own), Some(theirs)) if own != theirs
            );
            if peer_key.extent == ExtentClass::Bounded
                && (own.extent != ExtentClass::Bounded || other_bounds)
            {
                return Some(edge(ScopeReason::Extent));
            }
        }
    }
    None
}

/// A component package's effective operation contracts (FR-176 "Shared
/// subject"): the `pre` and `post` clauses among `clauses`, sorted by
/// clause key.
#[implements("FSpec-FR-176-AC-10")]
pub(crate) fn contracts_of(
    clauses: impl IntoIterator<Item = (StateClauseKind, NodeKey)>,
) -> Vec<(StateClauseKind, NodeKey)> {
    let mut contracts: Vec<_> = clauses
        .into_iter()
        .filter(|(kind, _)| {
            matches!(
                kind,
                StateClauseKind::Precondition | StateClauseKind::Postcondition
            )
        })
        .collect();
    contracts.sort_by(|left, right| left.1.cmp(&right.1));
    contracts
}

/// Whether two guarantee items are over one shared subject as far as the
/// slot keys show it (FR-176 "Shared subject"): the same model (the subject
/// identity after the component package) and the same
/// snapshot, universe and bound members. The component package that carries
/// a clause is not part of the subject; the content digests of the named
/// documents are compared through `documents`.
#[implements("FSpec-FR-176-AC-10")]
fn shared_subject(own: &ItemKey, peer: &ItemKey) -> bool {
    let members = |key: &ItemKey| {
        key.temporal
            .as_ref()
            .and_then(|temporal| serde_json::from_str::<Value>(&temporal.subject).ok())
            .map(|mut subject| {
                if let Some(members) = subject.as_object_mut() {
                    members.remove("package");
                    // `<package> using <model>`: the model is the subject's.
                    let model = members
                        .get("identity")
                        .and_then(Value::as_str)
                        .map(|identity| {
                            identity
                                .rsplit(" using ")
                                .next()
                                .unwrap_or(identity)
                                .to_owned()
                        });
                    if let Some(model) = model {
                        members.insert("identity".to_owned(), Value::String(model));
                    }
                }
                subject
            })
    };
    members(own) == members(peer)
}

/// The `component-guarantee` slots whose assumption set names `peer`.
fn guarantees_on(declaration: &PlannerDeclaration, peer: usize) -> Vec<usize> {
    let peer = u64::try_from(peer).unwrap_or(u64::MAX);
    declaration
        .slots
        .iter()
        .enumerate()
        .filter(|(_, derived)| {
            component_key(derived).is_some_and(|key| key.assumptions.contains(&peer))
        })
        .map(|(index, _)| index)
        .collect()
}

/// The scope answer's FR-331 diagnostic.
#[implements("FSpec-FR-492-AC-27")]
pub(super) fn scope_diagnostic(slot: usize, reason: ScopeReason) -> Value {
    json!({
        "code": "unsupported_projection",
        "cause": "unsupported-requested-capability",
        "detail": {
            "kind": "composition",
            "form": "assume-guarantee",
            "slot": slot,
            "reason": reason.as_str(),
        }
    })
}

/// The `component-guarantee` slot indices in topological order of the
/// assumption graph, a guarantee after every peer it assumes; ties by slot
/// index.
#[implements("FSpec-FR-492-AC-26")]
pub(super) fn topological_order(declaration: &PlannerDeclaration) -> Vec<usize> {
    let guarantees: BTreeMap<usize, BTreeSet<usize>> = declaration
        .slots
        .iter()
        .enumerate()
        .filter_map(|(index, derived)| {
            component_key(derived).map(|key| {
                let peers = key
                    .assumptions
                    .iter()
                    .filter_map(|peer| usize::try_from(*peer).ok())
                    .collect();
                (index, peers)
            })
        })
        .collect();
    let mut order: Vec<usize> = Vec::with_capacity(guarantees.len());
    while order.len() < guarantees.len() {
        let next = guarantees.iter().find(|(index, peers)| {
            !order.contains(index)
                && peers
                    .iter()
                    .all(|peer| order.contains(peer) || !guarantees.contains_key(peer))
        });
        match next {
            Some((index, _)) => order.push(*index),
            None => break,
        }
    }
    order
}

/// One environment record used as an assumption: its name and the digest of
/// its canonical bytes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct EnvironmentDigest {
    /// The record's name.
    pub(super) name: String,
    /// The content digest of its canonical RFC 8785 bytes.
    pub(super) digest: String,
}

impl EnvironmentDigest {
    /// The entry as the discharge record and `conditional_on` write it.
    #[implements("FSpec-FR-492-AC-28")]
    pub(super) fn to_wire(&self) -> Value {
        json!({"name": self.name, "digest": self.digest})
    }
}

/// The run members of an `assume-guarantee` discharge record (FSpec FR-489
/// "Outputs").
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct RunRecord {
    /// The content digest of the request the composition was settled from.
    pub(super) run: String,
    /// The `component-guarantee` slots in the order AG-1 discharged them.
    pub(super) order: Vec<usize>,
    /// The conclusion fairness, in FR-490's scheduling shape.
    pub(super) fairness: Vec<Value>,
    /// The environment records used as assumptions.
    pub(super) environment: Vec<EnvironmentDigest>,
}

impl RunRecord {
    /// The record's run members, written into `record`.
    #[implements("FSpec-FR-489-AC-17", "FSpec-FR-492-AC-26")]
    pub(super) fn write(&self, record: &mut Map<String, Value>) {
        record.insert("rule".to_owned(), json!("assume-guarantee"));
        record.insert("run".to_owned(), json!({"digest": self.run}));
        record.insert("order".to_owned(), json!(self.order));
        record.insert("fairness".to_owned(), Value::Array(self.fairness.clone()));
        record.insert(
            "environment".to_owned(),
            Value::Array(
                self.environment
                    .iter()
                    .map(EnvironmentDigest::to_wire)
                    .collect(),
            ),
        );
    }
}

/// The conclusion fairness of `declaration`: every `supplies` constraint,
/// then every environment scheduling constraint, in declaration order.
///
/// # Errors
///
/// [`KeyWireError`] when a constraint cannot be written.
#[implements("FSpec-FR-489-AC-17")]
pub(super) fn conclusion_fairness(
    declaration: &PlannerDeclaration,
) -> Result<Vec<Value>, KeyWireError> {
    let mut fairness = Vec::new();
    for constraint in &declaration.supplies {
        fairness.push(fairness_value(constraint)?);
    }
    for member in &declaration.environment {
        if let EnvSupplies::Fairness(premise) = &member.supplies {
            fairness.push(fairness_value(&premise.constraint)?);
        }
    }
    Ok(fairness)
}

/// The per-slot members of a `component-guarantee` discharge entry (FSpec
/// FR-489 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ComponentDischarge {
    /// The slot key's assumption set `A(G)`.
    pub(super) assumptions: Vec<u64>,
    /// The used set `U(G)`.
    pub(super) assumptions_used: Vec<u64>,
    /// The premise's FR-331 request position in the run.
    pub(super) request_index: u64,
    /// The slot key, as written.
    pub(super) key: Value,
    /// The premise subject's snapshot and universe digests.
    pub(super) documents: Vec<DocumentDigest>,
    /// The digest of the premise certificate's bytes, when it carries one.
    pub(super) certificate: Option<String>,
}

impl ComponentDischarge {
    /// The members, written into a discharge entry.
    #[implements("FSpec-FR-489-AC-17", "FSpec-FR-492-AC-26")]
    pub(super) fn write(&self, entry: &mut Map<String, Value>) {
        entry.insert("assumptions".to_owned(), json!(self.assumptions));
        entry.insert("assumptions_used".to_owned(), json!(self.assumptions_used));
        entry.insert(
            "premise".to_owned(),
            json!({"request_index": self.request_index, "key": self.key}),
        );
        entry.insert(
            "documents".to_owned(),
            Value::Array(self.documents.iter().map(DocumentDigest::to_wire).collect()),
        );
        entry.insert(
            "certificate".to_owned(),
            self.certificate
                .as_ref()
                .map_or(Value::Null, |digest| json!(digest)),
        );
    }
}

#[cfg(test)]
#[path = "ag1_tests.rs"]
pub(super) mod tests;
