// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-222, FR-223 and FR-229 (ADR-025 RA-1 to RA-8, PSC-1 to PSC-6; FSpec
//! FR-437): [`Ra`], the RC11 release-acquire memory model through the seam,
//! with the partial SC order of the `seq_cst` accesses and fences.
//!
//! The component is, for each shared location, its messages in modification
//! order (mo), each with a value, a message view and an attached mark; each
//! thread's current, acquire and release views; the global `seq_cst` fence
//! view `S`; and the SC event graph `P` with its summaries `F(ℓ)`. A thread
//! outside every `ra` `parallel` has no views and applies in place.
//!
//! - A load reads any message at or after its thread's current view; a store
//!   inserts a message at any slot after it, but not directly before an
//!   attached message; a read-modify-write reads a message with no attached
//!   successor and inserts directly after it, attached. Each choice is a
//!   separate transition, named by its depth from the mo-last message.
//! - A fence moves views by its ordering; a `seq_cst` one also joins `S`.
//! - A `seq_cst` access or fence is an SC event: it is enabled with a
//!   message or slot choice only when the graph with its edges stays
//!   acyclic (PSC-3).
//! - `fork` copies the parent's views to each branch; `join` sets the
//!   parent's views to the join of its branches'; a `send` carries the
//!   sender's current view and its `receive` joins it into the receiver's.
//! - After every step, a message earlier in mo than every thread's current
//!   view is removed with the SC events on it (RA-7, PSC-4). After an outermost
//!   `join` the component is empty: each location's model-state cell holds
//!   its mo-last message's value throughout, so atoms read the model state.
//!
//! For each shared location some attempt accesses non-atomically the
//! component also holds a race summary and every view its race Booleans
//! (ADR-025 DR-3; FSpec FR-438, FR-224). An access decides the data race it
//! completes from its pre-state over its thread's current view, records
//! itself in the summary and updates the Booleans of every carrier, and only
//! then applies RA-2 to RA-4; the view a queued `send` carries is updated
//! alike ([`MemoryModel::carried_after`]). The race goes to the step as
//! [`Chosen::race`]; [`super::race`] holds the parts another model with
//! happens-before carriers shares.
//!
//! Messages and events carry ids that only this module reads; the state key
//! names them by depth and rank, so equal futures share one key.
//!
//! The partial SC order built here is `po`, `hb|loc`, `mo` and `rb` between
//! SC accesses, and `po` and `hb` between fences. RC11's `po|≠loc ; hb ;
//! po|≠loc` clause and its fence clause through `eco` are not built: PSC-2's
//! frontier does not decide them, and a `seq_cst` fence's happens-before
//! reach is carried by `S` (RA-5); STD-239. A collected SC event leaves its
//! predecessors to its thread's later events (STD-246). A fence leaves only
//! when every retained view's frontier has advanced past it (PSC-4), and
//! `S` carries the fence-to-fence edges (STD-247). Garbage collection pins a message
//! by the running threads' current views alone, and a store or local access
//! observes its thread's current view (STD-240). The typed form of a view's
//! frontier and of the SC event graph in the key is this module's (STD-241).

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_canonical::{Encode, Error, Limits, Sink, Writer};
use filament_checked::model::protocol::AccessClass;
use filament_exact::{Bounds, Stop, StorageBox, StorageBudget, Value};
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::protocol::AccessOrdering;
use ix_trace_rs::implements;

use super::access::location_enc;
use super::fairness::ProtocolFairness;
use super::footprint::ProtocolLocation;
use super::identity::IdentityValue;
use super::identity::{PathStep, ThreadPath};
use super::memory::borrowed::{self, MemoryKey};
use super::memory::{
    Access, CarriedKey, Chosen, FootprintStep, GatedStep, MemoryBranch, MemoryChoice, MemoryModel,
    MemoryStep, Read, ReadChoice, SharedCell, Written,
};
use super::race::{
    clear_read, clear_write, join_maps, race_map_retained_bytes, set_read, set_write, AccessRecord,
    DataRace, RaceMap, RaceSummary,
};
use super::tso::DEFAULT_MEMORY_BOUND;
use crate::simulation::footprint::{Footprint, Location};
use crate::simulation::model::encode::EncodeAdmission;
use crate::simulation::model::encode::{
    keyed_name, map_enc, sorted_map_enc, untyped_value_enc, Canonicalizer, Enc, KeyName,
};
use crate::simulation::model::{Cell, ModelSimState};

/// A message's or an SC event's id: stable inside one state lineage, never
/// part of a key.
type Id = u64;

/// FR-222: the RC11 release-acquire memory model, with its message bound
/// (FR-225).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Ra {
    max_messages: u64,
}

impl Ra {
    /// `Ra` with at most `max_messages` live messages per location.
    pub fn new(max_messages: u64) -> Self {
        Self { max_messages }
    }

    /// The bound it runs under.
    pub fn max_messages(&self) -> u64 {
        self.max_messages
    }
}

impl Default for Ra {
    /// The published default bound, 4 (ADR-025 MB-2).
    fn default() -> Self {
        Self::new(DEFAULT_MEMORY_BOUND)
    }
}

/// One message of a location (RA-1).
#[derive(Clone, Debug)]
struct Message {
    id: Id,
    value: Option<StorageBox<Value>>,
    enc: Enc,
    view: View,
    /// An RMW wrote it directly after its predecessor.
    attached: bool,
}

/// A view (RA-1): one message per shared location, with PSC-2's frontier:
/// for each thread, the latest SC event of that thread that happens before
/// the view, and its `race` member, the Booleans of the race summary
/// (ADR-025 DR-3).
#[derive(Clone, Debug, Default)]
struct View {
    at: BTreeMap<Location, Id>,
    frontier: BTreeMap<ThreadPath, Id>,
    race: RaceMap,
}

/// A thread's three views (RA-1).
#[derive(Clone, Debug)]
struct Views {
    cur: View,
    acq: View,
    rel: BTreeMap<Location, View>,
}

/// One shared location: the cell it names in the model state and its
/// messages, oldest first.
#[derive(Clone, Debug)]
struct Shared {
    cell: Cell,
    messages: Vec<Message>,
    /// The location's typed canonical form, an [`Enc::Shared`] found and
    /// written once for every key and member that names it.
    key: Enc,
}

impl Shared {
    /// The location's typed canonical form.
    fn enc(&self) -> Enc {
        self.key.clone()
    }
}

/// What an SC event is (PSC-1).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum EventKind {
    Read,
    Write,
    Rmw,
    Fence,
}

impl EventKind {
    fn text(self) -> &'static str {
        match self {
            Self::Read => "read",
            Self::Write => "write",
            Self::Rmw => "rmw",
            Self::Fence => "fence",
        }
    }
}

/// A live SC event: a `seq_cst` access or fence, with its thread, kind,
/// location and the messages it read and wrote (PSC-1).
#[derive(Clone, Debug)]
struct ScEvent {
    thread: ThreadPath,
    kind: EventKind,
    location: Option<Location>,
    read: Option<Id>,
    write: Option<Id>,
}

/// The view a `send` carries with its entry (RA-6).
#[derive(Clone, Debug)]
pub struct CarriedView(View);

impl CarriedView {
    /// A view that carries only the race Booleans `race`, as a model with no
    /// message views sends (ADR-025 DR-3).
    pub(super) fn of_race(race: RaceMap) -> Self {
        Self(View {
            race,
            ..View::default()
        })
    }

    /// The race Booleans the view carries.
    pub(super) fn race(&self) -> &RaceMap {
        &self.0.race
    }

    /// The race Booleans the view carries, to update.
    pub(super) fn race_mut(&mut self) -> &mut RaceMap {
        &mut self.0.race
    }
}

/// `Ra`'s component (RA-1, PSC-1).
#[derive(Clone, Debug, Default)]
pub struct RaComponent {
    /// Each location and each thread's views are shared with the states
    /// cloned from this one until one of them writes it, so a retained state
    /// graph holds each unchanged one once.
    shared: BTreeMap<Location, Arc<Shared>>,
    /// The race summary of each location with a non-atomic access (DR-3).
    races: BTreeMap<Location, RaceSummary>,
    threads: BTreeMap<ThreadPath, Arc<Views>>,
    /// `S`, the global `seq_cst` fence view.
    sc: View,
    events: BTreeMap<Id, ScEvent>,
    /// `P`: `(e, x)` when `e` precedes `x` in `psc`, transitively closed.
    order: BTreeSet<(Id, Id)>,
    /// `F(ℓ)`: the live SC events that precede every later SC write to `ℓ`
    /// and every SC read of a retained message at `ℓ`.
    fronts: BTreeMap<Location, BTreeSet<Id>>,
    /// The live SC events that precede every later SC event of a thread,
    /// whatever its location: what a removed event of that thread owed its
    /// thread's later events (PSC-4; STD-246).
    owed: BTreeMap<ThreadPath, BTreeSet<Id>>,
    next: Id,
}

impl PartialEq for RaComponent {
    fn eq(&self, other: &Self) -> bool {
        self.enc() == other.enc()
    }
}

impl Eq for RaComponent {}

/// FSpec FR-437: the state key's `memory` member maps each
/// `{"type":"messages","location":<location>}` to its sequence, each
/// `{"type":"views","thread":<path>}` to its three views, `{"type":
/// "sc-view"}` to `S` and `{"type":"sc-graph"}` to the SC event graph.
/// FSpec FR-438 adds each `{"type":"race-summary","location":<location>}`
/// to the location's race summary, and a `race` member to every view.
impl Encode for RaComponent {
    #[implements("FR-120-AC-42")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        self.write_borrowed(Limits::new(u64::MAX), writer, &mut EncodeAdmission::Legacy)
    }
}

/// `values` as an array in ascending canonical bytes, each carrying its
/// RFC 8785 bytes; one that does not encode (`None`) makes the array
/// unencodable, so the key refuses.
fn sorted_keyed(values: Vec<Canonical>) -> Enc {
    let mut keyed = Vec::with_capacity(values.len());
    for (bytes, value) in values {
        let Some(bytes) = bytes else {
            return Enc::Unencodable("an SC event or edge");
        };
        keyed.push((bytes, value));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    Enc::Array(keyed.into_iter().map(|(_, value)| value).collect())
}

/// A value with its RFC 8785 bytes, `None` when it does not encode.
type Canonical = (Option<Vec<u8>>, Enc);

/// `value`'s RFC 8785 bytes, `None` when it does not encode.
fn canonical(value: &Enc) -> Option<Vec<u8>> {
    Canonicalizer::default()
        .to_vec(value, Limits::new(u64::MAX))
        .ok()
}

/// The names one encoding of a component writes into many maps: each
/// location's and each thread's form with the RFC 8785 bytes that order the
/// maps they key, encoded once per encoding rather than once per map.
#[derive(Default)]
struct Names {
    locations: RefCell<BTreeMap<Location, KeyName>>,
    threads: RefCell<BTreeMap<ThreadPath, KeyName>>,
}

impl Names {
    /// `location`'s map-key bytes and form, `named` by the component.
    fn location(&self, location: &Location, named: impl FnOnce() -> Enc) -> KeyName {
        self.locations
            .borrow_mut()
            .entry(location.clone())
            .or_insert_with(|| keyed_name(named()))
            .clone()
    }

    /// `thread`'s map-key bytes and form.
    fn thread(&self, thread: &ThreadPath) -> KeyName {
        self.threads
            .borrow_mut()
            .entry(thread.clone())
            .or_insert_with(|| keyed_name(thread.enc()))
            .clone()
    }
}

/// The depth of position `position` in a sequence of `len` messages.
fn depth(len: usize, position: usize) -> u64 {
    u64::try_from(len.saturating_sub(position + 1)).unwrap_or(u64::MAX)
}

/// Whether the access loads with acquire strength (RA-2).
pub(super) fn acquires(ordering: Option<AccessOrdering>) -> bool {
    matches!(
        ordering,
        Some(AccessOrdering::Acquire | AccessOrdering::AcqRel | AccessOrdering::SeqCst)
    )
}

/// Whether the access stores with release strength (RA-3).
pub(super) fn releases(ordering: Option<AccessOrdering>) -> bool {
    matches!(
        ordering,
        Some(AccessOrdering::Release | AccessOrdering::AcqRel | AccessOrdering::SeqCst)
    )
}

/// The position of message `id` in `location`'s sequence.
fn position(
    shared: &BTreeMap<Location, Arc<Shared>>,
    location: &Location,
    id: Id,
) -> Option<usize> {
    shared
        .get(location)?
        .messages
        .iter()
        .position(|message| message.id == id)
}

/// `into` joined with `from`: for each location the later message, for each
/// thread the later SC event, and the race Booleans or-ed (DR-3). A message
/// no longer live is skipped.
fn join(shared: &BTreeMap<Location, Arc<Shared>>, into: &mut View, from: &View) {
    for (location, id) in &from.at {
        let Some(theirs) = position(shared, location, *id) else {
            continue;
        };
        let ahead = into
            .at
            .get(location)
            .and_then(|mine| position(shared, location, *mine))
            .is_none_or(|mine| theirs > mine);
        if ahead {
            into.at.insert(location.clone(), *id);
        }
    }
    for (thread, id) in &from.frontier {
        let latest = into.frontier.entry(thread.clone()).or_insert(*id);
        if *latest < *id {
            *latest = *id;
        }
    }
    join_maps(&mut into.race, &from.race);
}

impl Views {
    /// These views joined with `other`'s.
    fn join(&mut self, shared: &BTreeMap<Location, Arc<Shared>>, other: &Self) {
        join(shared, &mut self.cur, &other.cur);
        join(shared, &mut self.acq, &other.acq);
        for (location, view) in &other.rel {
            join(shared, self.rel.entry(location.clone()).or_default(), view);
        }
    }
}

impl RaComponent {
    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    fn write_borrowed<S: Sink + ?Sized>(
        &self,
        limits: Limits,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        writer.admit_work(filament_canonical::WorkKind::DocumentVisit, 1)?;
        if self.shared.is_empty() {
            return borrowed::write_map(
                std::iter::empty::<(MemoryKey<'_>, ())>(),
                limits,
                writer,
                admission,
                |(), _, _| Ok(()),
            );
        }
        #[derive(Clone, Copy)]
        enum Row<'a> {
            Messages(&'a Shared),
            Summary(&'a RaceSummary),
            Views(&'a Views),
            Sc,
            Graph,
        }
        let messages = self.shared.iter().map(|(location, shared)| {
            (
                MemoryKey::TaggedLocation("messages", self, location),
                Row::Messages(shared.as_ref()),
            )
        });
        let summaries = self.races.iter().map(|(location, summary)| {
            (
                MemoryKey::TaggedLocation("race-summary", self, location),
                Row::Summary(summary),
            )
        });
        let views = self.threads.iter().map(|(thread, views)| {
            (
                MemoryKey::Tagged("views", "thread", IdentityValue::Thread(thread)),
                Row::Views(views.as_ref()),
            )
        });
        let global = [
            (MemoryKey::Tag("sc-view"), Row::Sc),
            (MemoryKey::Tag("sc-graph"), Row::Graph),
        ]
        .into_iter();
        borrowed::write_map(
            messages.chain(summaries).chain(views).chain(global),
            limits,
            writer,
            admission,
            |row, writer, admission| match row {
                Row::Messages(shared) => {
                    writer.begin_object()?;
                    writer.name("type")?;
                    writer.string("sequence")?;
                    writer.name("elements")?;
                    writer.begin_array()?;
                    for message in &shared.messages {
                        writer.admit_work(filament_canonical::WorkKind::DocumentVisit, 1)?;
                        writer.begin_object()?;
                        writer.name("value")?;
                        message.enc.encode_admitted(writer, admission)?;
                        writer.name("view")?;
                        self.write_borrowed_view(&message.view, limits, writer, admission)?;
                        writer.name("attached")?;
                        writer.bool(message.attached)?;
                        writer.end_object()?;
                    }
                    writer.end_array()?;
                    writer.end_object()
                }
                Row::Summary(summary) => {
                    self.write_borrowed_summary(summary, limits, writer, admission)
                }
                Row::Views(views) => {
                    writer.begin_object()?;
                    writer.name("cur")?;
                    self.write_borrowed_view(&views.cur, limits, writer, admission)?;
                    writer.name("acq")?;
                    self.write_borrowed_view(&views.acq, limits, writer, admission)?;
                    writer.name("rel")?;
                    borrowed::write_map(
                        views
                            .rel
                            .iter()
                            .map(|(location, view)| (MemoryKey::Location(self, location), view)),
                        limits,
                        writer,
                        admission,
                        |view, writer, admission| {
                            self.write_borrowed_view(view, limits, writer, admission)
                        },
                    )?;
                    writer.end_object()
                }
                Row::Sc => self.write_borrowed_view(&self.sc, limits, writer, admission),
                Row::Graph => self.write_borrowed_graph(limits, writer, admission),
            },
        )
    }

    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    fn write_borrowed_view<S: Sink + ?Sized>(
        &self,
        view: &View,
        limits: Limits,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("type")?;
        writer.string("view")?;
        let mut at = Vec::new();
        for (location, selected) in &view.at {
            writer.admit_work(
                filament_canonical::WorkKind::DocumentVisit,
                self.shared.len().saturating_add(1),
            )?;
            let Some(shared) = self.shared.get(location) else {
                continue;
            };
            if shared.messages.is_empty() {
                continue;
            }
            writer.admit_work(
                filament_canonical::WorkKind::DocumentVisit,
                shared.messages.len(),
            )?;
            let position = shared
                .messages
                .iter()
                .position(|message| message.id == *selected)
                .unwrap_or(0);
            writer.reserve_list(&mut at, 1)?;
            writer.admit_initialized(
                filament_canonical::InitializedKind::EncodeTask,
                std::mem::size_of::<(MemoryKey<'_>, u64)>(),
            )?;
            at.push((
                MemoryKey::Location(self, location),
                depth(shared.messages.len(), position),
            ));
        }
        writer.name("at")?;
        borrowed::write_map(
            at.into_iter(),
            limits,
            writer,
            admission,
            |depth, writer, admission| {
                IdentityValue::Ordinal(depth).write_admitted(writer, admission)
            },
        )?;
        let mut frontier = Vec::new();
        for (thread, latest) in &view.frontier {
            writer.admit_work(
                filament_canonical::WorkKind::DocumentVisit,
                self.events.len().saturating_add(1),
            )?;
            let covered = self
                .events
                .iter()
                .filter(|(id, event)| event.thread == *thread && *id <= latest)
                .count();
            if covered > 0 {
                writer.reserve_list(&mut frontier, 1)?;
                writer.admit_initialized(
                    filament_canonical::InitializedKind::EncodeTask,
                    std::mem::size_of::<(MemoryKey<'_>, usize)>(),
                )?;
                frontier.push((MemoryKey::Value(IdentityValue::Thread(thread)), covered));
            }
        }
        writer.name("frontier")?;
        borrowed::write_map(
            frontier.into_iter(),
            limits,
            writer,
            admission,
            |count, writer, _| borrowed::write_count(count as u128, writer),
        )?;
        if !self.races.is_empty() {
            writer.name("race")?;
            self.write_borrowed_race(&view.race, limits, writer, admission)?;
        }
        writer.end_object()
    }

    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    fn write_borrowed_graph<S: Sink + ?Sized>(
        &self,
        limits: Limits,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("events")?;
        borrowed::write_sorted(
            self.events.keys().map(|id| MemoryKey::Event(self, *id)),
            limits,
            writer,
            admission,
        )?;
        writer.name("edges")?;
        borrowed::write_sorted(
            self.order
                .iter()
                .map(|(left, right)| MemoryKey::Edge(self, *left, *right)),
            limits,
            writer,
            admission,
        )?;
        writer.name("owed")?;
        borrowed::write_map(
            self.owed
                .iter()
                .map(|(thread, events)| (MemoryKey::Value(IdentityValue::Thread(thread)), events)),
            limits,
            writer,
            admission,
            |events, writer, admission| {
                borrowed::write_sorted(
                    events.iter().map(|id| MemoryKey::Event(self, *id)),
                    limits,
                    writer,
                    admission,
                )
            },
        )?;
        writer.name("summaries")?;
        borrowed::write_map(
            self.fronts
                .iter()
                .map(|(location, events)| (MemoryKey::Location(self, location), events)),
            limits,
            writer,
            admission,
            |events, writer, admission| {
                borrowed::write_sorted(
                    events.iter().map(|id| MemoryKey::Event(self, *id)),
                    limits,
                    writer,
                    admission,
                )
            },
        )?;
        writer.end_object()
    }

    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    pub(super) fn write_borrowed_location<S: Sink + ?Sized>(
        &self,
        location: &Location,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        writer.admit_work(
            filament_canonical::WorkKind::DocumentVisit,
            self.shared.len().saturating_add(1),
        )?;
        if let Some(shared) = self.shared.get(location) {
            return shared.key.encode_admitted(writer, admission);
        }
        writer.begin_object()?;
        writer.name("type")?;
        writer.string("location")?;
        match location {
            Location::Field { object, field } => {
                writer.name("object")?;
                IdentityValue::Reference(object).write_admitted(writer, admission)?;
                writer.name("field")?;
                writer.admit_work(
                    filament_canonical::WorkKind::DocumentVisit,
                    field.node.len(),
                )?;
                writer.string(
                    field
                        .node
                        .rsplit_once('/')
                        .map_or(field.node.as_str(), |(_, name)| name),
                )?;
            }
            Location::AnyField { field } => {
                writer.admit_work(
                    filament_canonical::WorkKind::DocumentVisit,
                    field.node.len(),
                )?;
                let (owner, name) = field
                    .node
                    .rsplit_once('/')
                    .unwrap_or((field.node.as_str(), field.node.as_str()));
                writer.name("object_type")?;
                writer.string(owner)?;
                writer.name("field")?;
                writer.string(name)?;
            }
            Location::Membership { population, .. } | Location::AnyMembership { population } => {
                writer.name("population")?;
                writer.string(&population.node)?;
            }
            Location::Protocol(_) => {
                return Err(borrowed::unavailable(admission, "a protocol location"))
            }
        }
        writer.end_object()
    }

    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    pub(super) fn write_borrowed_event<S: Sink + ?Sized>(
        &self,
        id: Id,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        writer.admit_work(
            filament_canonical::WorkKind::DocumentVisit,
            self.events.len().saturating_add(1),
        )?;
        let Some(event) = self.events.get(&id) else {
            return writer.null();
        };
        writer.begin_object()?;
        writer.name("thread")?;
        IdentityValue::Thread(&event.thread).write_admitted(writer, admission)?;
        writer.name("kind")?;
        writer.string(event.kind.text())?;
        if let Some(location) = &event.location {
            writer.name("location")?;
            self.write_borrowed_location(location, writer, admission)?;
            writer.admit_work(
                filament_canonical::WorkKind::DocumentVisit,
                self.shared.len().saturating_add(1),
            )?;
            if let Some(shared) = self.shared.get(location) {
                for (name, selected) in [("read", event.read), ("write", event.write)] {
                    writer.admit_work(
                        filament_canonical::WorkKind::DocumentVisit,
                        shared.messages.len().saturating_add(1),
                    )?;
                    if let Some(at) = shared
                        .messages
                        .iter()
                        .position(|message| Some(message.id) == selected)
                    {
                        writer.name(name)?;
                        IdentityValue::Ordinal(depth(shared.messages.len(), at))
                            .write_admitted(writer, admission)?;
                    }
                }
            }
        }
        writer.end_object()
    }

    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    fn write_borrowed_summary<S: Sink + ?Sized>(
        &self,
        summary: &RaceSummary,
        limits: Limits,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("last_write")?;
        if let Some((thread, atomic)) = summary.last_write() {
            writer.begin_object()?;
            writer.name("thread")?;
            IdentityValue::Thread(thread).write_admitted(writer, admission)?;
            writer.name("atomic")?;
            writer.bool(*atomic)?;
            writer.end_object()?;
        } else {
            writer.null()?;
        }
        writer.name("last_reads")?;
        borrowed::write_map(
            summary
                .last_reads()
                .iter()
                .map(|(thread, atomic)| (MemoryKey::Value(IdentityValue::Thread(thread)), *atomic)),
            limits,
            writer,
            admission,
            |atomic, writer, _| writer.bool(atomic),
        )?;
        writer.end_object()
    }

    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    fn write_borrowed_race<S: Sink + ?Sized>(
        &self,
        race: &RaceMap,
        limits: Limits,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        borrowed::write_map(
            self.races.iter().map(|(location, summary)| {
                (MemoryKey::Location(self, location), (location, summary))
            }),
            limits,
            writer,
            admission,
            |(location, summary), writer, admission| {
                writer.admit_work(
                    filament_canonical::WorkKind::DocumentVisit,
                    race.len().saturating_add(1),
                )?;
                let bools = race.get(location);
                writer.begin_object()?;
                writer.name("write")?;
                writer.bool(bools.is_some_and(|bools| bools.write()))?;
                writer.name("reads")?;
                borrowed::write_map(
                    summary
                        .last_reads()
                        .keys()
                        .map(|thread| (MemoryKey::Value(IdentityValue::Thread(thread)), thread)),
                    limits,
                    writer,
                    admission,
                    |thread, writer, _| {
                        let reads = bools.map(|bools| bools.reads());
                        writer.admit_work(
                            filament_canonical::WorkKind::DocumentVisit,
                            reads.map_or(1, |reads| reads.len().saturating_add(1)),
                        )?;
                        writer.bool(reads.is_some_and(|reads| reads.contains(thread)))
                    },
                )?;
                writer.end_object()
            },
        )
    }

    /// Whether no weak `parallel` is active: nothing is live.
    pub fn is_empty(&self) -> bool {
        self.shared.is_empty()
    }

    fn held(&self, cell: &Cell) -> Option<(&Location, &Shared)> {
        self.shared
            .iter()
            .find(|(_, shared)| shared.cell == *cell)
            .map(|(location, shared)| (location, &**shared))
    }

    /// The values of `cell`'s messages in mo, oldest first.
    pub fn values(&self, cell: &Cell) -> Vec<Option<&Value>> {
        self.held(cell)
            .map(|(_, shared)| {
                shared
                    .messages
                    .iter()
                    .map(|message| message.value.as_deref())
                    .collect()
            })
            .unwrap_or_default()
    }

    /// The position in `cell`'s sequence of the message `thread`'s current
    /// view points at.
    pub fn current(&self, thread: &ThreadPath, cell: &Cell) -> Option<usize> {
        let (location, _) = self.held(cell)?;
        let id = self.threads.get(thread)?.cur.at.get(location)?;
        self.position(location, *id)
    }

    /// The position in `target`'s sequence that the view of message `at` of
    /// `cell` points at.
    pub fn message_view(&self, cell: &Cell, at: usize, target: &Cell) -> Option<usize> {
        let (_, shared) = self.held(cell)?;
        let (location, _) = self.held(target)?;
        let id = shared.messages.get(at)?.view.at.get(location)?;
        self.position(location, *id)
    }

    /// The position in `cell`'s sequence each running thread's current view
    /// points at.
    pub fn currents(&self, cell: &Cell) -> Vec<usize> {
        let Some((location, _)) = self.held(cell) else {
            return Vec::new();
        };
        self.running()
            .filter_map(|views| self.position(location, *views.cur.at.get(location)?))
            .collect()
    }

    /// The number of live messages over every location.
    pub fn live_messages(&self) -> usize {
        self.shared
            .values()
            .map(|shared| shared.messages.len())
            .sum()
    }

    /// The number of live threads.
    pub fn live_threads(&self) -> usize {
        self.threads.len()
    }

    /// The number of live SC events in `P` (PSC-1).
    pub fn live_events(&self) -> usize {
        self.events.len()
    }

    /// Whether every live SC event is on a live message, and every edge of
    /// `P` joins live events (PSC-4).
    pub fn events_are_live(&self) -> bool {
        let live = |location: &Option<Location>, message: Option<Id>| match (location, message) {
            (Some(location), Some(id)) => self.position(location, id).is_some(),
            (_, None) => true,
            (None, Some(_)) => false,
        };
        self.events
            .values()
            .all(|event| live(&event.location, event.read) && live(&event.location, event.write))
            && self
                .order
                .iter()
                .all(|(a, b)| self.events.contains_key(a) && self.events.contains_key(b))
    }

    fn position(&self, location: &Location, id: Id) -> Option<usize> {
        position(&self.shared, location, id)
    }

    /// Whether position of `earlier` is known and before `later`'s at
    /// `location`.
    fn before(&self, location: &Location, earlier: Option<Id>, later: Option<Id>) -> bool {
        match (
            earlier.and_then(|id| self.position(location, id)),
            later.and_then(|id| self.position(location, id)),
        ) {
            (Some(earlier), Some(later)) => earlier < later,
            _ => false,
        }
    }

    /// The view pointing at every location's mo-last message.
    fn tip(&self) -> View {
        View {
            at: self
                .shared
                .iter()
                .filter_map(|(location, shared)| {
                    Some((location.clone(), shared.messages.last()?.id))
                })
                .collect(),
            frontier: BTreeMap::new(),
            race: RaceMap::new(),
        }
    }

    fn fresh(&mut self) -> Id {
        let id = self.next;
        self.next = self.next.saturating_add(1);
        id
    }

    /// DR-3: `f` over the race Booleans of every happens-before carrier the
    /// component holds: each thread's three views, each message's view and
    /// `S`.
    fn each_race_map(&mut self, mut f: impl FnMut(&mut RaceMap)) {
        for views in self.threads.values_mut() {
            let views = Arc::make_mut(views);
            f(&mut views.cur.race);
            f(&mut views.acq.race);
            for view in views.rel.values_mut() {
                f(&mut view.race);
            }
        }
        for shared in self.shared.values_mut() {
            for message in &mut Arc::make_mut(shared).messages {
                f(&mut message.view.race);
            }
        }
        f(&mut self.sc.race);
    }

    /// DR-3 and ADR-025 DR-4: the data race `access` completes at this
    /// component, decided from its pre-state over the accessing thread's
    /// `cur` view, joined with `read`, the race Booleans of the message an
    /// acquire read-modify-write reads: what happens before the store it
    /// reads happens before its write. `None` for a location with no race
    /// summary.
    fn race_of(&self, access: &AccessRecord, read: Option<&RaceMap>) -> Option<DataRace> {
        let summary = self.races.get(&access.location)?;
        let mut carrier = self
            .threads
            .get(&access.thread)
            .and_then(|views| views.cur.race.get(&access.location))
            .cloned()
            .unwrap_or_default();
        if let Some(bools) = read.and_then(|map| map.get(&access.location)) {
            carrier.join(bools);
        }
        let earlier = summary.conflicts(access, &carrier);
        (!earlier.is_empty()).then(|| DataRace {
            location: access.location.clone(),
            earlier,
        })
    }

    /// DR-3: the summary and every carrier after `access`: a write sets the
    /// location's write Boolean true in the writer's `cur` and `acq` views and
    /// false in every other carrier, and a read its thread's read Boolean
    /// likewise. This runs before the access rule of RA-2 to RA-4.
    fn note(&mut self, access: &AccessRecord) {
        let Some(summary) = self.races.get_mut(&access.location) else {
            return;
        };
        summary.record(access);
        let (location, thread) = (&access.location, &access.thread);
        if access.writes {
            self.each_race_map(|map| clear_write(map, location));
        }
        if access.reads {
            self.each_race_map(|map| clear_read(map, location, thread));
        }
        if let Some(views) = self.threads.get_mut(thread).map(Arc::make_mut) {
            for view in [&mut views.cur, &mut views.acq] {
                if access.writes {
                    set_write(&mut view.race, location);
                }
                if access.reads {
                    set_read(&mut view.race, location, thread);
                }
            }
        }
    }

    /// RA-1: entering an outermost `ra` `parallel`, each location holds one
    /// message, its current value, with every view pointing at it.
    fn enter(&mut self, parent: &ThreadPath, cells: &[SharedCell<'_>], state: &ModelSimState) {
        for cell in cells {
            if self.shared.contains_key(cell.location) {
                continue;
            }
            if cell.non_atomic {
                self.races
                    .insert(cell.location.clone(), RaceSummary::default());
            }
            let id = self.fresh();
            let value = state.retained_cell(cell.cell).cloned();
            self.shared.insert(
                cell.location.clone(),
                Arc::new(Shared {
                    key: Enc::shared(location_enc(cell.location, Some(cell.cell))),
                    cell: cell.cell.clone(),
                    messages: vec![Message {
                        id,
                        enc: Enc::shared(
                            value
                                .as_ref()
                                .map_or(Enc::Null, |value| untyped_value_enc(value)),
                        ),
                        value,
                        view: View::default(),
                        attached: false,
                    }],
                }),
            );
        }
        let mut tip = self.tip();
        // FSpec FR-438: entering the `parallel`, no location has been written,
        // so its last write, none, happens before every carrier.
        for location in self.races.keys() {
            set_write(&mut tip.race, location);
        }
        for shared in self.shared.values_mut() {
            if !shared.messages.iter().any(|m| m.view.at.is_empty()) {
                continue;
            }
            for message in &mut Arc::make_mut(shared).messages {
                if message.view.at.is_empty() {
                    message.view = tip.clone();
                }
            }
        }
        let rel = tip
            .at
            .keys()
            .map(|location| (location.clone(), tip.clone()))
            .collect();
        self.threads.insert(
            parent.clone(),
            Arc::new(Views {
                cur: tip.clone(),
                acq: tip.clone(),
                rel,
            }),
        );
        if self.sc.at.is_empty() {
            self.sc = tip;
        }
    }

    /// The component with nothing live, keeping the id counter so an id
    /// never names two things.
    fn clear(&mut self) {
        *self = Self {
            next: self.next,
            ..Self::default()
        };
    }

    /// The model state `thread` sees: each shared cell holding the message
    /// its current view points at (FR-229 "State and observation").
    fn probe<'s>(&self, thread: &ThreadPath, model: &'s ModelSimState) -> Cow<'s, ModelSimState> {
        let Some(views) = self.threads.get(thread) else {
            return Cow::Borrowed(model);
        };
        let mut seen = model.clone();
        for (location, shared) in &self.shared {
            let seen_value = views
                .cur
                .at
                .get(location)
                .and_then(|id| shared.messages.iter().find(|message| message.id == *id));
            if let Some(message) = seen_value {
                seen.set_cell(&shared.cell, message.value.clone());
            }
        }
        Cow::Owned(seen)
    }

    /// `post` with every shared cell but `except` back at its mo-last value
    /// in `pre`: what an observation overlaid is not written.
    fn restored(
        &self,
        pre: &ModelSimState,
        mut post: ModelSimState,
        except: Option<&Cell>,
    ) -> ModelSimState {
        for shared in self.shared.values() {
            if Some(&shared.cell) != except {
                post.set_cell(&shared.cell, pre.retained_cell(&shared.cell).cloned());
            }
        }
        post
    }

    /// RA-2: `thread` reads message `id` of `location`.
    fn read_from(&mut self, thread: &ThreadPath, location: &Location, id: Id, acquire: bool) {
        let Some(view) = self
            .shared
            .get(location)
            .and_then(|shared| shared.messages.iter().find(|message| message.id == id))
            .map(|message| message.view.clone())
        else {
            return;
        };
        let Some(views) = self.threads.get_mut(thread).map(Arc::make_mut) else {
            return;
        };
        views.cur.at.insert(location.clone(), id);
        join(&self.shared, &mut views.acq, &view);
        if acquire {
            join(&self.shared, &mut views.cur, &view);
        }
    }

    /// RA-3: insert a message at `slot` of `location`'s sequence.
    fn insert(
        &mut self,
        location: &Location,
        slot: usize,
        value: Option<StorageBox<Value>>,
        attached: bool,
    ) -> Id {
        let id = self.fresh();
        if let Some(shared) = self.shared.get_mut(location).map(Arc::make_mut) {
            shared.messages.insert(
                slot,
                Message {
                    id,
                    enc: Enc::shared(
                        value
                            .as_ref()
                            .map_or(Enc::Null, |value| untyped_value_enc(value)),
                    ),
                    value,
                    view: View::default(),
                    attached,
                },
            );
        }
        id
    }

    /// RA-3, RA-4: `thread` has written message `id` of `location`: its
    /// current view moves to it and the message gets its view, joined with
    /// the view of the message it read for an RMW.
    fn publish(
        &mut self,
        thread: &ThreadPath,
        location: &Location,
        id: Id,
        release: bool,
        read: Option<&View>,
    ) {
        let Some(views) = self.threads.get_mut(thread).map(Arc::make_mut) else {
            return;
        };
        views.cur.at.insert(location.clone(), id);
        let mut view = if release {
            views.rel.insert(location.clone(), views.cur.clone());
            views.cur.clone()
        } else {
            let mut view = views.rel.get(location).cloned().unwrap_or_default();
            let written = View {
                at: BTreeMap::from([(location.clone(), id)]),
                frontier: BTreeMap::new(),
                race: RaceMap::new(),
            };
            join(&self.shared, &mut view, &written);
            view
        };
        if let Some(read) = read {
            join(&self.shared, &mut view, read);
        }
        if let Some(message) = self
            .shared
            .get_mut(location)
            .map(Arc::make_mut)
            .and_then(|shared| shared.messages.iter_mut().find(|message| message.id == id))
        {
            message.view = view;
        }
    }

    /// PSC-3: `thread` executes an SC access or fence. `false` when its
    /// edges would close a cycle in `P`, so the choice is pruned; else the
    /// event joins `P`, the thread's frontier names it, and the events it
    /// supersedes leave.
    fn sc_event(
        &mut self,
        thread: &ThreadPath,
        kind: EventKind,
        location: Option<&Location>,
        read: Option<Id>,
        write: Option<Id>,
    ) -> bool {
        let Some(views) = self.threads.get(thread) else {
            return true;
        };
        let mut before = BTreeSet::new();
        let mut after = BTreeSet::new();
        for (id, event) in &self.events {
            let program_order = event.thread == *thread;
            let happens_before = views
                .cur
                .frontier
                .get(&event.thread)
                .is_some_and(|latest| id <= latest);
            let Some(at) = location else {
                if program_order || happens_before {
                    before.insert(*id);
                }
                continue;
            };
            if program_order
                || (happens_before
                    && (event.kind == EventKind::Fence || event.location.as_ref() == Some(at)))
            {
                before.insert(*id);
            }
            if event.location.as_ref() != Some(at) {
                continue;
            }
            // The selected message fixes mo for a read just as the inserted
            // message fixes it for a write; both constrain the SC event.
            if let Some(current) = write.or(read) {
                if self.before(at, event.write, Some(current))
                    || self.before(at, event.read, Some(current))
                {
                    before.insert(*id);
                }
            }
            if event.write.is_some()
                && (self.before(at, write, event.write) || self.before(at, read, event.write))
            {
                after.insert(*id);
            }
        }
        // A read of any retained message is mo-after the collected prefix,
        // so it inherits F(ℓ)'s predecessors just like a later SC write.
        if write.is_some() || read.is_some() {
            if let Some(summary) = location.and_then(|at| self.fronts.get(at)) {
                before.extend(summary.iter().copied());
            }
        }
        if let Some(owed) = self.owed.get(thread) {
            before.extend(owed.iter().copied());
        }
        let cycle = before.iter().any(|e| {
            after
                .iter()
                .any(|s| e == s || self.order.contains(&(*s, *e)))
        });
        if cycle {
            return false;
        }
        let id = self.fresh();
        let ancestors: BTreeSet<Id> = std::iter::once(id)
            .chain(before.iter().copied())
            .chain(
                self.order
                    .iter()
                    .filter(|(_, b)| before.contains(b))
                    .map(|(a, _)| *a),
            )
            .collect();
        let descendants: BTreeSet<Id> = std::iter::once(id)
            .chain(after.iter().copied())
            .chain(
                self.order
                    .iter()
                    .filter(|(a, _)| after.contains(a))
                    .map(|(_, b)| *b),
            )
            .collect();
        for a in &ancestors {
            for d in &descendants {
                if a != d {
                    self.order.insert((*a, *d));
                }
            }
        }
        // A fence another fence of its thread follows leaves; `S` carried its
        // frontier into every later fence, which takes its edge from the newer
        // one (STD-247).
        let superseded: BTreeSet<Id> = self
            .events
            .iter()
            .filter(|(_, old)| {
                old.thread == *thread
                    && old.kind == kind
                    && old.location.as_ref() == location
                    && match kind {
                        EventKind::Fence => false,
                        EventKind::Read => old.read == read,
                        EventKind::Write | EventKind::Rmw => false,
                    }
            })
            .map(|(old, _)| *old)
            .collect();
        self.events.insert(
            id,
            ScEvent {
                thread: thread.clone(),
                kind,
                location: location.cloned(),
                read,
                write,
            },
        );
        if let Some(views) = self.threads.get_mut(thread).map(Arc::make_mut) {
            views.cur.frontier.insert(thread.clone(), id);
            if kind == EventKind::Fence {
                for view in views.rel.values_mut() {
                    view.frontier.insert(thread.clone(), id);
                }
            }
        }
        self.drop_events(&superseded, false);
        true
    }

    /// PSC-4: the events `ids` leave `P`, which keeps its transitive
    /// closure. With `summarise`, a removed read or write's predecessors
    /// join `F(ℓ)`, as every later write to `ℓ` is mo-after or fr-after it,
    /// and its thread's `owed` set, as every later event of the thread is
    /// after it in `po`;
    /// an event of some `F(ℓ)` is replaced there by its predecessors.
    fn drop_events(&mut self, ids: &BTreeSet<Id>, summarise: bool) {
        for id in ids {
            let Some(event) = self.events.get(id) else {
                continue;
            };
            let predecessors: BTreeSet<Id> = self
                .order
                .iter()
                .filter(|(a, b)| b == id && !ids.contains(a))
                .map(|(a, _)| *a)
                .collect();
            if summarise {
                if let Some(location) = &event.location {
                    self.fronts
                        .entry(location.clone())
                        .or_default()
                        .extend(predecessors.iter().copied());
                }
                self.owed
                    .entry(event.thread.clone())
                    .or_default()
                    .extend(predecessors.iter().copied());
            }
            for summary in self.fronts.values_mut().chain(self.owed.values_mut()) {
                if summary.remove(id) {
                    summary.extend(predecessors.iter().copied());
                }
            }
        }
        for id in ids {
            self.events.remove(id);
        }
        self.order
            .retain(|(a, b)| !ids.contains(a) && !ids.contains(b));
        self.fronts.retain(|_, summary| !summary.is_empty());
        self.owed.retain(|_, summary| !summary.is_empty());
    }

    /// The views of the threads that can still step: a thread waiting at a
    /// `join` takes its branches' joined views, which are above its own.
    fn running(&self) -> impl Iterator<Item = &Views> {
        self.threads
            .iter()
            .filter(|(path, _)| {
                !self
                    .threads
                    .keys()
                    .any(|other| other != *path && path.is_prefix_of(other))
            })
            .map(|(_, views)| &**views)
    }

    /// RA-7: the first position of each location some running thread's
    /// current view points at. A message before it cannot be read, stored after or
    /// reached by joining a view: a pointer into it, in any other view or
    /// message view, is below every current view and joins as nothing.
    fn kept_from(&self) -> BTreeMap<Location, usize> {
        self.shared
            .iter()
            .map(|(location, shared)| {
                let first = self
                    .running()
                    .map(|views| {
                        views
                            .cur
                            .at
                            .get(location)
                            .and_then(|id| self.position(location, *id))
                            .unwrap_or(0)
                    })
                    .min()
                    .unwrap_or_else(|| shared.messages.len().saturating_sub(1));
                (location.clone(), first)
            })
            .collect()
    }

    /// RA-7: remove every message earlier than every current view, with the
    /// SC events on it (PSC-4).
    fn collect(&mut self) {
        if self.threads.is_empty() {
            self.collect_fences();
            return;
        }
        let from = self.kept_from();
        let mut removed = BTreeSet::new();
        for (location, shared) in &mut self.shared {
            let first = from.get(location).copied().unwrap_or(0);
            if first == 0
                && !shared
                    .messages
                    .first()
                    .is_some_and(|oldest| oldest.attached)
            {
                continue;
            }
            let shared = Arc::make_mut(shared);
            removed.extend(shared.messages.drain(..first).map(|message| message.id));
            if let Some(oldest) = shared.messages.first_mut() {
                oldest.attached = false;
            }
        }
        if removed.is_empty() {
            self.collect_fences();
            return;
        }
        let events: BTreeSet<Id> = self
            .events
            .iter()
            .filter(|(_, event)| {
                event.read.is_some_and(|id| removed.contains(&id))
                    || event.write.is_some_and(|id| removed.contains(&id))
            })
            .map(|(id, _)| *id)
            .collect();
        self.drop_events(&events, true);
        self.collect_fences();
    }

    /// PSC-4(e): a fence stays live while any retained view's frontier names
    /// it as the latest live fence of its thread.
    fn collect_fences(&mut self) {
        let mut kept = BTreeSet::new();
        let mut retain_frontier =
            |view: &View| {
                for (thread, latest) in &view.frontier {
                    if let Some((id, _)) = self.events.range(..=*latest).rev().find(|(_, event)| {
                        event.thread == *thread && event.kind == EventKind::Fence
                    }) {
                        kept.insert(*id);
                    }
                }
            };
        retain_frontier(&self.sc);
        for views in self.threads.values() {
            retain_frontier(&views.cur);
            retain_frontier(&views.acq);
            for view in views.rel.values() {
                retain_frontier(view);
            }
        }
        for shared in self.shared.values() {
            for message in &shared.messages {
                retain_frontier(&message.view);
            }
        }
        let obsolete = self
            .events
            .iter()
            .filter(|(id, event)| event.kind == EventKind::Fence && !kept.contains(id))
            .map(|(id, _)| *id)
            .collect();
        self.drop_events(&obsolete, false);
    }

    /// RA-5: `thread`'s fence of `ordering`; `None` when its SC event would
    /// close a cycle in `P`.
    fn fenced(&self, thread: &ThreadPath, ordering: AccessOrdering) -> Option<Self> {
        let mut next = self.clone();
        let Some(mut views) = next.threads.remove(thread) else {
            return Some(next);
        };
        if acquires(Some(ordering)) {
            let views = Arc::make_mut(&mut views);
            let acquired = views.acq.clone();
            join(&next.shared, &mut views.cur, &acquired);
        }
        if releases(Some(ordering)) {
            let views = Arc::make_mut(&mut views);
            let locations: Vec<Location> = next.shared.keys().cloned().collect();
            for location in locations {
                views.rel.insert(location, views.cur.clone());
            }
        }
        next.threads.insert(thread.clone(), views);
        if ordering == AccessOrdering::SeqCst {
            let fence_view = next.sc.clone();
            if let Some(views) = next.threads.get_mut(thread).map(Arc::make_mut) {
                join(&next.shared, &mut views.cur, &fence_view);
            }
            if !next.sc_event(thread, EventKind::Fence, None, None, None) {
                return None;
            }
            if let Some(views) = next.threads.get(thread) {
                next.sc = views.cur.clone();
            }
        }
        next.collect();
        Some(next)
    }

    fn location_enc(&self, location: &Location) -> Enc {
        self.shared
            .get(location)
            .map_or_else(|| location_enc(location, None), |shared| shared.enc())
    }

    /// `location` as a map key of this component, through `names`.
    fn location_name(&self, names: &Names, location: &Location) -> KeyName {
        names.location(location, || self.location_enc(location))
    }

    /// A view as a map from location to message depth, and its frontier as
    /// the number of live events of each thread it covers.
    #[implements("FR-222-AC-5", "FR-229-AC-6")]
    fn view_enc(&self, view: &View, names: &Names) -> Enc {
        // Both maps are ordered by location. Walk them together so looking
        // up every view location does not perform a separate tree search in
        // `shared`.
        let mut at = Vec::new();
        let mut locations = view.at.iter().peekable();
        let mut shared = self.shared.iter().peekable();
        while let (Some((location, id)), Some((shared_location, cell))) =
            (locations.peek(), shared.peek())
        {
            match location.cmp(shared_location) {
                std::cmp::Ordering::Less => {
                    locations.next();
                }
                std::cmp::Ordering::Greater => {
                    shared.next();
                }
                std::cmp::Ordering::Equal => {
                    let len = cell.messages.len();
                    let position = cell
                        .messages
                        .iter()
                        .position(|message| message.id == **id)
                        // A view can retain a pointer to a message that has
                        // since been collected. Its canonical representative
                        // is the earliest live message at this location.
                        .unwrap_or(0);
                    if len > 0 {
                        let (bytes, name) = self.location_name(names, location);
                        at.push((bytes, name, Enc::text(depth(len, position).to_string())));
                    }
                    locations.next();
                    shared.next();
                }
            }
        }
        let frontier = view
            .frontier
            .iter()
            .filter_map(|(thread, latest)| {
                let covered = self
                    .events
                    .iter()
                    .filter(|(id, event)| event.thread == *thread && *id <= latest)
                    .count();
                (covered > 0).then(|| {
                    let (bytes, name) = names.thread(thread);
                    (bytes, name, Enc::text(covered.to_string()))
                })
            })
            .collect();
        let mut members = vec![
            ("at", sorted_map_enc(at)),
            ("frontier", sorted_map_enc(frontier)),
        ];
        if !self.races.is_empty() {
            members.push(("race", self.race_enc(&view.race, names)));
        }
        Enc::tagged("view", members)
    }

    /// A carrier's Booleans for every location with a race summary
    /// (FSpec FR-438).
    fn race_enc(&self, race: &RaceMap, names: &Names) -> Enc {
        sorted_map_enc(
            self.races
                .iter()
                .map(|(location, summary)| {
                    let bools = race.get(location).cloned().unwrap_or_default();
                    let (bytes, name) = self.location_name(names, location);
                    (bytes, name, bools.enc(summary))
                })
                .collect(),
        )
    }

    /// An SC event named by its thread, kind, location and the depths of
    /// the messages it read and wrote (PSC-5).
    fn event_enc(&self, id: Id) -> Enc {
        let Some(event) = self.events.get(&id) else {
            return Enc::Null;
        };
        let mut members = vec![
            ("thread", event.thread.enc()),
            ("kind", Enc::text(event.kind.text())),
        ];
        // One lookup of the event's location serves its name and the depths
        // of the messages it read and wrote.
        let shared = event
            .location
            .as_ref()
            .map(|location| (location, self.shared.get(location)));
        if let Some((location, shared)) = shared {
            members.push((
                "location",
                shared.map_or_else(|| location_enc(location, None), |shared| shared.enc()),
            ));
        }
        let named = |message: Option<Id>| {
            let shared = shared?.1?;
            let at = shared
                .messages
                .iter()
                .position(|held| Some(held.id) == message)?;
            Some(Enc::text(depth(shared.messages.len(), at).to_string()))
        };
        if let Some(read) = named(event.read) {
            members.push(("read", read));
        }
        if let Some(write) = named(event.write) {
            members.push(("write", write));
        }
        Enc::Object(members)
    }

    fn graph_enc(&self, names: &Names) -> Enc {
        // An event is named, and its bytes encoded, once however many edges
        // and sets mention it. An edge's bytes are its array's: `[`, the two
        // events' bytes joined by `,`, and `]` (RFC 8785).
        let named: RefCell<BTreeMap<Id, Canonical>> = RefCell::new(BTreeMap::new());
        let event = |id: Id| {
            named
                .borrow_mut()
                .entry(id)
                .or_insert_with(|| {
                    let enc = self.event_enc(id);
                    (canonical(&enc), enc)
                })
                .clone()
        };
        let edge = |(a, b): &(Id, Id)| {
            let (a_bytes, a) = event(*a);
            let (b_bytes, b) = event(*b);
            let bytes = a_bytes.zip(b_bytes).map(|(a_bytes, b_bytes)| {
                let mut bytes = Vec::with_capacity(a_bytes.len() + b_bytes.len() + 3);
                bytes.push(b'[');
                bytes.extend_from_slice(&a_bytes);
                bytes.push(b',');
                bytes.extend_from_slice(&b_bytes);
                bytes.push(b']');
                bytes
            });
            (bytes, Enc::Array(vec![a, b]))
        };
        Enc::Object(vec![
            (
                "events",
                sorted_keyed(self.events.keys().map(|id| event(*id)).collect()),
            ),
            ("edges", sorted_keyed(self.order.iter().map(edge).collect())),
            (
                "owed",
                sorted_map_enc(
                    self.owed
                        .iter()
                        .map(|(thread, events)| {
                            let (bytes, name) = names.thread(thread);
                            (
                                bytes,
                                name,
                                sorted_keyed(events.iter().map(|id| event(*id)).collect()),
                            )
                        })
                        .collect(),
                ),
            ),
            (
                "summaries",
                sorted_map_enc(
                    self.fronts
                        .iter()
                        .map(|(location, events)| {
                            let (bytes, name) = self.location_name(names, location);
                            (
                                bytes,
                                name,
                                sorted_keyed(events.iter().map(|id| event(*id)).collect()),
                            )
                        })
                        .collect(),
                ),
            ),
        ])
    }

    fn enc(&self) -> Enc {
        if self.shared.is_empty() {
            return map_enc(Vec::new());
        }
        let names = Names::default();
        let mut entries = Vec::new();
        for (location, shared) in &self.shared {
            entries.push((
                Enc::tagged("messages", vec![("location", self.location_enc(location))]),
                Enc::tagged(
                    "sequence",
                    vec![(
                        "elements",
                        Enc::Array(
                            shared
                                .messages
                                .iter()
                                .map(|message| {
                                    Enc::Object(vec![
                                        ("value", message.enc.clone()),
                                        ("view", self.view_enc(&message.view, &names)),
                                        ("attached", Enc::Bool(message.attached)),
                                    ])
                                })
                                .collect(),
                        ),
                    )],
                ),
            ));
        }
        for (location, summary) in &self.races {
            entries.push((
                Enc::tagged(
                    "race-summary",
                    vec![("location", self.location_enc(location))],
                ),
                summary.enc(),
            ));
        }
        for (thread, views) in &self.threads {
            entries.push((
                Enc::tagged("views", vec![("thread", thread.enc())]),
                Enc::Object(vec![
                    ("cur", self.view_enc(&views.cur, &names)),
                    ("acq", self.view_enc(&views.acq, &names)),
                    (
                        "rel",
                        sorted_map_enc(
                            views
                                .rel
                                .iter()
                                .map(|(location, view)| {
                                    let (bytes, name) = self.location_name(&names, location);
                                    (bytes, name, self.view_enc(view, &names))
                                })
                                .collect(),
                        ),
                    ),
                ]),
            ));
        }
        entries.push((
            Enc::tagged("sc-view", Vec::new()),
            self.view_enc(&self.sc, &names),
        ));
        entries.push((Enc::tagged("sc-graph", Vec::new()), self.graph_enc(&names)));
        map_enc(entries)
    }

    /// The position of the message `depth` from `location`'s mo-last.
    fn depth_position(&self, location: &Location, depth: u64) -> Option<usize> {
        let len = self.shared.get(location)?.messages.len();
        len.checked_sub(1)?
            .checked_sub(usize::try_from(depth).ok()?)
    }
}

/// An access of one thread to one shared location, from the model state
/// `pre` to `post` (SE-1 c).
struct Delta<'a> {
    thread: &'a ThreadPath,
    ordering: Option<AccessOrdering>,
    shared: SharedCell<'a>,
    pre: &'a ModelSimState,
    post: &'a ModelSimState,
}

impl Delta<'_> {
    /// The access this delta is: a read, a write or both (a read-modify-write).
    fn access(&self, reads: bool, writes: bool) -> AccessRecord {
        AccessRecord {
            thread: self.thread.clone(),
            location: self.shared.location.clone(),
            reads,
            writes,
            ordering: self.ordering,
        }
    }
}

impl Ra {
    /// Whether `location` holds more live messages than the bound allows
    /// once `component` has collected (MB-2, MB-3).
    fn exceeds(&self, component: &RaComponent, location: &Location) -> bool {
        let live = component
            .shared
            .get(location)
            .map_or(0, |held| held.messages.len());
        u64::try_from(live).map_or(true, |live| live > self.max_messages)
    }

    /// RA-2: a load by `delta`'s thread reading the message at `read`.
    fn load(
        &self,
        component: &RaComponent,
        delta: &Delta<'_>,
        read: ReadChoice,
    ) -> Vec<Chosen<RaComponent>> {
        let Delta {
            thread,
            ordering,
            shared,
            pre,
            post,
        } = delta;
        let location = shared.location;
        let Some(at) = component.depth_position(location, read.depth) else {
            return Vec::new();
        };
        let Some(id) = component
            .shared
            .get(location)
            .and_then(|held| held.messages.get(at))
            .map(|message| message.id)
        else {
            return Vec::new();
        };
        let access = delta.access(true, false);
        let race = component.race_of(&access, None);
        let mut next = component.clone();
        next.note(&access);
        next.read_from(thread, location, id, acquires(*ordering));
        if *ordering == Some(AccessOrdering::SeqCst)
            && !next.sc_event(thread, EventKind::Read, Some(location), Some(id), None)
        {
            return Vec::new();
        }
        next.collect();
        vec![Chosen {
            choice: Some(MemoryChoice {
                read_depth: Some(read.depth),
                slot_depth: None,
            }),
            written: Written::Applied(
                Box::new(component.restored(pre, ModelSimState::clone(post), None)),
                next,
            ),
            race,
        }]
    }

    /// RA-3: a store by `delta`'s thread, at each slot it may take.
    fn store(&self, component: &RaComponent, delta: &Delta<'_>) -> Vec<Chosen<RaComponent>> {
        let Delta {
            thread,
            ordering,
            shared,
            pre,
            post,
        } = delta;
        let location = shared.location;
        let (Some(held), Some(views)) = (
            component.shared.get(location),
            component.threads.get(thread),
        ) else {
            return Vec::new();
        };
        let len = held.messages.len();
        let first = views
            .cur
            .at
            .get(location)
            .and_then(|id| component.position(location, *id))
            .map_or(0, |at| at + 1);
        let value = post.retained_cell(shared.cell).cloned();
        let access = delta.access(false, true);
        let race = component.race_of(&access, None);
        let mut chosen = Vec::new();
        let mut cut = false;
        for slot in first..=len {
            if held
                .messages
                .get(slot)
                .is_some_and(|message| message.attached)
            {
                continue;
            }
            let mut next = component.clone();
            next.note(&access);
            let id = next.insert(location, slot, value.clone(), false);
            if *ordering == Some(AccessOrdering::SeqCst)
                && !next.sc_event(thread, EventKind::Write, Some(location), None, Some(id))
            {
                continue;
            }
            next.publish(thread, location, id, releases(*ordering), None);
            next.collect();
            if self.exceeds(&next, location) {
                cut = true;
                continue;
            }
            let kept = (slot == len).then_some(shared.cell);
            chosen.push(Chosen {
                choice: Some(MemoryChoice {
                    read_depth: None,
                    slot_depth: Some(depth_of_slot(len, slot)),
                }),
                written: Written::Applied(
                    Box::new(component.restored(pre, ModelSimState::clone(post), kept)),
                    next,
                ),
                race: race.clone(),
            });
        }
        if cut {
            chosen.push(Chosen {
                choice: None,
                written: Written::Cut,
                race: None,
            });
        }
        chosen
    }

    /// RA-4: a read-modify-write by `delta`'s thread reading the message at
    /// `read` and inserting directly after it.
    fn read_modify_write(
        &self,
        component: &RaComponent,
        delta: &Delta<'_>,
        read: ReadChoice,
    ) -> Vec<Chosen<RaComponent>> {
        let Delta {
            thread,
            ordering,
            shared,
            pre,
            post,
        } = delta;
        let location = shared.location;
        let Some(held) = component.shared.get(location) else {
            return Vec::new();
        };
        let len = held.messages.len();
        let Some(at) = component.depth_position(location, read.depth) else {
            return Vec::new();
        };
        if held
            .messages
            .get(at + 1)
            .is_some_and(|message| message.attached)
        {
            return Vec::new();
        }
        let Some(read_message) = held.messages.get(at) else {
            return Vec::new();
        };
        let id = read_message.id;
        let access = delta.access(true, true);
        let race = if acquires(*ordering) {
            component.race_of(&access, Some(&read_message.view.race))
        } else {
            component.race_of(&access, None)
        };
        let mut next = component.clone();
        next.note(&access);
        // The message's view after the access's update, since a write to the
        // location makes the write Boolean of every other carrier false.
        let read_view = next
            .shared
            .get(location)
            .and_then(|held| held.messages.get(at))
            .map(|message| message.view.clone())
            .unwrap_or_default();
        next.read_from(thread, location, id, acquires(*ordering));
        let slot = at + 1;
        let written = next.insert(
            location,
            slot,
            post.retained_cell(shared.cell).cloned(),
            true,
        );
        if *ordering == Some(AccessOrdering::SeqCst)
            && !next.sc_event(
                thread,
                EventKind::Rmw,
                Some(location),
                Some(id),
                Some(written),
            )
        {
            return Vec::new();
        }
        next.publish(
            thread,
            location,
            written,
            releases(*ordering),
            Some(&read_view),
        );
        next.collect();
        if self.exceeds(&next, location) {
            return Chosen::only(Written::Cut);
        }
        let kept = (slot == len).then_some(shared.cell);
        vec![Chosen {
            choice: Some(MemoryChoice {
                read_depth: Some(read.depth),
                slot_depth: Some(depth_of_slot(len, slot)),
            }),
            written: Written::Applied(
                Box::new(component.restored(pre, ModelSimState::clone(post), kept)),
                next,
            ),
            race,
        }]
    }
}

/// The depth of the slot at `slot` in a sequence of `len` messages: the
/// messages after it.
fn depth_of_slot(len: usize, slot: usize) -> u64 {
    u64::try_from(len.saturating_sub(slot)).unwrap_or(u64::MAX)
}

fn tree_map_bytes<K, V>(len: usize) -> usize {
    len.saturating_mul(
        std::mem::size_of::<(K, V)>().saturating_add(3 * std::mem::size_of::<usize>()),
    )
}

fn tree_set_bytes<T>(len: usize) -> usize {
    len.saturating_mul(std::mem::size_of::<T>().saturating_add(3 * std::mem::size_of::<usize>()))
}

fn retained_thread_path_bytes(path: &ThreadPath) -> usize {
    path.steps.iter().fold(
        std::mem::size_of::<ThreadPath>().saturating_add(
            path.steps
                .capacity()
                .saturating_mul(std::mem::size_of::<PathStep>()),
        ),
        |bytes, step| {
            let capacity = match step {
                PathStep::Branch { node, branch, .. } => {
                    node.capacity().saturating_add(branch.capacity())
                }
                PathStep::Compensation { template, .. } => template.capacity(),
            };
            bytes.saturating_add(capacity)
        },
    )
}

/// The bytes a retained memory value holds, measured under `bounds` and
/// `storage`; a value shared with the model state is counted again, which
/// keeps the estimate conservative.
///
/// # Errors
/// The stop of measuring the value.
pub(super) fn retained_value_bytes(
    value: Option<&StorageBox<Value>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<usize, Stop> {
    value.map_or(Ok(0), |value| {
        Ok(std::mem::size_of::<StorageBox<Value>>()
            .saturating_add(value.checked_retained_bytes(bounds, storage)?))
    })
}

fn retained_view_bytes(view: &View) -> usize {
    std::mem::size_of::<View>()
        .saturating_add(tree_map_bytes::<Location, Id>(view.at.len()))
        .saturating_add(tree_map_bytes::<ThreadPath, Id>(view.frontier.len()))
        .saturating_add(race_map_retained_bytes(&view.race))
        .saturating_add(view.frontier.keys().fold(0usize, |bytes, thread| {
            bytes.saturating_add(retained_thread_path_bytes(thread))
        }))
}

impl MemoryModel for Ra {
    type Component = RaComponent;

    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    fn write_component_into<S: Sink + ?Sized>(
        &self,
        component: &Self::Component,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        let mut unsupported = None;
        let result = {
            let mut reject = |reason| {
                if unsupported.is_none() {
                    unsupported = Some(reason);
                }
                Error::ReservationDenied { requested: 0 }
            };
            component.write_borrowed(
                Limits::new(identity.input_bytes),
                writer,
                &mut EncodeAdmission::Funded(&mut reject),
            )
        };
        borrowed::finish_native(result, unsupported, identity)
    }

    #[implements("FR-255-AC-42")]
    fn retained_component_bytes(
        &self,
        component: &RaComponent,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<usize, Stop> {
        let encoded = filament_canonical::to_vec(&component.enc(), Limits::new(u64::MAX))
            .map_or(0, |bytes| bytes.len());
        let mut bytes = std::mem::size_of::<RaComponent>().saturating_add(encoded);
        bytes = bytes.saturating_add(tree_map_bytes::<Location, Shared>(component.shared.len()));
        for shared in component.shared.values() {
            bytes = bytes
                .saturating_add(std::mem::size_of::<Shared>())
                .saturating_add(std::mem::size_of::<Cell>())
                .saturating_add(shared.cell.key.capacity())
                .saturating_add(shared.cell.name.capacity())
                .saturating_add(
                    shared
                        .messages
                        .capacity()
                        .saturating_mul(std::mem::size_of::<Message>()),
                );
            for message in &shared.messages {
                bytes = bytes
                    .saturating_add(std::mem::size_of::<Message>())
                    .saturating_add(retained_value_bytes(
                        message.value.as_ref(),
                        bounds,
                        storage,
                    )?)
                    .saturating_add(retained_view_bytes(&message.view));
            }
        }
        bytes = bytes
            .saturating_add(tree_map_bytes::<Location, RaceSummary>(
                component.races.len(),
            ))
            .saturating_add(tree_map_bytes::<ThreadPath, Views>(component.threads.len()))
            // The reference counts of each shared location and thread.
            .saturating_add(
                (component
                    .shared
                    .len()
                    .saturating_add(component.threads.len()))
                .saturating_mul(3 * std::mem::size_of::<usize>()),
            )
            .saturating_add(retained_view_bytes(&component.sc))
            .saturating_add(tree_map_bytes::<Id, ScEvent>(component.events.len()))
            .saturating_add(tree_set_bytes::<(Id, Id)>(component.order.len()))
            .saturating_add(tree_map_bytes::<Location, BTreeSet<Id>>(
                component.fronts.len(),
            ))
            .saturating_add(tree_map_bytes::<ThreadPath, BTreeSet<Id>>(
                component.owed.len(),
            ));
        for summary in component.races.values() {
            bytes = bytes.saturating_add(summary.retained_bytes());
        }
        for (thread, views) in &component.threads {
            bytes = bytes
                .saturating_add(retained_thread_path_bytes(thread))
                .saturating_add(retained_view_bytes(&views.cur))
                .saturating_add(retained_view_bytes(&views.acq));
            bytes = bytes.saturating_add(tree_map_bytes::<Location, View>(views.rel.len()));
            for view in views.rel.values() {
                bytes = bytes.saturating_add(retained_view_bytes(view));
            }
        }
        for event in component.events.values() {
            bytes = bytes.saturating_add(retained_thread_path_bytes(&event.thread));
        }
        for (thread, events) in &component.owed {
            bytes = bytes
                .saturating_add(retained_thread_path_bytes(thread))
                .saturating_add(tree_set_bytes::<Id>(events.len()));
        }
        for events in component.fronts.values() {
            bytes = bytes.saturating_add(tree_set_bytes::<Id>(events.len()));
        }
        Ok(bytes)
    }

    /// The component's typed canonical form, written straight to bytes.
    fn key_bytes(
        &self,
        component: &RaComponent,
        canonical: &Canonicalizer,
        limits: Limits,
    ) -> Option<Vec<u8>> {
        canonical.written(&component.enc(), limits)
    }

    fn models(&self) -> &'static [MemoryModelName] {
        &[MemoryModelName::Sc, MemoryModelName::Ra]
    }

    fn initial(&self) -> RaComponent {
        RaComponent::default()
    }

    /// FR-229: the model state with each shared cell holding the message
    /// the thread's current view points at.
    fn observe<'s>(
        &self,
        component: &RaComponent,
        thread: &ThreadPath,
        model: &'s ModelSimState,
    ) -> Cow<'s, ModelSimState> {
        component.probe(thread, model)
    }

    /// RA-2: one observation per message at or after the thread's current
    /// view.
    fn reads<'s>(
        &self,
        component: &RaComponent,
        thread: &ThreadPath,
        model: &'s ModelSimState,
        shared: &SharedCell<'_>,
    ) -> Vec<Read<'s>> {
        let (Some(views), Some(held)) = (
            component.threads.get(thread),
            component.shared.get(shared.location),
        ) else {
            return Vec::new();
        };
        let first = views
            .cur
            .at
            .get(shared.location)
            .and_then(|id| component.position(shared.location, *id))
            .unwrap_or(0);
        let base = component.probe(thread, model).into_owned();
        let len = held.messages.len();
        held.messages
            .iter()
            .enumerate()
            .skip(first)
            .map(|(at, message)| {
                let mut observed = base.clone();
                observed.set_cell(&held.cell, message.value.clone());
                Read {
                    choice: ReadChoice {
                        depth: depth(len, at),
                    },
                    observed: Cow::Owned(observed),
                }
            })
            .collect()
    }

    /// RA-2 to RA-4.
    fn write(
        &self,
        component: &RaComponent,
        thread: &ThreadPath,
        access: &Access<'_>,
        read: Option<ReadChoice>,
        pre: &ModelSimState,
        post: ModelSimState,
    ) -> Vec<Chosen<RaComponent>> {
        if !component.threads.contains_key(thread) {
            return Chosen::only(Written::Applied(Box::new(post), component.clone()));
        }
        let Some(shared) = access.shared else {
            return Chosen::only(Written::Applied(
                Box::new(component.restored(pre, post, None)),
                component.clone(),
            ));
        };
        let delta = Delta {
            thread,
            ordering: access.ordering,
            shared,
            pre,
            post: &post,
        };
        match (access.class, read) {
            (AccessClass::Load, Some(read)) => self.load(component, &delta, read),
            (AccessClass::Store, _) => self.store(component, &delta),
            (AccessClass::Rmw, Some(read)) => self.read_modify_write(component, &delta, read),
            (AccessClass::Load | AccessClass::Rmw, None) => Vec::new(),
            (AccessClass::Local, _) => Chosen::only(Written::Applied(
                Box::new(component.restored(pre, post.clone(), None)),
                component.clone(),
            )),
        }
    }

    /// RA-5.
    fn fence(
        &self,
        component: &RaComponent,
        thread: &ThreadPath,
        ordering: AccessOrdering,
    ) -> Option<RaComponent> {
        component.fenced(thread, ordering)
    }

    /// RA-6: the sender's current view.
    fn send(&self, component: &RaComponent, thread: &ThreadPath) -> Option<CarriedView> {
        component
            .threads
            .get(thread)
            .map(|views| CarriedView(views.cur.clone()))
    }

    /// RA-6: the carried view joined into the receiver's current and
    /// acquire views.
    fn receive(
        &self,
        component: &RaComponent,
        thread: &ThreadPath,
        carried: &CarriedView,
    ) -> RaComponent {
        let mut next = component.clone();
        if let Some(views) = next.threads.get_mut(thread).map(Arc::make_mut) {
            join(&next.shared, &mut views.cur, &carried.0);
            join(&next.shared, &mut views.acq, &carried.0);
            next.collect();
        }
        next
    }

    /// DR-3: a view a queued `send` carries is a happens-before carrier too.
    fn carried_after(&self, carried: &mut CarriedView, access: &AccessRecord) {
        if access.writes {
            clear_write(&mut carried.0.race, &access.location);
        }
        if access.reads {
            clear_read(&mut carried.0.race, &access.location, &access.thread);
        }
    }

    fn carried_choice_key(
        &self,
        component: &RaComponent,
        carried: &CarriedView,
    ) -> Option<CarriedKey> {
        (!component.races.is_empty()).then(|| self.carried_key(component, carried))
    }

    fn carried_key(&self, component: &RaComponent, carried: &CarriedView) -> CarriedKey {
        CarriedKey(component.view_enc(&carried.0, &Names::default()))
    }

    /// `ra` has no memory step.
    fn internal_steps(
        &self,
        _component: &RaComponent,
        _model: &ModelSimState,
    ) -> Vec<MemoryStep<RaComponent>> {
        Vec::new()
    }

    /// `ra` has no gate (RA-6).
    fn gate(&self, _component: &RaComponent, _thread: &ThreadPath, _step: GatedStep) -> bool {
        true
    }

    /// RA-6: each branch starts with its parent's views; entering an
    /// outermost `ra` `parallel` starts the component (RA-1).
    fn split(
        &self,
        component: &RaComponent,
        parent: &ThreadPath,
        branches: &[ThreadPath],
        model: MemoryModelName,
        shared: &[SharedCell<'_>],
        state: &ModelSimState,
    ) -> RaComponent {
        if model != MemoryModelName::Ra {
            return component.clone();
        }
        let mut next = component.clone();
        if !next.threads.contains_key(parent) {
            next.enter(parent, shared, state);
        }
        if let Some(views) = next.threads.get(parent).cloned() {
            for branch in branches {
                next.threads.insert(branch.clone(), views.clone());
            }
        }
        next
    }

    /// RA-6, RA-7: the parent's views become the join of its branches';
    /// after an outermost join nothing is live.
    fn merge(
        &self,
        component: &RaComponent,
        parent: &ThreadPath,
        branches: &[ThreadPath],
    ) -> RaComponent {
        let mut next = component.clone();
        let mut joined: Option<Arc<Views>> = None;
        for branch in branches {
            let Some(views) = next.threads.remove(branch) else {
                continue;
            };
            match &mut joined {
                Some(all) => Arc::make_mut(all).join(&next.shared, &views),
                None => joined = Some(views),
            }
        }
        next.threads
            .retain(|path, _| !branches.iter().any(|branch| branch.is_prefix_of(path)));
        next.owed
            .retain(|path, _| !branches.iter().any(|branch| branch.is_prefix_of(path)));
        if let Some(views) = joined {
            next.threads.insert(parent.clone(), views);
        }
        if next.threads.keys().all(|path| path == parent) {
            next.clear();
        } else {
            next.collect();
        }
        next
    }

    /// MS-2: each shared location's mo-last message, which the model state
    /// holds.
    fn atom_values<'s>(
        &self,
        _component: &RaComponent,
        model: &'s ModelSimState,
    ) -> Cow<'s, ModelSimState> {
        Cow::Borrowed(model)
    }

    /// MF-2: one visibility member covers all loaded (thread, location)
    /// pairs in each RA-governed parallel; the transition graph resolves it
    /// to one Streett constraint per observed pair.
    fn fairness(&self, branches: &[MemoryBranch]) -> Vec<ProtocolFairness> {
        branches
            .iter()
            .any(|branch| branch.model == MemoryModelName::Ra)
            .then(|| ProtocolFairness::visibility(MemoryModelName::Ra))
            .into_iter()
            .collect()
    }

    /// MR-1 under `ra`, for a thread with views:
    ///
    /// - a load of `ℓ` reads `msgs(ℓ)` and reads and writes `view(b)`; a
    ///   store or RMW reads and writes both;
    /// - an access to a location with a race summary reads and writes
    ///   `race(ℓ)`, whose Booleans every write to `ℓ` clears in every other
    ///   carrier (DR-3). MR-1 has every access, fence, send and receive of the
    ///   `parallel` touch `race(ℓ)`; only the accesses to `ℓ` do here, which
    ///   is sound because every other step changes a carrier's Booleans of `ℓ`
    ///   by a copy or an or, and a write's clear (to false, except in its own
    ///   thread's `cur` and `acq`) commutes with both: clearing then copying
    ///   or or-ing gives what or-ing then clearing gives, and the steps that
    ///   move a view already meet `view(b)`;
    /// - a fence reads and writes `view(b)`, and a `seq_cst` fence also `S`;
    /// - every `seq_cst` access and fence reads and writes the SC event
    ///   graph, and while an SC event is live so does every step that moves
    ///   views, which can collect it;
    /// - `fork` reads and writes `view(b)`, and entering an outermost
    ///   `parallel` writes `msgs(ℓ)`, `S` and the graph; `join` reads and
    ///   writes the views of the threads below `b`, and an outermost one
    ///   writes `msgs(ℓ)`, `S` and the graph;
    /// - `send` reads `view(b)` and `receive` reads and writes it.
    ///
    /// Garbage collection (RA-7) removes only what no view can read, in a
    /// way every order of two steps reaches, so it adds no message location;
    /// the SC events on a collected message leave the graph, which is why a
    /// view-moving step meets the graph while one is live.
    fn footprint(
        &self,
        component: &RaComponent,
        thread: &ThreadPath,
        step: FootprintStep<'_>,
        shared: &BTreeSet<Location>,
        footprint: &mut Footprint,
    ) -> bool {
        let viewed = component.threads.contains_key(thread);
        // A step that moves a view can collect messages, and with them SC
        // events, so while any is live it meets the graph (SR-12255
        // FND-005).
        let collects = !component.events.is_empty();
        let view = Location::Protocol(ProtocolLocation::View(thread.clone()));
        let graph = Location::Protocol(ProtocolLocation::ScGraph);
        let fence_view = Location::Protocol(ProtocolLocation::ScView);
        let messages = |location: &Location| {
            Location::Protocol(ProtocolLocation::Messages(Box::new(location.clone())))
        };
        let touch = |footprint: &mut Footprint, location: Location| {
            footprint.reads.insert(location.clone());
            footprint.enabling.insert(location.clone());
            footprint.writes.insert(location);
        };
        match step {
            FootprintStep::Attempt {
                class,
                ordering,
                shared: location,
            } => {
                if viewed {
                    if let Some(location) = location {
                        touch(footprint, view);
                        if component.races.contains_key(location) {
                            touch(
                                footprint,
                                Location::Protocol(ProtocolLocation::Race(Box::new(
                                    location.clone(),
                                ))),
                            );
                        }
                        match class {
                            AccessClass::Store | AccessClass::Rmw => {
                                touch(footprint, messages(location));
                            }
                            AccessClass::Load | AccessClass::Local => {
                                footprint.reads.insert(messages(location));
                                footprint.enabling.insert(messages(location));
                            }
                        }
                        if ordering == Some(AccessOrdering::SeqCst) || collects {
                            touch(footprint, graph.clone());
                        }
                    }
                }
                true
            }
            FootprintStep::Gated(GatedStep::Fork) => {
                if viewed {
                    touch(footprint, view);
                } else {
                    for location in shared {
                        footprint.writes.insert(messages(location));
                    }
                    footprint.writes.insert(fence_view);
                    footprint.writes.insert(graph);
                    footprint.writes.insert(view);
                }
                true
            }
            FootprintStep::Gated(GatedStep::Join) => {
                for below in component
                    .threads
                    .keys()
                    .filter(|path| *path != thread && thread.is_prefix_of(path))
                {
                    touch(
                        footprint,
                        Location::Protocol(ProtocolLocation::View(below.clone())),
                    );
                }
                if viewed {
                    touch(footprint, view);
                    let outermost = !component
                        .threads
                        .keys()
                        .any(|path| path != thread && path.is_prefix_of(thread));
                    if outermost {
                        for location in shared {
                            footprint.writes.insert(messages(location));
                        }
                        footprint.writes.insert(fence_view);
                    }
                    if outermost || collects {
                        footprint.writes.insert(graph);
                    }
                }
                true
            }
            FootprintStep::Gated(GatedStep::Send) => {
                if viewed {
                    footprint.reads.insert(view);
                }
                true
            }
            FootprintStep::Gated(GatedStep::Receive) => {
                if viewed {
                    touch(footprint, view);
                    if collects {
                        touch(footprint, graph);
                    }
                }
                true
            }
            FootprintStep::Gated(GatedStep::Fence(ordering)) => {
                if viewed {
                    touch(footprint, view);
                    if ordering == AccessOrdering::SeqCst {
                        touch(footprint, fence_view);
                    }
                    if ordering == AccessOrdering::SeqCst || collects {
                        touch(footprint, graph);
                    }
                }
                true
            }
            FootprintStep::Gated(GatedStep::Attempt) => true,
            FootprintStep::Memory { .. } => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_checked::key::DeclarationKey;
    use ix_trace_rs::trace;

    fn complete_borrowed_component() -> RaComponent {
        let location = Location::AnyField {
            field: DeclarationKey::fixture("Cell/v"),
        };
        let cell = Cell {
            population: DeclarationKey::fixture("Cell"),
            key: "x".to_owned(),
            field: DeclarationKey::fixture("Cell/v"),
            name: "v".to_owned(),
        };
        let left = ThreadPath::root(2);
        let right = ThreadPath::root(10);
        let mut race = RaceMap::new();
        super::super::race::set_write(&mut race, &location);
        super::super::race::set_read(&mut race, &location, &left);
        let mut summary = RaceSummary::default();
        summary.record(&AccessRecord {
            thread: left.clone(),
            location: location.clone(),
            reads: true,
            writes: true,
            ordering: None,
        });
        let view = View {
            at: BTreeMap::from([(location.clone(), 0)]),
            frontier: BTreeMap::from([(left.clone(), 8), (right.clone(), 8)]),
            race: race.clone(),
        };
        let mut component = RaComponent::default();
        component.shared.insert(
            location.clone(),
            Arc::new(Shared {
                cell,
                key: Enc::shared(location_enc(&location, None)),
                messages: vec![
                    Message {
                        id: 1,
                        value: None,
                        enc: Enc::shared(Enc::Null),
                        view: View::default(),
                        attached: false,
                    },
                    Message {
                        id: 2,
                        value: None,
                        enc: Enc::shared(Enc::Bool(true)),
                        view: view.clone(),
                        attached: true,
                    },
                ],
            }),
        );
        component.races.insert(location.clone(), summary);
        component.threads.insert(
            left.clone(),
            Arc::new(Views {
                cur: view.clone(),
                acq: View::default(),
                rel: BTreeMap::from([(location.clone(), view.clone())]),
            }),
        );
        component.threads.insert(
            right.clone(),
            Arc::new(Views {
                cur: view.clone(),
                acq: view.clone(),
                rel: BTreeMap::new(),
            }),
        );
        component.sc = view;
        component.events.insert(
            5,
            ScEvent {
                thread: left.clone(),
                kind: EventKind::Write,
                location: Some(location.clone()),
                read: None,
                write: Some(1),
            },
        );
        component.events.insert(
            6,
            ScEvent {
                thread: right,
                kind: EventKind::Read,
                location: Some(location.clone()),
                read: Some(2),
                write: None,
            },
        );
        component.events.insert(
            7,
            ScEvent {
                thread: ThreadPath::root(3),
                kind: EventKind::Rmw,
                location: Some(location.clone()),
                read: Some(1),
                write: Some(2),
            },
        );
        component.events.insert(
            8,
            ScEvent {
                thread: ThreadPath::root(100),
                kind: EventKind::Fence,
                location: None,
                read: None,
                write: None,
            },
        );
        component.order = BTreeSet::from([(5, 7), (6, 7), (7, 8)]);
        component
            .fronts
            .insert(location, BTreeSet::from([5, 6, 7, 8]));
        component.owed.insert(left, BTreeSet::from([5, 6, 7, 8]));
        component.next = 9;
        component
    }

    #[test]
    #[trace("FR-120-AC-42", "FR-1051-AC-43")]
    fn borrowed_ra_projection_matches_original_nonempty_maps_events_and_admission() {
        use super::super::memory::borrowed::tests::Owner;
        use filament_semantic_value::identity_limits::IdentityLimits;
        let component = complete_borrowed_component();
        // This unchanged tree writer is the pre-correction format oracle.
        let expected = Canonicalizer::default()
            .to_vec(&component.enc(), Limits::new(1_000_000))
            .unwrap();
        let json: serde_json::Value = serde_json::from_slice(&expected).unwrap();
        let graph = json["entries"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["key"]["type"] == "sc-graph")
            .unwrap();
        let kinds: Vec<_> = graph["value"]["events"]
            .as_array()
            .unwrap()
            .iter()
            .map(|event| event["kind"].as_str().unwrap())
            .collect();
        assert_eq!(kinds, ["fence", "read", "rmw", "write"]);
        assert_eq!(graph["value"]["edges"].as_array().unwrap().len(), 3);
        assert!(json["entries"]
            .as_array()
            .unwrap()
            .iter()
            .any(|entry| entry["key"]["type"] == "race-summary"));
        assert_eq!(
            filament_canonical::to_vec(&component, Limits::new(1_000_000)).unwrap(),
            expected
        );
        let identity = IdentityLimits {
            input_bytes: 1_000_000,
        };
        let model = Ra::new(4);
        let mut owner = Owner::new(100_000_000, 100_000_000);
        owner
            .0
            .accounted_charge(
                filament_contract_model::NativeJoinChargeKind::Work,
                7,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "prior-ra-work",
                },
            )
            .unwrap();
        let mut actual = Vec::new();
        {
            let mut writer = Writer::with_reservation(
                &mut actual,
                Limits::new(identity.input_bytes),
                &mut owner,
            );
            model
                .write_component_into(&component, identity, &mut writer)
                .unwrap();
            writer.finish().unwrap();
        }
        assert_eq!(actual, expected);
        assert!(owner.0.consumed().work > 7 && owner.0.consumed().storage > 0);
        let mut denied = Owner::new(0, 100_000_000);
        let mut output = Vec::new();
        {
            let mut writer = Writer::with_reservation(
                &mut output,
                Limits::new(identity.input_bytes),
                &mut denied,
            );
            assert!(matches!(
                model.write_component_into(&component, identity, &mut writer),
                Err(crate::simulation::model::ModelKeyError::Unsupported(
                    super::super::memory::borrowed::ADMISSION_REFUSED
                ))
            ));
        }
        assert_eq!(denied.0.consumed().work, 0);
        assert_eq!(denied.0.consumed().storage, 0);
        assert_eq!(output.capacity(), 0);
        let mut owner = Owner::new(100_000_000, 100_000_000);
        let mut output = Vec::new();
        let mut writer = Writer::with_reservation(&mut output, Limits::new(0), &mut owner);
        let error = model
            .write_component_into(&component, IdentityLimits { input_bytes: 0 }, &mut writer)
            .unwrap_err();
        assert!(
            matches!(error, crate::simulation::model::ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Limit(limit)
        ) if limit.setting() == fsl_foundation::Setting::IdentityInputBytes && limit.configured_bound() == 0 && limit.actual() > 0)
        );
    }

    #[trace("TC-674", "FR-229-AC-6")]
    #[test]
    fn a_view_at_a_collected_message_encodes_as_the_earliest_live_message() {
        let location = Location::AnyField {
            field: DeclarationKey::fixture("Cell/v"),
        };
        let cell = Cell {
            population: DeclarationKey::fixture("Cell"),
            key: "x".to_owned(),
            field: DeclarationKey::fixture("Cell/v"),
            name: "v".to_owned(),
        };
        let mut component = RaComponent::default();
        component.shared.insert(
            location.clone(),
            Arc::new(Shared {
                cell,
                messages: vec![Message {
                    id: 2,
                    value: None,
                    enc: Enc::shared(Enc::Null),
                    view: View::default(),
                    attached: false,
                }],
                key: Enc::shared(location_enc(&location, None)),
            }),
        );
        let stale = View {
            at: BTreeMap::from([(location.clone(), 1)]),
            ..View::default()
        };
        let live = View {
            at: BTreeMap::from([(location, 2)]),
            ..View::default()
        };
        let names = Names::default();
        let canonicalizer = Canonicalizer::default();
        let stale_key = canonicalizer
            .to_vec(&component.view_enc(&stale, &names), Limits::new(u64::MAX))
            .expect("a stale view is encodable");
        let live_key = canonicalizer
            .to_vec(
                &component.view_enc(&live, &Names::default()),
                Limits::new(u64::MAX),
            )
            .expect("a live view is encodable");
        assert_eq!(stale_key, live_key);
    }
}
