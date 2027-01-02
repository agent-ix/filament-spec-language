// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-221 and FR-229 (ADR-025 TSO-1 to TSO-8, MS-1, MS-2, MS-4, MB-3;
//! FSpec FR-436): [`Tso`], the x86-TSO memory model through the seam.
//!
//! The component is one FIFO store buffer per thread of an active `tso`
//! `parallel`: a sequence of (location, value) pairs in program order. A
//! thread with no buffer, outside every `tso` `parallel`, applies in place,
//! so a subject whose `parallel` controls all resolve to `sc` explores
//! exactly as under [`super::Sc`].
//!
//! - A load reads the newest buffered value of its location, else memory
//!   (the observation, SE-1 b).
//! - A store appends to its thread's buffer and leaves memory unchanged;
//!   a store that would exceed `max_store_buffer` is cut (MB-3).
//! - A read-modify-write, and a `seq_cst` store, is a locked access:
//!   enabled only when its thread's buffer is empty, it writes memory.
//! - `flush(b)` writes the oldest entry of `b`'s buffer to memory.
//! - `fork` and `send` need the thread's buffer empty; `join` needs every
//!   branch's buffer empty; branches start with empty buffers, and a join
//!   removes them.
//! - Atoms read memory: a buffered store is invisible to them.
//!
//! Every ordering but `seq_cst` on a store emits a plain `MOV` or nothing
//! (TSO-8), so it changes no behaviour here.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use filament_canonical::{Encode, Error, Limits, Sink, Writer};
use filament_checked::model::protocol::AccessClass;
use filament_exact::{Bounds, Stop, StorageBox, StorageBudget, Value};
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::protocol::AccessOrdering;
use ix_trace_rs::implements;

use super::access::location_enc;
use super::fairness::ProtocolFairness;
use super::footprint::ProtocolLocation;
use super::identity::{IdentityValue, ThreadPath};
use super::memory::borrowed::{self, MemoryKey};
use super::memory::{
    buffer_location, Access, CarriedKey, Chosen, FootprintStep, GatedStep, MemoryBranch,
    MemoryModel, MemoryStep, MemoryStepId, ReadChoice, SharedCell, Written,
};
use super::ra::{acquires, releases, CarriedView};
use super::race::{
    clear_read, clear_write, join_maps, race_map_retained_bytes, set_read, set_write, AccessRecord,
    DataRace, RaceMap, RaceSummary,
};
use crate::simulation::footprint::{Footprint, Location};
use crate::simulation::model::encode::{
    map_enc, untyped_value_enc, Canonicalizer, Enc, EncodeAdmission,
};
use crate::simulation::model::{Cell, ModelSimState};

/// The published default of a memory bound (ADR-025 MB-2).
pub const DEFAULT_MEMORY_BOUND: u64 = 4;

/// The name of `tso`'s memory step (ADR-025 TSO-5).
const FLUSH: &str = "flush";

/// FR-221: the x86-TSO memory model, with its store buffer bound
/// (FR-225).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Tso {
    max_store_buffer: u64,
}

impl Tso {
    /// `Tso` with at most `max_store_buffer` entries per buffer.
    pub fn new(max_store_buffer: u64) -> Self {
        Self { max_store_buffer }
    }

    /// The bound it runs under.
    pub fn max_store_buffer(&self) -> u64 {
        self.max_store_buffer
    }

    /// DR-3: the data race `access` completes, and its effect on the race
    /// Booleans in `next`, the component `write_one` left. The race is decided
    /// from the pre-state `component`, then the Booleans are updated, then
    /// the rule of RA-2 to RA-4 applies over the store a load reads or a
    /// store gives its Booleans to.
    fn track(
        &self,
        component: &TsoComponent,
        next: &mut TsoComponent,
        thread: &ThreadPath,
        access: &Access<'_>,
    ) -> Option<DataRace> {
        let shared = access.shared?;
        if !component.race.threads.contains_key(thread) {
            return None;
        }
        let (reads, writes) = match access.class {
            AccessClass::Load => (true, false),
            AccessClass::Store => (false, true),
            AccessClass::Rmw => (true, true),
            AccessClass::Local => return None,
        };
        let record = AccessRecord {
            thread: thread.clone(),
            location: shared.location.clone(),
            reads,
            writes,
            ordering: access.ordering,
        };
        let acquire = acquires(access.ordering);
        let rmw = access.class == AccessClass::Rmw;
        let race = component.race_of(
            &record,
            if rmw && acquire {
                component.race.memory.get(shared.location)
            } else {
                None
            },
        );
        next.note(&record);
        let source = match access.class {
            AccessClass::Load => Some(next.read_source(thread, shared.location)),
            AccessClass::Rmw => next.race.memory.get(shared.location).cloned(),
            AccessClass::Store | AccessClass::Local => None,
        };
        if let Some(source) = &source {
            next.race.read_from(thread, source, acquire);
        }
        if reads && !writes {
            return race;
        }
        let view = next.race.published(
            thread,
            shared.location,
            releases(access.ordering),
            source.as_ref().filter(|_| rmw),
        );
        let direct = locked(access.class, access.ordering) || !next.buffers.contains_key(thread);
        if direct {
            next.race.memory.insert(shared.location.clone(), view);
        } else if let Some(entry) = next
            .buffers
            .get_mut(thread)
            .and_then(|buffer| buffer.last_mut())
        {
            entry.race = view;
        }
        race
    }

    /// TSO-2 and TSO-5: where `thread`'s attempt `access` writes its delta.
    fn write_one(
        &self,
        component: &TsoComponent,
        thread: &ThreadPath,
        access: &Access<'_>,
        pre: &ModelSimState,
        post: ModelSimState,
    ) -> Written<TsoComponent> {
        let Some(buffer) = component.buffers.get(thread) else {
            return Written::Applied(Box::new(post), component.clone());
        };
        if locked(access.class, access.ordering) {
            if !buffer.is_empty() {
                return Written::Disabled;
            }
            return Written::Applied(Box::new(post), component.clone());
        }
        match (access.class, access.shared) {
            (AccessClass::Store, Some(shared)) => {
                if u64::try_from(buffer.len()).map_or(true, |held| held >= self.max_store_buffer) {
                    return Written::Cut;
                }
                let value = post.retained_cell(shared.cell).cloned();
                let mut model = unbuffered(pre, post, buffer);
                model.set_cell(shared.cell, pre.retained_cell(shared.cell).cloned());
                let mut next = component.clone();
                if let Some(owned) = next.buffers.get_mut(thread) {
                    owned.push(Buffered {
                        location: shared.location.clone(),
                        cell: shared.cell.clone(),
                        enc: value
                            .as_ref()
                            .map_or(Enc::Null, |value| untyped_value_enc(value)),
                        value,
                        location_enc: location_enc(shared.location, Some(shared.cell)),
                        race: RaceMap::new(),
                    });
                }
                Written::Applied(Box::new(model), next)
            }
            _ => Written::Applied(Box::new(unbuffered(pre, post, buffer)), component.clone()),
        }
    }
}

impl Default for Tso {
    /// The published default bound, 4.
    fn default() -> Self {
        Self::new(DEFAULT_MEMORY_BOUND)
    }
}

/// One buffered store: its location, the cell it names, and its value.
#[derive(Clone, Debug)]
pub struct Buffered {
    /// The location.
    pub location: Location,
    /// The cell of the model state it names.
    pub cell: Cell,
    /// The stored value; `None` leaves the field absent.
    pub value: Option<StorageBox<Value>>,
    enc: Enc,
    location_enc: Enc,
    /// The race Booleans the store was given (ADR-025 DR-3); empty when the
    /// subject has no non-atomic access.
    race: RaceMap,
}

impl PartialEq for Buffered {
    fn eq(&self, other: &Self) -> bool {
        self.location == other.location && self.enc == other.enc && self.race == other.race
    }
}

impl Eq for Buffered {}

/// `Tso`'s component (TSO-1): each live thread of an active `tso`
/// `parallel` and its buffer, oldest entry first.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TsoComponent {
    buffers: BTreeMap<ThreadPath, Vec<Buffered>>,
    /// The race summary of ADR-025 DR-3; empty when the subject has no
    /// non-atomic access.
    race: TsoRace,
}

impl TsoComponent {
    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    fn write_borrowed<S: Sink + ?Sized>(
        &self,
        limits: Limits,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        writer.admit_work(filament_canonical::WorkKind::DocumentVisit, 1)?;
        #[derive(Clone, Copy)]
        enum Row<'a> {
            Buffer(&'a [Buffered]),
            Summary(&'a RaceSummary),
            Carrier(&'a Carriers),
            Memory(&'a RaceMap),
        }
        let buffers = self.buffers.iter().map(|(thread, buffer)| {
            (
                MemoryKey::Tagged("store-buffer", "thread", IdentityValue::Thread(thread)),
                Row::Buffer(buffer.as_slice()),
            )
        });
        let summaries = self.race.summaries.iter().map(|(location, summary)| {
            (
                MemoryKey::Tagged(
                    "race-summary",
                    "location",
                    self.race.borrowed_location(location),
                ),
                Row::Summary(summary),
            )
        });
        let carriers = self.race.threads.iter().map(|(thread, carrier)| {
            (
                MemoryKey::Tagged("race-summaries", "thread", IdentityValue::Thread(thread)),
                Row::Carrier(carrier),
            )
        });
        let memory = self.race.memory.iter().map(|(location, map)| {
            (
                MemoryKey::Tagged(
                    "race-memory",
                    "location",
                    self.race.borrowed_location(location),
                ),
                Row::Memory(map),
            )
        });
        borrowed::write_map(
            buffers.chain(summaries).chain(carriers).chain(memory),
            limits,
            writer,
            admission,
            |row, writer, admission| match row {
                Row::Buffer(buffer) => {
                    writer.begin_object()?;
                    writer.name("type")?;
                    writer.string("sequence")?;
                    writer.name("elements")?;
                    writer.begin_array()?;
                    for entry in buffer {
                        writer.admit_work(filament_canonical::WorkKind::DocumentVisit, 1)?;
                        writer.begin_object()?;
                        writer.name("location")?;
                        entry.location_enc.encode_admitted(writer, admission)?;
                        writer.name("value")?;
                        entry.enc.encode_admitted(writer, admission)?;
                        if !self.race.summaries.is_empty() {
                            writer.name("race")?;
                            self.race
                                .write_borrowed_map(&entry.race, limits, writer, admission)?;
                        }
                        writer.end_object()?;
                    }
                    writer.end_array()?;
                    writer.end_object()
                }
                Row::Summary(summary) => self
                    .race
                    .write_borrowed_summary(summary, limits, writer, admission),
                Row::Carrier(carrier) => {
                    writer.begin_object()?;
                    writer.name("cur")?;
                    self.race
                        .write_borrowed_map(&carrier.cur, limits, writer, admission)?;
                    writer.name("acq")?;
                    self.race
                        .write_borrowed_map(&carrier.acq, limits, writer, admission)?;
                    writer.name("rel")?;
                    borrowed::write_map(
                        carrier.rel.iter().map(|(location, map)| {
                            (MemoryKey::Value(self.race.borrowed_location(location)), map)
                        }),
                        limits,
                        writer,
                        admission,
                        |map, writer, admission| {
                            self.race.write_borrowed_map(map, limits, writer, admission)
                        },
                    )?;
                    writer.end_object()
                }
                Row::Memory(map) => self.race.write_borrowed_map(map, limits, writer, admission),
            },
        )
    }

    /// The buffer of `thread`; `None` for a thread outside every `tso`
    /// `parallel`.
    pub fn buffer(&self, thread: &ThreadPath) -> Option<&[Buffered]> {
        self.buffers.get(thread).map(Vec::as_slice)
    }

    /// Every thread with a buffer, in path order.
    pub fn threads(&self) -> impl Iterator<Item = &ThreadPath> {
        self.buffers.keys()
    }

    fn enc(&self) -> Enc {
        let racing = !self.race.summaries.is_empty();
        let mut entries: Vec<(Enc, Enc)> = self
            .buffers
            .iter()
            .map(|(thread, buffer)| {
                (
                    Enc::tagged("store-buffer", vec![("thread", thread.enc())]),
                    Enc::tagged(
                        "sequence",
                        vec![(
                            "elements",
                            Enc::Array(
                                buffer
                                    .iter()
                                    .map(|entry| {
                                        let mut members = vec![
                                            ("location", entry.location_enc.clone()),
                                            ("value", entry.enc.clone()),
                                        ];
                                        if racing {
                                            members.push(("race", self.race.map_enc(&entry.race)));
                                        }
                                        Enc::Object(members)
                                    })
                                    .collect(),
                            ),
                        )],
                    ),
                )
            })
            .collect();
        entries.extend(self.race.entries());
        map_enc(entries)
    }

    /// DR-3: `f` over the race Booleans of every happens-before carrier the
    /// component holds: each thread's current, acquire and release
    /// summaries, each buffered store and each memory value.
    fn each_race_map(&mut self, mut f: impl FnMut(&mut RaceMap)) {
        for carriers in self.race.threads.values_mut() {
            f(&mut carriers.cur);
            f(&mut carriers.acq);
            for map in carriers.rel.values_mut() {
                f(map);
            }
        }
        for map in self.race.memory.values_mut() {
            f(map);
        }
        for buffer in self.buffers.values_mut() {
            for entry in buffer {
                f(&mut entry.race);
            }
        }
    }

    /// DR-3 and ADR-025 DR-4: the data race `access` completes, decided from
    /// its pre-state over the accessing thread's current summary, joined
    /// with `read` for an acquire read-modify-write. `None` for a location
    /// with no race summary.
    fn race_of(&self, access: &AccessRecord, read: Option<&RaceMap>) -> Option<DataRace> {
        let summary = self.race.summaries.get(&access.location)?;
        let mut carrier = self
            .race
            .threads
            .get(&access.thread)
            .and_then(|carriers| carriers.cur.get(&access.location))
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
    /// location's write Boolean true in the writer's current and acquire
    /// summaries and false in every other carrier, and a read its thread's
    /// read Boolean likewise.
    fn note(&mut self, access: &AccessRecord) {
        let Some(summary) = self.race.summaries.get_mut(&access.location) else {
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
        if let Some(carriers) = self.race.threads.get_mut(thread) {
            for map in [&mut carriers.cur, &mut carriers.acq] {
                if access.writes {
                    set_write(map, location);
                }
                if access.reads {
                    set_read(map, location, thread);
                }
            }
        }
    }

    /// The Booleans of the store a load of `location` by `thread` reads
    /// from: its newest buffered store of the location, else memory.
    fn read_source(&self, thread: &ThreadPath, location: &Location) -> RaceMap {
        self.buffers
            .get(thread)
            .and_then(|buffer| {
                buffer
                    .iter()
                    .rev()
                    .find(|entry| entry.location == *location)
            })
            .map(|entry| entry.race.clone())
            .or_else(|| self.race.memory.get(location).cloned())
            .unwrap_or_default()
    }
}

fn retained_thread_path_bytes(thread: &ThreadPath) -> usize {
    thread.steps.iter().fold(
        std::mem::size_of::<ThreadPath>().saturating_add(
            thread
                .steps
                .capacity()
                .saturating_mul(std::mem::size_of::<super::identity::PathStep>()),
        ),
        |bytes, step| {
            let capacity = match step {
                super::identity::PathStep::Branch { node, branch, .. } => {
                    node.capacity().saturating_add(branch.capacity())
                }
                super::identity::PathStep::Compensation { template, .. } => template.capacity(),
            };
            bytes.saturating_add(capacity)
        },
    )
}

fn tree_map_storage<K, V>(len: usize) -> usize {
    len.saturating_mul(
        std::mem::size_of::<(K, V)>().saturating_add(3 * std::mem::size_of::<usize>()),
    )
}

fn retained_race_component_bytes(race: &TsoRace) -> usize {
    let mut bytes = tree_map_storage::<Location, RaceSummary>(race.summaries.len())
        .saturating_add(tree_map_storage::<Location, Enc>(race.locations.len()))
        .saturating_add(tree_map_storage::<ThreadPath, Carriers>(race.threads.len()))
        .saturating_add(tree_map_storage::<Location, RaceMap>(race.memory.len()));
    for summary in race.summaries.values() {
        bytes = bytes.saturating_add(summary.retained_bytes());
    }
    for (thread, carriers) in &race.threads {
        bytes = bytes
            .saturating_add(retained_thread_path_bytes(thread))
            .saturating_add(race_map_retained_bytes(&carriers.cur))
            .saturating_add(race_map_retained_bytes(&carriers.acq))
            .saturating_add(tree_map_storage::<Location, RaceMap>(carriers.rel.len()));
        for map in carriers.rel.values() {
            bytes = bytes.saturating_add(race_map_retained_bytes(map));
        }
    }
    for map in race.memory.values() {
        bytes = bytes.saturating_add(race_map_retained_bytes(map));
    }
    bytes
}

/// A thread's three summaries (ADR-025 DR-3), which play the part of RA-1's
/// views of the same names for the race Booleans.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Carriers {
    cur: RaceMap,
    acq: RaceMap,
    rel: BTreeMap<Location, RaceMap>,
}

impl Carriers {
    /// These summaries joined with `other`'s.
    fn join(&mut self, other: &Self) {
        join_maps(&mut self.cur, &other.cur);
        join_maps(&mut self.acq, &other.acq);
        for (location, map) in &other.rel {
            join_maps(self.rel.entry(location.clone()).or_default(), map);
        }
    }
}

/// `tso`'s race summary (ADR-025 DR-3, FSpec FR-438): the summary of each
/// location with a non-atomic access, each live thread's summaries and each
/// memory value's Booleans; buffered stores and queued `send`s carry theirs.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct TsoRace {
    summaries: BTreeMap<Location, RaceSummary>,
    /// The encoding of each shared location, for the state key.
    locations: BTreeMap<Location, Enc>,
    threads: BTreeMap<ThreadPath, Carriers>,
    memory: BTreeMap<Location, RaceMap>,
}

impl TsoRace {
    #[implements("FR-120-AC-42")]
    fn borrowed_location<'a>(&'a self, location: &Location) -> IdentityValue<'a> {
        self.locations
            .get(location)
            .map_or(IdentityValue::Null, IdentityValue::Tree)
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
    fn write_borrowed_map<S: Sink + ?Sized>(
        &self,
        race: &RaceMap,
        limits: Limits,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        borrowed::write_map(
            self.summaries.iter().map(|(location, summary)| {
                (
                    MemoryKey::Value(self.borrowed_location(location)),
                    (location, summary),
                )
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

    /// Entering an outermost `tso` `parallel` with a non-atomic access,
    /// nothing is written: every carrier holds the write Boolean of each
    /// location true (FSpec FR-438).
    fn enter(&mut self, parent: &ThreadPath, cells: &[SharedCell<'_>]) {
        if !cells.iter().any(|cell| cell.non_atomic) {
            return;
        }
        for cell in cells {
            self.locations.insert(
                cell.location.clone(),
                location_enc(cell.location, Some(cell.cell)),
            );
            if cell.non_atomic {
                self.summaries
                    .insert(cell.location.clone(), RaceSummary::default());
            }
        }
        let mut tip = RaceMap::new();
        for location in self.summaries.keys() {
            set_write(&mut tip, location);
        }
        for location in self.locations.keys() {
            self.memory.insert(location.clone(), tip.clone());
        }
        let rel = self
            .locations
            .keys()
            .map(|location| (location.clone(), tip.clone()))
            .collect();
        self.threads.insert(
            parent.clone(),
            Carriers {
                cur: tip.clone(),
                acq: tip,
                rel,
            },
        );
    }

    /// A carrier's Booleans for every location with a race summary.
    fn map_enc(&self, race: &RaceMap) -> Enc {
        map_enc(
            self.summaries
                .iter()
                .map(|(location, summary)| {
                    let bools = race.get(location).cloned().unwrap_or_default();
                    (self.location_enc(location), bools.enc(summary))
                })
                .collect(),
        )
    }

    fn location_enc(&self, location: &Location) -> Enc {
        self.locations.get(location).cloned().unwrap_or(Enc::Null)
    }

    /// The state-key entries of the summaries, thread summaries and memory
    /// values.
    fn entries(&self) -> Vec<(Enc, Enc)> {
        let mut entries = Vec::new();
        for (location, summary) in &self.summaries {
            entries.push((
                Enc::tagged(
                    "race-summary",
                    vec![("location", self.location_enc(location))],
                ),
                summary.enc(),
            ));
        }
        for (thread, carriers) in &self.threads {
            entries.push((
                Enc::tagged("race-summaries", vec![("thread", thread.enc())]),
                Enc::Object(vec![
                    ("cur", self.map_enc(&carriers.cur)),
                    ("acq", self.map_enc(&carriers.acq)),
                    (
                        "rel",
                        map_enc(
                            carriers
                                .rel
                                .iter()
                                .map(|(location, map)| {
                                    (self.location_enc(location), self.map_enc(map))
                                })
                                .collect(),
                        ),
                    ),
                ]),
            ));
        }
        for (location, map) in &self.memory {
            entries.push((
                Enc::tagged(
                    "race-memory",
                    vec![("location", self.location_enc(location))],
                ),
                self.map_enc(map),
            ));
        }
        entries
    }

    /// RA-2 for the race Booleans: `thread` reads from a store whose
    /// Booleans are `source`.
    fn read_from(&mut self, thread: &ThreadPath, source: &RaceMap, acquire: bool) {
        if let Some(carriers) = self.threads.get_mut(thread) {
            join_maps(&mut carriers.acq, source);
            if acquire {
                join_maps(&mut carriers.cur, source);
            }
        }
    }

    /// RA-3, RA-4 for the race Booleans: the Booleans a store of `location`
    /// by `thread` is given, joined with those of the store an
    /// read-modify-write reads.
    fn published(
        &mut self,
        thread: &ThreadPath,
        location: &Location,
        release: bool,
        read: Option<&RaceMap>,
    ) -> RaceMap {
        let mut view = match self.threads.get_mut(thread) {
            Some(carriers) if release => {
                carriers.rel.insert(location.clone(), carriers.cur.clone());
                carriers.cur.clone()
            }
            Some(carriers) => carriers.rel.get(location).cloned().unwrap_or_default(),
            None => RaceMap::new(),
        };
        if let Some(read) = read {
            join_maps(&mut view, read);
        }
        view
    }
}

/// FSpec FR-436: the state key's `memory` member maps each
/// `{"type":"store-buffer","thread":<path>}` to its sequence.
impl Encode for TsoComponent {
    #[implements("FR-120-AC-42")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        // Legacy Enc map ordering used this same temporary-key ceiling. The
        // native owner passes its original identity ceiling to this kernel.
        self.write_borrowed(Limits::new(u64::MAX), writer, &mut EncodeAdmission::Legacy)
    }
}

/// Whether an access is a locked one (TSO-5): a read-modify-write, or a
/// `seq_cst` store.
fn locked(class: AccessClass, ordering: Option<AccessOrdering>) -> bool {
    class == AccessClass::Rmw
        || (class == AccessClass::Store && ordering == Some(AccessOrdering::SeqCst))
}

/// `model` with each of `buffer`'s entries, oldest first, written to its
/// cell, so the newest entry of each location wins.
fn overlay(model: &ModelSimState, buffer: &[Buffered]) -> ModelSimState {
    let mut seen = model.clone();
    for entry in buffer {
        seen.set_cell(&entry.cell, entry.value.clone());
    }
    seen
}

/// `post` with each location of `buffer` back at its memory value in
/// `pre`: what the observation overlaid is not written.
fn unbuffered(pre: &ModelSimState, mut post: ModelSimState, buffer: &[Buffered]) -> ModelSimState {
    for entry in buffer {
        post.set_cell(&entry.cell, pre.retained_cell(&entry.cell).cloned());
    }
    post
}

impl MemoryModel for Tso {
    fn write_bound(&self) -> Option<(fsl_foundation::Setting, u64)> {
        Some((
            fsl_foundation::Setting::ModelCheckMaxStoreBuffer,
            self.max_store_buffer,
        ))
    }

    type Component = TsoComponent;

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
        component: &TsoComponent,
        bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<usize, Stop> {
        let encoded = filament_canonical::to_vec(&component.enc(), Limits::new(u64::MAX))
            .map_or(0, |bytes| bytes.len());
        component.buffers.iter().try_fold(
            std::mem::size_of::<TsoComponent>()
                .saturating_add(encoded)
                .saturating_add(retained_race_component_bytes(&component.race))
                .saturating_add(
                    component
                        .buffers
                        .len()
                        .saturating_mul(std::mem::size_of::<(ThreadPath, Vec<Buffered>)>()),
                ),
            |bytes, (thread, buffer)| {
                let mut bytes = bytes
                    .saturating_add(retained_thread_path_bytes(thread))
                    .saturating_add(
                        buffer
                            .capacity()
                            .saturating_mul(std::mem::size_of::<Buffered>()),
                    );
                for entry in buffer {
                    bytes = bytes
                        .saturating_add(std::mem::size_of::<Cell>())
                        .saturating_add(entry.cell.key.capacity())
                        .saturating_add(entry.cell.name.capacity())
                        .saturating_add(super::ra::retained_value_bytes(
                            entry.value.as_ref(),
                            bounds,
                        )?);
                }
                Ok(bytes)
            },
        )
    }

    /// The component's typed canonical form, written straight to bytes.
    fn key_bytes(
        &self,
        component: &TsoComponent,
        canonical: &Canonicalizer,
        limits: Limits,
    ) -> Option<Vec<u8>> {
        canonical.written(&component.enc(), limits)
    }

    fn models(&self) -> &'static [MemoryModelName] {
        &[MemoryModelName::Sc, MemoryModelName::Tso]
    }

    fn initial(&self) -> TsoComponent {
        TsoComponent::default()
    }

    /// TSO-3: memory with the thread's own buffered stores.
    fn observe<'s>(
        &self,
        component: &TsoComponent,
        thread: &ThreadPath,
        model: &'s ModelSimState,
    ) -> Cow<'s, ModelSimState> {
        match component.buffers.get(thread) {
            Some(buffer) if !buffer.is_empty() => Cow::Owned(overlay(model, buffer)),
            _ => Cow::Borrowed(model),
        }
    }

    /// TSO-2 and TSO-5.
    fn write(
        &self,
        component: &TsoComponent,
        thread: &ThreadPath,
        access: &Access<'_>,
        _read: Option<ReadChoice>,
        pre: &ModelSimState,
        post: ModelSimState,
    ) -> Vec<Chosen<TsoComponent>> {
        match self.write_one(component, thread, access, pre, post) {
            Written::Applied(model, mut next) => {
                let race = self.track(component, &mut next, thread, access);
                vec![Chosen {
                    choice: None,
                    written: Written::Applied(model, next),
                    race,
                }]
            }
            other => Chosen::only(other),
        }
    }

    /// RA-5 for the race Booleans: an acquire fence joins the acquire
    /// summary into the current one, a release fence sets every release
    /// summary to it. `tso` has no counterpart of `S`.
    fn fence(
        &self,
        component: &TsoComponent,
        thread: &ThreadPath,
        ordering: AccessOrdering,
    ) -> Option<TsoComponent> {
        let mut next = component.clone();
        let TsoRace {
            locations, threads, ..
        } = &mut next.race;
        if let Some(carriers) = threads.get_mut(thread) {
            if acquires(Some(ordering)) {
                let acquired = carriers.acq.clone();
                join_maps(&mut carriers.cur, &acquired);
            }
            if releases(Some(ordering)) {
                for location in locations.keys() {
                    carriers.rel.insert(location.clone(), carriers.cur.clone());
                }
            }
        }
        Some(next)
    }

    /// RA-6 for the race Booleans: the sender's current summary.
    fn send(&self, component: &TsoComponent, thread: &ThreadPath) -> Option<CarriedView> {
        component
            .race
            .threads
            .get(thread)
            .map(|carriers| CarriedView::of_race(carriers.cur.clone()))
    }

    /// RA-6 for the race Booleans: the carried summary joined into the
    /// receiver's current and acquire summaries.
    fn receive(
        &self,
        component: &TsoComponent,
        thread: &ThreadPath,
        carried: &CarriedView,
    ) -> TsoComponent {
        let mut next = component.clone();
        if let Some(carriers) = next.race.threads.get_mut(thread) {
            join_maps(&mut carriers.cur, carried.race());
            join_maps(&mut carriers.acq, carried.race());
        }
        next
    }

    /// DR-3: a summary a queued `send` carries is a happens-before carrier
    /// too.
    fn carried_after(&self, carried: &mut CarriedView, access: &AccessRecord) {
        if access.writes {
            clear_write(carried.race_mut(), &access.location);
        }
        if access.reads {
            clear_read(carried.race_mut(), &access.location, &access.thread);
        }
    }

    fn carried_choice_key(
        &self,
        component: &TsoComponent,
        carried: &CarriedView,
    ) -> Option<CarriedKey> {
        (!component.race.summaries.is_empty()).then(|| self.carried_key(component, carried))
    }

    fn carried_member(&self) -> &'static str {
        "race"
    }

    fn carried_key(&self, component: &TsoComponent, carried: &CarriedView) -> CarriedKey {
        CarriedKey(component.race.map_enc(carried.race()))
    }

    /// TSO-4: `flush(b)` for each non-empty buffer.
    fn internal_steps(
        &self,
        component: &TsoComponent,
        model: &ModelSimState,
    ) -> Vec<MemoryStep<TsoComponent>> {
        component
            .buffers
            .iter()
            .filter_map(|(thread, buffer)| {
                let oldest = buffer.first()?;
                let mut written = model.clone();
                written.set_cell(&oldest.cell, oldest.value.clone());
                let mut next = component.clone();
                if let Some(owned) = next.buffers.get_mut(thread) {
                    owned.remove(0);
                }
                // DR-3: the memory value carries the Booleans its store was
                // given.
                if next.race.threads.contains_key(thread) {
                    next.race
                        .memory
                        .insert(oldest.location.clone(), oldest.race.clone());
                }
                Some(MemoryStep {
                    identity: MemoryStepId {
                        model: MemoryModelName::Tso,
                        step: FLUSH,
                        thread: thread.clone(),
                    },
                    component: next,
                    model: written,
                })
            })
            .collect()
    }

    /// TSO-7: `fork` and `send` need the thread's buffer empty, `join`
    /// every buffer below the thread.
    fn gate(&self, component: &TsoComponent, thread: &ThreadPath, step: GatedStep) -> bool {
        let empty = |path: &ThreadPath| component.buffers.get(path).is_none_or(Vec::is_empty);
        match step {
            GatedStep::Fork | GatedStep::Send => empty(thread),
            GatedStep::Join => component
                .buffers
                .iter()
                .filter(|(path, _)| *path != thread && thread.is_prefix_of(path))
                .all(|(_, buffer)| buffer.is_empty()),
            // TSO-6: a `seq_cst` fence is `MFENCE`, enabled once the
            // thread's buffer has drained; any other fence emits nothing.
            GatedStep::Fence(AccessOrdering::SeqCst) => empty(thread),
            GatedStep::Receive | GatedStep::Attempt | GatedStep::Fence(_) => true,
        }
    }

    /// TSO-7: every branch of a `tso` `parallel` starts with an empty
    /// buffer.
    fn split(
        &self,
        component: &TsoComponent,
        parent: &ThreadPath,
        branches: &[ThreadPath],
        model: MemoryModelName,
        shared: &[SharedCell<'_>],
        _state: &ModelSimState,
    ) -> TsoComponent {
        if model != MemoryModelName::Tso {
            return component.clone();
        }
        let mut next = component.clone();
        for branch in branches {
            next.buffers.insert(branch.clone(), Vec::new());
        }
        // DR-3: entering an outermost `tso` `parallel` starts the summaries;
        // each branch starts with its parent's.
        if !next.race.threads.contains_key(parent) {
            next.race.enter(parent, shared);
        }
        if let Some(carriers) = next.race.threads.get(parent).cloned() {
            for branch in branches {
                next.race.threads.insert(branch.clone(), carriers.clone());
            }
        }
        next
    }

    /// TSO-7: a join removes its branches' buffers, which its gate found
    /// empty.
    fn merge(
        &self,
        component: &TsoComponent,
        parent: &ThreadPath,
        branches: &[ThreadPath],
    ) -> TsoComponent {
        let mut next = component.clone();
        next.buffers
            .retain(|path, _| !branches.iter().any(|branch| branch.is_prefix_of(path)));
        // DR-3: the parent's summaries become the join of its branches';
        // after an outermost join nothing is live.
        let mut joined: Option<Carriers> = None;
        for branch in branches {
            let Some(carriers) = next.race.threads.remove(branch) else {
                continue;
            };
            match &mut joined {
                Some(all) => all.join(&carriers),
                None => joined = Some(carriers),
            }
        }
        next.race
            .threads
            .retain(|path, _| !branches.iter().any(|branch| branch.is_prefix_of(path)));
        if let Some(carriers) = joined {
            next.race.threads.insert(parent.clone(), carriers);
        }
        if next.race.threads.keys().all(|path| path == parent) {
            next.race = TsoRace::default();
        }
        next
    }

    /// MS-2: memory; buffered stores are not visible to atoms.
    fn atom_values<'s>(
        &self,
        _component: &TsoComponent,
        model: &'s ModelSimState,
    ) -> Cow<'s, ModelSimState> {
        Cow::Borrowed(model)
    }

    /// MF-1: `fair weak each flush(b)` for each thread `b` of each `tso`
    /// `parallel`, one member per branch whose threads it covers.
    fn fairness(&self, branches: &[MemoryBranch]) -> Vec<ProtocolFairness> {
        branches
            .iter()
            .filter(|branch| branch.model == MemoryModelName::Tso)
            .map(|branch| {
                ProtocolFairness::memory_step(
                    MemoryModelName::Tso,
                    FLUSH,
                    branch.parallel.clone(),
                    branch.branch.clone(),
                )
            })
            .collect()
    }

    /// MR-1 under `tso`, for a thread with a buffer:
    ///
    /// - every attempt reads `buf(b)`, which its observation overlays and
    ///   which enables a locked access and a store under the bound; a plain
    ///   store writes `buf(b)` in place of its shared location's `mem(ℓ)`;
    ///   a load and a locked access keep their model reads and writes of
    ///   `mem(ℓ)`;
    /// - `fork`, `send` and a `seq_cst` fence are enabled by `buf(b)`
    ///   (TSO-6);
    /// - `join` is enabled by, and removes, the buffer of every thread
    ///   below it;
    /// - `flush(b)` reads and writes `buf(b)` and writes `mem(ℓ)` of every
    ///   shared location.
    ///
    /// A thread with no buffer applies in place, so its steps keep their
    /// `sc` footprints.
    fn footprint(
        &self,
        component: &TsoComponent,
        thread: &ThreadPath,
        step: FootprintStep<'_>,
        _shared: &BTreeSet<Location>,
        footprint: &mut Footprint,
    ) -> bool {
        let buffered = component.buffers.contains_key(thread);
        let own = buffer_location(thread);
        // MR-1: an access to a location with a race summary reads and writes
        // `race(ℓ)`. Every other step changes a carrier's Booleans of `ℓ` by
        // a copy or an or, which commutes with a write's clear, so only the
        // accesses to `ℓ` and the `flush` of its stores meet it.
        let race = |footprint: &mut Footprint, location: &Location| {
            if component.race.summaries.contains_key(location) {
                let race = Location::Protocol(ProtocolLocation::Race(Box::new(location.clone())));
                footprint.reads.insert(race.clone());
                footprint.enabling.insert(race.clone());
                footprint.writes.insert(race);
            }
        };
        match step {
            FootprintStep::Attempt {
                class,
                ordering,
                shared,
            } => {
                if let Some(location) =
                    shared.filter(|_| component.race.threads.contains_key(thread))
                {
                    race(footprint, location);
                }
                if buffered {
                    footprint.reads.insert(own.clone());
                    footprint.enabling.insert(own.clone());
                    if let (AccessClass::Store, false, Some(shared)) =
                        (class, locked(class, ordering), shared)
                    {
                        footprint.writes.remove(shared);
                        footprint.writes.insert(own);
                    }
                }
                true
            }
            FootprintStep::Gated(
                GatedStep::Fork | GatedStep::Send | GatedStep::Fence(AccessOrdering::SeqCst),
            ) => {
                if buffered {
                    footprint.reads.insert(own.clone());
                    footprint.enabling.insert(own);
                }
                true
            }
            FootprintStep::Gated(GatedStep::Join) => {
                for below in component
                    .buffers
                    .keys()
                    .filter(|path| *path != thread && thread.is_prefix_of(path))
                {
                    let location = buffer_location(below);
                    footprint.reads.insert(location.clone());
                    footprint.enabling.insert(location.clone());
                    footprint.writes.insert(location);
                }
                true
            }
            FootprintStep::Gated(GatedStep::Receive | GatedStep::Attempt | GatedStep::Fence(_)) => {
                true
            }
            // `flush` is the one internal step `tso` takes (TSO-4), so its
            // model and thread identify it.
            FootprintStep::Memory { identity, stored } => {
                if identity.model != MemoryModelName::Tso || identity.thread != *thread || !buffered
                {
                    return false;
                }
                footprint.reads.insert(own.clone());
                footprint.enabling.insert(own.clone());
                footprint.writes.insert(own);
                footprint.writes.extend(stored.iter().cloned());
                for location in stored.iter() {
                    race(footprint, location);
                }
                true
            }
        }
    }
}

#[cfg(test)]
mod retained_component_tests {
    use super::{MemoryModel, ThreadPath, Tso, TsoComponent};
    use filament_canonical::Limits;
    use ix_trace_rs::trace;

    fn complete_component() -> TsoComponent {
        use super::*;
        use filament_checked::key::DeclarationKey;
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
        set_write(&mut race, &location);
        set_read(&mut race, &location, &left);
        let mut summary = RaceSummary::default();
        summary.record(&AccessRecord {
            thread: left.clone(),
            location: location.clone(),
            reads: true,
            writes: true,
            ordering: None,
        });
        let value = Value::Integer(filament_exact::Integer::from(5_i64));
        let entry = Buffered {
            location: location.clone(),
            cell: cell.clone(),
            enc: untyped_value_enc(&value),
            value: Some({
                let (bounds, storage) = crate::test_support::context();
                filament_exact::StorageBox::admitted(value, &bounds, &storage).expect("a small box")
            }),
            location_enc: location_enc(&location, Some(&cell)),
            race: race.clone(),
        };
        let mut component = TsoComponent::default();
        component
            .buffers
            .insert(left.clone(), vec![entry.clone(), entry]);
        component.buffers.insert(right.clone(), Vec::new());
        component
            .race
            .locations
            .insert(location.clone(), location_enc(&location, Some(&cell)));
        component.race.summaries.insert(location.clone(), summary);
        component.race.memory.insert(location.clone(), race.clone());
        component.race.threads.insert(
            right,
            Carriers {
                cur: race.clone(),
                acq: race.clone(),
                rel: BTreeMap::from([(location, race)]),
            },
        );
        component
    }

    #[test]
    #[trace("FR-120-AC-42", "FR-1051-AC-43")]
    fn borrowed_tso_projection_matches_the_original_nonempty_key_and_admission() {
        use super::super::memory::borrowed::tests::Owner;
        use super::*;
        use filament_semantic_value::identity_limits::IdentityLimits;
        let component = complete_component();
        // The original owner tree is independent of the new shared writer.
        let expected = Canonicalizer::default()
            .to_vec(&component.enc(), Limits::new(1_000_000))
            .unwrap();
        let json: serde_json::Value = serde_json::from_slice(&expected).unwrap();
        let threads: Vec<_> = json["entries"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|entry| entry["key"]["type"] == "store-buffer")
            .map(|entry| entry["key"]["thread"]["instance"].as_str().unwrap())
            .collect();
        assert_eq!(
            threads,
            ["10", "2"],
            "canonical order differs from numeric thread order"
        );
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
        let model = Tso::new(4);
        let mut owner = Owner::new(10_000_000, 10_000_000);
        owner
            .0
            .charge(super::super::memory::borrowed::tests::ChargeKind::Work, 7)
            .unwrap();
        let mut actual = Vec::new();
        {
            let mut writer = filament_canonical::Writer::with_reservation(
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
        let mut denied = Owner::new(0, 10_000_000);
        let mut output = Vec::new();
        {
            let mut writer = filament_canonical::Writer::with_reservation(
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
        let mut owner = Owner::new(10_000_000, 10_000_000);
        let mut output = Vec::new();
        let mut writer =
            filament_canonical::Writer::with_reservation(&mut output, Limits::new(0), &mut owner);
        let error = model
            .write_component_into(&component, IdentityLimits { input_bytes: 0 }, &mut writer)
            .unwrap_err();
        assert!(
            matches!(error, crate::simulation::model::ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Limit(limit)
        ) if limit.setting() == fsl_foundation::Setting::IdentityInputBytes && limit.configured_bound() == 0 && limit.actual() > 0)
        );
    }

    #[test]
    #[trace("FR-255-AC-42")]
    fn retained_bytes_include_spare_store_buffer_capacity() {
        let model = Tso::new(4);
        let mut compact = TsoComponent::default();
        compact.buffers.insert(ThreadPath::root(0), Vec::new());
        let mut reserved = TsoComponent::default();
        reserved
            .buffers
            .insert(ThreadPath::root(0), Vec::with_capacity(128));

        let compact_encoding = filament_canonical::to_vec(&compact.enc(), Limits::new(u64::MAX))
            .expect("empty buffers have canonical encodings");
        let reserved_encoding = filament_canonical::to_vec(&reserved.enc(), Limits::new(u64::MAX))
            .expect("empty buffers have canonical encodings");

        assert_eq!(compact_encoding, reserved_encoding);
        let (bounds, storage) = crate::test_support::context();
        let bytes = |component: &TsoComponent| {
            model
                .retained_component_bytes(component, &bounds, &storage)
                .expect("empty buffers are measured")
        };
        assert!(bytes(&reserved) > bytes(&compact));
    }
}
