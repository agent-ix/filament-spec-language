// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-338 "Capture vectors and bound instances", FR-337 "Capture
//! observation" and FSpec FR-828 "Instance scope of an obligation": the
//! safety engine's monitor component for a clause that reads a capture or
//! that scopes a step identity read to one protocol instance.
//!
//! The component of one `over` binding is a set of obligation **lanes**. A
//! lane is one activation of the clause: the monitor state it has reached,
//! the values its captures fixed at its activation, and the protocol
//! instance it is bound to. Each lane is read through its own letters (a
//! position's observation read under the lane's captures, with every step
//! identity read masked unless the lane is bound to the step's live
//! instance), and rejects on its own. The states of two lanes are never
//! merged into one; two lanes equal in every member are one lane.
//!
//! A set of lanes is interned, and its handle is the [`StateId`] a node's
//! monitor component holds, so a product key and everything that threads
//! monitor states keep their shape: equal sets have one handle, which is all
//! the key needs.

use std::collections::HashMap;

use super::*;
use filament_exact::{RankedNode, RankedSegment, Value, ValueType};
use fsl_semantics::model::object_environment::StepPosition;

/// The protocol instance a lane is bound to (FR-338 `bound`).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct LaneBound {
    /// The instance's ordinal.
    pub(super) instance: u64,
    /// Whether the step that removes the instance has been taken.
    pub(super) removed: bool,
}

/// One activation of a clause (see the module comment).
pub(super) struct Lane {
    /// The monitor state the activation has reached. An armed lane has none
    /// yet and carries the monitor's initial state.
    pub(super) state: StateId,
    /// The values the activation's captures fixed, in source order, and the
    /// canonical bytes that are their identity.
    pub(super) values: Vec<Value>,
    pub(super) key: CaptureKey,
    /// The protocol instance the lane is bound to, none over a model
    /// subject or a protocol with one instance.
    pub(super) bound: Option<LaneBound>,
    /// An `"each-activate"` clause's captures, fixed at position 0 (FR-093);
    /// the lane is read by no letter, and each `activate` step forks a lane
    /// bound to the instance it starts from it.
    pub(super) armed: bool,
}

/// The identity bytes of a lane's capture vector (FR-338 "Capture vectors and
/// bound instances"): `live` while its bound instance runs, `dead` after the
/// step that removes it, which keeps a captured step identity by its presence
/// only (a removed instance's identities are read as `none`), so lanes of two
/// lifetimes coalesce (FR-338-AC-27).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct CaptureKey {
    pub(super) live: Vec<u8>,
    pub(super) dead: Vec<u8>,
}

type LaneId = (usize, Vec<u8>, Option<LaneBound>, bool);

impl Lane {
    fn borrowed_id(&self) -> (usize, &[u8], Option<LaneBound>, bool) {
        let key = match self.bound {
            Some(bound) if bound.removed => &self.key.dead,
            _ => &self.key.live,
        };
        (self.state.index(), key, self.bound, self.armed)
    }

    fn id(&self) -> LaneId {
        let key = match self.bound {
            Some(bound) if bound.removed => self.key.dead.clone(),
            _ => self.key.live.clone(),
        };
        (self.state.index(), key, self.bound, self.armed)
    }

    /// A copy of the lane, its captured values copied under the route's
    /// bounds and storage.
    fn copy(&self, ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        Ok(Self {
            state: self.state,
            values: copy_values(&self.values, ctx)?,
            key: self.key.clone(),
            bound: self.bound,
            armed: self.armed,
        })
    }
}

/// `values` copied under the route's bounds and storage.
fn copy_values(values: &[Value], ctx: &EvalContext<'_>) -> Result<Vec<Value>, Stop> {
    values
        .iter()
        .map(|value| value.checked_copy(ctx.bounds(), ctx.builder()))
        .collect()
}

/// The interned sets of lanes a run has met.
#[derive(Default)]
pub(super) struct LaneStore {
    sets: Vec<Vec<Lane>>,
    ids: HashMap<Vec<LaneId>, usize>,
    /// The bytes the interned sets own, in `sets` and in `ids`.
    bytes: u64,
}

/// A handle and the bytes its set added to the store: zero for a set the
/// store already held.
pub(super) struct Interned {
    pub(super) handle: StateId,
    pub(super) added: u64,
}

/// A denied budget and a physical failure after admission have distinct
/// owners. Keep the allocator error until projecting the engine refusal.
#[derive(Debug, thiserror::Error)]
enum LaneAdmission {
    #[error("lane storage reached {} at {}", .0.as_str(), .1)]
    Limit(ModelCheckLimit, u64),
    #[error("could not reserve {requested} bytes for lane sets: {source}")]
    Allocation {
        requested: usize,
        source: std::collections::TryReserveError,
    },
}

/// The bytes one lane owns in a set and in the set's coalescing key: the lane,
/// its identity, the buffers of its values and its capture bytes, which the
/// key copies. The live encoding is also charged as a serialized-size proxy
/// for the values' heap payloads (including identity bytes and option payloads);
/// this estimate excludes allocator bookkeeping and shared type metadata.
fn lane_bytes(lane: &Lane) -> u64 {
    let sequence = |len: usize, element: usize| widen(len).saturating_mul(widen(element));
    [
        widen(size_of::<Lane>()),
        widen(size_of::<LaneId>()),
        sequence(lane.values.len(), size_of::<Value>()),
        sequence(lane.key.live.len(), 1),
        sequence(lane.key.live.len() + lane.key.dead.len(), 1),
        sequence(lane.key.live.len().max(lane.key.dead.len()), 1),
    ]
    .into_iter()
    .fold(0, u64::saturating_add)
}

impl LaneStore {
    /// The bytes the interned sets own (FR-255 "Retained bytes").
    pub(super) fn bytes(&self) -> u64 {
        self.bytes
    }

    /// The handle of `lanes`, a set: sorted and deduplicated here. `Err`
    /// carries `limit` when the run would hold more than `limit` distinct
    /// sets (`max_automaton_states`, FR-126).
    pub(super) fn intern(&mut self, mut lanes: Vec<Lane>, limit: u64) -> Result<Interned, u64> {
        lanes.sort_by_key(Lane::id);
        lanes.dedup_by(|left, right| left.id() == right.id());
        let key: Vec<LaneId> = lanes.iter().map(Lane::id).collect();
        if let Some(index) = self.ids.get(&key) {
            return Ok(Interned {
                handle: StateId::interned(*index),
                added: 0,
            });
        }
        if widen(self.sets.len()) >= limit {
            return Err(limit);
        }
        let index = self.sets.len();
        let added = lanes
            .iter()
            .map(lane_bytes)
            .fold(widen(size_of::<Vec<Lane>>()), u64::saturating_add);
        self.bytes = self.bytes.saturating_add(added);
        self.sets.push(lanes);
        self.ids.insert(key, index);
        Ok(Interned {
            handle: StateId::interned(index),
            added,
        })
    }

    /// Under a ceiling compare the original lane identities directly. Keep
    /// no second index or sorting buffer, and fund both vector allocations
    /// during growth before retaining a set.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    fn bounded(
        &mut self,
        mut lanes: Vec<Lane>,
        limit: u64,
        ceiling: u64,
    ) -> Result<Interned, LaneAdmission> {
        for i in 1..lanes.len() {
            let at =
                lanes[..i].partition_point(|lane| lane.borrowed_id() <= lanes[i].borrowed_id());
            lanes[at..=i].rotate_right(1);
        }
        lanes.dedup_by(|a, b| a.borrowed_id() == b.borrowed_id());
        if let Some(index) = self.sets.iter().position(|known| {
            known
                .iter()
                .map(Lane::borrowed_id)
                .eq(lanes.iter().map(Lane::borrowed_id))
        }) {
            return Ok(Interned {
                handle: StateId::interned(index),
                added: 0,
            });
        }
        let index = self.sets.len();
        if widen(index) >= limit {
            return Err(LaneAdmission::Limit(
                ModelCheckLimit::MaxAutomatonStates,
                limit,
            ));
        }
        let stop = || LaneAdmission::Limit(ModelCheckLimit::SpillMemoryBytes, ceiling);
        let payload = lanes
            .iter()
            .try_fold(lanes.capacity() * size_of::<Lane>(), |used, lane| {
                used.checked_add(lane.values.capacity() * size_of::<Value>())?
                    .checked_add(lane.key.live.capacity())?
                    .checked_add(lane.key.dead.capacity())?
                    .checked_add(lane.key.live.len())
            })
            .ok_or_else(stop)?;
        let bytes = self.bytes().checked_add(widen(payload)).ok_or_else(stop)?;
        let current = self.sets.capacity() * size_of::<Vec<Lane>>();
        let growth = if index == self.sets.capacity() {
            index
                .checked_add(1)
                .and_then(|n| n.checked_mul(size_of::<Vec<Lane>>()))
                .ok_or_else(stop)?
        } else {
            0
        };
        let workspace = [
            product::WORKSPACE,
            widen(size_of::<Self>()),
            widen(current),
            widen(growth),
        ]
        .into_iter()
        .try_fold(bytes, u64::checked_add)
        .ok_or_else(stop)?;
        if !Resident::new(Some(ceiling)).fits(workspace) {
            return Err(stop());
        }
        let added = lanes
            .iter()
            .map(lane_bytes)
            .fold(widen(size_of::<Vec<Lane>>()), u64::saturating_add);
        self.sets
            .try_reserve_exact(1)
            .map_err(|source| LaneAdmission::Allocation {
                requested: growth,
                source,
            })?;
        self.sets.push(lanes);
        self.bytes = bytes;
        Ok(Interned {
            handle: StateId::interned(index),
            added,
        })
    }

    /// The lanes `handle` names.
    pub(super) fn lanes(&self, handle: StateId) -> Option<&[Lane]> {
        self.sets.get(handle.index()).map(Vec::as_slice)
    }
}

/// FR-338 "Capture vectors and bound instances": whether a capture of type
/// `declared` is keyable, so a clause that reads it is decided: a step
/// identity (FSpec FR-828) or an `Option` of one, a Boolean, a bounded
/// integer, an enumeration or a reference into a finite population. Every
/// other type has no finite value set the engine can enumerate (`Integer`,
/// `Text`, collections, maps, composites it cannot bound), so a clause that
/// reads one is refused (`ModelCheckRefusal::CaptureRead`).
pub(super) fn keyable(declared: &ValueType) -> bool {
    match declared {
        ValueType::Boolean | ValueType::Int(_) | ValueType::Enum(_) | ValueType::Reference(_) => {
            true
        }
        ValueType::Option(inner) => keyable(inner),
        ValueType::Composite(key) => key.segments().any(|segment| {
            matches!(segment, RankedSegment::Leaf { text, .. } if text == "step_identity_type")
        }),
        _ => false,
    }
}

impl<S> Run<'_, '_, S>
where
    S: SubjectSystem + RetainedTransitionSystem + Sync,
    S::State: Send,
    S::TransitionId: Send,
{
    /// The handle of the empty set of lanes: the monitor component of an
    /// initial state, before any activation.
    pub(super) fn no_lanes(&mut self) -> Step<StateId> {
        self.intern_lanes(Vec::new())
    }

    fn intern_lanes(&mut self, lanes: Vec<Lane>) -> Step<StateId> {
        let limit = self.lane_limit;
        let interned = match self.spill_memory_ceiling_bytes {
            Some(ceiling) => self
                .lanes
                .bounded(lanes, limit, ceiling)
                .map_err(|failure| match failure {
                    LaneAdmission::Limit(kind, value) => Halt::from(Self::stopped(kind, value)),
                    LaneAdmission::Allocation { requested, .. } => {
                        Halt::from(EncodingRefusal::Allocation { requested })
                    }
                })?,
            None => self.lanes.intern(lanes, limit).map_err(|limit| {
                Halt::from(Self::stopped(ModelCheckLimit::MaxAutomatonStates, limit))
            })?,
        };
        // The interned sets stay resident for the whole run: their bytes
        // count against the retained-bytes allowance and the spill ceiling
        // (design note section 6), under the existing limits and causes.
        self.charge_retained(interned.added)?;
        Ok(interned.handle)
    }

    /// Whether any lane of `handle` owes an interval eventuality that only a
    /// counted step can close.
    pub(super) fn lanes_owe(&self, handle: StateId) -> Step<bool> {
        let lanes = self
            .lanes
            .lanes(handle)
            .ok_or_else(|| fault("a-lane-handle-names-a-lane-set"))?;
        for lane in lanes.iter().filter(|lane| !lane.armed) {
            let members = self
                .monitor
                .members(lane.state)
                .ok_or_else(|| fault("a-lane-has-a-monitor-state"))?;
            if members
                .iter()
                .any(|member| self.monitor.automaton().owes_eventuality(*member))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether the bounded profile's closed-boundary rule rejects some lane
    /// of `handle` at a terminal node (TP-2).
    pub(super) fn lanes_reject_at_close(&mut self, handle: StateId) -> Step<bool> {
        let states: Vec<StateId> = self
            .lanes
            .lanes(handle)
            .ok_or_else(|| fault("a-lane-handle-names-a-lane-set"))?
            .iter()
            .filter(|lane| !lane.armed)
            .map(|lane| lane.state)
            .collect();
        for state in states {
            if false_extension_rejects(&mut self.monitor, state).map_err(Self::automaton)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The lane monitor of instance `instance` after reading `node`'s
    /// position from the lane set `from`, and what the read found. The
    /// counterpart of `read` for a clause keyed by lanes.
    #[implements("FR-337-AC-12")]
    pub(super) fn read_lanes(
        &mut self,
        node: &Node<S::State, S::TransitionId>,
        instance: usize,
        from: StateId,
        counted: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Step<(StateId, Option<CounterexampleKind>, Option<bool>, bool)> {
        let Item::Clause {
            bindings,
            letters,
            atoms,
            when,
            activation,
            live,
            uncounted,
            last_read,
            each_activated,
            ..
        } = self.item
        else {
            return Err(fault("only-a-clause-reads-letters").into());
        };
        let binding = bindings
            .get(instance)
            .ok_or_else(|| fault("instance-has-a-binding"))?;
        let mut base = live.map_or_else(Letter::default, |live| Letter::default().with(live));
        if let Some(uncounted) = uncounted.filter(|_| !counted) {
            base = base.with(uncounted);
        }
        let reads_steps = letters.step_reads().reads_any();
        // FSpec FR-828: the instance a step belongs to scopes an obligation's
        // reads, over a protocol that activates `on each` only.
        let scoped = *each_activated && reads_steps;
        // An `on origin` clause's interval is anchored at position 0, so its
        // atoms are read up to `last_read`, an absolute counted distance. A
        // scoped one reads as a guarded `on each` clause at each `activate`
        // step (FR-338 `"each-activate"`): its lanes' intervals are measured
        // from the lane's own activation, so no absolute bound applies.
        let reads_position = scoped && matches!(activation, Activation::Origin)
            || last_read.is_none_or(|last| widen(node.distance) <= last);
        let read: &[FormulaNodeId] = if reads_position { atoms } else { &[] };
        let position = if reads_steps
            || matches!(
                self.item,
                Item::Clause {
                    counting: Counting::ByKind,
                    ..
                }
            ) {
            match &node.parent {
                Some((_, ParentStep::Stored(transition))) => {
                    self.system.step_position(Some(transition))
                }
                Some((_, ParentStep::Stutter)) | None => self.system.step_position(None),
                Some((_, ParentStep::Reconstruct { .. })) => None,
            }
        } else {
            None
        };
        let previous: Vec<Lane> = self
            .lanes
            .lanes(from)
            .ok_or_else(|| fault("a-lane-handle-names-a-lane-set"))?
            .iter()
            .map(|lane| lane.copy(ctx))
            .collect::<Result<_, Stop>>()
            .map_err(|stop| Self::kernel_stop(stop, ctx))?;
        let state = node
            .state
            .as_ref()
            .expect("new nodes retain their state while read");

        // UE-1: a guarded activation's condition is read before the atoms.
        // The step the guard reads is the step into this position.
        if reads_steps {
            letters.at_step(position.clone());
        }
        if reads_position {
            self.poll(ctx)?;
            letters
                .begin_position(&self.system.atom_state(state), ctx)
                .map_err(|stop| Self::lane_stop(stop, ctx))?;
        }
        let mut guard = None;
        if let Some(when) = (*when).filter(|_| reads_position) {
            self.poll(ctx)?;
            let reading = letters
                .activation(binding, &self.system.atom_state(state), ctx)
                .map_err(|stop| Self::lane_stop(stop, ctx))?;
            match reading {
                AtomReading::True => guard = Some(when),
                AtomReading::False => {}
                AtomReading::Undefined(cause) => {
                    let site = self.site(node, None, UndefinedLocus::Activation, None, ctx)?;
                    let kind = CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                        site,
                        cause,
                    });
                    return Ok((from, Some(kind), None, false));
                }
            }
        }
        let activates = (*when).is_none_or(|_| guard.is_some());

        // The lanes that read this position, then the lane this position
        // activates, if any.
        let mut next: Vec<Lane> = Vec::with_capacity(previous.len() + 1);
        let mut finding = None;
        let mut armed: Vec<Lane> = Vec::new();
        for lane in previous {
            if lane.armed {
                armed.push(lane);
                continue;
            }
            let (stepped, found) = self.step_lane(
                node,
                (binding, lane),
                base,
                read,
                position.as_ref(),
                scoped,
                ctx,
            )?;
            if let Some(found) = found {
                return Ok((from, Some(found), None, false));
            }
            next.push(stepped);
        }
        // A new lane fixes its captures at the step into this position, not
        // at the masked step a lane bound elsewhere just read.
        if reads_steps {
            letters.at_step(position.clone());
        }
        let mut forks: Vec<Lane> = Vec::new();
        let owner = position.as_ref().and_then(StepPosition::instance);
        // Where this position activates a new lane (FR-338): an `on origin`
        // clause at position 0 only, an `on each` clause at every position its
        // guard admits (an unguarded one at every position).
        let activating = match activation {
            Activation::Origin => node.depth == 0,
            Activation::Each { .. } => activates && reads_position,
        };
        if activating
            && (!scoped || owner.is_some() && matches!(activation, Activation::Each { .. }))
        {
            // Over a model subject or a protocol with one instance, or an
            // `on each` activation at a step of a live instance: one lane,
            // bound to that instance.
            let (values, key) = self.fix_captures(node, binding, state, ctx)?;
            let values = match values {
                Ok(values) => values,
                Err(undefined) => return Ok((from, Some(undefined), None, false)),
            };
            forks.push(Lane {
                state: self.start_state()?,
                values,
                key,
                bound: (matches!(
                    self.item,
                    Item::Clause {
                        counting: Counting::ByKind,
                        ..
                    }
                ))
                .then_some(owner.unwrap_or(0))
                .map(|instance| LaneBound {
                    instance,
                    removed: false,
                }),
                armed: false,
            });
        } else if activating {
            // FSpec FR-828 "Instance scope of an obligation", over a protocol
            // that activates `on each`: an activation at a position that
            // belongs to no instance (position 0 for `on origin`, a memory
            // step or the terminal stutter) is bound to each instance the
            // behaviour starts, one per `activate` step (FSL FR-338
            // `"each-activate"`), its captures fixed here, at the original
            // position (FR-093). It waits as an armed lane. A memory-step
            // or stutter activation binds only to instances started later;
            // it does not retroactively bind to an already running instance.
            let (values, key) = self.fix_captures(node, binding, state, ctx)?;
            let values = match values {
                Ok(values) => values,
                Err(undefined) => return Ok((from, Some(undefined), None, false)),
            };
            armed.push(Lane {
                state: self.start_state()?,
                values,
                key,
                bound: None,
                armed: true,
            });
        }
        if scoped {
            if let Some(started) = position.as_ref().filter(|position| position.starts()) {
                for origin in armed.iter().filter(|lane| lane.armed) {
                    let values = copy_values(&origin.values, ctx)
                        .map_err(|stop| Self::kernel_stop(stop, ctx))?;
                    forks.push(Lane {
                        state: self.start_state()?,
                        values,
                        key: origin.key.clone(),
                        bound: started.instance().map(|instance| LaneBound {
                            instance,
                            removed: false,
                        }),
                        armed: false,
                    });
                }
            }
        }
        let activation_letter = (*when).map_or(base, |when| base.with(when));
        for lane in forks {
            let (stepped, found) = self.step_lane(
                node,
                (binding, lane),
                activation_letter,
                read,
                position.as_ref(),
                scoped,
                ctx,
            )?;
            if let Some(found) = found {
                return Ok((from, Some(found), None, false));
            }
            next.push(stepped);
        }
        next.extend(armed);
        let mut rejected = false;
        for lane in next.iter().filter(|lane| !lane.armed) {
            rejected |= self.rejects(lane.state)?;
        }
        let after = self.intern_lanes(next)?;
        finding = finding.or(rejected.then_some(CounterexampleKind::Formula));
        Ok((after, finding, None, activates))
    }

    /// The monitor's initial state, which every lane starts from.
    fn start_state(&mut self) -> Step<StateId> {
        self.monitor.initial().map_err(Self::automaton)
    }

    /// The values the clause's captures fix at `node`'s position
    /// (FR-337 "Capture observation") and their identity bytes: `Err` holds
    /// the undefined-evaluation finding of an undefined capture.
    #[allow(clippy::type_complexity)]
    fn fix_captures(
        &mut self,
        node: &Node<S::State, S::TransitionId>,
        binding: &ModelInstance,
        state: &S::State,
        ctx: &mut EvalContext<'_>,
    ) -> Step<(Result<Vec<Value>, CounterexampleKind>, CaptureKey)> {
        let Item::Clause {
            letters,
            capture_reads,
            ..
        } = self.item
        else {
            return Err(fault("only-a-clause-reads-letters").into());
        };
        self.poll(ctx)?;
        let (reading, values) = letters
            .capture_values(binding, &self.system.atom_state(state), ctx)
            .map_err(|stop| Self::lane_stop(stop, ctx))?;
        if let CaptureReading::Undefined { capture, cause } = reading {
            let site = self.site(node, None, UndefinedLocus::Capture(capture), None, ctx)?;
            let kind = CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation { site, cause });
            return Ok((Err(kind), CaptureKey::default()));
        }
        // Only the captures some `holds` reads are part of the vector's
        // identity (FR-338): an unread capture never enters a key.
        let mut key = CaptureKey::default();
        for index in capture_reads {
            let value = values
                .get(*index)
                .ok_or_else(|| fault("a-read-capture-is-fixed"))?;
            let live = letters
                .capture_key(value)
                .map_err(|stop| Self::lane_stop(stop, ctx))?;
            let dead = letters
                .capture_dead_key(*index, value)
                .map_err(|stop| Self::lane_stop(stop, ctx))?;
            key.live.extend_from_slice(&widen(live.len()).to_le_bytes());
            key.live.extend_from_slice(&live);
            key.dead.extend_from_slice(&widen(dead.len()).to_le_bytes());
            key.dead.extend_from_slice(&dead);
        }
        Ok((Ok(values), key))
    }

    /// `lane` after reading `node`'s position, and the finding of an
    /// undefined atom. The lane reads every step identity as `none` unless
    /// it is bound to the live instance the step belongs to.
    #[allow(
        clippy::too_many_arguments,
        reason = "each argument is one lane input retained by the extracted engine"
    )]
    fn step_lane(
        &mut self,
        node: &Node<S::State, S::TransitionId>,
        (binding, lane): (&ModelInstance, Lane),
        base: Letter,
        read: &[FormulaNodeId],
        position: Option<&StepPosition>,
        scoped: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Step<(Lane, Option<CounterexampleKind>)> {
        let Item::Clause { letters, .. } = self.item else {
            return Err(fault("only-a-clause-reads-letters").into());
        };
        let state = node
            .state
            .as_ref()
            .expect("new nodes retain their state while read");
        if let Some(position) = position {
            // FSpec FR-828 "Instance scope of an obligation": a read is
            // `none` at every position whose step belongs to another
            // protocol instance, and at every position after the step that
            // removes the bound one, at all times.
            if scoped && lane.bound.is_none() {
                return Err(fault("a-scoped-lane-is-bound-to-an-instance").into());
            }
            let own = !scoped
                || lane.bound.is_some_and(|bound| {
                    !bound.removed && position.instance() == Some(bound.instance)
                });
            letters.at_step(Some(if own {
                position.clone()
            } else {
                position.masked()
            }));
        }
        let mut letter = base;
        for (index, formula_atom) in read.iter().enumerate() {
            let atom = Atom::new(index).map_err(|_| fault("clause-atom-in-range"))?;
            self.poll(ctx)?;
            let reading = letters
                .atom_under(
                    EvaluatorFormulaNodeId::from_arena_index(formula_atom.index()),
                    binding,
                    &self.system.atom_state(state),
                    &lane.values,
                    ctx,
                )
                .map_err(|stop| Self::lane_stop(stop, ctx))?;
            match reading {
                AtomReading::True => letter = letter.with(atom),
                AtomReading::False => {}
                AtomReading::Undefined(cause) => {
                    let site = self.site(
                        node,
                        None,
                        UndefinedLocus::Atom(*formula_atom),
                        None,
                        ctx,
                    )?;
                    let kind = CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                        site,
                        cause,
                    });
                    return Ok((lane, Some(kind)));
                }
            }
        }
        let stepped = self
            .monitor
            .step(lane.state, letter)
            .map_err(Self::automaton)?;
        let mut bound = lane.bound;
        if let (Some(held), Some(position)) = (&mut bound, position) {
            if position.removes() && position.instance() == Some(held.instance) {
                held.removed = true;
            }
        }
        Ok((
            Lane {
                state: stepped,
                values: lane.values,
                key: lane.key,
                bound,
                armed: false,
            },
            None,
        ))
    }

    /// The halt of an evaluation stop in a lane's read.
    fn lane_stop(stop: AtomStop, ctx: &EvalContext<'_>) -> Halt {
        match atom_refusal(stop, ctx) {
            Ok(refusal) => Halt::Refusal(refusal),
            Err(record) => Self::stopped_by(record).into(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn lane(state: usize, live: &[u8], dead: &[u8], bound: Option<LaneBound>) -> Lane {
        Lane {
            state: StateId::interned(state),
            values: Vec::new(),
            key: CaptureKey {
                live: live.to_vec(),
                dead: dead.to_vec(),
            },
            bound,
            armed: false,
        }
    }

    fn running(instance: u64) -> Option<LaneBound> {
        Some(LaneBound {
            instance,
            removed: false,
        })
    }

    fn removed(instance: u64) -> Option<LaneBound> {
        Some(LaneBound {
            instance,
            removed: true,
        })
    }

    #[trace("FR-255-AC-12")]
    #[test]
    fn lane_limit_errors_keep_the_stable_name_and_original_bound() {
        let mut store = LaneStore::default();
        store
            .bounded(vec![lane(0, b"", b"", None)], 1, u64::MAX)
            .expect("first set fits");
        let retained = store.bytes();
        for (limit, ceiling, kind, name, setting, bound) in [
            (
                1,
                u64::MAX,
                ModelCheckLimit::MaxAutomatonStates,
                "max_automaton_states",
                "model_check.max_automaton_states",
                1,
            ),
            (
                2,
                37,
                ModelCheckLimit::SpillMemoryBytes,
                "spill_memory_bytes",
                "model_check.spill_memory_ceiling_bytes",
                37,
            ),
        ] {
            let Err(error) = store.bounded(vec![lane(1, b"", b"", None)], limit, ceiling) else {
                panic!("expected denial of the second set");
            };
            assert_eq!(store.bytes(), retained);
            assert_eq!(
                error.to_string(),
                format!("lane storage reached {name} at {bound}")
            );
            assert!(std::error::Error::source(&error).is_none());
            let LaneAdmission::Limit(actual, value) = error else {
                panic!("expected a typed lane limit");
            };
            assert_eq!((actual, value), (kind, bound));
            assert_eq!((actual.as_str(), actual.setting()), (name, setting));
        }
        let full = LaneAdmission::Limit(ModelCheckLimit::SpillMemoryBytes, u64::MAX);
        assert_eq!(
            full.to_string(),
            "lane storage reached spill_memory_bytes at 18446744073709551615"
        );
    }

    /// FR-338 "Capture vectors and bound instances": two lane sets that
    /// differ only in the values their captures fixed are distinct states;
    /// equal sets are one state, whatever the order the lanes were met in.
    #[trace("FR-338-AC-27")]
    #[test]
    fn lane_sets_differing_only_in_captured_values_have_distinct_keys() {
        let mut store = LaneStore::default();
        let one = store
            .intern(vec![lane(3, b"one", b"", None)], u64::MAX)
            .expect("interned")
            .handle;
        let other = store
            .intern(vec![lane(3, b"other", b"", None)], u64::MAX)
            .expect("interned")
            .handle;
        let again = store
            .intern(vec![lane(3, b"one", b"", None)], u64::MAX)
            .expect("interned")
            .handle;
        assert_ne!(one.index(), other.index());
        assert_eq!(one.index(), again.index());
        let ab = || vec![lane(1, b"a", b"", None), lane(2, b"b", b"", None)];
        let ba = || vec![lane(2, b"b", b"", None), lane(1, b"a", b"", None)];
        assert_eq!(
            store
                .intern(ab(), u64::MAX)
                .expect("ab")
                .handle
                .index(),
            store
                .intern(ba(), u64::MAX)
                .expect("ba")
                .handle
                .index()
        );
    }

    /// FR-338-AC-27 (engine half): a lane whose bound instance was removed
    /// keys by its dead capture bytes, so the lanes of two lifetimes that
    /// differ only in the identities they captured coalesce, while a running
    /// lane keeps them apart and a lane bound elsewhere stays distinct.
    #[trace("FR-338-AC-27")]
    #[test]
    fn lanes_of_two_lifetimes_coalesce_after_the_instance_is_removed() {
        let mut store = LaneStore::default();
        let mut intern = |lanes: Vec<Lane>| {
            store
                .intern(lanes, u64::MAX)
                .expect("interned")
                .handle
                .index()
        };
        let first = intern(vec![lane(3, b"message-1", b"some", removed(0))]);
        let second = intern(vec![lane(3, b"message-2", b"some", removed(0))]);
        assert_eq!(first, second);
        let live_one = intern(vec![lane(3, b"message-1", b"some", running(0))]);
        let live_two = intern(vec![lane(3, b"message-2", b"some", running(0))]);
        assert_ne!(live_one, live_two);
        let gone = intern(vec![lane(3, b"message-1", b"none", removed(0))]);
        assert_ne!(first, gone);
    }

    /// Design note section 6: a set the store newly interns adds the bytes of
    /// its lanes, a capture's identity bytes included; a set it already holds
    /// adds none.
    #[test]
    fn a_newly_interned_set_adds_its_lane_bytes_once() {
        let mut store = LaneStore::default();
        let small = store
            .intern(vec![lane(1, b"a", b"", None)], u64::MAX)
            .expect("interned");
        let large = store
            .intern(vec![lane(2, &[7; 512], b"", None)], u64::MAX)
            .expect("interned");
        let again = store
            .intern(vec![lane(1, b"a", b"", None)], u64::MAX)
            .expect("interned");
        assert!(small.added > 0);
        assert!(large.added >= small.added + 2 * 511);
        assert_eq!(again.added, 0);
        assert_eq!(store.bytes(), small.added + large.added);
    }
}
