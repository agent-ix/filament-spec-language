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
#[derive(Clone)]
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
    fn id(&self) -> LaneId {
        let key = match self.bound {
            Some(bound) if bound.removed => self.key.dead.clone(),
            _ => self.key.live.clone(),
        };
        (self.state.index(), key, self.bound, self.armed)
    }
}

/// The interned sets of lanes a run has met.
#[derive(Default)]
pub(super) struct LaneStore {
    sets: Vec<Vec<Lane>>,
    ids: HashMap<Vec<LaneId>, usize>,
}

impl LaneStore {
    /// The handle of `lanes`, a set: sorted and deduplicated here. `Err`
    /// carries `limit` when the run would hold more than `limit` distinct
    /// sets (`max_automaton_states`, FR-126).
    pub(super) fn intern(&mut self, mut lanes: Vec<Lane>, limit: u64) -> Result<StateId, u64> {
        lanes.sort_by_key(Lane::id);
        lanes.dedup_by(|left, right| left.id() == right.id());
        let key: Vec<LaneId> = lanes.iter().map(Lane::id).collect();
        if let Some(index) = self.ids.get(&key) {
            return Ok(StateId::interned(*index));
        }
        if widen(self.sets.len()) >= limit {
            return Err(limit);
        }
        let index = self.sets.len();
        self.sets.push(lanes);
        self.ids.insert(key, index);
        Ok(StateId::interned(index))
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
        self.lanes
            .intern(lanes, limit)
            .map_err(|limit| Self::stopped(ModelCheckLimit::MaxAutomatonStates, limit).into())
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
    #[implements("FR-337-AC-12", "FR-338-AC-27")]
    pub(super) fn read_lanes(
        &mut self,
        node: &Node<S::State, S::TransitionId>,
        instance: usize,
        from: StateId,
        counted: bool,
    ) -> Step<(StateId, Option<CounterexampleKind>, Option<bool>, bool)> {
        let Item::Clause {
            bindings,
            letters,
            atoms,
            when,
            captured,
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
        let reads_position = last_read.is_none_or(|last| widen(node.distance) <= last);
        let read: &[FormulaNodeId] = if reads_position { atoms } else { &[] };
        let reads_steps = letters.step_reads().reads_any();
        let position = if reads_steps {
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
        // FSpec FR-828: the instance a step belongs to scopes an obligation's
        // reads, over a protocol that activates `on each` only.
        let scoped = *each_activated && reads_steps;
        let previous: Vec<Lane> = self
            .lanes
            .lanes(from)
            .ok_or_else(|| fault("a-lane-handle-names-a-lane-set"))?
            .to_vec();
        let state = node
            .state
            .as_ref()
            .expect("new nodes retain their state while read");

        // UE-1: a guarded activation's condition is read before the atoms.
        // The step the guard reads is the step into this position.
        if reads_steps {
            letters.at_step(position.clone());
        }
        let mut guard = None;
        if let Some(when) = (*when).filter(|_| reads_position) {
            self.poll()?;
            let mut meter = Meter::new(self.meter);
            let reading = letters
                .activation(binding, &self.system.atom_state(state), &mut meter)
                .map_err(|stop| self.lane_stop(stop))?;
            match reading {
                AtomReading::True => guard = Some(when),
                AtomReading::False => {}
                AtomReading::Undefined(cause) => {
                    let site = self.site(node, None, UndefinedLocus::Activation, None)?;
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
        for lane in &previous {
            if lane.armed {
                armed.push(lane.clone());
                continue;
            }
            let (stepped, found) =
                self.step_lane(node, binding, lane, base, read, position.as_ref(), scoped)?;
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
        match captured {
            // `"each-activate"` (FR-338): one lane per `activate` step, its
            // captures fixed at position 0 (FR-093).
            CaptureSite::Origin if scoped => {
                if node.depth == 0 {
                    let (values, key) = self.fix_captures(node, binding, state)?;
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
                if let Some(started) = position.as_ref().filter(|position| position.starts()) {
                    for origin in &armed {
                        forks.push(Lane {
                            state: self.start_state()?,
                            values: origin.values.clone(),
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
            CaptureSite::Origin | CaptureSite::Activations | CaptureSite::Never => {
                let forks_here = match captured {
                    CaptureSite::Origin => node.depth == 0,
                    CaptureSite::Activations | CaptureSite::Never => activates && reads_position,
                };
                // An activation at a position that starts no instance of an
                // `on each` protocol binds to none (FSpec FR-828): no lane.
                let owner = position.as_ref().and_then(StepPosition::instance);
                if forks_here && (!scoped || owner.is_some()) {
                    let (values, key) = self.fix_captures(node, binding, state)?;
                    let values = match values {
                        Ok(values) => values,
                        Err(undefined) => return Ok((from, Some(undefined), None, false)),
                    };
                    forks.push(Lane {
                        state: self.start_state()?,
                        values,
                        key,
                        bound: scoped
                            .then(|| {
                                owner.map(|instance| LaneBound {
                                    instance,
                                    removed: false,
                                })
                            })
                            .flatten(),
                        armed: false,
                    });
                }
            }
        }
        let activation_letter = guard.map_or(base, |when| base.with(when));
        for lane in forks {
            let (stepped, found) = self.step_lane(
                node,
                binding,
                &lane,
                activation_letter,
                read,
                position.as_ref(),
                scoped,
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
    ) -> Step<(Result<Vec<Value>, CounterexampleKind>, CaptureKey)> {
        let Item::Clause {
            letters,
            capture_reads,
            ..
        } = self.item
        else {
            return Err(fault("only-a-clause-reads-letters").into());
        };
        self.poll()?;
        let mut meter = Meter::new(self.meter);
        let (reading, values) = letters
            .capture_values(binding, &self.system.atom_state(state), &mut meter)
            .map_err(|stop| self.lane_stop(stop))?;
        if let CaptureReading::Undefined { capture, cause } = reading {
            let site = self.site(node, None, UndefinedLocus::Capture(capture), None)?;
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
                .map_err(|stop| self.lane_stop(stop))?;
            let dead = letters
                .capture_dead_key(value)
                .map_err(|stop| self.lane_stop(stop))?;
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
    fn step_lane(
        &mut self,
        node: &Node<S::State, S::TransitionId>,
        binding: &ModelInstance,
        lane: &Lane,
        base: Letter,
        read: &[FormulaNodeId],
        position: Option<&StepPosition>,
        scoped: bool,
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
            let own = !scoped
                || lane.bound.is_none_or(|bound| {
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
            self.poll()?;
            let mut meter = Meter::new(self.meter);
            let reading = letters
                .atom_under(
                    EvaluatorFormulaNodeId::from_arena_index(formula_atom.index()),
                    binding,
                    &self.system.atom_state(state),
                    &lane.values,
                    &mut meter,
                )
                .map_err(|stop| self.lane_stop(stop))?;
            match reading {
                AtomReading::True => letter = letter.with(atom),
                AtomReading::False => {}
                AtomReading::Undefined(cause) => {
                    let site = self.site(node, None, UndefinedLocus::Atom(*formula_atom), None)?;
                    let kind = CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                        site,
                        cause,
                    });
                    return Ok((lane.clone(), Some(kind)));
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
                values: lane.values.clone(),
                key: lane.key.clone(),
                bound,
                armed: false,
            },
            None,
        ))
    }

    /// The halt of an evaluation stop in a lane's read.
    fn lane_stop(&self, stop: AtomStop) -> Halt {
        match atom_refusal(stop) {
            Ok(refusal) => Halt::Refusal(refusal),
            Err(incomplete) => Self::stopped(
                ModelCheckLimit::EvaluationMeter {
                    counter: incomplete.limit_kind,
                },
                incomplete.limit,
            )
            .into(),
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

    /// FR-338 "Capture vectors and bound instances": two lane sets that
    /// differ only in the values their captures fixed are distinct states;
    /// equal sets are one state, whatever the order the lanes were met in.
    #[trace("FR-338-AC-27")]
    #[test]
    fn lane_sets_differing_only_in_captured_values_have_distinct_keys() {
        let mut store = LaneStore::default();
        let one = store
            .intern(vec![lane(3, b"one", b"", None)], u64::MAX)
            .expect("interned");
        let other = store
            .intern(vec![lane(3, b"other", b"", None)], u64::MAX)
            .expect("interned");
        let again = store
            .intern(vec![lane(3, b"one", b"", None)], u64::MAX)
            .expect("interned");
        assert_ne!(one.index(), other.index());
        assert_eq!(one.index(), again.index());
        let ab = [lane(1, b"a", b"", None), lane(2, b"b", b"", None)];
        let ba = [lane(2, b"b", b"", None), lane(1, b"a", b"", None)];
        assert_eq!(
            store.intern(ab.to_vec(), u64::MAX).expect("ab").index(),
            store.intern(ba.to_vec(), u64::MAX).expect("ba").index()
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
        let mut intern =
            |lanes: Vec<Lane>| store.intern(lanes, u64::MAX).expect("interned").index();
        let first = intern(vec![lane(3, b"message-1", b"some", removed(0))]);
        let second = intern(vec![lane(3, b"message-2", b"some", removed(0))]);
        assert_eq!(first, second);
        let live_one = intern(vec![lane(3, b"message-1", b"some", running(0))]);
        let live_two = intern(vec![lane(3, b"message-2", b"some", running(0))]);
        assert_ne!(live_one, live_two);
        let gone = intern(vec![lane(3, b"message-1", b"none", removed(0))]);
        assert_ne!(first, gone);
    }
}
