// SPDX-License-Identifier: AGPL-3.0-or-later
//! Re-derive capture-bearing closure states from the checker's own clause.

use super::*;
use filament_checked::model::temporal::Activation;
use filament_exact::{RankedNode, RankedSegment, Value, ValueType};
use fsl_eval::automaton::{CaptureBound, CaptureVector, CapturedLane};
use fsl_semantics::model::object_environment::StepPosition;

pub(super) fn keyable(ty: &ValueType) -> bool {
    match ty {
        ValueType::Boolean | ValueType::Int(_) | ValueType::Enum(_) | ValueType::Reference(_) => true,
        ValueType::Option(inner) => keyable(inner),
        ValueType::Composite(key) => key.segments().any(|segment| {
            matches!(segment, RankedSegment::Leaf { text, .. } if text == "step_identity_type")
        }),
        _ => false,
    }
}

struct Lane {
    monitor: StateId,
    values: Vec<Value>,
    bound: Option<CaptureBound>,
    armed: bool,
}

impl Lane {
    /// A copy of this lane, each captured value admitted against the route.
    fn copy(
        &self,
        route: &(impl crate::certificate::exact_ops::Route + ?Sized),
    ) -> Result<Self, filament_exact::Stop> {
        let mut values = Vec::new();
        growth(&mut values, self.values.len(), route)?;
        for value in &self.values {
            values.push(value.checked_copy(route.bounds(), route.storage())?);
        }
        Ok(Self {
            monitor: self.monitor,
            values,
            bound: self.bound,
            armed: self.armed,
        })
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum CaptureCounting {
    Counted,
    Uncounted,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum CaptureActivation {
    Activated,
    NotActivated,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum CaptureScope {
    Scoped,
    Unscoped,
}

struct CaptureStepInput<'a, State> {
    state: &'a State,
    position: Option<&'a StepPosition>,
    counting: CaptureCounting,
    initial: bool,
}

struct CaptureLaneInput<'a, State> {
    state: &'a State,
    position: Option<&'a StepPosition>,
    counting: CaptureCounting,
    activation: CaptureActivation,
    scope: CaptureScope,
}

struct Pending<S: SubjectSystem> {
    state: S::State,
    at: ProductStateRef,
    lanes: Vec<Lane>,
}

impl<S: ClauseConstraints> Check<'_, '_, S> {
    /// Explore the independently rebuilt monitor for every activation.
    /// Capture initializers run once at its own activation; no supplied key
    /// or producer monitor state is used to evaluate a letter.
    #[implements("FR-337-AC-12", "FR-338-AC-27")]
    #[expect(
        clippy::mutable_key_type,
        reason = "ProductStateRef Eq/Ord derives from immutable StateKey and automaton bytes; StateKey's lazy OnceLock cache is excluded from Eq/Ord"
    )]
    pub(super) fn run_capture_lanes(
        &mut self,
        binding: Option<&fsl_eval::model_subject::ModelInstance>,
        keys: &SafetyStates,
        initial: &[Initial<S>],
    ) -> Step<()> {
        let ModelCheckItem::Clause { letters, clause } = self.item else {
            return Err(fault("a-capture-monitor-has-a-clause").into());
        };
        let binding = binding.ok_or_else(|| fault("a-capture-monitor-has-a-binding"))?;
        let evaluator = clause;
        let by_kind = self.subject_kind == SubjectKind::Protocol;
        let automaton = if matches!(clause.activation(), Activation::Each { guarded: false }) {
            super::super::automaton::translate_per_activation(
                evaluator,
                by_kind,
                self.limits.max_automaton_states,
            )
        } else if by_kind {
            translate_counted(evaluator, self.limits.max_automaton_states)
        } else {
            translate(evaluator, self.limits.max_automaton_states)
        }
        .map_err(|error| self.automaton_error(error))?;
        let mut monitor = Monitor::bad_prefix(automaton, self.limits.max_automaton_states)
            .map_err(|error| self.automaton_error(error))?;
        let mut queue = VecDeque::new();
        let mut visited = IdentitySet::default();
        let mut mismatched = BTreeSet::new();
        let mut zero = ZeroEdges::<S, ProductStateRef>::new();
        for (_, _, state_key, state) in initial {
            let position = self.capture_position(None);
            let lanes = self.capture_step(
                keys,
                &mut monitor,
                binding,
                &[],
                CaptureStepInput {
                    state,
                    position: position.as_ref(),
                    counting: CaptureCounting::Counted,
                    initial: true,
                },
            )?;
            if let Some(pending) = self.reach_captures(
                keys,
                &monitor,
                *letters,
                state.clone(),
                state_key.clone(),
                lanes,
                CertificateRule::InitialMissing,
                &mut visited,
                &mut mismatched,
            )? {
                queue.push_back(pending);
            }
        }
        while let Some(pending) = queue.pop_front() {
            self.poll()?;
            let (expansion, cut) = self.expand(&pending.state, &pending.at)?;
            let owing = self.captures_owe(&monitor, &pending.lanes)?;
            if owing {
                zero.enabled.insert(
                    pending.at.clone(),
                    expansion
                        .successors
                        .iter()
                        .map(|(step, _)| step.clone())
                        .collect(),
                );
            }
            if expansion.successors.is_empty() {
                if cut.memory || cut.instances {
                    continue;
                }
                let position = self.capture_position(None);
                let lanes = self.capture_step(
                    keys,
                    &mut monitor,
                    binding,
                    &pending.lanes,
                    CaptureStepInput {
                        state: &pending.state,
                        position: position.as_ref(),
                        counting: CaptureCounting::Counted,
                        initial: false,
                    },
                )?;
                if let Some(next) = self.reach_captures(
                    keys,
                    &monitor,
                    *letters,
                    pending.state.clone(),
                    pending.at.model_state.clone(),
                    lanes,
                    CertificateRule::SuccessorMissing,
                    &mut visited,
                    &mut mismatched,
                )? {
                    queue.push_back(next);
                }
                continue;
            }
            for (transition, state_key, state) in self.ordered(expansion.successors)? {
                self.count_edge()?;
                let counted = self.system.counts_step(&transition);
                let position = self.capture_position(Some(&transition));
                let lanes = self.capture_step(
                    keys,
                    &mut monitor,
                    binding,
                    &pending.lanes,
                    CaptureStepInput {
                        state: &state,
                        position: position.as_ref(),
                        counting: if counted {
                            CaptureCounting::Counted
                        } else {
                            CaptureCounting::Uncounted
                        },
                        initial: false,
                    },
                )?;
                if owing && !counted && self.captures_owe(&monitor, &lanes)? {
                    let key = self.capture_key(keys, &monitor, *letters, &lanes)?;
                    let at = ProductStateRef {
                        model_state: state_key.clone(),
                        automaton_state: key,
                    };
                    zero.edges.push((pending.at.clone(), at, transition));
                }
                if let Some(next) = self.reach_captures(
                    keys,
                    &monitor,
                    *letters,
                    state,
                    state_key,
                    lanes,
                    CertificateRule::SuccessorMissing,
                    &mut visited,
                    &mut mismatched,
                )? {
                    queue.push_back(next);
                }
            }
        }
        if let Some(at) = self.fair_zero_states(zero)?.into_iter().min() {
            return Err(Self::reject(CertificateRule::WitnessFails, at));
        }
        // Admission validates capture facts, not reachability. A supplied
        // superset may contain other structurally admitted configurations
        // with a vector derived at a genuine activation (FR-338). It may
        // not add an unread, mistyped, stale or invented capture vector.
        let mut derived = BTreeSet::new();
        for reached in visited.iter() {
            derived.extend(vectors(&reached.automaton_state, keys.max_key_bytes())?);
        }
        for offered in self.members.iter() {
            self.poll()?;
            if keys.admit_lanes(offered.automaton_state.as_bytes()).is_ok()
                && vectors(&offered.automaton_state, keys.max_key_bytes())?
                    .iter()
                    .any(|vector| !derived.contains(vector))
            {
                mismatched.insert(offered.clone());
            }
        }
        if let Some(offered) = mismatched.into_iter().next() {
            return Err(Self::reject(CertificateRule::ShapeMismatch, offered));
        }
        Ok(())
    }

    #[implements("FR-338-AC-27")]
    fn capture_position(&self, step: Option<&S::TransitionId>) -> Option<StepPosition> {
        self.system.read_position(
            self.context,
            self.package,
            step,
            self.limits.identity.input_bytes,
        )
    }

    fn capture_bad_state(&self, keys: &SafetyStates, state: &S::State) -> Step<Halt> {
        let model = self
            .exec
            .read(|ctx| {
                self.system
                    .encoded_state_key(state, self.limits.identity, ctx)
            })
            .map_err(key_halt)?;
        let automaton = keys.key(&[]).map_err(ClosureRefusal::from)?;
        Ok(Self::reject(
            CertificateRule::BadState,
            ProductStateRef {
                model_state: StateKey::from_canonical_bytes(model.as_bytes().to_vec()),
                automaton_state: automaton,
            },
        ))
    }

    fn capture_stop(&self, stop: AtomStop) -> Halt {
        match stop {
            AtomStop::Stopped(stop) => super::record_halt(Box::new(stop)),
            AtomStop::FamilyIncomplete(cause) => family_incomplete(*cause),
            AtomStop::Encoding(error) => ClosureRefusal::Canonical(error).into(),
            AtomStop::Fault(internal) => ClosureRefusal::Fault(internal).into(),
            AtomStop::Refused(outcome) => fault(refused_invariant(&outcome)).into(),
            AtomStop::Unobservable(stop) => self.expansion_stop(stop),
        }
    }

    #[implements("FR-338-AC-27")]
    fn capture_step(
        &self,
        keys: &SafetyStates,
        monitor: &mut Monitor<PropertyAutomaton>,
        binding: &fsl_eval::model_subject::ModelInstance,
        previous: &[Lane],
        input: CaptureStepInput<'_, S::State>,
    ) -> Step<Vec<Lane>> {
        let CaptureStepInput {
            state,
            position,
            counting,
            initial,
        } = input;
        let ModelCheckItem::Clause { letters, clause } = self.item else {
            return Err(fault("a-capture-monitor-has-a-clause").into());
        };
        let reads_steps = letters.step_reads().reads_any();
        let scoped = self.scoped_captures && reads_steps;
        if reads_steps {
            letters.at_step(position.cloned());
        }
        let atom_state = self.system.atom_state(state);
        let active = if matches!(clause.activation(), Activation::Each { guarded: true }) {
            match self
                .exec
                .eval(|ctx| letters.activation(binding, &atom_state, ctx))
                .map_err(|stop| self.capture_stop(stop))?
            {
                AtomReading::True => true,
                AtomReading::False => false,
                AtomReading::Undefined(_) => return Err(self.capture_bad_state(keys, state)?),
            }
        } else {
            true
        };
        let mut next = Vec::new();
        let mut armed = Vec::new();
        for lane in previous {
            if lane.armed {
                growth(&mut armed, 1, &self.exec)?;
                armed.push(lane.copy(&self.exec)?);
            } else {
                next.push(self.read_capture_lane(
                    keys,
                    monitor,
                    binding,
                    lane,
                    CaptureLaneInput {
                        state,
                        position,
                        counting,
                        activation: CaptureActivation::NotActivated,
                        scope: if scoped {
                            CaptureScope::Scoped
                        } else {
                            CaptureScope::Unscoped
                        },
                    },
                )?);
            }
        }
        if reads_steps {
            letters.at_step(position.cloned());
        }
        let activates = match clause.activation() {
            Activation::Origin => initial,
            Activation::Each { .. } => active,
        };
        let owner = position.and_then(StepPosition::instance);
        let mut forks = Vec::new();
        if activates {
            let (reading, values) = self
                .exec
                .eval(|ctx| letters.capture_values(binding, &atom_state, ctx))
                .map_err(|stop| self.capture_stop(stop))?;
            if !matches!(reading, CaptureReading::Fixed) {
                return Err(self.capture_bad_state(keys, state)?);
            }
            let lane = Lane {
                monitor: monitor
                    .initial()
                    .map_err(|error| self.automaton_error(error))?,
                values,
                bound: if self.subject_kind == SubjectKind::Protocol && !scoped {
                    Some(CaptureBound {
                        instance: owner.unwrap_or(0),
                        removed: false,
                    })
                } else {
                    owner.filter(|_| scoped).map(|instance| CaptureBound {
                        instance,
                        removed: false,
                    })
                },
                armed: scoped
                    && (owner.is_none() || matches!(clause.activation(), Activation::Origin)),
            };
            if lane.armed {
                armed.push(lane);
            } else {
                forks.push(lane);
            }
        }
        if scoped {
            if let Some(position) = position.filter(|position| position.starts()) {
                for origin in &armed {
                    let mut fork = origin.copy(&self.exec)?;
                    fork.bound = position.instance().map(|instance| CaptureBound {
                        instance,
                        removed: false,
                    });
                    fork.armed = false;
                    forks.push(fork);
                }
            }
        }
        for lane in forks {
            next.push(self.read_capture_lane(
                keys,
                monitor,
                binding,
                &lane,
                CaptureLaneInput {
                    state,
                    position,
                    counting,
                    activation: CaptureActivation::Activated,
                    scope: if scoped {
                        CaptureScope::Scoped
                    } else {
                        CaptureScope::Unscoped
                    },
                },
            )?);
        }
        next.extend(armed);
        Ok(next)
    }

    #[implements("FR-337-AC-12", "FR-338-AC-27")]
    fn read_capture_lane(
        &self,
        keys: &SafetyStates,
        monitor: &mut Monitor<PropertyAutomaton>,
        binding: &fsl_eval::model_subject::ModelInstance,
        lane: &Lane,
        input: CaptureLaneInput<'_, S::State>,
    ) -> Step<Lane> {
        let CaptureLaneInput {
            state,
            position,
            counting,
            activation,
            scope,
        } = input;
        let ModelCheckItem::Clause { letters, .. } = self.item else {
            return Err(fault("a-capture-monitor-has-a-clause").into());
        };
        if let Some(position) = position {
            let own = scope == CaptureScope::Unscoped
                || lane.bound.is_some_and(|bound| {
                    !bound.removed && position.instance() == Some(bound.instance)
                });
            letters.at_step(Some(if own {
                position.clone()
            } else {
                position.masked()
            }));
        }
        let automaton = monitor.automaton();
        let mut letter = Letter::default();
        for (index, atom) in automaton.atoms().iter().enumerate() {
            self.poll()?;
            let atom_state = self.system.atom_state(state);
            match self
                .exec
                .eval(|ctx| letters.atom_under(*atom, binding, &atom_state, &lane.values, ctx))
                .map_err(|stop| self.capture_stop(stop))?
            {
                AtomReading::True => {
                    letter =
                        letter.with(Atom::new(index).map_err(|_| fault("capture-atom-in-range"))?)
                }
                AtomReading::False => {}
                AtomReading::Undefined(_) => return Err(self.capture_bad_state(keys, state)?),
            }
        }
        if let Some(live) = automaton.live() {
            letter = letter.with(live);
        }
        if let Some(when) = automaton
            .when()
            .filter(|_| activation == CaptureActivation::Activated)
        {
            letter = letter.with(when);
        }
        if let Some(uncounted) = automaton
            .uncounted()
            .filter(|_| counting == CaptureCounting::Uncounted)
        {
            letter = letter.with(uncounted);
        }
        let mut next = lane.copy(&self.exec)?;
        next.monitor = monitor
            .step(lane.monitor, letter)
            .map_err(|error| self.automaton_error(error))?;
        if let (Some(bound), Some(position)) = (&mut next.bound, position) {
            if position.removes() && position.instance() == Some(bound.instance) {
                bound.removed = true;
            }
        }
        Ok(next)
    }

    fn captures_owe(&self, monitor: &Monitor<PropertyAutomaton>, lanes: &[Lane]) -> Step<bool> {
        for lane in lanes.iter().filter(|lane| !lane.armed) {
            let members = monitor
                .members(lane.monitor)
                .ok_or_else(|| fault("capture-monitor-state-is-reached"))?;
            if members
                .iter()
                .any(|member| monitor.automaton().owes_eventuality(*member))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    #[implements("FR-338-AC-27")]
    fn capture_key(
        &self,
        keys: &SafetyStates,
        monitor: &Monitor<PropertyAutomaton>,
        letters: &dyn ModelLetters,
        lanes: &[Lane],
    ) -> Step<AutomatonStateKey> {
        let mut captured = Vec::new();
        for lane in lanes {
            let values = letters
                .capture_vector_values(&lane.values, lane.bound.is_some_and(|bound| bound.removed))
                .map_err(|stop| self.capture_stop(stop))?;
            let nodes = letters
                .captured_reads()
                .into_iter()
                .map(|index| {
                    self.capture_nodes
                        .get(index)
                        .and_then(Clone::clone)
                        .ok_or_else(|| fault("a-read-capture-has-a-checked-parameter"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            if nodes.len() != values.len() {
                return Err(fault("capture-nodes-and-values-align").into());
            }
            captured.push(CapturedLane {
                branches: monitor
                    .configurations(lane.monitor, keys.max_key_bytes())
                    .map_err(|error| self.automaton_error(error))?,
                captures: CaptureVector {
                    values: nodes.into_iter().zip(values).collect(),
                    bound: lane.bound,
                },
            });
        }
        keys.key_lanes(&captured)
            .map_err(|error| ClosureRefusal::from(error).into())
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-338-AC-27")]
    #[expect(
        clippy::mutable_key_type,
        reason = "ProductStateRef Eq/Ord derives from immutable StateKey and automaton bytes; StateKey's lazy OnceLock cache is excluded from Eq/Ord"
    )]
    fn reach_captures(
        &mut self,
        keys: &SafetyStates,
        monitor: &Monitor<PropertyAutomaton>,
        letters: &dyn ModelLetters,
        state: S::State,
        state_key: StateKey,
        lanes: Vec<Lane>,
        missing: CertificateRule,
        visited: &mut IdentitySet<ProductStateRef>,
        mismatches: &mut BTreeSet<ProductStateRef>,
    ) -> Step<Option<Pending<S>>> {
        let key = self.capture_key(keys, monitor, letters, &lanes)?;
        let at = self.product_of(state_key, key)?;
        for lane in lanes.iter().filter(|lane| !lane.armed) {
            if monitor
                .is_rejecting(lane.monitor)
                .map_err(|error| self.automaton_error(error))?
            {
                return Err(Self::reject(CertificateRule::BadState, at));
            }
        }
        if !self.members.contains(&at) {
            let mismatched = self
                .members
                .iter()
                .filter(|offered| {
                    offered.model_state == at.model_state
                        && erased(&offered.automaton_state) == erased(&at.automaton_state)
                })
                .cloned()
                .collect::<Vec<_>>();
            if mismatched.is_empty() {
                return Err(Self::reject(missing, at));
            }
            mismatches.extend(mismatched);
            // Continue deriving the expected closure despite a foreign cv.
            // The final comparison then selects the least foreign offered
            // product state, independently of breadth-first walk order.
        }
        if !visited.insert(at.clone()) {
            return Ok(None);
        }
        if self.reached >= self.limits.limits.max_states {
            return Err(stopped(
                ModelCheckLimit::MaxStates,
                widen(self.limits.limits.max_states),
            ));
        }
        self.reached += 1;
        Ok(Some(Pending { state, at, lanes }))
    }
}

/// Complete canonical vectors carried by one already structurally admitted
/// key. Comparing the full vector includes its capture nodes and bound
/// status, so a live value cannot masquerade as a removed capture.
fn vectors(key: &AutomatonStateKey, max_bytes: u64) -> Step<Vec<Vec<u8>>> {
    let value: serde_json::Value = serde_json::from_slice(key.as_bytes())
        .map_err(|_| fault("an-admitted-capture-key-is-json"))?;
    let branches = value
        .get(2)
        .and_then(|state| state.get(1))
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| fault("an-admitted-capture-key-has-branches"))?;
    let mut vectors = Vec::new();
    for branch in branches {
        let obligations = branch
            .get(0)
            .and_then(serde_json::Value::as_array)
            .ok_or_else(|| fault("an-admitted-capture-branch-has-obligations"))?;
        for obligation in obligations {
            let vector = obligation
                .as_array()
                .and_then(|members| members.last())
                .ok_or_else(|| fault("an-admitted-capture-obligation-has-a-vector"))?;
            let bytes =
                filament_canonical::to_vec(vector, filament_canonical::Limits::new(max_bytes))
                    .map_err(|_| ClosureRefusal::Encoding)?;
            vectors.push(bytes);
        }
    }
    Ok(vectors)
}

/// Compare formula structure while retaining all other state facts. Only
/// capture-vector suffixes are erased, to classify a foreign vector as the
/// specified admission negative rather than a missing successor.
fn erased(key: &AutomatonStateKey) -> Option<serde_json::Value> {
    let mut value: serde_json::Value = serde_json::from_slice(key.as_bytes()).ok()?;
    for branch in value.get_mut(2)?.get_mut(1)?.as_array_mut()? {
        for obligation in branch.get_mut(0)?.as_array_mut()? {
            let entries = obligation.as_array_mut()?;
            if matches!(entries.len(), 3 | 5) {
                entries.pop();
            }
        }
    }
    Some(value)
}
