// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent symbolic elapsed regions, continuation analysis and cyclic values.
//! FR-877, ADR-038 L/LC. No producer abstraction is read here.

use super::super::region::CheckerRegion;
use super::super::*;
use super::Query;
use crate::certificate::scc::ComponentVisit;
use crate::probability_certificate::region_key::NativeRegionKey;
use crate::{ClaimClock, ClockPlace, ProductAction, RegionClock, RegionKey};
use fsl_eval::simulation::model::DelayClass;
use ix_trace_rs::{implements, string_edge};

pub(in crate::probability_certificate::document) mod long_run;
mod mixed;
#[path = "elapsed_region/source_locks.rs"]
mod source_lock;

type Error = ProbabilityDocumentError;
type Distribution = Vec<(usize, Rational)>;
type Identity = fsl_eval::simulation::model::ScheduledIdentity;

#[implements("FR-877-AC-5", "FR-877-AC-8", "FR-877-AC-16")]
#[implements("FR-877-AC-19", "FR-920-AC-4")]
fn objective(
    claim: &CheckedProbabilisticClaim,
    maximum: bool,
    graph: &Network,
) -> ProbabilityObjective {
    match (&claim.scheduler(), maximum) {
        (filament_checked::model::probabilistic::ProbScheduler::Every, false) => {
            ProbabilityObjective::Minimum
        }
        (filament_checked::model::probabilistic::ProbScheduler::Every, true) => {
            ProbabilityObjective::Maximum
        }
        (filament_checked::model::probabilistic::ProbScheduler::Workload(_), _)
            if graph
                .actions
                .iter()
                .all(|actions| !mixed::residual_choice(actions)) =>
        {
            ProbabilityObjective::Workload
        }
        (filament_checked::model::probabilistic::ProbScheduler::Workload(_), false) => {
            ProbabilityObjective::WorkloadMinimum
        }
        (filament_checked::model::probabilistic::ProbScheduler::Workload(_), true) => {
            ProbabilityObjective::WorkloadMaximum
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Measure {
    Inactive,
    Active,
    Complete,
    Censored,
}

#[derive(Clone)]
struct Position {
    state: ModelSimState,
    region: CheckerRegion,
    phase: Measure,
    tail: bool,
    pending: Vec<Identity>,
}

#[derive(Clone)]
struct Action {
    name: ProductAction,
    aliases: Vec<ProductAction>,
    edges: Distribution,
    tick: bool,
    positive_targets: BTreeSet<usize>,
}

#[derive(Clone)]
struct Network {
    initials: Vec<usize>,
    initial_states: Vec<TimedState>,
    positions: Vec<Position>,
    keys: Vec<ProbabilityProductKey>,
    actions: Vec<Vec<Action>>,
    rewards: Vec<Option<(Rational, bool)>>,
}

struct Context<'a, 'm, 's> {
    system: &'a ModelSystem<'m>,
    timed: &'a TimedSystem<'s, 'm>,
    query: Option<Query<'a>>,
    claim: &'a CheckedProbabilisticClaim,
    binding: Option<filament_exact::ObjectReference>,
    scale: u64,
    route: TimedProbabilityRoute,
    delays: DelayClass,
    caps: Vec<u64>,
    window: u64,
    threshold: u64,
    threshold_negative: bool,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'a>,
    storage: &'a mut u64,
    edges: usize,
    source_clock_identities: Vec<Vec<u8>>,
}

/// This shape is checked independently; route table data does not establish it.
#[implements("FR-877-AC-7", "FR-877-AC-10", "FR-877-AC-15")]
pub(in super::super) fn eligible(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
) -> bool {
    super::query(claim).is_some()
        && !timed.is_free_delay()
        && !claim.activation().is_each()
        && claim.fairness().is_empty()
        && !timed.carries_clocks()
        && *timed.source().source() == filament_checked::model::temporal::TimeSourceKind::Dense
        && matches!(
            super::super::admission::delays_of(system, claim),
            Ok(fsl_eval::simulation::model::DelayClass::Free
                | fsl_eval::simulation::model::DelayClass::Given
                | fsl_eval::simulation::model::DelayClass::Mixed)
        )
}

impl<'a, 'm, 's> Context<'a, 'm, 's> {
    fn query(&self) -> Result<&Query<'a>, Error> {
        self.query.as_ref().ok_or(Error::Unsupported)
    }

    fn work(&mut self, count: usize) -> Result<(), Error> {
        charge_work(
            self.meter,
            self.cancel,
            u64::try_from(count).unwrap_or(u64::MAX),
        )
    }

    fn retain(&mut self, bytes: usize) -> Result<(), Error> {
        reserve_storage(self.storage, bytes, self.limits)
    }

    fn scalar(&self, value: &Rational) -> Result<(), Error> {
        check_scalar(value, self.limits)
    }

    fn expected(
        &mut self,
        edges: &[(usize, Rational)],
        values: &[Rational],
    ) -> Result<Rational, Error> {
        let mut sum = zero();
        for (to, probability) in edges {
            let weighted = super::super::super::arithmetic(
                filament_exact::RationalArithmetic::Multiply(
                    probability,
                    values.get(*to).ok_or(Error::Malformed)?,
                ),
                self.meter,
                self.cancel,
            )?;
            self.scalar(&weighted)?;
            sum = super::super::super::arithmetic(
                filament_exact::RationalArithmetic::Add(&sum, &weighted),
                self.meter,
                self.cancel,
            )?;
            self.scalar(&sum)?;
        }
        Ok(sum)
    }

    fn discrete(&self, state: &ModelSimState) -> Result<JsonValue, Error> {
        let (bytes, _) = self
            .system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(Error::KeyEncoding)?;
        serde_json::from_slice(&bytes).map_err(|_| Error::Malformed)
    }

    #[implements("FR-877-AC-7")]
    fn fixed(&self, state: &ModelSimState) -> Result<(), Error> {
        if self
            .timed
            .places()
            .iter()
            .any(|place| !self.timed.live(place, state))
            || self.timed.live_clocks(state) != u64::try_from(self.caps.len()).unwrap_or(u64::MAX)
        {
            return Err(Error::Unsupported);
        }
        Ok(())
    }

    fn truth(
        &self,
        state: &ModelSimState,
        predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    ) -> Result<bool, Error> {
        if predicate.clock_parts().is_some() {
            return Err(Error::Unsupported);
        }
        let values = self
            .system
            .state_predicates_with_cancel(state, &[(predicate, self.binding.as_ref())], self.cancel)
            .map_err(|_| Error::Unsupported)?;
        match values.as_slice() {
            [fsl_eval::simulation::model::PredicateReading::True] => Ok(true),
            [fsl_eval::simulation::model::PredicateReading::False] => Ok(false),
            _ => Err(Error::Unsupported),
        }
    }

    #[implements("FR-877-AC-10")]
    fn observe(&self, state: &ModelSimState, phase: Measure) -> Result<Measure, Error> {
        match phase {
            Measure::Inactive if self.truth(state, self.query()?.from)? => {
                Ok(if self.truth(state, self.query()?.until)? {
                    Measure::Complete
                } else {
                    Measure::Active
                })
            }
            Measure::Active if self.truth(state, self.query()?.until)? => Ok(Measure::Complete),
            other => Ok(other),
        }
    }

    #[implements("FR-877-AC-10")]
    fn caps_for(&self, phase: Measure, source: bool) -> Vec<u64> {
        let mut caps = self.caps.clone();
        if source && self.delays != DelayClass::Given {
            caps.push(2);
        } else if phase != Measure::Inactive {
            caps.push(self.window.saturating_add(1));
        }
        caps
    }

    /// Project an exact valuation, retaining the joint nonzero fraction order.
    #[implements("FR-877-AC-7", "FR-877-AC-10")]
    fn region(&self, values: &[Rational], caps: &[u64]) -> Result<CheckerRegion, Error> {
        CheckerRegion::from_valuation(values, caps, self.scale).ok_or(Error::Unsupported)
    }

    #[implements("FR-877-AC-7", "FR-877-AC-10")]
    fn representative(&self, region: &CheckerRegion, caps: &[u64]) -> Result<Vec<Rational>, Error> {
        if CheckerRegion::from_places(caps, &region.places()).as_ref() != Some(region) {
            return Err(Error::Unsupported);
        }
        region.representative(self.scale).ok_or(Error::Unsupported)
    }

    #[implements("FR-877-AC-7", "FR-877-AC-10")]
    fn delay(
        &self,
        region: &CheckerRegion,
        values: &[Rational],
    ) -> Result<Option<Rational>, Error> {
        let mut boundary: Option<Rational> = None;
        let mut zero_fraction = false;
        for (index, value) in values.iter().enumerate() {
            let place = region.place(index).ok_or(Error::Unsupported)?;
            let whole = match &place {
                ClockPlace::Integer(n) => {
                    zero_fraction = true;
                    *n
                }
                ClockPlace::Open { integer, .. } => *integer,
                ClockPlace::Saturated => continue,
            };
            let gap = rational_units(whole.checked_add(1).ok_or(Error::Unsupported)?, self.scale)?
                .sub(value);
            if gap <= zero() {
                return Err(Error::Unsupported);
            }
            if boundary.as_ref().is_none_or(|held| gap < *held) {
                boundary = Some(gap);
            }
        }
        Ok(boundary.and_then(|gap| {
            if zero_fraction {
                gap.div(&rational_units(2, 1).ok()?)
            } else {
                Some(gap)
            }
        }))
    }

    #[implements("FR-877-AC-12", "FR-877-AC-17", "FR-921-AC-33", "FR-204-AC-45")]
    fn model_projection(&mut self, position: &Position) -> Result<Vec<u8>, Error> {
        if self.query.is_none() {
            let key = self.source_region_key(position, false)?;
            self.retain(key.as_bytes().len())?;
            return Ok(key.as_bytes().to_vec());
        }
        let places = position.region.places();
        let model = places.get(..self.caps.len()).ok_or(Error::Unsupported)?;
        // Removing the private/measure clock can leave a gap in model ranks.
        let values = self.representative(
            &position.region,
            &self.caps_for(
                position.phase,
                places.len() == self.caps.len() + 1 && position.phase == Measure::Inactive,
            ),
        )?;
        let region = self.region(
            values.get(..model.len()).ok_or(Error::Unsupported)?,
            &self.caps,
        )?;
        Ok(format!(
            "{}:{:?}:{}:{:?}",
            self.discrete(&position.state)?,
            region.places(),
            position.tail,
            tied_pending_member(self.system, &position.pending).map_err(Error::Graph)?
        )
        .into_bytes())
    }

    #[implements("FR-920-AC-2", "FR-877-AC-10", "FR-921-AC-33", "FR-204-AC-45")]
    fn key(&mut self, position: &Position, source: bool) -> Result<ProbabilityProductKey, Error> {
        if self.query.is_none() {
            if !source {
                return Err(Error::Unsupported);
            }
            return self.source_region_key(position, true);
        }
        let places = position.region.places();
        let mut clocks = Vec::new();
        for (index, place) in self.timed.places().iter().enumerate() {
            let field = self
                .timed
                .model()
                .clock(place.clock())
                .ok_or(Error::Unsupported)?;
            let field_owner = field.owner();
            let owner = field_owner.original();
            let declaring = fsl_semantics::model::key::model_node_key(
                owner.package(),
                "model",
                "object_type",
                owner.node(),
            )
            .map_err(|_| Error::Unsupported)?;
            let declaring = fsl_foundation::node_wire::node_key_to_json(&declaring)
                .map_err(|_| Error::Unsupported)?;
            let receiver: JsonValue = serde_json::from_str(
                &fsl_eval::simulation::model::reference_canonical_text(place.object())
                    .map_err(|_| Error::Unsupported)?,
            )
            .map_err(|_| Error::Malformed)?;
            clocks.push(RegionClock {
                identity: json!([declaring, field.name(), receiver]),
                cap: self.caps[index],
                place: *places.get(index).ok_or(Error::Unsupported)?,
            });
        }
        let binding = self
            .binding
            .as_ref()
            .map(|reference| {
                let text = fsl_eval::simulation::model::reference_canonical_text(reference)
                    .map_err(|_| Error::Unsupported)?;
                serde_json::from_str(&text).map_err(|_| Error::Malformed)
            })
            .transpose()?;
        let phase = match position.phase {
            Measure::Inactive => "inactive",
            Measure::Active => "active",
            Measure::Complete => "complete",
            Measure::Censored => "censored",
        };
        let key = RegionKey {
            binding,
            discrete: self.discrete(&position.state)?,
            unit: json!([
                "declared",
                fsl_foundation::node_wire::node_key_to_json(self.timed.source().unit_node())
                    .map_err(|_| Error::Unsupported)?
            ]),
            scale: self.scale,
            clocks,
            claim_clocks: if source && self.delays == DelayClass::Given {
                Vec::new()
            } else {
                vec![if source {
                    ClaimClock::Deadline {
                        limit: 1,
                        place: *places.last().ok_or(Error::Unsupported)?,
                    }
                } else {
                    ClaimClock::Elapsed {
                        window: self.window,
                        place: (position.phase != Measure::Inactive)
                            .then(|| places.last().copied())
                            .flatten(),
                    }
                }]
            },
            tail: if position.tail {
                DigitalTail::IdleEntry
            } else {
                DigitalTail::Running
            },
            monitor: if source {
                None
            } else {
                Some(json!(["measure", null, phase]).into())
            },
            accumulator: None,
            pending: tied_pending_member(self.system, &position.pending).map_err(Error::Graph)?,
            corner: None,
        };
        if !source && self.route == TimedProbabilityRoute::Digital {
            let integer = |place: ClockPlace, cap| match place {
                ClockPlace::Integer(n) => Ok(n),
                ClockPlace::Saturated => Ok(cap),
                ClockPlace::Open { .. } => Err(Error::Unsupported),
            };
            return digital_probability_product_key(DigitalProductKeyInput {
                binding: key.binding,
                discrete: key.discrete,
                unit: key.unit,
                scale: key.scale,
                clocks: key
                    .clocks
                    .into_iter()
                    .map(|clock| {
                        Ok(DigitalClockKey {
                            identity: clock.identity,
                            cap: clock.cap,
                            value: integer(clock.place, clock.cap)?,
                        })
                    })
                    .collect::<Result<Vec<_>, Error>>()?,
                deadline: None,
                elapsed: Some((
                    self.window,
                    if position.phase == Measure::Inactive {
                        None
                    } else {
                        Some(integer(
                            *places.last().ok_or(Error::Unsupported)?,
                            self.window.saturating_add(1),
                        )?)
                    },
                )),
                window: None,
                tail: key.tail,
                monitor: key.monitor,
                accumulator: None,
                pending: key.pending,
            })
            .map_err(Error::Graph);
        }
        key.encode().map_err(Error::Graph)
    }

    #[implements("FR-877-AC-8", "FR-877-AC-10")]
    fn reward(&self, position: &Position) -> Result<Option<(Rational, bool)>, Error> {
        if position.tail {
            return Ok(Some((
                if position.phase == Measure::Inactive {
                    zero()
                } else {
                    zero().sub(&self.query()?.q)
                },
                false,
            )));
        }
        let within = match position.phase {
            Measure::Censored => false,
            Measure::Complete if self.threshold_negative => false,
            Measure::Complete => match position.region.places().last() {
                Some(ClockPlace::Integer(n)) => {
                    if matches!(self.query()?.bound, Bound::AtLeast(_)) {
                        *n < self.threshold
                    } else {
                        *n <= self.threshold
                    }
                }
                Some(ClockPlace::Open { integer, .. }) => *integer < self.threshold,
                Some(ClockPlace::Saturated) => false,
                None => return Err(Error::Unsupported),
            },
            Measure::Inactive | Measure::Active => return Ok(None),
        };
        Ok(Some((
            (if within { one() } else { zero() }).sub(&self.query()?.q),
            within,
        )))
    }

    #[implements("FR-877-AC-10")]
    fn admit(
        &mut self,
        network: &mut Network,
        indices: &mut BTreeMap<ProbabilityProductKey, usize>,
        position: Position,
        source: bool,
    ) -> Result<usize, Error> {
        let key = self.key(&position, source)?;
        if let Some(index) = indices.get(&key) {
            return Ok(*index);
        }
        if network.positions.len() >= self.limits.states {
            return Err(exceeded(
                ProbabilityDocumentLimit::States,
                self.limits.states as u64,
                network.positions.len().saturating_add(1) as u64,
            ));
        }
        self.retain(
            key.as_bytes()
                .len()
                .saturating_mul(2)
                .saturating_add(std::mem::size_of::<Position>())
                .saturating_add(position.region.places().len().saturating_mul(64)),
        )?;
        let index = network.positions.len();
        indices.insert(key.clone(), index);
        network.keys.push(key);
        network.rewards.push(if source {
            None
        } else {
            self.reward(&position)?
        });
        network.positions.push(position);
        network.actions.push(Vec::new());
        Ok(index)
    }

    #[implements("FR-877-AC-10")]
    fn push(&mut self, network: &mut Network, at: usize, action: Action) -> Result<(), Error> {
        self.edges = self
            .edges
            .checked_add(action.edges.len())
            .ok_or(Error::Unsupported)?;
        if self.edges > self.limits.edges {
            return Err(exceeded(
                ProbabilityDocumentLimit::Edges,
                self.limits.edges as u64,
                self.edges as u64,
            ));
        }
        self.work(action.edges.len())?;
        self.retain(
            action
                .edges
                .len()
                .saturating_mul(80)
                .saturating_add(std::mem::size_of::<Action>()),
        )?;
        network
            .actions
            .get_mut(at)
            .ok_or(Error::Malformed)?
            .push(action);
        Ok(())
    }

    #[implements(
        "FR-204-AC-45",
        "FR-877-AC-7",
        "FR-877-AC-10",
        "FR-877-AC-12",
        "FR-877-AC-15",
        "FR-877-AC-17"
    )]
    fn enumerate(&mut self, source: bool, locks: &BTreeSet<Vec<u8>>) -> Result<Network, Error> {
        match self.delays {
            DelayClass::Given => return self.enumerate_given(source, locks),
            DelayClass::Free | DelayClass::Mixed => {}
        }
        let initials = if self.query.is_none() {
            self.source_initial()?
        } else {
            self.timed.initial()?
        };
        if initials.is_empty() {
            return Err(ExactProbabilityGraphError::NoInitialState.into());
        }
        if self.query.is_none() && initials.len() != 1 {
            return Err(Error::Unsupported);
        }
        let initial_count = initials.len();
        let mut graph = Network {
            initials: if self.query.is_none() {
                self.source_vector(initial_count)?
            } else {
                Vec::new()
            },
            initial_states: if self.query.is_none() {
                self.source_vector(initial_count)?
            } else {
                Vec::new()
            },
            positions: Vec::new(),
            keys: Vec::new(),
            actions: Vec::new(),
            rewards: Vec::new(),
        };
        let mut indices = BTreeMap::new();
        for initial in initials {
            self.fixed(initial.discrete())?;
            let phase = if source {
                Measure::Inactive
            } else {
                self.observe(initial.discrete(), Measure::Inactive)?
            };
            let region = if self.query.is_none() {
                self.source_zero_region()?
            } else {
                let mut values = initial.clocks().values().to_vec();
                if source || phase != Measure::Inactive {
                    values.push(zero());
                }
                self.region(&values, &self.caps_for(phase, source))?
            };
            let state = if self.query.is_none() {
                self.source_model_copy(initial.discrete())?
            } else {
                initial.discrete().clone()
            };
            let root = self.admit(
                &mut graph,
                &mut indices,
                Position {
                    state,
                    region,
                    phase,
                    tail: false,
                    pending: Vec::new(),
                },
                source,
            )?;
            if !graph.initials.contains(&root) {
                graph.initials.push(root);
                graph.initial_states.push(initial);
            }
        }
        let mut at = 0;
        while at < graph.positions.len() {
            self.work(1)?;
            let current = if self.query.is_none() {
                self.source_position(&graph.positions[at])?
            } else {
                graph.positions[at].clone()
            };
            self.fixed(&current.state)?;
            if graph.rewards[at].is_some() {
                at += 1;
                continue;
            }
            let caps = if self.query.is_none() {
                Vec::new()
            } else {
                self.caps_for(current.phase, source)
            };
            let values = if self.query.is_none() {
                self.source_representative(&current.region)?
            } else {
                self.representative(&current.region, &caps)?
            };
            let model_slice = values.get(..self.caps.len()).ok_or(Error::Malformed)?;
            let model_values = if self.query.is_none() {
                self.source_values_copy(model_slice)?
            } else {
                model_slice.to_vec()
            };
            let concrete_state = if self.query.is_none() {
                self.source_model_copy(&current.state)?
            } else {
                current.state.clone()
            };
            let concrete = TimedState::new(concrete_state, ClockValuation::new(model_values));
            if source && self.delays == DelayClass::Mixed {
                let progress = current
                    .region
                    .places()
                    .last()
                    .copied()
                    .ok_or(Error::Malformed)?;
                if current.tail {
                    self.push(
                        &mut graph,
                        at,
                        Action {
                            name: ProductAction::UnitDelay,
                            edges: vec![(at, one())],
                            tick: true,
                            aliases: Vec::new(),
                            positive_targets: BTreeSet::new(),
                        },
                    )?;
                    at += 1;
                    continue;
                }
                let crossed = match progress {
                    ClockPlace::Integer(value) => value >= 1,
                    ClockPlace::Open { integer, .. } => integer >= 1,
                    ClockPlace::Saturated => true,
                };
                if crossed {
                    let next = Position {
                        region: current.region.reset(self.caps.len(), 0),
                        ..current.clone()
                    };
                    let target = self.admit(&mut graph, &mut indices, next, source)?;
                    self.push(
                        &mut graph,
                        at,
                        Action {
                            name: ProductAction::TerminalStutter,
                            edges: vec![(target, one())],
                            tick: true,
                            aliases: Vec::new(),
                            positive_targets: BTreeSet::new(),
                        },
                    )?;
                    at += 1;
                    continue;
                }
            }
            if self.delays == DelayClass::Mixed
                && self.expand_mixed(&mut graph, &mut indices, at, source, locks)?
            {
                at += 1;
                continue;
            }
            if source && self.delays == DelayClass::Free {
                let last = current
                    .region
                    .place(self.caps.len())
                    .ok_or(Error::Malformed)?;
                if last != ClockPlace::Integer(0) {
                    let next = Position {
                        region: if self.query.is_none() {
                            self.source_reset(&current.region, self.caps.len(), 0)?
                        } else {
                            current.region.reset(self.caps.len(), 0)
                        },
                        state: if self.query.is_none() {
                            self.source_model_copy(&current.state)?
                        } else {
                            current.state.clone()
                        },
                        phase: current.phase,
                        tail: current.tail,
                        pending: current.pending.clone(),
                    };
                    let target = self.admit(&mut graph, &mut indices, next, source)?;
                    self.push(
                        &mut graph,
                        at,
                        Action {
                            name: ProductAction::TerminalStutter,
                            edges: vec![(target, one())],
                            tick: last == ClockPlace::Integer(1),
                            aliases: Vec::new(),
                            positive_targets: BTreeSet::new(),
                        },
                    )?;
                }
            }
            let tick_due =
                source && current.region.place(self.caps.len()) == Some(ClockPlace::Integer(1));
            if !tick_due {
                let delay = if !source && self.route == TimedProbabilityRoute::Digital {
                    Some(rational_units(1, self.scale)?)
                } else if self.query.is_none() {
                    self.source_delay(&current.region)?
                } else {
                    self.delay(&current.region, &values)?
                };
                if let Some(delay) = delay {
                    if self.query.is_none() {
                        self.source_delay_staging(concrete.clocks().values(), &delay)?;
                    }
                    if self
                        .timed
                        .delay(&concrete, &delay)
                        .map_err(|error| {
                            if self.query.is_none() {
                                self.source_timed_failure(error)
                            } else {
                                Error::Unsupported
                            }
                        })?
                        .is_some()
                    {
                        let region = if !source && self.route == TimedProbabilityRoute::Digital {
                            self.region(
                                &values
                                    .iter()
                                    .map(|value| value.add(&delay))
                                    .collect::<Vec<_>>(),
                                &caps,
                            )?
                        } else {
                            if self.query.is_none() {
                                self.source_successor(&current.region)?
                            } else {
                                current.region.successor()
                            }
                        };
                        let phase = if !source
                            && current.phase == Measure::Active
                            && region.places().last() == Some(&ClockPlace::Saturated)
                        {
                            Measure::Censored
                        } else {
                            current.phase
                        };
                        let state = if self.query.is_none() {
                            self.source_model_copy(&current.state)?
                        } else {
                            current.state.clone()
                        };
                        let target = self.admit(
                            &mut graph,
                            &mut indices,
                            Position {
                                region,
                                phase,
                                state,
                                tail: current.tail,
                                pending: current.pending.clone(),
                            },
                            source,
                        )?;
                        self.push(
                            &mut graph,
                            at,
                            Action {
                                name: ProductAction::UnitDelay,
                                edges: vec![(target, one())],
                                tick: false,
                                aliases: Vec::new(),
                                positive_targets: BTreeSet::new(),
                            },
                        )?;
                    }
                }
            }
            let steps = if self.query.is_none() {
                let mut admission = crate::ProbabilityKeyAdmission::new(
                    self.meter,
                    self.storage,
                    self.limits.storage_bytes,
                    self.cancel,
                );
                let (steps, refused) = self
                    .timed
                    .steps_with_budget_and_findings(
                        &concrete,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &mut admission,
                        self.cancel,
                    )
                    .map_err(|error| admission.refusal(error))?;
                if let Some(finding) = refused {
                    if matches!(
                        finding.refused_evaluation(),
                        Some(fsl_eval::simulation::model::ClauseOutcome::Incomplete(_))
                    ) {
                        return Err(crate::probability_certificate::document::reset_long_run::refused_finding(&finding, self.cancel));
                    }
                    return Err(Error::Unsupported);
                }
                steps
                    .map_err(|error| self.source_timed_failure(error))?
                    .ok_or(Error::Unsupported)?
            } else {
                self.timed
                    .steps(&concrete)
                    .map_err(|_| Error::Unsupported)?
            };
            let actions = if self.query.is_none() {
                self.source_actions(&current.state, false)?
            } else {
                self.system
                    .actions_with_cancel(&current.state, self.cancel)
                    .map_err(|_| Error::Unsupported)?
                    .map_err(|_| Error::Unsupported)?
            };
            let workload = matches!(
                self.claim.scheduler(),
                filament_checked::model::probabilistic::ProbScheduler::Workload(_)
            );
            admit_workload(self.system, self.claim, &actions)?;
            let mut weighted = Vec::new();
            for action in actions {
                self.work(1)?;
                let mut outcomes = if self.query.is_none() {
                    self.retain(
                        action
                            .draws
                            .len()
                            .checked_mul(std::mem::size_of::<(Rational, Position)>())
                            .ok_or(Error::KeySizeOverflow)?,
                    )?;
                    Vec::with_capacity(action.draws.len())
                } else {
                    Vec::new()
                };
                let mut enabled = true;
                let mut mass = zero();
                for draw in &action.draws {
                    self.work(1)?;
                    self.scalar(&draw.probability)?;
                    if draw.probability < zero() {
                        return Err(Error::Unsupported);
                    }
                    if draw.probability.is_zero() {
                        continue;
                    }
                    let [(transition, post)] = draw.successors.as_slice() else {
                        return Err(Error::Unsupported);
                    };
                    let wanted = if self.query.is_some() {
                        Some(self.discrete(post)?)
                    } else {
                        None
                    };
                    let selected = if self.query.is_none() {
                        let mut selected: Option<&(
                            fsl_eval::simulation::model::GuardedStep,
                            TimedState,
                        )> = None;
                        for candidate in &steps {
                            self.work(1)?;
                            if candidate.0.transition() != transition
                                || self.state_bytes(candidate.1.discrete())?
                                    != self.state_bytes(post)?
                            {
                                continue;
                            }
                            if selected.is_some_and(|(held, _)| {
                                held.resets() != candidate.0.resets()
                                    || held.carries() != candidate.0.carries()
                            }) {
                                // The legacy source chooses one physical effect;
                                // multiple effects would omit original support.
                                return Err(Error::Unsupported);
                            }
                            selected = Some(candidate);
                        }
                        selected
                    } else {
                        steps.iter().find(|(step, timed_post)| {
                            step.transition() == transition
                                && self
                                    .discrete(timed_post.discrete())
                                    .is_ok_and(|state| wanted.as_ref() == Some(&state))
                        })
                    };
                    let Some((step, timed_post)) = selected else {
                        enabled = false;
                        break;
                    };
                    if !step.carries().is_empty() {
                        return Err(Error::Unsupported);
                    }
                    self.fixed(post)?;
                    let phase = if source {
                        Measure::Inactive
                    } else {
                        self.observe(post, current.phase)?
                    };
                    let region = if self.query.is_none() {
                        self.source_post_region(&current.region, step)?
                    } else {
                        let mut after = timed_post.clocks().values().to_vec();
                        if source {
                            after.push(values.last().ok_or(Error::Malformed)?.clone());
                        } else if phase != Measure::Inactive {
                            after.push(if current.phase == Measure::Inactive {
                                zero()
                            } else {
                                values.last().ok_or(Error::Malformed)?.clone()
                            });
                        }
                        self.region(&after, &self.caps_for(phase, source))?
                    };
                    let probability = if self.query.is_none() {
                        self.source_rational_copy(&draw.probability)?
                    } else {
                        draw.probability.clone()
                    };
                    outcomes.push((
                        probability,
                        Position {
                            state: if self.query.is_none() {
                                self.source_model_copy(post)?
                            } else {
                                post.clone()
                            },
                            region,
                            phase,
                            tail: false,
                            pending: Vec::new(),
                        },
                    ));
                    mass = mass.add(&draw.probability);
                    self.scalar(&mass)?;
                }
                if !enabled {
                    continue;
                }
                if mass != one() {
                    return Err(Error::Unsupported);
                }
                let name = ProductAction::Identity(
                    crate::Schedule::of(self.system, &action.identity)
                        .map_err(|_| Error::Unsupported)?,
                );
                let mut edges = if self.query.is_none() {
                    self.retain(
                        outcomes
                            .len()
                            .checked_mul(std::mem::size_of::<(usize, Rational)>())
                            .ok_or(Error::KeySizeOverflow)?,
                    )?;
                    Vec::with_capacity(outcomes.len())
                } else {
                    Vec::new()
                };
                for (probability, post) in outcomes {
                    let target = self.admit(&mut graph, &mut indices, post, source)?;
                    merge(&mut edges, target, probability);
                }
                let choice = Action {
                    name,
                    edges,
                    tick: false,
                    aliases: Vec::new(),
                    positive_targets: BTreeSet::new(),
                };
                if workload {
                    weighted.push((action.identity, choice));
                } else {
                    self.push(&mut graph, at, choice)?;
                }
            }
            if workload && !weighted.is_empty() {
                let identities = weighted
                    .iter()
                    .map(|(identity, _)| {
                        Ok((
                            identity.clone(),
                            workload_weight(self.system, self.claim, &identity.operation)?,
                        ))
                    })
                    .collect::<Result<Vec<_>, Error>>()?;
                let shares = operation_shares(&identities)?;
                let schedule = crate::Schedule::of(self.system, &identities[0].0)
                    .map_err(|_| Error::Unsupported)?;
                let mut edges = Vec::new();
                for ((_, action), share) in weighted.into_iter().zip(shares) {
                    for (target, probability) in action.edges {
                        let probability = share.mul(&probability);
                        self.scalar(&probability)?;
                        merge(&mut edges, target, probability);
                    }
                }
                self.push(
                    &mut graph,
                    at,
                    Action {
                        name: ProductAction::WorkloadResolve { schedule, delay: 0 },
                        edges,
                        tick: false,
                        aliases: Vec::new(),
                        positive_targets: BTreeSet::new(),
                    },
                )?;
            }
            let unbounded_wait = !source
                && current
                    .region
                    .places()
                    .get(..self.caps.len())
                    .is_some_and(|places| {
                        places.iter().all(|place| *place == ClockPlace::Saturated)
                    })
                && self
                    .timed
                    .delay(&concrete, &rational_units(1, self.scale)?)
                    .map_err(|_| Error::Unsupported)?
                    .is_some();
            if !source
                && (self
                    .timed
                    .is_quiescent(&current.state)
                    .map_err(|_| Error::Unsupported)?
                    || unbounded_wait
                    || locks.contains(&self.model_projection(&current)?))
            {
                let target = self.admit(
                    &mut graph,
                    &mut indices,
                    Position {
                        tail: true,
                        ..current
                    },
                    source,
                )?;
                self.push(
                    &mut graph,
                    at,
                    Action {
                        name: ProductAction::EnterIdleTail,
                        edges: vec![(target, one())],
                        tick: false,
                        aliases: Vec::new(),
                        positive_targets: BTreeSet::new(),
                    },
                )?;
            }
            at += 1;
        }
        Ok(graph)
    }

    #[implements("FR-877-AC-10")]
    fn given_position(
        &self,
        state: &RegionState,
        current: &Position,
        source: bool,
    ) -> Result<Position, Error> {
        let phase = if source {
            Measure::Inactive
        } else {
            match state.phase {
                Phase::Inactive => Measure::Inactive,
                Phase::Active => Measure::Active,
                Phase::Complete => Measure::Complete,
                Phase::Censored => Measure::Censored,
                _ => return Err(Error::Unsupported),
            }
        };
        if !source && phase == Measure::Censored && current.phase == Measure::Active {
            // Given observation times lie on the lattice. Freeze before the
            // later operation: at the next lattice point on the digital
            // route, or in the first open joint region on the region route.
            let values =
                self.representative(&current.region, &self.caps_for(current.phase, false))?;
            let elapsed = values.last().ok_or(Error::Malformed)?;
            let remaining = self.query()?.within.sub(elapsed);
            let crossing = Rational::new(
                Integer::from(1_u64),
                Integer::from_big(
                    BigInt::from(self.scale)
                        * BigInt::from(if self.route == TimedProbabilityRoute::Region {
                            2_u8
                        } else {
                            1_u8
                        }),
                ),
            )
            .map_err(|_| Error::Unsupported)?;
            let delay = remaining.add(&crossing);
            let concrete = TimedState::new(
                current.state.clone(),
                ClockValuation::new(values[..self.caps.len()].to_vec()),
            );
            let delayed = self
                .timed
                .delay(&concrete, &delay)
                .map_err(|_| Error::Unsupported)?
                .ok_or(Error::Unsupported)?;
            let mut after = delayed.clocks().values().to_vec();
            after.push(elapsed.add(&delay));
            return Ok(Position {
                state: current.state.clone(),
                region: self.region(&after, &self.caps_for(phase, false))?,
                phase,
                tail: false,
                pending: Vec::new(),
            });
        }
        let mut values = state.timed.clocks().values().to_vec();
        if !source && phase != Measure::Inactive {
            values.push(rational_units(state.elapsed, self.scale)?);
        }
        Ok(Position {
            state: state.timed.discrete().clone(),
            region: self.region(&values, &self.caps_for(phase, source))?,
            phase,
            tail: false,
            pending: if !source && matches!(phase, Measure::Complete | Measure::Censored) {
                Vec::new()
            } else {
                state.tied.clone()
            },
        })
    }

    #[implements(
        "FR-877-AC-10",
        "FR-877-AC-14",
        "FR-877-AC-16",
        "FR-877-AC-17",
        "FR-877-AC-18"
    )]
    fn enumerate_given(
        &mut self,
        source: bool,
        locks: &BTreeSet<Vec<u8>>,
    ) -> Result<Network, Error> {
        let initials = self.timed.initial()?;
        if initials.is_empty() {
            return Err(ExactProbabilityGraphError::NoInitialState.into());
        }
        let mut graph = Network {
            initials: Vec::new(),
            initial_states: Vec::new(),
            positions: Vec::new(),
            keys: Vec::new(),
            actions: Vec::new(),
            rewards: Vec::new(),
        };
        let mut indices = BTreeMap::new();
        for initial in initials {
            self.fixed(initial.discrete())?;
            let phase = if source {
                Measure::Inactive
            } else {
                self.observe(initial.discrete(), Measure::Inactive)?
            };
            let mut values = initial.clocks().values().to_vec();
            if !source && phase != Measure::Inactive {
                values.push(zero());
            }
            let region = self.region(&values, &self.caps_for(phase, source))?;
            let root = self.admit(
                &mut graph,
                &mut indices,
                Position {
                    state: initial.discrete().clone(),
                    region,
                    phase,
                    tail: false,
                    pending: Vec::new(),
                },
                source,
            )?;
            if !graph.initials.contains(&root) {
                graph.initials.push(root);
                graph.initial_states.push(initial.clone());
            }
        }
        let mut at = 0;
        while at < graph.positions.len() {
            self.work(1)?;
            let current = graph.positions[at].clone();
            self.fixed(&current.state)?;
            if !source && graph.rewards[at].is_some() {
                at += 1;
                continue;
            }
            if source && current.tail {
                self.push(
                    &mut graph,
                    at,
                    Action {
                        name: ProductAction::UnitDelay,
                        aliases: Vec::new(),
                        edges: vec![(at, one())],
                        tick: true,
                        positive_targets: BTreeSet::from([at]),
                    },
                )?;
                at += 1;
                continue;
            }
            let values =
                self.representative(&current.region, &self.caps_for(current.phase, source))?;
            let concrete = TimedState::new(
                current.state.clone(),
                ClockValuation::new(values[..self.caps.len()].to_vec()),
            );
            let elapsed = if source || current.phase == Measure::Inactive {
                0
            } else {
                time_units(values.last().ok_or(Error::Malformed)?, self.scale)
                    .ok_or(Error::Unsupported)?
            };
            let phase = if source {
                Phase::Unmeasured
            } else {
                match current.phase {
                    Measure::Inactive => Phase::Inactive,
                    Measure::Active => Phase::Active,
                    Measure::Complete => Phase::Complete,
                    Measure::Censored => Phase::Censored,
                }
            };
            let here = RegionState {
                timed: concrete.clone(),
                elapsed,
                phase,
                tail: DigitalTail::Running,
                tied: current.pending.clone(),
            };
            let watch = if source {
                Watch::Source
            } else {
                Watch::Elapsed(ElapsedWatch {
                    from: self.query()?.from,
                    until: self.query()?.until,
                    q: self.query()?.q.clone(),
                    threshold: self.threshold,
                    strict: matches!(self.query()?.bound, Bound::AtLeast(_)),
                    event_at_least: None,
                })
            };
            let mut captured = BTreeMap::new();
            let mut queue = VecDeque::new();
            let mut positive = BTreeSet::new();
            let mut kernels: Vec<(Vec<ProductAction>, Vec<ProbabilityEdge>)> = Vec::new();
            if !current.pending.is_empty() {
                let enabled = digital_enabled_actions(
                    self.system,
                    self.timed,
                    &concrete,
                    self.claim,
                    self.cancel,
                )?;
                let names = current
                    .pending
                    .iter()
                    .filter(|identity| enabled.iter().any(|a| a.identity == **identity))
                    .map(|identity| {
                        crate::Schedule::of(self.system, identity)
                            .map(ProductAction::Identity)
                            .map_err(|_| Error::Unsupported)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let (choices, _) = digital_tie_choices(DigitalTieChoicesRequest {
                    system: self.system,
                    timed: self.timed,
                    claim: self.claim,
                    watch: &watch,
                    binding: self.binding.as_ref(),
                    current: &here,
                    caps: &self.caps,
                    scale: self.scale,
                    deadline: self.window,
                    limits: self.limits,
                    cancel: self.cancel,
                    meter: self.meter,
                    storage: self.storage,
                    reached: &mut captured,
                    pending: &mut queue,
                    key_of: &|state, work: &mut window::Arithmetic<'_>| {
                        digital_key(
                            self.system,
                            self.timed,
                            self.binding.as_ref(),
                            state,
                            &self.caps,
                            self.scale,
                            self.window,
                            Some(&mut *work),
                        )
                    },
                })?;
                if choices.len() != names.len() {
                    return Err(Error::Malformed);
                }
                kernels.extend(
                    names
                        .into_iter()
                        .zip(choices)
                        .map(|(name, (_, edges))| (vec![name], edges)),
                );
            } else {
                let actions = self
                    .system
                    .actions_with_cancel(&current.state, self.cancel)
                    .map_err(|_| Error::Unsupported)?
                    .map_err(|_| Error::Unsupported)?;
                admit_workload(self.system, self.claim, &actions)?;
                let source_here = RegionState {
                    phase: Phase::Unmeasured,
                    elapsed: 0,
                    ..here.clone()
                };
                let mut racers = Vec::new();
                for action in actions {
                    self.work(1)?;
                    let support = discrete_delay(self.system, &action.identity.operation)
                        .ok_or(Error::Unsupported)?;
                    // Conditioning always reads the complete source delay,
                    // even when the objective will censor before its end.
                    let draws = digital_given_draws(
                        self.system,
                        self.timed,
                        self.claim,
                        &Watch::Source,
                        self.binding.as_ref(),
                        &source_here,
                        &action,
                        support,
                        &self.caps,
                        self.scale,
                        self.window,
                        self.cancel,
                    )?;
                    let mut carried = Vec::new();
                    for (ticks, probability, mut delayed) in draws {
                        if !source {
                            let after = elapsed.saturating_add(ticks);
                            delayed.phase =
                                if current.phase == Measure::Active && after > self.window {
                                    Phase::Censored
                                } else {
                                    here.phase.clone()
                                };
                            delayed.elapsed = if current.phase == Measure::Inactive {
                                0
                            } else {
                                after.min(self.window.saturating_add(1))
                            };
                        }
                        carried.push((ticks, probability, delayed));
                    }
                    if !carried.is_empty() {
                        racers.push((action.identity, carried));
                    }
                }
                if !racers.is_empty() {
                    let names = racers
                        .iter()
                        .map(|(identity, _)| {
                            crate::Schedule::of(self.system, identity)
                                .map(ProductAction::Identity)
                                .map_err(|_| Error::Unsupported)
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let (choice, _) = digital_conditioned_race(DigitalConditionedRaceRequest {
                        positive_targets: Some(&mut positive),
                        system: self.system,
                        timed: self.timed,
                        claim: self.claim,
                        watch: &watch,
                        binding: self.binding.as_ref(),
                        racers: &racers,
                        caps: &self.caps,
                        scale: self.scale,
                        deadline: self.window,
                        limits: self.limits,
                        cancel: self.cancel,
                        meter: self.meter,
                        storage: self.storage,
                        reached: &mut captured,
                        pending: &mut queue,
                        key_of: &|state, work: &mut window::Arithmetic<'_>| {
                            digital_key(
                                self.system,
                                self.timed,
                                self.binding.as_ref(),
                                state,
                                &self.caps,
                                self.scale,
                                self.window,
                                Some(&mut *work),
                            )
                        },
                    })?;
                    if !choice.is_empty() {
                        kernels.push((names, choice));
                    }
                }
            }
            let no_race = kernels.is_empty();
            for (names, kernel) in kernels {
                let Some(name) = names.first().cloned() else {
                    return Err(Error::Malformed);
                };
                let mut edges = Vec::new();
                let mut positive_targets = BTreeSet::new();
                for edge in kernel {
                    self.scalar(&edge.probability)?;
                    let state = captured.get(&edge.target).ok_or(Error::Malformed)?;
                    let position = self.given_position(state, &current, source)?;
                    self.fixed(&position.state)?;
                    let target = self.admit(&mut graph, &mut indices, position, source)?;
                    if positive.contains(&edge.target) {
                        positive_targets.insert(target);
                    }
                    merge(&mut edges, target, edge.probability);
                }
                if edges.iter().fold(zero(), |p, (_, q)| p.add(q)) != one() {
                    return Err(Error::Malformed);
                }
                self.push(
                    &mut graph,
                    at,
                    Action {
                        name,
                        aliases: names,
                        edges,
                        tick: false,
                        positive_targets,
                    },
                )?;
            }
            let idle = no_race
                && current.pending.is_empty()
                && self
                    .timed
                    .admissible_delays(&concrete)
                    .map_err(|_| Error::Unsupported)?
                    .upper()
                    .is_none();
            if (source && idle)
                || (!source && (idle || locks.contains(&self.model_projection(&current)?)))
            {
                let target = self.admit(
                    &mut graph,
                    &mut indices,
                    Position {
                        tail: true,
                        ..current
                    },
                    source,
                )?;
                self.push(
                    &mut graph,
                    at,
                    Action {
                        name: ProductAction::EnterIdleTail,
                        aliases: Vec::new(),
                        edges: vec![(target, one())],
                        tick: false,
                        positive_targets: BTreeSet::new(),
                    },
                )?;
            }
            at += 1;
        }
        Ok(graph)
    }
}

fn merge(edges: &mut Distribution, target: usize, probability: Rational) {
    if let Some(edge) = edges.iter_mut().find(|edge| edge.0 == target) {
        edge.1 = edge.1.add(&probability);
    } else {
        edges.push((target, probability));
    }
}

/// Iterative Kosaraju decomposition, with every traversed edge metered.
fn scc(
    ctx: &mut Context<'_, '_, '_>,
    allowed: &BTreeSet<usize>,
    adjacency: &[Vec<usize>],
) -> Result<Vec<BTreeSet<usize>>, Error> {
    let mut reverse = vec![Vec::new(); adjacency.len()];
    for from in allowed {
        for to in &adjacency[*from] {
            ctx.work(1)?;
            if allowed.contains(to) {
                reverse[*to].push(*from);
            }
        }
    }
    let selected: Vec<_> = (0..adjacency.len())
        .map(|state| allowed.contains(&state))
        .collect();
    let mut account = |event| match event {
        ComponentVisit::OrderStep | ComponentVisit::AssignmentEdge => ctx.work(1),
        ComponentVisit::OrderRoot
        | ComponentVisit::OrderNode
        | ComponentVisit::AssignmentRoot
        | ComponentVisit::AssignmentNode
        | ComponentVisit::TarjanStep => Ok(()),
    };
    let (_, components) = crate::certificate::scc::component_assignment_with_visits(
        adjacency,
        &reverse,
        Some(&selected),
        &mut account,
        || Error::Malformed,
    )?;
    Ok(components
        .into_iter()
        .map(|component| component.into_iter().collect())
        .collect())
}

fn internal(action: &Action, members: &BTreeSet<usize>) -> bool {
    !action.edges.is_empty()
        && action
            .edges
            .iter()
            .all(|(to, p)| p.is_zero() || members.contains(to))
}

#[implements("FR-877-AC-14", "FR-877-AC-15", "FR-877-AC-16", "FR-877-AC-18")]
fn mecs(
    ctx: &mut Context<'_, '_, '_>,
    graph: &Network,
    initial: BTreeSet<usize>,
) -> Result<Vec<BTreeSet<usize>>, Error> {
    let mut pending = vec![initial];
    let mut answer = Vec::new();
    while let Some(mut members) = pending.pop() {
        loop {
            ctx.work(members.len())?;
            let retained = members
                .iter()
                .copied()
                .filter(|at| {
                    graph.actions[*at]
                        .iter()
                        .any(|action| internal(action, &members))
                })
                .collect::<BTreeSet<_>>();
            if retained == members {
                break;
            }
            members = retained;
        }
        if members.is_empty() {
            continue;
        }
        let mut adjacency = vec![Vec::new(); graph.positions.len()];
        for at in &members {
            for action in &graph.actions[*at] {
                if internal(action, &members) {
                    adjacency[*at].extend(
                        action
                            .edges
                            .iter()
                            .filter(|(_, p)| !p.is_zero())
                            .map(|(to, _)| *to),
                    );
                }
            }
        }
        let components = scc(ctx, &members, &adjacency)?;
        if components.len() == 1 {
            answer.push(members);
        } else {
            pending.extend(components);
        }
    }
    Ok(answer)
}

#[implements("FR-877-AC-12", "FR-877-AC-17")]
fn source_locks(
    ctx: &mut Context<'_, '_, '_>,
    source: &Network,
) -> Result<BTreeSet<Vec<u8>>, Error> {
    let evaluated = mixed::evaluation(ctx, source)?;
    let source = evaluated.as_ref();
    let public = mixed::public_states(source);
    let all = (0..source.positions.len()).collect::<BTreeSet<_>>();
    let adjacency = source
        .actions
        .iter()
        .map(|actions| {
            actions
                .iter()
                .flat_map(|a| {
                    a.edges
                        .iter()
                        .filter(|(_, p)| !p.is_zero())
                        .map(|(to, _)| *to)
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let components = scc(ctx, &all, &adjacency)?;
    let mut divergent = BTreeSet::new();
    for members in components {
        if members.iter().any(|at| {
            source.actions[*at].iter().any(|a| {
                (a.tick && a.edges.iter().any(|(to, _)| members.contains(to)))
                    || !a.positive_targets.is_disjoint(&members)
            })
        }) {
            divergent.extend(members);
        }
    }
    loop {
        let before = divergent.len();
        for (at, edges) in adjacency.iter().enumerate() {
            ctx.work(1)?;
            if edges.iter().any(|to| divergent.contains(to)) {
                divergent.insert(at);
            }
        }
        if before == divergent.len() {
            break;
        }
    }
    let mut locks = BTreeSet::new();
    for (at, position) in source.positions.iter().enumerate() {
        if public.contains(&at)
            && (ctx.delays == DelayClass::Given
                || position.region.place(ctx.caps.len()) == Some(ClockPlace::Integer(0)))
            && !divergent.contains(&at)
        {
            if ctx.query.is_none() {
                ctx.retain(128)?;
            }
            locks.insert(ctx.model_projection(position)?);
        }
    }
    Ok(locks)
}

#[implements("FR-877-AC-16", "FR-877-AC-18")]
fn inactive_stay(
    ctx: &mut Context<'_, '_, '_>,
    graph: &Network,
    members: &BTreeSet<usize>,
    source: &Network,
) -> Result<bool, Error> {
    if members
        .iter()
        .any(|at| graph.positions[*at].phase != Measure::Inactive)
    {
        return Ok(false);
    }
    if ctx.route == TimedProbabilityRoute::Digital || ctx.delays == DelayClass::Given {
        // Every such internal edge advances a whole base unit. Mixing all
        // internal actions in this finite MEC visits it infinitely often.
        return Ok(members.iter().any(|at| {
            graph.actions[*at].iter().any(|action| {
                (action.name == ProductAction::UnitDelay
                    || !action.positive_targets.is_disjoint(members))
                    && internal(action, members)
            })
        }));
    }
    let projections = members
        .iter()
        .map(|at| ctx.model_projection(&graph.positions[*at]))
        .collect::<Result<BTreeSet<_>, _>>()?;
    let mut allowed = BTreeSet::new();
    for (at, position) in source.positions.iter().enumerate() {
        ctx.work(1)?;
        if projections.contains(&ctx.model_projection(position)?) {
            allowed.insert(at);
        }
    }
    let components = mecs(ctx, source, allowed.clone())?;
    let mut targets = BTreeSet::new();
    let mut accepting = Vec::new();
    for component in components {
        if component.iter().any(|at| {
            source.actions[*at]
                .iter()
                .any(|a| a.tick && internal(a, &component))
        }) {
            targets.extend(component.iter().copied());
            accepting.push(component);
        }
    }
    let mut winning = allowed;
    loop {
        let mut reached = targets
            .intersection(&winning)
            .copied()
            .collect::<BTreeSet<_>>();
        loop {
            let before = reached.len();
            for at in &winning {
                ctx.work(1)?;
                if source.actions[*at].iter().any(|a| {
                    internal(a, &winning)
                        && a.edges
                            .iter()
                            .any(|(to, p)| !p.is_zero() && reached.contains(to))
                }) {
                    reached.insert(*at);
                }
            }
            if before == reached.len() {
                break;
            }
        }
        if reached == winning {
            break;
        }
        winning = reached;
    }
    let public = mixed::public_states(source);
    if !winning.iter().any(|at| {
        public.contains(at)
            && source.positions[*at].region.places().last() == Some(&ClockPlace::Integer(0))
    }) {
        return Ok(false);
    }
    // Construct the finite controller. Before the target, select a fully
    // internal action with a positive rank descent. In an accepting MEC,
    // mix all its internal actions with equal positive rational weight.
    let mut rank = targets
        .intersection(&winning)
        .map(|at| (*at, 0_usize))
        .collect::<BTreeMap<_, _>>();
    loop {
        let before = rank.len();
        for at in &winning {
            ctx.work(1)?;
            if rank.contains_key(at) {
                continue;
            }
            if let Some(distance) = source.actions[*at]
                .iter()
                .filter(|a| internal(a, &winning))
                .flat_map(|a| {
                    a.edges
                        .iter()
                        .filter(|(_, p)| !p.is_zero())
                        .filter_map(|(to, _)| rank.get(to).copied())
                })
                .min()
            {
                rank.insert(*at, distance.checked_add(1).ok_or(Error::Unsupported)?);
            }
        }
        if before == rank.len() {
            break;
        }
    }
    if rank.len() != winning.len() {
        return Err(Error::Unsupported);
    }
    let mut controller = vec![Vec::new(); source.positions.len()];
    let mut tick_edges = BTreeSet::new();
    for at in &winning {
        let selected = if let Some(component) = accepting.iter().find(|c| c.contains(at)) {
            source.actions[*at]
                .iter()
                .filter(|a| internal(a, component))
                .collect::<Vec<_>>()
        } else {
            source.actions[*at]
                .iter()
                .find(|a| {
                    internal(a, &winning)
                        && a.edges.iter().any(|(to, p)| {
                            !p.is_zero() && rank.get(to).is_some_and(|r| *r < rank[at])
                        })
                })
                .into_iter()
                .collect()
        };
        if selected.is_empty() {
            return Err(Error::Unsupported);
        }
        for action in selected {
            ctx.work(action.edges.len())?;
            for (to, p) in &action.edges {
                if !p.is_zero() {
                    controller[*at].push(*to);
                    if action.tick {
                        tick_edges.insert((*at, *to));
                    }
                }
            }
        }
    }
    // Every bottom class of this particular controller must tick, rather
    // than merely lie somewhere in the existential winning set.
    for component in scc(ctx, &winning, &controller)? {
        let bottom = component
            .iter()
            .all(|at| controller[*at].iter().all(|to| component.contains(to)));
        if bottom
            && !tick_edges
                .iter()
                .any(|(from, to)| component.contains(from) && component.contains(to))
        {
            return Err(Error::Unsupported);
        }
    }
    Ok(true)
}

struct QuotientChoice {
    edges: Distribution,
    recipe: Option<(usize, usize)>,
}
struct QuotientNode {
    members: Vec<usize>,
    reward: Option<Rational>,
    choices: Vec<QuotientChoice>,
    activated: bool,
}
struct Quotient {
    nodes: Vec<QuotientNode>,
    of: Vec<usize>,
    initials: Vec<usize>,
}

#[implements("FR-877-AC-14", "FR-877-AC-18")]
fn normalized_exit(
    edges: &[(usize, Rational)],
    of: &[usize],
    component: Option<usize>,
) -> Result<Option<Distribution>, Error> {
    let mut outside = zero();
    let mut result = Vec::new();
    for (to, probability) in edges {
        let target = *of.get(*to).ok_or(Error::Malformed)?;
        if Some(target) == component {
            continue;
        }
        outside = outside.add(probability);
        merge(&mut result, target, probability.clone());
    }
    if outside.is_zero() {
        return Ok(None);
    }
    for (_, probability) in &mut result {
        *probability = probability.div(&outside).ok_or(Error::Unsupported)?;
    }
    Ok(Some(result))
}

#[implements("FR-877-AC-14", "FR-877-AC-15", "FR-877-AC-16", "FR-877-AC-18")]
fn quotient(
    ctx: &mut Context<'_, '_, '_>,
    graph: &Network,
    source: &Network,
) -> Result<Quotient, Error> {
    let public_len = graph.positions.len();
    let evaluated_graph = mixed::evaluation(ctx, graph)?;
    let evaluated_source = mixed::evaluation(ctx, source)?;
    let graph = evaluated_graph.as_ref();
    let source = evaluated_source.as_ref();
    let components = mecs(
        ctx,
        graph,
        (0..graph.positions.len())
            .filter(|at| graph.rewards[*at].is_none())
            .collect(),
    )?;
    let mut nodes = Vec::new();
    let mut of = vec![usize::MAX; graph.positions.len()];
    let mut component_flags = Vec::new();
    for component in components {
        let stay = inactive_stay(ctx, graph, &component, source)?;
        let index = nodes.len();
        for at in &component {
            of[*at] = index;
        }
        nodes.push(QuotientNode {
            members: component.into_iter().collect(),
            reward: None,
            choices: Vec::new(),
            activated: false,
        });
        component_flags.push(Some(stay));
    }
    for (at, quotient) in of.iter_mut().enumerate() {
        if *quotient == usize::MAX {
            *quotient = nodes.len();
            nodes.push(QuotientNode {
                members: vec![at],
                reward: graph.rewards[at].as_ref().map(|r| r.0.clone()),
                choices: Vec::new(),
                activated: false,
            });
            component_flags.push(None);
        }
    }
    let zero_node = nodes.len();
    nodes.push(QuotientNode {
        members: Vec::new(),
        reward: Some(zero()),
        choices: Vec::new(),
        activated: false,
    });
    for index in 0..zero_node {
        nodes[index].activated = nodes[index]
            .members
            .iter()
            .any(|at| graph.positions[*at].phase != Measure::Inactive);
        if nodes[index].reward.is_some() {
            continue;
        }
        let is_component = component_flags[index].is_some();
        let members = nodes[index].members.clone();
        for owner in members {
            for (action_index, action) in graph.actions[owner].iter().enumerate() {
                ctx.work(action.edges.len())?;
                let Some(edges) =
                    normalized_exit(&action.edges, &of, is_component.then_some(index))?
                else {
                    continue;
                };
                for (_, probability) in &edges {
                    ctx.scalar(probability)?;
                }
                nodes[index].choices.push(QuotientChoice {
                    edges,
                    recipe: Some((owner, action_index)),
                });
            }
        }
        if component_flags[index] == Some(true) {
            nodes[index].choices.push(QuotientChoice {
                edges: vec![(zero_node, one())],
                recipe: None,
            });
        }
        if nodes[index].choices.is_empty() {
            return Err(Error::Unsupported);
        }
    }
    let mut attracted = nodes
        .iter()
        .enumerate()
        .filter_map(|(i, n)| n.reward.as_ref().map(|_| i))
        .collect::<BTreeSet<_>>();
    loop {
        let before = attracted.len();
        for (i, node) in nodes.iter().enumerate() {
            ctx.work(node.choices.len())?;
            if !node.choices.is_empty()
                && node.choices.iter().all(|a| {
                    a.edges
                        .iter()
                        .any(|(to, p)| !p.is_zero() && attracted.contains(to))
                })
            {
                attracted.insert(i);
            }
        }
        if before == attracted.len() {
            break;
        }
    }
    if attracted.len() != nodes.len() {
        return Err(Error::Unsupported);
    }
    let initials = graph.initials.iter().map(|initial| of[*initial]).collect();
    for node in &mut nodes {
        node.members.retain(|member| *member < public_len);
    }
    of.truncate(public_len);
    Ok(Quotient {
        nodes,
        of,
        initials,
    })
}

#[cfg(test)]
fn expectation(edges: &[(usize, Rational)], values: &[Rational]) -> Rational {
    edges.iter().fold(zero(), |value, (to, probability)| {
        value.add(&probability.mul(&values[*to]))
    })
}

/// Exact elimination of the selected absorbing chain, including signed rewards.
#[implements("FR-877-AC-14", "FR-877-AC-18")]
fn solve(
    ctx: &mut Context<'_, '_, '_>,
    q: &Quotient,
    policy: &[usize],
    reached: &BTreeSet<usize>,
    terminal: impl Fn(usize, &QuotientNode) -> Rational,
) -> Result<Vec<Rational>, Error> {
    let unknowns = reached
        .iter()
        .copied()
        .filter(|at| q.nodes[*at].reward.is_none())
        .collect::<Vec<_>>();
    let indices = unknowns
        .iter()
        .enumerate()
        .map(|(col, at)| (*at, col))
        .collect::<BTreeMap<_, _>>();
    let width = unknowns.len().checked_add(1).ok_or(Error::Unsupported)?;
    ctx.retain(
        unknowns
            .len()
            .saturating_mul(width)
            .saturating_mul(std::mem::size_of::<Rational>()),
    )?;
    let mut rows = Vec::new();
    for at in &unknowns {
        ctx.work(width)?;
        let mut row = vec![zero(); width];
        row[indices[at]] = one();
        let choice = q.nodes[*at]
            .choices
            .get(policy[*at])
            .ok_or(Error::Malformed)?;
        for (to, probability) in &choice.edges {
            if let Some(col) = indices.get(to) {
                row[*col] = row[*col].sub(probability);
            } else {
                row[width - 1] =
                    row[width - 1].add(&probability.mul(&terminal(*to, &q.nodes[*to])));
            }
            for cell in &row {
                ctx.scalar(cell)?;
            }
        }
        rows.push(row);
    }
    eliminate(&mut rows, |row| {
        ctx.work(width)?;
        for cell in row {
            ctx.scalar(cell)?;
        }
        Ok(())
    })?;
    let mut values = vec![zero(); q.nodes.len()];
    for at in reached {
        values[*at] = if let Some(col) = indices.get(at) {
            rows[*col][width - 1].clone()
        } else {
            terminal(*at, &q.nodes[*at])
        };
        ctx.scalar(&values[*at])?;
    }
    Ok(values)
}

#[implements("FR-877-AC-14", "FR-877-AC-18")]
fn eliminate(
    rows: &mut [Vec<Rational>],
    mut charge: impl FnMut(&[Rational]) -> Result<(), Error>,
) -> Result<(), Error> {
    let width = rows.len().checked_add(1).ok_or(Error::Unsupported)?;
    if rows.iter().any(|row| row.len() != width) {
        return Err(Error::Malformed);
    }
    for col in 0..rows.len() {
        let pivot = (col..rows.len())
            .find(|at| !rows[*at][col].is_zero())
            .ok_or(Error::Unsupported)?;
        rows.swap(pivot, col);
        let divisor = rows[col][col].clone();
        let normalized = rows[col]
            .iter()
            .map(|v| v.div(&divisor).ok_or(Error::Unsupported))
            .collect::<Result<Vec<_>, _>>()?;
        for (at, row) in rows.iter_mut().enumerate() {
            if at == col || row[col].is_zero() {
                continue;
            }
            let factor = row[col].clone();
            for (cell, p) in row.iter_mut().zip(&normalized) {
                *cell = cell.sub(&factor.mul(p));
            }
            charge(row)?;
        }
        charge(&normalized)?;
        rows[col] = normalized;
    }
    Ok(())
}

#[implements("FR-877-AC-7", "FR-877-AC-10", "FR-877-AC-12", "FR-877-AC-17")]
#[allow(
    clippy::too_many_arguments,
    reason = "bind checked inputs and the caller's independent accounting scope"
)]
fn build<'a, 'm, 's>(
    system: &'a ModelSystem<'m>,
    timed: &'a TimedSystem<'s, 'm>,
    claim: &'a CheckedProbabilisticClaim,
    scale: u64,
    route: TimedProbabilityRoute,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'a>,
    storage: &'a mut u64,
) -> Result<(Context<'a, 'm, 's>, Network, Quotient), Error> {
    if !eligible(system, timed, claim) {
        return Err(Error::Unsupported);
    }
    let query = super::query(claim).ok_or(Error::Unsupported)?;
    if query.from.clock_parts().is_some() || query.until.clock_parts().is_some() {
        return Err(Error::Unsupported);
    }
    let caps = place_caps(timed, scale)?;
    let window = time_units(&query.within, scale).ok_or(Error::Unsupported)?;
    window.checked_add(1).ok_or(Error::Unsupported)?;
    check_scalar(&query.q, limits)?;
    let compared = super::threshold(&query.bound);
    let threshold_negative = compared.numerator().is_negative();
    let threshold = if threshold_negative {
        0
    } else if *compared > query.within {
        window.checked_add(1).ok_or(Error::Unsupported)?
    } else {
        time_units(compared, scale).ok_or(Error::Unsupported)?
    };
    let binding = claim_binding(system, claim)?.map(|b| b.reference);
    let delays = super::super::admission::delays_of(system, claim)?;
    let mut ctx = Context {
        system,
        timed,
        query: Some(query),
        claim,
        binding,
        scale,
        route,
        delays,
        caps,
        window,
        threshold,
        threshold_negative,
        limits,
        cancel,
        meter,
        storage,
        edges: 0,
        source_clock_identities: Vec::new(),
    };
    let source = ctx.enumerate(true, &BTreeSet::new())?;
    let locks = source_locks(&mut ctx, &source)?;
    let graph = ctx.enumerate(false, &locks)?;
    let quotient = quotient(&mut ctx, &graph, &source)?;
    Ok((ctx, graph, quotient))
}

#[string_edge]
#[implements(
    "FR-877-AC-1",
    "FR-877-AC-3",
    "FR-877-AC-4",
    "FR-877-AC-5",
    "FR-877-AC-6",
    "FR-877-AC-7",
    "FR-877-AC-8",
    "FR-877-AC-9",
    "FR-877-AC-11",
    "FR-877-AC-15",
    "FR-877-AC-16",
    "FR-877-AC-18"
)]
#[allow(clippy::too_many_arguments)]
#[implements("FR-877-AC-19")]
pub(super) fn check(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    bytes: &[u8],
    document: ProbabilityCertificateDocument,
    scale: u64,
    route: TimedProbabilityRoute,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<ExactProbabilityCertificateCheck, Error> {
    let (mut ctx, graph, q) = build(
        system, timed, claim, scale, route, limits, cancel, meter, storage,
    )?;
    let maximum = matches!(ctx.query()?.bound, Bound::AtLeast(_));
    if document.optimization != objective(claim, maximum, &graph) {
        return Err(Error::OptimizationMismatch);
    }
    ctx.retain(bytes.len())?;
    let upper_kind = {
        // The typed value document omits its already admitted wire kind.
        // Reuse the closed wire reader, as counterpart replay does, so an
        // exact maximum is never treated as an upper-bound certificate.
        let wire: super::super::super::WireDocument =
            serde_json::from_slice(bytes).map_err(|_| Error::Malformed)?;
        wire.kind == "upper"
    };
    let activated = graph.positions.iter().any(|p| p.phase != Measure::Inactive);
    if !activated {
        if document.values.is_empty() && document.targets.is_empty() && document.ranking.is_empty()
        {
            return Ok(ExactProbabilityCertificateCheck::AcceptedVacuous(
                ProbabilityValueFreeAcceptance {
                    document: bytes.into(),
                    side: if matches!(ctx.query()?.bound, Bound::AtLeast(_)) {
                        ProbabilityBoundSide::AtLeast
                    } else {
                        ProbabilityBoundSide::AtMost
                    },
                },
            ));
        }
        return Ok(rejected(
            ProbabilityCertificateRule::InequalityFails,
            graph.keys[0].clone(),
        ));
    }
    if document.values.is_empty() && document.ranking.is_empty() {
        return Ok(rejected(
            ProbabilityCertificateRule::InequalityFails,
            graph.keys[0].clone(),
        ));
    }
    if !document.ranking.is_empty() || document.policy.is_some() {
        return Err(Error::ObjectiveMismatch);
    }
    let expected_targets = graph
        .rewards
        .iter()
        .enumerate()
        .filter_map(|(at, r)| r.as_ref().filter(|r| r.1).map(|_| graph.keys[at].clone()))
        .collect::<BTreeSet<_>>();
    if document.targets.iter().cloned().collect::<BTreeSet<_>>() != expected_targets {
        return Err(Error::ObjectiveMismatch);
    }
    let values = document
        .values
        .iter()
        .map(|row| (row.state.clone(), row.value.clone()))
        .collect::<BTreeMap<_, _>>();
    if values.len() != graph.keys.len() || graph.keys.iter().any(|k| !values.contains_key(k)) {
        return Ok(rejected(
            ProbabilityCertificateRule::Malformed,
            graph.keys[0].clone(),
        ));
    }
    let mut reduced = vec![zero(); q.nodes.len()];
    for (at, node) in q.nodes.iter().enumerate() {
        if let Some(first) = node.members.first() {
            reduced[at] = values[&graph.keys[*first]].clone();
        }
        if node
            .members
            .iter()
            .any(|member| values[&graph.keys[*member]] != reduced[at])
        {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                graph.keys[node.members[0]].clone(),
            ));
        }
        ctx.scalar(&reduced[at])?;
    }
    mixed::private_values(&mut ctx, &q, &mut reduced, maximum)?;
    for (at, node) in q.nodes.iter().enumerate() {
        ctx.work(node.choices.len())?;
        let expected = if let Some(reward) = &node.reward {
            reward.clone()
        } else {
            let each = node
                .choices
                .iter()
                .map(|a| ctx.expected(&a.edges, &reduced))
                .collect::<Result<Vec<_>, _>>()?
                .into_iter();
            if maximum { each.max() } else { each.min() }.ok_or(Error::Unsupported)?
        };
        let sound = if maximum && upper_kind {
            reduced[at] >= expected
        } else {
            reduced[at] == expected
        };
        if !sound {
            let locus = node.members.first().copied().unwrap_or(0);
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                graph.keys[locus].clone(),
            ));
        }
    }
    let initial_quotient = q
        .initials
        .iter()
        .copied()
        .reduce(|left, right| {
            if (maximum && reduced[left] >= reduced[right])
                || (!maximum && reduced[left] <= reduced[right])
            {
                left
            } else {
                right
            }
        })
        .ok_or(Error::Unsupported)?;
    let initial_root = graph
        .initials
        .iter()
        .copied()
        .find(|root| q.of[*root] == initial_quotient)
        .ok_or(Error::Malformed)?;
    let initial = &reduced[initial_quotient];
    let mut accepted = if maximum {
        *initial < zero()
    } else {
        *initial >= zero()
    };
    if maximum && initial.is_zero() {
        let full_values = graph
            .keys
            .iter()
            .map(|key| values[key].clone())
            .collect::<Vec<_>>();
        let mut reached = graph.initials.iter().copied().collect::<BTreeSet<_>>();
        let mut layer = reached.clone();
        accepted = true;
        while !layer.is_empty() {
            ctx.work(layer.len())?;
            if let Some(locus) = layer
                .iter()
                .copied()
                .filter(|at| graph.positions[*at].phase != Measure::Inactive)
                .min_by(|a, b| graph.keys[*a].cmp(&graph.keys[*b]))
            {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    graph.keys[locus].clone(),
                ));
            }
            let mut next = BTreeSet::new();
            for at in layer {
                for selected in mixed::attaining_actions(
                    &mut ctx,
                    &graph.actions[at],
                    &full_values,
                    maximum,
                    &full_values[at],
                )? {
                    for (to, p) in &graph.actions[at][selected].edges {
                        if !p.is_zero() && reached.insert(*to) {
                            next.insert(*to);
                        }
                    }
                }
            }
            layer = next;
        }
    }
    if !accepted {
        return Ok(rejected(
            ProbabilityCertificateRule::ThresholdMissed,
            graph.keys[initial_root].clone(),
        ));
    }
    Ok(ExactProbabilityCertificateCheck::Accepted(
        Box::new(ExactProbabilityAcceptance {
            initial_values: None,
            bound: None,
            policy: Vec::new(),
            document: Some(bytes.into()),
            value: initial.clone(),
            certificate: ExactProbabilityCertificate {
                values: document.values,
            },
            side: if maximum {
                ProbabilityBoundSide::AtMost
            } else {
                ProbabilityBoundSide::AtLeast
            },
        }),
    ))
}

#[string_edge]
#[implements("FR-877-AC-14", "FR-877-AC-18")]
#[implements("FR-877-AC-19")]
#[implements("FR-203-AC-27")]
pub(in super::super) fn replay_subsystem(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &crate::ProbabilisticCounterexample,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<crate::ProbabilityWitnessReplay, crate::ProbabilityWitnessError> {
    use crate::{
        ProbabilisticSchedulerChoice, ProbabilityWitnessError as WitnessError,
        ProbabilityWitnessReplay as Replay,
    };
    if !witness.paths.is_empty() {
        return Err(WitnessError::Refused);
    }
    let subsystem = witness.subsystem.as_ref().ok_or(WitnessError::Refused)?;
    let timed =
        TimedSystem::for_subject(system, claim.subject()).map_err(|_| Error::Unsupported)?;
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&document_limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = work.unwrap_or(&own_check);
    let mut storage = 0;
    let document = super::super::super::read_document_profile(
        subsystem.as_bytes(),
        document_limits,
        cancel,
        meter,
        false,
        None,
        &mut storage,
        None,
    )?;
    reserve_storage(&mut storage, subsystem.as_bytes().len(), document_limits)?;
    let exact_kind = {
        let wire: super::super::super::WireDocument =
            serde_json::from_slice(subsystem.as_bytes()).map_err(|_| Error::Malformed)?;
        wire.kind == "exact"
    };
    if !exact_kind
        || document.cyclic_dtmc
        || document.event.is_some()
        || !document.failures.is_empty()
        || document.reward.is_some()
    {
        return Err(WitnessError::Refused);
    }
    let route =
        super::super::admission::certificate_route(system, &timed, claim, document_limits, cancel)?;
    let scale = certificate_scale(system, &timed, claim, route)?;
    let maximum = matches!(
        super::query(claim).ok_or(WitnessError::Refused)?.bound,
        Bound::AtLeast(_)
    );
    let objective = document.timed.as_ref().ok_or(WitnessError::Refused)?;
    if objective.route != route
        || objective.form != TimedProbabilityForm::ElapsedQuantile
        || objective.unit != *timed.source().unit_node()
        || objective.scale != scale
        || objective.chain.is_some()
        || document.identity != witness.item
        || !document.ranking.is_empty()
        || document.policy.is_some()
    {
        return Err(WitnessError::Refused);
    }
    let (mut ctx, graph, q) = build(
        system,
        &timed,
        claim,
        scale,
        route,
        document_limits,
        cancel,
        meter,
        &mut storage,
    )?;
    if document.optimization != self::objective(claim, maximum, &graph) {
        return Err(WitnessError::Refused);
    }
    let root = graph
        .initials
        .iter()
        .copied()
        .find(|root| graph.keys[*root] == witness.initial_key)
        .ok_or(WitnessError::Refused)?;
    if witness.binding != ctx.binding
        || ctx.discrete(&witness.initial)? != ctx.discrete(&graph.positions[root].state)?
        || witness.initial.anchor() != graph.positions[root].state.anchor()
        || witness.initial.reached_by() != graph.positions[root].state.reached_by()
    {
        return Err(WitnessError::Refused);
    }
    if ctx.delays == DelayClass::Mixed {
        return mixed::replay_policy(&mut ctx, &graph, &q, root, witness, &document, maximum);
    }
    let key_indices = graph
        .keys
        .iter()
        .enumerate()
        .map(|(at, key)| (key, at))
        .collect::<BTreeMap<_, _>>();
    let mut rows = BTreeMap::new();
    let mut previous = None;
    for (key, offered) in &witness.scheduler {
        ctx.work(1)?;
        if previous.is_some_and(|old| old >= key) {
            return Err(WitnessError::Refused);
        }
        previous = Some(key);
        let ProbabilisticSchedulerChoice::Deterministic(action) = offered else {
            return Err(WitnessError::Refused);
        };
        let owner = *key_indices.get(key).ok_or(WitnessError::Refused)?;
        if graph.rewards[owner].is_some() {
            return Err(WitnessError::Refused);
        }
        let group = q.of[owner];
        let matches = q.nodes[group]
            .choices
            .iter()
            .enumerate()
            .filter_map(|(at, choice)| {
                choice
                    .recipe
                    .filter(|(member, index)| {
                        *member == owner
                            && (graph.actions[*member][*index].name == *action
                                || graph.actions[*member][*index].aliases.contains(action))
                    })
                    .map(|_| at)
            })
            .collect::<Vec<_>>();
        let Some(first) = matches.first().copied() else {
            return Err(WitnessError::Refused);
        };
        let (first_owner, first_action) = q.nodes[group].choices[first]
            .recipe
            .ok_or(WitnessError::Refused)?;
        // Normalization can erase different retry probabilities. An offered
        // name must identify one full original kernel before that operation.
        if matches.iter().any(|at| {
            let choice = &q.nodes[group].choices[*at];
            choice.recipe.is_none_or(|(member, action)| {
                graph.actions[member][action].edges
                    != graph.actions[first_owner][first_action].edges
            }) || choice.edges != q.nodes[group].choices[first].edges
        }) || rows.insert(group, first).is_some()
        {
            return Err(WitnessError::Refused);
        }
    }
    let mut policy = vec![0; q.nodes.len()];
    let initial_quotient = q.of[root];
    let mut reached = BTreeSet::from([initial_quotient]);
    let mut pending = vec![initial_quotient];
    let mut used = BTreeSet::new();
    while let Some(at) = pending.pop() {
        ctx.work(1)?;
        if q.nodes[at].reward.is_some() {
            continue;
        }
        policy[at] = if let Some(choice) = rows.get(&at) {
            used.insert(at);
            *choice
        } else {
            q.nodes[at]
                .choices
                .iter()
                .position(|a| a.recipe.is_none())
                .ok_or(WitnessError::Refused)?
        };
        for (to, p) in &q.nodes[at].choices[policy[at]].edges {
            if !p.is_zero() && reached.insert(*to) {
                pending.push(*to);
            }
        }
    }
    if used.len() != rows.len() {
        return Err(WitnessError::Refused);
    }
    let values = solve(&mut ctx, &q, &policy, &reached, |_, node| {
        node.reward.clone().unwrap_or_else(zero)
    })?;
    let expected = reached
        .iter()
        .flat_map(|at| {
            q.nodes[*at]
                .members
                .iter()
                .map(|member| (graph.keys[*member].clone(), values[*at].clone()))
        })
        .collect::<BTreeMap<_, _>>();
    if document.values.len() != expected.len()
        || document
            .values
            .iter()
            .any(|row| expected.get(&row.state) != Some(&row.value))
    {
        return Ok(Replay::Parity);
    }
    let targets = reached
        .iter()
        .flat_map(|at| &q.nodes[*at].members)
        .filter(|member| graph.rewards[**member].as_ref().is_some_and(|r| r.1))
        .map(|member| graph.keys[*member].clone())
        .collect::<BTreeSet<_>>();
    if document.targets.iter().cloned().collect::<BTreeSet<_>>() != targets {
        return Ok(Replay::Parity);
    }
    let activation = solve(&mut ctx, &q, &policy, &reached, |_, node| {
        if node.activated {
            one()
        } else {
            zero()
        }
    })?;
    if if maximum {
        values[initial_quotient] < zero() || activation[initial_quotient].is_zero()
    } else {
        values[initial_quotient] >= zero()
    } {
        return Ok(Replay::Parity);
    }
    let violating = solve(&mut ctx, &q, &policy, &reached, |_, node| {
        if node.members.first().is_some_and(|member| {
            graph.positions[*member].phase != Measure::Inactive
                && graph.rewards[*member]
                    .as_ref()
                    .is_some_and(|r| r.1 == maximum)
        }) {
            one()
        } else {
            zero()
        }
    })?;
    poll(cancel)?;
    Ok(Replay::Reproduced(Box::new(
        crate::ReproducedProbabilityWitness::reproduced(
            witness.clone(),
            violating[initial_quotient].clone(),
        ),
    )))
}

#[derive(Clone)]
struct Thread {
    timed: TimedState,
    elapsed: Option<Rational>,
    phase: Measure,
    node: usize,
}

impl Context<'_, '_, '_> {
    #[implements("FR-877-AC-9", "FR-877-AC-13")]
    fn thread_position(&self, thread: &Thread, tail: bool) -> Result<Position, Error> {
        let mut values = thread.timed.clocks().values().to_vec();
        if let Some(elapsed) = &thread.elapsed {
            values.push(elapsed.clone());
        }
        Ok(Position {
            state: thread.timed.discrete().clone(),
            region: self.region(&values, &self.caps_for(thread.phase, false))?,
            phase: thread.phase,
            tail,
            pending: Vec::new(),
        })
    }

    #[implements("FR-877-AC-9", "FR-877-AC-13")]
    fn recorded(
        &self,
        thread: &Thread,
        step: &crate::ProbabilityWitnessStep,
        key: &ProbabilityProductKey,
    ) -> Result<bool, Error> {
        Ok(step.post_key == *key
            && step.post.anchor() == thread.timed.discrete().anchor()
            && step.post.reached_by() == thread.timed.discrete().reached_by()
            && self.discrete(&step.post)? == self.discrete(thread.timed.discrete())?)
    }
}

/// Bind finite evidence to its offered deterministic full-product policy.
#[implements("FR-877-AC-9", "FR-202-AC-2", "FR-202-AC-10", "FR-202-AC-15")]
fn finite_scheduler<'a>(
    ctx: &mut Context<'_, '_, '_>,
    graph: &Network,
    keys: &BTreeMap<&ProbabilityProductKey, usize>,
    rows: &'a [(ProbabilityProductKey, crate::ProbabilisticSchedulerChoice)],
) -> Result<BTreeMap<usize, &'a ProductAction>, crate::ProbabilityWitnessError> {
    use crate::{ProbabilisticSchedulerChoice, ProbabilityWitnessError as WError};
    // The lookup and the replay's used-key set borrow all variable payloads.
    ctx.retain(rows.len().saturating_mul(128))?;
    let mut previous = None;
    let mut scheduler = BTreeMap::new();
    for (key, offered) in rows {
        ctx.work(1)?;
        if previous.is_some_and(|old| old >= key) {
            return Err(WError::Refused);
        }
        previous = Some(key);
        let ProbabilisticSchedulerChoice::Deterministic(action) = offered else {
            return Err(WError::Refused);
        };
        let owner = *keys.get(key).ok_or(WError::Refused)?;
        if graph.rewards[owner].is_some() {
            return Err(WError::Refused);
        }
        if ctx.delays == DelayClass::Mixed {
            mixed::selected_action(ctx, &graph.actions[owner], action)?;
            if scheduler.insert(owner, action).is_some() {
                return Err(WError::Refused);
            }
            continue;
        }
        let kind = match ctx.claim.scheduler() {
            filament_checked::model::probabilistic::ProbScheduler::Every => matches!(
                action,
                ProductAction::Identity(_)
                    | ProductAction::UnitDelay
                    | ProductAction::EnterIdleTail
            ),
            // The policy selects the weighted kernel, not one of its
            // randomly selected semantic operation identities.
            filament_checked::model::probabilistic::ProbScheduler::Workload(_) => matches!(
                action,
                ProductAction::WorkloadResolve { .. }
                    | ProductAction::UnitDelay
                    | ProductAction::EnterIdleTail
            ),
        };
        if !kind {
            return Err(WError::Refused);
        }
        let mut kernel: Option<&Action> = None;
        for candidate in &graph.actions[owner] {
            ctx.work(1)?;
            if candidate.name != *action && !candidate.aliases.contains(action) {
                continue;
            }
            ctx.work(candidate.edges.len())?;
            if kernel.is_some_and(|first| first.edges != candidate.edges) {
                return Err(WError::Refused);
            }
            kernel = Some(candidate);
        }
        if kernel.is_none() || scheduler.insert(owner, action).is_some() {
            return Err(WError::Refused);
        }
    }
    Ok(scheduler)
}

/// Replay a complete concrete prefix tree, selecting before each random draw.
#[implements(
    "FR-877-AC-2",
    "FR-877-AC-4",
    "FR-877-AC-8",
    "FR-877-AC-9",
    "FR-877-AC-13"
)]
#[implements("FR-202-AC-2", "FR-202-AC-10", "FR-202-AC-15")]
#[implements("FR-203-AC-27")]
pub(super) fn replay_paths(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    witness: &crate::ProbabilisticCounterexample,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<crate::ProbabilityWitnessReplay, crate::ProbabilityWitnessError> {
    use crate::{ProbabilityWitnessError as WError, ProbabilityWitnessReplay as Replay};
    use fsl_eval::simulation::model::same_values;
    if witness.subsystem.is_some() || witness.paths.is_empty() {
        return Ok(Replay::Parity);
    }
    if u64::try_from(witness.paths.len()).unwrap_or(u64::MAX) > limits.max_witness_paths {
        return Err(WError::Limit {
            limit: crate::ModelCheckLimit::ExactProbMaxWitnessPaths,
            value: limits.max_witness_paths,
        });
    }
    let doc_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&doc_limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = work.unwrap_or(&own_check);
    let mut storage = 0;
    let route =
        super::super::admission::certificate_route(system, timed, claim, doc_limits, cancel)?;
    let scale = certificate_scale(system, timed, claim, route)?;
    let (mut ctx, graph, _) = build(
        system,
        timed,
        claim,
        scale,
        route,
        doc_limits,
        cancel,
        meter,
        &mut storage,
    )?;
    if ctx.delays == DelayClass::Given {
        return Ok(Replay::Parity);
    }
    let keys = graph
        .keys
        .iter()
        .enumerate()
        .map(|(at, key)| (key, at))
        .collect::<BTreeMap<_, _>>();
    let scheduler = finite_scheduler(&mut ctx, &graph, &keys, &witness.scheduler)?;
    let mut used = BTreeSet::new();
    let steps = witness.paths.iter().try_fold(0_usize, |n, p| {
        n.checked_add(p.steps.len()).ok_or(WError::Refused)
    })?;
    if steps > limits.model.limits.max_transitions {
        return Err(WError::Limit {
            limit: crate::ModelCheckLimit::ExactProbMaxTransitions,
            value: u64::try_from(limits.model.limits.max_transitions).unwrap_or(u64::MAX),
        });
    }
    ctx.retain(steps.saturating_mul(32))?;
    let root = graph
        .initials
        .iter()
        .copied()
        .find(|root| graph.keys[*root] == witness.initial_key)
        .ok_or(WError::Refused)?;
    let root_offset = graph
        .initials
        .iter()
        .position(|initial| *initial == root)
        .ok_or(WError::Refused)?;
    let initial = graph
        .initial_states
        .get(root_offset)
        .cloned()
        .ok_or(WError::Refused)?;
    if witness.binding != ctx.binding
        || ctx.discrete(&witness.initial)? != ctx.discrete(initial.discrete())?
        || witness.initial.anchor() != initial.discrete().anchor()
        || witness.initial.reached_by() != initial.discrete().reached_by()
    {
        return Ok(Replay::Parity);
    }
    if ctx.delays == DelayClass::Mixed {
        return mixed::replay_paths(&mut ctx, &graph, root, witness, &scheduler);
    }
    let first = Thread {
        timed: initial,
        elapsed: (graph.positions[root].phase != Measure::Inactive).then(zero),
        phase: graph.positions[root].phase,
        node: root,
    };
    let mut pending = vec![(
        first,
        (0..witness.paths.len())
            .map(|path| (path, 0_usize))
            .collect::<Vec<_>>(),
        one(),
    )];
    let maximum = matches!(ctx.query()?.bound, Bound::AtLeast(_));
    let mut value = zero();
    let mut activation = zero();
    let mut violating = zero();
    while let Some((current, paths, mass)) = pending.pop() {
        ctx.work(paths.len())?;
        if let Some((reward, within)) = &graph.rewards[current.node] {
            if paths.len() != 1
                || paths
                    .iter()
                    .any(|(path, offset)| *offset != witness.paths[*path].steps.len())
            {
                return Ok(Replay::Parity);
            }
            value = value.add(&mass.mul(reward));
            if current.phase != Measure::Inactive {
                activation = activation.add(&mass);
                if *within == maximum {
                    violating = violating.add(&mass);
                }
            }
            ctx.scalar(&value)?;
            ctx.scalar(&activation)?;
            ctx.scalar(&violating)?;
            continue;
        }
        let Some((first_path, offset)) = paths.first() else {
            return Ok(Replay::Parity);
        };
        let Some(step) = witness.paths[*first_path].steps.get(*offset) else {
            return Ok(Replay::Parity);
        };
        let mut next_steps = Vec::new();
        for (path, offset) in &paths {
            let Some(other) = witness.paths[*path].steps.get(*offset) else {
                return Ok(Replay::Parity);
            };
            if other.choice != step.choice
                || other.elapsed != step.elapsed
                || (matches!(step.choice, ProductAction::Identity(_))
                    && other.action != step.action)
            {
                return Ok(Replay::Parity);
            }
            next_steps.push((*path, *offset, other));
        }
        let legal = graph.actions[current.node]
            .iter()
            .filter(|a| a.name == step.choice || a.aliases.contains(&step.choice))
            .collect::<Vec<_>>();
        let Some(selected) = legal.first() else {
            return Ok(Replay::Parity);
        };
        if legal.iter().any(|a| a.edges != selected.edges) {
            return Ok(Replay::Parity);
        }
        let offered = scheduler.get(&current.node).ok_or(WError::Refused)?;
        // Reconvergent histories keep their separate draw mass, but every
        // visit to this full key obeys the same supplied policy row.
        if **offered != step.choice {
            return Ok(Replay::Parity);
        }
        used.insert(current.node);
        match &step.choice {
            ProductAction::UnitDelay | ProductAction::EnterIdleTail => {
                let tail = step.choice == ProductAction::EnterIdleTail;
                if (tail && !step.elapsed.is_zero())
                    || (!tail && step.elapsed <= zero())
                    || next_steps.iter().any(|(_, _, s)| {
                        s.action.is_some() || s.transition.is_some() || s.draw.is_some()
                    })
                {
                    return Ok(Replay::Parity);
                }
                let Some(delayed) = timed
                    .delay(&current.timed, &step.elapsed)
                    .map_err(|_| WError::Refused)?
                else {
                    return Ok(Replay::Parity);
                };
                let elapsed = current.elapsed.as_ref().map(|e| e.add(&step.elapsed));
                let within = &ctx.query()?.within;
                let phase = if !tail
                    && current.phase == Measure::Active
                    && elapsed.as_ref().is_some_and(|e| e > within)
                {
                    Measure::Censored
                } else {
                    current.phase
                };
                let mut after = Thread {
                    timed: delayed,
                    elapsed,
                    phase,
                    node: 0,
                };
                let key = ctx.key(&ctx.thread_position(&after, tail)?, false)?;
                let Some(target) = keys.get(&key).copied() else {
                    return Ok(Replay::Parity);
                };
                if selected.edges.len() != 1 || selected.edges[0] != (target, one()) {
                    return Ok(Replay::Parity);
                }
                after.node = target;
                for (_, _, offered) in &next_steps {
                    if !ctx.recorded(&after, offered, &key)? {
                        return Ok(Replay::Parity);
                    }
                }
                pending.push((
                    after,
                    paths.into_iter().map(|(p, o)| (p, o + 1)).collect(),
                    mass,
                ));
            }
            ProductAction::Identity(schedule) | ProductAction::WorkloadResolve { schedule, .. } => {
                let workload = matches!(step.choice, ProductAction::WorkloadResolve { .. });
                if !step.elapsed.is_zero() {
                    return Ok(Replay::Parity);
                }
                let actions = system
                    .actions_with_cancel(current.timed.discrete(), cancel)
                    .map_err(|_| WError::Refused)?
                    .map_err(|_| WError::Refused)?;
                let clocked = timed.steps(&current.timed).map_err(|_| WError::Refused)?;
                let mut candidates = Vec::new();
                for action in &actions {
                    if !workload && step.action.as_ref() != Some(&action.identity) {
                        continue;
                    }
                    let enabled = action
                        .draws
                        .iter()
                        .filter(|draw| draw.probability > zero())
                        .all(|draw| match draw.successors.as_slice() {
                            [(transition, post)] => clocked.iter().any(|(s, p)| {
                                s.transition() == transition
                                    && ctx.discrete(p.discrete()).ok() == ctx.discrete(post).ok()
                            }),
                            _ => false,
                        });
                    if enabled {
                        candidates.push(action);
                    }
                }
                if candidates.is_empty()
                    || (!workload
                        && (candidates.len() != 1
                            || crate::Schedule::of(system, &candidates[0].identity)
                                .map_err(|_| WError::Refused)?
                                != *schedule))
                {
                    return Ok(Replay::Parity);
                }
                let shares = if workload {
                    operation_shares(
                        &candidates
                            .iter()
                            .map(|action| {
                                Ok((
                                    action.identity.clone(),
                                    workload_weight(system, claim, &action.identity.operation)?,
                                ))
                            })
                            .collect::<Result<Vec<_>, Error>>()?,
                    )?
                } else {
                    vec![one()]
                };
                let mut covered = BTreeSet::new();
                for (action, share) in candidates.into_iter().zip(shares) {
                    for draw in action.draws.iter().filter(|draw| draw.probability > zero()) {
                        ctx.work(next_steps.len())?;
                        let [(transition, discrete_post)] = draw.successors.as_slice() else {
                            return Ok(Replay::Parity);
                        };
                        let mut matching = Vec::new();
                        for (path, offset, offered) in &next_steps {
                            if offered.action.as_ref() == Some(&action.identity)
                                && offered.transition.as_ref() == Some(transition)
                                && offered
                                    .draw
                                    .as_ref()
                                    .is_some_and(|d| same_values(d, &draw.random))
                            {
                                matching.push((*path, *offset + 1));
                                covered.insert(*path);
                            }
                        }
                        if matching.is_empty() {
                            return Ok(Replay::Parity);
                        }
                        let wanted = ctx.discrete(discrete_post)?;
                        let Some((_, post)) = clocked.iter().find(|(s, p)| {
                            s.transition() == transition
                                && ctx.discrete(p.discrete()).is_ok_and(|d| d == wanted)
                        }) else {
                            return Ok(Replay::Parity);
                        };
                        let phase = ctx.observe(post.discrete(), current.phase)?;
                        let elapsed =
                            if current.phase == Measure::Inactive && phase != Measure::Inactive {
                                Some(zero())
                            } else {
                                current.elapsed.clone()
                            };
                        let mut after = Thread {
                            timed: post.clone(),
                            elapsed,
                            phase,
                            node: 0,
                        };
                        let key = ctx.key(&ctx.thread_position(&after, false)?, false)?;
                        let Some(target) = keys.get(&key).copied() else {
                            return Ok(Replay::Parity);
                        };
                        if !selected.edges.iter().any(|(to, _)| *to == target) {
                            return Ok(Replay::Parity);
                        }
                        after.node = target;
                        for (path, offset) in &matching {
                            if !ctx.recorded(
                                &after,
                                &witness.paths[*path].steps[*offset - 1],
                                &key,
                            )? {
                                return Ok(Replay::Parity);
                            }
                        }
                        let branch_mass = mass.mul(&share).mul(&draw.probability);
                        ctx.scalar(&branch_mass)?;
                        pending.push((after, matching, branch_mass));
                    }
                }
                if covered.len() != paths.len() {
                    return Ok(Replay::Parity);
                }
            }
            _ => return Ok(Replay::Parity),
        }
    }
    if used.len() != scheduler.len() {
        return Err(WError::Refused);
    }
    if if maximum {
        value < zero() || activation.is_zero()
    } else {
        value >= zero()
    } {
        return Ok(Replay::Parity);
    }
    poll(cancel)?;
    Ok(Replay::Reproduced(Box::new(
        crate::ReproducedProbabilityWitness::reproduced(witness.clone(), violating),
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn ratio(n: i64, d: i64) -> Rational {
        Rational::new(n.into(), d.into()).expect("positive denominator")
    }

    /// Select an extremal policy on this hand model's acyclic quotient, then
    /// price that policy with the real independent signed-chain solver.
    fn skew_policy_value(
        ctx: &mut Context<'_, '_, '_>,
        quotient: &Quotient,
        maximum: bool,
    ) -> Rational {
        let mut remaining = (0..quotient.nodes.len()).collect::<BTreeSet<_>>();
        let mut policy = vec![0; quotient.nodes.len()];
        let mut values = vec![zero(); quotient.nodes.len()];
        while !remaining.is_empty() {
            ctx.work(remaining.len())
                .expect("the hand graph fits work limits");
            let ready = remaining
                .iter()
                .copied()
                .filter(|at| {
                    let node = &quotient.nodes[*at];
                    node.reward.is_some()
                        || node.choices.iter().all(|choice| {
                            choice
                                .edges
                                .iter()
                                .all(|(to, p)| p.is_zero() || !remaining.contains(to))
                        })
                })
                .collect::<Vec<_>>();
            assert!(!ready.is_empty(), "the skew hand quotient is acyclic");
            for at in ready {
                let node = &quotient.nodes[at];
                if let Some(reward) = &node.reward {
                    values[at] = reward.clone();
                } else {
                    let mut best: Option<(usize, Rational)> = None;
                    for (index, choice) in node.choices.iter().enumerate() {
                        let value = ctx
                            .expected(&choice.edges, &values)
                            .expect("exact signed hand expectation");
                        if best.as_ref().is_none_or(|(_, old)| {
                            if maximum {
                                value > *old
                            } else {
                                value < *old
                            }
                        }) {
                            best = Some((index, value));
                        }
                    }
                    let (choice, value) =
                        best.expect("each nonterminal quotient state has a choice");
                    policy[at] = choice;
                    values[at] = value;
                }
                remaining.remove(&at);
            }
        }
        let mut reached = quotient.initials.iter().copied().collect::<BTreeSet<_>>();
        let mut pending = quotient.initials.clone();
        while let Some(at) = pending.pop() {
            let node = &quotient.nodes[at];
            if node.reward.is_some() {
                continue;
            }
            for (to, p) in &node.choices[policy[at]].edges {
                if !p.is_zero() && reached.insert(*to) {
                    pending.push(*to);
                }
            }
        }
        let signed = solve(ctx, quotient, &policy, &reached, |_, node| {
            node.reward.clone().expect("chain boundary is terminal")
        })
        .expect("real checker quotient solve");
        for root in &quotient.initials {
            assert_eq!(signed[*root], values[*root]);
        }
        let activation = solve(ctx, quotient, &policy, &reached, |_, node| {
            if node.activated {
                one()
            } else {
                zero()
            }
        })
        .expect("real checker activation-mass solve");
        assert!(quotient
            .initials
            .iter()
            .all(|root| activation[*root] == one()));
        let root_value = quotient
            .initials
            .iter()
            .map(|root| &signed[*root])
            .reduce(|left, right| {
                if maximum {
                    left.max(right)
                } else {
                    left.min(right)
                }
            })
            .expect("at least one initial quotient state");
        root_value.add(&ctx.query().expect("elapsed query").q)
    }

    #[trace("FR-877-AC-7")]
    #[test]
    fn checker_skew_derives_all_six_raw_cdf_extrema() {
        use crate::timed_hand_models::{every, skew};
        let measure = "elapsed from holds(c.inflight) until holds(c.late) within 4 ms";
        let claims = [
            every("ClosedOne", &format!("quantile 0.5 of ({measure}) <= 1 ms")),
            every(
                "ClosedHalf",
                &format!("quantile 0.5 of ({measure}) <= 1.5 ms"),
            ),
            every(
                "StrictHalf",
                &format!("quantile 0.5 of ({measure}) >= 1.5 ms"),
            ),
        ]
        .concat();
        let world = skew(&claims);
        let system = world.system();
        let cancel = Cancel::new();
        for (name, bounds) in [
            ("ClosedOne", [zero(), ratio(1, 2)]),
            ("ClosedHalf", [ratio(1, 2), one()]),
            ("StrictHalf", [zero(), ratio(1, 2)]),
        ] {
            let claim = world
                .package
                .checked()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name() == name)
                .expect("the real checked quantile claim");
            let timed = TimedSystem::new(&system, &claim.subject().alias)
                .expect("the real timed subject admits");
            let limits = ProbabilityDocumentLimits::for_exact(
                &crate::ExactProbLimits::default(),
                system.meter_limits(),
            );
            let route = super::super::super::admission::certificate_route(
                &system, &timed, claim, limits, &cancel,
            )
            .expect("independent route admission");
            assert_eq!(route, TimedProbabilityRoute::Region);
            let scale =
                certificate_scale(&system, &timed, claim, route).expect("independent exact LCD");
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 0;
            let (mut ctx, _, quotient) = build(
                &system,
                &timed,
                claim,
                scale,
                route,
                limits,
                &cancel,
                meter,
                &mut storage,
            )
            .expect("real independent source/objective graphs and quotient");
            assert_eq!(ctx.query().unwrap().q, ratio(1, 2));
            // All-choice absorption is checked by build. Every reachable
            // boundary is activated, so adding q recovers a raw CDF here.
            let mut reached = quotient.initials.iter().copied().collect::<BTreeSet<_>>();
            let mut pending = quotient.initials.clone();
            while let Some(at) = pending.pop() {
                let node = &quotient.nodes[at];
                if node.reward.is_some() {
                    assert!(node.activated, "{name}: every admissible policy activates");
                    continue;
                }
                for choice in &node.choices {
                    for (to, p) in &choice.edges {
                        if !p.is_zero() && reached.insert(*to) {
                            pending.push(*to);
                        }
                    }
                }
            }
            for (maximum, expected) in [(false, bounds[0].clone()), (true, bounds[1].clone())] {
                assert_eq!(
                    skew_policy_value(&mut ctx, &quotient, maximum),
                    expected,
                    "{name}, maximum={maximum}"
                );
            }
        }
    }

    #[trace("FR-877-AC-14", "FR-877-AC-18")]
    #[test]
    fn geometric_retry_preserves_both_signed_terminal_branches() {
        let edges = [(0, ratio(1, 2)), (1, ratio(1, 4)), (2, ratio(1, 4))];
        let normalized = normalized_exit(&edges, &[0, 1, 2], Some(0))
            .expect("valid kernel")
            .expect("positive exit mass");
        assert_eq!(normalized, vec![(1, ratio(1, 2)), (2, ratio(1, 2))]);
        assert_eq!(
            expectation(&normalized, &[zero(), ratio(1, 2), ratio(-1, 2)]),
            zero()
        );
    }

    #[trace("FR-877-AC-18")]
    #[test]
    fn fully_internal_recipe_is_not_a_normalized_exit() {
        assert!(
            normalized_exit(&[(0, ratio(1, 3)), (1, ratio(2, 3))], &[0, 0], Some(0))
                .expect("valid kernel")
                .is_none()
        );
    }

    #[trace("FR-877-AC-14", "FR-877-AC-18")]
    #[test]
    fn normalization_merges_equal_outside_component_targets() {
        let edges = [
            (0, ratio(1, 2)),
            (1, ratio(1, 8)),
            (2, ratio(1, 8)),
            (3, ratio(1, 4)),
        ];
        assert_eq!(
            normalized_exit(&edges, &[0, 1, 1, 2], Some(0)).expect("valid kernel"),
            Some(vec![(1, ratio(1, 2)), (2, ratio(1, 2))])
        );
    }

    #[trace("FR-877-AC-14", "FR-877-AC-18")]
    #[test]
    fn signed_absorbing_cycle_is_solved_exactly() {
        // A=.5B+.5(.5); B=.5A+.5(-.5).
        let mut rows = vec![
            vec![one(), ratio(-1, 2), ratio(1, 4)],
            vec![ratio(-1, 2), one(), ratio(-1, 4)],
        ];
        eliminate(&mut rows, |_| Ok(())).expect("absorbing signed chain");
        assert_eq!(
            rows,
            vec![
                vec![one(), zero(), ratio(1, 6)],
                vec![zero(), one(), ratio(-1, 6)]
            ]
        );
    }

    #[trace("FR-877-AC-18")]
    #[test]
    fn an_undetermined_closed_retry_value_is_not_a_solution() {
        let mut rows = vec![vec![zero(), zero()]];
        assert!(matches!(
            eliminate(&mut rows, |_| Ok(())),
            Err(Error::Unsupported)
        ));
    }
}
