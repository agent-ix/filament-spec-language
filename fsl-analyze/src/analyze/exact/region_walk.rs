// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's realiser of a region delay edge (QSL-3495 design 6a).
//!
//! A region delay edge `R -> succ^n(R)` has no fixed delay. The realiser walks
//! the policy's chosen path with one concrete valuation, and gives each region
//! delay edge an exact rational delay that puts the valuation in the edge's
//! target region. Replay never reads it as authority: the checker recomputes
//! the run from the stated delays (FR-921, ruling Q20).

use crate::exact_probabilistic::{Fail, ItemExec, ProductAction, ProductRefusal, Q};
use filament_exact::{Integer, Rational};
use fsl_eval::simulation::model::{ClockValuation, ModelSimState, ModelSystem, TimedSystem};
use fsl_eval::simulation::StateKeyError;
use fsl_replay::ClockPlace;
use ix_trace_rs::implements;
use serde_json::{json, Value as JsonValue};

/// The places a region key names: the model clocks in
/// [`TimedSystem::places`] order, then the deadline clock when the key has
/// one; `caps` gives each clock's cap in the same order. Places and caps count
/// in ticks of the key's `scale`, `scale` ticks to the model's base unit.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct KeyPlaces {
    pub(super) places: Vec<ClockPlace>,
    pub(super) caps: Vec<u64>,
    pub(super) scale: u64,
}

/// Failure while reconstructing a timed region witness. Arithmetic stops and
/// expansion stops remain explicit so callers never treat them as a verdict.
#[derive(Debug)]
pub(super) enum WalkFailure {
    Expansion(fsl_eval::simulation::ExpansionFailure),
    Product(ProductRefusal),
    Arithmetic(Fail),
}

fn arithmetic<T>(result: Result<T, Fail>) -> Result<T, WalkFailure> {
    result.map_err(WalkFailure::Arithmetic)
}

fn owned(item: &ItemExec<'_>, value: &Rational) -> Result<Rational, WalkFailure> {
    arithmetic(super::arithmetic::owned_copy(item, value))
}

fn owned_q(item: &ItemExec<'_>, value: Result<Q, Fail>) -> Result<Rational, WalkFailure> {
    let value = arithmetic(value)?;
    owned(item, &value)
}

fn whole(item: &ItemExec<'_>, value: u64) -> Result<Rational, WalkFailure> {
    let boxed = arithmetic(super::arithmetic::from_integer(item, &Integer::from(value)))?;
    owned(item, &boxed)
}

fn number(value: &JsonValue) -> Option<u64> {
    value
        .as_u64()
        .or_else(|| value.as_str().and_then(|text| text.parse().ok()))
}

fn place(integer: u64, cap: u64, class: u64) -> Option<ClockPlace> {
    if integer >= cap {
        Some(ClockPlace::Saturated)
    } else if class == 0 {
        Some(ClockPlace::Integer(integer))
    } else {
        Some(ClockPlace::Open {
            integer,
            class: u32::try_from(class).ok()?,
        })
    }
}

/// Whether a product key's timed model component carries the region tag
/// `RegionKey` writes.
#[ix_trace_rs::string_edge]
fn is_region_model(model: &JsonValue) -> bool {
    model.get(0).and_then(JsonValue::as_str) == Some("region")
}

/// Whether `key` is a region key.
pub(super) fn is_region_key(key: &fsl_replay::ProbabilityProductKey) -> bool {
    serde_json::from_slice::<JsonValue>(key.as_bytes())
        .ok()
        .is_some_and(|root| {
            root.get(4)
                .and_then(|state| state.get(1))
                .is_some_and(is_region_model)
        })
}

/// The places of a region key, each clock found by its canonical identity so
/// the key's identity-sorted order never decides which clock a place is.
pub(super) fn region_key_places(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    key: &fsl_replay::ProbabilityProductKey,
    exec: &ItemExec<'_>,
) -> Result<Option<KeyPlaces>, WalkFailure> {
    let root: JsonValue = match serde_json::from_slice(key.as_bytes()) {
        Ok(root) => root,
        Err(_) => return Ok(None),
    };
    let Some(keyed) = root.get(4).and_then(|state| state.get(1)) else {
        return Ok(None);
    };
    if !is_region_model(keyed) {
        return Ok(None);
    }
    let Some(scale) = keyed.get(3).and_then(number) else {
        return Ok(None);
    };
    let Some(listed) = keyed.get(4).and_then(JsonValue::as_array) else {
        return Ok(None);
    };
    let timed = match TimedSystem::for_subject(system, claim.subject(), &exec.ctx()) {
        Ok(timed) => timed,
        Err(_) => return Ok(None),
    };
    if listed.len() != timed.places().len() {
        return Ok(None);
    }
    let mut places = Vec::with_capacity(listed.len() + 1);
    let mut caps = Vec::with_capacity(listed.len() + 1);
    for clock_place in timed.places() {
        let Some(field) = timed.model().clock(clock_place.clock()) else {
            return Ok(None);
        };
        let owner = field.owner();
        let owner = owner.original();
        let declaring = fsl_semantics::model::key::model_node_key(
            owner.package(),
            "model",
            "object_type",
            owner.node(),
            exec.bounds(),
            exec.storage(),
        );
        let declaring = match declaring {
            Ok(key) => key,
            Err(stop) => return Err(WalkFailure::Arithmetic(exec.fail(stop))),
        };
        let declaring = match fsl_foundation::node_wire::node_key_to_json(
            &declaring,
            exec.bounds(),
            exec.storage(),
        ) {
            Ok(value) => value,
            Err(stop) => return Err(WalkFailure::Arithmetic(exec.fail(stop))),
        };
        let receiver =
            match fsl_eval::simulation::model::reference_canonical_text(clock_place.object()) {
                Ok(value) => value,
                Err(_) => return Ok(None),
            };
        let Ok(receiver) = serde_json::from_str::<JsonValue>(&receiver) else {
            return Ok(None);
        };
        let identity = json!([declaring, field.name(), receiver]);
        let mut matching = listed
            .iter()
            .filter(|clock| clock.get(0) == Some(&identity));
        let Some(clock) = matching.next() else {
            return Ok(None);
        };
        if matching.next().is_some() {
            return Ok(None);
        }
        let Some(cap) = clock.get(2).and_then(number) else {
            return Ok(None);
        };
        let (Some(integer), Some(class)) =
            (clock.get(1).and_then(number), clock.get(3).and_then(number))
        else {
            return Ok(None);
        };
        let Some(place) = place(integer, cap, class) else {
            return Ok(None);
        };
        places.push(place);
        caps.push(cap);
    }
    // An elapsed measure's clock is `null` before activation and has no place.
    let claim_clock = keyed
        .get(5)
        .filter(|value| value.get(2).is_some_and(|integer| !integer.is_null()));
    if let Some(deadline) = claim_clock {
        let (Some(limit), Some(integer), Some(class)) = (
            deadline.get(1).and_then(number),
            deadline.get(2).and_then(number),
            deadline.get(3).and_then(number),
        ) else {
            return Ok(None);
        };
        let Some(cap) = limit.checked_add(1) else {
            return Ok(None);
        };
        let Some(place) = place(integer, cap, class) else {
            return Ok(None);
        };
        places.push(place);
        caps.push(cap);
    }
    Ok(Some(KeyPlaces {
        places,
        caps,
        scale,
    }))
}

/// The concrete valuation threaded through a region path (D-001): the model
/// clocks and the claim clock, recomputed from the delays the path states,
/// never read from a key. The claim clock is the never-reset deadline clock, or
/// an elapsed measure's clock, `None` before activation; a key says only
/// whether it runs. A window form's walk also threads its monitor's
/// obligation clocks (`window`), which are clocks of the region.
pub(super) struct Walk {
    pub(super) clocks: ClockValuation,
    z: Option<Rational>,
    window: Option<crate::exact_probabilistic::WindowRun>,
}

/// The `["window",residual]` member of a key's monitor, if it has one.
fn window_member(key: &fsl_replay::ProbabilityProductKey) -> Option<JsonValue> {
    let root: JsonValue = serde_json::from_slice(key.as_bytes()).ok()?;
    let monitor = root.get(5)?;
    (monitor.get(0).and_then(JsonValue::as_str) == Some("window"))
        .then(|| monitor.get(1).cloned())
        .flatten()
}

fn classes(places: &[ClockPlace]) -> Vec<u32> {
    places
        .iter()
        .map(|place| match place {
            ClockPlace::Open { class, .. } => *class,
            ClockPlace::Integer(_) | ClockPlace::Saturated => 0,
        })
        .collect()
}

/// Whether `key` holds a claim clock after its model clocks.
fn holds_claim_clock(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    key: &fsl_replay::ProbabilityProductKey,
    exec: &ItemExec<'_>,
) -> Result<Option<bool>, WalkFailure> {
    let timed = match TimedSystem::for_subject(system, claim.subject(), &exec.ctx()) {
        Ok(timed) => timed,
        Err(_) => return Ok(None),
    };
    Ok(region_key_places(system, claim, key, exec)?
        .map(|places| places.places.len() > timed.places().len()))
}

/// The raw key of a model state: `None` for one with no encoding, the stop
/// for an encoding the kernel stopped.
fn raw_state_key(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    limits: filament_semantic_value::identity_limits::IdentityLimits,
    exec: &ItemExec<'_>,
) -> Result<Option<Vec<u8>>, fsl_eval::simulation::ExpansionFailure> {
    match system.state_key(state, limits, &exec.ctx()) {
        Ok(key) => Ok(Some(key.0)),
        Err(StateKeyError::Encoding(_)) => Ok(None),
        Err(StateKeyError::Stopped(record)) => {
            Err(fsl_eval::simulation::ExpansionFailure::Stopped(record))
        }
        Err(StateKeyError::NotAStop(stop)) => {
            Err(fsl_eval::simulation::ExpansionFailure::from_stop(stop.0))
        }
    }
}

/// The walk at the selected model initial, whose product key is `key`.
#[implements("FR-203-AC-27", "FR-877-AC-20", "FR-877-AC-22")]
pub(super) fn initial_walk(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    key: &fsl_replay::ProbabilityProductKey,
    selected: &ModelSimState,
    exec: &ItemExec<'_>,
) -> Result<Option<Walk>, WalkFailure> {
    let timed = match TimedSystem::for_subject(system, claim.subject(), &exec.ctx()) {
        Ok(timed) => timed,
        Err(_) => return Ok(None),
    };
    let limits = filament_semantic_value::identity_limits::IdentityLimits::default();
    let Some(selected_key) =
        raw_state_key(system, selected, limits, exec).map_err(WalkFailure::Expansion)?
    else {
        return Ok(None);
    };
    // Timed initial enumeration may expand and reorder collection counts;
    // select by concrete identity rather than an ordinal in that enumeration.
    let mut found = None;
    for initial in timed.initial(&exec.ctx()).map_err(WalkFailure::Expansion)? {
        if initial.discrete().anchor() == selected.anchor()
            && initial.discrete().reached_by() == selected.reached_by()
            && raw_state_key(system, initial.discrete(), limits, exec)
                .map_err(WalkFailure::Expansion)?
                .is_some_and(|key| key == selected_key)
        {
            found = Some(initial);
            break;
        }
    }
    let Some(initial) = found else {
        return Ok(None);
    };
    let window = match window_member(key) {
        Some(member) => {
            let Some(places) = region_key_places(system, claim, key, exec)? else {
                return Ok(None);
            };
            let Some(window) = crate::exact_probabilistic::window_run(
                system,
                &timed,
                claim,
                &member,
                &classes(&places.places),
                exec,
            )
            .map_err(WalkFailure::Product)?
            else {
                return Ok(None);
            };
            Some(window)
        }
        None => None,
    };
    let clocks = initial.clocks().clone();
    let Some(holds_clock) = holds_claim_clock(system, claim, key, exec)? else {
        return Ok(None);
    };
    Ok(Some(Walk {
        clocks,
        z: if holds_clock {
            Some(whole(exec, 0)?)
        } else {
            None
        },
        window,
    }))
}

impl Walk {
    /// The exact elapsed time of a product step: a region delay edge, running
    /// or idle, takes the realised delay into the target region, entering the
    /// idle tail takes none, any other step keeps the delay the product
    /// states.
    #[implements("FR-204-AC-10", "FR-202-AC-8")]
    pub(super) fn elapsed_of(
        &self,
        system: &ModelSystem<'_>,
        claim: fsl_replay::ClaimRef<'_>,
        source: &ModelSimState,
        action: &ProductAction,
        post: &fsl_replay::ProbabilityProductKey,
        stated: &Rational,
        exec: &ItemExec<'_>,
    ) -> Result<Option<Rational>, WalkFailure> {
        match action {
            ProductAction::EnterIdleTail => Ok(Some(whole(exec, 0)?)),
            ProductAction::UnitDelay | ProductAction::EnterIdleDelay | ProductAction::IdleDelay => {
                let Some(target) = region_key_places(system, claim, post, exec)? else {
                    return Ok(None);
                };
                let mut values = Vec::new();
                for value in self.clocks.values() {
                    values.push(owned(exec, value)?);
                }
                if target.places.len() == values.len() + 1 {
                    let Some(z) = &self.z else { return Ok(None) };
                    values.push(owned(exec, z)?);
                }
                if target.places.len() != values.len() {
                    return Ok(None);
                }
                // The key counts in ticks; the valuation and the stated delay
                // are in the model's base unit.
                let scale = whole(exec, target.scale)?;
                let mut ticks = Vec::with_capacity(values.len());
                let mut ticks_q = Vec::with_capacity(values.len());
                for value in &values {
                    let tick = arithmetic(super::arithmetic::mul(exec, value, &scale))?;
                    ticks.push(owned(exec, &tick)?);
                    ticks_q.push(tick);
                }
                // Both realisers answer in ticks.
                let delay = match &self.window {
                    Some(run) => {
                        let Some(member) = window_member(post) else {
                            return Ok(None);
                        };
                        run.delay_into(&ticks_q, &target.caps, &target.places, &member, exec)
                            .map_err(WalkFailure::Arithmetic)?
                            .map(|delay| owned(exec, &delay))
                            .transpose()?
                    }
                    None => realise_delay(exec, &ticks, &target.caps, &target.places)?,
                };
                let Some(delay) = delay else { return Ok(None) };
                Ok(arithmetic(exec.div(&delay, &scale))?
                    .map(|value| owned(exec, &value))
                    .transpose()?)
            }
            ProductAction::FreeDelays(rows)
                if rows.iter().any(|row| {
                    row.free
                        .iter()
                        .any(|(_, delay)| matches!(delay, fsl_replay::FreeDelay::Class(_)))
                }) =>
            {
                let [row] = rows.as_slice() else {
                    return Ok(None);
                };
                self.race_elapsed(system, claim, source, row, post, exec)
            }
            _ => Ok(Some(owned(exec, stated)?)),
        }
    }

    #[implements("FR-204-AC-10", "FR-202-AC-8")]
    fn race_elapsed(
        &self,
        system: &ModelSystem<'_>,
        claim: fsl_replay::ClaimRef<'_>,
        source: &ModelSimState,
        row: &fsl_replay::FreeDelayRow,
        post: &fsl_replay::ProbabilityProductKey,
        exec: &ItemExec<'_>,
    ) -> Result<Option<Rational>, WalkFailure> {
        let Some(keyed) = region_key_places(system, claim, post, exec)? else {
            return Ok(None);
        };
        let scale = whole(exec, keyed.scale)?;
        let mut values = Vec::new();
        for clock in self.clocks.values() {
            values.push(owned_q(exec, super::arithmetic::mul(exec, clock, &scale))?);
        }
        let mut caps = keyed.caps[..values.len()].to_vec();
        if let Some(window) = &self.window {
            let Some(clocks) = window.race_clocks() else {
                return Ok(None);
            };
            for (value, cap) in clocks {
                values.push(owned_q(exec, Ok(value))?);
                caps.push(cap);
            }
        } else if let Some(clock) = &self.z {
            values.push(owned_q(exec, super::arithmetic::mul(exec, clock, &scale))?);
            let Some(cap) = keyed.caps.last() else {
                return Ok(None);
            };
            caps.push(*cap);
        }
        let enabled = match system
            .actions(source, &mut exec.ctx_mut())
            .map_err(WalkFailure::Expansion)?
        {
            Ok(enabled) => enabled,
            Err(_) => return Ok(None),
        };
        let mut max_draw = 0;
        for action in enabled {
            let distribution = system.input().probabilistic.delays().iter().find(|delay| {
                let named = delay.operation();
                system.operation_text(named.declaring().clone(), named.name())
                    == Some(action.identity.operation.as_str())
            });
            if let Some(filament_checked::model::probabilistic::DelayDistribution::Discrete(
                support,
            )) = distribution.map(|delay| delay.distribution())
            {
                for (delay, _) in support {
                    let scaled = arithmetic(super::arithmetic::mul(exec, delay, &scale))?;
                    let Some(ticks) = scaled.numerator().to_u64() else {
                        return Ok(None);
                    };
                    if *scaled.denominator() != Integer::from(1_u64) {
                        return Ok(None);
                    }
                    max_draw = max_draw.max(ticks);
                }
            }
        }
        let Some(timer_cap) = max_draw.checked_add(1) else {
            return Ok(None);
        };
        let class = row
            .free
            .iter()
            .filter_map(|(_, delay)| match delay {
                fsl_replay::FreeDelay::Class(class) => Some(*class),
                _ => None,
            })
            .min();
        let Some(class) = class else { return Ok(None) };
        let Some(places) = places_of(exec, &values, &caps)? else {
            return Ok(None);
        };
        let Some(target) =
            crate::exact_probabilistic::race_class_target(&caps, &places, timer_cap, class.steps)
        else {
            return Ok(None);
        };
        let drawn = row.given.iter().map(|(_, delay)| *delay).min();
        let given_wins = drawn.is_some_and(|draw| match target.last() {
            Some(ClockPlace::Integer(value)) => draw < *value,
            Some(ClockPlace::Open { integer, .. }) => draw <= *integer,
            Some(ClockPlace::Saturated) | None => true,
        });
        if given_wins {
            let Some(drawn) = drawn else { return Ok(None) };
            return Ok(arithmetic(exec.div(&whole(exec, drawn)?, &scale))?
                .map(|v| owned(exec, &v))
                .transpose()?);
        }
        if class.steps == 0 {
            return Ok(Some(whole(exec, 0)?));
        }
        values.push(whole(exec, 0)?);
        caps.push(timer_cap);
        let Some(delay) = realise_delay(exec, &values, &caps, &target)? else {
            return Ok(None);
        };
        Ok(arithmetic(exec.div(&delay, &scale))?
            .map(|v| owned(exec, &v))
            .transpose()?)
    }

    /// The walk after a step of `elapsed` into `post`: the valuation the
    /// timed step produced, or the delayed one for a step that takes no model
    /// step. A claim clock `post` first holds starts at zero, and a window
    /// monitor's obligation clocks are threaded as `post` holds them; `None`
    /// when the window run has no one exact continuation to `post`.
    pub(super) fn advance(
        &mut self,
        system: &ModelSystem<'_>,
        claim: fsl_replay::ClaimRef<'_>,
        elapsed: &Rational,
        stepped: Option<ClockValuation>,
        post: &fsl_replay::ProbabilityProductKey,
        exec: &ItemExec<'_>,
    ) -> Result<Option<()>, WalkFailure> {
        let Some(holds) = holds_claim_clock(system, claim, post, exec)? else {
            return Ok(None);
        };
        self.z = if holds {
            Some(match &self.z {
                Some(clock) => owned_q(exec, super::arithmetic::add(exec, clock, elapsed))?,
                None => whole(exec, 0)?,
            })
        } else {
            None
        };
        self.clocks = match stepped {
            Some(value) => value,
            None => {
                let mut values = Vec::new();
                for value in self.clocks.values() {
                    values.push(owned_q(exec, super::arithmetic::add(exec, value, elapsed))?);
                }
                ClockValuation::new(values, exec.bounds(), exec.storage())
                    .map_err(|stop| WalkFailure::Arithmetic(exec.fail(stop)))?
            }
        };
        let Some(run) = self.window.as_mut() else {
            return Ok(Some(()));
        };
        let Some(target) = region_key_places(system, claim, post, exec)? else {
            return Ok(None);
        };
        let scale = whole(exec, target.scale)?;
        let mut ticks = Vec::new();
        let mut ticks_q = Vec::new();
        for value in self.clocks.values() {
            let tick = arithmetic(super::arithmetic::mul(exec, value, &scale))?;
            ticks.push(owned(exec, &tick)?);
            ticks_q.push(tick);
        }
        if target.places.len() != ticks.len() {
            return Ok(None);
        }
        let Some(member) = window_member(post) else {
            return Ok(None);
        };
        run.after_step(
            &owned_q(exec, super::arithmetic::mul(exec, elapsed, &scale))?,
            &ticks_q,
            &target.caps,
            &target.places,
            &member,
            exec,
        )
        .map_err(WalkFailure::Arithmetic)
    }
}

/// The region of `values` under `caps` by the producer's own reading: a clock
/// above its largest constant `cap - 1` is saturated; the others sit at an
/// integer or in an open class ranked by fraction among the unsaturated
/// clocks' distinct nonzero fractions.
fn places_of(
    exec: &ItemExec<'_>,
    values: &[Rational],
    caps: &[u64],
) -> Result<Option<Vec<ClockPlace>>, WalkFailure> {
    let mut fractions: Vec<Rational> = Vec::new();
    let mut parts: Vec<Option<(u64, Rational)>> = Vec::with_capacity(values.len());
    for (value, cap) in values.iter().zip(caps) {
        let Some(top) = cap.checked_sub(1) else {
            return Ok(None);
        };
        if arithmetic(super::arithmetic::compare(exec, value, &whole(exec, top)?))?
            == std::cmp::Ordering::Greater
        {
            parts.push(None);
            continue;
        }
        let (integer, _) = exec
            .floor_div_mod(value.numerator(), value.denominator())
            .map_err(WalkFailure::Arithmetic)?;
        let Some(integer) = integer.to_u64() else {
            return Ok(None);
        };
        let base = whole(exec, integer)?;
        let fraction = owned_q(exec, super::arithmetic::sub(exec, value, &base))?;
        if arithmetic(super::arithmetic::compare(
            exec,
            &fraction,
            &whole(exec, 0)?,
        ))? != std::cmp::Ordering::Equal
        {
            let mut seen = false;
            for known in &fractions {
                if arithmetic(super::arithmetic::compare(exec, known, &fraction))?
                    == std::cmp::Ordering::Equal
                {
                    seen = true;
                    break;
                }
            }
            if !seen {
                fractions.push(owned(exec, &fraction)?);
            }
        }
        parts.push(Some((integer, fraction)));
    }
    for index in 1..fractions.len() {
        let mut cursor = index;
        while cursor > 0
            && arithmetic(super::arithmetic::compare(
                exec,
                &fractions[cursor - 1],
                &fractions[cursor],
            ))? == std::cmp::Ordering::Greater
        {
            fractions.swap(cursor - 1, cursor);
            cursor -= 1;
        }
    }
    let mut result = Vec::with_capacity(parts.len());
    for part in parts {
        match part {
            None => result.push(ClockPlace::Saturated),
            Some((integer, fraction))
                if arithmetic(super::arithmetic::compare(
                    exec,
                    &fraction,
                    &whole(exec, 0)?,
                ))? == std::cmp::Ordering::Equal =>
            {
                result.push(ClockPlace::Integer(integer))
            }
            Some((integer, fraction)) => {
                let mut class = None;
                for (index, known) in fractions.iter().enumerate() {
                    if arithmetic(super::arithmetic::compare(exec, known, &fraction))?
                        == std::cmp::Ordering::Equal
                    {
                        class = Some(index + 1);
                        break;
                    }
                }
                let Some(class) = class.and_then(|class| u32::try_from(class).ok()) else {
                    return Ok(None);
                };
                result.push(ClockPlace::Open { integer, class });
            }
        }
    }
    Ok(Some(result))
}

/// A delay `d > 0` after which `values + d` lies in `target`, chosen as the
/// design says: the midpoint of the interval of such delays, or its single
/// point when it is degenerate. The region of `values + d` changes only at
/// the delays that bring a clock to an integer, so the candidates are those
/// delays and the midpoints between them; an unbounded target takes one tick
/// (`1/scale`) past the last, `values` and `caps` counting in ticks.
fn realise_delay(
    exec: &ItemExec<'_>,
    values: &[Rational],
    caps: &[u64],
    target: &[ClockPlace],
) -> Result<Option<Rational>, WalkFailure> {
    let mut breaks: Vec<Rational> = Vec::new();
    for (value, cap) in values.iter().zip(caps) {
        let Some(top) = cap.checked_sub(1) else {
            return Ok(None);
        };
        let (start, _) = exec
            .floor_div_mod(value.numerator(), value.denominator())
            .map_err(WalkFailure::Arithmetic)?;
        let Some(floor) = start.to_u64() else {
            return Ok(None);
        };
        let Some(mut integer) = floor.checked_add(1) else {
            return Ok(None);
        };
        while integer <= top {
            let delay = owned_q(
                exec,
                super::arithmetic::sub(exec, &whole(exec, integer)?, value),
            )?;
            let mut seen = false;
            for known in &breaks {
                if arithmetic(super::arithmetic::compare(exec, known, &delay))?
                    == std::cmp::Ordering::Equal
                {
                    seen = true;
                    break;
                }
            }
            if !seen {
                breaks.push(owned(exec, &delay)?);
            }
            let Some(next) = integer.checked_add(1) else {
                break;
            };
            integer = next;
        }
    }
    for index in 1..breaks.len() {
        let mut cursor = index;
        while cursor > 0
            && arithmetic(super::arithmetic::compare(
                exec,
                &breaks[cursor - 1],
                &breaks[cursor],
            ))? == std::cmp::Ordering::Greater
        {
            breaks.swap(cursor - 1, cursor);
            cursor -= 1;
        }
    }
    let two = whole(exec, 2)?;
    let mut candidates: Vec<Rational> = Vec::new();
    let mut before = whole(exec, 0)?;
    for point in &breaks {
        let sum = owned_q(exec, super::arithmetic::add(exec, &before, point))?;
        let Some(mid) = arithmetic(exec.div(&sum, &two))? else {
            continue;
        };
        candidates.push(owned_q(exec, Ok(mid))?);
        candidates.push(owned(exec, point)?);
        before = owned(exec, point)?;
    }
    candidates.push(owned_q(
        exec,
        super::arithmetic::add(exec, &before, &whole(exec, 1)?),
    )?);
    for delay in candidates {
        let mut moved = Vec::with_capacity(values.len());
        for value in values {
            moved.push(owned_q(exec, super::arithmetic::add(exec, value, &delay))?);
        }
        if places_of(exec, &moved, caps)?.is_some_and(|places| places == target) {
            return Ok(Some(delay));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::{fixture_add, fixture_rational};
    use ix_trace_rs::trace;

    fn rational(numerator: i64, denominator: i64) -> Rational {
        fixture_rational(numerator, denominator)
    }

    fn open(integer: u64, class: u32) -> ClockPlace {
        ClockPlace::Open { integer, class }
    }

    /// x = 0.3 and y = 0.8 with constants 2: the delay that makes y reach 1
    /// is 1/5; the region after it is y at an integer and x open.
    #[trace("FR-922-AC-1")]
    #[test]
    fn a_delay_to_the_next_region_lands_in_it() {
        let root = crate::test_context::TestRoot::new();
        let exec = crate::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
        let values = [rational(3, 10), rational(8, 10)];
        let caps = [3, 3];
        assert_eq!(
            places_of(&exec, &values, &caps).unwrap_or_else(|error| std::panic::panic_any(error)),
            Some(vec![open(0, 1), open(0, 2)])
        );
        let target = [open(0, 1), ClockPlace::Integer(1)];
        let delay = realise_delay(&exec, &values, &caps, &target)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .expect("a delay");
        assert_eq!(delay, rational(1, 5));
        let moved: Vec<Rational> = values
            .iter()
            .map(|value| fixture_add(value, &delay))
            .collect();
        assert_eq!(
            places_of(&exec, &moved, &caps).unwrap_or_else(|error| std::panic::panic_any(error)),
            Some(target.to_vec())
        );
    }

    /// The midpoint of the interval is taken, so a clock off the integer
    /// stays inside the open region (0.2 + 0.4 below 1).
    #[trace("FR-922-AC-1")]
    #[test]
    fn a_delay_into_an_open_region_takes_the_midpoint() {
        let root = crate::test_context::TestRoot::new();
        let exec = crate::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
        let values = [rational(0, 1), rational(1, 5)];
        let caps = [3, 3];
        let target = [open(0, 1), open(0, 2)];
        // Breakpoints are 4/5 (y reaches 1) and 1 (x reaches 1); the interval
        // before 4/5 has midpoint 2/5.
        let delay = realise_delay(&exec, &values, &caps, &target)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .expect("a delay");
        assert_eq!(delay, rational(2, 5));
    }

    /// An all-saturated target is its own successor: one tick.
    #[trace("FR-922-AC-1")]
    #[test]
    fn an_unbounded_region_waits_one_tick() {
        let root = crate::test_context::TestRoot::new();
        let exec = crate::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
        let values = [rational(5, 1)];
        let caps = [3];
        let delay = realise_delay(&exec, &values, &caps, &[ClockPlace::Saturated])
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .expect("a delay");
        assert_eq!(delay, rational(1, 1));
    }
}
