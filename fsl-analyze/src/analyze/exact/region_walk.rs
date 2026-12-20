// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's realiser of a region delay edge (QSL-3495 design 6a).
//!
//! A region delay edge `R -> succ^n(R)` has no fixed delay. The realiser walks
//! the policy's chosen path with one concrete valuation, and gives each region
//! delay edge an exact rational delay that puts the valuation in the edge's
//! target region. Replay never reads it as authority: the checker recomputes
//! the run from the stated delays (FR-921, ruling Q20).

use crate::exact_probabilistic::ProductAction;
use filament_exact::{Integer, Rational};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ClockValuation, ModelSimState, ModelSystem, TimedSystem};
use fsl_eval::simulation::StateKeyError;
use fsl_replay::ClockPlace;
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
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
    exec: &EvalContext<'_>,
) -> Option<KeyPlaces> {
    let root: JsonValue = serde_json::from_slice(key.as_bytes()).ok()?;
    let keyed = root.get(4)?.get(1)?;
    if !is_region_model(keyed) {
        return None;
    }
    let scale = number(keyed.get(3)?)?;
    let listed = keyed.get(4)?.as_array()?;
    let timed = TimedSystem::for_subject(system, claim.subject(), exec).ok()?;
    if listed.len() != timed.places().len() {
        return None;
    }
    let mut places = Vec::with_capacity(listed.len() + 1);
    let mut caps = Vec::with_capacity(listed.len() + 1);
    for clock_place in timed.places() {
        let field = timed.model().clock(clock_place.clock())?;
        let owner = field.owner();
        let owner = owner.original();
        let declaring = fsl_semantics::model::key::model_node_key(
            owner.package(),
            "model",
            "object_type",
            owner.node(),
        )
        .ok()?;
        let declaring = fsl_foundation::node_wire::node_key_to_json(&declaring).ok()?;
        let receiver =
            fsl_eval::simulation::model::reference_canonical_text(clock_place.object()).ok()?;
        let receiver: JsonValue = serde_json::from_str(&receiver).ok()?;
        let identity = json!([declaring, field.name(), receiver]);
        let mut matching = listed
            .iter()
            .filter(|clock| clock.get(0) == Some(&identity));
        let clock = matching.next()?;
        if matching.next().is_some() {
            return None;
        }
        let cap = number(clock.get(2)?)?;
        places.push(place(number(clock.get(1)?)?, cap, number(clock.get(3)?)?)?);
        caps.push(cap);
    }
    // An elapsed measure's clock is `null` before activation and has no place.
    let claim_clock = keyed
        .get(5)
        .filter(|value| value.get(2).is_some_and(|integer| !integer.is_null()));
    if let Some(deadline) = claim_clock {
        let limit = number(deadline.get(1)?)?;
        let cap = limit.checked_add(1)?;
        places.push(place(
            number(deadline.get(2)?)?,
            cap,
            number(deadline.get(3)?)?,
        )?);
        caps.push(cap);
    }
    Some(KeyPlaces {
        places,
        caps,
        scale,
    })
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
    exec: &EvalContext<'_>,
) -> Option<bool> {
    let timed = TimedSystem::for_subject(system, claim.subject(), exec).ok()?;
    Some(region_key_places(system, claim, key, exec)?.places.len() > timed.places().len())
}

/// The raw key of a model state: `None` for one with no encoding, the stop
/// for an encoding the kernel stopped.
fn raw_state_key(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    limits: filament_semantic_value::identity_limits::IdentityLimits,
    exec: &EvalContext<'_>,
) -> Result<Option<Vec<u8>>, fsl_eval::simulation::ExpansionStop> {
    match system.state_key(state, limits, exec) {
        Ok(key) => Ok(Some(key.0)),
        Err(StateKeyError::Encoding(_)) => Ok(None),
        Err(StateKeyError::Stopped(stop)) => Err(stop.into()),
    }
}

/// The walk at the selected model initial, whose product key is `key`.
#[implements("FR-203-AC-27", "FR-877-AC-20", "FR-877-AC-22")]
pub(super) fn initial_walk(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    key: &fsl_replay::ProbabilityProductKey,
    selected: &ModelSimState,
    exec: &EvalContext<'_>,
) -> Result<Option<Walk>, fsl_eval::simulation::ExpansionStop> {
    let Ok(timed) = TimedSystem::for_subject(system, claim.subject(), exec) else {
        return Ok(None);
    };
    let limits = filament_semantic_value::identity_limits::IdentityLimits::default();
    let Some(selected_key) = raw_state_key(system, selected, limits, exec)? else {
        return Ok(None);
    };
    // Timed initial enumeration may expand and reorder collection counts;
    // select by concrete identity rather than an ordinal in that enumeration.
    let mut found = None;
    for initial in timed.initial(exec)? {
        if initial.discrete().anchor() == selected.anchor()
            && initial.discrete().reached_by() == selected.reached_by()
            && raw_state_key(system, initial.discrete(), limits, exec)?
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
            let Some(places) = region_key_places(system, claim, key, exec) else {
                return Ok(None);
            };
            let Some(window) = crate::exact_probabilistic::window_run(
                system,
                &timed,
                claim,
                &member,
                &classes(&places.places),
            ) else {
                return Ok(None);
            };
            Some(window)
        }
        None => None,
    };
    let clocks = initial.clocks().clone();
    let Some(holds_clock) = holds_claim_clock(system, claim, key, exec) else {
        return Ok(None);
    };
    Ok(Some(Walk {
        clocks,
        z: holds_clock.then(|| whole(0)),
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
        exec: &mut EvalContext<'_>,
    ) -> Option<Rational> {
        match action {
            ProductAction::EnterIdleTail => Some(whole(0)),
            ProductAction::UnitDelay | ProductAction::EnterIdleDelay | ProductAction::IdleDelay => {
                let target = region_key_places(system, claim, post, exec)?;
                let mut values = self.clocks.values().to_vec();
                if target.places.len() == values.len() + 1 {
                    values.push(self.z.clone()?);
                }
                if target.places.len() != values.len() {
                    return None;
                }
                // The key counts in ticks; the valuation and the stated delay
                // are in the model's base unit.
                let scale = whole(target.scale);
                let ticks: Vec<Rational> = values.iter().map(|value| value.mul(&scale)).collect();
                match &self.window {
                    Some(run) => run
                        .delay_into(&ticks, &target.caps, &target.places, &window_member(post)?)?
                        .div(&scale),
                    None => realise_delay(&ticks, &target.caps, &target.places)?.div(&scale),
                }
            }
            ProductAction::FreeDelays(rows)
                if rows.iter().any(|row| {
                    row.free
                        .iter()
                        .any(|(_, delay)| matches!(delay, fsl_replay::FreeDelay::Class(_)))
                }) =>
            {
                let [row] = rows.as_slice() else {
                    return None;
                };
                self.race_elapsed(system, claim, source, row, post, exec)
            }
            _ => Some(stated.clone()),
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
        exec: &mut EvalContext<'_>,
    ) -> Option<Rational> {
        let keyed = region_key_places(system, claim, post, exec)?;
        let scale = whole(keyed.scale);
        let mut values: Vec<_> = self
            .clocks
            .values()
            .iter()
            .map(|clock| clock.mul(&scale))
            .collect();
        let mut caps = keyed.caps[..values.len()].to_vec();
        if let Some(window) = &self.window {
            for (value, cap) in window.race_clocks()? {
                values.push(value);
                caps.push(cap);
            }
        } else if let Some(clock) = &self.z {
            values.push(clock.mul(&scale));
            caps.push(*keyed.caps.last()?);
        }
        let enabled = system.actions(source, exec).ok()?.ok()?;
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
                    let scaled = delay.mul(&scale);
                    let ticks = u64::try_from(scaled.numerator().as_big()).ok()?;
                    if *scaled.denominator() != Integer::from(1_u64) {
                        return None;
                    }
                    max_draw = max_draw.max(ticks);
                }
            }
        }
        let timer_cap = max_draw.checked_add(1)?;
        let class = row
            .free
            .iter()
            .filter_map(|(_, delay)| match delay {
                fsl_replay::FreeDelay::Class(class) => Some(*class),
                _ => None,
            })
            .min()?;
        let places = places_of(&values, &caps)?;
        let target =
            crate::exact_probabilistic::race_class_target(&caps, &places, timer_cap, class.steps)?;
        let drawn = row.given.iter().map(|(_, delay)| *delay).min();
        let given_wins = drawn.is_some_and(|draw| match target.last() {
            Some(ClockPlace::Integer(value)) => draw < *value,
            Some(ClockPlace::Open { integer, .. }) => draw <= *integer,
            Some(ClockPlace::Saturated) | None => true,
        });
        if given_wins {
            return whole(drawn?).div(&scale);
        }
        if class.steps == 0 {
            return Some(whole(0));
        }
        values.push(whole(0));
        caps.push(timer_cap);
        realise_delay(&values, &caps, &target)?.div(&scale)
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
        exec: &EvalContext<'_>,
    ) -> Option<()> {
        self.z = holds_claim_clock(system, claim, post, exec)?.then(|| {
            self.z
                .as_ref()
                .map_or_else(|| whole(0), |clock| clock.add(elapsed))
        });
        self.clocks = stepped.unwrap_or_else(|| self.clocks.delayed(elapsed));
        let Some(run) = self.window.as_mut() else {
            return Some(());
        };
        let target = region_key_places(system, claim, post, exec)?;
        let scale = whole(target.scale);
        let ticks: Vec<Rational> = self
            .clocks
            .values()
            .iter()
            .map(|value| value.mul(&scale))
            .collect();
        if target.places.len() != ticks.len() {
            return None;
        }
        run.after_step(
            &elapsed.mul(&scale),
            &ticks,
            &target.caps,
            &target.places,
            &window_member(post)?,
        )
    }
}

fn whole(value: u64) -> Rational {
    Rational::from_integer(Integer::from_big(BigInt::from(value)))
}

fn floor(value: &Rational) -> BigInt {
    value
        .numerator()
        .as_big()
        .div_floor(value.denominator().as_big())
}

/// The region of `values` under `caps` by the producer's own reading: a clock
/// above its largest constant `cap - 1` is saturated; the others sit at an
/// integer or in an open class ranked by fraction among the unsaturated
/// clocks' distinct nonzero fractions.
pub(super) fn places_of(values: &[Rational], caps: &[u64]) -> Option<Vec<ClockPlace>> {
    let mut fractions: Vec<Rational> = Vec::new();
    let mut parts: Vec<Option<(u64, Rational)>> = Vec::with_capacity(values.len());
    for (value, cap) in values.iter().zip(caps) {
        if *value > whole(cap.checked_sub(1)?) {
            parts.push(None);
            continue;
        }
        let integer = floor(value);
        let fraction = value.sub(&Rational::from_integer(Integer::from_big(integer.clone())));
        let integer = u64::try_from(integer).ok()?;
        if fraction != whole(0) && !fractions.contains(&fraction) {
            fractions.push(fraction.clone());
        }
        parts.push(Some((integer, fraction)));
    }
    fractions.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
    parts
        .into_iter()
        .map(|part| match part {
            None => Some(ClockPlace::Saturated),
            Some((integer, fraction)) if fraction == whole(0) => Some(ClockPlace::Integer(integer)),
            Some((integer, fraction)) => {
                let class = fractions.iter().position(|known| *known == fraction)? + 1;
                Some(ClockPlace::Open {
                    integer,
                    class: u32::try_from(class).ok()?,
                })
            }
        })
        .collect()
}

/// A delay `d > 0` after which `values + d` lies in `target`, chosen as the
/// design says: the midpoint of the interval of such delays, or its single
/// point when it is degenerate. The region of `values + d` changes only at
/// the delays that bring a clock to an integer, so the candidates are those
/// delays and the midpoints between them; an unbounded target takes one tick
/// (`1/scale`) past the last, `values` and `caps` counting in ticks.
pub(super) fn realise_delay(
    values: &[Rational],
    caps: &[u64],
    target: &[ClockPlace],
) -> Option<Rational> {
    let mut breaks: Vec<Rational> = Vec::new();
    for (value, cap) in values.iter().zip(caps) {
        let top = cap.checked_sub(1)?;
        let start = floor(value) + 1;
        let mut integer = u64::try_from(start).ok()?;
        while integer <= top {
            let delay = whole(integer).sub(value);
            if !breaks.contains(&delay) {
                breaks.push(delay);
            }
            integer += 1;
        }
    }
    breaks.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
    let two = whole(2);
    let mut candidates: Vec<Rational> = Vec::new();
    let mut before = whole(0);
    for point in &breaks {
        candidates.push(before.add(point).div(&two)?);
        candidates.push(point.clone());
        before = point.clone();
    }
    candidates.push(before.add(&whole(1)));
    candidates.into_iter().find(|delay| {
        let moved: Vec<Rational> = values.iter().map(|value| value.add(delay)).collect();
        places_of(&moved, caps).is_some_and(|places| places == target)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn rational(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator)).expect("nonzero")
    }

    fn open(integer: u64, class: u32) -> ClockPlace {
        ClockPlace::Open { integer, class }
    }

    /// x = 0.3 and y = 0.8 with constants 2: the delay that makes y reach 1
    /// is 1/5; the region after it is y at an integer and x open.
    #[trace("FR-922-AC-1")]
    #[test]
    fn a_delay_to_the_next_region_lands_in_it() {
        let values = [rational(3, 10), rational(8, 10)];
        let caps = [3, 3];
        assert_eq!(
            places_of(&values, &caps),
            Some(vec![open(0, 1), open(0, 2)])
        );
        let target = [open(0, 1), ClockPlace::Integer(1)];
        let delay = realise_delay(&values, &caps, &target).expect("a delay");
        assert_eq!(delay, rational(1, 5));
        let moved: Vec<Rational> = values.iter().map(|value| value.add(&delay)).collect();
        assert_eq!(places_of(&moved, &caps), Some(target.to_vec()));
    }

    /// The midpoint of the interval is taken, so a clock off the integer
    /// stays inside the open region (0.2 + 0.4 below 1).
    #[trace("FR-922-AC-1")]
    #[test]
    fn a_delay_into_an_open_region_takes_the_midpoint() {
        let values = [rational(0, 1), rational(1, 5)];
        let caps = [3, 3];
        let target = [open(0, 1), open(0, 2)];
        // Breakpoints are 4/5 (y reaches 1) and 1 (x reaches 1); the interval
        // before 4/5 has midpoint 2/5.
        let delay = realise_delay(&values, &caps, &target).expect("a delay");
        assert_eq!(delay, rational(2, 5));
    }

    /// An all-saturated target is its own successor: one tick.
    #[trace("FR-922-AC-1")]
    #[test]
    fn an_unbounded_region_waits_one_tick() {
        let values = [rational(5, 1)];
        let caps = [3];
        let delay = realise_delay(&values, &caps, &[ClockPlace::Saturated]).expect("a delay");
        assert_eq!(delay, rational(1, 1));
    }
}
