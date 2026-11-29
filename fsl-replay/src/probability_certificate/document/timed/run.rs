// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204 "Evidence" (QSL-3495 design 6a): the checker's replay of a timed
//! witness path as one concrete run.
//!
//! The run starts at the subject's initial state and takes each step's stated
//! exact delay, then that step's discrete operations, on [`TimedSystem`]
//! itself. Its clocks must lie where each step's post-key says they do: in the
//! digital value or the clock region of every model clock and of the claim
//! clock, which the checker reads from its own exact valuation. Written
//! separately from the producer's realiser, none of which is read here.

use super::*;
use ix_trace_rs::implements;

/// The most operations one step takes at its instant: a tie of zero-time
/// operations.
const MOST_OPERATIONS: usize = 4;

/// One concrete state of a run.
#[derive(Clone)]
struct Reached {
    timed: TimedState,
    /// The state key of the discrete state.
    discrete: JsonValue,
    /// The claim clock: the time since the start for a deadline claim, the
    /// time since activation for an elapsed measure; `None` while inactive.
    claim: Option<Rational>,
}

impl Reached {
    fn same(&self, other: &Self) -> bool {
        self.discrete == other.discrete
            && self.timed.clocks() == other.timed.clocks()
            && self.claim == other.claim
    }
}

/// The clock members of one digital or region product key.
struct Keyed {
    members: Vec<JsonValue>,
}

impl Keyed {
    fn read(key: &ProbabilityProductKey) -> Option<Self> {
        let root: JsonValue = serde_json::from_slice(key.as_bytes()).ok()?;
        let members = root.get(4)?.get(1)?.as_array()?.clone();
        matches!(members.first()?.as_str()?, "digital" | "region").then_some(Self { members })
    }

    fn region(&self) -> bool {
        self.members.first().and_then(JsonValue::as_str) == Some("region")
    }

    fn tail(&self) -> Option<&str> {
        self.members.get(6)?.as_str()
    }

    fn claim(&self) -> Option<&[JsonValue]> {
        self.members
            .get(5)?
            .as_array()
            .map(std::vec::Vec::as_slice)
    }

    /// The claim clock after `elapsed`, from `before`, as this key's claim
    /// member says it runs: a deadline clock never resets, an elapsed
    /// measure's starts at zero where the key first holds it. `None` for an
    /// elapsed clock the key has stopped holding.
    fn claim_after(&self, before: Option<&Rational>, elapsed: &Rational) -> Option<ClaimClockAt> {
        let Some(claim) = self.claim() else {
            return Some(ClaimClockAt(None));
        };
        let advanced = before.map(|clock| clock.add(elapsed));
        let active = !claim.get(2)?.is_null();
        match (claim.first()?.as_str()?, active) {
            ("deadline", _) => Some(ClaimClockAt(advanced)),
            ("elapsed", true) => Some(ClaimClockAt(Some(advanced.unwrap_or_else(zero)))),
            ("elapsed", false) if before.is_none() => Some(ClaimClockAt(None)),
            _ => None,
        }
    }

    /// Whether `reached` lies where this key says: the same discrete state,
    /// and every clock at this key's digital value or in its clock region.
    fn holds(&self, identities: &[JsonValue], reached: &Reached) -> bool {
        self.holds_clocks(identities, reached).unwrap_or(false)
    }

    fn holds_clocks(&self, identities: &[JsonValue], reached: &Reached) -> Option<bool> {
        if self.members.get(1)? != &reached.discrete {
            return Some(false);
        }
        let scale = whole(number(self.members.get(3)?)?);
        let listed = self.members.get(4)?.as_array()?;
        let values = reached.timed.clocks().values();
        if listed.len() != identities.len() || values.len() != identities.len() {
            return Some(false);
        }
        // Each listed clock: its value in ticks, and its cap.
        let mut model = Vec::with_capacity(listed.len());
        for entry in listed {
            let identity = entry.get(0)?;
            let at = identities.iter().position(|known| known == identity)?;
            model.push((entry, values.get(at)?.mul(&scale), number(entry.get(2)?)?));
        }
        let claim = match self.claim() {
            Some(claim) if !claim.get(2)?.is_null() => {
                let Some(clock) = &reached.claim else {
                    return Some(false);
                };
                let limit = number(claim.get(1)?)?;
                Some((claim, clock.mul(&scale), limit.checked_add(1)?))
            }
            Some(_) if reached.claim.is_some() => return Some(false),
            _ => None,
        };
        // A clock above its largest compared constant, `cap - 1`, is
        // saturated: it has no value and no fraction in a key.
        let live = |value: &Rational, cap: u64| cap > 0 && *value <= whole(cap - 1);
        if self.region() {
            let mut fractions = model
                .iter()
                .map(|(_, value, cap)| (value, *cap))
                .chain(claim.iter().map(|(_, value, cap)| (value, *cap)))
                .filter(|(value, cap)| live(value, *cap))
                .map(|(value, _)| split(value).map(|(_, fraction)| fraction))
                .collect::<Option<Vec<_>>>()?;
            fractions.retain(|fraction| *fraction != zero());
            fractions.sort_by(|left, right| {
                left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal)
            });
            fractions.dedup();
            // The integer part and fraction class of a live clock, or the cap
            // and class 0 of a saturated one.
            let place = |value: &Rational, cap: u64| -> Option<(String, String)> {
                if !live(value, cap) {
                    return Some((cap.to_string(), "0".to_owned()));
                }
                let (integer, fraction) = split(value)?;
                let class = fractions
                    .iter()
                    .position(|known| *known == fraction)
                    .map_or(0, |position| position + 1);
                Some((integer.to_string(), class.to_string()))
            };
            for (entry, value, cap) in &model {
                let (integer, class) = place(value, *cap)?;
                if entry.get(1)?.as_str()? != integer || entry.get(3)?.as_str()? != class {
                    return Some(false);
                }
            }
            if let Some((entry, value, cap)) = &claim {
                let (integer, class) = place(value, *cap)?;
                if entry.get(2)?.as_str()? != integer || entry.get(3)?.as_str()? != class {
                    return Some(false);
                }
            }
            return Some(true);
        }
        // A digital value: the whole number of ticks, or the cap above the
        // largest compared constant.
        let digital = |value: &Rational, cap: u64, written: &str| -> Option<bool> {
            if !live(value, cap) {
                return Some(written == cap.to_string());
            }
            let (integer, fraction) = split(value)?;
            Some(fraction == zero() && written == integer.to_string())
        };
        for (entry, value, cap) in &model {
            if !digital(value, *cap, entry.get(1)?.as_str()?)? {
                return Some(false);
            }
        }
        match &claim {
            Some((entry, value, cap)) => digital(value, *cap, entry.get(2)?.as_str()?),
            None => Some(true),
        }
    }
}

/// The claim clock a step leaves: `None` inside while inactive.
struct ClaimClockAt(Option<Rational>);

fn number(value: &JsonValue) -> Option<u64> {
    value
        .as_u64()
        .or_else(|| value.as_str().and_then(|text| text.parse().ok()))
}

fn whole(value: u64) -> Rational {
    Rational::from_integer(Integer::from_big(BigInt::from(value)))
}

/// The integer part and fraction of a nonnegative value.
fn split(value: &Rational) -> Option<(u64, Rational)> {
    let integer = value
        .numerator()
        .as_big()
        .div_floor(value.denominator().as_big());
    let fraction = value.sub(&Rational::from_integer(Integer::from_big(integer.clone())));
    Some((u64::try_from(integer).ok()?, fraction))
}

/// Each clock place's canonical identity, in [`TimedSystem::places`] order.
fn identities(timed: &TimedSystem<'_, '_>) -> Option<Vec<JsonValue>> {
    timed
        .places()
        .iter()
        .map(|place| {
            let field = timed.model().clock(place.clock())?;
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
                fsl_eval::simulation::model::reference_canonical_text(place.object()).ok()?;
            let receiver: JsonValue = serde_json::from_str(&receiver).ok()?;
            Some(json!([declaring, field.name(), receiver]))
        })
        .collect()
}

fn discrete_of(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
) -> Result<JsonValue, ProbabilityDocumentError> {
    let (bytes, _) = system
        .state_key(state, fsl_foundation::IdentityLimits::default())
        .map_err(ProbabilityDocumentError::KeyEncoding)?;
    serde_json::from_slice(&bytes).map_err(|_| ProbabilityDocumentError::Malformed)
}

/// Every state `step` can reach from `from` that its post-key holds: the
/// stated delay, then no operation or a chain of operations at that instant,
/// the first of them the one the step records.
#[allow(clippy::too_many_arguments)]
fn follow(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    identities: &[JsonValue],
    from: &Reached,
    step: &super::super::super::ProbabilityWitnessStep,
    post: &Keyed,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
) -> Result<Vec<Reached>, ProbabilityDocumentError> {
    let stop = |_| ProbabilityDocumentError::Unsupported;
    // FR-196 idle tail: a positive delay comes before each observation, and
    // neither an observation nor the tail entry takes time. No operation runs.
    let idle = match post.tail() {
        Some("running") => false,
        Some("idle-delayed") if step.elapsed > zero() => true,
        Some("idle-ready" | "idle-entry") if step.elapsed.is_zero() => true,
        _ => return Ok(Vec::new()),
    };
    let Some(ClaimClockAt(claim)) = post.claim_after(from.claim.as_ref(), &step.elapsed) else {
        return Ok(Vec::new());
    };
    let Some(delayed) = timed.delay(&from.timed, &step.elapsed).map_err(stop)? else {
        return Ok(Vec::new());
    };
    let mut frontier = vec![delayed];
    for taken in 0..=MOST_OPERATIONS {
        let mut matching = Vec::new();
        for state in &frontier {
            charge_work(meter, cancel, 1)?;
            if taken == 0 && step.transition.is_some() {
                continue;
            }
            let reached = Reached {
                discrete: discrete_of(system, state.discrete())?,
                timed: state.clone(),
                claim: claim.clone(),
            };
            if post.holds(identities, &reached)
                && !matching.iter().any(|known| reached.same(known))
            {
                matching.push(reached);
            }
        }
        if !matching.is_empty() || idle || taken == MOST_OPERATIONS {
            return Ok(matching);
        }
        let mut next: Vec<(JsonValue, TimedState)> = Vec::new();
        for state in &frontier {
            charge_work(meter, cancel, 1)?;
            for (operation, target) in timed.steps(state).map_err(stop)? {
                let recorded = taken > 0
                    || step
                        .transition
                        .as_ref()
                        .is_none_or(|transition| operation.transition() == transition);
                if !recorded {
                    continue;
                }
                let discrete = discrete_of(system, target.discrete())?;
                if !next.iter().any(|(known, kept)| {
                    *known == discrete && kept.clocks() == target.clocks()
                }) {
                    next.push((discrete, target));
                }
            }
        }
        frontier = next.into_iter().map(|(_, state)| state).collect();
    }
    Ok(Vec::new())
}

/// Whether every path of `witness` named by `kept` is a run of the subject
/// with the delays it states. A delay the invariants or an operation's guard
/// do not admit, or one that leaves the clocks outside what a post-key holds,
/// is not.
#[implements("FR-204-AC-36")]
pub(super) fn paths_run(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    witness: &super::super::super::ProbabilisticCounterexample,
    kept: &[usize],
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
) -> Result<bool, ProbabilityDocumentError> {
    let identities = identities(timed).ok_or(ProbabilityDocumentError::Unsupported)?;
    let mut initial = timed.initial();
    let (Some(first), true) = (initial.pop(), initial.is_empty()) else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let Some(key) = Keyed::read(&witness.initial_key) else {
        return Ok(false);
    };
    let Some(ClaimClockAt(claim)) = key.claim_after(None, &zero()) else {
        return Ok(false);
    };
    // A deadline clock starts at zero; an elapsed one only where the key
    // holds it, which `claim_after` has already read.
    let claim = match key.claim().and_then(|claim| claim.first()?.as_str()) {
        Some("deadline") => Some(zero()),
        _ => claim,
    };
    let first = Reached {
        discrete: discrete_of(system, first.discrete())?,
        timed: first,
        claim,
    };
    if !key.holds(&identities, &first) {
        return Ok(false);
    }
    for index in kept {
        let Some(path) = witness.paths.get(*index) else {
            return Ok(false);
        };
        // More than one state can match a step's key; the path runs when one
        // of them takes every later step.
        let mut frontier = vec![first.clone()];
        for step in &path.steps {
            poll(cancel)?;
            let Some(post) = Keyed::read(&step.post_key) else {
                return Ok(false);
            };
            let mut next = Vec::new();
            for from in &frontier {
                for reached in follow(
                    system,
                    timed,
                    &identities,
                    from,
                    step,
                    &post,
                    cancel,
                    meter,
                )? {
                    if !next.iter().any(|known| reached.same(known)) {
                        next.push(reached);
                    }
                }
            }
            if next.is_empty() {
                return Ok(false);
            }
            frontier = next;
        }
    }
    Ok(true)
}
