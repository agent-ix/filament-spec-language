// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's symbolic clock region and its time successor (FR-922
//! "Behavior", ADR-038 RL-3).
//!
//! A region fixes, for every clock, its integer part up to the clock's cap, whether
//! its fractional part is zero, and the order of the nonzero fractional parts
//! (ties kept). A clock above its largest constant is saturated and has no
//! fraction. The region is an ordered partition of the clocks: those at an
//! integer, the open fraction classes in ascending order, and the saturated.
//!
//! The checker writes its own region and successor with a different
//! representation (`fsl-replay-certificate-check`,
//! `probability_certificate/document/timed/region.rs`); the two share
//! nothing but the wire type [`fsl_replay_base::probability_certificate::region_key::types::ClockPlace`] (FR-921).

use std::collections::{BTreeMap, BTreeSet};

use fsl_replay_base::probability_certificate::region_key::types::ClockPlace;
use ix_trace_rs::implements;

/// One clock region.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Region {
    /// Each clock's cap: its largest compared constant plus one.
    caps: Vec<u64>,
    /// Each clock's integer part; the cap for a saturated clock.
    integer: Vec<u64>,
    /// The unsaturated clocks whose fractional part is zero.
    zero: BTreeSet<usize>,
    /// The nonempty fraction classes, ascending.
    open: Vec<BTreeSet<usize>>,
    /// The clocks above their largest constant.
    saturated: BTreeSet<usize>,
}

impl Region {
    /// Storage bound for one construction, clone or time successor. As in
    /// the shared model's retained map owner, charge a complete branching
    /// node per entry, including vacant slots, links and allocator overhead.
    /// There are at most n class-map entries and n entries in each temporary
    /// or resulting clock partition; no clock occurs in two final classes.
    #[implements("FR-204-AC-45")]
    pub(super) fn construction_storage_bound(dimensions: usize) -> usize {
        let tree_node = |pair: usize| pair.saturating_mul(16).saturating_add(256);
        std::mem::size_of::<Self>().saturating_add(dimensions.saturating_mul(
            2 * std::mem::size_of::<u64>()
                + 4 * std::mem::size_of::<BTreeSet<usize>>()
                + tree_node(std::mem::size_of::<(u32, BTreeSet<usize>)>())
                + 3 * tree_node(std::mem::size_of::<usize>()),
        ))
    }

    /// Append the race timer, initially zero, with its greatest support plus one.
    #[implements("FR-204-AC-9", "FR-204-AC-11")]
    pub(super) fn with_timer(&self, cap: u64) -> Option<Self> {
        let mut caps = self.caps.clone();
        let mut places = self.places();
        caps.push(cap);
        places.push(ClockPlace::Integer(0));
        Self::of(&caps, &places)
    }

    /// Project away the race timer and compact the remaining fraction classes.
    pub(super) fn without_timer(&self) -> Self {
        let mut next = self.clone();
        if let Some(clock) = next.caps.len().checked_sub(1) {
            next.caps.pop();
            next.integer.pop();
            next.zero.remove(&clock);
            next.saturated.remove(&clock);
            for group in &mut next.open {
                group.remove(&clock);
            }
        }
        next.normalized()
    }

    /// The cap associated with each current live coordinate.
    pub(super) fn caps(&self) -> &[u64] {
        &self.caps
    }

    /// The region of the given places, or `None` when a place is outside its
    /// cap or the classes are not `1..=K` without a gap.
    pub(super) fn of(caps: &[u64], places: &[ClockPlace]) -> Option<Self> {
        if caps.len() != places.len() {
            return None;
        }
        let mut region = Self {
            caps: caps.to_vec(),
            integer: vec![0; caps.len()],
            zero: BTreeSet::new(),
            open: Vec::new(),
            saturated: BTreeSet::new(),
        };
        let mut classes: BTreeMap<u32, BTreeSet<usize>> = BTreeMap::new();
        for (clock, (place, cap)) in places.iter().zip(caps).enumerate() {
            match *place {
                ClockPlace::Integer(integer) if integer < *cap => {
                    region.integer[clock] = integer;
                    region.zero.insert(clock);
                }
                ClockPlace::Open { integer, class }
                    if class >= 1 && integer.checked_add(2).is_some_and(|end| end <= *cap) =>
                {
                    region.integer[clock] = integer;
                    classes.entry(class).or_default().insert(clock);
                }
                ClockPlace::Saturated => {
                    region.integer[clock] = *cap;
                    region.saturated.insert(clock);
                }
                _ => return None,
            }
        }
        let dense = classes
            .keys()
            .zip(1_u32..)
            .all(|(class, want)| *class == want);
        if !dense {
            return None;
        }
        region.open = classes.into_values().collect();
        Some(region)
    }

    /// The places of the clocks, in clock order.
    pub(super) fn places(&self) -> Vec<ClockPlace> {
        match self.places_with(
            &mut (),
            |_, count, seed| Ok::<_, std::convert::Infallible>(vec![seed; count]),
            |_| Ok(()),
        ) {
            Ok(places) => places,
            Err(never) => match never {},
        }
    }

    /// The initializer supplies exactly `caps.len()` Saturated slots. Visits
    /// precede each partition body and each clock access or output overwrite.
    #[implements("FR-204-AC-45")]
    pub(super) fn places_with<C, E>(
        &self,
        context: &mut C,
        initialize: impl FnOnce(&mut C, usize, ClockPlace) -> Result<Vec<ClockPlace>, E>,
        mut visit: impl FnMut(&mut C) -> Result<(), E>,
    ) -> Result<Vec<ClockPlace>, E> {
        let mut places = initialize(context, self.caps.len(), ClockPlace::Saturated)?;
        for clock in &self.zero {
            visit(context)?;
            places[*clock] = ClockPlace::Integer(self.integer[*clock]);
        }
        for (position, class) in self.open.iter().enumerate() {
            visit(context)?;
            for clock in class {
                visit(context)?;
                places[*clock] = ClockPlace::Open {
                    integer: self.integer[*clock],
                    class: u32::try_from(position + 1).unwrap_or(u32::MAX),
                };
            }
        }
        Ok(places)
    }

    /// Whether a delay reaching this region lands on one instant (some clock
    /// is at an integer), not on an open stretch of time.
    pub(super) fn is_instant(&self) -> bool {
        !self.zero.is_empty()
    }

    /// Whether every clock is saturated: time passes and the region stays.
    #[cfg(test)]
    pub(super) fn is_unbounded(&self) -> bool {
        self.zero.is_empty() && self.open.is_empty()
    }

    /// The region first reached by any positive delay.
    #[implements("FR-922-AC-1")]
    #[implements("FR-877-AC-7", "FR-877-AC-10")]
    pub(super) fn successor(&self) -> Self {
        let mut next = self.clone();
        if !self.zero.is_empty() {
            // A clock leaving its last compared integer saturates. Other
            // zero clocks enter the first open fraction class together.
            let mut lowest = BTreeSet::new();
            for clock in &self.zero {
                if self.integer[*clock] + 1 >= self.caps[*clock] {
                    next.integer[*clock] = self.caps[*clock];
                    next.saturated.insert(*clock);
                } else {
                    lowest.insert(*clock);
                }
            }
            next.zero.clear();
            if !lowest.is_empty() {
                next.open.insert(0, lowest);
            }
        } else if let Some(top) = self.open.last() {
            // The clocks of the top class reach the next integer together.
            for clock in top {
                if self.integer[*clock] + 1 == self.caps[*clock] {
                    next.saturated.insert(*clock);
                    next.integer[*clock] = self.caps[*clock];
                } else {
                    next.integer[*clock] += 1;
                    next.zero.insert(*clock);
                }
            }
            next.open.pop();
        }
        next.normalized()
    }

    /// The region after the clock is set to the integer `value`.
    pub(super) fn reset(&self, clock: usize, value: u64) -> Self {
        let mut next = self.clone();
        next.zero.remove(&clock);
        next.saturated.remove(&clock);
        for class in &mut next.open {
            class.remove(&clock);
        }
        if value >= self.caps[clock] {
            next.integer[clock] = self.caps[clock];
            next.saturated.insert(clock);
        } else {
            next.integer[clock] = value;
            next.zero.insert(clock);
        }
        next.normalized()
    }

    /// The representative valuation, one exact rational `(numerator,
    /// denominator)` per clock, in base units: the integer part plus
    /// `class / (K + 1)`; a saturated clock is at its cap.
    pub(super) fn representative(&self) -> Vec<(u64, u64)> {
        let classes = u64::try_from(self.open.len())
            .unwrap_or(u64::MAX)
            .saturating_add(1);
        self.places()
            .into_iter()
            .zip(&self.integer)
            .map(|(place, integer)| match place {
                ClockPlace::Open { class, .. } => (integer * classes + u64::from(class), classes),
                ClockPlace::Integer(_) | ClockPlace::Saturated => (*integer, 1),
            })
            .collect()
    }

    /// The integer vertices of the closure of this region, in clock order.
    /// Open fraction classes form an ordered simplex: each closure vertex
    /// places a prefix of classes at its lower integer and the suffix at its
    /// upper integer. A saturated clock records its closure's lower boundary;
    /// its value above that boundary is forgotten by the region.
    #[implements("FR-922-AC-5")]
    pub(super) fn corners(&self) -> Vec<Vec<u64>> {
        (0..=self.open.len())
            .map(|split| {
                (0..self.caps.len())
                    .map(|clock| {
                        if self.saturated.contains(&clock) {
                            self.caps[clock].saturating_sub(1)
                        } else if let Some(class) = self
                            .open
                            .iter()
                            .position(|members| members.contains(&clock))
                        {
                            self.integer[clock] + u64::from(class >= split)
                        } else {
                            self.integer[clock]
                        }
                    })
                    .collect()
            })
            .collect()
    }

    /// A unit-time corner move within this actual region. The caller separately
    /// establishes source delay admissibility and supplies only live clocks.
    #[implements("FR-922-AC-13")]
    pub(super) fn unit_corner(&self, corner: &[u64]) -> Option<Vec<u64>> {
        let corners = self.corners();
        if !corners.iter().any(|candidate| candidate == corner) {
            return None;
        }
        let next = corner
            .iter()
            .enumerate()
            .map(|(clock, value)| {
                if self.saturated.contains(&clock) {
                    Some(*value)
                } else {
                    value.checked_add(1)
                }
            })
            .collect::<Option<Vec<_>>>()?;
        corners.contains(&next).then_some(next)
    }

    /// The actual immediate successor sharing this closure corner. A common
    /// closed endpoint never substitutes for the successor's region label.
    #[implements("FR-922-AC-13")]
    pub(super) fn successor_at_corner(&self, corner: &[u64]) -> Option<Self> {
        if !self.corners().iter().any(|candidate| candidate == corner) {
            return None;
        }
        let successor = self.successor();
        successor
            .corners()
            .iter()
            .any(|candidate| candidate == corner)
            .then_some(successor)
    }

    /// Image of a qualified simultaneous old-coordinate map, followed by
    /// integer resets, on the target's live coordinate family. `origins` uses
    /// indices in this region; a newly live slot needs an explicit reset.
    /// The caller authenticates the map and admits its storage/work first.
    #[implements("FR-922-AC-14")]
    pub(super) fn post_at_corner(
        &self,
        corner: &[u64],
        caps: &[u64],
        origins: &[Option<usize>],
        resets: &[(usize, u64)],
    ) -> Option<(Self, Vec<u64>)> {
        if caps.len() != origins.len()
            || caps.contains(&0)
            || !self.corners().iter().any(|candidate| candidate == corner)
            || resets.iter().any(|(at, _)| *at >= caps.len())
        {
            return None;
        }
        let source = self.places();
        let mut places = Vec::with_capacity(caps.len());
        let mut target_corner = Vec::with_capacity(caps.len());
        for (at, (cap, origin)) in caps.iter().zip(origins).enumerate() {
            // Resets override carries, and repeated resets use their authored
            // last value, as the qualified physical post does.
            let reset = resets.iter().rev().find(|(target, _)| *target == at);
            let (place, coordinate) = if let Some((_, value)) = reset {
                (ClockPlace::Integer(*value), *value)
            } else {
                let from = (*origin)?;
                let place = *source.get(from)?;
                if matches!(place, ClockPlace::Saturated) && *self.caps.get(from)? < *cap {
                    return None;
                }
                (place, *corner.get(from)?)
            };
            let place = match place {
                ClockPlace::Integer(value) if value >= *cap => ClockPlace::Saturated,
                ClockPlace::Open { integer, .. } if integer >= cap - 1 => ClockPlace::Saturated,
                other => other,
            };
            target_corner.push(if matches!(place, ClockPlace::Saturated) {
                cap - 1
            } else {
                coordinate
            });
            places.push(place);
        }
        let surviving: BTreeSet<_> = places
            .iter()
            .filter_map(|place| match place {
                ClockPlace::Open { class, .. } => Some(*class),
                _ => None,
            })
            .collect();
        for place in &mut places {
            if let ClockPlace::Open { class, .. } = place {
                *class = u32::try_from(surviving.range(..=*class).count()).ok()?;
            }
        }
        let target = Self::of(caps, &places)?;
        target
            .corners()
            .contains(&target_corner)
            .then_some((target, target_corner))
    }

    fn normalized(mut self) -> Self {
        self.open.retain(|class| !class.is_empty());
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::Value;

    fn parse(text: &str) -> ClockPlace {
        match text.as_bytes()[0] {
            b's' => ClockPlace::Saturated,
            b'i' => ClockPlace::Integer(text[1..].parse().expect("an integer")),
            _ => {
                let (integer, class) = text[1..].split_once('.').expect("o<integer>.<class>");
                ClockPlace::Open {
                    integer: integer.parse().expect("an integer"),
                    class: class.parse().expect("a class"),
                }
            }
        }
    }

    fn places(value: &Value) -> Vec<ClockPlace> {
        value
            .as_array()
            .expect("places")
            .iter()
            .map(|place| parse(place.as_str().expect("a place")))
            .collect()
    }

    /// Run every fixture case against `successor`; the first mismatch is the
    /// error. `None` when the fixture is not on disk (a packaged crate).
    fn run_fixture(successor: impl Fn(&Region) -> Region) -> Option<Result<(), String>> {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../testdata/timed/region_paths.json"
        );
        let text = std::fs::read_to_string(path).ok()?;
        let fixture: Value = serde_json::from_str(&text).expect("the fixture is JSON");
        for case in fixture["cases"].as_array().expect("cases") {
            let name = case["name"].as_str().expect("a name");
            let caps: Vec<u64> = case["caps"]
                .as_array()
                .expect("caps")
                .iter()
                .map(|cap| cap.as_u64().expect("a cap"))
                .collect();
            let mut region: Option<Region> = None;
            for step in case["steps"].as_array().expect("steps") {
                let next = match step["op"].as_str().expect("an op") {
                    "start" => Region::of(&caps, &places(&step["places"]))
                        .ok_or_else(|| format!("{name}: the start places are invalid")),
                    "succ" => Ok(successor(region.as_ref().expect("a start"))),
                    "reset" => Ok(region.as_ref().expect("a start").reset(
                        usize::try_from(step["clock"].as_u64().expect("a clock")).expect("fits"),
                        step["value"].as_u64().expect("a value"),
                    )),
                    other => Err(format!("{name}: unknown op {other}")),
                };
                let next = match next {
                    Ok(next) => next,
                    Err(failure) => return Some(Err(failure)),
                };
                if let Some(expect) = step.get("expect") {
                    if next.places() != places(expect) {
                        return Some(Err(format!(
                            "{name}: expected {expect}, got {:?}",
                            next.places()
                        )));
                    }
                }
                region = Some(next);
            }
        }
        Some(Ok(()))
    }

    #[trace("FR-922-AC-1")]
    #[test]
    fn the_producer_successor_follows_the_hand_paths() {
        if let Some(outcome) = run_fixture(Region::successor) {
            outcome.expect("every hand path is followed");
        }
    }

    #[trace("FR-922-AC-5")]
    #[test]
    fn region_closure_corners_follow_fraction_class_order() {
        let region = Region::of(
            &[3, 3, 3, 3],
            &[
                ClockPlace::Integer(0),
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 1,
                    class: 2,
                },
                ClockPlace::Saturated,
            ],
        )
        .expect("ordered open classes form a region");

        assert_eq!(
            region.corners(),
            vec![vec![0, 1, 2, 2], vec![0, 0, 2, 2], vec![0, 0, 1, 2]],
            "each vertex switches the ordered open classes from upper to lower",
        );
    }

    #[trace("FR-922-AC-14")]
    #[test]
    fn general_post_image_keeps_simultaneous_carries_resets_and_live_ranks() {
        let source = Region::of(
            &[4, 4, 4],
            &[
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 2,
                },
                ClockPlace::Saturated,
            ],
        )
        .unwrap();
        let (swapped, corner) = source
            .post_at_corner(&[0, 1, 3], &[4, 4], &[Some(1), Some(0)], &[])
            .expect("simultaneous old-coordinate swap");
        assert_eq!(
            swapped.places(),
            vec![
                ClockPlace::Open {
                    integer: 0,
                    class: 2
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
            ]
        );
        assert_eq!(corner, vec![1, 0]);
        let (post, corner) = source
            .post_at_corner(
                &[0, 1, 3],
                &[4, 4, 2, 2],
                &[Some(1), Some(0), Some(2), None],
                &[(1, 1), (3, 0)],
            )
            .expect("qualified resets and smaller destination cap");
        assert_eq!(
            post.places(),
            vec![
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
                ClockPlace::Integer(1),
                ClockPlace::Saturated,
                ClockPlace::Integer(0),
            ]
        );
        assert_eq!(corner, vec![1, 1, 1, 0]);
        let (reset, corner) = source
            .post_at_corner(&[0, 1, 3], &[4], &[None], &[(0, 1), (0, 2)])
            .expect("last authored reset overrides an absent origin");
        assert_eq!(reset.places(), vec![ClockPlace::Integer(2)]);
        assert_eq!(corner, vec![2]);
    }

    #[trace("FR-922-AC-14")]
    #[test]
    fn general_post_image_refuses_unknown_live_ages_and_lost_saturated_order() {
        let source = Region::of(&[3], &[ClockPlace::Saturated]).unwrap();
        assert!(source.post_at_corner(&[2], &[4], &[Some(0)], &[]).is_none());
        assert!(source.post_at_corner(&[2], &[3], &[None], &[]).is_none());
        assert!(source.post_at_corner(&[1], &[3], &[Some(0)], &[]).is_none());
        assert!(source.post_at_corner(&[2], &[3], &[], &[]).is_none());
        assert!(source.post_at_corner(&[2], &[3], &[Some(1)], &[]).is_none());
        assert!(source.post_at_corner(&[2], &[0], &[Some(0)], &[]).is_none());
        assert!(source
            .post_at_corner(&[2], &[3], &[Some(0)], &[(1, 0)])
            .is_none());
    }

    #[trace("FR-922-AC-13")]
    #[test]
    fn general_wait_primitives_keep_the_actual_region_and_positive_plateaus() {
        let open = Region::of(
            &[2, 2],
            &[
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 2,
                },
            ],
        )
        .expect("two ordered live fractions");
        assert_eq!(open.unit_corner(&[0, 0]), Some(vec![1, 1]));
        assert_eq!(open.unit_corner(&[0, 1]), None);
        assert_eq!(open.unit_corner(&[1]), None);
        assert_eq!(open.unit_corner(&[u64::MAX, u64::MAX]), None);
        let boundary = open
            .successor_at_corner(&[1, 1])
            .expect("top fraction hits first");
        assert_eq!(
            boundary.places(),
            vec![
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
                ClockPlace::Integer(1)
            ]
        );
        assert_eq!(open.successor_at_corner(&[0, 0]), None);
        let mixed = Region::of(
            &[3, 2],
            &[
                ClockPlace::Saturated,
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
            ],
        )
        .expect("mixed live region");
        assert_eq!(mixed.unit_corner(&[2, 0]), Some(vec![2, 1]));
        assert_eq!(mixed.unit_corner(&[2, 1]), None);
        let saturated = Region::of(&[3], &[ClockPlace::Saturated]).expect("saturated");
        assert_eq!(saturated.unit_corner(&[2]), Some(vec![2]));
        let empty = Region::of(&[], &[]).expect("no live clocks");
        assert_eq!(empty.unit_corner(&[]), Some(vec![]));
    }

    /// A successor that jumps every clock to its next integer skips the
    /// regions between two integer crossings: the fixture catches it.
    #[trace("FR-922-AC-1")]
    #[test]
    fn a_successor_that_skips_the_region_between_two_integer_crossings_is_caught() {
        let skipping = |region: &Region| region.successor().successor();
        if let Some(outcome) = run_fixture(skipping) {
            assert!(
                outcome.is_err(),
                "the fixture must reject a skipping successor"
            );
        }
    }

    #[trace("FR-922-AC-1")]
    #[test]
    fn an_all_saturated_region_is_unbounded_and_its_own_successor() {
        let region = Region::of(&[2, 3], &[ClockPlace::Saturated, ClockPlace::Saturated])
            .expect("valid places");
        assert!(region.is_unbounded());
        assert_eq!(region.successor(), region);
    }

    #[trace("FR-922-AC-1")]
    #[test]
    fn a_clock_at_its_largest_constant_saturates_on_positive_delay() {
        let at_cap_minus_one = Region::of(&[2], &[ClockPlace::Integer(1)])
            .expect("an integer below the cap is a region");
        let above = at_cap_minus_one.successor();
        assert_eq!(
            above.places(),
            vec![ClockPlace::Saturated],
            "every value above the largest compared constant is saturated",
        );
    }

    #[trace("FR-922-AC-1")]
    #[test]
    fn the_representative_separates_the_classes_inside_one_integer_part() {
        let region = Region::of(
            &[3, 3],
            &[
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 2,
                },
            ],
        )
        .expect("valid places");
        // 1/3 and 2/3.
        assert_eq!(region.representative(), vec![(1, 3), (2, 3)]);
    }

    #[trace("FR-920-AC-1")]
    #[test]
    fn places_with_a_class_gap_or_above_the_cap_are_refused() {
        assert!(Region::of(
            &[3],
            &[ClockPlace::Open {
                integer: 0,
                class: 2
            }]
        )
        .is_none());
        assert!(Region::of(
            &[3],
            &[ClockPlace::Open {
                integer: 2,
                class: 1
            }]
        )
        .is_none());
        assert!(Region::of(&[3], &[ClockPlace::Integer(3)]).is_none());
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn caller_initialized_projection_preserves_literal_whole_region_shapes() {
        use ClockPlace::{Integer, Open, Saturated};
        let cases = [
            (vec![], vec![]),
            (vec![2, 3], vec![Saturated, Saturated]),
            (vec![2, 3], vec![Integer(0), Integer(2)]),
            (
                vec![4, 4, 4, 4, 4],
                vec![
                    Open {
                        integer: 1,
                        class: 2,
                    },
                    Integer(3),
                    Open {
                        integer: 0,
                        class: 1,
                    },
                    Saturated,
                    Open {
                        integer: 2,
                        class: 2,
                    },
                ],
            ),
        ];
        for (caps, expected) in cases {
            let region = Region::of(&caps, &expected).expect("literal native region");
            let before = region.clone();
            let projected = region
                .places_with(
                    &mut (),
                    |_, count, seed| {
                        assert_eq!(count, expected.len());
                        assert_eq!(seed, Saturated);
                        Ok::<_, std::convert::Infallible>(vec![seed; count])
                    },
                    |_| Ok(()),
                )
                .unwrap();
            assert_eq!(projected, expected);
            assert_eq!(
                region.places(),
                expected,
                "legacy delegates the same projection"
            );
            assert_eq!(region, before);
            let with_timer = region.with_timer(2).expect("native appended COMMIT");
            let mut complete = expected;
            complete.push(Integer(0));
            assert_eq!(with_timer.places(), complete);
        }
    }
}
