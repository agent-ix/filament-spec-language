// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent ordinary elapsed corner product over authenticated reset laws.

use filament_exact::{Integer, ObjectReference, Rational, RationalArithmetic};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::TimedSystem;
use ix_trace_rs::implements;

use super::interval::Interval;
use super::kernel::{Grid, Source};
use super::proper::Budget;
use super::{outside, zero};
use crate::probability_certificate::document::timed::region::CheckerRegion;
use crate::probability_certificate::document::{
    exceeded, ProbabilityDocumentError as Error, ProbabilityDocumentLimit,
};
use crate::probability_certificate::ProbabilityKeyAdmission;
use crate::{
    ClockPlace, Corner, DigitalTail, ProbabilityProductKey, ProductAction, RegionClock, RegionKey,
};

pub(super) struct Product {
    pub(super) nodes: Vec<Node>,
    pub(super) roots: Vec<usize>,
}

pub(super) struct Node {
    pub(super) key: ProbabilityProductKey,
    pub(super) root: usize,
    pub(super) region: CheckerRegion,
    pub(super) corner: Vec<u64>,
    pub(super) span: Interval,
    pub(super) elapsed: Rational,
    pub(super) actions: Vec<Action>,
}

pub(super) struct Action {
    pub(super) name: ProductAction,
    pub(super) cost: Rational,
    pub(super) successors: Vec<(usize, Rational)>,
}

struct Context<'a, 's, 'm, 'b, 'budget> {
    timed: &'a TimedSystem<'s, 'm>,
    source: &'a Source,
    grid: &'a Grid,
    binding: Option<&'a ObjectReference>,
    budget: &'b mut Budget<'budget>,
    active: Vec<usize>,
    caps: Vec<u64>,
    edges: usize,
}

impl Context<'_, '_, '_, '_, '_> {
    fn key(
        &mut self,
        root: usize,
        places: &[ClockPlace],
        corner: &[u64],
    ) -> Result<ProbabilityProductKey, Error> {
        let mut clocks = Vec::new();
        let mut coordinates = Vec::new();
        let mut active = 0;
        for (index, live) in self.source.live.iter().enumerate() {
            self.budget.work(1)?;
            let (place, coordinate) = if *live {
                let result = (
                    *places.get(active).ok_or_else(outside)?,
                    *corner.get(active).ok_or_else(outside)?,
                );
                active += 1;
                result
            } else {
                (ClockPlace::Integer(0), 0)
            };
            self.budget.push(
                &mut clocks,
                RegionClock {
                    identity: serde_json::Value::Null,
                    cap: self.grid.caps[index],
                    place,
                },
            )?;
            let coordinate = coordinate
                .checked_mul(self.grid.subdivisions)
                .ok_or(Error::KeySizeOverflow)?;
            self.budget.push(&mut coordinates, coordinate)?;
        }
        if active != places.len() || active != corner.len() {
            return Err(outside());
        }
        let key = RegionKey {
            binding: None,
            discrete: serde_json::Value::Null,
            unit: serde_json::Value::Null,
            scale: self.grid.scale,
            clocks,
            claim_clocks: Vec::new(),
            tail: DigitalTail::Running,
            monitor: None,
            accumulator: None,
            pending: None,
            corner: Some(Corner {
                coordinates,
                ticks_per_unit: self.grid.subdivisions,
            }),
        };
        let mut admission = ProbabilityKeyAdmission::new(
            self.budget.meter,
            self.budget.storage,
            self.budget.limits.storage_bytes,
            self.budget.cancel,
        );
        key.encode_from_canonical_with_budget(
            &self.source.keys[root],
            &self.grid.identities,
            self.binding,
            &self.timed.source().unit_node,
            IdentityLimits::default(),
            &mut admission,
            self.budget.cancel,
        )
        .map_err(|error| admission.refusal(error))
    }

    fn span(
        &mut self,
        root: usize,
        places: &[ClockPlace],
        corner: &[u64],
    ) -> Result<(Interval, Rational), Error> {
        let tracking = match self.source.tracking[root] {
            Some(original) => self
                .active
                .iter()
                .position(|index| *index == original)
                .ok_or_else(outside)?,
            None if self.source.roots[root].goal => {
                for (place, corner) in places.iter().zip(corner) {
                    self.budget.work(1)?;
                    if *place != ClockPlace::Integer(0) || *corner != 0 {
                        return Err(outside());
                    }
                }
                return Ok((
                    Interval {
                        lower: zero(),
                        lower_included: true,
                        upper: Some((zero(), true)),
                    },
                    zero(),
                ));
            }
            None => return Err(outside()),
        };
        let (whole, open) = match places.get(tracking).ok_or_else(outside)? {
            ClockPlace::Integer(value) => (*value, false),
            ClockPlace::Open { integer, class: 1 } => (*integer, true),
            ClockPlace::Open { .. } | ClockPlace::Saturated => return Err(outside()),
        };
        let elapsed = *corner.get(tracking).ok_or_else(outside)?;
        for ((place, cap), coordinate) in places.iter().zip(&self.caps).zip(corner) {
            self.budget.work(1)?;
            let expected = if open {
                if whole >= cap.saturating_sub(1) {
                    ClockPlace::Saturated
                } else {
                    ClockPlace::Open {
                        integer: whole,
                        class: 1,
                    }
                }
            } else if whole >= *cap {
                ClockPlace::Saturated
            } else {
                ClockPlace::Integer(whole)
            };
            if *place != expected || *coordinate != elapsed.min(cap.saturating_sub(1)) {
                return Err(outside());
            }
        }
        let lower = physical(whole, self.grid.scale, self.budget)?;
        let upper = physical(
            if open {
                whole.checked_add(1).ok_or(Error::KeySizeOverflow)?
            } else {
                whole
            },
            self.grid.scale,
            self.budget,
        )?;
        let span = Interval {
            lower,
            lower_included: !open,
            upper: Some((upper, !open)),
        };
        Ok((span, physical(elapsed, self.grid.scale, self.budget)?))
    }

    fn insert(
        &mut self,
        product: &mut Product,
        root: usize,
        region: CheckerRegion,
        corner: Vec<u64>,
    ) -> Result<Option<usize>, Error> {
        self.budget.work(self.active.len())?;
        self.budget.retain(
            self.active
                .len()
                .saturating_mul(std::mem::size_of::<ClockPlace>()),
        )?;
        let places = region.places();
        if !self.source.roots[root].goal {
            let original = self.source.tracking[root].ok_or_else(outside)?;
            let tracking = self
                .active
                .iter()
                .position(|index| *index == original)
                .ok_or_else(outside)?;
            if places.get(tracking) == Some(&ClockPlace::Saturated) {
                return Ok(None);
            }
        }
        let (span, elapsed) = self.span(root, &places, &corner)?;
        if !self.source.roots[root].goal {
            let mut upper: Option<&Rational> = None;
            let mut included = false;
            for action in &self.source.roots[root].actions {
                self.budget.work(1)?;
                let order = match upper {
                    None => std::cmp::Ordering::Greater,
                    Some(old) => self.budget.compare(&action.upper, old)?,
                };
                if order.is_gt() {
                    upper = Some(&action.upper);
                    included = action.upper_included;
                } else if order.is_eq() {
                    included |= action.upper_included;
                }
            }
            let end = upper.ok_or_else(outside)?;
            let Some((span_end, span_included)) = &span.upper else {
                return Err(outside());
            };
            let order = self.budget.compare(span_end, end)?;
            if order.is_gt() || (order.is_eq() && *span_included && !included) {
                return Ok(None);
            }
        }
        for (index, node) in product.nodes.iter().enumerate() {
            self.budget
                .work(self.active.len().saturating_mul(3).saturating_add(1))?;
            if node.root == root && node.region == region && node.corner == corner {
                return Ok(Some(index));
            }
        }
        let count = product.nodes.len().saturating_add(1);
        if count > self.budget.limits.states {
            return Err(exceeded(
                ProbabilityDocumentLimit::States,
                u64::try_from(self.budget.limits.states).unwrap_or(u64::MAX),
                u64::try_from(count).unwrap_or(u64::MAX),
            ));
        }
        let key = self.key(root, &places, &corner)?;
        self.budget.push(
            &mut product.nodes,
            Node {
                key,
                root,
                region,
                corner,
                span,
                elapsed,
                actions: Vec::new(),
            },
        )?;
        Ok(Some(count - 1))
    }

    fn action(&mut self, product: &mut Product, node: usize, action: Action) -> Result<(), Error> {
        self.budget.work(action.successors.len())?;
        let next = self
            .edges
            .checked_add(action.successors.len())
            .ok_or(Error::KeySizeOverflow)?;
        if next > self.budget.limits.edges {
            return Err(exceeded(
                ProbabilityDocumentLimit::Edges,
                u64::try_from(self.budget.limits.edges).unwrap_or(u64::MAX),
                u64::try_from(next).unwrap_or(u64::MAX),
            ));
        }
        self.budget.push(&mut product.nodes[node].actions, action)?;
        self.edges = next;
        Ok(())
    }
}

/// Pre-admit all native region primitive buffers. U0 geometry has one nonzero
/// fraction class: at most two closure vertices. A cell is bounded by three
/// u64 words; every owned caps/cells copy, rank scratch and vertex row is paid
/// before invoking the existing checker primitive. The quadratic work bound
/// covers rank sorting/comparison even when every active coordinate is present.
fn primitive(budget: &mut Budget<'_>, dimensions: usize) -> Result<(), Error> {
    budget.work(
        dimensions
            .saturating_add(1)
            .saturating_pow(2)
            .saturating_mul(8),
    )?;
    let cell_bound = 3_usize.saturating_mul(std::mem::size_of::<u64>());
    let region_copy =
        dimensions.saturating_mul(cell_bound.saturating_add(std::mem::size_of::<u64>()));
    // Two owned region copies, geometric Vec growth of the rank scratch,
    // and four complete vertex rows plus their owning Vec headers.
    let ranks = dimensions
        .saturating_mul(2)
        .saturating_mul(std::mem::size_of::<u32>());
    let vertices = dimensions
        .saturating_mul(4)
        .saturating_mul(std::mem::size_of::<u64>())
        .saturating_add(4_usize.saturating_mul(std::mem::size_of::<Vec<u64>>()));
    budget.retain(
        region_copy
            .saturating_mul(2)
            .saturating_add(ranks)
            .saturating_add(vertices),
    )
}

#[implements("FR-921-AC-37", "FR-922-AC-15", "FR-921-AC-29")]
pub(super) fn reconstruct(
    timed: &TimedSystem<'_, '_>,
    source: &Source,
    grid: &Grid,
    binding: Option<&ObjectReference>,
    budget: &mut Budget<'_>,
) -> Result<Product, Error> {
    let mut active = Vec::new();
    let mut caps = Vec::new();
    let mut places = Vec::new();
    for (index, live) in source.live.iter().enumerate() {
        budget.work(1)?;
        if *live {
            budget.push(&mut active, index)?;
            budget.push(&mut caps, *grid.caps.get(index).ok_or_else(outside)?)?;
            budget.push(&mut places, ClockPlace::Integer(0))?;
        }
    }
    let mut context = Context {
        timed,
        source,
        grid,
        binding,
        budget,
        active,
        caps,
        edges: 0,
    };
    let mut product = Product {
        nodes: Vec::new(),
        roots: Vec::new(),
    };
    for root in 0..source.roots.len() {
        primitive(context.budget, context.active.len())?;
        let region = CheckerRegion::from_places(&context.caps, &places).ok_or_else(outside)?;
        let mut corner = Vec::new();
        for _ in &context.active {
            context.budget.push(&mut corner, 0)?;
        }
        let index = context
            .insert(&mut product, root, region, corner)?
            .ok_or_else(outside)?;
        context.budget.push(&mut product.roots, index)?;
    }
    let mut at = 0;
    while at < product.nodes.len() {
        context.budget.work(1)?;
        let root = product.nodes[at].root;
        if source.roots[root].goal {
            at += 1;
            continue;
        }
        primitive(context.budget, context.active.len())?;
        let unit = product.nodes[at]
            .region
            .unit_corner(&product.nodes[at].corner);
        if let Some(corner) = unit {
            primitive(context.budget, context.active.len())?;
            let region = product.nodes[at].region.clone();
            if let Some(target) = context.insert(&mut product, root, region, corner)? {
                let cost = physical(1, grid.scale, context.budget)?;
                let mut successors = Vec::new();
                context
                    .budget
                    .push(&mut successors, (target, super::one()))?;
                context.action(
                    &mut product,
                    at,
                    Action {
                        name: ProductAction::UnitDelay,
                        cost,
                        successors,
                    },
                )?;
            }
        }
        primitive(context.budget, context.active.len())?;
        let next = product.nodes[at]
            .region
            .successor_at_corner(&product.nodes[at].corner);
        if let Some(region) = next {
            if region != product.nodes[at].region {
                let mut corner = Vec::new();
                for coordinate in &product.nodes[at].corner {
                    context.budget.push(&mut corner, *coordinate)?;
                }
                if let Some(target) = context.insert(&mut product, root, region, corner)? {
                    let mut successors = Vec::new();
                    context
                        .budget
                        .push(&mut successors, (target, super::one()))?;
                    context.action(
                        &mut product,
                        at,
                        Action {
                            name: ProductAction::UnitDelay,
                            cost: zero(),
                            successors,
                        },
                    )?;
                }
            }
        }
        for (law, action) in source.roots[root].actions.iter().enumerate() {
            context.budget.work(1)?;
            let interval = Interval {
                lower: context.budget.copy(&action.lower)?,
                lower_included: action.lower_included,
                upper: Some((context.budget.copy(&action.upper)?, action.upper_included)),
            };
            if !interval.covers(&product.nodes[at].span, context.budget)? {
                continue;
            }
            let mut successors = Vec::new();
            for (target, probability) in &action.successors {
                let probability = context.budget.copy(probability)?;
                context
                    .budget
                    .push(&mut successors, (product.roots[*target], probability))?;
            }
            let schedule = {
                let mut admission = ProbabilityKeyAdmission::new(
                    context.budget.meter,
                    context.budget.storage,
                    context.budget.limits.storage_bytes,
                    context.budget.cancel,
                );
                crate::Schedule::read_canonical_with_budget(
                    source.schedules[root][law].as_bytes(),
                    IdentityLimits::default(),
                    &mut admission,
                    context.budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?
            };
            context.action(
                &mut product,
                at,
                Action {
                    name: ProductAction::Identity(schedule),
                    cost: zero(),
                    successors,
                },
            )?;
        }
        if product.nodes[at].actions.is_empty() {
            return Err(outside());
        }
        at += 1;
    }
    Ok(product)
}

pub(super) fn physical(ticks: u64, scale: u64, budget: &mut Budget<'_>) -> Result<Rational, Error> {
    budget.calculate(RationalArithmetic::Divide(
        &Rational::from_integer(Integer::from(ticks)),
        &Rational::from_integer(Integer::from(scale)),
    ))
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use filament_exact::Cancel;
    use ix_trace_rs::trace;

    pub(in crate::probability_certificate::document::timed::fair_elapsed) fn with_fixture<T>(
        run: impl FnOnce(&TimedSystem<'_, '_>, &mut Source, &Grid, &mut Budget<'_>) -> T,
    ) -> T {
        let world = crate::timed_world::world(
            &crate::timed_world::document(&["x", "y"], &[("finish", &["late", "x", "y"])]),
            crate::timed_hand_models::PROFILES,
            &format!("{}\
                pre Ready using v on M::Call::finish {{ not self.late and self.x >= 1 ms }}\n\
                post Done using v on M::Call::finish {{ self.late and self.x = 0 ms and self.y = 0 ms }}\n\
                time invariant Bound when {{ not self.late }} {{ self.x <= 2 ms }}\n\
                probabilistic Mean using inf on M over (c: M::Call) under every scheduler on origin \
                {{ expected elapsed until holds(c.late) >= 1 ms }}\n", crate::timed_world::DENSE),
        );
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Mean")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        // Trusted fixture setup uses the actual concrete source owner. This
        // tests the separately budgeted symbolic constructor, not source auth.
        let initial = timed.initial().expect("initial states").pop().unwrap();
        let delayed = timed
            .delay(&initial, &super::super::one())
            .unwrap()
            .unwrap();
        let steps = timed.steps(&delayed).unwrap();
        assert_eq!(steps.len(), 1);
        let (step, post) = &steps[0];
        let scheduled = system.scheduled_transition(step.transition()).unwrap();
        let cancel = Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.storage_bytes = 64_000_000;
        limits.states = 512;
        limits.edges = 2048;
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let (first_key, last_key, schedule) = {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                limits.storage_bytes,
                &cancel,
            );
            let first = system
                .state_key_bytes_with_budget(
                    initial.discrete(),
                    IdentityLimits::default(),
                    &mut admission,
                    &cancel,
                )
                .unwrap();
            let last = system
                .state_key_bytes_with_budget(
                    post.discrete(),
                    IdentityLimits::default(),
                    &mut admission,
                    &cancel,
                )
                .unwrap();
            let schedule = super::super::super::source_action::schedule_transition(
                &system,
                &scheduled,
                IdentityLimits::default(),
                &mut admission,
                &cancel,
            )
            .unwrap();
            (first, last, schedule)
        };
        let mut identities = Vec::new();
        for place in timed.places() {
            let field = timed.model().clock(place.clock()).unwrap();
            let owner = field.owner();
            let owner = owner.original();
            let declaring = fsl_semantics::model::key::model_node_key(
                owner.package(),
                "model",
                "object_type",
                owner.node(),
            )
            .unwrap();
            let receiver: serde_json::Value = serde_json::from_str(
                &fsl_eval::simulation::model::reference_canonical_text(place.object()).unwrap(),
            )
            .unwrap();
            identities.push(
                serde_json::to_vec(&serde_json::json!([
                    fsl_foundation::node_wire::node_key_to_json(&declaring).unwrap(),
                    field.name(),
                    receiver,
                ]))
                .unwrap(),
            );
        }
        let mut source = Source {
            roots: vec![
                super::super::proper::Root {
                    goal: false,
                    actions: vec![super::super::proper::Action {
                        lower: super::super::one(),
                        upper: Rational::from_integer(Integer::from(2_u64)),
                        lower_included: true,
                        upper_included: true,
                        successors: vec![(1, super::super::one())],
                    }],
                },
                super::super::proper::Root {
                    goal: true,
                    actions: Vec::new(),
                },
            ],
            keys: vec![first_key, last_key],
            schedules: vec![vec![schedule], Vec::new()],
            live: vec![true, true],
            tracking: vec![Some(0), None],
        };
        let grid = Grid {
            scale: 1,
            subdivisions: 3,
            caps: vec![3, 1],
            identities,
        };
        run(&timed, &mut source, &grid, &mut budget)
    }

    #[trace("FR-921-AC-37", "FR-922-AC-15")]
    #[test]
    fn ordinary_primitives_preserve_all_law_endpoints_and_reset_both_clocks() {
        with_fixture(|timed, source, grid, budget| {
            let product = reconstruct(timed, source, grid, None, budget).unwrap();
            assert_eq!(product.nodes.len(), 8);
            super::super::correspondence::check(source, &product, budget).unwrap();
            let mut operations = 0;
            let mut positive_waits = 0;
            for node in &product.nodes {
                for action in &node.actions {
                    match &action.name {
                        ProductAction::UnitDelay => {
                            positive_waits += usize::from(action.cost == super::super::one())
                        }
                        ProductAction::Identity(_) => {
                            operations += 1;
                            assert_eq!(action.cost, zero());
                            let after = &product.nodes[action.successors[0].0];
                            assert_eq!(after.corner, vec![0, 0]);
                            assert_eq!(after.elapsed, zero());
                        }
                        _ => panic!("only actual operations and elapsed primitives"),
                    }
                }
            }
            assert_eq!(operations, 4);
            assert_eq!(positive_waits, 2);
        });
    }

    #[trace("FR-921-AC-37", "FR-922-AC-15")]
    #[test]
    fn invented_wait_cost_is_rejected_by_the_tracking_coordinate() {
        with_fixture(|timed, source, grid, budget| {
            let mut product = reconstruct(timed, source, grid, None, budget).unwrap();
            product.nodes[0].actions[0].cost = super::super::one();
            assert!(super::super::correspondence::check(source, &product, budget).is_err());
        });
    }

    #[trace("FR-921-AC-37", "FR-922-AC-15")]
    #[test]
    fn omitting_a_law_endpoint_is_rejected_even_with_a_proper_later_exit() {
        with_fixture(|timed, source, grid, budget| {
            let mut product = reconstruct(timed, source, grid, None, budget).unwrap();
            for node in &mut product.nodes {
                if node.elapsed == super::super::one() {
                    node.actions
                        .retain(|action| !matches!(action.name, ProductAction::Identity(_)));
                }
            }
            assert!(product
                .nodes
                .iter()
                .all(|node| source.roots[node.root].goal || !node.actions.is_empty()));
            assert!(super::super::correspondence::check(source, &product, budget).is_err());
        });
    }
}
