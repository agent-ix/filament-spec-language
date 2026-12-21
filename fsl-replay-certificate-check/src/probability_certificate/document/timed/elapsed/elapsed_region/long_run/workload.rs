// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent PM-2 shares at original Ready; no probability over free proposals.

use super::*;

#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
fn arithmetic(
    operation: filament_exact::RationalArithmetic<'_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Rational, Error> {
    let value = crate::probability_certificate::document::arithmetic(
        operation,
        budget.meter,
        budget.cancel,
    )?;
    crate::probability_certificate::document::check_scalar(&value, budget.limits)?;
    Ok(value)
}

#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
fn buffer<T>(len: usize, budget: &mut Budget<'_, '_>) -> Result<Vec<T>, Error> {
    budget.work(len)?;
    let bytes = len
        .checked_mul(std::mem::size_of::<T>())
        .ok_or(Error::KeySizeOverflow)?;
    budget.retain(bytes)?;
    let mut result = Vec::new();
    result.try_reserve_exact(len).map_err(|_| {
        Error::KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
            requested: bytes,
        })
    })?;
    Ok(result)
}

/// Original legal windows decide scheduler freedom before abstract routing.
#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
pub(super) fn note_choices(
    graph: &mut SourceGraph,
    current: &SourceNode,
    claim: &CheckedProbabilisticClaim,
    source: &SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    if !matches!(claim.scheduler(), ProbScheduler::Workload(_)) || graph.residual_choice {
        return Ok(());
    }
    let SourceContext {
        timed, caps, scale, ..
    } = *source;
    let free = plans::eligible_racers(&current.frame, &[], source, budget)?;
    if free.is_empty() {
        return Ok(());
    }
    let given = given::conditioned_racers(&current.frame, timed, scale, caps, budget)?;
    if given.is_empty() && budget.quiescent(timed, &current.frame.state)? {
        graph.residual_choice = true;
        return Ok(());
    }
    let live_caps = current
        .frame
        .live_slots
        .iter()
        .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
        .collect::<Result<Vec<_>, _>>()?;
    for racer in free {
        let (cell, ages) = law_cell::LawCell::new(
            &current.frame.region,
            &current.frame.live_slots,
            &live_caps,
            caps.len(),
            1,
            budget,
        )?;
        let windows = plans::windows(&cell, &ages, 0, &racer, &current.frame, source, budget)?;
        if windows.is_empty() {
            return Err(unavailable());
        }
        for left in &windows {
            for right in &windows {
                if !left.same_unique_proposal(right, 0, budget)? {
                    graph.residual_choice = true;
                    return Ok(());
                }
            }
        }
    }
    Ok(())
}

#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
fn same_data_effect(
    left: &GuardedStep,
    right: &GuardedStep,
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<bool, Error> {
    Ok(
        discrete_key(timed, left.post(), budget)? == discrete_key(timed, right.post(), budget)?
            && left.task_releases() == right.task_releases(),
    )
}

#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
fn carried_slot(step: &GuardedStep, slot: usize) -> usize {
    step.carries()
        .iter()
        .rev()
        .find(|(to, _)| *to == slot)
        .map_or(slot, |(_, from)| *from)
}

/// Physical post equivalence is over the whole actual source region, including
/// exact point equalities. Saturated values and closure corners prove no equality.
#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
fn same_effect(
    frame: &Frame,
    actual: Option<&TimedState>,
    left: &GuardedStep,
    right: &GuardedStep,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    budget: &mut Budget<'_, '_>,
) -> Result<bool, Error> {
    if !same_data_effect(left, right, timed, budget)? {
        return Ok(false);
    }
    for (slot, place) in timed.places().iter().enumerate() {
        budget.work(1)?;
        if !budget.live(timed, place, left.post())? {
            continue;
        }
        let l = left
            .resets()
            .iter()
            .rev()
            .find(|(to, _)| *to == slot)
            .map(|(_, value)| value);
        let r = right
            .resets()
            .iter()
            .rev()
            .find(|(to, _)| *to == slot)
            .map(|(_, value)| value);
        let source = |step: &GuardedStep| carried_slot(step, slot);
        let coordinate = |from: usize| {
            frame
                .live_slots
                .iter()
                .position(|slot| *slot == from)
                .and_then(|at| frame.region.place(at))
        };
        if let Some(point) = actual {
            let l = l.or_else(|| point.clocks().get(source(left)));
            let r = r.or_else(|| point.clocks().get(source(right)));
            if l.is_none() || l != r {
                return Ok(false);
            }
            continue;
        }
        let equal = match (l, r) {
            (Some(l), Some(r)) => l == r,
            (None, None) if source(left) == source(right) => true,
            (None, None) => match (coordinate(source(left)), coordinate(source(right))) {
                (Some(ClockPlace::Integer(l)), Some(ClockPlace::Integer(r))) => l == r,
                (
                    Some(ClockPlace::Open {
                        integer: l,
                        class: lc,
                    }),
                    Some(ClockPlace::Open {
                        integer: r,
                        class: rc,
                    }),
                ) => l == r && lc == rc,
                _ => false,
            },
            (Some(value), None) | (None, Some(value)) => {
                let from = if l.is_none() {
                    source(left)
                } else {
                    source(right)
                };
                match coordinate(from) {
                    Some(ClockPlace::Integer(ticks)) => {
                        budget.ticks(value, scale)? == Integer::from(ticks)
                    }
                    Some(ClockPlace::Open { .. }) | Some(ClockPlace::Saturated) | None => false,
                }
            }
        };
        if !equal {
            return Ok(false);
        }
    }
    Ok(true)
}

/// PM3 inspects every qualified post of every positive current draw. Equal
/// data alone does not equate actual reset/carry effects or task releases.
#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
pub(super) fn qualify_post_effects(
    frame: &Frame,
    actual: Option<&TimedState>,
    choices: &[PhysicalChoice],
    source: &SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    for choice in choices {
        for draw in &choice.draws {
            if draw.probability.is_zero() {
                continue;
            }
            let Some(first) = draw.posts.first() else {
                return Err(unavailable());
            };
            if !first.task_releases().is_empty() {
                return Err(unavailable());
            }
            for post in draw.posts.iter().skip(1) {
                if !same_effect(
                    frame,
                    actual,
                    first,
                    post,
                    source.timed,
                    source.scale,
                    budget,
                )? {
                    return Err(unavailable());
                }
            }
        }
    }
    Ok(())
}

/// Qualify the complete enabled post set without selecting a physical time.
/// Equality cells are feasibility alternatives, never probability mass.
/// Actual cells preserve saturated source origins; a legacy forgotten Above
/// value remains an unavailable boundary rather than an equality witness.
#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20", "FR-204-AC-45")]
pub(super) fn qualify_post_effects_in_cell<
    Post: std::borrow::Borrow<GuardedStep>,
    ScheduleMetadata,
    Identity,
    Probability: std::borrow::Borrow<Rational>,
    Pending,
>(
    cell: law_cell::LawCell,
    _frame: &Frame,
    ages: &[law_cell::Age],
    pre_live: &[bool],
    choice: &PhysicalChoice<Post, ScheduleMetadata, Identity, Probability, Pending>,
    source: &SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<law_cell::LawCell>, Error> {
    let mut cells = budget.vector(1)?;
    cells.push(cell);
    for draw in &choice.draws {
        let probability: &Rational = draw.probability.borrow();
        if probability.is_zero() {
            continue;
        }
        let Some(first) = draw.posts.first() else {
            return Err(unavailable());
        };
        let first: &GuardedStep = std::borrow::Borrow::borrow(first);
        if !first.task_releases().is_empty() {
            return Ok(Vec::new());
        }
        for post in draw.posts.iter().skip(1) {
            let post: &GuardedStep = std::borrow::Borrow::borrow(post);
            cells = same_effect_in_cells(cells, ages, pre_live, first, post, source, budget)?;
            if cells.is_empty() {
                return Ok(cells);
            }
        }
    }
    Ok(cells)
}

/// Derive one native post-pair image before intersecting its existing cells.
/// The cells retain distinct relations; native data/age facts depend only on
/// this same original frame and post pair.
#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20", "FR-204-AC-45")]
fn same_effect_in_cells(
    mut cells: Vec<law_cell::LawCell>,
    ages: &[law_cell::Age],
    pre_live: &[bool],
    left: &GuardedStep,
    right: &GuardedStep,
    source: &SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<law_cell::LawCell>, Error> {
    if cells.is_empty() || !same_data_effect(left, right, source.timed, budget)? {
        return Ok(Vec::new());
    }
    let l = law_cell::post_ages(source.timed, pre_live, ages, left, source.scale, budget)?;
    let r = law_cell::post_ages(source.timed, pre_live, ages, right, source.scale, budget)?;
    let mut equal = Vec::new();
    for (slot, place) in source.timed.places().iter().enumerate() {
        budget.work(1)?;
        if !budget.live(source.timed, place, left.post())? {
            continue;
        }
        let origin = |step: &GuardedStep| {
            if step.resets().iter().any(|(to, _)| *to == slot) {
                None
            } else {
                Some(carried_slot(step, slot))
            }
        };
        if origin(left).is_some() && origin(left) == origin(right) {
            continue;
        }
        let l = l.get(slot).ok_or_else(unavailable)?;
        let r = r.get(slot).ok_or_else(unavailable)?;
        equal.clear();
        for mut cell in cells.drain(..) {
            if cell.constrain_age_equality(l, r, budget)? {
                budget.reserve_vector(&mut equal, 1)?;
                equal.push(cell);
            }
        }
        std::mem::swap(&mut cells, &mut equal);
        if cells.is_empty() {
            break;
        }
    }
    Ok(cells)
}

/// PM2 probabilities aligned with the enabled remaining original choices.
/// The denominator of each operation share is its immutable Ready inventory.
#[implements(
    "FR-204-AC-19",
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-20",
    "FSpec-FR-406-AC-7"
)]
pub(super) fn selection_probabilities<
    Post: std::borrow::Borrow<GuardedStep>,
    ScheduleMetadata: std::borrow::Borrow<Schedule>,
    Identity: std::borrow::Borrow<ScheduledIdentity>,
    Probability,
    Pending,
>(
    inventory: &[PhysicalChoice],
    remaining: &[Schedule],
    choices: &[PhysicalChoice<Post, ScheduleMetadata, Identity, Probability, Pending>],
    workload_name: &str,
    source: &SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<Rational>, Error> {
    let SourceContext { timed, .. } = *source;
    let workload = timed
        .system()
        .input()
        .probabilistic
        .workload(workload_name)
        .ok_or(Error::ObjectiveMismatch)?;
    let mut counts = buffer::<(&str, usize)>(inventory.len(), budget)?;
    if inventory
        .windows(2)
        .any(|pair| pair[0].schedule >= pair[1].schedule)
        || remaining.windows(2).any(|pair| pair[0] >= pair[1])
        || remaining
            .iter()
            .any(|schedule| !inventory.iter().any(|racer| &racer.schedule == schedule))
    {
        return Err(unavailable());
    }
    for racer in inventory {
        budget.work(1)?;
        let operation = racer.identity.operation.as_str();
        let mut found = false;
        for (known, count) in &mut counts {
            budget.work(operation.len().saturating_add(1))?;
            if *known == operation {
                *count += 1;
                found = true;
                break;
            }
        }
        if !found {
            counts.push((operation, 1));
        }
    }
    for pair in choices.windows(2) {
        let left: &Schedule = pair[0].schedule.borrow();
        let right: &Schedule = pair[1].schedule.borrow();
        budget.work(
            left.as_bytes()
                .len()
                .saturating_add(right.as_bytes().len())
                .saturating_add(1),
        )?;
        if left >= right {
            return Err(unavailable());
        }
    }
    let mut shares = buffer(choices.len(), budget)?;
    let mut total = budget.meter.integer(0)?;
    for choice in choices {
        budget.work(1)?;
        let schedule: &Schedule = choice.schedule.borrow();
        let identity: &ScheduledIdentity = choice.identity.borrow();
        let original = inventory
            .iter()
            .find(|racer| &racer.schedule == schedule)
            .ok_or_else(unavailable)?;
        if remaining.binary_search(schedule).is_err()
            || identity.operation != original.identity.operation
        {
            return Err(unavailable());
        }
        let operation = identity.operation.as_str();
        let count = counts
            .iter()
            .find(|(known, _)| *known == operation)
            .map(|(_, count)| *count)
            .ok_or_else(unavailable)?;
        let mut weight = None;
        for (candidate, offered) in workload.operations() {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            let text = timed
                .system()
                .operation_text_with_budget(
                    candidate.declaring(),
                    candidate.name(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &admission.meter().ctx(),
                )
                .map_err(|error| admission.refusal(error))?;
            if text == Some(operation) {
                weight = Some(offered);
                break;
            }
        }
        let weight = weight.ok_or_else(unavailable)?;
        if weight.numerator().is_negative() {
            return Err(Error::ObjectiveMismatch);
        }
        let share = arithmetic(
            filament_exact::RationalArithmetic::Divide(
                weight,
                &budget.meter.from_integer(&Integer::from(
                    u64::try_from(count).map_err(|_| Error::KeySizeOverflow)?,
                ))?,
            ),
            budget,
        )?;
        total = arithmetic(
            filament_exact::RationalArithmetic::Add(&total, &share),
            budget,
        )?;
        shares.push(share);
    }
    if total.is_zero() {
        // The fallback is over the enabled original due identities only.
        // Replacing zero operation weights by one retains the Ready counts.
        for (choice, share) in choices.iter().zip(&mut shares) {
            let identity: &ScheduledIdentity = choice.identity.borrow();
            let count = counts
                .iter()
                .find(|(operation, _)| *operation == identity.operation)
                .map(|(_, count)| *count)
                .ok_or_else(unavailable)?;
            *share = arithmetic(
                filament_exact::RationalArithmetic::Divide(
                    &budget.meter.integer(1)?,
                    &budget.meter.from_integer(&Integer::from(
                        u64::try_from(count).map_err(|_| Error::KeySizeOverflow)?,
                    ))?,
                ),
                budget,
            )?;
            total = arithmetic(
                filament_exact::RationalArithmetic::Add(&total, share),
                budget,
            )?;
        }
    }
    let mut probabilities = buffer(shares.len(), budget)?;
    for share in shares {
        probabilities.push(arithmetic(
            filament_exact::RationalArithmetic::Divide(&share, &total),
            budget,
        )?);
    }
    Ok(probabilities)
}

/// A single automatic chance row dispatches only currently enabled due
/// identities, with their immutable original Ready operation shares.
#[implements(
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-20",
    "FSpec-FR-406-AC-7"
)]
pub(super) fn dispatch(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    choices: Vec<PhysicalChoice>,
    workload_name: &str,
    source: &SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    let (fire, remaining) = match &current.control {
        GeneralLongRunControl::Fire { tie, .. } => (key, tie.as_slice()),
        GeneralLongRunControl::Tied {
            fire, remaining, ..
        } => (fire, remaining.as_slice()),
        _ => return Err(unavailable()),
    };
    let original = graph.nodes.get(fire).ok_or_else(unavailable)?;
    let GeneralLongRunControl::Fire { ready, given, .. } = &original.control else {
        return Err(unavailable());
    };
    let ready = graph.nodes.get(ready).ok_or_else(unavailable)?;
    let inventory = plans::eligible_racers(&ready.frame, given, source, budget)?;
    let shares = selection_probabilities(
        &inventory,
        remaining,
        &choices,
        workload_name,
        source,
        budget,
    )?;
    let Some(first) = choices.first() else {
        return Ok(());
    };
    budget.retain(first.schedule.as_bytes().len())?;
    let representative = first.schedule.clone();
    let count = choices
        .iter()
        .zip(&shares)
        .filter(|(_, probability)| !probability.is_zero())
        .try_fold(0usize, |total, (choice, _)| {
            total.checked_add(choice.draws.len())
        })
        .ok_or(Error::KeySizeOverflow)?;
    let edges = graph
        .edges
        .checked_add(count)
        .ok_or(Error::KeySizeOverflow)?;
    if edges > budget.limits.edges {
        return Err(crate::probability_certificate::document::exceeded(
            crate::probability_certificate::document::ProbabilityDocumentLimit::Edges,
            u64::try_from(budget.limits.edges).unwrap_or(u64::MAX),
            u64::try_from(edges).unwrap_or(u64::MAX),
        ));
    }
    let mut successors = buffer(count, budget)?;
    for (choice, probability) in choices.into_iter().zip(shares) {
        if probability.is_zero() {
            continue;
        }
        qualify_post_effects(
            &current.frame,
            None,
            std::slice::from_ref(&choice),
            source,
            budget,
        )?;
        let row = given::operation_row(graph, key, current, choice, source, budget)?;
        for (target, draw) in row.successors {
            let mass = arithmetic(
                filament_exact::RationalArithmetic::Multiply(&probability, &draw),
                budget,
            )?;
            successors.push((target, mass));
        }
    }
    for at in 1..successors.len() {
        let mut next = at;
        while next > 0 {
            budget.work(
                successors[next - 1]
                    .0
                    .as_bytes()
                    .len()
                    .saturating_add(successors[next].0.as_bytes().len())
                    .saturating_add(1),
            )?;
            if successors[next - 1].0 <= successors[next].0 {
                break;
            }
            budget.work(1)?;
            successors.swap(next - 1, next);
            next -= 1;
        }
    }
    graph.action(
        key,
        SourceAction {
            choice: ProductAction::Identity(representative),
            successors,
            elapsed: budget.meter.integer(0)?,
            taken: None,
            observed: false,
        },
        budget,
    )
}

#[cfg(test)]
pub(in crate::probability_certificate) mod tests {
    use super::*;
    use crate::probability_certificate::ProbabilityBounds;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn fraction(n: u64, d: u64) -> Rational {
        fixture_rational(i128::from(n), i128::from(d))
    }

    fn fixture_eval(fixture: &FixtureContext) -> fsl_eval::context::EvalContext<'_> {
        fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "fixture.builder",
                pending: "fixture.pending",
            },
        )
    }

    #[trace(
        "FR-204-AC-19",
        "FR-204-AC-20",
        "FSpec-FR-406-AC-7",
        "FSpec-FR-725-AC-20"
    )]
    #[test]
    fn actual_zero_workload_retains_ready_denominators_and_ignores_positive_outside_due() {
        for outside_positive in [false, true] {
            let operations: Vec<(&str, &[&str])> = if outside_positive {
                vec![
                    ("a", &["late", "retried"]),
                    ("b", &["phase"]),
                    ("later", &[]),
                ]
            } else {
                vec![("a", &["late", "retried"]), ("b", &["phase"])]
            };
            let mut document: serde_json::Value =
                serde_json::from_slice(&crate::timed_world::document(&["x"], &operations)).unwrap();
            document["types"][1]["operations"][0]["params"] =
                serde_json::json!([crate::timed_world::boolean_parameter("a", "which")]);
            let later = if outside_positive {
                "pre Later using v on M::Call::later { self.x >= 0 ms }\n\
                 post LaterSame using v on M::Call::later { true }\n\
                 delay M::Call::later ~ discrete { 2 ms: 1 };\n"
            } else {
                ""
            };
            let later_weight = if outside_positive {
                "weight Call::later = 7;"
            } else {
                ""
            };
            let body=format!("{}\
                pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                post TookA using v on M::Call::a {{ self.late = (pre(self.late) or not which) and self.retried = (pre(self.retried) or which) }}\n\
                pre B using v on M::Call::b {{ self.phase = 0 }}\n\
                post TookB using v on M::Call::b {{ self.phase = 1 }}\n\
                delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
                delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
                {later}\
                workload Zero on M {{ weight Call::a = 0; weight Call::b = 0; {later_weight} }}\n\
                workload Unit on M {{ weight Call::a = 1; weight Call::b = 1; {later_weight} }}\n\
                probabilistic Law using inf on M under Zero on origin {{\
                long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",crate::timed_world::DENSE);
            let world = crate::timed_world::world(
                &serde_json::to_vec(&document).unwrap(),
                crate::timed_hand_models::PROFILES,
                &body,
            );
            let system = world.system();
            let claim = &world.package.checked().probabilistic_model().claims()[0];
            let fixture = FixtureContext::new();
            let mut eval = fixture_eval(&fixture);
            let timed = TimedSystem::for_subject(&system, claim.subject(), &eval).unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
            };
            let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
            let initial = budget.initial_states(&timed).unwrap().remove(0);
            let ready = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
            let source = SourceContext::new(&timed, &grid.caps, grid.scale);
            let racers =
                given::conditioned_racers_at_point(&ready, &initial, &source, &mut budget).unwrap();
            let mut vectors = Vec::new();
            given::public_vectors(&racers, &mut budget, |vector, mass, _| {
                assert_eq!(mass, fraction(1, 1));
                vectors.push(vector);
                Ok(())
            })
            .unwrap();
            assert_eq!(
                vectors.len(),
                1,
                "the original Given timing fixes this native race"
            );
            let inventory = plans::eligible_racers_at_point(
                &ready,
                &initial,
                &vectors[0],
                &source,
                &mut budget,
            )
            .unwrap();
            assert_eq!(
                inventory
                    .iter()
                    .filter(|choice| choice.identity.operation.contains("Call/a"))
                    .count(),
                2
            );
            assert_eq!(
                inventory
                    .iter()
                    .filter(|choice| choice.identity.operation.contains("Call/b"))
                    .count(),
                1
            );
            let due = inventory
                .iter()
                .filter(|choice| !choice.identity.operation.contains("Call/later"))
                .map(|choice| choice.schedule.clone())
                .collect::<Vec<_>>();
            let fire = timed
                .delay(&initial, &fraction(1, 1), &mut eval)
                .unwrap()
                .unwrap();
            let physical =
                physical_choices_at_point(&fire, &inventory, &timed, &mut budget).unwrap();
            assert_eq!(physical.iter().any(|choice|choice.identity.operation.contains("Call/later")),outside_positive,
                "the positive outside-due identity can be physically enabled without joining the minimum tie");
            let (choices, disabled) = given::remaining_choices(
                &ready,
                Some(&fire),
                &due,
                &due,
                true,
                &source,
                &mut budget,
            )
            .unwrap();
            assert!(disabled.is_empty());
            let first =
                selection_probabilities(&inventory, &due, &choices, "Zero", &source, &mut budget)
                    .unwrap();
            let unit =
                selection_probabilities(&inventory, &due, &choices, "Unit", &source, &mut budget)
                    .unwrap();
            assert_eq!(
                first, unit,
                "zero fallback equals unit operation weights with the same Ready population"
            );
            let mut b_last = fraction(0, 1);
            for (chosen, first_mass) in choices.iter().zip(&first) {
                if chosen.identity.operation.contains("Call/b") {
                    assert_eq!(first_mass, &fraction(1, 2));
                    continue;
                }
                assert_eq!(first_mass, &fraction(1, 4));
                let reached = timed
                    .steps_over_candidates(vec![chosen.draws[0].posts[0].clone()], &fire, &mut eval)
                    .unwrap()
                    .remove(0)
                    .1;
                let rest = due
                    .iter()
                    .filter(|schedule| *schedule != &chosen.schedule)
                    .cloned()
                    .collect::<Vec<_>>();
                let mut current = ready.clone();
                current.state = reached.discrete().clone();
                let (second, disabled) = given::remaining_choices(
                    &current,
                    Some(&reached),
                    &due,
                    &rest,
                    true,
                    &source,
                    &mut budget,
                )
                .unwrap();
                assert!(disabled.is_empty());
                let probabilities = selection_probabilities(
                    &inventory,
                    &rest,
                    &second,
                    "Zero",
                    &source,
                    &mut budget,
                )
                .unwrap();
                assert_eq!(
                    probabilities,
                    selection_probabilities(
                        &inventory,
                        &rest,
                        &second,
                        "Unit",
                        &source,
                        &mut budget
                    )
                    .unwrap()
                );
                let a = second
                    .iter()
                    .position(|choice| choice.identity.operation.contains("Call/a"))
                    .unwrap();
                let b = second
                    .iter()
                    .position(|choice| choice.identity.operation.contains("Call/b"))
                    .unwrap();
                assert_eq!(
                    probabilities[a],
                    fraction(1, 3),
                    "A1 keeps zero-as-one divided by original N_A=2"
                );
                assert_eq!(
                    probabilities[b],
                    fraction(2, 3),
                    "B0 keeps zero-as-one divided by original N_B=1"
                );
                let after_a = timed
                    .steps_over_candidates(
                        vec![second[a].draws[0].posts[0].clone()],
                        &reached,
                        &mut eval,
                    )
                    .unwrap()
                    .remove(0)
                    .1;
                current.state = after_a.discrete().clone();
                let last_due = rest
                    .iter()
                    .filter(|schedule| *schedule != &second[a].schedule)
                    .cloned()
                    .collect::<Vec<_>>();
                let (last, disabled) = given::remaining_choices(
                    &current,
                    Some(&after_a),
                    &due,
                    &last_due,
                    true,
                    &source,
                    &mut budget,
                )
                .unwrap();
                assert!(disabled.is_empty());
                let last_mass = selection_probabilities(
                    &inventory,
                    &last_due,
                    &last,
                    "Zero",
                    &source,
                    &mut budget,
                )
                .unwrap();
                assert_eq!(last_mass, vec![fraction(1, 1)]);
                b_last = fixture_add(
                    &b_last,
                    &fixture_mul(&fixture_mul(first_mass, &probabilities[a]), &last_mass[0]),
                );
            }
            assert_eq!(
                b_last,
                fraction(1, 6),
                "native zero-workload owner preserves the two disjoint A-first orders"
            );
        }
    }

    #[trace(
        "FR-204-AC-20",
        "FR-196-AC-28",
        "FSpec-FR-406-AC-7",
        "FSpec-FR-725-AC-20"
    )]
    #[test]
    fn actual_zero_fallback_tracks_positive_disable_reenable_and_exhaustion() {
        let mut document: serde_json::Value =
            serde_json::from_slice(&crate::timed_world::document(
                &["x"],
                &[("p", &["late"]), ("z", &[]), ("resume", &["late"])],
            ))
            .unwrap();
        document["types"][1]["operations"][0]["params"] =
            serde_json::json!([crate::timed_world::boolean_parameter("p", "which")]);
        let body=format!("{}\
            pre P using v on M::Call::p {{ not self.late }}\n\
            post PDone using v on M::Call::p {{ self.late = true }}\n\
            pre Z using v on M::Call::z {{ true }}\n\
            post ZSame using v on M::Call::z {{ true }}\n\
            pre Resume using v on M::Call::resume {{ true }}\n\
            post Resumed using v on M::Call::resume {{ self.late = false }}\n\
            delay M::Call::p ~ discrete {{ 1 ms: 1 }};\n\
            delay M::Call::z ~ discrete {{ 1 ms: 1 }};\n\
            delay M::Call::resume ~ discrete {{ 1 ms: 1 }};\n\
            workload Mixed on M {{ weight Call::p = 4; weight Call::z = 0; weight Call::resume = 0; }}\n\
            probabilistic Law using inf on M under Mixed on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",crate::timed_world::DENSE);
        let world = crate::timed_world::world(
            &serde_json::to_vec(&document).unwrap(),
            crate::timed_hand_models::PROFILES,
            &body,
        );
        let system = world.system();
        let claim = &world.package.checked().probabilistic_model().claims()[0];
        let fixture = FixtureContext::new();
        let mut eval = fixture_eval(&fixture);
        let timed = TimedSystem::for_subject(&system, claim.subject(), &eval).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let ready = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
        let source = SourceContext::new(&timed, &grid.caps, grid.scale);
        let racers =
            given::conditioned_racers_at_point(&ready, &initial, &source, &mut budget).unwrap();
        let mut vectors = Vec::new();
        given::public_vectors(&racers, &mut budget, |vector, mass, _| {
            assert_eq!(mass, fraction(1, 1));
            vectors.push(vector);
            Ok(())
        })
        .unwrap();
        assert_eq!(
            vectors.len(),
            1,
            "the original Given timing fixes this native race"
        );
        let inventory =
            plans::eligible_racers_at_point(&ready, &initial, &vectors[0], &source, &mut budget)
                .unwrap();
        assert_eq!(inventory.len(), 4);
        let due = inventory
            .iter()
            .map(|choice| choice.schedule.clone())
            .collect::<Vec<_>>();
        let fire = timed
            .delay(&initial, &fraction(1, 1), &mut eval)
            .unwrap()
            .unwrap();
        let (first, _) =
            given::remaining_choices(&ready, Some(&fire), &due, &due, true, &source, &mut budget)
                .unwrap();
        let probabilities =
            selection_probabilities(&inventory, &due, &first, "Mixed", &source, &mut budget)
                .unwrap();
        for (choice, mass) in first.iter().zip(&probabilities) {
            assert_eq!(
                mass,
                &if choice.identity.operation.contains("Call/p") {
                    fraction(1, 2)
                } else {
                    fraction(0, 1)
                }
            );
        }
        let p = first
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/p"))
            .unwrap();
        let after_p = timed
            .steps_over_candidates(vec![p.draws[0].posts[0].clone()], &fire, &mut eval)
            .unwrap()
            .remove(0)
            .1;
        let mut current = ready.clone();
        current.state = after_p.discrete().clone();
        let rest = due
            .iter()
            .filter(|schedule| *schedule != &p.schedule)
            .cloned()
            .collect::<Vec<_>>();
        let (zero, disabled) = given::remaining_choices(
            &current,
            Some(&after_p),
            &due,
            &rest,
            true,
            &source,
            &mut budget,
        )
        .unwrap();
        assert_eq!(zero.len(), 2);
        assert!(
            disabled.is_empty(),
            "disabled original positive P remains pending while due zeros are enabled"
        );
        assert_eq!(
            selection_probabilities(&inventory, &rest, &zero, "Mixed", &source, &mut budget)
                .unwrap(),
            vec![fraction(1, 2), fraction(1, 2)]
        );
        let resume = zero
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/resume"))
            .unwrap();
        let after_resume = timed
            .steps_over_candidates(vec![resume.draws[0].posts[0].clone()], &after_p, &mut eval)
            .unwrap()
            .remove(0)
            .1;
        current.state = after_resume.discrete().clone();
        let rest = rest
            .iter()
            .filter(|schedule| *schedule != &resume.schedule)
            .cloned()
            .collect::<Vec<_>>();
        let (reenabled, disabled) = given::remaining_choices(
            &current,
            Some(&after_resume),
            &due,
            &rest,
            true,
            &source,
            &mut budget,
        )
        .unwrap();
        assert!(disabled.is_empty());
        let probabilities =
            selection_probabilities(&inventory, &rest, &reenabled, "Mixed", &source, &mut budget)
                .unwrap();
        let p = reenabled
            .iter()
            .position(|choice| choice.identity.operation.contains("Call/p"))
            .unwrap();
        let z = reenabled
            .iter()
            .position(|choice| choice.identity.operation.contains("Call/z"))
            .unwrap();
        assert_eq!(
            probabilities[p],
            fraction(1, 1),
            "re-enabled original positive share suppresses the due zero again"
        );
        assert_eq!(probabilities[z], fraction(0, 1));
        let exhausted = timed
            .steps_over_candidates(
                vec![reenabled[p].draws[0].posts[0].clone()],
                &after_resume,
                &mut eval,
            )
            .unwrap()
            .remove(0)
            .1;
        current.state = exhausted.discrete().clone();
        let rest = rest
            .iter()
            .filter(|schedule| *schedule != &reenabled[p].schedule)
            .cloned()
            .collect::<Vec<_>>();
        let (last, _) = given::remaining_choices(
            &current,
            Some(&exhausted),
            &due,
            &rest,
            true,
            &source,
            &mut budget,
        )
        .unwrap();
        assert_eq!(last.len(), 1);
        assert!(last[0].identity.operation.contains("Call/z"));
        assert_eq!(
            selection_probabilities(&inventory, &rest, &last, "Mixed", &source, &mut budget)
                .unwrap(),
            vec![fraction(1, 1)],
            "exhausting original positives restores the zero fallback"
        );
    }

    #[trace("FR-204-AC-19", "FR-204-AC-20", "FSpec-FR-725-AC-20")]
    #[test]
    fn actual_workload_selection_uses_original_shares_without_replacement() {
        let world = crate::timed_world::general_original_share_world(
            false,
            ">= rational(1,10)",
            "<= rational(1,4)",
        );
        let system = world.system();
        let claim = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Lower")
            .unwrap();
        let fixture = FixtureContext::new();
        let mut eval = fixture_eval(&fixture);
        let timed = TimedSystem::for_subject(&system, claim.subject(), &eval).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let ready = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
        let source = SourceContext::new(&timed, &grid.caps, grid.scale);
        let racers =
            given::conditioned_racers_at_point(&ready, &initial, &source, &mut budget).unwrap();
        let given = racers
            .iter()
            .map(|racer| (racer.schedule.clone(), grid.scale))
            .collect::<Vec<_>>();
        let inventory =
            plans::eligible_racers_at_point(&ready, &initial, &given, &source, &mut budget)
                .unwrap();
        assert_eq!(inventory.len(), 3);
        let due = inventory
            .iter()
            .map(|choice| choice.schedule.clone())
            .collect::<Vec<_>>();
        let fire = timed
            .delay(&initial, &fraction(1, 1), &mut eval)
            .unwrap()
            .unwrap();
        let choices = physical_choices_at_point(&fire, &inventory, &timed, &mut budget).unwrap();
        let shares =
            selection_probabilities(&inventory, &due, &choices, "Shares", &source, &mut budget)
                .unwrap();
        let mut b_last = fraction(0, 1);
        for (choice, first) in choices.iter().zip(&shares) {
            if !choice.identity.operation.contains("Call/a") {
                assert_eq!(first, &fraction(1, 2));
                continue;
            }
            assert_eq!(first, &fraction(1, 4));
            let step = choice.draws[0].posts[0].clone();
            let reached = timed
                .steps_over_candidates(vec![step], &fire, &mut eval)
                .unwrap()
                .remove(0)
                .1;
            let rest = due
                .iter()
                .filter(|schedule| *schedule != &choice.schedule)
                .cloned()
                .collect::<Vec<_>>();
            let at_fire = Frame {
                state: fire.discrete().clone(),
                live_slots: ready.live_slots.clone(),
                region: CheckerRegion::from_valuation(
                    fire.clocks().values(),
                    &grid.caps,
                    grid.scale,
                    budget.meter,
                )
                .unwrap()
                .expect("the fire region is representable"),
                corner: vec![grid.scale],
                commit: None,
            };
            let mut current = at_fire;
            current.state = reached.discrete().clone();
            let (remaining, disabled) = given::remaining_choices(
                &current,
                Some(&reached),
                &due,
                &rest,
                true,
                &source,
                &mut budget,
            )
            .unwrap();
            assert!(disabled.is_empty());
            let second = selection_probabilities(
                &inventory,
                &rest,
                &remaining,
                "Shares",
                &source,
                &mut budget,
            )
            .unwrap();
            let a = remaining
                .iter()
                .position(|choice| choice.identity.operation.contains("Call/a"))
                .unwrap();
            assert_eq!(
                second[a],
                fraction(1, 3),
                "the remaining A retains its original 1/4 share against B's 1/2"
            );
            let second_post = remaining[a].draws[0].posts[0].clone();
            let after_second = timed
                .steps_over_candidates(vec![second_post], &reached, &mut eval)
                .unwrap()
                .remove(0)
                .1;
            let last_due = rest
                .iter()
                .filter(|schedule| *schedule != &remaining[a].schedule)
                .cloned()
                .collect::<Vec<_>>();
            current.state = after_second.discrete().clone();
            let (last, disabled) = given::remaining_choices(
                &current,
                Some(&after_second),
                &due,
                &last_due,
                true,
                &source,
                &mut budget,
            )
            .unwrap();
            assert!(disabled.is_empty());
            assert_eq!(last.len(), 1);
            assert!(last[0].identity.operation.contains("Call/b"));
            let last_share = selection_probabilities(
                &inventory,
                &last_due,
                &last,
                "Shares",
                &source,
                &mut budget,
            )
            .unwrap();
            assert_eq!(last_share, vec![fraction(1, 1)]);
            b_last = fixture_add(
                &b_last,
                &fixture_mul(&fixture_mul(first, &second[a]), &last_share[0]),
            );
        }
        assert_eq!(
            b_last,
            fraction(1, 6),
            "both disjoint A-first orders leave B last with exact mass 1/6"
        );
    }

    #[trace("FR-204-AC-20", "FR-196-AC-28", "FSpec-FR-725-AC-20")]
    #[test]
    fn actual_tied_workload_retains_disabled_due_until_reenabled() {
        let document = crate::timed_world::document(
            &["x"],
            &[
                ("a", &[]),
                ("off", &["late"]),
                ("on", &["late"]),
                ("extra", &[]),
            ],
        );
        let body=format!("{}\
            pre A using v on M::Call::a {{ not self.late and self.x = 0 ms }}\n\
            post ASame using v on M::Call::a {{ true }}\n\
            pre Off using v on M::Call::off {{ self.x = 0 ms }}\n\
            post Offed using v on M::Call::off {{ self.late = true }}\n\
            pre On using v on M::Call::on {{ self.x = 0 ms }}\n\
            post Oned using v on M::Call::on {{ self.late = false }}\n\
            pre Extra using v on M::Call::extra {{ self.late and self.x = 0 ms }}\n\
            post ExtraSame using v on M::Call::extra {{ true }}\n\
            workload W on M {{ weight Call::a = 1; weight Call::off = 1; weight Call::on = 1; weight Call::extra = 1; }}\n\
            probabilistic Law using inf on M under W on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",crate::timed_world::DENSE);
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = &world.package.checked().probabilistic_model().claims()[0];
        let fixture = FixtureContext::new();
        let mut eval = fixture_eval(&fixture);
        let timed = TimedSystem::for_subject(&system, claim.subject(), &eval).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let caps = [1];
        let source = SourceContext::new(&timed, &caps, 1);
        let ready = Frame::initial(&timed, &initial, &caps, &mut budget).unwrap();
        let inventory =
            plans::eligible_racers_at_point(&ready, &initial, &[], &source, &mut budget).unwrap();
        assert_eq!(
            inventory.len(),
            3,
            "the later-enabled nonoriginal Extra is not a Ready racer"
        );
        let original = inventory
            .iter()
            .map(|choice| choice.schedule.clone())
            .collect::<Vec<_>>();
        let a = inventory
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/a"))
            .unwrap()
            .schedule
            .clone();
        let off = inventory
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/off"))
            .unwrap();
        let choices = physical_choices_at_point(&initial, &inventory, &timed, &mut budget).unwrap();
        let off_post = &choices
            .iter()
            .find(|choice| choice.schedule == off.schedule)
            .unwrap()
            .draws[0]
            .posts[0];
        let after_off = timed
            .steps_over_candidates(vec![off_post.clone()], &initial, &mut eval)
            .unwrap()
            .remove(0)
            .1;
        let mut frame = ready.post(&timed, off_post, &caps, 1, &mut budget).unwrap();
        let remaining = original
            .iter()
            .filter(|schedule| *schedule != &off.schedule)
            .cloned()
            .collect::<Vec<_>>();
        let (enabled, disabled) = given::remaining_choices(
            &frame,
            Some(&after_off),
            &original,
            &remaining,
            true,
            &source,
            &mut budget,
        )
        .unwrap();
        assert_eq!(enabled.len(), 1);
        assert!(enabled[0].identity.operation.contains("Call/on"));
        assert!(
            disabled.is_empty(),
            "workload cannot neutrally erase A while On remains enabled"
        );
        let post_off_templates = physical_templates(&frame, &timed, &mut budget).unwrap();
        let post_off_choices =
            physical_choices_at_point(&after_off, &post_off_templates, &timed, &mut budget)
                .unwrap();
        let extra = post_off_choices
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/extra"))
            .expect("Extra is enabled only after Off");
        assert!(
            given::remaining_choices(
                &frame,
                Some(&after_off),
                &original,
                std::slice::from_ref(&extra.schedule),
                true,
                &source,
                &mut budget
            )
            .is_err(),
            "a newly enabled nonoriginal identity cannot be injected into the original Fire"
        );
        let (_, every_disabled) = given::remaining_choices(
            &frame,
            Some(&after_off),
            &original,
            &remaining,
            false,
            &source,
            &mut budget,
        )
        .unwrap();
        assert_eq!(
            every_disabled,
            vec![a.clone()],
            "Every retains its original neutral-discharge freedom"
        );
        let (none, exhausted) = given::remaining_choices(
            &frame,
            Some(&after_off),
            &original,
            std::slice::from_ref(&a),
            true,
            &source,
            &mut budget,
        )
        .unwrap();
        assert!(none.is_empty());
        assert_eq!(
            exhausted,
            vec![a.clone()],
            "workload permits neutral discharge when no original remaining due identity is enabled"
        );
        let next = &enabled[0].draws[0].posts[0];
        let after_on = timed
            .steps_over_candidates(vec![next.clone()], &after_off, &mut eval)
            .unwrap()
            .remove(0)
            .1;
        frame = frame.post(&timed, next, &caps, 1, &mut budget).unwrap();
        let (reenabled, disabled) = given::remaining_choices(
            &frame,
            Some(&after_on),
            &original,
            std::slice::from_ref(&a),
            true,
            &source,
            &mut budget,
        )
        .unwrap();
        assert_eq!(reenabled.len(), 1);
        assert_eq!(reenabled[0].schedule, a);
        assert!(disabled.is_empty());
        assert_eq!(
            selection_probabilities(
                &inventory,
                std::slice::from_ref(&a),
                &reenabled,
                "W",
                &source,
                &mut budget
            )
            .unwrap(),
            vec![fraction(1, 1)]
        );
        let wrong_fire = original
            .iter()
            .filter(|schedule| *schedule != &a)
            .cloned()
            .collect::<Vec<_>>();
        assert!(
            given::remaining_choices(
                &frame,
                Some(&after_on),
                &wrong_fire,
                std::slice::from_ref(&a),
                true,
                &source,
                &mut budget
            )
            .is_err(),
            "remaining identities must belong to this immutable original Fire"
        );
    }

    #[trace("FR-204-AC-20", "FSpec-FR-725-AC-20")]
    #[test]
    fn actual_workload_post_uniqueness_distinguishes_clock_effects_with_equal_data() {
        let document = crate::timed_world::document(&["x"], &[("a", &["x"]), ("b", &["x"])]);
        let body = format!(
            "{}\
                pre A using v on M::Call::a {{ self.x >= 0 ms }}\n\
                post APost using v on M::Call::a {{ self.x = 0 ms }}\n\
                pre B using v on M::Call::b {{ self.x >= 0 ms }}\n\
                post BPost using v on M::Call::b {{ self.x = 1 ms }}\n\
                workload W on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
                probabilistic Law using inf on M under W on origin {{\
                long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = &world.package.checked().probabilistic_model().claims()[0];
        let fixture = FixtureContext::new();
        let mut eval = fixture_eval(&fixture);
        let timed = TimedSystem::for_subject(&system, claim.subject(), &eval).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let caps = [2];
        let frame = Frame::initial(&timed, &initial, &caps, &mut budget).unwrap();
        let source = SourceContext::new(&timed, &caps, 1);
        let point = timed
            .delay(&initial, &fraction(1, 2), &mut eval)
            .unwrap()
            .unwrap();
        let templates = physical_templates(&frame, &timed, &mut budget).unwrap();
        let choices = physical_choices_at_point(&point, &templates, &timed, &mut budget).unwrap();
        assert_eq!(choices.len(), 2);
        let left = &choices
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/a"))
            .unwrap()
            .draws[0]
            .posts[0];
        let right = &choices
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/b"))
            .unwrap()
            .draws[0]
            .posts[0];
        let keys = [left, right]
            .iter()
            .map(|post| discrete_key(&timed, post.post(), &mut budget).unwrap())
            .collect::<BTreeSet<_>>();
        assert_eq!(
            keys.len(),
            1,
            "data post identity alone does not establish PM3"
        );
        let mut effects = [left, right]
            .iter()
            .map(|post| {
                post.reset(
                    point.clocks(),
                    budget.meter.bounds(),
                    budget.meter.storage(),
                )
                .expect("reset values are admitted")
                .values()
                .iter()
                .map(|value| budget.meter.copy(value).expect("clock copy is admitted"))
                .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        // There are exactly two effects: adjacent dedup keeps the same distinct
        // count without using cached Exact numbers as ordered collection keys.
        effects.dedup();
        assert!(
            effects.len() > 1,
            "actual physical effects differ at the same current point"
        );
        assert!(
            same_effect(&frame, Some(&point), left, left, &timed, 1, &mut budget).unwrap(),
            "the native effect comparator recognizes one unchanged physical effect"
        );
        assert!(
            !same_effect(&frame, Some(&point), left, right, &timed, 1, &mut budget).unwrap(),
            "equal native data keys cannot equate these two actual clock effects"
        );
        qualify_post_effects(&frame, Some(&point), &choices, &source, &mut budget).unwrap();
        // Each admitted operation has one post. The negative assertion
        // above exercises their original shared physical-effect comparator.
    }
    #[trace("FR-204-AC-20", "FSpec-FR-725-AC-20")]
    #[test]
    fn symbolic_workload_effect_comparator_keeps_native_reset_distinctions() {
        let document = crate::timed_world::document(&["x"], &[("a", &["x"]), ("b", &["x"])]);
        let body = format!(
            "{}\
                pre A using v on M::Call::a {{ self.x >= 0 ms }}\n\
                post APost using v on M::Call::a {{ self.x = 0 ms }}\n\
                pre B using v on M::Call::b {{ self.x >= 0 ms }}\n\
                post BPost using v on M::Call::b {{ self.x = 1 ms }}\n\
                workload W on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
                probabilistic Law using inf on M under W on origin {{\
                long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = &world.package.checked().probabilistic_model().claims()[0];
        let fixture = FixtureContext::new();
        let mut eval = fixture_eval(&fixture);
        let timed = TimedSystem::for_subject(&system, claim.subject(), &eval).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let caps = [2];
        let frame = Frame::initial(&timed, &initial, &caps, &mut budget).unwrap();
        let source = SourceContext::new(&timed, &caps, 1);
        let point = timed
            .delay(&initial, &fraction(1, 2), &mut eval)
            .unwrap()
            .unwrap();
        let templates = physical_templates(&frame, &timed, &mut budget).unwrap();
        let choices = physical_choices_at_point(&point, &templates, &timed, &mut budget).unwrap();
        assert_eq!(choices.len(), 2);
        let left = &choices
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/a"))
            .unwrap()
            .draws[0]
            .posts[0];
        let right = &choices
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/b"))
            .unwrap()
            .draws[0]
            .posts[0];
        let (mut cell, ages) = law_cell::LawCell::new_for_actual_ready(
            &frame.region,
            &frame.live_slots,
            &caps,
            caps.len(),
            2,
            &mut budget,
        )
        .unwrap();
        cell.minimum(&[0, 1], &mut budget).unwrap();
        let pre_live = budget.live_places(&timed, &frame.state).unwrap();
        let equal = same_effect_in_cells(
            vec![cell.fork(&mut budget).unwrap()],
            &ages,
            &pre_live,
            left,
            left,
            &source,
            &mut budget,
        )
        .unwrap();
        assert!(!equal.is_empty());
        assert!(equal.iter().any(|cell| {
            cell.contains_ready_fire(initial.clocks(), &fraction(1, 2), 1, &mut budget)
                .unwrap()
        }));
        assert!(
            same_effect_in_cells(
                vec![cell],
                &ages,
                &pre_live,
                left,
                right,
                &source,
                &mut budget
            )
            .unwrap()
            .is_empty(),
            "two real admitted native reset effects with equal data cannot be certified as one PM3 effect"
        );
        assert!(!same_effect(&frame, Some(&point), left, right, &timed, 1, &mut budget).unwrap());
        // These posts belong to two admitted operations; this is a scoped
        // comparator control, not a nondeterministic-reset model claim.
    }

    pub(in crate::probability_certificate) fn terminal_mass(
        graph: &SourceGraph,
        key: &ProbabilityProductKey,
        path: &mut BTreeSet<ProbabilityProductKey>,
    ) -> Rational {
        let node = &graph.nodes[key];
        if matches!(node.control, GeneralLongRunControl::Ready { .. }) {
            return fixture_rational(i128::from(u64::from(node.control.held())), 1);
        }
        assert!(
            path.insert(key.clone()),
            "the three-identity committed tie is finite"
        );
        assert_eq!(
            node.actions.len(),
            1,
            "only the automatic PM-2/current-draw law remains inside this tie"
        );
        let value =
            node.actions[0]
                .successors
                .iter()
                .fold(fraction(0, 1), |sum, (target, probability)| {
                    fixture_add(
                        &sum,
                        &fixture_mul(probability, &terminal_mass(graph, target, path)),
                    )
                });
        path.remove(key);
        value
    }

    #[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
    #[test]
    fn general_workload_replay_keeps_original_identity_shares_and_one_automatic_tie_row() {
        let world = crate::timed_world::general_original_share_world(
            false,
            ">= rational(1, 10)",
            "<= rational(1, 4)",
        );
        let system = world.system();
        let claim = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Lower")
            .unwrap();
        let fixture = FixtureContext::new();
        let mut eval = fixture_eval(&fixture);
        let timed = TimedSystem::for_subject(&system, claim.subject(), &eval).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.states = 16384;
        limits.edges = 65536;
        limits.storage_bytes = 512_000_000;
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
        let mut graph =
            enumerate_stages(&timed, claim, grid.scale, &grid.caps, &mut budget).unwrap();
        free::qualify(&mut graph, &timed, grid.scale, &mut budget).unwrap();
        assert!(
            !graph.residual_choice,
            "Given chain stays a workload despite virtual/corner alternatives"
        );
        let (fire_key, fire) = graph.nodes.iter().find(|(_, node)| matches!(&node.control, GeneralLongRunControl::Fire { tie, .. } if tie.len() == 3)).unwrap();
        let fire_key = fire_key.clone();
        let Payload::Fire(choices) = &fire.payload else {
            panic!("original Fire inventory");
        };
        let a = choices
            .iter()
            .filter(|choice| choice.identity.operation.contains("Call/a"))
            .map(|choice| choice.schedule.clone())
            .collect::<BTreeSet<_>>();
        assert_eq!(a.len(), 2);
        assert_eq!(fire.actions.len(), 1);
        let mut initial_a = fraction(0, 1);
        for (target, probability) in &fire.actions[0].successors {
            let GeneralLongRunControl::Operation { identity, .. } = &graph.nodes[target].control
            else {
                panic!("automatic draw retains selected identity");
            };
            if a.contains(identity.as_ref()) {
                assert_eq!(probability, &fraction(1, 4));
                initial_a = fixture_add(&initial_a, probability);
            } else {
                assert_eq!(
                    probability,
                    &fraction(1, 4),
                    "B's share1/2 times its current independent random1/2"
                );
            }
        }
        assert_eq!(initial_a, fraction(1, 2));
        let mut second = 0;
        for node in graph.nodes.values() {
            let GeneralLongRunControl::Tied { remaining, .. } = &node.control else {
                continue;
            };
            if remaining.len() != 2
                || node.actions.len() != 1
                || !matches!(node.actions[0].choice, ProductAction::Identity(_))
            {
                continue;
            }
            let mass = node.actions[0].successors.iter().filter(|(target, _)| matches!(&graph.nodes[target].control, GeneralLongRunControl::Operation { identity, .. } if a.contains(identity.as_ref())))
                .fold(fraction(0, 1), |sum, (_, probability)| {
                    fixture_add(&sum, probability)
                });
            assert_eq!(
                mass,
                fraction(1, 3),
                "the surviving A keeps1/4 against B1/2"
            );
            second += 1;
        }
        assert!(second > 0);
        assert_eq!(
            terminal_mass(&graph, &fire_key, &mut BTreeSet::new()),
            fraction(1, 6)
        );
        let mut corrupt = fire.actions[0].fork(&mut budget).unwrap();
        for (target, probability) in &mut corrupt.successors {
            let GeneralLongRunControl::Operation { identity, .. } = &graph.nodes[target].control
            else {
                unreachable!()
            };
            *probability = if a.contains(identity.as_ref()) {
                fraction(1, 3)
            } else {
                fraction(1, 6)
            };
        }
        let original = graph.nodes[&fire_key].actions[0].fork(&mut budget).unwrap();
        graph.nodes.get_mut(&fire_key).unwrap().actions[0] = corrupt;
        assert_ne!(
            terminal_mass(&graph, &fire_key, &mut BTreeSet::new()),
            fraction(1, 6),
            "the hand oracle detects undivided per-identity PM-2 weights"
        );
        graph.nodes.get_mut(&fire_key).unwrap().actions[0] = original;
    }
    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-13")]
    #[test]
    fn general_workload_replay_classifies_original_free_point_and_open_window_choices() {
        for open in [false, true] {
            let world = crate::timed_world::general_free_share_world(
                open,
                ">= rational(1, 10)",
                "<= rational(3, 4)",
            );
            let system = world.system();
            let original = world
                .package
                .checked()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name() == "Lower")
                .unwrap();
            let fixture = FixtureContext::new();
            let mut eval = fixture_eval(&fixture);
            let timed = TimedSystem::for_subject(&system, original.subject(), &eval).unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.states = 16384;
            limits.edges = 65536;
            limits.storage_bytes = 512_000_000;
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
            };
            let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
            let graph =
                enumerate_stages(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
            assert_eq!(
                graph.residual_choice, open,
                "original free proposal width, independently of abstract corner branching"
            );
        }
    }
}
