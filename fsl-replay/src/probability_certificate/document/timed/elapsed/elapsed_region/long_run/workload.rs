// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent PM-2 shares at original Ready; no probability over free proposals.

use super::*;

#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
fn arithmetic(
    operation: filament_exact::RationalArithmetic<'_>,
    budget: &mut Budget<'_>,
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
fn buffer<T>(len: usize, budget: &mut Budget<'_>) -> Result<Vec<T>, Error> {
    budget.work(len)?;
    let bytes = len
        .checked_mul(std::mem::size_of::<T>())
        .ok_or(Error::KeySizeOverflow)?;
    budget.retain(bytes)?;
    let mut result = Vec::new();
    result.try_reserve_exact(len).map_err(|_| {
        Error::KeyEncoding(fsl_eval::simulation::EncodingRefusal::Allocation { requested: bytes })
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
    budget: &mut Budget<'_>,
) -> Result<(), Error> {
    if !matches!(claim.scheduler, ProbScheduler::Workload(_)) || graph.residual_choice {
        return Ok(());
    }
    let SourceContext { timed, caps, scale } = *source;
    let free = plans::eligible_racers(&current.frame, &[], timed, caps, scale, budget)?;
    if free.is_empty() {
        return Ok(());
    }
    let given = given::conditioned_racers(&current.frame, timed, scale, caps, budget)?;
    if given.is_empty()
        && timed
            .is_quiescent(&current.frame.state)
            .map_err(reset_long_run::timed_stop)?
    {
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

/// Physical post equivalence is over the whole actual source region, including
/// exact point equalities. Saturated values and closure corners prove no equality.
#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
fn same_effect(
    frame: &Frame,
    left: &GuardedStep,
    right: &GuardedStep,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<bool, Error> {
    if discrete_key(timed, left.post(), budget)? != discrete_key(timed, right.post(), budget)?
        || left.task_releases() != right.task_releases()
    {
        return Ok(false);
    }
    for (slot, place) in timed.places().iter().enumerate() {
        budget.work(1)?;
        if !timed.live(place, left.post()) {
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
        let source = |step: &GuardedStep| {
            step.carries()
                .iter()
                .rev()
                .find(|(to, _)| *to == slot)
                .map_or(slot, |(_, from)| *from)
        };
        let coordinate = |from: usize| {
            frame
                .live_slots
                .iter()
                .position(|slot| *slot == from)
                .and_then(|at| frame.region.place(at))
        };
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

/// A single automatic chance row dispatches only currently enabled due
/// identities, with their immutable original Ready operation shares.
#[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
pub(super) fn dispatch(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    mut choices: Vec<PhysicalChoice>,
    workload_name: &str,
    source: &SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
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
    let SourceContext { timed, caps, scale } = *source;
    let workload = timed
        .system()
        .input()
        .probabilistic
        .workload(workload_name)
        .ok_or(Error::ObjectiveMismatch)?;
    let inventory = plans::eligible_racers(&ready.frame, given, timed, caps, scale, budget)?;
    let mut counts = buffer::<(&str, usize)>(inventory.len(), budget)?;
    for racer in &inventory {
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
        budget.work(
            pair[0]
                .schedule
                .as_bytes()
                .len()
                .saturating_add(pair[1].schedule.as_bytes().len())
                .saturating_add(1),
        )?;
        if pair[0].schedule >= pair[1].schedule {
            return Err(unavailable());
        }
    }
    let Some(first) = choices.first() else {
        return Ok(());
    };
    budget.retain(first.schedule.as_bytes().len())?;
    let representative = first.schedule.clone();
    let mut shares = buffer(choices.len(), budget)?;
    let mut total = Rational::from_integer(Integer::from(0_u64));
    for choice in &choices {
        budget.work(1)?;
        if remaining.binary_search(&choice.schedule).is_err()
            || !inventory
                .iter()
                .any(|racer| racer.schedule == choice.schedule)
        {
            return Err(unavailable());
        }
        let operation = choice.identity.operation.as_str();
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
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?;
            if text == Some(operation) {
                weight = Some(offered);
                break;
            }
        }
        let weight = weight.ok_or_else(unavailable)?;
        if weight.is_zero() || weight.numerator().is_negative() {
            return Err(Error::ObjectiveMismatch);
        }
        let share = arithmetic(
            filament_exact::RationalArithmetic::Divide(
                weight,
                &Rational::from_integer(Integer::from(
                    u64::try_from(count).map_err(|_| Error::KeySizeOverflow)?,
                )),
            ),
            budget,
        )?;
        total = arithmetic(
            filament_exact::RationalArithmetic::Add(&total, &share),
            budget,
        )?;
        shares.push(share);
    }
    let count = choices
        .iter()
        .try_fold(0usize, |total, choice| {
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
    for (mut choice, share) in choices.into_iter().zip(shares) {
        let probability = arithmetic(
            filament_exact::RationalArithmetic::Divide(&share, &total),
            budget,
        )?;
        for draw in &mut choice.draws {
            let Some(first) = draw.posts.first() else {
                return Err(unavailable());
            };
            if !first.task_releases().is_empty() {
                return Err(unavailable());
            }
            for post in draw.posts.iter().skip(1) {
                if !same_effect(&current.frame, first, post, timed, scale, budget)? {
                    return Err(unavailable());
                }
            }
            // Retain every authenticated equivalent guarded post. The existing
            // full-key/PostState owner coalesces their identical physical image;
            // source lock proofs still inspect complete original clock effects.
        }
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
            elapsed: Rational::from_integer(Integer::from(0_u64)),
            taken: None,
            observed: false,
        },
        budget,
    )
}

#[cfg(test)]
pub(in crate::probability_certificate) mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn fraction(n: u64, d: u64) -> Rational {
        Rational::new(n.into(), d.into()).unwrap()
    }

    pub(in crate::probability_certificate) fn terminal_mass(
        graph: &SourceGraph,
        key: &ProbabilityProductKey,
        path: &mut BTreeSet<ProbabilityProductKey>,
    ) -> Rational {
        let node = &graph.nodes[key];
        if matches!(node.control, GeneralLongRunControl::Ready { .. }) {
            return Rational::from_integer(u64::from(node.control.held()).into());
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
                    sum.add(&probability.mul(&terminal_mass(graph, target, path)))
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
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Lower")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting = system.meter_limits();
        limits.states = 16384;
        limits.edges = 65536;
        limits.storage_bytes = 512_000_000;
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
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
                initial_a = initial_a.add(probability);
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
                .fold(fraction(0, 1), |sum, (_, probability)| sum.add(probability));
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
        let mut corrupt = fire.actions[0].clone();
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
        let original = graph.nodes.get_mut(&fire_key).unwrap().actions[0].clone();
        graph.nodes.get_mut(&fire_key).unwrap().actions[0] = corrupt;
        assert_ne!(
            terminal_mass(&graph, &fire_key, &mut BTreeSet::new()),
            fraction(1, 6),
            "the hand oracle detects undivided per-identity PM-2 weights"
        );
        graph.nodes.get_mut(&fire_key).unwrap().actions[0] = original;
    }
    #[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
    #[test]
    fn general_workload_replay_classifies_original_free_point_and_open_window_choices() {
        for open in [false, true] {
            let world = crate::timed_world::general_free_share_world(
                open,
                ">= rational(0, 1)",
                "<= rational(1, 1)",
            );
            let system = world.system();
            let original = world
                .package
                .graph()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name == "Lower")
                .unwrap();
            let timed = TimedSystem::for_subject(&system, &original.subject).unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.accounting = system.meter_limits();
            limits.states = 16384;
            limits.edges = 65536;
            limits.storage_bytes = 512_000_000;
            let mut meter = limits.accounting_meter(&cancel);
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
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
