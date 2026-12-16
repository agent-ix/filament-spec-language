// SPDX-License-Identifier: AGPL-3.0-or-later
//! A position's complete enabled-edge set over one common timestamp zone.

use filament_checked::model::task::ClockOp;
use filament_exact::{Cancel, Rational};
use ix_trace_rs::implements;

use super::{AutomatonError, ClockedEdge, Letter, StateId, TimedClaim};

/// One lane, its original negation state, and the reset timestamp of each
/// clock. Sharing timestamp coordinates preserves cross-lane correlations.
pub type ClockedConfiguration = (usize, StateId, Vec<usize>);

/// Operations supplied by the caller's timestamp matrix and original allowance.
pub trait JointClockZone {
    /// The caller's closed matrix for the same prefix timestamps.
    type Zone;
    /// The caller's original refusal or an invalid automaton clock index.
    type Stop: From<AutomatonError>;

    /// Fund storage for the next entries without changing the caller's bounds.
    fn reserve<T>(&mut self, entries: &mut Vec<T>, additional: usize) -> Result<(), Self::Stop>;

    /// Account for visiting a cell or guard on the same ledger.
    fn visit(&mut self) -> Result<(), Self::Stop>;

    /// The original operation's cancellation handle.
    fn cancel(&self) -> &Cancel;

    /// Copy the original closed matrix under the caller's admission.
    fn copy_zone(&mut self, zone: &Self::Zone) -> Result<Self::Zone, Self::Stop>;

    /// The nonempty intersection with one closed or strict difference bound.
    /// A reversed bound uses `T[start] - T[position]` and the negated value.
    fn intersect(
        &mut self,
        zone: &Self::Zone,
        position: usize,
        start: usize,
        bound: &Rational,
        reversed: bool,
        strict: bool,
    ) -> Result<Option<Self::Zone>, Self::Stop>;
}

/// Split a common timestamp domain by the membership of each original
/// native branch. Each input says which branch owns a convex part. Several
/// parts can name the same branch. The emitted active set is their union.
/// A branch absent at one delay remains available in the other cells.
///
/// # Errors
/// Original matrix funding and cancellation.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2", "FR-1012-AC-19")]
pub fn partition_native_histories<Z: JointClockZone>(
    owner: &mut Z,
    domain: Z::Zone,
    parts: impl IntoIterator<Item = (usize, Z::Zone)>,
    dim: usize,
    mut bound: impl FnMut(&mut Z, &Z::Zone, usize, usize) -> Result<Option<(Rational, bool)>, Z::Stop>,
    mut emit: impl FnMut(&mut Z, Z::Zone, Vec<usize>) -> Result<(), Z::Stop>,
) -> Result<(), Z::Stop> {
    let mut cells = Vec::new();
    owner.reserve(&mut cells, 1)?;
    cells.push((domain, Vec::new()));
    for (branch, part) in parts {
        let mut refined = Vec::new();
        for (zone, mut enabled) in cells {
            owner.visit()?;
            if enabled.contains(&branch) {
                owner.reserve(&mut refined, 1)?;
                refined.push((zone, enabled));
                continue;
            }
            let mut inside = Some(zone);
            for left in 0..dim {
                for right in 0..dim {
                    let Some(cell) = inside.take() else {
                        break;
                    };
                    if left == right {
                        inside = Some(cell);
                        continue;
                    }
                    let Some((boundary, strict)) = bound(owner, &part, left, right)? else {
                        inside = Some(cell);
                        continue;
                    };
                    let op = if strict { ClockOp::Less } else { ClockOp::LessOrEqual };
                    let (matching, outside) = split(owner, &cell, left, right, op, &boundary)?;
                    for excluded in outside {
                        let mut retained = Vec::new();
                        owner.reserve(&mut retained, enabled.len())?;
                        retained.extend_from_slice(&enabled);
                        owner.reserve(&mut refined, 1)?;
                        refined.push((excluded, retained));
                    }
                    inside = matching;
                }
            }
            if let Some(inside) = inside {
                owner.reserve(&mut enabled, 1)?;
                enabled.push(branch);
                owner.reserve(&mut refined, 1)?;
                refined.push((inside, enabled));
            }
        }
        cells = refined;
    }
    for (zone, enabled) in cells {
        emit(owner, zone, enabled)?;
    }
    Ok(())
}

/// Restrict a cell by one original clock comparison.
///
/// # Errors
///
/// The caller's original matrix or admission failure.
pub fn restrict_clock<Z: JointClockZone>(
    owner: &mut Z,
    zone: &Z::Zone,
    position: usize,
    start: usize,
    op: ClockOp,
    bound: &Rational,
) -> Result<Option<Z::Zone>, Z::Stop> {
    match op {
        ClockOp::Less => owner.intersect(zone, position, start, bound, false, true),
        ClockOp::LessOrEqual => owner.intersect(zone, position, start, bound, false, false),
        ClockOp::Greater => owner.intersect(zone, position, start, bound, true, true),
        ClockOp::GreaterOrEqual => owner.intersect(zone, position, start, bound, true, false),
        ClockOp::Equal => match owner.intersect(zone, position, start, bound, false, false)? {
            Some(upper) => owner.intersect(&upper, position, start, bound, true, false),
            None => Ok(None),
        },
    }
}

/// Exact disjoint partition by `T[position] - T[start] op bound`.
/// The positive side is convex. Equality has two negative sides.
fn split<Z: JointClockZone>(
    owner: &mut Z,
    zone: &Z::Zone,
    position: usize,
    start: usize,
    op: ClockOp,
    bound: &Rational,
) -> Result<(Option<Z::Zone>, Vec<Z::Zone>), Z::Stop> {
    let mut outside = Vec::new();
    if op == ClockOp::Equal {
        let kept = restrict_clock(owner, zone, position, start, op, bound)?;
        for reversed in [false, true] {
            if let Some(part) = owner.intersect(zone, position, start, bound, reversed, true)? {
                owner.reserve(&mut outside, 1)?;
                outside.push(part);
            }
        }
        return Ok((kept, outside));
    }
    let (reversed, strict) = match op {
        ClockOp::Less => (false, true),
        ClockOp::LessOrEqual => (false, false),
        ClockOp::Greater => (true, true),
        ClockOp::GreaterOrEqual => (true, false),
        ClockOp::Equal => unreachable!("equality has two complement cells"),
    };
    let kept = owner.intersect(zone, position, start, bound, reversed, strict)?;
    if let Some(part) = owner.intersect(zone, position, start, bound, !reversed, !strict)? {
        owner.reserve(&mut outside, 1)?;
        outside.push(part);
    }
    Ok((kept, outside))
}

/// Split a full path zone at each original goal comparison. Every enabled
/// representative then reads those elapsed or step-delay comparisons with
/// the same truth value as every other point in its cell.
///
/// # Errors
///
/// The caller's original matrix, storage or work refusal.
pub fn partition_goal_comparisons<Z: JointClockZone>(
    owner: &mut Z,
    zone: Z::Zone,
    cut: usize,
    goals: &[(bool, Rational)],
    mut emit: impl FnMut(&mut Z, Z::Zone) -> Result<(), Z::Stop>,
) -> Result<(), Z::Stop> {
    let mut zones = Vec::new();
    owner.reserve(&mut zones, 1)?;
    zones.push(zone);
    for (step, bound) in goals {
        if *step {
            for position in 1..=cut {
                zones = refine_bound(owner, zones, position, position - 1, bound)?;
            }
        } else {
            zones = refine_bound(owner, zones, cut, 0, bound)?;
        }
    }
    for zone in zones {
        emit(owner, zone)?;
    }
    Ok(())
}

fn refine_bound<Z: JointClockZone>(
    owner: &mut Z,
    zones: Vec<Z::Zone>,
    position: usize,
    start: usize,
    bound: &Rational,
) -> Result<Vec<Z::Zone>, Z::Stop> {
    let mut result = Vec::new();
    for zone in zones {
        owner.visit()?;
        let (equal, outside) = split(owner, &zone, position, start, ClockOp::Equal, bound)?;
        owner.reserve(&mut result, outside.len() + usize::from(equal.is_some()))?;
        result.extend(equal);
        result.extend(outside);
    }
    Ok(result)
}

/// Partition one correlated region by the guards of every actual outgoing
/// edge. Each edge carries the reset-origin index for each of its source
/// configuration's clocks. The emitted indices are into the original slice.
///
/// All alternatives use the same timestamp coordinate. A disabled edge
/// removes just that edge from the enabled set. Cells with an empty set
/// are retained so callers can prove that the union covers the input.
///
/// # Errors
///
/// The original work, storage and matrix refusal, or an invalid reset origin.
pub fn partition_clocked_edges<Z: JointClockZone>(
    owner: &mut Z,
    zone: Z::Zone,
    position: usize,
    alternatives: &[(&ClockedEdge, &[usize])],
    mut emit: impl FnMut(&mut Z, Z::Zone, Vec<usize>) -> Result<(), Z::Stop>,
) -> Result<(), Z::Stop> {
    let mut partition = Vec::new();
    owner.reserve(&mut partition, 1)?;
    partition.push((zone, Vec::new()));

    for (index, (edge, starts)) in alternatives.iter().enumerate() {
        let mut refined = Vec::new();
        for (zone, enabled) in partition {
            owner.visit()?;
            let mut matching = Some(zone);
            for guard in &edge.guard {
                let Some(zone) = matching.take() else {
                    break;
                };
                owner.visit()?;
                let start = *starts.get(guard.place()).ok_or(AutomatonError::Invariant {
                    invariant: "joint-clock-guard-has-an-original-reset",
                })?;
                let (kept, excluded) =
                    split(owner, &zone, position, start, guard.op(), guard.bound())?;
                for outside in excluded {
                    let mut carried = Vec::new();
                    owner.reserve(&mut carried, enabled.len())?;
                    carried.extend_from_slice(&enabled);
                    owner.reserve(&mut refined, 1)?;
                    refined.push((outside, carried));
                }
                matching = kept;
            }
            if let Some(matching) = matching {
                let mut enabled = enabled;
                owner.reserve(&mut enabled, 1)?;
                enabled.push(index);
                owner.reserve(&mut refined, 1)?;
                refined.push((matching, enabled));
            }
        }
        partition = refined;
    }
    for (zone, enabled) in partition {
        emit(owner, zone, enabled)?;
    }
    Ok(())
}

/// Read one position in all original negation configurations. On each cell,
/// retain every enabled transition and its individual source and target.
/// Equal successors are interned locally, leaving every nondeterministic edge
/// available to the caller's acceptance graph.
///
/// # Errors
///
/// Original caller admission, automaton or matrix failures.
pub fn advance_clocked_position<Z: JointClockZone>(
    owner: &mut Z,
    zone: Z::Zone,
    position: usize,
    live: &[ClockedConfiguration],
    mut successors: impl FnMut(usize, StateId) -> Result<Vec<ClockedEdge>, Z::Stop>,
    mut emit: impl FnMut(
        &mut Z,
        Z::Zone,
        Vec<ClockedConfiguration>,
        Vec<(usize, usize)>,
    ) -> Result<(), Z::Stop>,
) -> Result<(), Z::Stop> {
    let mut transitions = Vec::new();
    for (source, (lane, state, _)) in live.iter().enumerate() {
        owner.visit()?;
        let edges = successors(*lane, *state)?;
        owner.reserve(&mut transitions, edges.len())?;
        transitions.extend(edges.into_iter().map(|edge| (source, edge)));
    }
    let mut guards = Vec::new();
    owner.reserve(&mut guards, transitions.len())?;
    for (source, edge) in &transitions {
        guards.push((edge, live[*source].2.as_slice()));
    }

    partition_clocked_edges(owner, zone, position, &guards, |owner, zone, enabled| {
        let mut reached = Vec::new();
        owner.reserve(&mut reached, enabled.len())?;
        for index in enabled {
            owner.visit()?;
            let (source, edge) = &transitions[index];
            let (lane, _, earlier) = &live[*source];
            let mut stamps = Vec::new();
            owner.reserve(&mut stamps, earlier.len())?;
            stamps.extend_from_slice(earlier);
            for &clock in &edge.resets {
                *stamps.get_mut(clock).ok_or(AutomatonError::Invariant {
                    invariant: "joint-clock-reset-has-an-original-clock",
                })? = position;
            }
            reached.push(((*lane, edge.target, stamps), *source));
        }
        reached.sort_unstable();
        let mut configurations = Vec::new();
        let mut links = Vec::new();
        owner.reserve(&mut configurations, reached.len())?;
        owner.reserve(&mut links, reached.len())?;
        for (next, source) in reached {
            if configurations.last() != Some(&next) {
                configurations.push(next);
            }
            links.push((source, configurations.len() - 1));
        }
        emit(owner, zone, configurations, links)
    })
}

type CappedConfiguration = (usize, StateId, Vec<(usize, usize)>);

struct TailPhase {
    /// A canonical set, with separate identities for individual configurations.
    states: Vec<CappedConfiguration>,
    /// Source and target indices in the preceding and current canonical sets.
    incoming: Vec<(usize, usize)>,
    /// The preceding phase of this same correlated cell's history.
    parent: Option<usize>,
}

/// Read every position of the original words, then their fixed positive tail,
/// partitioning the same timestamp region for all policy lanes.
///
/// # Errors
///
/// Original work, storage, cancellation, matrix or automaton failure.
pub fn read_clocked_word<Z: JointClockZone>(
    owner: &mut Z,
    zone: Z::Zone,
    cut: usize,
    expiry: usize,
    words: &mut [(TimedClaim, Vec<Letter>)],
    mut emit: impl FnMut(&mut Z, Z::Zone, bool) -> Result<(), Z::Stop>,
) -> Result<(), Z::Stop> {
    if words.is_empty() {
        return emit(owner, zone, false);
    }
    let mut initial = Vec::new();
    owner.reserve(&mut initial, words.len())?;
    for (lane, (automaton, word)) in words.iter_mut().enumerate() {
        owner.visit()?;
        if word.len() != cut.saturating_add(1) {
            return Err(AutomatonError::Invariant {
                invariant: "every-plan-negation-word-reads-the-full-prefix",
            }
            .into());
        }
        let mut starts = Vec::new();
        owner.reserve(&mut starts, automaton.clock_count())?;
        starts.resize(automaton.clock_count(), 0);
        initial.push((lane, automaton.initial()?, starts));
    }
    let mut cells = Vec::new();
    owner.reserve(&mut cells, 1)?;
    cells.push((zone, initial));
    for position in 0..=cut {
        let mut next = Vec::new();
        for (zone, live) in cells {
            advance_clocked_position(
                owner,
                zone,
                position,
                &live,
                |lane, state| {
                    let (automaton, word) = &mut words[lane];
                    automaton
                        .successors(state, word[position])
                        .map_err(Into::into)
                },
                |owner, zone, reached, _| {
                    owner.reserve(&mut next, 1)?;
                    next.push((zone, reached));
                    Ok(())
                },
            )?;
        }
        cells = next;
    }
    for (zone, live) in cells {
        read_clocked_tail(owner, zone, cut, expiry, live, words, &mut emit)?;
    }
    Ok(())
}

/// Fold the fixed positive idle tail of one exact plan region. Logical tail
/// indices after `cut` refer to `T[cut] + (index - cut) * period` in the
/// caller's algebra. `expiry` is the first number of periods strictly
/// beyond every clock comparison. Use a conservative larger number if needed.
///
/// Each emitted cell has a whole synchronized reachable-set loop. Its verdict
/// is true exactly when some original lane has an accepting continuation in
/// the graph of individual configurations through that loop.
///
/// # Errors
///
/// Original work, storage, cancellation, matrix or automaton failure.
pub fn read_clocked_tail<Z: JointClockZone>(
    owner: &mut Z,
    zone: Z::Zone,
    cut: usize,
    expiry: usize,
    live: Vec<ClockedConfiguration>,
    words: &mut [(TimedClaim, Vec<Letter>)],
    mut emit: impl FnMut(&mut Z, Z::Zone, bool) -> Result<(), Z::Stop>,
) -> Result<(), Z::Stop> {
    let (states, mapping) = cap_clocks(owner, &live, cut, cut, expiry)?;
    let mut phases = Vec::new();
    owner.reserve(&mut phases, 1)?;
    phases.push(TailPhase {
        states,
        incoming: Vec::new(),
        parent: None,
    });
    let mut pending = Vec::new();
    owner.reserve(&mut pending, 1)?;
    pending.push((zone, cut, live, mapping, 0));

    while let Some((zone, position, live, mapping, parent)) = pending.pop() {
        owner.visit()?;
        let next = position.checked_add(1).ok_or(AutomatonError::Invariant {
            invariant: "planned-tail-position-fits",
        })?;
        // The graph check only borrows the automata after this read finishes.
        // Keep emissions in caller-funded storage until that borrow is released.
        let mut reached = Vec::new();
        advance_clocked_position(
            owner,
            zone,
            next,
            &live,
            |lane, state| {
                let (automaton, word) = &mut words[lane];
                let final_letter = *word.last().ok_or(AutomatonError::Invariant {
                    invariant: "timed-plan-lane-has-a-final-letter",
                })?;
                automaton
                    .successors(state, final_letter)
                    .map_err(Into::into)
            },
            |owner, zone, live, incoming| {
                owner.reserve(&mut reached, 1)?;
                reached.push((zone, live, incoming));
                Ok(())
            },
        )?;
        for (zone, live, mut incoming) in reached {
            let (states, next_mapping) = cap_clocks(owner, &live, next, cut, expiry)?;
            for (source, target) in &mut incoming {
                owner.visit()?;
                *source = mapping[*source];
                *target = next_mapping[*target];
            }
            incoming.sort_unstable();
            incoming.dedup();
            let mut previous = Some(parent);
            let mut repeated = None;
            while let Some(index) = previous {
                owner.visit()?;
                if phases[index].states == states {
                    repeated = Some(index);
                    break;
                }
                previous = phases[index].parent;
            }
            match repeated {
                Some(first) => {
                    let accepts = accepting_cycle(owner, &phases, parent, first, &incoming, words)?;
                    emit(owner, zone, accepts)?;
                }
                None => {
                    owner.reserve(&mut phases, 1)?;
                    let next_phase = phases.len();
                    phases.push(TailPhase {
                        states,
                        incoming,
                        parent: Some(parent),
                    });
                    owner.reserve(&mut pending, 1)?;
                    pending.push((zone, next, live, next_mapping, next_phase));
                }
            }
        }
    }
    Ok(())
}

fn cap_clocks<Z: JointClockZone>(
    owner: &mut Z,
    live: &[ClockedConfiguration],
    position: usize,
    cut: usize,
    expiry: usize,
) -> Result<(Vec<CappedConfiguration>, Vec<usize>), Z::Stop> {
    let mut ordered = Vec::new();
    owner.reserve(&mut ordered, live.len())?;
    for (original, (lane, state, starts)) in live.iter().enumerate() {
        owner.visit()?;
        let mut clocks = Vec::new();
        owner.reserve(&mut clocks, starts.len())?;
        for &start in starts {
            owner.visit()?;
            let age = position - start.max(cut);
            let identity = if age >= expiry {
                (usize::MAX, 0)
            } else if start > cut {
                (cut + 1, age)
            } else {
                (start, age)
            };
            clocks.push(identity);
        }
        ordered.push(((*lane, *state, clocks), original));
    }
    ordered.sort_unstable();
    let mut states = Vec::new();
    let mut mapping = Vec::new();
    owner.reserve(&mut states, live.len())?;
    owner.reserve(&mut mapping, live.len())?;
    mapping.resize(live.len(), 0);
    for (state, original) in ordered {
        if states.last() != Some(&state) {
            states.push(state);
        }
        mapping[original] = states.len() - 1;
    }
    Ok((states, mapping))
}

fn accepting_cycle<Z: JointClockZone>(
    owner: &mut Z,
    phases: &[TailPhase],
    last: usize,
    first: usize,
    to_first: &[(usize, usize)],
    words: &[(TimedClaim, Vec<Letter>)],
) -> Result<bool, Z::Stop> {
    use crate::fairness::{components, EdgeLabel, FairnessError, Graph, Vertex};

    let mut order = Vec::new();
    let mut phase = last;
    loop {
        owner.visit()?;
        owner.reserve(&mut order, 1)?;
        order.push(phase);
        if phase == first {
            break;
        }
        phase = phases[phase].parent.ok_or(AutomatonError::Invariant {
            invariant: "timed-plan-tail-loop-is-in-the-phase-history",
        })?;
    }
    order.reverse();
    let mut graph = Graph::new();
    let mut configs = Vec::new();
    let mut offsets = Vec::new();
    owner.reserve(&mut offsets, order.len())?;
    for &index in &order {
        offsets.push(configs.len());
        owner.reserve(&mut configs, phases[index].states.len())?;
        for (lane, state, _) in &phases[index].states {
            owner.visit()?;
            graph.add_vertex([]);
            configs.push((*lane, *state));
        }
    }
    let graph_error = |_| AutomatonError::Invariant {
        invariant: "timed-plan-tail-graph-uses-existing-configurations",
    };
    for at in 0..order.len() {
        let (target, edges) = if at + 1 == order.len() {
            (0, to_first)
        } else {
            (at + 1, phases[order[at + 1]].incoming.as_slice())
        };
        for &(from, to) in edges {
            owner.visit()?;
            graph
                .add_edge(
                    Vertex::new(offsets[at] + from),
                    Vertex::new(offsets[target] + to),
                    EdgeLabel::Stutter,
                )
                .map_err(graph_error)?;
        }
    }
    let within = (0..configs.len()).map(Vertex::new).collect();
    let components = components(&graph, &within, owner.cancel()).map_err(|error| match error {
        FairnessError::Cancelled => owner
            .cancel()
            .cause()
            .map_or_else(|| graph_error(error), AutomatonError::Cancelled),
        other => graph_error(other),
    })?;
    for part in components {
        owner.visit()?;
        if !part.has_edge() {
            continue;
        }
        let lane = configs[part.vertices()[0].index()].0;
        let automaton = &words[lane].0;
        let mut accepts = true;
        for set in 0..automaton.acceptance_set_count() {
            let mut fulfilled = false;
            for vertex in part.vertices() {
                owner.visit()?;
                let (belongs, state) = configs[vertex.index()];
                if belongs == lane && automaton.is_accepting_in(set, state) {
                    fulfilled = true;
                    break;
                }
            }
            if !fulfilled {
                accepts = false;
                break;
            }
        }
        if accepts {
            return Ok(true);
        }
    }
    Ok(false)
}
