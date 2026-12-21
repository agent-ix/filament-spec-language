// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite causal completion of virtual Free accounting prefixes.

use super::*;

/// Positive-support reverse closure under a caller-authenticated source relation.
#[implements("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub fn support_predecessors<'fund>(
    product: &ProbProduct,
    mut reached: Vec<bool>,
    keep: impl Fn(&ProbEdge) -> bool,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<Vec<bool>, ProbabilityDocumentError> {
    if reached.len() != product.states.len() {
        return Err(ProbabilityDocumentError::MalformedMember("state"));
    }
    loop {
        let mut changed = false;
        for edge in &product.edges {
            admission.visit().map_err(|_| admission.denied())?;
            if is_positive(&edge.probability)
                && keep(edge)
                && reached[edge.to.index()]
                && !reached[edge.from.index()]
            {
                reached[edge.from.index()] = true;
                changed = true;
            }
        }
        if !changed {
            return Ok(reached);
        }
    }
}

impl<'b, 's, 'm, 'a, A, K> Builder<'b, 's, 'm, A, K>
where
    A: FundedProbability<'a>,
    K: FnMut(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    /// Under every scheduler a free identity's window may close unfired, so
    /// waiting past an earlier free proposal is a legal behaviour. The
    /// source races draw one proposal per enabled free identity and cannot
    /// continue past it. A lawful wait that is dropped although some free
    /// identity of its original Ready is still legal there is therefore a
    /// dead corner behind a mandatory proposal: the source is incomplete,
    /// and no lock or payoff may be derived from it (FR-204-AC-44).
    /// With a free racer in the original Ready, a dropped wait that ends
    /// where no wait or step remains under a strict upper bound, which time
    /// only approaches, is such a corner too: it is no lock, and dropping it
    /// would leave the zero-time cycle with no delay exit, read as a lock
    /// paying 0. Workload races fix every identity's delay and are not
    /// affected.
    #[implements("FR-204-AC-44", "FR-204-AC-45", "FR-921-AC-33")]
    fn refuse_dead_corner_behind_mandatory_proposal(
        &mut self,
        eligible: &[bool],
    ) -> Result<(), Error> {
        if matches!(self.claim.scheduler(), ProbScheduler::Workload(_)) {
            return Ok(());
        }
        for at in 0..self.source.positions.len() {
            self.visit()?;
            let position = &self.source.positions[at];
            let GeneralLongRunControl::Free { ready, .. } = &position.control else {
                continue;
            };
            if eligible[at] || position.tail != DigitalTail::Running {
                continue;
            }
            let ready = Self::known_id(&self.known, &mut self.admission, ready.as_bytes())?
                .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
            // A Free position carries the commit timer as one extra entry; the
            // windows are regions of the live clocks alone.
            let region = self.source.positions[at].geometry.region.without_timer();
            let windows = self.current_windows(ready)?;
            // The same rule as the checker's `qualify_with`: a free racer in
            // the original Ready (non-empty windows) and a dropped wait with no
            // outgoing edge that ends at a time-lock whose binding bound is
            // strict. `time_lock_attained` reads the dead position's own point,
            // so a strict bound on a clock far from its bound does not count.
            if !windows.is_empty() && self.source.dead.contains(&ProbStateId(at)) {
                let model = Rc::clone(&self.source.positions[at].model);
                let mut geometry = self.cloned_geometry(at)?;
                geometry.region = geometry.region.without_timer();
                let point = self.representative_of(&model, &geometry)?;
                let locked = {
                    let item = self.admission.item_mut();
                    self.timed.time_lock_attained(&point, item.ctx_mut())
                };
                if locked? == Some(false) {
                    return Err(
                        crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage.into(),
                    );
                }
            }
            for window in windows.iter() {
                self.poll()?;
                let declared =
                    self.system
                        .input()
                        .probabilistic
                        .delays()
                        .iter()
                        .any(|declaration| {
                            let operation = declaration.operation();
                            self.system
                                .operation_text(operation.declaring().clone(), operation.name())
                                == Some(window.identity.operation.as_str())
                        });
                if !declared && window.regions.iter().any(|legal| legal == &region) {
                    return Err(
                        crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage.into(),
                    );
                }
            }
        }
        Ok(())
    }

    /// A Free prefix is a part of an ORIGINAL complete race, or a qualified
    /// idle interval. Accounting past every possible finish is not a new
    /// scheduler action and supplies neither a lock nor a terminal payoff.
    #[implements("FR-196-AC-28", "FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    pub(super) fn qualify_free_prefixes(&mut self) -> Result<(), Error> {
        let count = self.source.positions.len();
        let mut eligible = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut eligible, count)?;
        Self::collection_work(&mut self.admission, Some(count))?;
        eligible.resize(count, false);
        for at in 0..count {
            self.visit()?;
            eligible[at] = !matches!(
                self.source.positions[at].control,
                GeneralLongRunControl::Free { .. }
            );
        }
        for (state, _) in &self.source.product.decided {
            eligible[state.index()] = true;
        }
        for index in 0..self.source.product.edges.len() {
            self.visit()?;
            let edge = &self.source.product.edges[index];
            let position = &self.source.positions[edge.from.index()];
            let GeneralLongRunControl::Free { ready, .. } = &position.control else {
                continue;
            };
            let target = &self.source.positions[edge.to.index()];
            let completes = match &target.control {
                GeneralLongRunControl::Fire {
                    ready: target_ready,
                    ..
                } => {
                    position.tail == DigitalTail::Running
                        && ready == target_ready
                        && position.phase == target.phase
                        && position.control.held() == target.control.held()
                }
                GeneralLongRunControl::Ready { .. } => {
                    matches!(edge.choice, ProductAction::IdleObserve)
                        && {
                            let admission = &mut self.admission;
                            self.source
                                .observations
                                .get_by(&index, &mut |left, right| {
                                    Self::collection_work(admission, Some(1))?;
                                    Ok::<_, Error>(left.cmp(right))
                                })?
                                .is_some()
                        }
                        && position.tail == DigitalTail::IdleDelayed
                        && target.tail == DigitalTail::IdleReady
                }
                _ => false,
            };
            if completes && is_positive(&edge.probability) {
                eligible[edge.from.index()] = true;
            }
        }
        let positions = &self.source.positions;
        let eligible = support_predecessors(
            &self.source.product,
            eligible,
            |edge| {
                let left = &positions[edge.from.index()];
                let right = &positions[edge.to.index()];
                match (&left.control, &right.control) {
                    (
                        GeneralLongRunControl::Free { ready: a, .. },
                        GeneralLongRunControl::Free { ready: b, .. },
                    ) => {
                        a == b
                            && left.phase == right.phase
                            && left.control.held() == right.control.held()
                    }
                    _ => false,
                }
            },
            &mut self.admission,
        )?;
        self.refuse_dead_corner_behind_mandatory_proposal(&eligible)?;
        let mut reachable = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut reachable, count)?;
        Self::collection_work(&mut self.admission, Some(count))?;
        reachable.resize(count, false);
        for (_, _, root) in &self.source.product.initial {
            reachable[root.index()] = true;
        }
        loop {
            let mut changed = false;
            for index in 0..self.source.product.edges.len() {
                self.visit()?;
                let edge = &self.source.product.edges[index];
                if reachable[edge.from.index()]
                    && eligible[edge.to.index()]
                    && is_positive(&edge.probability)
                    && !reachable[edge.to.index()]
                {
                    reachable[edge.to.index()] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for at in 0..count {
            self.visit()?;
            if !reachable[at]
                && !matches!(
                    self.source.positions[at].control,
                    GeneralLongRunControl::Free { .. }
                )
            {
                return Err(
                    crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage.into(),
                );
            }
        }
        let mut mapped = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut mapped, count)?;
        Self::collection_work(&mut self.admission, Some(count))?;
        mapped.resize(count, None);
        let mut positions = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut positions, count)?;
        let old = std::mem::replace(&mut self.source.positions, positions);
        for (index, position) in old.into_iter().enumerate() {
            self.visit()?;
            if reachable[index] {
                mapped[index] = Some(ProbStateId(self.source.positions.len()));
                self.source.positions.push(position);
            }
        }
        let mut enabled = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut enabled, count)?;
        let old = std::mem::replace(&mut self.source.enabled, enabled);
        for (index, enabled) in old.into_iter().enumerate() {
            self.poll()?;
            if reachable[index] {
                self.source.enabled.push(enabled);
            }
        }
        let mut states = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut states, count)?;
        let old = std::mem::replace(&mut self.source.product.states, states);
        for (index, state) in old.into_iter().enumerate() {
            self.visit()?;
            if reachable[index] {
                self.source.product.states.push(state);
            }
        }
        let mut labels = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut labels, count)?;
        let old = std::mem::replace(&mut self.source.product.labels, labels);
        for (index, labels) in old.into_iter().enumerate() {
            self.poll()?;
            if reachable[index] {
                self.source.product.labels.push(labels);
            }
        }
        let observed = std::mem::replace(&mut self.source.observations, SourceSet::new(true));
        let capacity = self.source.product.edges.len();
        let mut edges = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut edges, capacity)?;
        let old = std::mem::replace(&mut self.source.product.edges, edges);
        for (index, mut edge) in old.into_iter().enumerate() {
            self.visit()?;
            let (Some(from), Some(to)) = (mapped[edge.from.index()], mapped[edge.to.index()])
            else {
                continue;
            };
            edge.from = from;
            edge.to = to;
            if observed
                .get_by(&index, &mut |left, right| {
                    Self::collection_work(&mut self.admission, Some(1))?;
                    Ok::<_, Error>(left.cmp(right))
                })?
                .is_some()
            {
                self.source.observations.insert_by_with(
                    self.source.product.edges.len(),
                    (),
                    &mut self.admission,
                    Self::collection_work,
                    Self::reserve_capacity,
                    |admission, left, right| {
                        Self::collection_work(admission, Some(1))?;
                        Ok::<_, Error>(left.cmp(right))
                    },
                )?;
            }
            self.source.product.edges.push(edge);
        }
        for (_, _, root) in &mut self.source.product.initial {
            Self::collection_work(&mut self.admission, Some(1))?;
            *root =
                mapped[root.index()].ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        }
        let old = std::mem::take(&mut self.source.product.decided);
        for (state, value) in old {
            self.poll()?;
            if let Some(at) = mapped[state.index()] {
                Self::reserve_capacity(&mut self.admission, &mut self.source.product.decided, 1)?;
                self.source.product.decided.push((at, value));
            }
        }
        self.source.dead.clear();
        for at in 0..self.source.product.states.len() {
            self.visit()?;
            let state = ProbStateId(at);
            if self.source.product.outgoing(state).is_empty()
                && !self
                    .source
                    .product
                    .decided
                    .iter()
                    .any(|(decided, _)| *decided == state)
            {
                Self::reserve_capacity(&mut self.admission, &mut self.source.dead, 1)?;
                self.source.dead.push(state);
            }
        }
        Ok(())
    }
}

#[cfg(feature = "test-support")]
pub(super) fn run_scenario<
    'model,
    S: crate::exact_probabilistic::private_scenarios::Scenario<'model>,
>(
    name: &str,
    scenario: &mut S,
) -> bool {
    retention_tests::run_scenario(name, scenario)
}

#[cfg(feature = "test-support")]
#[path = "free_retention_tests.rs"]
mod retention_tests;
