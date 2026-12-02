// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite causal completion of virtual Free accounting prefixes.

use super::*;

/// Positive-support reverse closure under a caller-authenticated source relation.
#[implements("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(crate) fn support_predecessors(
    product: &ProbProduct,
    mut reached: Vec<bool>,
    keep: impl Fn(&ProbEdge) -> bool,
    admission: &mut ProbabilityKeyAdmission<'_>,
) -> Result<Vec<bool>, ProbabilityDocumentError> {
    if reached.len() != product.states.len() {
        return Err(ProbabilityDocumentError::MalformedMember("state"));
    }
    loop {
        let mut changed = false;
        for edge in &product.edges {
            admission
                .work(1)
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            if edge.probability > zero()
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

impl<'b, 's, 'm, 'a, K> Builder<'b, 's, 'm, 'a, K>
where
    K: FnMut(
        &Position,
        &mut ProbabilityKeyAdmission<'a>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    /// A Free prefix is a part of an ORIGINAL complete race, or a qualified
    /// idle interval. Accounting past every possible finish is not a new
    /// scheduler action and supplies neither a lock nor a terminal payoff.
    #[implements("FR-196-AC-28", "FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    pub(super) fn qualify_free_prefixes(&mut self) -> Result<(), Error> {
        let count = self.source.positions.len();
        self.reserve(
            count
                .saturating_mul(
                    std::mem::size_of::<Position>()
                        + std::mem::size_of::<ProbKey>()
                        + 3 * std::mem::size_of::<Vec<bool>>()
                        + std::mem::size_of::<Vec<ModelTransition>>()
                        + 3 * std::mem::size_of::<usize>()
                        + 3 * std::mem::size_of::<bool>(),
                )
                .saturating_add(
                    self.source
                        .product
                        .edges
                        .len()
                        .saturating_mul(std::mem::size_of::<ProbEdge>() + 48),
                ),
        )?;
        let mut eligible = vec![false; count];
        for at in 0..count {
            self.work(1)?;
            eligible[at] = !matches!(
                self.source.positions[at].control,
                GeneralLongRunControl::Free { .. }
            );
        }
        for (state, _) in &self.source.product.decided {
            eligible[state.index()] = true;
        }
        for index in 0..self.source.product.edges.len() {
            self.work(1)?;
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
                        && self.source.observations.contains(&index)
                        && position.tail == DigitalTail::IdleDelayed
                        && target.tail == DigitalTail::IdleReady
                }
                _ => false,
            };
            if completes && edge.probability > zero() {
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
        let mut reachable = vec![false; count];
        for (_, _, root) in &self.source.product.initial {
            reachable[root.index()] = true;
        }
        loop {
            let mut changed = false;
            for index in 0..self.source.product.edges.len() {
                self.work(1)?;
                let edge = &self.source.product.edges[index];
                if reachable[edge.from.index()]
                    && eligible[edge.to.index()]
                    && edge.probability > zero()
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
            self.work(1)?;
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
        let mut mapped = vec![None; count];
        let old = std::mem::replace(&mut self.source.positions, Vec::with_capacity(count));
        for (index, position) in old.into_iter().enumerate() {
            self.work(1)?;
            if reachable[index] {
                mapped[index] = Some(ProbStateId(self.source.positions.len()));
                self.source.positions.push(position);
            }
        }
        let old = std::mem::replace(&mut self.source.enabled, Vec::with_capacity(count));
        for (index, enabled) in old.into_iter().enumerate() {
            if reachable[index] {
                self.source.enabled.push(enabled);
            }
        }
        let old = std::mem::replace(&mut self.source.product.states, Vec::with_capacity(count));
        for (index, state) in old.into_iter().enumerate() {
            self.work(1)?;
            if reachable[index] {
                self.source.product.states.push(state);
            }
        }
        let old = std::mem::replace(&mut self.source.product.labels, Vec::with_capacity(count));
        for (index, labels) in old.into_iter().enumerate() {
            if reachable[index] {
                self.source.product.labels.push(labels);
            }
        }
        let observed = std::mem::take(&mut self.source.observations);
        let capacity = self.source.product.edges.len();
        let old = std::mem::replace(&mut self.source.product.edges, Vec::with_capacity(capacity));
        for (index, mut edge) in old.into_iter().enumerate() {
            self.work(1)?;
            let (Some(from), Some(to)) = (mapped[edge.from.index()], mapped[edge.to.index()])
            else {
                continue;
            };
            edge.from = from;
            edge.to = to;
            if observed.contains(&index) {
                self.source
                    .observations
                    .insert(self.source.product.edges.len());
            }
            self.source.product.edges.push(edge);
        }
        for (_, _, root) in &mut self.source.product.initial {
            *root =
                mapped[root.index()].ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        }
        let old = std::mem::take(&mut self.source.product.decided);
        for (state, value) in old {
            if let Some(at) = mapped[state.index()] {
                self.source.product.decided.push((at, value));
            }
        }
        self.source.dead.clear();
        for at in 0..self.source.product.states.len() {
            self.work(1)?;
            let state = ProbStateId(at);
            if self.source.product.outgoing(state).is_empty()
                && !self
                    .source
                    .product
                    .decided
                    .iter()
                    .any(|(decided, _)| *decided == state)
            {
                self.source.dead.push(state);
            }
        }
        Ok(())
    }
}
