// SPDX-License-Identifier: AGPL-3.0-or-later
//! Initial product payloads and the index used only until the graph takes over.

use super::*;
use fsl_replay_base::model_check::spill::{Scratch, SeenSet, SpillStorageError};

impl<S: LiveSubject> LassoSystem<'_, S> {
    /// A model can have zero, one or many initial property moves. Count
    /// model orbits separately using the original payloads alone.
    #[implements("FR-126-AC-26", "FR-126-AC-34")]
    pub(super) fn new_orbit(
        &self,
        model: &S::State,
        model_key: &StateKey,
        group: &SymmetryGroup,
        roots: &[(usize, Root<S::State>)],
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        if group.is_trivial() {
            for (_, root) in roots {
                let same = match root {
                    Root::Product(state) => &state.model_key == model_key,
                    Root::Dead(state) => &self.state_key_of(state, ctx)? == model_key,
                };
                if same {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        let current = self.orbit_key(model, group, ctx)?;
        for (_, root) in roots {
            if self.orbit_key(root.model(), group, ctx)? == current {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The state key of `model`'s orbit representative under `group`.
    fn orbit_key(
        &self,
        model: &S::State,
        group: &SymmetryGroup,
        ctx: &mut EvalContext<'_>,
    ) -> Result<StateKey, ExpansionFailure> {
        let (canonical, _) = self
            .system
            .canonical(model, group, ctx)
            .ok_or_else(|| self.record(Halt::Refusal(fault("a-reduced-product-offers-symmetry"))))?
            .map_err(|stop| self.record(Halt::Expansion(stop)))?;
        self.state_key_of(&canonical, ctx)
    }
}

pub(super) enum Root<M> {
    Product(LState<M>),
    Dead(M),
}

impl<M> Root<M> {
    pub(super) fn model(&self) -> &M {
        match self {
            Self::Product(state) => &state.model,
            Self::Dead(model) => model,
        }
    }
}

pub(super) struct Roots<M> {
    ceiling: Option<u64>,
    memory: BTreeMap<Vec<u8>, LState<M>>,
    seen: SeenSet,
    scratch: Option<Scratch>,
    // Before sorting, protocol start can reuse a previously settled model
    // even if its initial letter had no outgoing property transition.
    pub(super) payloads: Vec<(usize, Root<M>)>,
    products: usize,
    pub(super) repeats: u64,
}

impl<M: Clone> Roots<M> {
    pub(super) fn new(ceiling: Option<u64>) -> Self {
        Self {
            ceiling,
            memory: BTreeMap::new(),
            seen: SeenSet::new(),
            scratch: None,
            payloads: Vec::new(),
            products: 0,
            repeats: 0,
        }
    }

    /// Return false only for the first distinct product beyond the budget.
    #[implements("FR-126-AC-26", "FR-126-AC-33", "FR-126-AC-34")]
    pub(super) fn admit(
        &mut self,
        key: Vec<u8>,
        state: LState<M>,
        max_states: usize,
    ) -> Result<bool, SpillStorageError> {
        let duplicate = if self.ceiling.is_some() {
            self.seen.get(&key)?.is_some()
        } else {
            self.memory.contains_key(&key)
        };
        if duplicate {
            self.repeats = self.repeats.saturating_add(1);
            return Ok(true);
        }
        if self.products >= max_states {
            return Ok(false);
        }
        if self.ceiling.is_some() {
            self.seen
                .insert(&key, self.products, self.ceiling, &mut self.scratch)?;
            self.payloads.push((self.products, Root::Product(state)));
        } else {
            self.memory.insert(key, state);
        }
        self.products += 1;
        Ok(true)
    }

    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-126-AC-35")]
    pub(super) fn finish<T>(
        mut self,
        dead: &mut Vec<DeadRoot<M, T>>,
    ) -> Result<Vec<LState<M>>, SpillStorageError> {
        // Compact product payloads in place, keeping dead evidence in arrival order.
        self.payloads.retain_mut(|(_, root)| match root {
            Root::Product(_) => true,
            Root::Dead(model) => {
                dead.push(DeadRoot {
                    via: None,
                    model: model.clone(),
                    depth: 0,
                });
                false
            }
        });
        if self.ceiling.is_none() {
            return Ok(self.memory.into_values().collect());
        }
        let sorted = self.seen.order_roots(&mut self.payloads);
        sorted.and(self.close())?;
        Ok(self
            .payloads
            .into_iter()
            .filter_map(|(_, root)| match root {
                Root::Product(state) => Some(state),
                Root::Dead(_) => None,
            })
            .collect())
    }

    #[implements("FR-126-AC-35")]
    pub(super) fn close(&mut self) -> Result<(), SpillStorageError> {
        self.seen
            .close()
            .and(self.scratch.as_mut().map_or(Ok(()), Scratch::remove))
    }
}
