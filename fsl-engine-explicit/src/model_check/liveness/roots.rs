// SPDX-License-Identifier: AGPL-3.0-or-later
//! Initial model-root custody before typed C2 publication.

use super::*;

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
    // Before sorting, protocol start can reuse a previously settled model
    // even if its initial letter had no outgoing property transition.
    pub(super) payloads: Vec<(usize, Root<M>)>,
}

impl<M: Clone> Roots<M> {
    pub(super) fn new() -> Self {
        Self {
            payloads: Vec::new(),
        }
    }

    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-126-AC-35")]
    pub(super) fn finish<T>(
        self,
        dead: &mut Vec<DeadRoot<M, T>>,
    ) -> Vec<LState<M>> {
        self.payloads.into_iter().filter_map(|(_, root)| match root {
                Root::Product(state) => Some(state),
                Root::Dead(model) => {
                    dead.push(DeadRoot { via: None, model, depth: 0 });
                    None
                }
            }).collect()
    }
}
