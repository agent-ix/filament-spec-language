// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-021 EI-6 (FR-161 "Start", "Steps", "Length and limits"): turning a
//! path of a symmetry-reduced graph into a concrete path of the subject.
//!
//! [`Lift`] keeps `σ`, with the concrete state `σ(canonical state)`. It
//! starts at the first initial state in subject order whose canonical form
//! is the path's first state, with `σ = π0⁻¹` for the permutation `π0` the
//! canonicaliser returned for it. Each retained edge `(source, t, target,
//! π)` becomes the concrete step `σ(t)` to `σ ∘ π⁻¹ (target)`, and `σ`
//! becomes `σ ∘ π⁻¹`; a successor that was never canonicalised is the same
//! step with `π` the identity. Every lifted step is an admitted canonical
//! graph edge mapped through the symmetry action and counted against the
//! run's remaining `max_transitions`.
//!
//! Under the trivial group a model path is already concrete. Protocol
//! paths additionally lift delivery-label canonical edges by re-executing
//! them from the concrete source (FR-205), retaining fresh delivery indices.
//! Protocol subjects supply no [`Permuter`].

use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ModelKeyError, ModelKeyExpansionError, ModelSimState, ModelSystem,
};
use fsl_eval::simulation::{
    ExpansionFailure, InitialStream, Permutation, StateKeyError, SubjectSystem, SymmetryGroup,
    TransitionSystem,
};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_replay_base::model_check::counterexample::{CounterexampleKind, ModelStep};
use ix_trace_rs::implements;

use crate::model_check::refusal::{fault, ModelCheckRefusal};

/// Why a path could not be concretised.
pub(super) enum LiftStop {
    /// An expansion or a permutation of a concrete state stopped.
    Expansion(ExpansionFailure),
    /// The concrete steps exhausted what is left of `max_transitions`.
    Transitions,
    /// An identity has no canonical encoding, or an invariant broke.
    Refusal(ModelCheckRefusal),
}

impl From<EncodingRefusal> for LiftStop {
    fn from(refusal: EncodingRefusal) -> Self {
        Self::Refusal(ModelCheckRefusal::Encoding(refusal))
    }
}

impl From<ModelCheckRefusal> for LiftStop {
    fn from(refusal: ModelCheckRefusal) -> Self {
        Self::Refusal(refusal)
    }
}

impl From<ModelKeyExpansionError> for LiftStop {
    #[implements("FR-259-AC-7")]
    fn from(error: ModelKeyExpansionError) -> Self {
        match error {
            ModelKeyExpansionError::Expansion(stop) => Self::Expansion(stop),
            ModelKeyExpansionError::Key(ModelKeyError::Encoding(refusal)) => refusal.into(),
            ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => {
                Self::Expansion(ExpansionFailure::Stopped(stop))
            }
            ModelKeyExpansionError::Key(ModelKeyError::KernelFailure(stop)) => {
                Self::Expansion(super::liveness::non_stop_expansion(stop))
            }
            ModelKeyExpansionError::Key(_) => {
                fault("a-concretised-key-has-byte-admission-only").into()
            }
        }
    }
}

impl From<StateKeyError> for LiftStop {
    fn from(error: StateKeyError) -> Self {
        match error {
            StateKeyError::Encoding(refusal) => refusal.into(),
            StateKeyError::Stopped(stop) => Self::Expansion(ExpansionFailure::Stopped(stop)),
            StateKeyError::NotAStop(stop) => {
                Self::Expansion(super::liveness::non_stop_expansion(stop))
            }
        }
    }
}

/// What lifting a reduced path reads of a subject's symmetry (ADR-021
/// EI-6): the canonical form of a state, and the image of a state and of a
/// transition identity under a permutation.
pub(super) trait Permuter<State, Transition> {
    fn canonicalise(
        &self,
        state: &State,
        group: &SymmetryGroup,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<(State, Permutation), ModelKeyExpansionError>;

    fn permute(
        &self,
        state: &State,
        permutation: &Permutation,
        ctx: &EvalContext<'_>,
    ) -> Result<State, ExpansionFailure>;

    fn permute_transition(
        &self,
        transition: &Transition,
        permutation: &Permutation,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Transition, ModelKeyExpansionError>;

    /// The image of the FR-120 identity an undefined guard names.
    fn permute_model_transition(
        &self,
        transition: &ModelTransition,
        permutation: &Permutation,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelTransition, ModelKeyExpansionError>;
}

impl Permuter<ModelSimState, ModelTransition> for ModelSystem<'_> {
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn canonicalise(
        &self,
        state: &ModelSimState,
        group: &SymmetryGroup,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<(ModelSimState, Permutation), ModelKeyExpansionError> {
        ModelSystem::canonicalise_with_identity(
            self,
            state,
            group,
            identity,
            ctx.bounds(),
            ctx.builder(),
        )
    }

    fn permute(
        &self,
        state: &ModelSimState,
        permutation: &Permutation,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelSimState, ExpansionFailure> {
        ModelSystem::permute(self, state, permutation, ctx.bounds(), ctx.builder())
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn permute_transition(
        &self,
        transition: &ModelTransition,
        permutation: &Permutation,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelTransition, ModelKeyExpansionError> {
        ModelSystem::permute_transition_with_identity(
            self,
            transition,
            permutation,
            identity,
            ctx.bounds(),
            ctx.builder(),
        )
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn permute_model_transition(
        &self,
        transition: &ModelTransition,
        permutation: &Permutation,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelTransition, ModelKeyExpansionError> {
        ModelSystem::permute_transition_with_identity(
            self,
            transition,
            permutation,
            identity,
            ctx.bounds(),
            ctx.builder(),
        )
    }
}

/// A subject's symmetry, as [`Lift`] reads it.
pub(super) type PermuterOf<'s, S> =
    &'s dyn Permuter<<S as TransitionSystem>::State, <S as TransitionSystem>::TransitionId>;

/// A path being concretised: `σ`, the concrete state it has reached and the
/// concrete steps so far.
pub(super) struct Lift<'s, S: SubjectSystem> {
    system: &'s S,
    identity: IdentityLimits,
    /// The subject's symmetry; `Some` on a reduced path.
    permuter: Option<PermuterOf<'s, S>>,
    sigma: Permutation,
    concrete: S::State,
    key: fsl_eval::simulation::StateKey,
    steps: Vec<ModelStep<S::TransitionId>>,
    /// The concrete steps still allowed when a path needs lifting.
    budget: usize,
    charged_steps: usize,
}

impl<'s, S: SubjectSystem> Lift<'s, S> {
    /// FR-161 "Start": the path from `root`, a state of the graph reduced by
    /// `group`, with the index of the subject's initial state it starts
    /// from. At most `budget` concrete steps may follow. `permuter` is the
    /// subject's symmetry, which a non-trivial `group` needs.
    ///
    /// # Errors
    ///
    /// [`LiftStop`] when the canonicaliser stops, `group` is not trivial and
    /// the subject has no symmetry, or no initial state has `root`'s key.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn start(
        system: &'s S,
        permuter: Option<PermuterOf<'s, S>>,
        group: &SymmetryGroup,
        root: &S::State,
        budget: usize,
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(usize, Self), LiftStop> {
        let permuter = if group.is_trivial() {
            None
        } else {
            Some(permuter.ok_or_else(|| fault("a-reduced-path-has-a-symmetry"))?)
        };
        let wanted = system.encoded_state_key(root, identity, ctx)?;
        let mut initials = system.initial_iter();
        let mut index = 0_usize;
        while let Some(initial) = initials.next_with(ctx) {
            let at = index;
            index += 1;
            let initial = initial.map_err(|error| ModelCheckRefusal::Protocol(error.into()))?;
            let (canonical, permutation) = match permuter {
                Some(permuter) => permuter
                    .canonicalise(&initial, group, identity, ctx)
                    .map_err(LiftStop::from)?,
                None => (initial.clone(), Permutation::identity()),
            };
            if system.encoded_state_key(&canonical, identity, ctx)? != wanted {
                continue;
            }
            let key = system.encoded_state_key(&initial, identity, ctx)?;
            let index = at;
            return Ok((
                index,
                Self {
                    system,
                    identity,
                    permuter,
                    sigma: permutation.inverse(),
                    concrete: initial,
                    key,
                    steps: Vec::new(),
                    budget,
                    charged_steps: 0,
                },
            ));
        }
        Err(fault("a-root-is-an-initial-state").into())
    }

    /// FR-161 "Steps": the retained edge labelled `transition` to the
    /// canonical `target`, canonicalised by `permutation`; a successor that
    /// was never canonicalised passes the identity.
    ///
    /// # Errors
    ///
    /// [`LiftStop`] when an expansion stops, the budget is spent, or the
    /// concrete step is not a step of the subject.
    #[implements("FR-161-AC-5", "FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn edge(
        &mut self,
        transition: &S::TransitionId,
        target: &S::State,
        permutation: &Permutation,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), LiftStop> {
        let Some(permuter) = self.permuter else {
            if let Some((step, state)) = self
                .system
                .concrete_cycle_step_with_identity(
                    &self.concrete,
                    transition,
                    target,
                    self.identity,
                    ctx,
                )
                .map_err(LiftStop::from)?
            {
                if self.budget == 0 {
                    return Err(LiftStop::Transitions);
                }
                self.budget -= 1;
                self.charged_steps += 1;
                self.key = self.system.encoded_state_key(&state, self.identity, ctx)?;
                self.steps.push(ModelStep {
                    transition: self
                        .system
                        .reported_with_identity(step, &state, self.identity)
                        .map_err(LiftStop::from)?,
                    post_state: self.key.clone(),
                    delay: None,
                });
                self.concrete = state;
                return Ok(());
            }
            self.key = self.system.encoded_state_key(target, self.identity, ctx)?;
            self.concrete = target.clone();
            self.steps.push(ModelStep {
                transition: self
                    .system
                    .reported_with_identity(transition.clone(), target, self.identity)
                    .map_err(LiftStop::from)?,
                post_state: self.key.clone(),
                delay: None,
            });
            return Ok(());
        };
        if self.budget == 0 {
            return Err(LiftStop::Transitions);
        }
        self.budget -= 1;
        self.charged_steps += 1;
        let step = permuter
            .permute_transition(transition, &self.sigma, self.identity, ctx)
            .map_err(LiftStop::from)?;
        let sigma = self.sigma.compose(&permutation.inverse());
        let next = permuter
            .permute(target, &sigma, ctx)
            .map_err(LiftStop::Expansion)?;
        let key = self.system.encoded_state_key(&next, self.identity, ctx)?;
        // The canonical graph admitted this edge at its source state. The
        // subject symmetry maps its transition identity and target together,
        // so the lifted edge remains a subject step. Re-expanding the
        // concrete source here would charge candidate exploration work to
        // FR-161's permutation allowance.
        self.steps.push(ModelStep {
            transition: step,
            post_state: key.clone(),
            delay: None,
        });
        self.sigma = sigma;
        self.concrete = next;
        self.key = key;
        Ok(())
    }

    /// `σ`: the concrete state is `σ(canonical state)`.
    pub(super) fn sigma(&self) -> &Permutation {
        &self.sigma
    }

    /// Loop closure uses the cycle key; reported post-states use `key`.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn loop_key(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<fsl_eval::simulation::StateKey, LiftStop> {
        Ok(self
            .system
            .loop_state_key_with_identity(&self.concrete, self.identity, ctx)?)
    }

    /// The number of concrete steps so far.
    pub(super) fn len(&self) -> usize {
        self.steps.len()
    }

    /// The steps charged to the budget: every lifted step, none of a path
    /// that was already concrete.
    pub(super) fn charged(&self) -> usize {
        self.charged_steps
    }

    /// The concrete steps.
    pub(super) fn into_steps(self) -> Vec<ModelStep<S::TransitionId>> {
        self.steps
    }

    /// ADR-021 RV-7: an undefined evaluation's site at the path's end,
    /// concretised: the concrete state's state key and, for a guard, `σ` of
    /// the guard, which is checked against the concrete state's own
    /// expansion as each step is. Nothing changes under the trivial group.
    ///
    /// # Errors
    ///
    /// [`LiftStop`] when the expansion stops or the concrete guard is not a
    /// guard of the subject.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn site(
        &self,
        kind: &mut CounterexampleKind,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), LiftStop> {
        let CounterexampleKind::UndefinedEvaluation(evaluation) = kind else {
            return Ok(());
        };
        evaluation.site.state_key = self.key.clone();
        let Some(permuter) = self.permuter else {
            return Ok(());
        };
        if let Some(guard) = &evaluation.site.transition {
            let guard = permuter
                .permute_model_transition(guard, &self.sigma, self.identity, ctx)
                .map_err(LiftStop::from)?;
            let expansion = self
                .system
                .successors(&self.concrete, ctx)
                .map_err(LiftStop::Expansion)?;
            let found = expansion.findings.iter().any(|finding| {
                finding
                    .undefined_contract()
                    .is_some_and(|contract| contract.guard_of.as_ref() == Some(&guard))
            });
            if !found {
                return Err(fault("a-concretised-guard-is-a-subject-guard").into());
            }
            evaluation.site.transition = Some(guard);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::counter::CounterStarts as _;
    use filament_semantic_value::checking::CheckMode;
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_eval::simulation::SymmetryClass;
    use ix_trace_rs::trace;

    #[trace("FR-259-AC-6", "FR-259-AC-7")]
    #[test]
    fn trivial_lift_applies_the_selected_identity_allowance() {
        fsl_eval::simulation::test_route::with_ctx(|ctx| {
            let document = crate::counter::symmetric_document();
            let package = crate::counter::package_with_mode(
                &document,
                crate::counter::CONTRACT,
                CheckMode::Linked,
            );
            let mut documents = crate::shared_world::ModelDocuments::new(document);
            let initial = vec![documents.start("lift-identity", &[("a", 0)])];
            let subject = crate::counter::subject(&package, &documents, initial, &["a"]);
            let system = ModelSystem::new(subject.simulation, ctx).expect("counter admits");
            let root = system
                .initial_iter()
                .next_with(ctx)
                .expect("one root")
                .expect("root builds");
            let key = system
                .encoded_state_key(&root, IdentityLimits::default(), ctx)
                .expect("root key");
            let exact = u64::try_from(key.as_bytes().len()).expect("fixture length fits");
            let group = SymmetryGroup::default();
            let Ok((_, lift)) = Lift::start(
                &system,
                None,
                &group,
                &root,
                0,
                IdentityLimits { input_bytes: exact },
                ctx,
            ) else {
                panic!("trivial lift admits the exact completed root key");
            };
            let Ok(loop_key) = lift.loop_key(ctx) else {
                panic!("exact loop key admits");
            };
            assert_eq!(loop_key, key);
            for bound in [0, exact - 1] {
                let result = Lift::start(
                    &system,
                    None,
                    &group,
                    &root,
                    0,
                    IdentityLimits { input_bytes: bound },
                    ctx,
                );
                let Err(LiftStop::Refusal(ModelCheckRefusal::Encoding(EncodingRefusal::Limit(
                    limit,
                )))) = result
                else {
                    panic!("trivial lift must retain the selected byte refusal");
                };
                assert_eq!(limit.configured_bound(), bound);
                assert_eq!(limit.setting(), fsl_foundation::Setting::IdentityInputBytes);
                assert!(limit.actual() > u128::from(bound));
            }
        });
    }

    #[trace("FR-161-AC-5")]
    #[test]
    fn lift_charges_one_transition_per_edge() {
        fsl_eval::simulation::test_route::with_ctx(|ctx| {
            let document = crate::counter::symmetric_document();
            let package = crate::counter::package_with_mode(
                &document,
                crate::counter::CONTRACT,
                CheckMode::Linked,
            );
            let mut documents = crate::shared_world::ModelDocuments::new(document);
            let initial = vec![documents.start("lift-work", &[("a", 0), ("b", 0), ("c", 0)])];
            let subject = crate::counter::subject(&package, &documents, initial, &["a", "b", "c"]);
            let system =
                ModelSystem::new(subject.simulation, ctx).expect("the counter subject admits");
            let group = SymmetryGroup {
                classes: vec![SymmetryClass {
                    population: crate::counter::key("counters"),
                    keys: ["a", "b", "c"].map(str::to_owned).to_vec(),
                }],
            };
            let root = system
                .initial_iter()
                .next_with(ctx)
                .expect("one initial state")
                .expect("the initial state builds");
            let (mut canonical, _) = system
                .canonicalise(&root, &group, ctx.bounds(), ctx.builder())
                .expect("the initial state canonicalises");
            let (_, mut lift) = match Lift::start(
                &system,
                Some(&system),
                &group,
                &canonical,
                3,
                IdentityLimits::default(),
                ctx,
            ) {
                Ok(lift) => lift,
                Err(LiftStop::Expansion(_)) => panic!("the canonical root lifts"),
                Err(LiftStop::Transitions) => panic!("the lift has three transition units"),
                Err(LiftStop::Refusal(_)) => panic!("the canonical root is an initial state"),
            };

            let mut path = Vec::new();
            for _ in 0..3 {
                let (transition, target) = system
                    .successors(&canonical, ctx)
                    .expect("the counter expands")
                    .successors
                    .into_iter()
                    .next()
                    .expect("the counter has an enabled increment");
                let (next, permutation) = Permuter::canonicalise(
                    &system,
                    &target,
                    &group,
                    IdentityLimits::default(),
                    ctx,
                )
                .expect("the successor canonicalises");
                path.push((transition, next.clone(), permutation));
                canonical = next;
            }

            for (transition, target, permutation) in &path {
                match lift.edge(transition, target, permutation, ctx) {
                    Ok(()) => {}
                    Err(LiftStop::Expansion(_)) => panic!("the lift expands"),
                    Err(LiftStop::Transitions) => panic!("the lift has three transition units"),
                    Err(LiftStop::Refusal(refusal)) => {
                        panic!("the lift is well formed: {refusal:?}")
                    }
                }
            }
            assert_eq!(lift.charged(), 3);

            let (_, mut short_lift) = match Lift::start(
                &system,
                Some(&system),
                &group,
                &root,
                2,
                IdentityLimits::default(),
                ctx,
            ) {
                Ok(lift) => lift,
                Err(LiftStop::Expansion(_)) => panic!("the canonical root lifts again"),
                Err(LiftStop::Transitions) => panic!("the lift has two transition units"),
                Err(LiftStop::Refusal(_)) => panic!("the root is an initial state"),
            };
            let stopped =
                path.iter().find_map(|(transition, target, permutation)| {
                    match short_lift.edge(transition, target, permutation, ctx) {
                        Ok(()) => None,
                        Err(stop) => Some(matches!(stop, LiftStop::Transitions)),
                    }
                });
            assert_eq!(stopped, Some(true));
            assert_eq!(short_lift.charged(), 2);
        });
    }
}
