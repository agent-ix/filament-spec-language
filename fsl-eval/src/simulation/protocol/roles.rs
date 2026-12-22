// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-027 ST-13 to ST-15, AE-1 to AE-4, RR-1 to RR-4 (FSpec FR-428):
//! `activate`, `spawn` and `retire`, the steps `by` a replicated role, and
//! the retirement a lifetime folds into the step that ends it.
//!
//! A replicated role keeps, in each protocol instance, the status `live` or
//! `retired` of every object of its population it has spawned. A node owned
//! by the role is taken by each live instance in turn (RR-2): the node's
//! steps are enumerated once, and each is given to every live instance as its
//! actor. `workflow` lifetimes end with the instance that holds them (AE-3);
//! a `scope` lifetime ends in the step after which no running thread can
//! reach a node the role owns ([`Program::reaches_any`]); an `until(p)`
//! lifetime ends in a `retire` step.
//!
//! Under `activation on each`, the environment starts one protocol instance
//! per trigger record that satisfies the activation guard (ST-13), with the
//! smallest ordinal no live instance holds (AE-2). At `max_live_instances`
//! live instances the `activate` steps stay unexpanded and the state is
//! instance-limited (AE-4).

use crate::context::EvalContext;
use filament_exact::{ObjectReference, StorageBox, Value};
use ix_trace_rs::implements;

use super::compensation::Decided;
use super::identity::{Actor, ProtocolTransition, StepKind, ThreadPath, WaitCause};
use super::memory::MemoryModel;
use super::program::{CaptureInitializer, Cursor, Lifetime};
use super::settle::{SettleError, Settled};
use super::steps::Gathered;
use super::{
    undetermined, Bound, Instance, ProtocolRefusal, ProtocolState, ProtocolSystem,
    ProtocolThreadDisposition, RoleStatus, Status, Thread,
};
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::model::encode::value_enc;
use crate::simulation::model::{ClauseEvaluationVerdict, ModelFinding, ModelSimState};
use crate::simulation::subject::Cut;

/// The least unused original runtime ordinal, with admission before lookup.
///
/// # Errors
/// The original lookup admission failure or exhausted ordinal space.
#[implements("FR-1048-AC-5", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn free_instance_ordinal_using<E: From<ProtocolRefusal>>(
    mut occupied: impl FnMut(u64) -> Result<bool, E>,
) -> Result<u64, E> {
    for candidate in 0..=u64::MAX {
        if !occupied(candidate)? {
            return Ok(candidate);
        }
    }
    Err(ProtocolRefusal::fault("an-instance-ordinal-is-free").into())
}

/// The original AE-4 live-instance bound, including unrepresentable counts.
#[implements("FR-1048-AC-5", "FR-226-AC-11")]
pub(super) fn live_instance_bound_reached(live: usize, maximum: u64) -> bool {
    u64::try_from(live).map_or(true, |live| live >= maximum)
}

/// A protocol instance started, or the finding of a guard that stopped it.
pub(super) enum Started {
    /// The instance, its root thread settled from the start of `run`.
    Instance(Box<Instance>),
    /// A guard or `check` the evaluator does not decide.
    Undecided {
        /// The instance at its initial guard or check, if activation took it.
        instance: Box<Instance>,
        /// The evaluation finding to report at the reached state.
        finding: Box<ModelFinding>,
    },
}

/// Who takes the steps of a node (ADR-027 RR-2).
pub(super) enum Acting {
    /// A node no replicated role owns.
    Unowned,
    /// A node a replicated role owns: one step per live instance.
    By {
        role: String,
        actors: Vec<ObjectReference>,
    },
}

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    /// ADR-027 FO-3, ST-13: protocol instance `ordinal` with its captures
    /// evaluated in source order over `[over, activation binder, earlier
    /// captures]` at `model`, and its root thread settled from the start of
    /// `run`, started by `trigger` under `activation on each`.
    #[implements("FR-226-AC-13")]
    #[implements("FR-1048-AC-5")]
    #[implements("FR-941-AC-16")]
    pub(super) fn start(
        &self,
        ordinal: u64,
        trigger: Option<Bound>,
        model: &ModelSimState,
        over: &StorageBox<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Started, SettleError> {
        let root = ThreadPath::root(ordinal);
        let mut instance = Instance::new(over.clone(), trigger);
        for capture in &self.program.captures {
            let mut frame = vec![super::frame_value(Some(&instance.over), ctx)?];
            frame.extend(self.activation_value(&instance, ctx)?);
            frame.extend(Self::protocol_values(&instance, ctx)?);
            let owner = format!("{}::{}", self.protocol_name, capture.name);
            let decided = match &capture.initializer {
                CaptureInitializer::Source(body) => {
                    self.decide_body(&owner, body, frame, model, ctx)?
                }
                CaptureInitializer::Package(slot) => {
                    let package = self.package_program.as_ref().ok_or_else(super::broken)?;
                    let observation = self.package_observation(model, ctx)?;
                    // Bind by admitted identity; later captures have no value yet.
                    frame.resize_with(self.program.slots.len(), || None);
                    let binders = self.package_binder_values(frame, &observation, slot, ctx)?;
                    let supply = package
                        .supply_for_slot(slot, binders, Some(&observation), ctx)
                        .map_err(super::program_stop)?;
                    let result = self
                        .evaluator
                        .evaluate_package_protocol_slot(slot, &supply, &mut *ctx)
                        .map_err(|_| super::broken())?;
                    let crate::value::ProtocolSlotEvaluation::Evaluated(evaluation) = result else {
                        return Err(super::broken().into());
                    };
                    self.model.check_replay_evaluation(&evaluation.outcome)?;
                    match evaluation.outcome {
                        filament_eval::FamilyOutcome::Evaluated(
                            filament_exact::Outcome::Completed(value),
                        ) => Decided::Value(value),
                        outcome => match crate::simulation::model::verdict(
                            outcome,
                            evaluation.location.as_ref(),
                        ) {
                            ClauseEvaluationVerdict::Undecided(outcome) => {
                                if let Some(stop) = outcome.allocation_stop() {
                                    return Err(stop.into());
                                }
                                Decided::Undecided(Box::new(undetermined(&owner, outcome)))
                            }
                            ClauseEvaluationVerdict::True | ClauseEvaluationVerdict::False => {
                                return Err(super::broken().into())
                            }
                        },
                    }
                }
            };
            match decided {
                Decided::Value(value) => {
                    let enc = value_enc(&value, self.model.typing());
                    instance.captures.push(Bound::retained(value, enc, ctx)?);
                }
                Decided::Undecided(finding) => {
                    return Ok(Started::Undecided {
                        instance: Box::new(instance),
                        finding,
                    });
                }
            }
        }
        let rest = match self.settle(
            &mut instance,
            &root,
            Cursor::Enter(self.program.root),
            model,
            ctx,
        )? {
            Settled::Rest(rest) => rest,
            Settled::Undecided(finding) => {
                return Ok(Started::Undecided {
                    instance: Box::new(instance),
                    finding,
                });
            }
        };
        instance.threads.insert(
            root,
            Thread {
                rest,
                disposition: ProtocolThreadDisposition::Running,
                owner: None,
                pending_access: None,
            },
        );
        Ok(Started::Instance(Box::new(instance)))
    }

    /// Who takes the steps of a node owned by the replicated role `owner`.
    fn acting(&self, instance: &Instance, owner: Option<usize>) -> Result<Acting, ProtocolRefusal> {
        let Some(index) = owner else {
            return Ok(Acting::Unowned);
        };
        let role = self
            .program
            .replicated
            .get(index)
            .ok_or_else(|| ProtocolRefusal::fault("an-owner-is-a-replicated-role"))?;
        let actors = instance.live_of(index).cloned().collect();
        Ok(Acting::By {
            role: role.name.clone(),
            actors,
        })
    }

    /// The steps `step` gathers for a node owned by the replicated role
    /// `owner`, each given to every live instance of the role as its actor
    /// (ADR-027 RR-2). With `only`, only steps of those kinds are the
    /// role's; the others are kept as they are.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn by_owner_with_identity(
        &self,
        instance: &Instance,
        owner: Option<usize>,
        only: Option<&[StepKind]>,
        gathered: &mut Gathered<M>,
        step: impl FnOnce(
            &mut Gathered<M>,
        ) -> Result<(), crate::simulation::model::ModelKeyExpansionError>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        self.by_owner_typed(instance, owner, only, gathered, step)
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-731-AC-3")]
    pub(super) fn by_owner_typed<E: From<ExpansionFailure> + From<ProtocolRefusal>>(
        &self,
        instance: &Instance,
        owner: Option<usize>,
        only: Option<&[StepKind]>,
        gathered: &mut Gathered<M>,
        step: impl FnOnce(&mut Gathered<M>) -> Result<(), E>,
    ) -> Result<(), E> {
        let acting = self.acting(instance, owner)?;
        let from = gathered.successors.len();
        if matches!(&acting, Acting::By { actors, .. } if actors.is_empty()) && only.is_none() {
            return Ok(());
        }
        step(gathered)?;
        let Acting::By { role, actors } = acting else {
            return Ok(());
        };
        let fresh: Vec<_> = gathered.successors.drain(from..).collect();
        // Diagnostic replay expands just this node, with every candidate
        // replicated below in order for each of its possible actors.
        if let Some(rejected) = &mut gathered.rejected {
            debug_assert!(only.is_none() && from == 0);
            for (start, _) in rejected {
                *start *= actors.len();
            }
        }
        for (transition, next) in fresh {
            if only.is_some_and(|kinds| !kinds.contains(&transition.kind())) {
                gathered.successors.push((transition, next));
                continue;
            }
            for object in &actors {
                gathered.successors.push((
                    transition.clone().acting(Actor {
                        role: role.clone(),
                        object: object.clone(),
                    }),
                    next.clone(),
                ));
            }
        }
        Ok(())
    }

    /// Whether a `spawn` of the replicated role `index` is enabled in
    /// `instance` (ST-14): fewer than the role's `max` instances are live,
    /// and some object of its population has not been spawned.
    #[implements("FR-1048-AC-5", "FR-226-AC-11")]
    pub(super) fn spawn_possible(&self, instance: &Instance, index: usize) -> bool {
        let Some(role) = self.program.replicated.get(index) else {
            return false;
        };
        let known = instance.lifecycle.roles.get(&index);
        instance.lifecycle.below_role_max(index, role.max)
            && self
                .universes
                .get(index)
                .into_iter()
                .flatten()
                .any(|object| known.is_none_or(|known| !known.contains_key(object)))
    }

    /// ADR-027 PD-4: `NoRoleInstance` for a node owned by the replicated
    /// role `owner` when the role has no live instance in `instance` and no
    /// `spawn` is enabled.
    pub(super) fn no_role_instance(
        &self,
        instance: &Instance,
        owner: Option<usize>,
    ) -> Option<WaitCause> {
        let index = owner?;
        let role = self.program.replicated.get(index)?;
        let live = instance.live_of(index).next().is_some();
        (!live && !self.spawn_possible(instance, index)).then(|| WaitCause::NoRoleInstance {
            role: role.name.clone(),
        })
    }

    /// ST-14 and ST-15: every `spawn` and `retire` step of the protocol
    /// instance `ordinal`. An `until(p)` predicate that evaluates undecided
    /// pushes its finding and enables no `retire`.
    #[implements("FR-1048-AC-5", "FR-208-AC-1", "FR-208-AC-6", "FR-940-AC-6")]
    pub(super) fn role_steps(
        &self,
        state: &ProtocolState<M>,
        ordinal: u64,
        instance: &Instance,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        for (index, role) in self.program.replicated.iter().enumerate() {
            let known = instance.lifecycle.roles.get(&index);
            if self.spawn_possible(instance, index) {
                for object in self.universes.get(index).into_iter().flatten() {
                    if known.is_some_and(|known| known.contains_key(object)) {
                        continue;
                    }
                    let mut next = state.clone();
                    Self::instance_mut(&mut next, ordinal)?
                        .lifecycle
                        .roles
                        .entry(index)
                        .or_default()
                        .insert(object.clone(), RoleStatus::Live);
                    self.normalize(&mut next, ordinal)?;
                    gathered.successors.push((
                        ProtocolTransition::role(
                            StepKind::Spawn,
                            ordinal,
                            role.name.clone(),
                            object.clone(),
                        ),
                        next,
                    ));
                }
            }
            let Lifetime::Until(predicate) = &role.lifetime else {
                continue;
            };
            for (object, status) in known.into_iter().flatten() {
                if *status != RoleStatus::Live {
                    continue;
                }
                let mut frame = vec![super::frame_value(Some(&instance.over), ctx)?];
                frame.extend(self.activation_value(instance, ctx)?);
                frame.extend(Self::protocol_values(instance, ctx)?);
                frame.push(Some(Value::Reference(object.clone())));
                let evaluation = self.evaluate_expression(predicate, frame, &state.model, ctx)?;
                match crate::simulation::model::verdict(
                    evaluation.outcome,
                    evaluation.location.as_ref(),
                ) {
                    ClauseEvaluationVerdict::True => {}
                    ClauseEvaluationVerdict::False => continue,
                    ClauseEvaluationVerdict::Undecided(outcome) => {
                        gathered.findings.push(undetermined(&role.name, outcome));
                        continue;
                    }
                }
                let mut next = state.clone();
                Self::instance_mut(&mut next, ordinal)?
                    .lifecycle
                    .roles
                    .entry(index)
                    .or_default()
                    .insert(object.clone(), RoleStatus::Retired);
                self.normalize(&mut next, ordinal)?;
                gathered.successors.push((
                    ProtocolTransition::role(
                        StepKind::Retire,
                        ordinal,
                        role.name.clone(),
                        object.clone(),
                    ),
                    next,
                ));
            }
        }
        Ok(())
    }

    /// ADR-027 RR-4: each `scope` role retires its live instances once no
    /// live thread of `instance` can reach a node the role owns. A
    /// compensation attempt of a template the role owns is such a node: a
    /// thread that can still reach the template's `effect` can register it,
    /// and a registration that has not closed has a compensation thread,
    /// running or yet to be activated, that reaches the attempt.
    #[implements("FR-1048-AC-5")]
    pub(super) fn retire_scoped(&self, instance: &mut Instance) {
        for (index, role) in self.program.replicated.iter().enumerate() {
            if !matches!(role.lifetime, Lifetime::Scope) {
                continue;
            }
            let owned: Vec<_> = self
                .program
                .templates
                .iter()
                .filter(|template| template.role == Some(index))
                .collect();
            let reachable = instance.threads.values().any(|thread| {
                thread.disposition == ProtocolThreadDisposition::Running
                    && (self.program.reaches_any(thread.rest, &role.owns)
                        || owned.iter().any(|template| {
                            self.program.reaches_any(thread.rest, &[template.effect])
                        }))
            }) || instance.lifecycle.registrations.iter().any(
                |(key, registration)| {
                    matches!(registration.status, Status::Registered | Status::Activated)
                        && self
                            .program
                            .template(key.template)
                            .is_ok_and(|template| template.role == Some(index))
                },
            );
            if reachable {
                continue;
            }
            instance.lifecycle.retire_role(index);
        }
    }

    /// ADR-027 AE-2: the smallest ordinal no live instance of `state` holds,
    /// the ordinal an `activate` step starts its instance with.
    #[implements("FR-1048-AC-5", "FR-226-AC-11")]
    pub(super) fn free_instance_ordinal(state: &ProtocolState<M>) -> Result<u64, ProtocolRefusal> {
        free_instance_ordinal_using(|candidate| Ok(state.instances.contains_key(&candidate)))
    }

    /// Evaluate the actual source guard or admitted package guard slot with
    /// its original trigger and over binders and the model's evaluation context.
    #[implements("FR-1048-AC-5")]
    fn evaluate_activation_guard(
        &self,
        guard: &super::program::ActivationGuard<'_>,
        record: &Value,
        state: &ProtocolState<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<filament_eval::Evaluation, ExpansionFailure> {
        match guard {
            super::program::ActivationGuard::Source(body) => {
                let observation = self.model.observation_of(&state.model, ctx)?;
                let record = record.checked_copy(ctx.bounds(), ctx.builder())?;
                let over = state.over.checked_copy(ctx.bounds(), ctx.builder())?;
                self.evaluator
                    .evaluate_protocol_slot(
                        body,
                        vec![Some(record), Some(over)],
                        &observation.environment,
                        &mut *ctx,
                    )
                    .map_err(|_| super::broken())
            }
            super::program::ActivationGuard::Package(slot) => {
                let package = self.package_program.as_ref().ok_or_else(super::broken)?;
                let observation = self.package_observation(&state.model, ctx)?;
                let mut frame: Vec<Option<Value>> = std::iter::repeat_with(|| None)
                    .take(self.program.slots.len())
                    .collect();
                let over = frame.get_mut(0).ok_or_else(super::broken)?;
                *over = Some(state.over.checked_copy(ctx.bounds(), ctx.builder())?);
                let trigger = self
                    .program
                    .activation_slot
                    .and_then(|index| frame.get_mut(index))
                    .ok_or_else(super::broken)?;
                *trigger = Some(record.checked_copy(ctx.bounds(), ctx.builder())?);
                let binders = self.package_binder_values(frame, &observation, slot, ctx)?;
                let supply = package
                    .supply_for_slot(slot, binders, Some(&observation), ctx)
                    .map_err(super::program_stop)?;
                match self
                    .evaluator
                    .evaluate_package_protocol_slot(slot, &supply, &mut *ctx)
                    .map_err(|_| super::broken())?
                {
                    crate::value::ProtocolSlotEvaluation::Evaluated(evaluation) => Ok(evaluation),
                    crate::value::ProtocolSlotEvaluation::Unavailable { .. } => {
                        Err(super::broken())
                    }
                }
            }
        }
    }

    /// ST-13: the `activate` steps of `state`, one per record of the trigger
    /// type that satisfies the activation guard, starting an instance with
    /// the smallest ordinal no live instance holds (AE-2). At the instance
    /// bound none is expanded (AE-4). Whether the state is instance-limited:
    /// at the bound, with some `activate` enabled.
    #[implements("FR-1048-AC-5")]
    #[implements("FR-941-AC-16")]
    pub(super) fn activate_steps(
        &self,
        state: &ProtocolState<M>,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let Some(activation) = &self.program.activation else {
            return Ok(false);
        };
        let at_bound = live_instance_bound_reached(state.instances.len(), self.max_live_instances);
        let ordinal = Self::free_instance_ordinal(state)?;
        let records = self
            .model
            .values_of(
                &activation.record_type,
                &state.model,
                &mut gathered.budget,
                ctx,
            )?
            .ok_or_else(|| ProtocolRefusal::fault("an-activation-type-is-bounded"))?;
        let mut enabled = false;
        for record in records {
            if let Some(guard) = &activation.guard {
                let evaluation = self.evaluate_activation_guard(guard, &record, state, ctx)?;
                self.model.check_replay_evaluation(&evaluation.outcome)?;
                match crate::simulation::model::verdict(
                    evaluation.outcome,
                    evaluation.location.as_ref(),
                ) {
                    ClauseEvaluationVerdict::True => {}
                    ClauseEvaluationVerdict::False => continue,
                    ClauseEvaluationVerdict::Undecided(outcome) => {
                        gathered
                            .findings
                            .push(undetermined(&self.protocol_name, outcome));
                        continue;
                    }
                }
            }
            enabled = true;
            if at_bound {
                continue;
            }
            let enc = value_enc(&record, self.model.typing());
            let trigger = Bound::retained(record, enc.clone(), ctx)?;
            match self.start(ordinal, Some(trigger), &state.model, &state.over, ctx)? {
                Started::Instance(started) => {
                    let mut next = state.clone();
                    next.instances.insert(ordinal, *started);
                    self.normalize(&mut next, ordinal)?;
                    gathered
                        .successors
                        .push((ProtocolTransition::activate_instance(enc, ordinal), next));
                }
                Started::Undecided { instance, finding } => {
                    let mut next = state.clone();
                    next.instances.insert(ordinal, *instance);
                    next.initial_findings.push(*finding);
                    gathered
                        .successors
                        .push((ProtocolTransition::activate_instance(enc, ordinal), next));
                }
            }
        }
        Ok(enabled && at_bound)
    }

    /// ADR-027 AE-4: whether `state` is instance-limited, with
    /// `max_live_instances` live instances and an `activate` step enabled.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when the guard's evaluation stops.
    pub fn instance_limited(
        &self,
        state: &ProtocolState<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let mut scratch = Gathered {
            rejected: None,
            identity: self.identity_limits(),
            budget: self.model.budget(),
            successors: Vec::new(),
            findings: Vec::new(),
            cut: Cut::default(),
        };
        self.activate_steps(state, &mut scratch, ctx)
    }
}
