// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-027 CP-1 to CP-5, ST-11, ST-12 and ST-16 to ST-18 (FSpec FR-427):
//! compensation registrations, their activation and compensation threads.
//!
//! Registration, activation and a commit's closure are folded into the step
//! that causes them (FO-1): the step of a template's forward `effect`
//! registers it; a later step that binds a record of a template's trigger
//! type activates each `registered` registration whose activation guard
//! holds over that record, creating its compensation thread; and a step of
//! a template's commit node closes its `registered` registrations and stops
//! later registrations and attempts. A compensation thread takes `cattempt`
//! (one FR-120 application of its template's operation, every clause of
//! the operation selected), `cfail` or `ctimeout` up to its attempt count, and
//! ends with `cend` at its retry point, which records the recovery
//! predicate's value as the registration's status. If that predicate reads
//! its recovery binder, `cend` branches over the recovery type's finite
//! records as environment reports (FSpec FR-730).
//!
//! A registration holds its ordinal while it is `registered` or
//! `activated` (CP-1's "live"); a closed or ended one stays in the key until
//! its instance finishes, or until a new registration of the same template
//! and thread takes its ordinal.

use crate::context::EvalContext;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::CheckedBody;
use filament_eval::FamilyOutcome;
use filament_exact::{Outcome, Stop, StorageBox, Value};
use ix_trace_rs::implements;

use super::identity::{ProtocolTransition, StepKind, ThreadPath, WaitCause};
use super::memory::{Access, GatedStep, MemoryModel, Written};
use super::program::{Expression, Rest, Template};
use super::steps::Gathered;
use super::{
    undetermined, Bound, Compensating, Instance, ProtocolRefusal, ProtocolState, ProtocolSystem,
    ProtocolThreadDisposition, Registered, Registration, Status, Thread,
};
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::model::encode::{reference_enc, value_enc};
use crate::simulation::model::{
    verdict, ClauseEvaluationVerdict, FirstApplication, ModelFinding, ModelSimState, OperationRef,
};

/// ST-16 and ST-17 share one dispatch in execution and fixed-O histories.
pub(super) const ENVIRONMENT_OUTCOMES: [(StepKind, &str); 2] = [
    (StepKind::CFail, "failed"),
    (StepKind::CTimeout, "timed-out"),
];

/// The record-dependent phases of the original FO-1 fold, AFTER commit
/// closure. Both ordinary execution and fixed-O histories consume this same
/// authored template order and native trigger-type comparison.
#[derive(Clone, Copy)]
pub(super) enum RecordFold<'template, 'body> {
    Activate(usize, &'template Template<'body>),
    Register(usize, &'template Template<'body>),
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn record_folds<'template, 'body, E>(
    templates: &'template [Template<'body>],
    node: ProtocolNodeId,
    record_type: Option<&filament_exact::ValueType>,
    mut same_type: impl FnMut(&filament_exact::ValueType, &filament_exact::ValueType) -> Result<bool, E>,
    mut visit: impl FnMut(RecordFold<'template, 'body>) -> Result<bool, E>,
) -> Result<bool, E> {
    if let Some(record_type) = record_type {
        for (index, template) in templates.iter().enumerate() {
            if same_type(&template.trigger, record_type)?
                && !visit(RecordFold::Activate(index, template))?
            {
                return Ok(false);
            }
        }
    }
    for (index, template) in templates.iter().enumerate() {
        if template.effect == node && !visit(RecordFold::Register(index, template))? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The original PS-2 least-free compensation path allocator. The owner
/// supplies the actual path construction and native runtime occupancy query;
/// diagnostic execution can admit each of those operations before it runs.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn free_compensation_using<E: From<ProtocolRefusal>>(
    mut candidate: impl FnMut(u64) -> Result<(ThreadPath, bool), E>,
) -> Result<ThreadPath, E> {
    for ordinal in 0u64.. {
        let (path, occupied) = candidate(ordinal)?;
        if !occupied {
            return Ok(path);
        }
    }
    Err(ProtocolRefusal::fault("a-compensation-ordinal-is-free").into())
}

/// The instance, compensation thread and registration an attempt step is
/// enumerated for.
#[derive(Clone, Copy)]
struct AttemptOf<'a> {
    instance: &'a Instance,
    compensating: &'a Compensating,
    registration: &'a Registration,
}

/// A template expression's value, or the finding of an undecided one.
pub(super) enum Decided {
    Value(Value),
    Undecided(Box<ModelFinding>),
}

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    /// The values of `instance`'s protocol captures, which the template
    /// stages bind ahead of the template's own captures (FR-381), copied
    /// under `ctx`.
    ///
    /// # Errors
    /// The stop of copying a value under `ctx`.
    pub(super) fn protocol_values(
        instance: &Instance,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<Option<Value>>, Stop> {
        instance
            .captures
            .iter()
            .map(|bound| super::frame_value(bound.value.as_ref(), ctx))
            .collect()
    }

    /// The activation binder's value in `instance`, when the protocol
    /// activates `on each`, copied under `ctx`.
    ///
    /// # Errors
    /// The stop of copying the value under `ctx`.
    pub(super) fn activation_value(
        &self,
        instance: &Instance,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Option<Value>>, Stop> {
        if self.program.activation_slot.is_none() {
            return Ok(None);
        }
        let value = instance
            .trigger
            .as_ref()
            .and_then(|bound| bound.value.as_ref());
        super::frame_value(value, ctx).map(Some)
    }

    /// The capture values of `registration`'s first `count` captures,
    /// copied under `ctx`.
    fn captured(
        registration: &Registration,
        count: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<Option<Value>>, Stop> {
        registration
            .captures
            .iter()
            .take(count)
            .map(|bound| super::frame_value(bound.value.as_ref(), ctx))
            .collect()
    }

    /// One template expression's value over `frame`, at the model state of
    /// `next`; template expressions read no model state (FR-381).
    #[implements("FR-1048-AC-3")]
    fn decide_template(
        &self,
        template: &Template<'_>,
        body: &Expression<'_>,
        frame: Vec<Option<Value>>,
        next: &ProtocolState<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Decided, ExpansionFailure> {
        self.decide_expression(&template.name, body, frame, &next.model, ctx)
    }

    /// The value of `body` over `frame` at the model state `model`, or the
    /// finding, named `owner`, of an undecided evaluation.
    #[implements("FR-226-AC-13")]
    #[implements("FR-1048-AC-3", "FR-1048-AC-5")]
    pub(super) fn decide_body(
        &self,
        owner: &str,
        body: &CheckedBody,
        frame: Vec<Option<Value>>,
        model: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Decided, ExpansionFailure> {
        self.decide_expression(owner, &Expression::Source(body), frame, model, ctx)
    }

    #[implements("FR-1048-AC-3")]
    fn decide_expression(
        &self,
        owner: &str,
        body: &Expression<'_>,
        frame: Vec<Option<Value>>,
        model: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Decided, ExpansionFailure> {
        let evaluation = self.evaluate_expression(body, frame, model, ctx)?;
        let outcome = match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => {
                return Ok(Decided::Value(value))
            }
            outcome => outcome,
        };
        match verdict(outcome, evaluation.location.as_ref()) {
            ClauseEvaluationVerdict::Undecided(outcome) => {
                if let Some(stop) = outcome.allocation_stop() {
                    return Err(stop);
                }
                Ok(Decided::Undecided(Box::new(undetermined(owner, outcome))))
            }
            ClauseEvaluationVerdict::True | ClauseEvaluationVerdict::False => Err(super::broken()),
        }
    }

    /// A Boolean template expression's value: `None`, with the finding
    /// pushed, when it is undecided.
    #[implements("FR-1048-AC-3")]
    fn holds(
        &self,
        template: &Template<'_>,
        body: &Expression<'_>,
        frame: Vec<Option<Value>>,
        next: &ProtocolState<M>,
        findings: &mut Vec<ModelFinding>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<bool>, ExpansionFailure> {
        match self.decide_template(template, body, frame, next, ctx)? {
            Decided::Value(Value::Boolean(value)) => Ok(Some(value)),
            Decided::Value(_) => Err(super::broken()),
            Decided::Undecided(finding) => {
                findings.push(*finding);
                Ok(None)
            }
        }
    }

    /// FO-1's folded compensation effects of the step of the thread `path`
    /// at `node` of instance `ordinal`, applied to its post-state `next`
    /// after the step bound its binder, in this order: a commit node's
    /// closure (CP-4), so that a commit's own record activates nothing it
    /// closes; the activations its record causes (CP-2); and the
    /// registrations a forward effect makes (CP-1), which a step's own
    /// record does not activate, activation being by a later step. `false`,
    /// with the finding pushed, when an activation guard or a capture is
    /// undecided: the step is not taken.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn fold(
        &self,
        next: &mut ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
        findings: &mut Vec<ModelFinding>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        if self.program.templates.is_empty() {
            return Ok(true);
        }
        Self::instance_mut(next, ordinal)?
            .lifecycle
            .close_at(node, &self.program.templates);
        let record = Self::instance(next, ordinal)?
            .entry(node, path)
            .and_then(|bound| bound.value.clone());
        record_folds(
            &self.program.templates,
            node,
            record.as_ref().and_then(|_| self.program.binder_type(node)),
            |left, right| Ok(left == right),
            |step| match step {
                RecordFold::Activate(index, template) => {
                    let record = record.as_ref().ok_or_else(|| {
                        ProtocolRefusal::fault("an-activation-step-binds-its-record")
                    })?;
                    self.activate(next, ordinal, (index, template), record, findings, ctx)
                }
                RecordFold::Register(index, template) => {
                    if Self::closed(Self::instance(next, ordinal)?, template) {
                        return Ok(true);
                    }
                    let forward = record
                        .as_ref()
                        .ok_or_else(|| ProtocolRefusal::fault("an-effect-binds-its-record"))?;
                    self.register(next, (ordinal, path), index, forward, findings, ctx)
                }
            },
        )
    }

    /// CP-1: register `template` for the effect of the thread `path`, with
    /// the smallest ordinal no live registration of the template and thread
    /// holds, its registration captures evaluated over the forward record.
    fn register(
        &self,
        next: &mut ProtocolState<M>,
        (ordinal, path): (u64, &ThreadPath),
        index: usize,
        forward: &StorageBox<Value>,
        findings: &mut Vec<ModelFinding>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let template = self.program.template(index)?;
        // `[forward, over, activation binder, protocol captures, ...]`.
        let leading: Vec<Option<Value>> = {
            let instance = Self::instance(next, ordinal)?;
            let mut leading = vec![
                super::frame_value(Some(forward), ctx)?,
                super::frame_value(Some(&instance.over), ctx)?,
            ];
            leading.extend(self.activation_value(instance, ctx)?);
            leading.extend(Self::protocol_values(instance, ctx)?);
            leading
        };
        let mut captures: Vec<Bound> = Vec::with_capacity(template.registration.len());
        for (_, initializer) in &template.registration {
            let mut frame = super::copy_frame(&leading, ctx)?;
            for bound in &captures {
                frame.push(super::frame_value(bound.value.as_ref(), ctx)?);
            }
            match self.decide_template(template, initializer, frame, next, ctx)? {
                Decided::Value(value) => {
                    let enc = value_enc(&value, self.model.typing());
                    captures.push(Bound::retained(value, enc, ctx)?);
                }
                Decided::Undecided(finding) => {
                    findings.push(*finding);
                    return Ok(false);
                }
            }
        }
        let instance = Self::instance_mut(next, ordinal)?;
        let free = instance
            .lifecycle
            .free_registration_ordinal_with(index, path, |_| Ok::<_, core::convert::Infallible>(()))
            .unwrap_or_else(|never| match never {})
            .ok_or_else(|| ProtocolRefusal::fault("a-registration-ordinal-is-free"))?;
        instance.lifecycle.registrations.insert(
            Registered {
                template: index,
                thread: path.clone(),
                ordinal: free,
            },
            Registration {
                status: Status::Registered,
                captures,
                attempts: Vec::new(),
            },
        );
        Ok(true)
    }

    /// CP-2: activate every `registered` registration of `template` whose
    /// activation guard holds over `trigger` and its registration captures,
    /// in ascending key order: its activation captures are evaluated, it
    /// becomes `activated`, and its compensation thread is created at its
    /// compensation attempt with the smallest ordinal no live compensation
    /// thread of the template holds (PS-2).
    #[implements("FR-1048-AC-3")]
    fn activate(
        &self,
        next: &mut ProtocolState<M>,
        ordinal: u64,
        (index, template): (usize, &Template<'_>),
        trigger: &Value,
        findings: &mut Vec<ModelFinding>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let waiting: Vec<(Registered, Registration)> = Self::instance(next, ordinal)?
            .lifecycle
            .registrations
            .iter()
            .filter(|(key, registration)| {
                key.template == index && registration.status == Status::Registered
            })
            .map(|(key, registration)| (key.clone(), registration.clone()))
            .collect();
        let count = template.registration.len();
        let (protocol, instance_over) = {
            let instance = Self::instance(next, ordinal)?;
            (Self::protocol_values(instance, ctx)?, instance.over.clone())
        };
        for (key, mut registration) in waiting {
            // `[trigger, protocol captures, registration captures, over]`.
            let mut frame = vec![Some(trigger.checked_copy(ctx.bounds(), ctx.builder())?)];
            frame.extend(super::copy_frame(&protocol, ctx)?);
            frame.extend(Self::captured(&registration, count, ctx)?);
            frame.push(super::frame_value(Some(&instance_over), ctx)?);
            match self.holds(template, &template.guard, frame, next, findings, ctx)? {
                None => return Ok(false),
                Some(false) => continue,
                Some(true) => {}
            }
            for (_, initializer) in &template.activation {
                // `[trigger, over, protocol captures, registration captures,
                // earlier activation captures]`.
                let mut frame = vec![
                    Some(trigger.checked_copy(ctx.bounds(), ctx.builder())?),
                    super::frame_value(Some(&instance_over), ctx)?,
                ];
                frame.extend(super::copy_frame(&protocol, ctx)?);
                frame.extend(Self::captured(&registration, usize::MAX, ctx)?);
                match self.decide_template(template, initializer, frame, next, ctx)? {
                    Decided::Value(value) => {
                        let enc = value_enc(&value, self.model.typing());
                        registration
                            .captures
                            .push(Bound::retained(value, enc, ctx)?);
                    }
                    Decided::Undecided(finding) => {
                        findings.push(*finding);
                        return Ok(false);
                    }
                }
            }
            registration.status = Status::Activated;
            let instance = Self::instance_mut(next, ordinal)?;
            let thread = Self::free_compensation(instance, ordinal, &template.name)?;
            instance
                .lifecycle
                .registrations
                .insert(key.clone(), registration);
            instance.threads.insert(
                thread.clone(),
                Thread {
                    rest: Rest::Compensate(index),
                    disposition: ProtocolThreadDisposition::Running,
                    owner: None,
                    pending_access: None,
                },
            );
            instance.lifecycle.compensating.insert(
                thread,
                Compensating {
                    registration: key,
                    count: 0,
                    attempt: None,
                },
            );
        }
        Ok(true)
    }

    /// The path of the compensation thread of the template `name` that an
    /// activation creates in `instance` (PS-2): the smallest ordinal no live
    /// compensation thread of the template holds.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn free_compensation(
        instance: &Instance,
        ordinal: u64,
        name: &str,
    ) -> Result<ThreadPath, ProtocolRefusal> {
        free_compensation_using(|candidate| {
            let path = ThreadPath::compensation(ordinal, name, candidate);
            let occupied = instance.threads.contains_key(&path);
            Ok::<_, ProtocolRefusal>((path, occupied))
        })
    }

    /// The template operation's application, as FR-120's application
    /// function takes it: the declaring type is the receiver type.
    #[implements("FR-893-AC-6")]
    pub(super) fn compensation_operation<'t>(template: &'t Template<'_>) -> OperationRef<'t> {
        OperationRef {
            declaring: template.declaring.clone(),
            name: &template.operation,
            receiver: template.declaring.clone(),
        }
    }

    /// Whether a step of `template`'s commit node has occurred in
    /// `instance` (CP-4).
    fn closed(instance: &Instance, template: &Template<'_>) -> bool {
        instance.lifecycle.template_closed(template)
    }

    /// ST-11, ST-12 and ST-16 to ST-18: the steps of the compensation thread `path` of
    /// instance `ordinal` resting at `rest`.
    #[implements("FR-893-AC-6")]
    pub(super) fn compensation(
        &self,
        state: &ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        rest: Rest,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let (index, retry) = match rest {
            Rest::Compensate(index) => (index, false),
            Rest::Retry(index) => (index, true),
            Rest::Node(_)
            | Rest::Await(_)
            | Rest::Check(_)
            | Rest::Fork(_)
            | Rest::Join(_)
            | Rest::Finish
            | Rest::End => {
                return Err(
                    ProtocolRefusal::fault("a-compensation-thread-rests-at-its-template").into(),
                );
            }
        };
        let template = self.program.template(index)?;
        let instance = Self::instance(state, ordinal)?;
        let compensating =
            instance.lifecycle.compensating.get(path).ok_or_else(|| {
                ProtocolRefusal::fault("a-compensation-thread-has-its-registration")
            })?;
        let registration = instance
            .lifecycle
            .registrations
            .get(&compensating.registration)
            .ok_or_else(|| ProtocolRefusal::fault("a-compensation-thread-has-its-registration"))?;
        let key = self.registration_key(&compensating.registration)?;
        let mut expired = state.clone();
        let target = Self::instance_mut(&mut expired, ordinal)?;
        target.threads.remove(path);
        target.lifecycle.end_compensation(path, Status::TimedOut);
        self.normalize(&mut expired, ordinal)?;
        gathered.successors.push((
            ProtocolTransition::c_expire(path.clone(), key.clone()),
            expired,
        ));
        if retry {
            self.cend(
                state,
                ordinal,
                path,
                (template, registration),
                gathered,
                ctx,
            )?;
        }
        if compensating.count >= template.attempts || Self::closed(instance, template) {
            return Ok(());
        }
        let records = self.attempt_records(
            state,
            AttemptOf {
                instance,
                compensating,
                registration,
            },
            template,
            retry,
            gathered,
            ctx,
        )?;
        if !self.gate(state, path, GatedStep::Attempt) {
            return Ok(());
        }
        let operation = Self::compensation_operation(template);
        let observed = self.memory.observe(&state.memory, path, &state.model);
        let (dispatched, applications) =
            self.model
                .apply_compensation(&observed, &operation, &mut gathered.budget, ctx)?;
        gathered.findings.extend(applications.findings);
        // ST-16 and ST-17 depend on dispatch, once per admitted record,
        // independently of the number of calls and their post-states.
        if dispatched {
            for record in &records {
                for (kind, outcome) in ENVIRONMENT_OUTCOMES {
                    let identity = ProtocolTransition::c_outcome(
                        kind,
                        path.clone(),
                        key.clone(),
                        (
                            record.enc.clone(),
                            record.value.clone().ok_or_else(|| {
                                ProtocolRefusal::fault("an-attempt-record-is-bound")
                            })?,
                        ),
                    );
                    let mut next = state.clone();
                    let target = Self::instance_mut(&mut next, ordinal)?;
                    if let Some(thread) = target.threads.get_mut(path) {
                        thread.rest = Rest::Retry(index);
                    }
                    target.lifecycle.record_compensation_attempt(
                        path,
                        template,
                        || record.clone(),
                        || record.enc.clone(),
                        outcome,
                    );
                    self.normalize(&mut next, ordinal)?;
                    gathered.successors.push((identity, next));
                }
            }
        }
        for applied in applications.successors {
            for record in &records {
                let identity = ProtocolTransition::cattempt(
                    path.clone(),
                    key.clone(),
                    applied.transition.clone(),
                    reference_enc(&applied.receiver),
                    applied
                        .arguments
                        .iter()
                        .map(|value| value_enc(value, self.model.typing()))
                        .collect(),
                    record.enc.clone(),
                );
                // A compensation thread is no branch thread of any `parallel`,
                // so no resolved memory model governs it (ADR-025 MM-3): its
                // attempt is local, as an attempt outside every weak `parallel`
                // is (FR-220).
                for chosen in self.memory.write(
                    &state.memory,
                    path,
                    &Access::local(),
                    None,
                    &state.model,
                    applied.state.clone(),
                ) {
                    let (model, memory) = match chosen.written {
                        Written::Applied(model, memory) => (*model, memory),
                        Written::Disabled => continue,
                        Written::Cut => {
                            gathered.cut.steps.push(identity.clone());
                            gathered.cut.memory = true;
                            continue;
                        }
                    };
                    let mut next = state.clone();
                    next.model = model;
                    next.memory = memory;
                    let target = Self::instance_mut(&mut next, ordinal)?;
                    if let Some(thread) = target.threads.get_mut(path) {
                        thread.rest = Rest::Retry(index);
                    }
                    target.lifecycle.record_compensation_attempt(
                        path,
                        template,
                        || record.clone(),
                        || record.enc.clone(),
                        "successful",
                    );
                    self.normalize(&mut next, ordinal)?;
                    gathered.successors.push((identity.clone(), next));
                }
            }
        }
        Ok(())
    }

    /// ST-11: the attempt records a `cattempt` of `template` can bind, one
    /// per record of the attempt type; at a retry only each record the
    /// retry relation admits with `earlier` bound to the thread's attempt
    /// record and `later` to the step's record. At the first attempt the
    /// relation is not evaluated.
    #[implements("FR-1048-AC-3")]
    fn attempt_records(
        &self,
        state: &ProtocolState<M>,
        of: AttemptOf<'_>,
        template: &Template<'_>,
        retry: bool,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Bound>, ExpansionFailure> {
        let AttemptOf {
            instance,
            compensating,
            registration,
        } = of;
        let values = self
            .model
            .values_of(
                &template.attempt_type,
                &state.model,
                &mut gathered.budget,
                ctx,
            )?
            .ok_or_else(|| ProtocolRefusal::fault("an-attempt-type-is-bounded"))?;
        let earlier = if retry && template.keeps_attempt {
            let held = compensating
                .attempt
                .as_ref()
                .ok_or_else(|| ProtocolRefusal::fault("a-retry-thread-holds-its-attempt-record"))?;
            held.value.clone()
        } else {
            None
        };
        let mut records = Vec::with_capacity(values.len());
        for value in values {
            if retry {
                let mut frame = vec![
                    super::frame_value(earlier.as_ref(), ctx)?,
                    Some(value.checked_copy(ctx.bounds(), ctx.builder())?),
                ];
                frame.extend(Self::protocol_values(instance, ctx)?);
                frame.extend(Self::captured(registration, usize::MAX, ctx)?);
                frame.push(super::frame_value(Some(&instance.over), ctx)?);
                if self.holds(
                    template,
                    &template.retry,
                    frame,
                    state,
                    &mut gathered.findings,
                    ctx,
                )? != Some(true)
                {
                    continue;
                }
            }
            let enc = value_enc(&value, self.model.value_typing());
            records.push(Bound::retained(value, enc, ctx)?);
        }
        Ok(records)
    }

    /// ST-12 and FSpec FR-730: the thread ends and is removed; when the
    /// predicate reads its binder, each recovery record gives one successor
    /// and the registration records the predicate's value over its captures.
    #[implements("FR-1048-AC-3")]
    fn cend(
        &self,
        state: &ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        (template, registration): (&Template<'_>, &Registration),
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let records = if template.reads_recovery {
            self.model
                .values_of(
                    &template.recovery_type,
                    &state.model,
                    &mut gathered.budget,
                    ctx,
                )?
                .ok_or_else(|| ProtocolRefusal::fault("a-recovery-type-is-bounded"))?
                .into_iter()
                .map(Some)
                .collect()
        } else {
            vec![None]
        };
        let instance = Self::instance(state, ordinal)?;
        for record in records {
            let record = record
                .map(|value| StorageBox::admitted(value, ctx.bounds(), ctx.builder()))
                .transpose()?;
            let mut frame = vec![super::frame_value(record.as_ref(), ctx)?];
            frame.extend(Self::protocol_values(instance, ctx)?);
            frame.extend(Self::captured(registration, usize::MAX, ctx)?);
            frame.push(super::frame_value(Some(&instance.over), ctx)?);
            let Some(recovered) = self.holds(
                template,
                &template.recover,
                frame,
                state,
                &mut gathered.findings,
                ctx,
            )?
            else {
                continue;
            };
            let mut next = state.clone();
            let target = Self::instance_mut(&mut next, ordinal)?;
            target.threads.remove(path);
            let registered = target
                .lifecycle
                .end_compensation(
                    path,
                    if recovered {
                        Status::Recovered
                    } else {
                        Status::Unrecovered
                    },
                )
                .ok_or_else(|| {
                    ProtocolRefusal::fault("a-compensation-thread-has-its-registration")
                })?;
            let key = self.registration_key(&registered)?;
            self.normalize(&mut next, ordinal)?;
            let identity_record = record.map(|value| {
                let encoded = value_enc(&value, self.model.typing());
                (encoded, value)
            });
            gathered.successors.push((
                ProtocolTransition::cend(path.clone(), key, identity_record),
                next,
            ));
        }
        Ok(())
    }

    /// PD-4 for a compensation thread at its compensation attempt with no
    /// enabled step: `CommitClosed` after its template's commit node has
    /// occurred, else as an attempt, `Precondition`, `NoPostState` or
    /// `Constraint`; `Gate` when the gate alone disables it.
    pub(super) fn compensation_cause(
        &self,
        state: &ProtocolState<M>,
        instance: &Instance,
        path: &ThreadPath,
        index: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WaitCause, ExpansionFailure> {
        let template = self.program.template(index)?;
        if let Some(cause) = self.no_role_instance(instance, template.role) {
            return Ok(cause);
        }
        if Self::closed(instance, template) {
            return Ok(WaitCause::CommitClosed {
                template: template.name.clone(),
            });
        }
        if !self.gate(state, path, GatedStep::Attempt) {
            return Ok(WaitCause::Gate);
        }
        let operation = Self::compensation_operation(template);
        let observed = self.memory.observe(&state.memory, path, &state.model);
        Ok(
            match self
                .model
                .first_application(&observed, &operation, &|_| true, ctx)?
            {
                FirstApplication::Precondition(clause) => WaitCause::Precondition { clause },
                FirstApplication::None | FirstApplication::Enabled(_) => WaitCause::NoPostState,
            },
        )
    }
}
