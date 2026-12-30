// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-141 "Abstract-operation evaluation" (ADR-020 RS-4): the calls
//! `ModelSystem` makes when it expands a state, applied to one candidate
//! post-state instead of every candidate.
//!
//! A refinement's step check names the abstract state `a` before a concrete
//! step and the abstract state `a'` after it. [`ModelSystem::judge_application`]
//! asks, for each abstract transition identity the step row names, whether the
//! effective precondition holds at `a`, whether the frame decision accepts
//! `(a, a')`, and whether the effective postcondition is true over
//! `(a, a', delta)`. Those are the calls [`super::apply`] and the candidate
//! loop make, so a step that passes here is a successor of `a` in the
//! abstract system's own expansion and the two never disagree.

use ix_trace_rs::implements;

use filament_canonical::Limits as CanonicalLimits;
use filament_checked::key::DeclarationKey;
use filament_exact::{ObjectReference, Stop, StorageBox, Value};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::observation::{AnchorKind, SelectedAnchor};
use fsl_semantics::model::state::ModelState;

use super::{
    arguments_of, boxed, construction_stop, copied, domain_radices, pre_observations, room_stop,
    text_limits, text_of, transition_of, FrameRefused, OrderedResults, Run,
};
use crate::context::EvalContext;
use crate::simulation::expansion::{Expansion, ExpansionFailure};
use crate::simulation::model::contracts::{conjunction, requires, Conjunction};
use crate::simulation::model::domain::{Domain, Odometer};
use crate::simulation::model::encode::{declaration_text, reference_enc};
use crate::simulation::model::walk::{expand_state, rows_of, stop, walk_of};
use crate::simulation::model::{ClauseOutcome, ModelFinding, ModelSimState, ModelSystem, BROKEN};

/// One abstract operation applied to `receiver` at `pre`, judged against the
/// candidate post-state `post`.
#[derive(Clone, Copy, Debug)]
pub struct AbstractApplication<'q> {
    /// The abstract state before the step.
    pub pre: &'q ModelState,
    /// The receiver, an object of `pre`.
    pub receiver: &'q ObjectReference,
    /// The abstract operation's declaration.
    pub operation: &'q DeclarationKey,
    /// One entry for each parameter, in declaration order; `None` is `_`,
    /// which ranges over the parameter's domain in FR-120's order.
    pub arguments: &'q [Option<Value>],
    /// The abstract state after the step.
    pub post: &'q ModelState,
    /// The abstract result, when the row binds it to the concrete step's;
    /// `None` lets the result range over its domain.
    pub result: Option<&'q Value>,
}

/// The first check that rejected a transition identity (ADR-020 RC-1).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Rejection {
    /// The named effective precondition is false at `pre`.
    Precondition {
        /// The first false clause, by ascending name.
        clause: String,
    },
    /// The frame decision refuses `(pre, post)`.
    Frame {
        /// The refusal's catalog code.
        code: CatalogCode,
    },
    /// No result makes the effective postcondition true.
    Postcondition,
}

/// How one transition identity fared.
#[derive(Debug)]
pub enum Judgement {
    /// The identity is a transition from `pre` to `post`.
    Accepted,
    /// A check rejected it.
    Rejected(Rejection),
    /// No check was false and these conjuncts did not decide, in name order
    /// (ADR-020 RE-4 `UndecidedSuccessor`).
    Undecided {
        /// Whether the conjuncts are the application's preconditions (its
        /// guard) and not its postconditions.
        guard: bool,
        /// The conjuncts, by clause name.
        conjuncts: std::sync::Arc<Vec<(String, std::sync::Arc<ClauseOutcome>)>>,
    },
}

/// One abstract transition identity and its judgement.
#[derive(Debug)]
pub struct Judged {
    /// The identity: the operation, the receiver and one argument vector.
    pub transition: ModelTransition,
    /// Its judgement.
    pub judgement: Judgement,
}

/// What a concrete step applied: the receiver, the arguments and the result
/// a transition identity and the post-state it reached stand for.
#[derive(Clone, Debug)]
pub struct ResolvedStep {
    /// Checked operation applied even when a protocol node overrides the step row.
    pub operation: DeclarationKey,
    /// The receiver, an object of the pre-state.
    pub receiver: ObjectReference,
    /// The arguments, in declaration order.
    pub arguments: Vec<StorageBox<Value>>,
    /// The step's result; `None` for an operation with no result.
    pub result: Option<StorageBox<Value>>,
}

/// The identity text of the operation declaration `key` (FR-181): the text
/// a [`ModelTransition::operation`] carries for it.
///
/// # Errors
///
/// An [`ExpansionFailure`] when the identity has no canonical text.
pub fn operation_identity_text(key: &DeclarationKey) -> Result<String, ExpansionFailure> {
    declaration_text(key, CanonicalLimits::new(u64::MAX)).map_err(|_| stop(BROKEN))
}

/// The anchor a state built outside an expansion is read under. Only an
/// invariant finding reads it, and a judgement evaluates none.
fn mapped_anchor() -> SelectedAnchor {
    SelectedAnchor {
        kind: AnchorKind::Initialization,
        name: "refinement".to_owned(),
    }
}

impl ModelSystem<'_> {
    /// Every successor of `state` and every finding of its expansion, for a
    /// state built outside this system's own exploration (a mapped abstract
    /// state): the successor relation RS-5 enables an `any` row by.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when the successor set cannot be known.
    ///
    /// No post-state presences are supplied: a postcondition's
    /// `present(self.v)` read fails closed with `place-presence-unrecorded`.
    /// Dense timed models route only to EN-6, so nothing reaches it here
    /// today.
    pub fn expand_state(
        &self,
        state: &ModelState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionFailure> {
        let state = ModelSimState::anchored(state.clone(), mapped_anchor());
        expand_state(self, &state, None, ctx)
    }

    /// The receiver, arguments and result that `transition` applied at `pre`
    /// to reach `post` (FR-181 writes them only as canonical texts, so they
    /// are found by enumerating the same argument domains the expansion did).
    /// `None` when no argument vector or result of those domains has the
    /// texts the identity and the step's effect carry.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when `pre` is no state of this system, the
    /// identity names no operation of the receiver's type, or a result
    /// domain is too large to enumerate.
    #[implements("FR-214-AC-8")]
    pub fn resolve_step(
        &self,
        pre: &ModelState,
        transition: &ModelTransition,
        post: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<ResolvedStep>, ExpansionFailure> {
        let state = ModelSimState::anchored(pre.clone(), mapped_anchor());
        let walk = walk_of(self, &state, None, ctx)?;
        let references = walk.references();
        for row in &walk.rows {
            let receiver = reference_enc(&row.reference)
                .canonical_text(text_limits())
                .map_err(|_| stop(BROKEN))?;
            if transition.receiver() != Some(receiver.as_str()) {
                continue;
            }
            let Some(application) = self.applications.get(row.type_id()).and_then(|found| {
                found
                    .iter()
                    .find(|application| application.text == transition.operation())
            }) else {
                continue;
            };
            let parameters = application.declaration.parameters();
            let mut domains = Vec::new();
            domains
                .try_reserve_exact(parameters.len())
                .map_err(|_| room_stop::<Domain>(parameters.len()))?;
            for (_, value_type) in parameters {
                let domain = self
                    .value_domain(value_type, &references, &walk.ctx())?
                    .ok_or_else(|| stop(BROKEN))?;
                domains.push(domain);
            }
            let mut arguments = Odometer::new(domain_radices(&walk, &domains)?);
            while let Some(digits) = arguments.next_digits() {
                let args = arguments_of(&walk, application, &domains, &digits)?;
                if transition_of(row, application, &args, self.typing())? != *transition {
                    continue;
                }
                let Some(result) = self.result_of(&walk, application, post)? else {
                    return Ok(None);
                };
                let mut retained = Vec::new();
                retained
                    .try_reserve_exact(args.len())
                    .map_err(|_| room_stop::<StorageBox<Value>>(args.len()))?;
                for (_, value) in args {
                    retained.push(boxed(&walk, value)?);
                }
                let result = result.map(|value| boxed(&walk, value)).transpose()?;
                return Ok(Some(ResolvedStep {
                    operation: application.key.clone(),
                    receiver: row.reference.clone(),
                    arguments: retained,
                    result,
                }));
            }
        }
        Ok(None)
    }

    /// The result of the step that reached `post` through `application`:
    /// `Some(None)` for an operation with no result, `Some(Some(value))` for
    /// the value of its result domain whose text the step's effect carries,
    /// and `None` when no value has that text.
    fn result_of(
        &self,
        walk: &super::Walk<'_, '_, '_>,
        application: &super::super::Application,
        post: &ModelSimState,
    ) -> Result<Option<Option<Value>>, ExpansionFailure> {
        let Some(result_type) = application.declaration.result() else {
            return Ok(Some(None));
        };
        let recorded = post
            .reached_by()
            .and_then(|effect| effect.result.as_deref());
        let references: Vec<ObjectReference> = rows_of(self, post.state(), &walk.ctx())?
            .into_iter()
            .map(|row| row.reference)
            .collect();
        let domain = self
            .value_domain(result_type, &references, &walk.ctx())?
            .ok_or_else(|| stop(BROKEN))?;
        let count = domain.len(&walk.ctx()).map_err(construction_stop)?;
        if count > super::RESULT_ORDER_LIMIT {
            return Err(stop(crate::simulation::model::EXHAUSTED));
        }
        for index in 0..count {
            let value = domain
                .nth(index, &walk.ctx())
                .map_err(construction_stop)?
                .ok_or_else(|| stop(BROKEN))?;
            if Some(text_of(&value, self.typing())?.as_str()) == recorded {
                return Ok(Some(Some(value)));
            }
        }
        Ok(None)
    }

    /// The effective identity of the object type that declares the operation
    /// `operation` names; `None` when this subject declares no such operation.
    pub fn operation_declaring_type(
        &self,
        operation: &DeclarationKey,
    ) -> Option<filament_exact::EffectiveId> {
        let text = declaration_text(operation, CanonicalLimits::new(u64::MAX)).ok()?;
        self.applications
            .values()
            .flatten()
            .find(|found| found.text == text)
            .map(|found| found.declaring.clone())
    }

    /// Whether the object type `sub` is `sup` or one of its subtypes in this
    /// subject's model.
    ///
    /// # Errors
    ///
    /// The kernel stop of the conformance walk under `ctx`'s bounds.
    pub fn identity_conforms(
        &self,
        sub: &filament_exact::EffectiveId,
        sup: &filament_exact::EffectiveId,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, Stop> {
        self.types.conforms(sub, sup, ctx.bounds(), ctx.builder())
    }

    /// The declared parameter types of the operation `operation` names, in
    /// declaration order; `None` when this subject declares no such operation.
    pub fn operation_parameter_types(
        &self,
        operation: &DeclarationKey,
    ) -> Option<Vec<&filament_exact::ValueType>> {
        let text = declaration_text(operation, CanonicalLimits::new(u64::MAX)).ok()?;
        self.applications
            .values()
            .flatten()
            .find(|found| found.text == text)
            .map(|found| {
                found
                    .declaration
                    .parameters()
                    .iter()
                    .map(|(_, value_type)| value_type)
                    .collect()
            })
    }

    /// Judge `request.operation` at `request.receiver` against the candidate
    /// post-state: one [`Judged`] for each argument vector, in FR-120's
    /// argument order.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when a clause cannot be evaluated: a
    /// kernel stop, or a broken invariant (a receiver that is no object
    /// of `pre`, or an operation the receiver's type does not have).
    #[implements("FR-940-AC-85")]
    pub fn judge_application(
        &self,
        request: &AbstractApplication<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Judged>, ExpansionFailure> {
        let state = ModelSimState::anchored(request.pre.clone(), mapped_anchor());
        let walk = walk_of(self, &state, None, ctx)?;
        let row = walk
            .rows
            .iter()
            .find(|row| row.reference == *request.receiver)
            .ok_or_else(|| stop(BROKEN))?;
        let text = declaration_text(request.operation, CanonicalLimits::new(u64::MAX))
            .map_err(|_| stop(BROKEN))?;
        let application = self
            .applications
            .get(row.type_id())
            .and_then(|applications| applications.iter().find(|found| found.text == text))
            .ok_or_else(|| stop(BROKEN))?;
        let parameters = application.declaration.parameters();
        if parameters.len() != request.arguments.len() {
            return Err(stop(BROKEN));
        }
        let references = walk.references();
        let mut domains = Vec::new();
        let mut radices = Vec::new();
        domains
            .try_reserve_exact(parameters.len())
            .map_err(|_| room_stop::<Option<Domain>>(parameters.len()))?;
        radices
            .try_reserve_exact(parameters.len())
            .map_err(|_| room_stop::<u128>(parameters.len()))?;
        for ((_, value_type), supplied) in parameters.iter().zip(request.arguments) {
            let domain = match supplied {
                Some(_) => None,
                None => Some(
                    self.value_domain(value_type, &references, &walk.ctx())?
                        .ok_or_else(|| stop(BROKEN))?,
                ),
            };
            let radix = match &domain {
                Some(domain) => domain.len(&walk.ctx()).map_err(construction_stop)?,
                None => 1,
            };
            domains.push(domain);
            radices.push(radix);
        }
        let mut arguments = Odometer::new(radices);
        let selected = walk.model_selected(row, application, |_| true)?;
        let mut judged = Vec::new();
        let frames = super::ArgumentFrames::default();
        while let Some(digits) = arguments.next_digits() {
            let mut args = Vec::new();
            args.try_reserve_exact(parameters.len())
                .map_err(|_| room_stop::<(String, Value)>(parameters.len()))?;
            for ((((name, _), supplied), domain), index) in parameters
                .iter()
                .zip(request.arguments)
                .zip(&domains)
                .zip(&digits)
            {
                let value = match (supplied, domain) {
                    (Some(value), _) => copied(&walk, value)?,
                    (None, Some(domain)) => domain
                        .nth(*index, &walk.ctx())
                        .map_err(construction_stop)?
                        .ok_or_else(|| stop(BROKEN))?,
                    (None, None) => return Err(stop(BROKEN)),
                };
                args.push((name.clone(), value));
            }
            let transition = transition_of(row, application, &args, self.typing())?;
            let transition_bytes =
                filament_canonical::to_vec(&transition, text_limits()).map_err(|_| stop(BROKEN))?;
            let run = Run {
                walk: &walk,
                row,
                application,
                args: &args,
                argument_origins: None,
                self_population: None,
                transition: &transition,
                transition_bytes: &transition_bytes,
                postconditions: &selected.postconditions,
                operation_postconditions: &selected.operation_postconditions,
                footprint: None,
                references: super::reference_arguments(&args),
                frames: &frames,
            };
            let judgement = run.judge(&selected, request)?;
            judged.push(Judged {
                transition,
                judgement,
            });
        }
        Ok(judged)
    }
}

impl Run<'_, '_, '_, '_> {
    /// This application's three checks over `request.post`, in the order
    /// expansion makes them (FR-120 "Post-states").
    #[implements("FR-940-AC-85")]
    fn judge(
        &self,
        selected: &super::Selected<'_>,
        request: &AbstractApplication<'_>,
    ) -> Result<Judgement, ExpansionFailure> {
        let ordinary = conjunction(self.walk, &selected.preconditions, |info| {
            pre_observations(self.walk, info, self.row, self.args)
        })?;
        match requires(
            self.walk,
            &selected.operation_preconditions,
            self.row,
            self.args,
            self.self_population.as_ref(),
            Default::default(),
            ordinary,
        )? {
            Conjunction::True => {}
            Conjunction::DiagnosticUndecided(original) => {
                return Err(self.walk.stop_diagnostic_clause(original));
            }
            Conjunction::False(clause) => {
                return Ok(Judgement::Rejected(Rejection::Precondition { clause }));
            }
            Conjunction::Undecided(conjuncts) => {
                return Ok(Judgement::Undecided {
                    guard: true,
                    conjuncts,
                });
            }
        }
        let delta = match self.decide(request.post)? {
            Ok(delta) => delta,
            Err(FrameRefused(code)) => return Ok(Judgement::Rejected(Rejection::Frame { code })),
        };
        let effect = self.effect_of(request.post, &delta)?;
        let rows = rows_of(self.walk.system, request.post, &self.walk.ctx())?;
        let post_references: Vec<ObjectReference> =
            rows.into_iter().map(|row| row.reference).collect();
        let mut evidence = None;
        let mut undecided = None;
        let accepted = {
            let mut check_result = |result: Option<&Value>| -> Result<bool, ExpansionFailure> {
                match self.post_conjunction(
                    &mut evidence,
                    request.post,
                    &effect,
                    result,
                    None,
                    None,
                )? {
                    Conjunction::True => Ok(true),
                    Conjunction::False(_) => Ok(false),
                    Conjunction::DiagnosticUndecided(original) => {
                        Err(self.walk.stop_diagnostic_clause(original))
                    }
                    Conjunction::Undecided(found) => {
                        undecided.get_or_insert(found);
                        Ok(false)
                    }
                }
            };
            match request.result {
                Some(bound) => {
                    let result = copied(self.walk, bound)?;
                    check_result(Some(&result))?
                }
                None => match self.result_order(&post_references, None)? {
                    None => check_result(None)?,
                    Some(OrderedResults::Ordinary(values)) => {
                        let mut accepted = false;
                        for index in 0..values.len() {
                            if check_result(values.get(index))? {
                                accepted = true;
                                break;
                            }
                        }
                        accepted
                    }
                    Some(OrderedResults::Diagnostic(..)) => return Err(stop(BROKEN)),
                },
            }
        };
        if accepted {
            return Ok(Judgement::Accepted);
        }
        Ok(match undecided {
            Some(conjuncts) => Judgement::Undecided {
                guard: false,
                conjuncts,
            },
            None => Judgement::Rejected(Rejection::Postcondition),
        })
    }
}
