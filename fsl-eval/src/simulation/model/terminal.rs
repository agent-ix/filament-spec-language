// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-124 "Deadlocked states" (ADR-018 DL-1, DL-2): how a model state reads
//! against the package's `terminal` declarations.
//!
//! A state is terminal when no transition identity is enabled at it, which
//! the caller reads from the state's own expansion. A terminal state is
//! intended when a declaration marks it so: `terminal any`, or `terminal
//! when P` with `P` true at the state. `P` is read only at a terminal state,
//! through the one clause evaluator (FR-107), and like an invariant it holds
//! at a state when it holds for every object of the state whose type
//! conforms to `P`'s `self`. The state graph alone decides; no fairness
//! constraint is read.

use ix_trace_rs::implements;
use std::collections::BTreeSet;

use super::input::{ModelTerminalDeclaration, TerminalWhen};
use filament_exact::Meter;
use filament_semantic_value::location::ExpressionLocation;

use super::contracts::{verdict, ClauseEvaluationVerdict};
use super::walk::{exhausted, stop, walk_of};
use super::{
    BoundModelSystem, BoundScalarEvaluator, ClauseOutcome, ModelSimState, ModelSystem, BROKEN,
};
use crate::simulation::expansion::{ExpansionLimit, ExpansionStop};
use crate::temporal::UndefinedCause;

/// The model a `terminal` declaration is on, named by its selection
/// identity and its ordinal among that identity's declarations, the key both
/// routes compare by (FR-940). The label is the name
/// a user reads: the source alias on the source route, the identity on the
/// package route, which records no alias.
#[derive(Clone, Eq)]
pub struct TerminalModel {
    identity: String,
    ordinal: usize,
    label: String,
}

impl TerminalModel {
    /// The model with selection identity `identity`, shown as `label`.
    pub fn new(identity: impl Into<String>, label: impl Into<String>) -> Self {
        Self {
            identity: identity.into(),
            ordinal: 0,
            label: label.into(),
        }
    }

    /// A subject with no selection identity, named by `name` alone.
    pub fn named(name: impl Into<String>) -> Self {
        let name = name.into();
        Self {
            identity: name.clone(),
            ordinal: 0,
            label: name,
        }
    }

    /// This declaration as the `ordinal`th of the identity's declarations
    /// (FR-411): the order of the aliases that select the identity on the
    /// source route, of the terminal rows on the package route.
    pub fn with_ordinal(mut self, ordinal: usize) -> Self {
        self.ordinal = ordinal;
        self
    }

    /// The declaration's ordinal among its identity's declarations.
    pub fn ordinal(&self) -> usize {
        self.ordinal
    }

    /// The selection identity, the comparison key.
    pub fn identity(&self) -> &str {
        &self.identity
    }

    /// The display label.
    pub fn label(&self) -> &str {
        &self.label
    }
}

impl std::fmt::Debug for TerminalModel {
    // The label is display only, so a record of either route prints the
    // identity the routes compare by.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("TerminalModel")
            .field(&self.identity)
            .field(&self.ordinal)
            .finish()
    }
}

impl PartialEq for TerminalModel {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity && self.ordinal == other.ordinal
    }
}

impl std::hash::Hash for TerminalModel {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.identity.hash(state);
        self.ordinal.hash(state);
    }
}

/// FR-124's classification of one state of a subject.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TerminalClass {
    /// A transition identity is enabled at the state.
    NotTerminal,
    /// The state is terminal and a declaration intends it.
    Intended,
    /// The state is terminal and no declaration intends it: a deadlock.
    Deadlocked,
    /// A `terminal when` predicate is undefined at the terminal state, so
    /// the state is neither intended nor deadlocked (ADR-018 UE-6).
    Undefined {
        /// The model whose declaration it is.
        model: TerminalModel,
        /// The first undefined evaluation, in object order.
        cause: UndefinedCause,
    },
    /// A `terminal when` predicate is refused at the terminal state, with
    /// none undefined and none true: whether the state is intended is not
    /// known (ADR-018 V-6 `UndecidedSuccessor`).
    Undecided {
        /// The model whose declaration it is.
        model: TerminalModel,
    },
}

/// How one `terminal when` predicate read at one state.
enum Reading {
    True,
    False,
    Undefined(UndefinedCause),
    Refused,
}

impl ModelSystem<'_> {
    /// Where the `terminal when` predicate of the declaration `model` is, on
    /// either route (FR-170 "Undefined"); `None` for a declaration with no
    /// predicate.
    #[implements("FR-168-AC-12")]
    pub fn terminal_locus(&self, model: &TerminalModel) -> Option<ExpressionLocation> {
        self.input.terminal_location(model)
    }

    /// FR-124: the class of `state`, whose expansion gave a successor
    /// exactly when `has_successor`. `Any` intends every terminal state;
    /// `When(P)` intends it when `P` is true. The state is intended when any
    /// declaration intends it, else undecided when any is refused, else
    /// undefined when any is, else deadlocked, so the class is a function of
    /// the state and of no declaration order.
    ///
    /// # Errors
    ///
    /// `resource_exhausted`/`insufficient-next-charge` naming the evaluation
    /// meter when `P`'s evaluation exhausts it;
    /// `runtime_invariant`/`established-invariant-broken` when the state
    /// cannot be observed or the evaluator faults.
    #[implements("FR-124-AC-11", "FR-168-AC-16")]
    pub fn terminal_class(
        &self,
        state: &ModelSimState,
        has_successor: bool,
    ) -> Result<TerminalClass, ExpansionStop> {
        terminal_class_with(
            self,
            state,
            has_successor,
            |predicate, environment, object, meter| {
                self.evaluator()
                    .evaluate_terminal_predicate(predicate, environment, object, meter)
                    .map_err(|_| stop(BROKEN))
            },
        )
    }

}

fn terminal_class_with(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    has_successor: bool,
    mut evaluate: impl FnMut(
        TerminalWhen<'_>,
        &fsl_semantics::model::object_environment::ObjectEnvironment,
        Option<filament_exact::ObjectReference>,
        &mut Meter,
    ) -> Result<filament_eval::Evaluation, ExpansionStop>,
) -> Result<TerminalClass, ExpansionStop> {
    if has_successor {
        return Ok(TerminalClass::NotTerminal);
    }
    let mut refused = None;
    let mut undefined = None;
    let read: BTreeSet<&str> = system
        .universes
        .keys()
        .map(|population| population.package.as_str())
        .collect();
    for terminal in system
        .terminals()
        .iter()
        .filter(|terminal| read.contains(terminal.model.identity()))
    {
        match terminal.declaration {
            ModelTerminalDeclaration::Any => return Ok(TerminalClass::Intended),
            ModelTerminalDeclaration::When(predicate) => {
                match terminal_read_with(system, state, predicate, &mut evaluate)? {
                    Reading::True => return Ok(TerminalClass::Intended),
                    Reading::False => {}
                    Reading::Undefined(cause) => {
                        undefined.get_or_insert((terminal.model.clone(), cause));
                    }
                    Reading::Refused => {
                        refused.get_or_insert_with(|| terminal.model.clone());
                    }
                }
            }
        }
    }
    Ok(if let Some(model) = refused {
        TerminalClass::Undecided { model }
    } else if let Some((model, cause)) = undefined {
        TerminalClass::Undefined { model, cause }
    } else {
        TerminalClass::Deadlocked
    })
}

fn terminal_read_with(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    predicate: TerminalWhen<'_>,
    mut evaluate: impl FnMut(
        TerminalWhen<'_>,
        &fsl_semantics::model::object_environment::ObjectEnvironment,
        Option<filament_exact::ObjectReference>,
        &mut Meter,
    ) -> Result<filament_eval::Evaluation, ExpansionStop>,
) -> Result<Reading, ExpansionStop> {
    let walk = walk_of(system, state, None)?;
    let mut objects: Vec<_> = if let Some(context) = predicate.context() {
        walk.rows
            .iter()
            .filter(|row| {
                system
                    .types
                    .conforms(row.reference.object_type().clone(), context.clone())
            })
            .map(|row| Some(row.reference.clone()))
            .collect()
    } else {
        vec![None]
    };
    objects.sort();
    let mut holds = true;
    let mut undefined = None;
    for object in objects {
        let evaluation = evaluate(
            predicate,
            &walk.observation.environment,
            object,
            &mut Meter::new(system.meter),
        )?;
        match verdict(evaluation.outcome, evaluation.location.as_ref()) {
            ClauseEvaluationVerdict::True => {}
            ClauseEvaluationVerdict::False => holds = false,
            ClauseEvaluationVerdict::Undecided(outcome) => {
                if let Some(stop) = outcome.allocation_stop() {
                    return Err(stop);
                }
                if let Some(cause) = outcome.undefined_cause() {
                    undefined.get_or_insert(cause);
                    continue;
                }
                if let ClauseOutcome::Incomplete(incomplete) = outcome {
                    return Err(exhausted(ExpansionLimit::EvaluationMeter(
                        incomplete.limit_kind,
                    )));
                }
                return Ok(Reading::Refused);
            }
        }
    }
    Ok(if !holds {
        Reading::False
    } else if let Some(cause) = undefined {
        Reading::Undefined(cause)
    } else {
        Reading::True
    })
}

impl<Binding: BoundScalarEvaluator> BoundModelSystem<'_, Binding> {
    /// Classify a terminal state through the worker's selected prepared backend.
    pub fn terminal_class_with_binding(
        &self,
        state: &ModelSimState,
        has_successor: bool,
        limits: &crate::execution::CallLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<TerminalClass, ExpansionStop> {
        terminal_class_with(
            self.model_system(),
            state,
            has_successor,
            |predicate, environment, object, meter| {
                let TerminalWhen::Source(predicate) = predicate else {
                    return Err(stop(BROKEN));
                };
                let root = self
                    .binding
                    .package()
                    .checked()
                    .node_key(predicate.body())
                    .cloned();
                if let Some(root) = root {
                    self.binding
                        .evaluate_expression_root(
                            &root,
                            &object
                                .iter()
                                .cloned()
                                .map(filament_exact::Value::Reference)
                                .collect::<Vec<_>>(),
                            environment,
                            limits,
                            meter,
                            cancel,
                        )
                        .map_err(|_| stop(BROKEN))
                } else if self.binding.backend()
                    == filament_eval::ExecutionBackendChoice::Interpreter
                {
                    crate::value::evaluate_terminal_predicate(
                        self.binding.package(),
                        predicate,
                        environment,
                        object,
                        meter,
                    )
                    .map_err(|_| stop(BROKEN))
                } else {
                    Err(stop(BROKEN))
                }
            },
        )
    }
}
