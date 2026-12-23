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
use filament_semantic_value::location::ExpressionLocation;

use super::contracts::{verdict, ClauseEvaluationVerdict};
use super::walk::{stop, stopped, walk_of};
use super::{ClauseOutcome, ModelSimState, ModelSystem, BROKEN};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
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
    /// The kernel stop, with its observed cause, when `P`'s evaluation reaches
    /// a value limit or is cancelled;
    /// `runtime_invariant`/`established-invariant-broken` when the state
    /// cannot be observed or the evaluator faults.
    #[implements("FR-124-AC-11", "FR-168-AC-16")]
    pub fn terminal_class(
        &self,
        state: &ModelSimState,
        has_successor: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<TerminalClass, ExpansionFailure> {
        if has_successor {
            return Ok(TerminalClass::NotTerminal);
        }
        // FR-124-AC-12: only the declarations of the identities the subject
        // reads are consulted, every alias of each; a declaration of another
        // identity, its `terminal any` included, never is.
        // FR-124: intended when ANY declaration intends the state; else
        // undecided when any is refused; else undefined when any is; else
        // deadlocked. The first refused and first undefined declaration, in
        // row order, are the ones a report names; the class itself does not
        // depend on the order.
        let mut refused = None;
        let mut undefined = None;
        let read: BTreeSet<&str> = self
            .universes
            .keys()
            .map(|population| population.package.as_str())
            .collect();
        for terminal in self
            .terminals()
            .iter()
            .filter(|terminal| read.contains(terminal.model.identity()))
        {
            match terminal.declaration {
                ModelTerminalDeclaration::Any => return Ok(TerminalClass::Intended),
                ModelTerminalDeclaration::When(predicate) => {
                    match self.read(state, predicate, ctx)? {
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

    /// `predicate` at `state`: each conforming object in ascending
    /// reference order, each under the one context. A false object outweighs
    /// undefined objects. A predicate without `self` is read once.
    fn read(
        &self,
        state: &ModelSimState,
        predicate: TerminalWhen<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Reading, ExpansionFailure> {
        let walk = walk_of(self, state, None, ctx)?;
        let mut objects: Vec<_> = if let Some(context) = predicate.context() {
            let mut conforming = Vec::new();
            for row in &walk.rows {
                let conforms = {
                    let ctx = walk.ctx();
                    self.types.conforms(
                        row.reference.object_type(),
                        context,
                        ctx.bounds(),
                        ctx.builder(),
                    )?
                };
                if conforms {
                    conforming.push(Some(row.reference.clone()));
                }
            }
            conforming
        } else {
            vec![None]
        };
        objects.sort();
        let mut holds = true;
        let mut undefined = None;
        for object in objects {
            let evaluation = self
                .evaluator()
                .evaluate_terminal_predicate(
                    predicate,
                    &walk.observation.environment,
                    object,
                    &mut walk.ctx(),
                )
                .map_err(|_| stop(BROKEN))?;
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
                    if let ClauseOutcome::KernelStopped(record) = outcome {
                        return Err(ExpansionFailure::Stopped(record));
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
}
