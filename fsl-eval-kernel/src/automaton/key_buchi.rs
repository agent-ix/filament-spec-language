// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-338's Büchi state alternatives (ADR-018 LA-2, §12): `["buchi",
//! branch]` for an `on origin` TP-4 clause, `["guarded-buchi", phase,
//! branch]` for a TP-4 clause whose `on each` activation has a `when`
//! condition, and `["each-buchi", phase, branch]` for an unguarded `on each`
//! TP-4 clause (activation `"each"`). The extended form carries source-owned
//! history assertions and reached acceptance.
//!
//! A branch is one elementary configuration of the negated formula, with the
//! generalized Büchi membership of its acceptance sets. It is not a
//! subset-determinized safety state, so a state holds exactly one. The
//! `["activation"]` acceptance set is derived from the phase and is never a
//! member of a key.

use filament_canonical::{Node, NodeRef};
use filament_checked::model::temporal::{Activation, CheckedTemporalClause, TemporalProfile};
use filament_semantic_value::identity_limits::IdentityLimits;
use ix_trace_rs::implements;
use std::sync::Arc;

use super::key::{
    admit_envelope, canonical_state_key, exactly, AutomatonStateKey, ContextActivation, KeyRefusal,
    NotTranslated, StateContext, SubjectKind, TranslationRefusal,
};
use super::key_history_buchi::HistoryBuchiState;
use super::key_state::{normal, Configuration, FormulaShape, Polarity, Reader};
use crate::Enc;

/// The phase of a guarded TP-4 state.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BuchiPhase {
    /// No activation has been selected.
    Waiting,
    /// One activation has been selected.
    Active,
}

impl BuchiPhase {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Waiting => "waiting",
            Self::Active => "active",
        }
    }
}

/// A Büchi state: the one elementary configuration of the negated formula
/// and, under a guarded context, the phase.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum BuchiState {
    /// `["buchi", branch]`.
    Elementary(Configuration),
    /// `["guarded-buchi", phase, branch]`. A waiting branch holds no
    /// obligation and no window.
    Guarded(BuchiPhase, Configuration),
    /// `["each-buchi", phase, branch]`, only under activation `"each"`. A
    /// waiting branch holds no obligation and no window.
    Each(BuchiPhase, Configuration),
    /// Extended state with explicit sample-owned future assertions.
    History(HistoryBuchiState),
}

/// Which of the three alternatives a context's activation selects.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BuchiForm {
    /// `"infinite"`: `["buchi", branch]`.
    Origin,
    /// `"each-when"`: `["guarded-buchi", phase, branch]`.
    Guarded,
    /// `"each"`: `["each-buchi", phase, branch]`.
    Each,
}

impl BuchiForm {
    const fn tag(self) -> &'static str {
        match self {
            Self::Origin => "buchi",
            Self::Guarded => "guarded-buchi",
            Self::Each => "each-buchi",
        }
    }
}

/// The Büchi translation of a TP-4 clause: the keys of its negated
/// formula's elementary configurations under one context.
#[derive(Clone, Debug)]
pub struct BuchiStates {
    context: Enc,
    context_octets: Arc<[u8]>,
    max_bytes: u64,
    shape: FormulaShape,
    form: BuchiForm,
    subject: SubjectKind,
    history_form: bool,
}

impl BuchiStates {
    /// The Büchi states of the TP-4 clause `clause` over `subject` under
    /// `context`; the context's activation (`"infinite"`, `"each-when"` or
    /// `"each"`) selects the alternative.
    ///
    /// # Errors
    ///
    /// [`TranslationRefusal::NotTranslated`] when the clause is not TP-4 (a bounded profile, or a formula in the safety
    /// fragment), holds a timed interval, has more operand paths than the
    /// path bound, or `context` names another profile or an activation the
    /// clause does not have (`"origin"` is the bounded monitor's);
    /// [`TranslationRefusal::Key`] when the context does not encode.
    pub fn clause(
        clause: &CheckedTemporalClause,
        context: &StateContext,
        subject: SubjectKind,
    ) -> Result<Self, TranslationRefusal> {
        Self::clause_with_limits(clause, context, subject, IdentityLimits::default())
    }

    /// Translate under the caller canonical identity allowance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn clause_with_limits(
        clause: &CheckedTemporalClause,
        context: &StateContext,
        subject: SubjectKind,
        identity: IdentityLimits,
    ) -> Result<Self, TranslationRefusal> {
        let not_translated = || TranslationRefusal::NotTranslated(NotTranslated);
        // The context's activation selects the form, and must be the one the
        // checked clause's own activation gives.
        let (form, activation) = match context.activation {
            ContextActivation::EachWhen => (BuchiForm::Guarded, Activation::Each { guarded: true }),
            ContextActivation::Each => (BuchiForm::Each, Activation::Each { guarded: false }),
            ContextActivation::Infinite => (BuchiForm::Origin, Activation::Origin),
            ContextActivation::Origin | ContextActivation::EachActivate => {
                return Err(not_translated())
            }
        };
        if clause.profile() != TemporalProfile::InfiniteTrace
            || context.profile != clause.profile()
            || clause.activation() != activation
        {
            return Err(not_translated());
        }
        let formula = clause.formula();
        let live = FormulaShape::of(formula, Polarity::Positive)
            .ok_or_else(not_translated)?
            .is_liveness();
        if !live {
            return Err(not_translated());
        }
        let shape = FormulaShape::of(formula, Polarity::Negative).ok_or_else(not_translated)?;
        let history_form = shape.needs_history_form(subject);
        let max_bytes = identity.input_bytes;
        let (context, context_octets) = context
            .encoded(max_bytes)
            .map_err(TranslationRefusal::Key)?;
        let context_octets: Arc<[u8]> = context_octets.into();
        Ok(Self {
            // Büchi keys reuse one immutable context across every reached
            // state; carry its admitted bytes once and reuse them in each
            // envelope without a second unbounded encoding.
            context: Enc::shared_admitted(context, Arc::clone(&context_octets)),
            context_octets,
            max_bytes,
            shape,
            form,
            subject,
            history_form,
        })
    }

    /// The maximum canonical state-key byte length for this context.
    pub fn max_key_bytes(&self) -> u64 {
        self.max_bytes
    }

    /// Whether the checked remainder uses FR-338's extended state form.
    pub const fn uses_history_form(&self) -> bool {
        self.history_form
    }

    /// The canonical key of `state`.
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::WrongForm`] when the state's alternative is not this
    /// context's; [`KeyRefusal::Canonical`] when the key exceeds the identity
    /// byte budget; any other [`KeyRefusal`] when the facts, normalized as
    /// for a safety branch, are a state this context would refuse.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn key(&self, state: &BuchiState) -> Result<AutomatonStateKey, KeyRefusal> {
        let (form, phase, branch) = match state {
            BuchiState::Elementary(branch) => (BuchiForm::Origin, None, branch),
            BuchiState::Guarded(phase, branch) => (BuchiForm::Guarded, Some(*phase), branch),
            BuchiState::Each(phase, branch) => (BuchiForm::Each, Some(*phase), branch),
            BuchiState::History(state) => return self.history_key(state),
        };
        let tag = form.tag();
        let branch = normal(std::slice::from_ref(branch), self.max_bytes)?
            .into_iter()
            .next()
            .ok_or(KeyRefusal::Members)?;
        let branch = branch.enc(self.max_bytes)?;
        let mut members = vec![Enc::text(tag)];
        members.extend(phase.map(|phase| Enc::text(phase.as_str())));
        members.push(branch);
        let key = canonical_state_key(&self.context, Enc::Array(members), self.max_bytes)
            .map_err(|error| KeyRefusal::canonical_error(&error, self.max_bytes))?;
        // A key is written only if this context would admit it back.
        self.admit(key.as_bytes())?;
        Ok(key)
    }

    /// Encode a reached configuration with explicit history assertions.
    #[implements("FR-338-AC-7")]
    pub fn history_key(&self, state: &HistoryBuchiState) -> Result<AutomatonStateKey, KeyRefusal> {
        if !self.history_form || (self.form == BuchiForm::Origin) != state.phase.is_none() {
            return Err(KeyRefusal::Members);
        }
        if state.phase == Some(BuchiPhase::Waiting)
            && (!state.branch.obligations.is_empty() || !state.branch.windows.is_empty())
        {
            return Err(KeyRefusal::Members);
        }
        for assertion in &state.assertions {
            if !self.shape.permits_history_fact(
                &assertion.owner.past,
                assertion.owner.operand,
                assertion.debt.occurrence(),
                false,
            ) {
                return Err(KeyRefusal::Unresolved);
            }
        }
        for entry in &state.acceptance {
            if !self.shape.permits_history_fact(
                &entry.owner.past,
                entry.owner.operand,
                &entry.occurrence,
                true,
            ) {
                return Err(KeyRefusal::Unresolved);
            }
        }
        let body = state.enc(self.max_bytes)?;
        let key = canonical_state_key(&self.context, body, self.max_bytes)
            .map_err(|error| KeyRefusal::canonical_error(&error, self.max_bytes))?;
        self.admit(key.as_bytes())?;
        Ok(key)
    }

    /// Admit `octets` as a Büchi key of this clause's context, resolving
    /// every member in the negated formula.
    ///
    /// # Errors
    ///
    /// The first [`KeyRefusal`] the octets meet.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn admit(&self, octets: &[u8]) -> Result<(AutomatonStateKey, BuchiState), KeyRefusal> {
        admit_envelope(&self.context_octets, self.max_bytes, octets, |state| {
            self.state(state)
        })
    }

    /// The Büchi state `body` encodes. `#[string_edge]`: reads an imported
    /// key's state tag and phase by their wire spelling.
    #[ix_trace_rs::string_edge]
    #[implements("FR-338-AC-5", "FR-338-AC-23")]
    fn state(&self, body: NodeRef<'_>) -> Result<BuchiState, KeyRefusal> {
        let Node::Array(mut items) = body.node() else {
            return Err(KeyRefusal::Members);
        };
        let tag = match items.next().map(|tag| tag.node()) {
            Some(Node::String(tag)) => tag,
            _ => return Err(KeyRefusal::Members),
        };
        let reader = Reader {
            shape: &self.shape,
            max_bytes: self.max_bytes,
            subject: self.subject,
            boolean_obligations: true,
        };
        match tag {
            "history-buchi/v1" => {
                if !self.history_form {
                    return Err(KeyRefusal::Members);
                }
                let [phase, branch, assertions, acceptance] =
                    exactly(items).ok_or(KeyRefusal::Members)?;
                let phase = match phase.node() {
                    Node::String("origin") if self.form == BuchiForm::Origin => None,
                    Node::String("waiting") if self.form != BuchiForm::Origin => {
                        Some(BuchiPhase::Waiting)
                    }
                    Node::String("active") if self.form != BuchiForm::Origin => {
                        Some(BuchiPhase::Active)
                    }
                    _ => return Err(KeyRefusal::Members),
                };
                let branch = reader.buchi_configuration(branch, true)?;
                if phase == Some(BuchiPhase::Waiting)
                    && (!branch.obligations.is_empty() || !branch.windows.is_empty())
                {
                    return Err(KeyRefusal::Members);
                }
                Ok(BuchiState::History(HistoryBuchiState {
                    phase,
                    branch,
                    assertions: reader.history_assertions(assertions)?,
                    acceptance: reader.history_membership(acceptance)?,
                }))
            }
            "buchi" if !self.history_form && self.form == BuchiForm::Origin => {
                let [branch] = exactly(items).ok_or(KeyRefusal::Members)?;
                Ok(BuchiState::Elementary(
                    reader.buchi_configuration(branch, false)?,
                ))
            }
            "guarded-buchi" | "each-buchi" if !self.history_form && tag == self.form.tag() => {
                let [phase, branch] = exactly(items).ok_or(KeyRefusal::Members)?;
                let phase = match phase.node() {
                    Node::String("waiting") => BuchiPhase::Waiting,
                    Node::String("active") => BuchiPhase::Active,
                    _ => return Err(KeyRefusal::Members),
                };
                let branch = reader.buchi_configuration(branch, false)?;
                if phase == BuchiPhase::Waiting
                    && (!branch.obligations.is_empty() || !branch.windows.is_empty())
                {
                    return Err(KeyRefusal::Members);
                }
                Ok(if self.form == BuchiForm::Each {
                    BuchiState::Each(phase, branch)
                } else {
                    BuchiState::Guarded(phase, branch)
                })
            }
            "buchi" | "guarded-buchi" | "each-buchi" | "safety" | "bounded" | "accept"
            | "reject" => Err(KeyRefusal::WrongForm(tag.to_owned())),
            other => Err(KeyRefusal::UnknownTag(other.to_owned())),
        }
    }
}
