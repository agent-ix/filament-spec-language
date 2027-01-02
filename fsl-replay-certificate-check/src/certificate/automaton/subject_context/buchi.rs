// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned Büchi state keys and checked-formula admission.
use super::algebra::{
    history_owner_enc, merge_window, normal, sorted_set, BuchiAcceptance, ConfigurationOps,
    FormulaShape, HistoryAssertion, HistoryDebt, ObligationOps, OccurrenceOps, Polarity, Reader,
    WindowOps,
};
use super::context::{
    self, admit_envelope, canonical_state_key, exactly, text, AutomatonStateKey, ContextActivation,
    KeyRefusal, NotTranslated, StateContext, SubjectKind, TranslationRefusal,
};
use filament_canonical::{Node, NodeRef};
use filament_checked::model::temporal::{Activation, CheckedTemporalClause, TemporalProfile};
use filament_semantic_value::identity_limits::IdentityLimits;
pub(super) use fsl_eval::automaton::{BuchiPhase, BuchiState, HistoryBuchiState};
use ix_trace_rs::implements;
use serde_json::Value as Enc;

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

#[derive(Clone, Debug)]
pub(crate) struct BuchiKeys {
    context: filament_canonical::Document,
    context_octets: Vec<u8>,
    max_bytes: u64,
    shape: FormulaShape,
    form: BuchiForm,
    subject: SubjectKind,
    acceptance_catalog: Vec<BuchiAcceptance>,
    history_form: bool,
}

impl BuchiKeys {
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
    #[implements("FR-338-AC-5")]
    #[cfg(test)]
    pub(crate) fn clause(
        clause: &CheckedTemporalClause,
        context: &StateContext,
        subject: SubjectKind,
    ) -> Result<Self, TranslationRefusal> {
        Self::clause_with_limits(clause, context, subject, IdentityLimits::default())
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(crate) fn clause_with_limits(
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
        let max_bytes = identity.input_bytes;
        let (context, context_octets) =
            context::encoded(context, max_bytes).map_err(TranslationRefusal::Key)?;
        let history_form = shape.needs_history_form(subject);
        let acceptance_catalog = shape.history_catalog(form != BuchiForm::Origin, subject, max_bytes)
            .map_err(TranslationRefusal::Key)?;
        Ok(Self {
            context,
            context_octets,
            max_bytes,
            shape,
            form,
            subject,
            acceptance_catalog,
            history_form,
        })
    }

    /// The maximum canonical state-key byte length for this context.
    pub(crate) fn max_key_bytes(&self) -> u64 {
        self.max_bytes
    }

    /// Reachability supplies the state. The checker's catalog supplies the
    /// order of membership bits used by the component checker.
    pub(crate) fn live_membership(&self, state: &HistoryBuchiState) -> Vec<bool> {
        self.acceptance_catalog.iter().map(|member| {
            match member {
                BuchiAcceptance::Activation => state.phase == Some(BuchiPhase::Active),
                BuchiAcceptance::Root(member) => state.branch.acceptance.contains(member),
                BuchiAcceptance::History(member) => state.acceptance.contains(member),
            }
        }).collect()
    }

    /// Project a reached independent elementary state into the form selected
    /// by the checked formula.
    pub(crate) fn live_key(&self, state: HistoryBuchiState) -> Result<AutomatonStateKey, KeyRefusal> {
        if self.history_form {
            return self.history_key(&state);
        }
        if !state.assertions.is_empty() || !state.acceptance.is_empty() {
            return Err(KeyRefusal::Members);
        }
        let ordinary = match (self.form, state.phase) {
            (BuchiForm::Origin, None) => BuchiState::Elementary(state.branch),
            (BuchiForm::Each, Some(phase)) => BuchiState::Each(phase, state.branch),
            (BuchiForm::Guarded, Some(phase)) => BuchiState::Guarded(phase, state.branch),
            _ => return Err(KeyRefusal::Members),
        };
        self.key(&ordinary)
    }

    /// The canonical key of `state`.
    ///
    /// # Errors
    ///
    /// [`KeyRefusal::WrongForm`] when the state's alternative is not this
    /// context's; [`KeyRefusal::Encoding`] when the key exceeds the identity
    /// byte budget; any other [`KeyRefusal`] when the facts, normalized as
    /// for a safety branch, are a state this context would refuse.
    #[implements("FR-338-AC-4", "FR-338-AC-7")]
    #[implements("FR-259-AC-7")]
    pub(crate) fn key(&self, state: &BuchiState) -> Result<AutomatonStateKey, KeyRefusal> {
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
        let branch = branch.checker_enc(self.max_bytes)?;
        let mut members = vec![text(tag)];
        members.extend(phase.map(|phase| {
            text(match phase {
                BuchiPhase::Waiting => "waiting",
                BuchiPhase::Active => "active",
            })
        }));
        members.push(branch);
        let key = canonical_state_key(&self.context, Enc::Array(members), self.max_bytes)
            .map_err(|error| super::context::canonical_error(&error, self.max_bytes))?;
        // A key is written only if this context would admit it back.
        self.admit(key.as_bytes())?;
        Ok(key)
    }

    /// Admit `octets` as a Büchi key of this clause's context, resolving
    /// every member in the negated formula.
    ///
    /// # Errors
    ///
    /// The first [`KeyRefusal`] the octets meet.
    #[implements("FR-338-AC-5")]
    #[implements("FR-259-AC-7")]
    pub(crate) fn admit(
        &self,
        octets: &[u8],
    ) -> Result<(AutomatonStateKey, BuchiState), KeyRefusal> {
        admit_envelope(&self.context_octets, self.max_bytes, octets, |state| {
            self.state(state)
        })
    }

    /// Use the proof form selected by the checked formula.
    #[implements("FR-338-AC-5")]
    pub(crate) fn admit_key(&self, octets: &[u8]) -> Result<(), KeyRefusal> {
        if self.history_form {
            self.admit_history(octets).map(|_| ())
        } else {
            self.admit(octets).map(|_| ())
        }
    }

    /// Write a mixed-history key from facts reconstructed by the checker.
    #[implements("FR-338-AC-4", "FR-338-AC-7")]
    pub(crate) fn history_key(
        &self,
        state: &HistoryBuchiState,
    ) -> Result<AutomatonStateKey, KeyRefusal> {
        let phase = match state.phase {
            None => "origin",
            Some(BuchiPhase::Waiting) => "waiting",
            Some(BuchiPhase::Active) => "active",
        };
        let mut facts: Vec<HistoryAssertion> = Vec::new();
        for assertion in &state.assertions {
            if let HistoryDebt::Window(new) = &assertion.debt {
                if facts.iter_mut().any(|held| {
                    if held.owner != assertion.owner {
                        return false;
                    }
                    match &mut held.debt {
                        HistoryDebt::Window(window) => merge_window(window, new),
                        HistoryDebt::Obligation(_) => false,
                    }
                }) {
                    continue;
                }
            }
            facts.push(assertion.clone());
        }
        let assertions = facts.iter().map(|assertion| {
            let debt = match &assertion.debt {
                HistoryDebt::Obligation(obligation) => obligation.checker_enc(),
                HistoryDebt::Window(window) => window.checker_enc(self.max_bytes)?,
            };
            Ok(Enc::Array(vec![history_owner_enc(&assertion.owner), debt]))
        }).collect::<Result<_, KeyRefusal>>()?;
        let acceptance = state.acceptance.iter().map(|member| {
            Enc::Array(vec![
                history_owner_enc(&member.owner),
                Enc::Array(member.occurrence.checker_enc()),
            ])
        }).collect();
        let branch = normal(std::slice::from_ref(&state.branch), self.max_bytes)?
            .pop()
            .ok_or(KeyRefusal::Members)?;
        let body = Enc::Array(vec![
            text("history-buchi/v1"),
            text(phase),
            branch.checker_enc(self.max_bytes)?,
            sorted_set(assertions, self.max_bytes)?,
            sorted_set(acceptance, self.max_bytes)?,
        ]);
        let key = canonical_state_key(&self.context, body, self.max_bytes)
            .map_err(|error| context::canonical_error(&error, self.max_bytes))?;
        self.admit_history(key.as_bytes())?;
        Ok(key)
    }

    /// Admit facts from the mixed-history form under the original checked scope.
    #[implements("FR-338-AC-5", "FR-338-AC-7")]
    pub(crate) fn admit_history(
        &self,
        octets: &[u8],
    ) -> Result<(AutomatonStateKey, HistoryBuchiState), KeyRefusal> {
        if !self.history_form {
            return Err(KeyRefusal::Members);
        }
        let catalog = &self.acceptance_catalog;
        admit_envelope(&self.context_octets, self.max_bytes, octets, |state| {
            let Node::Array(items) = state.node() else {
                return Err(KeyRefusal::Members);
            };
            let [tag, phase, branch, assertions, acceptance] = exactly(items).ok_or(KeyRefusal::Members)?;
            if !matches!(tag.node(), Node::String("history-buchi/v1")) {
                return Err(KeyRefusal::Members);
            }
            let phase = match phase.node() {
                Node::String("origin") if self.form == BuchiForm::Origin => None,
                Node::String("waiting") if self.form != BuchiForm::Origin => Some(BuchiPhase::Waiting),
                Node::String("active") if self.form != BuchiForm::Origin => Some(BuchiPhase::Active),
                _ => return Err(KeyRefusal::Members),
            };
            let reader = Reader {
                shape: &self.shape,
                max_bytes: self.max_bytes,
                subject: self.subject,
                boolean_obligations: true,
            };
            let branch = reader.buchi_configuration(branch, true)?;
            if phase == Some(BuchiPhase::Waiting)
                && (!branch.obligations.is_empty() || !branch.windows.is_empty())
            {
                return Err(KeyRefusal::Members);
            }
            let acceptance = reader.history_acceptance(acceptance)?;
            if acceptance.iter().any(|member| {
                !catalog.iter().any(|set| {
                    matches!(set, BuchiAcceptance::History(allowed) if allowed == member)
                })
            }) || branch.acceptance.iter().any(|member| {
                !catalog.iter().any(|set| {
                    matches!(set, BuchiAcceptance::Root(allowed) if allowed == member)
                })
            }) {
                return Err(KeyRefusal::Unresolved);
            }
            Ok(HistoryBuchiState {
                phase,
                branch,
                assertions: reader.history_assertions(assertions)?,
                acceptance,
            })
        })
    }

    /// The Büchi state `body` encodes. `#[string_edge]`: reads an imported
    /// key's state tag and phase by their wire spelling.
    #[ix_trace_rs::string_edge]
    #[implements("FR-338-AC-5")]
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
            "buchi" if self.form == BuchiForm::Origin => {
                let [branch] = exactly(items).ok_or(KeyRefusal::Members)?;
                Ok(BuchiState::Elementary(reader.buchi_configuration(branch, false)?))
            }
            "guarded-buchi" | "each-buchi" if tag == self.form.tag() => {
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
