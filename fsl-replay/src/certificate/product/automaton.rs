// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned property strategy for temporal hyper products.
//!
//! Product tuples, witness members, findings and their wire data retain their
//! existing native owners. This module owns only the strategy that advances
//! their property component. Model stepping and atom/match evaluation remain
//! with the product caller and its original accounting and cancellation.

use filament_checked::model::temporal::{CheckedFormula, FormulaNodeId, TemporalProfile};
use filament_exact::Cancel;
use fsl_eval::automaton::{AutomatonError, AutomatonStateKey, Configuration, Letter, StateId};
use fsl_semantics::check::{CheckedHyperClause, HyperForm};

use crate::certificate::automaton::{
    translate_body, translate_itself, translate_negation, AtomSymmetry, Monitor, PropertyAutomaton,
};

/// An algorithm choice, rather than a transported product-state representation.
enum Strategy {
    /// HP-2 follows the negated body; HP-5 follows the body itself.
    Runs {
        automaton: PropertyAutomaton,
        initial: StateId,
    },
    /// HP-3 retains individual viable states of the safety automaton.
    Witness(Monitor<PropertyAutomaton>),
    /// HP-6 advances the deterministic subset monitor of projected positions.
    Projected(Monitor<PropertyAutomaton>),
}

/// Property execution bound to its checked hyper form and original cancellation.
pub(super) struct Automaton<'r> {
    form: HyperForm,
    strategy: Strategy,
    cancel: &'r Cancel,
}

impl<'r> Automaton<'r> {
    /// Reconstruct the strategy from the actual checked source clause.
    ///
    /// Copy generators act on the body's atom order. Only HP-2 constructs the
    /// negated-body automaton in that normal form, as on the original route.
    /// The original cancellation handle is retained for the product's existing
    /// seam boundaries; constructing or advancing a pure automaton adds no
    /// atom, match, model or cancellation charge.
    pub(super) fn new(
        clause: &CheckedHyperClause,
        max_states: u64,
        copy_generators: Option<&[Vec<usize>]>,
        cancel: &'r Cancel,
    ) -> Result<Self, AutomatonError> {
        let form = clause.form().ok_or(AutomatonError::Invariant {
            invariant: "a-temporal-product-has-a-checked-hyper-form",
        })?;
        let checked = clause.evaluator_view();
        Self::build(
            form,
            checked.formula(),
            checked.profile(),
            max_states,
            copy_generators,
            cancel,
        )
    }

    fn build(
        form: HyperForm,
        body: &CheckedFormula,
        profile: TemporalProfile,
        max_states: u64,
        copy_generators: Option<&[Vec<usize>]>,
        cancel: &'r Cancel,
    ) -> Result<Self, AutomatonError> {
        let strategy = match form {
            HyperForm::Universal => {
                let symmetry = copy_generators.map(|generators| AtomSymmetry { generators });
                let mut automaton =
                    translate_negation(body, profile, max_states, symmetry.as_ref())?;
                // The original run product reaches its pre-position state in
                // construction; max_states == 0 therefore refuses here.
                let initial = automaton.initial()?;
                Strategy::Runs { automaton, initial }
            }
            HyperForm::SingleExistential => {
                let mut automaton = translate_itself(body, profile, max_states)?;
                let initial = automaton.initial()?;
                Strategy::Runs { automaton, initial }
            }
            HyperForm::ForallExistsSafety => {
                let automaton = translate_body(body, profile, max_states)?;
                Strategy::Witness(Monitor::bad_prefix(automaton, max_states)?)
            }
            HyperForm::ProjectionAligned => {
                let automaton = translate_body(body, profile, max_states)?;
                Strategy::Projected(Monitor::bad_prefix(automaton, max_states)?)
            }
            HyperForm::StepRelation => {
                return Err(AutomatonError::Invariant {
                    invariant: "a-step-relation-has-no-property-automaton",
                });
            }
            HyperForm::Other { .. } => {
                return Err(AutomatonError::Invariant {
                    invariant: "an-unsupported-hyper-form-has-no-property-automaton",
                });
            }
        };
        Ok(Self {
            form,
            strategy,
            cancel,
        })
    }

    pub(super) fn form(&self) -> &HyperForm {
        &self.form
    }

    /// The exact borrowed request handle, for the caller's existing poll sites.
    pub(super) fn cancel(&self) -> &'r Cancel {
        self.cancel
    }

    /// State before joint position zero. Witness execution can have no viable
    /// initial state; that contributes no member to its native witness set.
    pub(super) fn initial(&mut self) -> Result<Option<StateId>, AutomatonError> {
        match &mut self.strategy {
            Strategy::Runs { initial, .. } => Ok(Some(*initial)),
            Strategy::Witness(monitor) => monitor.viable_initial(),
            Strategy::Projected(monitor) => monitor.initial().map(Some),
        }
    }

    /// Targets after reading one defined joint position, in native state order.
    ///
    /// For HP-2/5 an empty vector is the product's native Dead alternative.
    /// For HP-3 it contributes no witness member. HP-6 always returns one
    /// monitor state, including the rejecting state; the caller classifies it
    /// through projected_rejects before constructing native Property data.
    pub(super) fn next(
        &mut self,
        from: StateId,
        letter: Letter,
    ) -> Result<Vec<StateId>, AutomatonError> {
        match &mut self.strategy {
            Strategy::Runs { automaton, .. } => automaton.successors(from, letter),
            Strategy::Witness(monitor) => monitor.viable_successors(from, letter),
            Strategy::Projected(monitor) => monitor.step(from, letter).map(|state| vec![state]),
        }
    }

    pub(super) fn projected_rejects(&self, state: StateId) -> Result<bool, AutomatonError> {
        match &self.strategy {
            Strategy::Projected(monitor) => monitor.is_rejecting(state),
            Strategy::Runs { .. } | Strategy::Witness(_) => Err(AutomatonError::Invariant {
                invariant: "a-projected-property-uses-its-subset-monitor",
            }),
        }
    }

    /// The existing checker-owned semantic engine. No producer translation or
    /// monitor is returned or accepted by this strategy.
    pub(super) fn engine(&self) -> &PropertyAutomaton {
        match &self.strategy {
            Strategy::Runs { automaton, .. } => automaton,
            Strategy::Witness(monitor) | Strategy::Projected(monitor) => monitor.automaton(),
        }
    }

    pub(super) fn atoms(&self) -> &[FormulaNodeId] {
        self.engine().atoms()
    }

    pub(super) fn acceptance_set_count(&self) -> usize {
        self.engine().acceptance_set_count()
    }

    pub(super) fn is_accepting_in(&self, set: usize, state: StateId) -> bool {
        self.engine().is_accepting_in(set, state)
    }

    /// Existing product wire operation: encode the underlying property engine
    /// at this native address. In particular, the current projected-product
    /// route supplies its monitor address to this operation too. This method
    /// preserves that operation explicitly; it does not substitute a subset
    /// key or reinterpret the existing native product wire.
    pub(super) fn engine_key(
        &self,
        state: StateId,
        max_key_bytes: u64,
    ) -> Result<AutomatonStateKey, AutomatonError> {
        self.engine().state_key(state, max_key_bytes)
    }

    /// The same computed property key value for the caller's existing bounded
    /// product writer, avoiding another intermediate unbounded byte buffer.
    pub(super) fn engine_key_value(
        &self,
        state: StateId,
    ) -> Result<serde_json::Value, AutomatonError> {
        self.engine().state_key_value(state)
    }

    /// Structural subset members of a projected monitor, distinct from the
    /// original underlying-engine wire operation above. The caller must not
    /// silently replace that wire operation with these configurations.
    pub(super) fn projected_configurations(
        &self,
        state: StateId,
        max_key_bytes: u64,
    ) -> Result<Vec<Configuration>, AutomatonError> {
        match &self.strategy {
            Strategy::Projected(monitor) => monitor.configurations(state, max_key_bytes),
            Strategy::Runs { .. } | Strategy::Witness(_) => Err(AutomatonError::Invariant {
                invariant: "a-projected-property-uses-its-subset-monitor",
            }),
        }
    }

    pub(super) fn is_symmetric(&self) -> bool {
        self.engine().is_symmetric()
    }

    /// Copy swaps apply only to the universal product's negated-body engine.
    /// HP-3 and HP-6 retain their existing witness/subset ordering instead.
    pub(super) fn exchange(
        &mut self,
        from: StateId,
        generator: usize,
    ) -> Result<StateId, AutomatonError> {
        match &mut self.strategy {
            Strategy::Runs { automaton, .. } if self.form == HyperForm::Universal => {
                automaton.exchange(from, generator)
            }
            Strategy::Runs { .. } | Strategy::Witness(_) | Strategy::Projected(_) => {
                Err(AutomatonError::Invariant {
                    invariant: "copy-exchange-requires-a-universal-product",
                })
            }
        }
    }
}

#[cfg(test)]
#[path = "automaton/tests.rs"]
mod tests;
