// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent temporal hyper-product execution used by certificate checking.
//!
//! The admitted request, actual checked source/package and model systems stay
//! with their existing owners. These private engines recompute product moves;
//! native product-state, transition and reconstruction types hold only data.

mod copy;
mod joint;
mod key;
mod permutation;
mod projected;
pub(crate) mod reader;
mod reconstruction;
pub(crate) mod replay;
mod runs;
mod witness;

use super::ProductClosureRefusal;
use crate::certificate::automaton::PropertyAutomaton;
use crate::certificate::resources::CheckerResourceRefusal;
use crate::{IncompleteCause, ModelCheckLimit, ModelCheckLimits};
use filament_checked::model::hyper::CopyGroup;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, ScalarLimits};
use fsl_eval::automaton::AutomatonError;
use fsl_eval::hyper::{
    Halt, HyperFinding, HyperKey, HyperReconstruction, HyperState, HyperTransition,
    ParameterBinding,
};
use fsl_eval::simulation::model::{ModelRestoreError, ModelSimState, ModelSystem};
use fsl_eval::simulation::{
    Expansion, ExpansionStop, OfferedReductions, Permutation, SymmetryGroup, TransitionSystem,
};
use fsl_semantics::check::{CheckedHyperClause, HyperForm};
use reader::Reader;
use std::cell::Ref;

/// One first-cause channel for semantic and resource stops. Native semantic
/// payloads retain their owner; a resource cause cannot become disagreement.
pub(super) enum EngineHalt {
    Semantic(Halt),
    Resources(CheckerResourceRefusal),
}

pub(super) enum Engine<'r, 's> {
    Runs(runs::Runs<'r, 's>),
    Witness(witness::Witness<'r, 's>),
    Projected(projected::Projected<'r, 's>),
}

impl<'r, 's> Engine<'r, 's> {
    pub(super) fn new(
        clause: &CheckedHyperClause,
        systems: Vec<&'r ModelSystem<'s>>,
        instance: &'r [ParameterBinding],
        reader: &'r Reader<'r, 's>,
        limits: &ModelCheckLimits,
        meter: ScalarLimits,
        cancel: &'r Cancel,
        copy_group: Option<&CopyGroup>,
        key_generators: Vec<Permutation>,
        constraint: Option<&'r str>,
    ) -> Result<Self, ProductClosureRefusal> {
        let result = match clause.form() {
            Some(HyperForm::Universal | HyperForm::SingleExistential) => {
                let checked = clause.evaluator_view();
                let copy = copy_group.map(|group| {
                    copy::CopyAction::new(checked.quantifiers().iter().map(|q| q.variable()), group)
                });
                runs::Runs::new(
                    clause,
                    systems,
                    instance,
                    reader,
                    limits.max_automaton_states,
                    meter,
                    cancel,
                    copy,
                    key_generators,
                    constraint,
                )
                .map(Self::Runs)
            }
            Some(HyperForm::ForallExistsSafety) => witness::Witness::new(
                clause,
                systems,
                instance,
                reader,
                limits.max_automaton_states,
                limits.max_witness_set,
                meter,
                cancel,
            )
            .map(Self::Witness),
            Some(HyperForm::ProjectionAligned) => projected::Projected::new(
                clause,
                systems,
                instance,
                reader,
                limits.max_automaton_states,
                meter,
                cancel,
            )
            .map(Self::Projected),
            Some(HyperForm::StepRelation | HyperForm::Other { .. }) | None => {
                return Err(ProductClosureRefusal::Input("form"))
            }
        };
        result.map_err(|error| match error {
            AutomatonError::StateLimit { limit } => {
                ProductClosureRefusal::Stopped(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::MaxAutomatonStates,
                    value: limit,
                    required: None,
                })
            }
            _ => ProductClosureRefusal::Recompute("automaton"),
        })
    }

    pub(super) fn start(&mut self) -> Result<(), ExpansionStop> {
        match self {
            Self::Runs(p) => p.start(),
            Self::Witness(p) => p.start(),
            Self::Projected(p) => p.start(),
        }
    }

    /// Check before admitting a vertex/key or minting evidence, including
    /// after an infallible trait operation which recorded a typed stop.
    pub(super) fn check_halt(&self) -> Result<(), ExpansionStop> {
        match self {
            Self::Runs(product) => product.check_halt(),
            Self::Witness(product) => product.check_halt(),
            Self::Projected(product) => product.check_halt(),
        }
    }

    fn initial_states(&self) -> &[HyperState] {
        match self {
            Self::Runs(p) => p.initial_states(),
            Self::Witness(p) => p.initial_states(),
            Self::Projected(p) => p.initial_states(),
        }
    }

    pub(super) fn model_systems(&self) -> &[&'r ModelSystem<'s>] {
        match self {
            Self::Runs(p) => p.model_systems(),
            Self::Witness(p) => p.model_systems(),
            Self::Projected(p) => p.model_systems(),
        }
    }

    pub(super) fn automaton(&self) -> Ref<'_, PropertyAutomaton> {
        match self {
            Self::Runs(p) => p.automaton(),
            Self::Witness(p) => p.automaton(),
            Self::Projected(p) => p.automaton(),
        }
    }

    pub(super) fn take_halt(&self) -> Option<EngineHalt> {
        match self {
            Self::Runs(p) => p.take_halt(),
            Self::Witness(p) => p.take_halt(),
            Self::Projected(p) => p.take_halt(),
        }
    }

    pub(super) fn swaps_copies(&self) -> bool {
        matches!(self,Self::Runs(p) if p.swaps_copies())
    }
    pub(super) fn boundary_states(&self) -> u64 {
        match self {
            Self::Runs(p) => p.boundary_states(),
            Self::Witness(_) | Self::Projected(_) => 0,
        }
    }
    pub(super) fn concrete_atom(
        &self,
        atom: FormulaNodeId,
        positions: &[usize],
    ) -> Option<FormulaNodeId> {
        match self {
            Self::Runs(p) => p.concrete_atom(atom, positions),
            Self::Witness(_) | Self::Projected(_) => Some(atom),
        }
    }

    pub(super) fn reconstruction_data(
        &self,
        state: &HyperState,
    ) -> Result<HyperReconstruction, quire_canonical::Error> {
        reconstruction::capture(self.model_systems(), state)
    }

    pub(super) fn restore_reconstruction(
        &self,
        record: &HyperReconstruction,
    ) -> Result<HyperState, ModelRestoreError> {
        match self {
            Self::Runs(p) => {
                reconstruction::restore(record, p.model_systems(), &p.automaton.borrow())
            }
            Self::Witness(p) => p.restore(record),
            Self::Projected(p) => p.restore(record),
        }
    }
}

impl TransitionSystem for Engine<'_, '_> {
    type State = HyperState;
    type TransitionId = HyperTransition;
    type Key = HyperKey;
    type Finding = HyperFinding;
    type InitialError = std::convert::Infallible;

    fn initial_iter(&self) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
        self.initial_states().iter().cloned().map(Ok)
    }

    fn key(&self, state: &HyperState) -> HyperKey {
        match self {
            Self::Runs(p) => p.key(state),
            Self::Witness(p) => p.key(state),
            Self::Projected(p) => p.key(state),
        }
    }

    fn successors(
        &self,
        state: &HyperState,
    ) -> Result<Expansion<HyperTransition, HyperState, HyperFinding>, ExpansionStop> {
        match self {
            Self::Runs(p) => p.successors(state),
            Self::Witness(p) => p.successors(state),
            Self::Projected(p) => p.successors(state),
        }
    }

    fn offered_reductions(&self) -> OfferedReductions {
        match self {
            Self::Runs(p) => p.offered_reductions(),
            Self::Witness(_) | Self::Projected(_) => OfferedReductions::NONE,
        }
    }

    fn canonical(
        &self,
        state: &HyperState,
        group: &SymmetryGroup,
    ) -> Option<Result<(HyperState, Permutation), ExpansionStop>> {
        match self {
            Self::Runs(p) => p.canonical(state, group),
            Self::Witness(_) | Self::Projected(_) => None,
        }
    }
}
