// SPDX-License-Identifier: AGPL-3.0-or-later
//! The explicit explorer's owner-bound handoff to C6 settlement.

use std::borrow::Borrow;

use fsl_engine_kernel::model_check::runtime_contract::{
    StateStore, StoreError, StoreProductStateId,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError, ModelSystem};
use fsl_eval::simulation::ExpansionFailure;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::model_check::counterexample::{
    DiscoveryHistory, TemporalCounterexample, WitnessEnd, WitnessSelection,
};
use fsl_replay_base::model_check::item::CheckItem;
use fsl_replay_base::model_check::outcome::{BoundRuntimeOutcome, RuntimeOutcome};
use fsl_replay_base::model_check::refusal::ModelCheckRefusal;
use ix_trace_rs::implements;

/// A witness reconstruction failure from the issuing explicit explorer.
#[derive(Debug, thiserror::Error)]
pub enum ModelWitnessError {
    /// The requested endpoint is not the selected state in this history.
    #[error("witness selection does not belong to this discovery result")]
    ForeignSelection,
    /// The original store refused to lend a retained state or predecessor.
    #[error(transparent)]
    Store(#[from] StoreError),
    /// Cancellation, deadline or a named bound stopped reconstruction.
    #[error("witness construction stopped: {0:?}")]
    Stopped(StopRecord),
    /// The selected witness buffers could not be allocated.
    #[error("could not allocate the selected witness path: {0}")]
    Allocation(#[source] std::collections::TryReserveError),
    /// The reached-state depth and its predecessor chain disagree.
    #[error("the retained witness chain is inconsistent")]
    CorruptHistory,
    /// The checked witness could not be reconstructed.
    #[error(transparent)]
    Reconstruction(#[from] ModelCheckRefusal),
}

impl From<ModelKeyExpansionError> for ModelWitnessError {
    fn from(error: ModelKeyExpansionError) -> Self {
        match error {
            ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop))
            | ModelKeyExpansionError::Expansion(ExpansionFailure::Stopped(stop)) => {
                Self::Stopped(stop)
            }
            ModelKeyExpansionError::Key(error) => ModelCheckRefusal::KeyConstruction(error).into(),
            ModelKeyExpansionError::Expansion(error) => {
                ModelCheckRefusal::StateUnobservable(error).into()
            }
        }
    }
}

type LiftWitness<'h> = dyn Fn() -> Result<TemporalCounterexample, ModelWitnessError> + 'h;

/// The explorer's loan of one selected finite predecessor history. It keeps
/// the exact store available until the selected witness has been reconstructed.
/// Only the explorer can construct this loan.
pub struct ModelDiscoveryHistory<'h> {
    selected: StoreProductStateId,
    lift: Box<LiftWitness<'h>>,
}

/// An endpoint that can only reconstruct through its issuing model history.
pub type ModelWitnessEnd<'end, 'history> = WitnessEnd<'end, ModelDiscoveryHistory<'history>>;

impl<'h> ModelDiscoveryHistory<'h> {
    pub(super) fn for_selected_state<K, S>(
        store: impl Borrow<S> + 'h,
        selected: StoreProductStateId,
        lift: impl Fn(&S, StoreProductStateId) -> Result<TemporalCounterexample, ModelWitnessError> + 'h,
    ) -> Result<Self, ModelWitnessError>
    where
        S: StateStore<K> + 'h,
    {
        store.borrow().with_predecessor(selected, |_| ())?;
        Ok(Self {
            selected,
            lift: Box::new(move || lift(store.borrow(), selected)),
        })
    }

    /// Issue the selected endpoint from this history.
    #[implements("FR-127-AC-22")]
    pub fn selected_end(&self) -> Result<ModelWitnessEnd<'_, 'h>, ModelWitnessError> {
        self.select(WitnessSelection::State(self.selected))
    }
}

impl DiscoveryHistory for ModelDiscoveryHistory<'_> {
    type State = StoreProductStateId;
    type Edge = StoreProductStateId;
    type Error = ModelWitnessError;

    fn validate_end(
        &self,
        selection: &WitnessSelection<Self::State, Self::Edge>,
    ) -> Result<(), Self::Error> {
        match selection {
            WitnessSelection::State(state) if *state == self.selected => Ok(()),
            _ => Err(ModelWitnessError::ForeignSelection),
        }
    }

    fn reconstruct(end: ModelWitnessEnd<'_, '_>) -> Result<TemporalCounterexample, Self::Error> {
        let (history, _) = end.into_parts();
        (history.lift)()
    }
}

/// An explicit result issued for the original subject, checked claim and
/// admitted runtime. Concrete findings can retain the issuing history along
/// with the owned witness reconstructed from it.
pub struct ModelBoundOutcome<'a> {
    subject: ModelSubject<'a>,
    claim: Option<CheckItem<'a>>,
    system: ModelSystem<'a>,
    outcome: RuntimeOutcome,
    history: Option<ModelDiscoveryHistory<'a>>,
}

impl<'a> ModelBoundOutcome<'a> {
    pub(super) fn from_exploration(
        subject: ModelSubject<'a>,
        claim: Option<CheckItem<'a>>,
        system: ModelSystem<'a>,
        outcome: RuntimeOutcome,
        history: Option<ModelDiscoveryHistory<'a>>,
    ) -> Self {
        Self {
            subject,
            claim,
            system,
            outcome,
            history,
        }
    }

    /// Borrow the actual runtime that produced the bound result.
    pub fn system(&self) -> &ModelSystem<'a> {
        &self.system
    }

    /// Borrow the explorer's selected history, when the result carries one.
    pub fn history(&self) -> Option<&ModelDiscoveryHistory<'a>> {
        self.history.as_ref()
    }

    /// Consume the result with its original subject, claim and runtime.
    /// Use [`Self::with_parts`] when settlement needs the issuing history.
    pub fn into_parts(
        self,
    ) -> (
        ModelSubject<'a>,
        Option<CheckItem<'a>>,
        ModelSystem<'a>,
        RuntimeOutcome,
    ) {
        (self.subject, self.claim, self.system, self.outcome)
    }

    /// Settle while the issuing history remains alive. The loan cannot
    /// escape the callback or be attached to a different result.
    #[implements("FR-127-AC-22")]
    pub fn with_parts<R>(
        self,
        settle: impl FnOnce(
            ModelSubject<'a>,
            Option<CheckItem<'a>>,
            ModelSystem<'a>,
            RuntimeOutcome,
            Option<&ModelDiscoveryHistory<'a>>,
        ) -> R,
    ) -> R {
        settle(
            self.subject,
            self.claim,
            self.system,
            self.outcome,
            self.history.as_ref(),
        )
    }
}

impl<'a> BoundRuntimeOutcome for ModelBoundOutcome<'a> {
    type Subject = ModelSubject<'a>;
    type Claim = Option<CheckItem<'a>>;

    fn subject(&self) -> &Self::Subject {
        &self.subject
    }

    fn claim(&self) -> &Self::Claim {
        &self.claim
    }

    fn outcome(&self) -> &RuntimeOutcome {
        &self.outcome
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_engine_kernel::model_check::runtime_contract::Insertion;
    use fsl_engine_kernel::model_check::store::ExactStateStore;
    use fsl_replay_base::model_check::counterexample::CounterexampleKind;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-127-AC-22", "FR-1097-AC-8")]
    fn bound_model_outcome_selected_end_reconstructs_only_through_its_issuing_store() {
        let mut owner = ExactStateStore::new(1);
        let mut foreign = ExactStateStore::new(1);
        let Insertion::New(selected) = owner
            .discover_root("same", || Ok(String::from("same")))
            .unwrap()
        else {
            panic!("the root must publish");
        };
        let Insertion::New(other) = foreign
            .discover_root("same", || Ok(String::from("same")))
            .unwrap()
        else {
            panic!("the foreign root must publish");
        };
        let history = ModelDiscoveryHistory::for_selected_state::<String, ExactStateStore<String>>(
            owner,
            selected,
            |store, id| {
                let ordinal = store
                    .with_predecessor(id, |predecessor| predecessor.root_ordinal().unwrap())?;
                Ok(TemporalCounterexample {
                    initial_state: usize::try_from(ordinal.0).unwrap(),
                    prefix: Vec::new(),
                    over_binding: None,
                    fairness: Vec::new(),
                    kind: CounterexampleKind::Formula,
                    lasso: None,
                    blocked: Vec::new(),
                    refinement: None,
                    final_delay: None,
                    closure_stutters: Vec::new(),
                })
            },
        )
        .unwrap();
        assert!(matches!(
            history.select(WitnessSelection::State(other)),
            Err(ModelWitnessError::ForeignSelection)
        ));
        assert!(matches!(
            ModelDiscoveryHistory::for_selected_state::<String, ExactStateStore<String>>(
                &foreign,
                selected,
                |_, _| unreachable!()
            ),
            Err(ModelWitnessError::Store(_))
        ));
        let witness = history.selected_end().unwrap().reconstruct().unwrap();
        assert_eq!(witness.initial_state, 0);
        assert!(witness.prefix.is_empty());
    }
}
