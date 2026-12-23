// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent operation-contract case derivation (FSpec FR-485).
//!
//! The arm enumerates the cases of its claim; each case is evaluated by the
//! one native contract walk replay also reads
//! ([`fsl_replay_certificate_check::contract_check::evaluate_contract_case`]).

use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{DeclaredStates, ModelSimState, ModelSystem};
use fsl_eval::simulation::ExpansionFailure;
use fsl_package::CheckedPackage;
use fsl_replay_base::contract_check::vocabulary::{
    CaseVerdict, ContractCase, ContractClaim, ContractCounterexample,
    ContractCounterexampleDocument, ContractRefusal, ContractSubject, ContractTargetData,
};
use fsl_replay_base::outcome::counterexample::CounterexampleWireError;
use fsl_replay_base::proof_result::claim_forms::{ContractCheckUnsupported, ContractForm};
use fsl_replay_certificate_check::contract_check::{
    contract_target_document, contract_target_new, evaluate_contract_case, ContractCheckError,
};
use ix_trace_rs::implements;

/// Producer-owned enumeration and evaluation of a contract claim.
pub struct ContractTarget<'s, 'a>(pub ContractTargetData<'s, 'a>);

impl<'s, 'a> std::ops::Deref for ContractTarget<'s, 'a> {
    type Target = ContractTargetData<'s, 'a>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

fn fault(invariant: &'static str) -> InternalFault {
    InternalFault::new("contract-check", invariant)
}

impl<'s, 'a> ContractTarget<'s, 'a> {
    /// The target of `claim` over `package`'s concrete system.
    ///
    /// # Errors
    ///
    /// A stop of the caller's route, carried, and a fault when `concrete`
    /// was not admitted from `package`.
    #[implements("FSpec-FR-485-AC-2")]
    pub fn new(
        claim: ContractClaim,
        package: &'s CheckedPackage,
        concrete: &'s ModelSystem<'a>,
        abstract_system: Option<&'s ModelSystem<'a>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Result<Self, ContractCheckUnsupported>, ContractCheckError> {
        if !concrete
            .input()
            .source_package()
            .is_some_and(|owner| std::ptr::eq(owner, package))
        {
            return Err(fault("contract-input-owner-is-admitted").into());
        }
        Self::from_input(claim, concrete, abstract_system, ctx)
    }

    /// Derive the target from the concrete system's original source or package input.
    #[implements("FR-940-AC-28")]
    pub(crate) fn from_input(
        claim: ContractClaim,
        concrete: &'s ModelSystem<'a>,
        abstract_system: Option<&'s ModelSystem<'a>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Result<Self, ContractCheckUnsupported>, ContractCheckError> {
        Ok(contract_target_new(
            claim,
            concrete.input().source_package(),
            concrete,
            abstract_system,
            ctx,
        )?
        .map(Self))
    }

    /// The FR-286 wire spelling of `counterexample`.
    ///
    /// # Errors
    ///
    /// [`CounterexampleWireError`] when the document has no spelling.
    pub fn wire(
        &self,
        counterexample: &ContractCounterexample,
        ctx: &EvalContext<'_>,
    ) -> Result<serde_json::Value, CounterexampleWireError> {
        serde_json::to_value(self.document(counterexample, ctx)?)
            .map_err(|_| CounterexampleWireError::Unspelled("contract counterexample"))
    }

    /// `counterexample` as its FSpec FR-485 document.
    ///
    /// # Errors
    ///
    /// [`CounterexampleWireError`] when a node, state or value has no
    /// encoding.
    #[implements("FR-940-AC-28")]
    pub fn document(
        &self,
        counterexample: &ContractCounterexample,
        ctx: &EvalContext<'_>,
    ) -> Result<ContractCounterexampleDocument, CounterexampleWireError> {
        contract_target_document(&self.0, counterexample, ctx)
    }

    /// The claim's contract form.
    pub fn form(&self) -> ContractForm {
        self.claim.form
    }

    /// The claim's `{node, occurrence}`.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.claim.claim
    }

    /// The initial-state cases the claim reads: none unless it is an
    /// invariant or a simulation's initial row.
    ///
    /// # Errors
    ///
    /// The [`ExpansionFailure`] that stopped building the initial states.
    #[implements("FSpec-FR-485-AC-2")]
    pub fn initial_cases(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<impl Iterator<Item = ContractCase> + 's, ExpansionFailure> {
        let reads = match &self.claim.target {
            ContractSubject::Invariant { .. } => true,
            ContractSubject::Simulation { row, .. } => row.is_none(),
            _ => false,
        };
        let concrete: &'s ModelSystem<'a> = self.0.concrete;
        let states: &'s [ModelSimState] = if reads {
            concrete.initial_states(ctx)?
        } else {
            &[]
        };
        Ok(states
            .iter()
            .enumerate()
            .map(|(index, state)| ContractCase::Initial(index, state.clone())))
    }

    /// The declared pre-states the claim reads, built one at a time under
    /// the caller's route; `None` for a simulation's initial row.
    ///
    /// # Errors
    ///
    /// [`ContractRefusal::Unsupported`] when a declared field has no finite
    /// enumeration; a stop of the route before the enumeration began is
    /// carried as [`ContractRefusal::Expansion`].
    #[implements("FSpec-FR-485-AC-2")]
    pub fn declared_cases(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<DeclaredStates<'s, 'a>>, ContractRefusal> {
        if matches!(
            self.claim.target,
            ContractSubject::Simulation { row: None, .. }
        ) {
            return Ok(None);
        }
        let form = self.form();
        self.concrete
            .declared_states(ctx)
            .map(Some)
            .map_err(|refusal| {
                use fsl_eval::simulation::model::DeclaredStatesRefusal as Refusal;
                let reason = match refusal {
                    Refusal::Relationship => ContractCheckUnsupported::RelationshipState,
                    Refusal::ClockMember => ContractCheckUnsupported::ClockMember,
                    Refusal::Field { .. } => ContractCheckUnsupported::FieldDomain,
                    Refusal::Stopped(stop) => return ContractRefusal::Expansion(stop),
                };
                ContractRefusal::Unsupported(form, reason)
            })
    }

    /// The verdict at `case`. A stop of the route is the case's
    /// [`CaseVerdict::Stopped`], never a verdict about the claim.
    ///
    /// # Errors
    ///
    /// A broken invariant of the evaluator.
    #[implements("FSpec-FR-485-AC-2")]
    pub fn evaluate(
        &self,
        case: &ContractCase,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CaseVerdict, InternalFault> {
        match evaluate_contract_case(&self.0, case, ctx) {
            Ok(verdict) => Ok(verdict),
            Err(ContractCheckError::Expansion(stop))
                if stop.allocation_requested().is_none() && stop.is_internal_failure() =>
            {
                Err(fault("contract-evaluation-invariant"))
            }
            Err(ContractCheckError::Expansion(stop)) => Ok(CaseVerdict::Stopped(stop)),
            Err(ContractCheckError::Fault(fault)) => Err(fault),
        }
    }
}
