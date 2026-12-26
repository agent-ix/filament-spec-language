// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-962: FR-489's claim-form tie rule, applied while an unnamed item's
//! candidates are computed, before the item reaches the negotiator.
//!
//! The linked set ties by design on `operation-contract`: EN-1 and
//! `contract-checker` both advertise it. The rule reads only the claim's form
//! and whether a model subject is named, so the narrowed set is a function of
//! the item and the registry. Any other multi-candidate set stays whole, and
//! negotiation settles it `ambiguous-backend`.

use filament_checked::model::capability::Capability;
use filament_exact::Stop;
use fsl_foundation::exec::Exec;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_engine_kernel::contract_selection::select_contract;
use fsl_foundation::BackendId;
use fsl_package::CheckedPackage;
use fsl_replay_base::proof_result::claim_forms::ContractForm;
use fsl_route::CandidateOutcome;

use fsl_engine_kernel::engine_kernel::manifest_ids::CONTRACT_BACKEND_ID;

/// `candidates` of the item of `kind` at `claim`, narrowed to the one
/// provider FR-489's rule selects when a row decides the item: the item
/// names no backend, its kind is `operation-contract`, and its matching set
/// is exactly EN-1 and `contract-checker`. EN-1 then decides an `invariant`
/// state clause of a request naming a model subject; `contract-checker`
/// decides one with no model subject, an operation's `pre` or `post`
/// contract and a frame obligation. EN-1 is first excluded from the set of
/// any item that is not such an invariant (FR-962,
/// [`fsl_route::tie::exclude_en1`]). Every other set is returned whole.
///
/// # Errors
///
/// The kernel stop that interrupted the contract selection under the route's bounds
/// and storage; the set is then not narrowed.
pub fn resolve_tie(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    kind: Capability,
    named: Option<&BackendId>,
    model_subject: bool,
    candidates: CandidateOutcome,
    exec: &Exec<'_>,
) -> Result<CandidateOutcome, Stop> {
    if named.is_some() {
        return Ok(candidates);
    }
    if kind == Capability::Schedulability {
        return Ok(narrow_task_product_default(candidates));
    }
    if kind != Capability::OperationContract {
        return Ok(candidates);
    }
    let form = select_contract(package, claim, exec.bounds(), exec.storage().budget())?
        .map(|contract| contract.form());
    let invariant_over_model = model_subject && matches!(form, Ok(ContractForm::Invariant));
    let candidates = fsl_route::tie::exclude_en1(candidates, kind, named, invariant_over_model);
    let CandidateOutcome::Candidates(set) = &candidates else {
        return Ok(candidates);
    };
    let mut members: Vec<&str> = set
        .candidates()
        .iter()
        .map(|candidate| candidate.id().as_str())
        .collect();
    members.sort_unstable();
    let mut tied = [CONTRACT_BACKEND_ID, fsl_route::tie::EN1];
    tied.sort_unstable();
    if members != tied {
        return Ok(candidates);
    }
    let selected = match form {
        Ok(ContractForm::Invariant) if model_subject => fsl_route::tie::EN1,
        Ok(ContractForm::Invariant | ContractForm::Clause | ContractForm::Frame) => {
            CONTRACT_BACKEND_ID
        }
        _ => return Ok(candidates),
    };
    Ok(match set.narrowed_to(&BackendId::new(selected)) {
        Some(narrowed) => CandidateOutcome::Candidates(narrowed),
        None => candidates,
    })
}

/// FR-962: among exactly EN-6 and EN-7, an unnamed schedulability item
/// selects EN-7. Additional matching registrations leave the tie untouched.
pub fn narrow_task_product_default(candidates: CandidateOutcome) -> CandidateOutcome {
    let CandidateOutcome::Candidates(set) = &candidates else {
        return candidates;
    };
    let mut members: Vec<&str> = set
        .candidates()
        .iter()
        .map(|candidate| candidate.id().as_str())
        .collect();
    members.sort_unstable();
    let mut tied = [
        crate::zone_check::manifest::BACKEND_ID,
        crate::schedulability::manifest::BACKEND_ID,
    ];
    tied.sort_unstable();
    if members != tied {
        return candidates;
    }
    match set.narrowed_to(&BackendId::new(crate::schedulability::manifest::BACKEND_ID)) {
        Some(narrowed) => CandidateOutcome::Candidates(narrowed),
        None => candidates,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, Registry};

    #[test]
    fn task_product_default_narrows_only_the_two_engine_set() {
        let mut registry = Registry::new();
        for backend in [
            crate::zone_check::manifest::BACKEND_ID,
            crate::schedulability::manifest::BACKEND_ID,
        ] {
            registry
                .register(
                    BackendDescriptor::new(
                        Candidate::new(BackendId::new(backend)),
                        ProviderOrigin::Linked,
                        fsl_route::ProviderParty::FirstParty,
                        [(Capability::Schedulability, Mode::Unbounded)],
                        None,
                        None,
                    )
                    .expect("descriptor registers"),
                )
                .expect("backend registers");
        }
        let narrowed =
            narrow_task_product_default(registry.candidates(Capability::Schedulability, None));
        let CandidateOutcome::Candidates(set) = narrowed else {
            panic!("a candidate set");
        };
        assert_eq!(
            set.candidates()
                .iter()
                .map(|candidate| candidate.id().as_str())
                .collect::<Vec<_>>(),
            [crate::schedulability::manifest::BACKEND_ID]
        );
    }
}
