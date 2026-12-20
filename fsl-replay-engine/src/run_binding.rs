// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original source and admitted-package identity retained by a clause run.

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_replay_spine::spine::clause_request::ClauseRunSelection;
use ix_trace_rs::implements;

/// FR-267 "Run identity wire": what a run binds its report to.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RunBinding {
    /// The compiled package's `{name, lock}` identity.
    pub package_id: filament_contract_model::ContractSourceV1,
    /// The claim occurrence of the selected state or temporal clause.
    pub claim: Option<OccurrenceKey>,
}

impl RunBinding {
    /// The binding of a run of the temporal clause `name` over the admitted
    /// `package`: its `{name, lock}` identity and, when it has a clause-name
    /// row for `name`, that row's claim. `None` when the row's declaration is
    /// no keyed clause node, which an admitted package does not hold.
    #[implements("FR-267-AC-42")]
    pub fn of_admitted(
        package: &filament_contract_model::CheckedPackageV2,
        name: &str,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<Self>, filament_exact::Stop> {
        let row = package
            .temporal_clause_names()
            .unwrap_or_default()
            .iter()
            .find(|row| *row.name == *name);
        let claim = match row {
            Some(row) => {
                let Ok(view) = fsl_package::checked_views::temporal_subject(
                    package,
                    &row.declaration,
                    bounds,
                    storage,
                )?
                else {
                    return Ok(None);
                };
                let Some(key) = view.declaration_key(bounds, storage)? else {
                    return Ok(None);
                };
                let role = filament_exact::Role::construct("claim".to_owned(), bounds, storage)?;
                Some(OccurrenceKey::new(
                    key,
                    filament_exact::Origin::construct(role, row.occurrence, bounds, storage)?,
                ))
            }
            None => None,
        };
        Ok(Some(Self {
            package_id: filament_contract_model::ContractSourceV1 {
                name: package.name().into(),
                lock: package.lock().clone(),
            },
            claim,
        }))
    }

    /// The binding of a run that selects no clause node (a function claim):
    /// the admitted `package`'s `{name, lock}` identity and no claim.
    #[implements("FR-267-AC-38")]
    pub fn of_admitted_package(package: &filament_contract_model::CheckedPackageV2) -> Self {
        Self {
            package_id: filament_contract_model::ContractSourceV1 {
                name: package.name().into(),
                lock: package.lock().clone(),
            },
            claim: None,
        }
    }

    /// The binding of a run of the state clause the admitted `package` names
    /// by `identity` and `claim`: its `{name, lock}` identity and that claim.
    #[implements("FR-267-AC-38")]
    pub fn of_admitted_state_clause(
        package: &filament_contract_model::CheckedPackageV2,
        identity: &filament_exact::NodeKey,
        claim: &filament_exact::Origin,
    ) -> Self {
        Self {
            package_id: filament_contract_model::ContractSourceV1 {
                name: package.name().into(),
                lock: package.lock().clone(),
            },
            claim: Some(OccurrenceKey::new(identity.clone(), claim.clone())),
        }
    }

    /// The binding of a run of `selection` over the compiled `package`,
    /// emitted as `emitted`.
    #[implements("FR-267-AC-38", "FR-267-AC-39")]
    pub fn of(
        package: &fsl_package::CheckedPackage,
        emitted: &fsl_package_base::EmittedPackage,
        selection: &ClauseRunSelection,
    ) -> Box<Self> {
        let claim = match selection {
            ClauseRunSelection::Clause(selection)
            | ClauseRunSelection::ClauseWithPath { selection, .. } => package
                .checked()
                .state_clause(&selection.name)
                .map(|clause| {
                    OccurrenceKey::new(clause.identity().clone(), clause.claim().clone())
                }),
            ClauseRunSelection::Temporal { name, .. }
            | ClauseRunSelection::SampledTemporal { name, .. } => temporal_claim(package, name),
            ClauseRunSelection::Function { .. }
            | ClauseRunSelection::CanonicalFunction { .. }
            | ClauseRunSelection::Frame { .. } => None,
        };
        Box::new(Self {
            package_id: emitted.identity().clone(),
            claim,
        })
    }
}

/// The claim occurrence of the temporal clause `name`, when `package`
/// declares one.
#[implements("FR-267-AC-38")]
pub fn temporal_claim(package: &fsl_package::CheckedPackage, name: &str) -> Option<OccurrenceKey> {
    package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
        .map(|node| OccurrenceKey::new(node.identity().clone(), node.claim().clone()))
}
