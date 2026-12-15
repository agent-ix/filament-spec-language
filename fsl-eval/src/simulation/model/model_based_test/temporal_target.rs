// SPDX-License-Identifier: AGPL-3.0-or-later
//! Temporal metadata for the single native trace oracle.

use super::*;
use ix_trace_rs::implements;
use filament_checked::model::temporal::{CheckedTemporalClause, FormulaNode, FormulaNodeId};
use fsl_package_read::analysis_view::AnalysisView;
use fsl_package_read::ClauseBinder;

#[derive(Clone)]
pub(super) enum TemporalTarget<'a> {
    Source(&'a CheckedTemporalClauseNode),
    Package {
        clause: std::sync::Arc<CheckedTemporalClause>,
        claim: std::sync::Arc<OccurrenceKey>,
        capture_atoms: std::sync::Arc<std::collections::BTreeSet<usize>>,
    },
}

impl<'a> TemporalTarget<'a> {
    #[implements("FR-1039-AC-20", "FR-752-AC-26")]
    pub(super) fn prepare_package(
        input: &super::super::PackageModelInput<'_>,
        identity: &NodeKey,
        positions: u64,
    ) -> Result<Option<Self>, ModelBasedTestError> {
        let bare = input.package();
        let Some(row) = bare
            .clause_names()
            .iter()
            .find(|row| bare.node_key(&row.declaration).as_ref() == Some(identity))
        else {
            return Ok(None);
        };
        let claim = OccurrenceKey::new(
            identity.clone(),
            filament_exact::Origin::new(filament_exact::Role::new("claim"), row.occurrence),
        );
        let clause_failure = |failure| ModelBasedTestError::PackageClause {
            node: identity.clone(),
            failure: Box::new(failure),
        };
        let projection_failure = |failure| ModelBasedTestError::PackageProjection {
            node: identity.clone(),
            failure: Box::new(failure),
        };
        let (clause, _) = input
            .temporal_run_clause_with_source(&claim, positions)
            .map_err(clause_failure)?;
        let mut capture_atoms = std::collections::BTreeSet::new();
        if !clause.captures().is_empty() {
            let model = input.input();
            let (original, _) = model.reference_budget().ok_or_else(|| {
                clause_failure(super::super::PendingClauseForm::BudgetUnavailable)
            })?;
            let mut budget = original.lock().map_err(|original| {
                ModelBasedTestError::Fault(super::super::input::poisoned_input_lock(
                    "reference-budget",
                    original,
                ))
            })?;
            for (position, node) in clause.formula().nodes().iter().enumerate() {
                let reads = match node {
                    FormulaNode::Holds => bare
                        .project_holds_for_use(&claim, position, &mut budget)
                        .map_err(projection_failure)?
                        .binders()
                        .iter()
                        .any(|(_, binder)| matches!(binder, ClauseBinder::Capture(_))),
                    FormulaNode::Aggregate => {
                        use filament_contract_model::CheckedUseLocationSlot as Slot;
                        let ordinal = u64::try_from(position).map_err(|original| {
                            ModelBasedTestError::Fault(
                                filament_semantic_value::catalog::InternalFault::new(
                                    "model-based-test",
                                    "temporal-position-fits-counter",
                                )
                                .with_named(vec![
                                    ("position", position.to_string()),
                                    ("source", original.to_string()),
                                ]),
                            )
                        })?;
                        let mut reads = false;
                        for slot in [
                            Slot::AggregateThreshold {
                                formula_ordinal: ordinal,
                            },
                            Slot::AggregateValue {
                                formula_ordinal: ordinal,
                            },
                            Slot::AggregateFilter {
                                formula_ordinal: ordinal,
                            },
                            Slot::AggregatePredicate {
                                formula_ordinal: ordinal,
                            },
                        ] {
                            if let Some(term) = bare
                                .project_aggregate_component_for_use(&claim, &slot, &mut budget)
                                .map_err(projection_failure)?
                            {
                                reads |= term
                                    .binders()
                                    .iter()
                                    .any(|(_, binder)| matches!(binder, ClauseBinder::Capture(_)));
                            }
                        }
                        reads
                    }
                    _ => false,
                };
                if reads {
                    capture_atoms.insert(position);
                }
            }
        }
        Ok(Some(Self::Package {
            clause: std::sync::Arc::new(clause),
            claim: std::sync::Arc::new(claim),
            capture_atoms: std::sync::Arc::new(capture_atoms),
        }))
    }

    pub(super) fn clause(&self) -> &CheckedTemporalClause {
        match self {
            Self::Source(node) => node.clause(),
            Self::Package { clause, .. } => clause,
        }
    }

    #[implements("FR-1039-AC-20")]
    pub(super) fn letters<'s, 'm>(
        &'s self,
        system: &'s ModelSystem<'m>,
    ) -> Result<super::super::ClauseLetters<'s, 'm>, super::super::LettersRefusal> {
        match self {
            Self::Source(node) => system.clause_letters(node),
            Self::Package { clause, claim, .. } => {
                system.package_clause_letters_for_use(clause, claim)
            }
        }
    }

    pub(super) fn reads_captures(&self, atom: FormulaNodeId) -> bool {
        match self {
            Self::Source(node) => node.atom_reads_captures(atom),
            Self::Package { capture_atoms, .. } => capture_atoms.contains(&atom.index()),
        }
    }
}
