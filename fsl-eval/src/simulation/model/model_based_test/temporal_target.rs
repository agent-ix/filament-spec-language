// SPDX-License-Identifier: AGPL-3.0-or-later
//! Temporal metadata for the single native trace oracle.

use super::*;
use filament_checked::model::temporal::{CheckedTemporalClause, FormulaNode, FormulaNodeId};
use fsl_package_read::ClauseBinder;
use ix_trace_rs::implements;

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
        bare: &fsl_package_read::BarePackage<'_>,
        claim: &OccurrenceKey,
        positions: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ModelBasedTestError> {
        let identity = claim.node();
        let clause_failure = |failure| ModelBasedTestError::PackageClause {
            node: identity.clone(),
            failure: Box::new(failure),
        };
        let projection_failure = |failure| ModelBasedTestError::PackageProjection {
            node: identity.clone(),
            failure: Box::new(failure),
        };
        let (clause, _) = input
            .temporal_run_clause_for_owner(bare, claim, positions, bounds, storage)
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
        Ok(Self::Package {
            clause: std::sync::Arc::new(clause),
            claim: std::sync::Arc::new(claim.clone()),
            capture_atoms: std::sync::Arc::new(capture_atoms),
        })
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
        ctx: &EvalContext<'_>,
    ) -> Result<super::super::ClauseLetters<'s, 'm>, super::super::LettersRefusal> {
        match self {
            Self::Source(node) => system.clause_letters(node, ctx),
            Self::Package { clause, claim, .. } => {
                system.package_clause_letters_for_use(clause, claim, ctx)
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
