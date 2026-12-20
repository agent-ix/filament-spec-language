// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original admitted-package occurrence, source attribution and native refusal mapping.

use super::PackageSelectionNotRead;
use filament_checked::model::temporal::{CheckedTemporalClause, FormulaNode, FormulaNodeId};
use filament_exact::NodeKey;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::{Source, SourceIdentity, Span};
use fsl_package::occurrence_source::{OccurrenceSourceRefusal, UseSourceRefusal};
use fsl_replay_spine::spine::call::RunRefusal;
use fsl_replay_spine::spine::CallOutcome;
use ix_trace_rs::implements;

/// The original admitted clause and its retained source and refusal context.
pub struct PackageSubjectContext<'a, 'p> {
    /// The original admitted package and dependency views.
    pub package: &'a fsl_package::BarePackage<'p>,
    /// The original sealed source or admitted-package evaluator.
    pub evaluator: &'a dyn fsl_eval::simulation::model::ModelEvaluator,
    /// The selected checked clause.
    pub clause: &'a CheckedTemporalClause,
    /// Its original node key.
    pub key: &'a NodeKey,
    /// Its selected declaration name.
    pub name: &'a str,
    /// The caller's original admitted source texts.
    pub sources: &'a [Source],
    /// The checked declaration's original occurrence.
    pub claim: OccurrenceKey,
    /// The original declaration region.
    pub declaration: SourceRegion,
    /// The original cumulative native-join ledger, when present.
    pub native_join_budget: Option<std::sync::Arc<std::sync::Mutex<fsl_package::NativeJoinBudget>>>,
}

/// The selected clause a [`PackageSubjectContext`] binds: every field of the
/// context but the occurrence and region the binding reads.
pub struct PackageSubjectSelection<'a, 'p> {
    /// The original admitted package and dependency views.
    pub package: &'a fsl_package::BarePackage<'p>,
    /// The original sealed source or admitted-package evaluator.
    pub evaluator: &'a dyn fsl_eval::simulation::model::ModelEvaluator,
    /// The selected checked clause.
    pub clause: &'a CheckedTemporalClause,
    /// Its original node key.
    pub key: &'a NodeKey,
    /// Its selected declaration name.
    pub name: &'a str,
    /// The caller's original admitted source texts.
    pub sources: &'a [Source],
    /// The original cumulative native-join ledger, when present.
    pub native_join_budget: Option<std::sync::Arc<std::sync::Mutex<fsl_package::NativeJoinBudget>>>,
}

impl<'a, 'p> PackageSubjectContext<'a, 'p> {
    /// Bind the same selected package occurrence before evaluation.
    #[implements("FR-531-AC-65", "FR-531-AC-70")]
    pub fn new(
        selection: PackageSubjectSelection<'a, 'p>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, PackageSelectionNotRead> {
        let PackageSubjectSelection {
            package,
            evaluator,
            clause,
            key,
            name,
            sources,
            native_join_budget,
        } = selection;
        let (claim, declaration) =
            super::package_subject_binding(package, key, name, ctx.bounds(), ctx.builder())?;
        Ok(Self {
            package,
            evaluator,
            clause,
            key,
            name,
            sources,
            claim,
            declaration,
            native_join_budget,
        })
    }

    fn failure(
        claim: &OccurrenceKey,
        atom: Option<usize>,
        reason: impl Into<UseSourceRefusal>,
        pointer: String,
    ) -> PackageSelectionNotRead {
        super::package_attribution_failure(claim, atom, reason, pointer)
    }

    /// Retain a native attribution refusal at the selected atom.
    #[implements("FR-531-AC-66", "FR-531-AC-70")]
    pub fn attribution(
        &self,
        atom: usize,
        reason: impl Into<UseSourceRefusal>,
    ) -> PackageSelectionNotRead {
        let mut failure = Self::failure(
            &self.claim,
            Some(atom),
            reason,
            "/request/package/checked_term_data/use_locations".to_owned(),
        );
        if let PackageSelectionNotRead::Attribution(attribution) = &mut failure {
            attribution.slot = Some(filament_contract_model::CheckedUseLocationSlot::Formula);
        }
        failure
    }

    /// Borrow the original native-join ledger.
    pub fn budget_owner(
        &self,
    ) -> Result<&std::sync::Mutex<fsl_package::NativeJoinBudget>, PackageSelectionNotRead> {
        self.native_join_budget.as_deref().ok_or_else(|| {
            PackageSelectionNotRead::selection(
                "clause.selection.native_join_budget",
                "the caller did not supply its original native join budget",
            )
        })
    }

    /// Retain the actual use refusal at the original occurrence.
    pub fn use_failure(&self, reason: UseSourceRefusal) -> PackageSelectionNotRead {
        Self::failure(
            &self.claim,
            None,
            reason,
            "/request/package/checked_term_data/use_locations".to_owned(),
        )
    }

    /// Retain the native refusal at its exact consuming slot.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    pub fn use_failure_at_slot(
        &self,
        reason: UseSourceRefusal,
        slot: &filament_contract_model::CheckedUseLocationSlot,
    ) -> PackageSelectionNotRead {
        let mut failure = self.use_failure(reason);
        if let PackageSelectionNotRead::Attribution(attribution) = &mut failure {
            attribution.slot = Some(*slot);
            if let filament_contract_model::CheckedUseLocationSlot::Holds { formula_ordinal } = slot
            {
                attribution.atom = usize::try_from(*formula_ordinal).ok();
            }
        }
        failure
    }

    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69", "FR-531-AC-70")]
    fn project_at_slot(
        &self,
        slot: &filament_contract_model::CheckedUseLocationSlot,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<fsl_package::BareClauseTerm>, PackageSelectionNotRead> {
        use filament_contract_model::CheckedUseLocationSlot as Slot;
        if self.native_join_budget.is_none() {
            let selected = match slot {
                Slot::Holds { formula_ordinal } => {
                    let position = usize::try_from(*formula_ordinal).map_err(|_| {
                        self.use_failure_at_slot(UseSourceRefusal::SizeOverflow, slot)
                    })?;
                    self.package
                        .project_holds(self.key, position, ctx.bounds(), ctx.builder())
                        .map(Some)
                }
                Slot::ActivationGuard => {
                    self.package
                        .project_guard(self.key, ctx.bounds(), ctx.builder())
                }
                Slot::Capture { index } => {
                    let index = usize::try_from(*index).map_err(|_| {
                        self.use_failure_at_slot(UseSourceRefusal::SizeOverflow, slot)
                    })?;
                    self.package
                        .project_capture(self.key, index, ctx.bounds(), ctx.builder())
                        .map(Some)
                }
                _ => {
                    return Err(self.use_failure_at_slot(
                        OccurrenceSourceRefusal::UnknownOccurrence.into(),
                        slot,
                    ))
                }
            };
            return selected.map_err(|failure| {
                super::selection_stop(&failure).map_or_else(
                    || self.use_failure_at_slot(OccurrenceSourceRefusal::UnknownNode.into(), slot),
                    PackageSelectionNotRead::Stopped,
                )
            });
        }
        let mut budget = self.budget_owner()?.lock().map_err(|_| {
            PackageSelectionNotRead::selection(
                "clause.selection.native_join_budget",
                "the caller's original native join budget is unavailable",
            )
        })?;
        let result = match slot {
            Slot::Holds { formula_ordinal } => {
                let position = usize::try_from(*formula_ordinal)
                    .map_err(|_| self.use_failure_at_slot(UseSourceRefusal::SizeOverflow, slot))?;
                self.package
                    .project_holds_for_use(&self.claim, position, &mut budget)
                    .map(Some)
            }
            Slot::ActivationGuard => self.package.project_guard_for_use(&self.claim, &mut budget),
            Slot::Capture { index } => {
                let index = usize::try_from(*index)
                    .map_err(|_| self.use_failure_at_slot(UseSourceRefusal::SizeOverflow, slot))?;
                self.package
                    .project_capture_for_use(&self.claim, index, &mut budget)
                    .map(Some)
            }
            _ => {
                return Err(self
                    .use_failure_at_slot(OccurrenceSourceRefusal::UnknownOccurrence.into(), slot))
            }
        };
        result.map_err(|failure| match failure {
            fsl_package::BareUseProjectionRefusal::Use(reason) => {
                self.use_failure_at_slot(reason, slot)
            }
            fsl_package::BareUseProjectionRefusal::Selection(failure) => {
                super::selection_stop(&failure).map_or_else(
                    || self.use_failure_at_slot(OccurrenceSourceRefusal::UnknownNode.into(), slot),
                    PackageSelectionNotRead::Stopped,
                )
            }
        })
    }

    /// Resolve only the caller's actual slot. A callee body location is read
    /// through that projection's existing body owner and is never replaced.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    pub fn refused_at_slot(
        &self,
        evaluation: filament_eval::Evaluation,
        slot: &filament_contract_model::CheckedUseLocationSlot,
        ctx: &EvalContext<'_>,
    ) -> Result<CallOutcome, PackageSelectionNotRead> {
        let selected = (|| {
            let Some(location) = &evaluation.location else {
                return Ok(None);
            };
            let term = self.project_at_slot(slot, ctx)?.ok_or_else(|| {
                self.use_failure_at_slot(OccurrenceSourceRefusal::UnknownOccurrence.into(), slot)
            })?;
            let region = term
                .projection()
                .source_at_location(self.package, location, ctx.bounds(), ctx.builder())
                .map_err(|reason| self.use_failure_at_slot(reason.into(), slot))?
                .ok_or_else(|| {
                    self.use_failure_at_slot(OccurrenceSourceRefusal::MissingRegion.into(), slot)
                })?;
            Ok(Some(region))
        })();
        let region = match selected {
            Ok(region) => region,
            Err(mut failure) => {
                if let PackageSelectionNotRead::Attribution(attribution) = &mut failure {
                    attribution.original_evaluation = Some(Box::new(evaluation));
                }
                return Err(failure);
            }
        };
        match fsl_replay_spine::spine::call::convert_outcome_resolving(
            evaluation,
            |_| region.clone(),
            self.sources,
            ctx.route(),
        ) {
            Ok(outcome) => Ok(outcome),
            Err(mut refusal) => {
                if let RunRefusal::SourceNotSupplied { clause, .. } = refusal.as_mut() {
                    *clause = Some(self.name.to_owned());
                }
                Err(PackageSelectionNotRead::Run(refusal))
            }
        }
    }

    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-67", "FR-531-AC-70")]
    fn visit_atom_sources(
        &self,
        atom: usize,
        mut visit: impl FnMut(fsl_package::occurrence_source::OccurrenceSource) -> bool,
        ctx: &EvalContext<'_>,
    ) -> Result<usize, PackageSelectionNotRead> {
        if self.native_join_budget.is_none() {
            let sources = self
                .package
                .temporal_atom_sources(&self.claim, atom, ctx.bounds(), ctx.builder())
                .map_err(|reason| self.attribution(atom, reason))?;
            let mut count = 0;
            for source in sources {
                count += 1;
                if !visit(source) {
                    break;
                }
            }
            return Ok(count);
        }
        let budget = self.native_join_budget.as_ref().ok_or_else(|| {
            PackageSelectionNotRead::selection(
                "clause.selection.native_join_budget",
                "the caller did not supply its original native join budget",
            )
        })?;
        let mut budget = budget.lock().map_err(|_| {
            PackageSelectionNotRead::selection(
                "clause.selection.native_join_budget",
                "the caller's original native join budget is unavailable",
            )
        })?;
        self.package
            .visit_temporal_atom_sources_with_budget(&self.claim, atom, &mut budget, &mut visit)
            .map_err(|reason| self.attribution(atom, reason))
    }

    fn source_text(&self, region: &SourceRegion) -> Result<String, PackageSelectionNotRead> {
        let missing = || {
            PackageSelectionNotRead::Run(Box::new(RunRefusal::SourceNotSupplied {
                reference: SourceIdentity::new(
                    region.source().authority(),
                    region.source().identity(),
                ),
                clause: Some(self.name.to_owned()),
            }))
        };
        let source = self
            .sources
            .iter()
            .find(|source| source.reference() == region.source())
            .ok_or_else(missing)?;
        let span = Span {
            start: usize::try_from(region.start()).map_err(|_| missing())?,
            end: usize::try_from(region.end()).map_err(|_| missing())?,
        };
        source.slice(span).map(str::to_owned).ok_or_else(missing)
    }

    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-67")]
    /// Render the original atom through its checked source attribution.
    pub fn render_atom(
        &self,
        atom: FormulaNodeId,
        ctx: &EvalContext<'_>,
    ) -> Result<crate::source_atom::RenderedClauseAtom, PackageSelectionNotRead> {
        let mut selected = None;
        self.visit_atom_sources(
            atom.index(),
            |candidate| {
                selected = Some(candidate.region);
                false
            },
            ctx,
        )?;
        let region = selected.ok_or_else(|| {
            self.attribution(
                atom.index(),
                UseSourceRefusal::Source(OccurrenceSourceRefusal::MissingRegion),
            )
        })?;
        let name = self.source_text(&region)?;
        Ok(crate::source_atom::RenderedClauseAtom { name, region })
    }

    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69", "FR-531-AC-70")]
    /// Read the selected original holds projection under its existing ledger.
    pub fn project_holds(
        &self,
        position: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<fsl_package::BareClauseTerm, PackageSelectionNotRead> {
        let formula_ordinal = u64::try_from(position)
            .map_err(|_| self.use_failure(UseSourceRefusal::SizeOverflow))?;
        let slot = filament_contract_model::CheckedUseLocationSlot::Holds { formula_ordinal };
        self.project_at_slot(&slot, ctx)?.ok_or_else(|| {
            self.use_failure_at_slot(OccurrenceSourceRefusal::UnknownOccurrence.into(), &slot)
        })
    }

    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69", "FR-531-AC-70")]
    /// Read the selected original guard projection.
    pub fn project_guard(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<fsl_package::BareClauseTerm>, PackageSelectionNotRead> {
        self.project_at_slot(
            &filament_contract_model::CheckedUseLocationSlot::ActivationGuard,
            ctx,
        )
    }

    /// Read the existing checked atom-attribution classes in formula order.
    pub fn classes(&self, ctx: &EvalContext<'_>) -> Result<Vec<usize>, PackageSelectionNotRead> {
        let id = self
            .package
            .temporal_clause_node(self.key, ctx.bounds(), ctx.builder())
            .map_err(|refusal| match refusal {
                fsl_package::BareClauseRefusal::Stopped(stop) => {
                    PackageSelectionNotRead::Stopped(stop)
                }
                _ => self.attribution(0, OccurrenceSourceRefusal::UnknownNode),
            })?;
        let view = fsl_package::checked_views::temporal_subject(
            self.package.package(),
            id,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(PackageSelectionNotRead::Stopped)?
        .map_err(|_| self.attribution(0, OccurrenceSourceRefusal::UnknownNode))?;
        let uses = view.formula_graph();
        Ok(uses
            .iter()
            .enumerate()
            .map(|(index, entry)| {
                uses.iter()
                    .take(index)
                    .position(|earlier| earlier.node == entry.node)
                    .unwrap_or(index)
            })
            .collect())
    }

    /// FR-531: the refused call outcome of `evaluation`, attributed to the
    /// one source region its location selects among the clause's `holds`
    /// atoms.
    ///
    /// # Errors
    ///
    /// A not-read selection when the region is ambiguous or unattributable,
    /// or the route stops while projecting.
    #[implements("FR-531-AC-66", "FR-531-AC-69")]
    pub fn refused(
        &self,
        evaluation: filament_eval::Evaluation,
        ctx: &EvalContext<'_>,
    ) -> Result<CallOutcome, PackageSelectionNotRead> {
        let mut selected = None;
        if let Some(location) = &evaluation.location {
            for (index, node) in self.clause.formula().nodes().iter().enumerate() {
                if !matches!(node, FormulaNode::Holds) {
                    continue;
                }
                let term = self.project_holds(index, ctx)?;
                match term.projection().source_at_location_within(
                    self.package,
                    location,
                    &self.declaration,
                    ctx.bounds(),
                    ctx.builder(),
                ) {
                    Ok(Some(region)) => {
                        if selected.as_ref().is_some_and(|held| held != &region) {
                            return Err(
                                self.attribution(index, OccurrenceSourceRefusal::AmbiguousRegion)
                            );
                        }
                        selected = Some(region);
                    }
                    Ok(None) => {}
                    Err(reason) => {
                        let mut failure = self.attribution(index, reason);
                        if let PackageSelectionNotRead::Attribution(attribution) = &mut failure {
                            attribution.original_refusal =
                                fsl_replay_spine::spine::call::convert_outcome_resolving(
                                    evaluation,
                                    |_| None,
                                    &[],
                                    ctx.route(),
                                )
                                .ok();
                        }
                        return Err(failure);
                    }
                }
            }
        }
        match fsl_replay_spine::spine::call::convert_outcome_resolving(
            evaluation,
            |_| selected.clone(),
            self.sources,
            ctx.route(),
        ) {
            Ok(outcome) => Ok(outcome),
            Err(mut refusal) => {
                if let RunRefusal::SourceNotSupplied { clause, .. } = refusal.as_mut() {
                    *clause = Some(self.name.to_owned());
                }
                Err(PackageSelectionNotRead::Run(refusal))
            }
        }
    }
}
