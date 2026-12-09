// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-283/501/504: package window evaluation and caller-source rendering.

use std::collections::BTreeMap;

use filament_exact::{Meter, NodeKey, Origin, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::temporal::{HoldsStop, PackagePositions, TimestampedTrace};
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use fsl_foundation::{Source, SourceIdentity, Span};
use fsl_package::occurrence_source::{OccurrenceSourceRefusal, UseSourceRefusal};
use fsl_semantics::check::{CheckedTemporalClause, FormulaNode, FormulaNodeId};
use ix_trace_rs::implements;

use super::package_selection::PackageSelectionNotRead;
use super::{ClauseDisposition, RunRefusal, TemporalVerdict, TraceInput, WindowRun};

/// A mandatory source attribution unavailable beside an original result.
#[derive(Debug)]
pub struct PackageAtomAttributionFailure {
    /// The actual selected claim occurrence.
    pub selector: OccurrenceKey,
    /// The formula use that required attribution, when one was selected.
    pub atom: Option<usize>,
    /// The exact consuming slot supplied by the evaluator's caller.
    pub slot: Option<filament_contract_model::CheckedUseLocationSlot>,
    /// The helper's untouched typed reason.
    pub reason: UseSourceRefusal,
    /// The exact owning artifact row or member.
    pub pointer: String,
    /// The original budget denial, when the owning reader supplied one.
    pub budget_context: Option<fsl_foundation::diagnostic::BudgetDenial>,
    /// The original finite-window result, before any label was rendered.
    pub original_window: Option<Box<crate::PackageWindowEvaluation>>,
    /// The original condition refusal, before any locus was rendered.
    pub original_refusal: Option<super::super::CallOutcome>,
    /// The whole original evaluation when attribution itself refused.
    pub original_evaluation: Option<Box<filament_eval::Evaluation>>,
}

pub(super) struct Context<'a, 'p> {
    pub package: &'a fsl_package::BarePackage<'p>,
    pub evaluator: &'a dyn fsl_eval::simulation::model::ModelEvaluator,
    pub clause: &'a CheckedTemporalClause,
    pub evaluator_clause: filament_checked::model::temporal::CheckedTemporalClause,
    pub key: &'a NodeKey,
    pub name: &'a str,
    pub sources: &'a [Source],
    pub claim: OccurrenceKey,
    pub declaration: SourceRegion,
    pub native_join_budget: Option<std::sync::Arc<std::sync::Mutex<fsl_package::NativeJoinBudget>>>,
}

impl<'a, 'p> Context<'a, 'p> {
    #[implements("FR-531-AC-65", "FR-531-AC-70")]
    pub(super) fn new(
        package: &'a fsl_package::BarePackage<'p>,
        evaluator: &'a dyn fsl_eval::simulation::model::ModelEvaluator,
        clause: &'a CheckedTemporalClause,
        key: &'a NodeKey,
        name: &'a str,
        sources: &'a [Source],
        native_join_budget: Option<std::sync::Arc<std::sync::Mutex<fsl_package::NativeJoinBudget>>>,
    ) -> Result<Self, PackageSelectionNotRead> {
        let claim =
            |ordinal| OccurrenceKey::new(key.clone(), Origin::new(Role::new("claim"), ordinal));
        let row = package
            .package()
            .temporal_clause_names()
            .unwrap_or_default()
            .iter()
            .find(|row| row.name.as_ref() == name)
            .ok_or_else(|| PackageSelectionNotRead::Selection {
                member: "clause.selection.name",
                reason: "the selected clause has no admitted name row".to_owned(),
            })?;
        let selected = claim(row.occurrence);
        let declaration_node = package.temporal_clause_node(key).map_err(|_| {
            Self::failure(
                &selected,
                None,
                OccurrenceSourceRefusal::UnknownNode,
                "/request/package/temporal_clause_names".to_owned(),
            )
        })?;
        if row.declaration != *declaration_node {
            return Err(Self::failure(
                &selected,
                None,
                OccurrenceSourceRefusal::UnknownOccurrence,
                "/request/package/temporal_clause_names".to_owned(),
            ));
        }
        let region = &row.declaration_region;
        let source = RawSourceRef::new(
            region.source.authority.as_ref(),
            region.source.identity.as_ref(),
        )
        .map_err(|_| {
            Self::failure(
                &selected,
                None,
                OccurrenceSourceRefusal::MissingRegion,
                "/request/package/temporal_clause_names".to_owned(),
            )
        })?;
        let declaration = SourceRegion::new(source, region.start, region.end).map_err(|_| {
            Self::failure(
                &selected,
                None,
                OccurrenceSourceRefusal::MissingRegion,
                "/request/package/temporal_clause_names".to_owned(),
            )
        })?;
        Ok(Self {
            package,
            evaluator,
            clause,
            evaluator_clause: clause.evaluator_view(),
            key,
            name,
            sources,
            claim: selected,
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
        PackageSelectionNotRead::Attribution(Box::new(PackageAtomAttributionFailure {
            selector: claim.clone(),
            atom,
            slot: None,
            reason: reason.into(),
            pointer,
            budget_context: None,
            original_window: None,
            original_refusal: None,
            original_evaluation: None,
        }))
    }

    #[implements("FR-531-AC-66", "FR-531-AC-70")]
    pub(super) fn attribution(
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

    pub(super) fn budget_owner(
        &self,
    ) -> Result<&std::sync::Mutex<fsl_package::NativeJoinBudget>, PackageSelectionNotRead> {
        self.native_join_budget
            .as_deref()
            .ok_or_else(|| PackageSelectionNotRead::Selection {
                member: "clause.selection.native_join_budget",
                reason: "the caller did not supply its original native join budget".to_owned(),
            })
    }

    pub(super) fn use_failure(&self, reason: UseSourceRefusal) -> PackageSelectionNotRead {
        Self::failure(
            &self.claim,
            None,
            reason,
            "/request/package/checked_term_data/use_locations".to_owned(),
        )
    }

    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    pub(super) fn use_failure_at_slot(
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
    ) -> Result<Option<fsl_package::BareClauseTerm>, PackageSelectionNotRead> {
        use filament_contract_model::CheckedUseLocationSlot as Slot;
        if self.native_join_budget.is_none() {
            let selected = match slot {
                Slot::Holds { formula_ordinal } => {
                    let position = usize::try_from(*formula_ordinal).map_err(|_| {
                        self.use_failure_at_slot(UseSourceRefusal::SizeOverflow, slot)
                    })?;
                    self.package.project_holds(self.key, position).map(Some)
                }
                Slot::ActivationGuard => self.package.project_guard(self.key),
                Slot::Capture { index } => {
                    let index = usize::try_from(*index).map_err(|_| {
                        self.use_failure_at_slot(UseSourceRefusal::SizeOverflow, slot)
                    })?;
                    self.package.project_capture(self.key, index).map(Some)
                }
                _ => {
                    return Err(self.use_failure_at_slot(
                        OccurrenceSourceRefusal::UnknownOccurrence.into(),
                        slot,
                    ))
                }
            };
            return selected.map_err(|_| {
                self.use_failure_at_slot(OccurrenceSourceRefusal::UnknownNode.into(), slot)
            });
        }
        let mut budget =
            self.budget_owner()?
                .lock()
                .map_err(|_| PackageSelectionNotRead::Selection {
                    member: "clause.selection.native_join_budget",
                    reason: "the caller's original native join budget is unavailable".to_owned(),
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
            fsl_package::BareUseProjectionRefusal::Selection(_) => {
                self.use_failure_at_slot(OccurrenceSourceRefusal::UnknownNode.into(), slot)
            }
        })
    }

    /// Resolve only the caller's actual slot. A callee body location is read
    /// through that projection's existing body owner and is never replaced.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    pub(super) fn refused_at_slot(
        &self,
        evaluation: filament_eval::Evaluation,
        slot: &filament_contract_model::CheckedUseLocationSlot,
        meter: &mut Meter,
    ) -> Result<ClauseDisposition, PackageSelectionNotRead> {
        let selected = (|| {
            let Some(location) = &evaluation.location else {
                return Ok(None);
            };
            let term = self.project_at_slot(slot)?.ok_or_else(|| {
                self.use_failure_at_slot(OccurrenceSourceRefusal::UnknownOccurrence.into(), slot)
            })?;
            let region = term
                .projection()
                .source_at_location(self.package, location)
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
        match super::super::super::call::convert_outcome_resolving(
            evaluation,
            |_| region.clone(),
            self.sources,
        ) {
            Ok(outcome) => Ok(ClauseDisposition::Evaluate(outcome)),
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
    ) -> Result<usize, PackageSelectionNotRead> {
        if self.native_join_budget.is_none() {
            let sources = self
                .package
                .temporal_atom_sources(&self.claim, atom)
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
        let budget =
            self.native_join_budget
                .as_ref()
                .ok_or_else(|| PackageSelectionNotRead::Selection {
                    member: "clause.selection.native_join_budget",
                    reason: "the caller did not supply its original native join budget".to_owned(),
                })?;
        let mut budget = budget
            .lock()
            .map_err(|_| PackageSelectionNotRead::Selection {
                member: "clause.selection.native_join_budget",
                reason: "the caller's original native join budget is unavailable".to_owned(),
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
    fn render_atom(
        &self,
        atom: FormulaNodeId,
    ) -> Result<super::RenderedClauseAtom, PackageSelectionNotRead> {
        let mut selected = None;
        self.visit_atom_sources(atom.index(), |candidate| {
            selected = Some(candidate.region);
            false
        })?;
        let region = selected.ok_or_else(|| {
            self.attribution(
                atom.index(),
                UseSourceRefusal::Source(OccurrenceSourceRefusal::MissingRegion),
            )
        })?;
        let name = self.source_text(&region)?;
        Ok(super::RenderedClauseAtom { name, region })
    }

    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69", "FR-531-AC-70")]
    pub(super) fn project_holds(
        &self,
        position: usize,
    ) -> Result<fsl_package::BareClauseTerm, PackageSelectionNotRead> {
        let formula_ordinal = u64::try_from(position)
            .map_err(|_| self.use_failure(UseSourceRefusal::SizeOverflow))?;
        let slot = filament_contract_model::CheckedUseLocationSlot::Holds { formula_ordinal };
        self.project_at_slot(&slot)?.ok_or_else(|| {
            self.use_failure_at_slot(OccurrenceSourceRefusal::UnknownOccurrence.into(), &slot)
        })
    }

    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69", "FR-531-AC-70")]
    pub(super) fn project_guard(
        &self,
    ) -> Result<Option<fsl_package::BareClauseTerm>, PackageSelectionNotRead> {
        self.project_at_slot(&filament_contract_model::CheckedUseLocationSlot::ActivationGuard)
    }

    pub(super) fn classes(&self) -> Result<Vec<usize>, PackageSelectionNotRead> {
        let id = self
            .package
            .temporal_clause_node(self.key)
            .map_err(|_| self.attribution(0, OccurrenceSourceRefusal::UnknownNode))?;
        let view = fsl_package::checked_views::temporal_subject(self.package.package(), id)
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

    #[implements("FR-531-AC-66", "FR-531-AC-69")]
    pub(super) fn refused(
        &self,
        evaluation: filament_eval::Evaluation,
        meter: &mut Meter,
    ) -> Result<ClauseDisposition, PackageSelectionNotRead> {
        let mut selected = None;
        if let Some(location) = &evaluation.location {
            for (index, node) in self.clause.formula().nodes().iter().enumerate() {
                if !matches!(node, FormulaNode::Holds { .. }) {
                    continue;
                }
                let term = self.project_holds(index)?;
                match term.projection().source_at_location_within(
                    self.package,
                    location,
                    &self.declaration,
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
                                super::super::super::call::convert_outcome_resolving(
                                    evaluation,
                                    |_| None,
                                    &[],
                                )
                                .ok();
                        }
                        return Err(failure);
                    }
                }
            }
        }
        match super::super::super::call::convert_outcome_resolving(
            evaluation,
            |_| selected.clone(),
            self.sources,
        ) {
            Ok(outcome) => Ok(ClauseDisposition::Evaluate(outcome)),
            Err(mut refusal) => {
                if let RunRefusal::SourceNotSupplied { clause, .. } = refusal.as_mut() {
                    *clause = Some(self.name.to_owned());
                }
                Err(PackageSelectionNotRead::Run(refusal))
            }
        }
    }

    #[implements("FR-531-AC-65", "FR-531-AC-69", "FR-531-AC-70", "FR-531-AC-78")]
    pub(super) fn evaluate(
        &self,
        positions: PackagePositions<'_>,
        trace: &TimestampedTrace,
        absent: &[(u64, u64)],
        silent_from: Option<u64>,
        classes: &[usize],
        meter: &mut Meter,
    ) -> Result<WindowRun, PackageSelectionNotRead> {
        let observed = if !self.clause.aggregates().is_empty() {
            fsl_eval::temporal::evaluate_package_window_with_aggregates(
                self.evaluator,
                &self.evaluator_clause,
                self.key,
                positions,
                trace,
                fsl_eval::temporal::WindowValuations {
                    max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
                    absent,
                    classes,
                    silent_from,
                },
                meter,
                self.clause.aggregates(),
                self.native_join_budget
                    .as_ref()
                    .map(|budget| (&self.claim, budget.as_ref())),
            )
        } else if let Some(budget) = self.native_join_budget.as_ref() {
            fsl_eval::temporal::evaluate_package_finite_window_for_use(
                self.evaluator,
                &self.evaluator_clause,
                self.key,
                positions,
                trace,
                fsl_eval::temporal::WindowValuations {
                    max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
                    absent,
                    classes,
                    silent_from,
                },
                meter,
                &self.claim,
                budget.as_ref(),
            )
        } else {
            fsl_eval::temporal::evaluate_package_finite_window(
                self.evaluator,
                &self.evaluator_clause,
                self.key,
                positions,
                trace,
                fsl_eval::temporal::WindowValuations {
                    max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
                    absent,
                    classes,
                    silent_from,
                },
                meter,
            )
        };
        let undefined = observed.undefined;
        if let Some(stop) = observed.stopped {
            return match stop {
                HoldsStop::Refused { at, evaluation } => Ok(WindowRun {
                    refused_at: Some(at.index()),
                    ..WindowRun::stopped(self.refused(evaluation, meter)?)
                }),
                HoldsStop::RefusedUse {
                    at,
                    evaluation,
                    slot,
                } => Ok(WindowRun {
                    refused_at: Some(at.index()),
                    ..WindowRun::stopped(self.refused_at_slot(evaluation, &slot, meter)?)
                }),
                HoldsStop::Failed(failure) => {
                    Ok(WindowRun::stopped(super::package_call_disposition(failure)))
                }
                HoldsStop::FailedUse { failure, .. } => {
                    Ok(WindowRun::stopped(super::package_call_disposition(failure)))
                }
                HoldsStop::Use(reason) => Err(self.use_failure(reason)),
                HoldsStop::UseAt { failure, slot } => Err(self.use_failure_at_slot(failure, &slot)),
            };
        }
        let evaluation = match observed.result {
            Ok(evaluation) => evaluation,
            Err(fsl_eval::temporal::TemporalRefusal::Fault(fault)) => {
                return Ok(WindowRun::stopped(ClauseDisposition::EvaluateFault(fault)));
            }
            Err(refusal) => {
                return Ok(WindowRun::stopped(ClauseDisposition::TemporalRefusal(
                    super::trace_refusal(refusal),
                )));
            }
        };
        let mut requested: Vec<FormulaNodeId> = evaluation
            .support
            .iter()
            .map(|pair| super::source_formula_node_id(pair.atom))
            .collect();
        let mut named_atom = None;
        if let fsl_eval::temporal::WindowVerdict::Indeterminate {
            reason:
                fsl_eval::temporal::IndeterminateReason::MissingValuation { atom, .. }
                | fsl_eval::temporal::IndeterminateReason::ConflictingValuation { atom, .. },
            ..
        } = &evaluation.verdict
        {
            let atom = super::source_formula_node_id(*atom);
            named_atom = Some(atom);
            requested.push(atom)
        }
        if let fsl_eval::temporal::WindowVerdict::Undefined(
            fsl_eval::temporal::UndefinedEvaluation {
                cause: fsl_eval::temporal::UndefinedCause::InsufficientData(_),
                ..
            },
        ) = &evaluation.verdict
        {
            if let Some(atom) = evaluation.undefined_atom {
                let atom = super::source_formula_node_id(atom);
                named_atom = Some(atom);
                requested.push(atom);
            }
        }
        let mut labels = BTreeMap::new();
        let mut regions = BTreeMap::new();
        for atom in requested {
            if labels.contains_key(&atom) {
                continue;
            }
            match self.render_atom(atom) {
                Ok(rendered) => {
                    regions.insert(atom, rendered.region);
                    labels.insert(atom, rendered.name);
                }
                Err(mut failure) => {
                    if let PackageSelectionNotRead::Attribution(attribution) = &mut failure {
                        attribution.original_window = Some(Box::new(evaluation.into()));
                    }
                    return Err(failure);
                }
            }
        }
        let names = |atom: FormulaNodeId| {
            labels.get(&atom).cloned().ok_or_else(|| {
                self.attribution(atom.index(), OccurrenceSourceRefusal::UnknownOccurrence)
            })
        };
        let guard = self.project_guard()?.and_then(|term| {
            term.projection()
                .location(term.projection().root())
                .cloned()
        });
        let evaluation = match evaluation {
            fsl_eval::temporal::WindowEvaluationView::Owned(evaluation) => evaluation,
            fsl_eval::temporal::WindowEvaluationView::Shared(evaluation) => {
                let Some(verdict) = super::shared_window_verdict(&evaluation, &names, guard)?
                else {
                    return Ok(WindowRun::stopped(ClauseDisposition::EvaluateFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "temporal",
                            "named-window-evaluation-retains-its-attribution",
                        ),
                    )));
                };
                let key = fsl_foundation::node_wire::node_key_to_text(self.key)
                    .map_err(|_| self.attribution(0, OccurrenceSourceRefusal::UnknownNode))?;
                let named_atom_region = named_atom.and_then(|atom| regions.get(&atom).cloned());
                return Ok(WindowRun {
                    disposition: ClauseDisposition::Temporal(verdict),
                    visits: evaluation.visits,
                    report: Some(super::FiniteWindowReportView::Shared(
                        super::SharedFiniteWindowReport {
                            evaluation: super::SharedWindowEvaluation::from_arc(evaluation),
                            atom_names: labels,
                            atom_regions: regions,
                            named_atom_region,
                            late: None,
                            admitted_late: Vec::new(),
                            unmatched_admissions: Vec::new(),
                            correction: None,
                            key: super::super::correction::EvidenceKey::new(
                                self.package.package().name().to_owned(),
                                key,
                                self.claim.origin().role().as_str().to_owned(),
                                self.claim.origin().ordinal(),
                            ),
                        },
                    )),
                    undefined,
                    refused_at: None,
                });
            }
        };
        let Some(verdict) = super::window_verdict(
            evaluation.verdict,
            &names,
            guard,
            evaluation.undefined_atom.map(super::source_formula_node_id),
        )?
        else {
            return Ok(WindowRun::stopped(ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal",
                    "named-window-evaluation-retains-its-attribution",
                ),
            )));
        };
        let key = fsl_foundation::node_wire::node_key_to_text(self.key)
            .map_err(|_| self.attribution(0, OccurrenceSourceRefusal::UnknownNode))?;
        let mut report = super::finite_window_report_named(
            (
                evaluation.basis,
                evaluation.support,
                evaluation.premises,
                evaluation.identity,
            ),
            super::super::correction::EvidenceKey::new(
                self.package.package().name().to_owned(),
                key,
                self.claim.origin().role().as_str().to_owned(),
                self.claim.origin().ordinal(),
            ),
            &names,
        )?;
        report.named_atom_region = named_atom.and_then(|atom| regions.get(&atom).cloned());
        report.atom_regions = regions;
        Ok(WindowRun {
            disposition: ClauseDisposition::Temporal(verdict),
            visits: evaluation.visits,
            report: Some(super::FiniteWindowReportView::Owned(report)),
            undefined,
            refused_at: None,
        })
    }
}

pub(super) fn screen(
    clause: &CheckedTemporalClause,
    trace: &TraceInput,
) -> Result<Option<super::super::late_data::Screened>, Box<ClauseDisposition>> {
    let TraceInput::Timestamped {
        observations,
        progress,
        window,
    } = trace
    else {
        return Ok(None);
    };
    if observations.is_empty()
        || window.missing_valuations.iter().any(|missing| {
            usize::try_from(missing.position)
                .ok()
                .is_none_or(|position| position >= observations.len())
                || usize::try_from(missing.atom).ok().is_none_or(|atom| {
                    !matches!(
                        clause.formula().nodes().get(atom),
                        Some(FormulaNode::Holds { .. } | FormulaNode::Aggregate { .. })
                    )
                })
        })
    {
        return Err(Box::new(super::refused("invalid-value", BTreeMap::new())));
    }
    super::super::late_data::admit_intervals(observations, &window.late)
        .map_err(|refusal| Box::new(*refusal))?;
    super::super::late_data::screen(observations, *progress, window)
        .map_err(|refusal| Box::new(*refusal))
}

pub(super) fn progressed(
    clause: &CheckedTemporalClause,
    trace: &TraceInput,
    meter: &mut Meter,
) -> Result<Option<TimestampedTrace>, Box<ClauseDisposition>> {
    let TraceInput::Progressed {
        trace,
        progress,
        lower_boundary,
        ..
    } = trace
    else {
        return Ok(None);
    };
    let assertion = fsl_eval::temporal::SampleProgress {
        watermark: progress.watermark,
        completeness: progress.completeness.into(),
        scope: progress.scope.into(),
        execution: progress.execution.into(),
        lower_boundary: match lower_boundary {
            super::ProgressLowerBoundary::AuthoritativeOrigin => {
                fsl_eval::temporal::LowerBoundary::AuthoritativeOrigin
            }
            super::ProgressLowerBoundary::HistoryCutoff => {
                fsl_eval::temporal::LowerBoundary::HistoryCutoff
            }
        },
    };
    let evaluator_clause = clause.evaluator_view();
    match TimestampedTrace::admit_progressed(
        &fsl_eval::temporal::evidence::ClauseFacts::of_checked(&evaluator_clause),
        trace.iter().map(super::observation_identity).collect(),
        assertion,
        meter,
    ) {
        Ok(Ok(trace)) => Ok(Some(trace)),
        Ok(Err(fsl_eval::temporal::ProgressedRefusal::Incomplete(incomplete))) => Err(Box::new(
            ClauseDisposition::Temporal(TemporalVerdict::Incomplete(incomplete)),
        )),
        Ok(Err(refusal)) => Err(Box::new(super::refused(
            "invalid-value",
            BTreeMap::from([(
                "member",
                match refusal {
                    fsl_eval::temporal::ProgressedRefusal::WatermarkBelowLastPosition => {
                        "watermark"
                    }
                    fsl_eval::temporal::ProgressedRefusal::CompletenessBelowLastPosition => {
                        "completeness"
                    }
                    fsl_eval::temporal::ProgressedRefusal::NotSampleProfile { .. } => "profile",
                    fsl_eval::temporal::ProgressedRefusal::Incomplete(incomplete) => {
                        return Err(Box::new(ClauseDisposition::Temporal(
                            TemporalVerdict::Incomplete(incomplete),
                        )));
                    }
                }
                .to_owned(),
            )]),
        ))),
        Err(refusal) => Err(Box::new(ClauseDisposition::TemporalRefusal(
            super::trace_refusal(refusal),
        ))),
    }
}

/// Settle the existing window evaluator's report and shared progress ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-70", "FR-531-AC-78")]
pub(super) fn run(
    context: &Context<'_, '_>,
    positions: PackagePositions<'_>,
    trace: &TraceInput,
    screened: Option<&super::super::late_data::Screened>,
    progressed: Option<&TimestampedTrace>,
    ledger: Option<&super::ProgressLedger>,
    capacity: u64,
    admitted: fsl_semantics::model::observation::AdmissionUsage,
    meter: &mut Meter,
) -> Result<super::ClauseRunReport, PackageSelectionNotRead> {
    let classes = context.classes()?;
    let mut ledger_positions = 0;
    let mut accepted_ledger = None;
    let fresh = super::ProgressLedger::new();
    {
        let current = ledger.unwrap_or(&fresh);
        let Some((assertion, positions)) = trace.progress() else {
            return Ok(*super::disposition_report(
                super::refused("invalid-value", BTreeMap::new()),
                super::ClauseRunUsage::from_meter(meter, admitted),
            ));
        };
        ledger_positions = positions.len();
        let binding = super::LedgerBinding {
            package: context.declaration.source().identity().to_owned(),
            clause: context.key.clone(),
            occurrence: context.claim.origin().ordinal(),
            clock: context.clause.clock().to_owned(),
            profile: context.clause.profile().identity().to_owned(),
        };
        match super::admit_progress(current, &binding, assertion, &positions, capacity) {
            Ok(updated) => accepted_ledger = Some(updated),
            Err(disposition) => {
                let mut report = super::disposition_report(
                    *disposition,
                    super::ClauseRunUsage::from_meter(meter, admitted),
                );
                report.ledger = ledger.cloned();
                return Ok(*report);
            }
        }
    }
    let mut trace_positions = 0;
    let mut window = if let Some(progressed) = progressed {
        trace_positions = trace.listed();
        context.evaluate(
            positions,
            progressed,
            &[],
            Some(u64::try_from(progressed.observed()).unwrap_or(u64::MAX)),
            &classes,
            meter,
        )?
    } else if let TraceInput::Timestamped {
        observations,
        progress,
        window,
    } = trace
    {
        super::run_finite_window_core(
            (context.clause, context.key),
            (
                &super::Timestamped {
                    observations,
                    progress: *progress,
                    window,
                },
                screened,
            ),
            &classes,
            None,
            &mut trace_positions,
            meter,
            |trace, absent, meter| {
                context.evaluate(positions, trace, absent, None, &classes, meter)
            },
        )?
    } else {
        return Err(PackageSelectionNotRead::Selection {
            member: "clause.selection.trace",
            reason: "the window route reads a progressed or timestamped trace".to_owned(),
        });
    };
    let (mut disposition, mut counterexample) =
        super::with_counterexample(context.clause, trace, window.disposition, window.undefined);
    let mut decisive = None;
    if progressed.is_some()
        && matches!(
            disposition,
            ClauseDisposition::Temporal(TemporalVerdict::Violated { .. })
        )
    {
        if let PackagePositions::Objects { environments, over } = positions {
            let shape = trace
                .shape()
                .ok_or_else(|| PackageSelectionNotRead::Selection {
                    member: "clause.selection.trace",
                    reason: "the progressed trace has a finite shape".to_owned(),
                })?;
            let mut observed = if let Some(budget) = context.native_join_budget.as_ref() {
                fsl_eval::temporal::evaluate_package_positions_decisive_for_use(
                    context.evaluator,
                    &context.evaluator_clause,
                    context.key,
                    positions,
                    shape,
                    meter,
                    &context.claim,
                    budget.as_ref(),
                )
            } else {
                fsl_eval::temporal::evaluate_package_positions_decisive(
                    context.evaluator,
                    &context.evaluator_clause,
                    context.key,
                    positions,
                    shape,
                    meter,
                )
            };
            let search = match observed.stopped.take() {
                Some(HoldsStop::Use(reason)) => return Err(context.use_failure(reason)),
                Some(HoldsStop::UseAt { failure, slot }) => {
                    return Err(context.use_failure_at_slot(failure, &slot))
                }
                Some(HoldsStop::RefusedUse {
                    evaluation, slot, ..
                }) => {
                    disposition = context.refused_at_slot(evaluation, &slot, meter)?;
                    counterexample = None;
                    None
                }
                Some(HoldsStop::FailedUse { failure, .. }) => {
                    disposition = super::package_call_disposition(failure);
                    counterexample = None;
                    None
                }
                stopped => {
                    observed.stopped = stopped;
                    Some(super::progressed_search(observed))
                }
            };
            let mut use_failure = None;
            (disposition, counterexample, decisive) = super::with_decisive_by(
                search,
                disposition,
                counterexample,
                |atom, meter| {
                    let slot = usize::try_from(atom.position.index())
                        .ok()
                        .and_then(|at| super::observation_slot(trace, at));
                    let Some((objects, document)) = slot
                        .and_then(|slot| environments.get(slot).zip(trace.documents().nth(slot)))
                    else {
                        return Ok(None);
                    };
                    super::package_selection::retain_decisive_use(
                        super::package_selection::decisive_over(
                            context,
                            atom,
                            over,
                            objects,
                            filament_semantic_value::value_path::ObservationIdentity {
                                authority: document.authority.clone(),
                                identity: document.identity.clone(),
                            },
                            meter,
                        ),
                        &mut use_failure,
                    )
                },
                meter,
            );
            if let Some(failure) = use_failure {
                return Err(failure);
            }
        }
    }
    let accepted = !matches!(
        disposition.category(),
        filament_semantic_value::catalog::Category::Refusal
            | filament_semantic_value::catalog::Category::InternalFailure
    );
    let mut usage = super::ClauseRunUsage::from_meter(meter, admitted);
    usage.temporal_visits = window.visits;
    usage.trace_positions = u64::try_from(trace_positions).unwrap_or(u64::MAX);
    usage.ledger_positions = u64::try_from(ledger_positions).unwrap_or(u64::MAX);
    let mut report = super::disposition_report(disposition, usage);
    report.finite_window = window.report.take();
    report.counterexample = counterexample.map(Into::into);
    report.decisive = decisive;
    report.refused_at = window.refused_at;
    report.ledger = if accepted {
        accepted_ledger.or_else(|| ledger.cloned())
    } else {
        ledger.cloned()
    };
    Ok(*report)
}
