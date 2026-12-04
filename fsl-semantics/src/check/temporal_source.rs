// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored temporal members captured before normalization under their caller.

use filament_contract_model::NativeJoinChargeKind;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::location::{ExpressionLocation as Location, ExpressionOwner};
use fsl_foundation::source::provenance::SourceRegionRef;
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::{
    FslCheckedGraph, PackageDeclarations, RewardEvaluator, SemanticCheckRefusal, SourceUseBudget,
    SourceUseLocus, SourceUseRefusal,
};

#[derive(Clone)]
pub(crate) struct IntervalCapture {
    site: String,
    span: Span,
    ordinal: u64,
}

/// Process-local witness of the checked graph whose source capture was paid.
#[derive(Clone, Debug)]
pub struct SourceUseIdentity(super::CheckedGraphIdentity);

impl SourceUseIdentity {
    /// Whether this is the same original source check, including its clones.
    #[implements("FSpec-FR-322-AC-666")]
    pub fn matches(&self, graph: &FslCheckedGraph) -> bool {
        self.0.matches(&graph.graph_identity)
    }
}

/// A prepared source check preserves its original budget or semantic refusal.
#[derive(Debug, thiserror::Error)]
pub enum SourcePreparedCheckRefusal<E: std::fmt::Debug> {
    /// The original source-use caller refused capture before retention.
    #[error("original temporal source capture refused: {0:?}")]
    Source(SourceUseRefusal<E>),
    /// Ordinary source checking refused without changing its diagnostics.
    #[error("source checking refused")]
    Check(Vec<SemanticCheckRefusal>),
}

impl PackageDeclarations {
    /// Check source for later emission, capturing authored interval facts under
    /// the same owner the caller will lend to that emission.
    ///
    /// # Errors
    /// Preserves the caller's original capture denial or ordinary check refusal.
    #[implements("FSpec-FR-322-AC-662", "FSpec-FR-322-AC-665", "FSpec-FR-322-AC-666")]
    pub fn check_with_source_use_budget<B: SourceUseBudget>(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        evaluator: &dyn RewardEvaluator,
        cancel: &filament_exact::Cancel,
        budget: &mut B,
        continue_protocols: bool,
    ) -> Result<FslCheckedGraph, SourcePreparedCheckRefusal<B::Error>>
    where
        B::Error: std::fmt::Debug,
    {
        let captured = self
            .capture_intervals(budget)
            .map_err(SourcePreparedCheckRefusal::Source)?;
        let mut graph = if continue_protocols {
            self.check_with_protocol_continuation_and_cancel(mode, limits, evaluator, cancel)
        } else {
            self.check_with_cancel(mode, limits, evaluator, cancel)
        }
        .map_err(SourcePreparedCheckRefusal::Check)?;
        let owner = std::sync::Arc::get_mut(&mut graph.use_captures).ok_or(
            SourcePreparedCheckRefusal::Source(SourceUseRefusal::Inconsistent(
                SourceUseLocus::Root(0),
            )),
        )?;
        owner.temporal_intervals = captured;
        Ok(graph)
    }

    #[implements("FSpec-FR-322-AC-662", "FSpec-FR-322-AC-665", "FSpec-FR-322-AC-666")]
    fn capture_intervals<B: SourceUseBudget>(
        &self,
        budget: &mut B,
    ) -> Result<Vec<IntervalCapture>, SourceUseRefusal<B::Error>> {
        let mut captured = Vec::new();
        budget
            .charge(NativeJoinChargeKind::Work, 0, SourceUseLocus::Root(0))
            .map_err(SourceUseRefusal::Budget)?;
        let mut behaviours = 0;
        for (offset, declaration) in self.hyper_clauses.iter().enumerate() {
            let super::hyper_clause::HyperDeclaration::Behaviours(form) = declaration else {
                continue;
            };
            let clause = behaviours;
            behaviours += 1;
            let locus = SourceUseLocus::Root(
                self.temporal_clauses.len() + self.hybrid_claims.len() + offset,
            );
            for (id, node) in form.body.iter() {
                budget
                    .charge(NativeJoinChargeKind::Work, 1, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                let fsl_forms::TemporalNodeForm::Operator(operator) = node else {
                    continue;
                };
                let Some(interval) = &operator.interval else {
                    continue;
                };
                let ordinal =
                    u64::try_from(id.index()).map_err(|_| SourceUseRefusal::SizeOverflow(locus))?;
                let site = super::hyper_clause::lowering::hyper_site(
                    clause,
                    super::hyper_clause::lowering::Site::Node(id.index()),
                );
                let text_units = u128::try_from(site.len())
                    .map_err(|_| SourceUseRefusal::SizeOverflow(locus))?;
                budget
                    .charge(NativeJoinChargeKind::Work, text_units, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                budget
                    .charge(NativeJoinChargeKind::Storage, text_units, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                super::lowering::use_capture::push(
                    &mut captured,
                    IntervalCapture {
                        site,
                        span: interval.span(),
                        ordinal,
                    },
                    locus,
                    budget,
                )?;
            }
        }
        for (declared, declaration) in self.probabilistic.iter().enumerate() {
            let super::ProbabilisticDeclaration::Claim(form) = declaration else {
                continue;
            };
            let fsl_forms::ProbabilisticBody::Probability {
                event: fsl_forms::EventForm::Temporal(formula),
                ..
            } = &form.body
            else {
                continue;
            };
            let locus = SourceUseLocus::Root(
                self.temporal_clauses.len()
                    + self.hybrid_claims.len()
                    + self.hyper_clauses.len()
                    + declared,
            );
            for (id, node) in formula.iter() {
                budget
                    .charge(NativeJoinChargeKind::Work, 1, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                let fsl_forms::TemporalNodeForm::Operator(operator) = node else {
                    continue;
                };
                let Some(interval) = &operator.interval else {
                    continue;
                };
                let ordinal =
                    u64::try_from(id.index()).map_err(|_| SourceUseRefusal::SizeOverflow(locus))?;
                let site = super::probabilistic::operator_site(declared, id.index());
                let text_units = u128::try_from(site.len())
                    .map_err(|_| SourceUseRefusal::SizeOverflow(locus))?;
                budget
                    .charge(NativeJoinChargeKind::Work, text_units, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                budget
                    .charge(NativeJoinChargeKind::Storage, text_units, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                super::lowering::use_capture::push(
                    &mut captured,
                    IntervalCapture {
                        site,
                        span: interval.span(),
                        ordinal,
                    },
                    locus,
                    budget,
                )?;
            }
        }
        for (claim, declaration) in self.hybrid_claims.iter().enumerate() {
            let locus = SourceUseLocus::Root(self.temporal_clauses.len() + claim);
            let nodes = super::lowering::hybrid_interval_nodes(&declaration.form.formula);
            for id in nodes {
                budget
                    .charge(NativeJoinChargeKind::Work, 1, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                let Some(fsl_forms::TemporalNodeForm::Operator(operator)) =
                    declaration.form.formula.nodes().get(id)
                else {
                    continue;
                };
                let Some(interval) = &operator.interval else {
                    continue;
                };
                let ordinal =
                    u64::try_from(id).map_err(|_| SourceUseRefusal::SizeOverflow(locus))?;
                let site =
                    super::lowering::hybrid_site(super::lowering::HybridSite::Node(claim, id));
                let text_units = u128::try_from(site.len())
                    .map_err(|_| SourceUseRefusal::SizeOverflow(locus))?;
                budget
                    .charge(NativeJoinChargeKind::Work, text_units, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                budget
                    .charge(NativeJoinChargeKind::Storage, text_units, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                super::lowering::use_capture::push(
                    &mut captured,
                    IntervalCapture {
                        site,
                        span: interval.span(),
                        ordinal,
                    },
                    locus,
                    budget,
                )?;
            }
        }
        for (clause, declaration) in self.temporal_clauses.iter().enumerate() {
            let locus = SourceUseLocus::Root(clause);
            for (id, node) in declaration.form.formula.iter() {
                budget
                    .charge(NativeJoinChargeKind::Work, 1, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                let fsl_forms::TemporalNodeForm::Operator(operator) = node else {
                    continue;
                };
                let Some(interval) = &operator.interval else {
                    continue;
                };
                // The immutable original arena owns presence, exact bracket
                // span and ordinal; canonical interval normalization owns none.
                let ordinal =
                    u64::try_from(id.index()).map_err(|_| SourceUseRefusal::SizeOverflow(locus))?;
                let digits = |value: usize| value.checked_ilog10().unwrap_or(0) as u128 + 1;
                let text_units = ("temporal ".len() + " node ".len() + 1) as u128
                    + digits(clause)
                    + digits(id.index());
                budget
                    .charge(NativeJoinChargeKind::Work, text_units, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                budget
                    .charge(NativeJoinChargeKind::Storage, text_units, locus)
                    .map_err(SourceUseRefusal::Budget)?;
                let site = super::lowering::temporal_site(
                    clause,
                    super::lowering::TemporalSite::Node(id.index()),
                );
                super::lowering::use_capture::push(
                    &mut captured,
                    IntervalCapture {
                        site,
                        span: interval.span(),
                        ordinal,
                    },
                    locus,
                    budget,
                )?;
            }
        }
        Ok(captured)
    }
}

impl FslCheckedGraph {
    /// Borrow the identity already assigned to this original source check.
    #[implements("FSpec-FR-322-AC-666")]
    pub fn source_use_identity(&self) -> SourceUseIdentity {
        SourceUseIdentity(self.graph_identity.clone())
    }
    /// Lend an original written interval at this exact independently captured
    /// source occurrence. Ownership and embedding use the native region owner.
    ///
    /// # Errors
    /// Returns the original caller's first unpaid source-use charge.
    #[implements("FSpec-FR-322-AC-662", "FSpec-FR-322-AC-665", "FSpec-FR-322-AC-666")]
    pub fn temporal_interval_source<'g, B: SourceUseBudget>(
        &'g self,
        location: &Location,
        budget: &mut B,
    ) -> Result<Option<(SourceRegionRef<'g>, SourceRegionRef<'g>, u64)>, SourceUseRefusal<B::Error>>
    {
        let ExpressionOwner::TypeDeclaration { name } = &location.origin else {
            return Ok(None);
        };
        if location.depth() != 0 {
            return Ok(None);
        }
        for (index, capture) in self.use_captures.temporal_intervals.iter().enumerate() {
            let locus = SourceUseLocus::Record(index);
            if super::source_use_text_order(&capture.site, name, budget, locus)?.is_eq() {
                return self
                    .written_temporal_region_ref(name, capture.span)
                    .zip(self.region_ref(location))
                    .map(|(region, operator)| Some((operator, region, capture.ordinal)))
                    .ok_or(SourceUseRefusal::Inconsistent(locus));
            }
        }
        Ok(None)
    }
}
