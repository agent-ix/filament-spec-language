// SPDX-License-Identifier: AGPL-3.0-or-later
//! The source-free projection of a checked temporal clause (FR-400).

use super::*;
use filament_checked::model::temporal::Activation;
use filament_checked::model::temporal::AggregateKind;
use filament_checked::model::temporal::CaptureSite;

impl CheckedAggregate {
    /// The source-free aggregate term: a duration window keeps its bounds
    /// and unit node, not the unit's nominal nodes.
    fn evaluator_view(&self) -> filament_checked::model::temporal::CheckedAggregate {
        use filament_checked::model::task::ClockOp;
        use filament_checked::model::temporal as evaluator;

        filament_checked::construct::checked_aggregate(
            match &self.kind {
                AggregateKind::Count => evaluator::AggregateKind::Count,
                AggregateKind::Sum => evaluator::AggregateKind::Sum,
                AggregateKind::Min => evaluator::AggregateKind::Min,
                AggregateKind::Max => evaluator::AggregateKind::Max,
                AggregateKind::Fraction => evaluator::AggregateKind::Fraction,
                AggregateKind::Quantile(level) => evaluator::AggregateKind::Quantile(level.clone()),
            },
            match &self.window {
                AggregateWindow::Positions { lower, upper } => {
                    evaluator::AggregateWindow::Positions {
                        lower: *lower,
                        upper: *upper,
                    }
                }
                AggregateWindow::Duration(window) => evaluator::AggregateWindow::Duration(
                    Box::new(filament_checked::construct::duration_window(
                        window.lower.clone(),
                        window.upper.clone(),
                        window.unit.clone(),
                    )),
                ),
            },
            self.min_count,
            match self.comparison {
                fsl_forms::AggregateComparison::Less => ClockOp::Less,
                fsl_forms::AggregateComparison::LessEqual => ClockOp::LessOrEqual,
                fsl_forms::AggregateComparison::Equal => ClockOp::Equal,
                fsl_forms::AggregateComparison::GreaterEqual => ClockOp::GreaterOrEqual,
                fsl_forms::AggregateComparison::Greater => ClockOp::Greater,
            },
        )
    }
}

impl CheckedTemporalClause {
    /// Project evaluator-readable temporal data while keeping declaration
    /// spans, source parts, and aggregate condition maps on the FSL value.
    #[implements("FR-400-AC-2")]
    pub fn evaluator_view(&self) -> filament_checked::model::temporal::CheckedTemporalClause {
        let activation = match self.activation {
            Activation::Origin => filament_checked::model::temporal::Activation::Origin,
            Activation::Each { guarded } => {
                filament_checked::model::temporal::Activation::Each { guarded }
            }
        };
        let protocol_fairness = self
            .protocol_fairness
            .iter()
            .map(|(fairness, _span)| {
                use filament_checked::model::protocol::CheckedProtocolTarget as EvaluatorTarget;
                let target = match &fairness.target {
                    CheckedProtocolTarget::Root => EvaluatorTarget::Root,
                    CheckedProtocolTarget::AttemptNode { node } => EvaluatorTarget::AttemptNode {
                        node: filament_checked::model::protocol::ProtocolNodeId::new(node.index()),
                    },
                    CheckedProtocolTarget::Branch { parallel, branch } => EvaluatorTarget::Branch {
                        parallel: filament_checked::model::protocol::ProtocolNodeId::new(
                            parallel.index(),
                        ),
                        branch: branch.clone(),
                    },
                    CheckedProtocolTarget::CompensationTemplate { index } => {
                        EvaluatorTarget::CompensationTemplate { index: *index }
                    }
                };
                filament_checked::construct::checked_protocol_fairness(
                    fairness.protocol.clone(),
                    target,
                    fairness.kind,
                    fairness.granularity,
                )
            })
            .collect();
        let capture_site = match self.capture_site() {
            CaptureSite::Never => filament_checked::model::temporal::CaptureSite::Never,
            CaptureSite::Origin => filament_checked::model::temporal::CaptureSite::Origin,
            CaptureSite::Activations => filament_checked::model::temporal::CaptureSite::Activations,
        };
        filament_checked::construct::checked_temporal_clause(
            self.name.clone(),
            self.profile,
            self.over.clone(),
            self.clock.clone(),
            self.clock_binding.clone(),
            self.horizon,
            self.formula.evaluator_view(),
            activation,
            self.trigger.clone(),
            self.captures.clone(),
            self.fairness.clone(),
            protocol_fairness,
            self.claim.evaluator_view(),
            capture_site,
            self.aggregates
                .iter()
                .map(|(node, aggregate)| (*node, aggregate.evaluator_view()))
                .collect(),
            self.property_form,
            self.time_binding.is_some() || self.role_unit.is_some(),
        )
    }
}
