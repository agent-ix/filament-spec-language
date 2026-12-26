// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact probability claims and predicates read from admitted package nodes.

use crate::bare_timed::probability::TimedReadContext;
use filament_checked::key::DeclarationKey;
use filament_checked::model::probabilistic::{
    Bound, CheckedTemporalFormula, ModelSubjectRef, ProbScheduler,
};
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::model::temporal::UnaryTemporal;
use filament_contract_model::{
    BoundDirection, CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole, ClaimForm,
    ExpressionForm, ProbabilisticActivation, ProbabilisticBound, ProbabilisticClaimForm,
    ProbabilisticEvent, ProbabilisticExact, ProbabilisticMeasure, ProbabilisticReachTarget,
    ProbabilisticScheduler,
};
use filament_exact::{NodeKey, Rational, ValueType};
use filament_semantic_value::fairness::{
    FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::selection::DefinitionRef;
use fsl_semantics::check::{
    package_probabilistic_predicate, package_temporal_formula, PackageFormulaNode,
    PackageProbabilityClaimBody, TimedConstruct,
};
use fsl_semantics::source::PackageProbabilityClaimForm;
use std::collections::BTreeMap;

use crate::bare_slot::BareSelectionFailure;
use crate::bare_term::{fault, walk_failure, BareClauseRefusal};
use crate::protocol_selection::SlotSelectionFailure;
use crate::protocol_view::{group_member, text};
use crate::reader_protocol_projection::{BareWalker, UnsupportedView};
use crate::{BarePackage, BareStatePredicate, TimedModelNodes};
use ix_trace_rs::{implements, string_edge};

mod clock;
#[cfg(test)]
mod clock_tests;
mod projection;

/// An admitted representation whose analysis is excluded by package policy.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("the package policy excludes {construct:?}: {fact} at {node:?}")]
pub struct ProbabilityPolicyRefusal {
    /// The existing closed construct classification.
    construct: TimedConstruct,
    /// Diagnostic metadata, never the policy discriminator.
    fact: &'static str,
    /// The authenticated claim node held by the package.
    node: CheckedNodeId,
}

impl ProbabilityPolicyRefusal {
    /// The exact construct, diagnostic fact and package-held node for assertions.
    #[cfg(feature = "test-support")]
    pub fn test_parts(&self) -> (TimedConstruct, &'static str, &CheckedNodeId) {
        (self.construct, self.fact, &self.node)
    }
}

/// A carried form refusal or its original preparation failure.
#[derive(Debug, thiserror::Error)]
pub enum ProbabilityReadFailure {
    /// A represented claim is excluded by an explicit package policy.
    #[error(transparent)]
    Policy(#[from] ProbabilityPolicyRefusal),
    /// The admitted form keeps its existing selection or pending boundary.
    #[error("probability form refused: {0:?}")]
    Form(BareClauseRefusal),
    /// The original native allowance, cancellation or canonical codec stopped.
    #[error(transparent)]
    Preparation(#[from] crate::input_preparation::InputPreparationFailure),
}
impl From<BareClauseRefusal> for ProbabilityReadFailure {
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn from(original: BareClauseRefusal) -> Self {
        Self::Form(original)
    }
}
impl From<BareSelectionFailure> for ProbabilityReadFailure {
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn from(original: BareSelectionFailure) -> Self {
        Self::Form(original.into())
    }
}

struct ProjectedProbabilityForm {
    body: PackageProbabilityClaimBody,
    profile: DefinitionRef,
    time_unit: Option<NodeKey>,
    declaration_index: usize,
    activation: Option<fsl_semantics::check::PackageEachActivation>,
}

#[implements("FR-940-AC-39")]
/// The reduced `numerator/denominator` the two canonical decimal spellings
/// name, or `None` when either is not one or the denominator is zero.
pub(crate) fn spelled_ratio(
    numerator: &str,
    denominator: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<Rational>, filament_exact::Stop> {
    let numerator = crate::exact::integer(numerator, bounds, storage)?;
    let denominator = crate::exact::integer(denominator, bounds, storage)?;
    match (numerator, denominator) {
        (Some(numerator), Some(denominator)) => {
            crate::exact::ratio(&numerator, &denominator, bounds, storage)
        }
        _ => Ok(None),
    }
}

/// A stop on the timed route, carried as the native preparation's stop.
pub(crate) fn preparation_stop(stop: filament_exact::Stop) -> ProbabilityReadFailure {
    ProbabilityReadFailure::Preparation(crate::input_preparation::InputPreparationFailure::from(
        stop,
    ))
}

fn legacy_probability_selection(refusal: ProbabilityReadFailure) -> BareSelectionFailure {
    match refusal {
        ProbabilityReadFailure::Form(BareClauseRefusal::Selection(original)) => original,
        _ => unreachable!("the ordinary projection has no native preparation context"),
    }
}

/// How a probability read reaches the package's nodes: through the timed
/// read context, or plainly under the caller's bounds.
#[derive(Clone, Copy)]
pub(crate) enum ProbabilityRoute<'r, 'a, 'b> {
    Timed(&'r TimedReadContext<'a, 'b>),
    Plain(
        &'r filament_exact::Bounds,
        &'r filament_exact::StorageBudget,
    ),
}

impl<'r, 'a, 'b> ProbabilityRoute<'r, 'a, 'b> {
    /// The timed read context, on the timed route.
    pub(crate) fn timed(self) -> Option<&'r TimedReadContext<'a, 'b>> {
        match self {
            Self::Timed(context) => Some(context),
            Self::Plain(..) => None,
        }
    }

    /// The caller's bounds and storage owner on either route.
    pub(crate) fn limits(
        self,
    ) -> (
        &'r filament_exact::Bounds,
        &'r filament_exact::StorageBudget,
    ) {
        match self {
            Self::Timed(context) => {
                let preparation = context.preparation.borrow();
                (preparation.bounds(), preparation.storage_owner())
            }
            Self::Plain(bounds, storage) => (bounds, storage),
        }
    }
}

impl BarePackage<'_> {
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn probability_key(
        &self,
        node: &CheckedNodeId,
        context: ProbabilityRoute<'_, '_, '_>,
    ) -> Result<Option<NodeKey>, ProbabilityReadFailure> {
        const FORM: &str = "bare-package-has-structural-keys";
        match context {
            ProbabilityRoute::Timed(context) => context.key(node).map(Some),
            ProbabilityRoute::Plain(bounds, storage) => {
                use crate::wire_id::WireIdError;
                let graph = match crate::read::wire_graph(self.package(), bounds, storage) {
                    Ok(graph) => graph,
                    Err(WireIdError::Stopped(stop)) => {
                        return Err(BareSelectionFailure::stopped(FORM)(stop).into())
                    }
                    Err(_) => return Ok(None),
                };
                match graph.key(node, bounds, storage) {
                    Ok(key) => Ok(Some(key)),
                    Err(WireIdError::Stopped(stop)) => {
                        Err(BareSelectionFailure::stopped(FORM)(stop).into())
                    }
                    Err(_) => Ok(None),
                }
            }
        }
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn probability_node(
        &self,
        node: &NodeKey,
        context: ProbabilityRoute<'_, '_, '_>,
    ) -> Result<Option<&filament_contract_model::CheckedSemanticNodeV2>, ProbabilityReadFailure>
    {
        match context {
            ProbabilityRoute::Timed(context) => context.node(self, node),
            ProbabilityRoute::Plain(bounds, storage) => {
                self.node_by_key(node, bounds, storage).map_err(Into::into)
            }
        }
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn probability_equal(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
        context: ProbabilityRoute<'_, '_, '_>,
    ) -> Result<bool, ProbabilityReadFailure> {
        match context {
            ProbabilityRoute::Timed(context) => context.equal(left, right),
            ProbabilityRoute::Plain(..) => Ok(left == right),
        }
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn probability_work(
        &self,
        context: ProbabilityRoute<'_, '_, '_>,
    ) -> Result<(), ProbabilityReadFailure> {
        match context {
            ProbabilityRoute::Timed(context) => context.work(1),
            ProbabilityRoute::Plain(..) => Ok(()),
        }
    }
    /// Project closed step F/G syntax and package predicate handles, without
    /// running a monitor or reconstructing a source expression body.
    #[implements("FR-940-AC-39", "FR-940-AC-58", "FR-254-AC-16", "FR-254-AC-17")]
    fn bounded_probability_formula(
        &self,
        claim: &OccurrenceKey,
        root: &CheckedNodeId,
        row: &filament_contract_model::ClaimNameRow,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<(CheckedTemporalFormula, u64), ProbabilityReadFailure> {
        use crate::checked_views::{formula_graph_with_predicates, FormulaOperation};
        use filament_semantic_value::bound::TemporalUpper;
        let pending = |fact| {
            ProbabilityReadFailure::Form(BareClauseRefusal::Pending {
                fact,
                node: root.clone(),
            })
        };
        // The probabilistic read names a structural key; the formula view
        // walks the document-held IDs of the admitted graph.
        let root_key = context.key(root)?;
        let root_node = context
            .node(self, &root_key)?
            .ok_or_else(|| pending("probabilistic-bounded-formula"))?;
        let (uses, leaves) = formula_graph_with_predicates(self.package(), &root_node.node_id)
            .map_err(|_| pending("probabilistic-bounded-formula"))?;
        let [leaf] = leaves.as_slice() else {
            return Err(pending("probabilistic-bounded-formula"));
        };
        if self.reads_a_clock_predicate(claim, std::iter::once(leaf), context)? {
            return Err(self.clock_policy_refusal(&row.declaration, context)?.into());
        }
        let predicate = context.key(leaf)?;
        let declaration_index =
            self.probability_declaration_index_in(claim, ProbabilityRoute::Timed(context))?;
        let mut projected =
            Some(self.probability_predicate(claim, &predicate, declaration_index, context)?);
        let (bounds, storage) = ProbabilityRoute::Timed(context).limits();
        let stopped = preparation_stop;
        let mut nodes = Vec::with_capacity(uses.len());
        let mut conditions = BTreeMap::new();
        for (index, entry) in uses.iter().enumerate() {
            context.work(1)?;
            let node = match entry.kind() {
                Some(FormulaOperation::Holds)
                    if entry.operands.is_empty() && index + 1 == uses.len() =>
                {
                    let projected = projected
                        .take()
                        .ok_or_else(|| pending("probabilistic-bounded-formula"))?;
                    conditions.insert(index, projected);
                    PackageFormulaNode::Holds {
                        span: fsl_foundation::Span {
                            start: usize::try_from(row.declaration_region.start)
                                .map_err(|_| pending("probabilistic-formula-source"))?,
                            end: usize::try_from(row.declaration_region.end)
                                .map_err(|_| pending("probabilistic-formula-source"))?,
                        },
                    }
                }
                Some(kind @ (FormulaOperation::Eventually | FormulaOperation::Always))
                    if entry.operands.as_slice() == [index + 1] =>
                {
                    let interval = match entry.interval.as_ref() {
                        Some(interval) => {
                            crate::bare_term::checked_interval(interval, bounds, storage)
                                .map_err(stopped)?
                        }
                        None => None,
                    }
                    .ok_or_else(|| pending("probabilistic-bounded-formula"))?;
                    if !matches!(&interval, CheckedInterval::Steps(steps) if matches!(steps.upper(), TemporalUpper::Finite(_)))
                    {
                        return Err(pending("probabilistic-bounded-formula"));
                    }
                    PackageFormulaNode::Unary {
                        operator: if kind == FormulaOperation::Eventually {
                            UnaryTemporal::Eventually
                        } else {
                            UnaryTemporal::Always
                        },
                        interval: Some(interval),
                        operand: index + 1,
                    }
                }
                _ => return Err(pending("probabilistic-bounded-formula")),
            };
            nodes.push(node);
        }
        package_temporal_formula(claim, &nodes, conditions, bounds, storage).map_err(|refusal| {
            match refusal {
                fsl_semantics::check::PackageClauseRefusal::Stopped(stop) => stopped(stop),
                _ => pending("probabilistic-bounded-formula"),
            }
        })
    }

    #[implements("FR-940-AC-39", "FR-940-AC-58")]
    #[string_edge]
    #[implements("FR-531-AC-74")]
    fn bounded_probability_profile(
        &self,
        read: &filament_contract_model::CheckedProbabilisticClaimNode,
    ) -> Result<DefinitionRef, ProbabilityReadFailure> {
        let pending = || {
            ProbabilityReadFailure::Form(BareClauseRefusal::Pending {
                fact: "probabilistic-bounded-profile",
                node: read.node.clone(),
            })
        };
        let profile = read.temporal_profile.as_ref().ok_or_else(pending)?;
        if profile.authority.as_ref() != "agent-ix"
            || profile.identity.as_ref() != TemporalProfile::EventPositionFalseExtension.identity()
        {
            return Err(pending());
        }
        DefinitionRef::new(profile.authority.as_ref(), profile.identity.as_ref())
            .map_err(|_| pending())
    }

    #[implements("FR-940-AC-39")]
    fn probability_claim_read(
        &self,
        claim: &OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        (
            &filament_contract_model::CheckedSemanticNodeV2,
            &filament_contract_model::CheckedProbabilisticClaimNode,
            &filament_contract_model::ClaimNameRow,
        ),
        BareSelectionFailure,
    > {
        self.probability_claim_read_in(claim, ProbabilityRoute::Plain(bounds, storage))
            .map_err(legacy_probability_selection)
    }

    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn probability_claim_read_in(
        &self,
        claim: &OccurrenceKey,
        context: ProbabilityRoute<'_, '_, '_>,
    ) -> Result<
        (
            &filament_contract_model::CheckedSemanticNodeV2,
            &filament_contract_model::CheckedProbabilisticClaimNode,
            &filament_contract_model::ClaimNameRow,
        ),
        ProbabilityReadFailure,
    > {
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        if context
            .timed()
            .is_some_and(|context| !context.keys.belongs_to(self.package()))
            || claim.origin().role().as_str() != CheckedOccurrenceRole::Claim.as_wire()
        {
            return Err(malformed().into());
        }
        let node = self
            .probability_node(claim.node(), context)?
            .ok_or_else(malformed)?;
        let mut selected = None;
        for row in self.package().claim_names().unwrap_or_default() {
            self.probability_work(context)?;
            if row.occurrence.role == CheckedOccurrenceRole::Claim
                && row.occurrence.ordinal == claim.origin().ordinal()
                && self.probability_equal(&row.declaration, &node.node_id, context)?
            {
                selected = Some(row);
                break;
            }
        }
        let row = selected.ok_or_else(malformed)?;
        let mut selected = None;
        for read in self.package().probabilistic_claims() {
            self.probability_work(context)?;
            // The retained probability view carries structural IDs, while
            // the semantic graph keeps its original document-held IDs.
            let Some(key) = self.probability_key(&read.node, context)? else {
                continue;
            };
            let Some(held) = self.probability_node(&key, context)? else {
                continue;
            };
            if self.probability_equal(&held.node_id, &node.node_id, context)? {
                selected = Some(read);
                break;
            }
        }
        Ok((node, selected.ok_or_else(malformed)?, row))
    }

    /// Read an admitted exact probability claim with origin activation and
    /// an admitted scheduler. Predicates retain package node identities;
    /// unread forms remain typed pending selections.
    /// The keys must come from this package's admission.
    ///
    /// # Errors
    ///
    /// A selection fault for inconsistent admitted facts, or a pending fact
    /// for a probability form outside this package projection.
    #[implements("FR-940-AC-39", "FR-940-AC-58", "FR-531-AC-80", "FR-940-AC-67")]
    pub fn probability_claim_form(
        &self,
        claim: &OccurrenceKey,
        timed: &[TimedModelNodes],
        keys: &fsl_package_base::wire_id::WireGraph,
        preparation: &mut crate::input_preparation::InputPreparation<'_>,
    ) -> Result<PackageProbabilityClaimForm, ProbabilityReadFailure> {
        let context = TimedReadContext {
            roots: timed,
            keys,
            preparation: std::cell::RefCell::new(preparation),
        };
        self.read_probability_claim_form(claim, &context)
    }

    /// Classify the selected claim's policy without normalizing its form.
    /// The keys must come from this package's admission.
    ///
    /// # Errors
    /// Preserves authenticated selection, package policy and original native stops.
    #[implements("FR-254-AC-16", "FR-254-AC-17", "FR-940-AC-67")]
    pub fn probability_claim_policy(
        &self,
        claim: &OccurrenceKey,
        timed: &[TimedModelNodes],
        keys: &fsl_package_base::wire_id::WireGraph,
        preparation: &mut crate::input_preparation::InputPreparation<'_>,
    ) -> Result<(), ProbabilityReadFailure> {
        let context = TimedReadContext {
            roots: timed,
            keys,
            preparation: std::cell::RefCell::new(preparation),
        };
        context.work(1)?;
        let (_, read, _) =
            self.probability_claim_read_in(claim, ProbabilityRoute::Timed(&context))?;
        self.probability_policy(claim, read, &context)
    }

    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    #[implements("FR-254-AC-16", "FR-254-AC-17")]
    fn read_probability_claim_form(
        &self,
        claim: &OccurrenceKey,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<PackageProbabilityClaimForm, ProbabilityReadFailure> {
        let bounds = context.preparation.borrow().bounds();
        let storage = context.preparation.borrow().storage_owner();
        context.work(1)?;
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let (node, read, row) =
            self.probability_claim_read_in(claim, ProbabilityRoute::Timed(context))?;
        self.probability_policy(claim, read, context)?;
        if let Some(projected) = self.additional_probability_form(claim, read, row, context)? {
            return self.complete_probability_form(claim, read, row, projected, context);
        }
        let pending = |fact| {
            ProbabilityReadFailure::Form(BareClauseRefusal::Pending {
                fact,
                node: node.node_id.clone(),
            })
        };
        let mut bounded_formula = None;
        let (predicate, bound, mean_time, elapsed_quantile) = match &read.form {
            ProbabilisticClaimForm::Probability {
                event: ProbabilisticEvent::Formula(root),
                bound,
            } => {
                bounded_formula =
                    Some(self.bounded_probability_formula(claim, root, row, context)?);
                (root, bound, false, None)
            }
            ProbabilisticClaimForm::Reach {
                target: ProbabilisticReachTarget::Eventually(predicate),
                bound,
            } => (predicate, bound, false, None),
            ProbabilisticClaimForm::ExpectedElapsed { until, bound } => (until, bound, true, None),
            ProbabilisticClaimForm::Quantile {
                level,
                measure:
                    ProbabilisticMeasure::Elapsed {
                        from,
                        until,
                        within,
                    },
                bound,
            } => (until, bound, true, Some((level, from, within))),
            ProbabilisticClaimForm::Reach {
                target: ProbabilisticReachTarget::Always(_) | ProbabilisticReachTarget::Until(..),
                ..
            }
            | ProbabilisticClaimForm::ExpectedReward { .. } => {
                return Err(pending("probabilistic-exact-eventual-form"));
            }
            ProbabilisticClaimForm::Probability { .. }
            | ProbabilisticClaimForm::Quantile { .. }
            | ProbabilisticClaimForm::MeanOfFraction { .. }
            | ProbabilisticClaimForm::LongRunFraction { .. } => {
                return Err(pending("missing-claim-profile"));
            }
        };
        let predicate = context.key(predicate)?;
        // `on each` is read only for the eventuality form the exact consumers settle.
        let each_admitted = elapsed_quantile.is_none() && !mean_time && bounded_formula.is_none();
        if (!matches!(read.activation, ProbabilisticActivation::Origin) && !each_admitted)
            || (elapsed_quantile.is_some() && (!read.rewards.is_empty() || !read.delays.is_empty()))
            || (!mean_time && !read.rewards.is_empty())
            || (!mean_time && !read.delays.is_empty())
            || (read.confidence.is_some()
                && (!matches!(read.activation, ProbabilisticActivation::Origin) || !each_admitted))
        {
            return Err(pending("probabilistic-exact-eventual-form"));
        }
        // FSpec FR-641 "Wording of an unbounded exact claim" fixes the
        // interval-less exact eventuality to infinite-trace semantics;
        // FR-407 refuses its use under a bounded profile before admission.
        // No unrelated package profile selection supplies this fact.
        let profile = if bounded_formula.is_some() {
            self.bounded_probability_profile(read)?
        } else {
            let definition =
                fsl_semantics::check::temporal_profile_definition(TemporalProfile::InfiniteTrace);
            DefinitionRef::new(definition.authority, definition.identity)
                .map_err(|_| malformed())?
        };
        let (rational, time_unit) = if mean_time {
            self.elapsed_bound(&read.subject, bound, context)?
                .map(|(rational, unit)| (rational, Some(unit)))
                .ok_or_else(|| pending("probabilistic-exact-eventual-form"))?
        } else {
            let rational = match &bound.value {
                ProbabilisticExact::Integer(value) => {
                    let value = crate::exact::integer(&value.to_string(), bounds, storage)
                        .map_err(preparation_stop)?
                        .ok_or_else(malformed)?;
                    crate::exact::of_integer(&value, bounds, storage).map_err(preparation_stop)?
                }
                ProbabilisticExact::Rational(value) => {
                    spelled_ratio(&value.numerator, &value.denominator, bounds, storage)
                        .map_err(preparation_stop)?
                        .ok_or_else(malformed)?
                }
                ProbabilisticExact::Quantity { .. } => {
                    return Err(pending("probabilistic-exact-eventual-form"));
                }
            };
            (rational, None)
        };
        let bound = match bound.direction {
            BoundDirection::AtLeast => Bound::AtLeast(rational),
            BoundDirection::AtMost => Bound::AtMost(rational),
        };
        let declaration_index =
            self.probability_declaration_index_in(claim, ProbabilityRoute::Timed(context))?;
        let form = if let Some((formula, horizon)) = bounded_formula {
            PackageProbabilityClaimBody::Formula {
                formula,
                horizon,
                bound,
            }
        } else {
            let projected = self.project_probability_predicate_at_in(
                claim,
                &predicate,
                declaration_index,
                ProbabilityRoute::Timed(context),
            )?;
            if let Some((level, from, within)) = elapsed_quantile {
                let q = spelled_ratio(&level.numerator, &level.denominator, bounds, storage)
                    .map_err(preparation_stop)?
                    .ok_or_else(malformed)?;
                let within = self
                    .elapsed_bound(
                        &read.subject,
                        &ProbabilisticBound {
                            direction: BoundDirection::AtMost,
                            value: within.clone(),
                        },
                        context,
                    )?
                    .filter(|(_, unit)| time_unit.as_ref() == Some(unit))
                    .map(|(value, _)| value)
                    .ok_or_else(|| pending("probabilistic-exact-eventual-form"))?;
                let from = context.key(from)?;
                let projected_from = self.project_probability_predicate_at_in(
                    claim,
                    &from,
                    declaration_index,
                    ProbabilityRoute::Timed(context),
                )?;
                PackageProbabilityClaimBody::ElapsedQuantile {
                    q,
                    from,
                    from_slots: projected_from.projection().frame_slots(),
                    until: predicate,
                    until_slots: projected.projection().frame_slots(),
                    span: fsl_foundation::Span {
                        start: usize::try_from(row.declaration_region.start)
                            .map_err(|_| malformed())?,
                        end: usize::try_from(row.declaration_region.end)
                            .map_err(|_| malformed())?,
                    },
                    within,
                    threshold: Box::new(bound),
                }
            } else if mean_time {
                PackageProbabilityClaimBody::MeanTime {
                    until: predicate,
                    slots: projected.projection().frame_slots(),
                    bound,
                }
            } else {
                PackageProbabilityClaimBody::Eventually {
                    predicate,
                    slots: projected.projection().frame_slots(),
                    bound,
                }
            }
        };
        let activation = self.package_each_activation(claim, read, declaration_index, context)?;
        self.complete_probability_form(
            claim,
            read,
            row,
            ProjectedProbabilityForm {
                body: form,
                profile,
                time_unit,
                declaration_index,
                activation,
            },
            context,
        )
    }

    #[implements("FR-940-AC-39", "FR-940-AC-58", "FR-531-AC-80")]
    fn complete_probability_form(
        &self,
        claim: &OccurrenceKey,
        read: &filament_contract_model::CheckedProbabilisticClaimNode,
        row: &filament_contract_model::ClaimNameRow,
        projected: ProjectedProbabilityForm,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<PackageProbabilityClaimForm, ProbabilityReadFailure> {
        context.work(1)?;
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let ProjectedProbabilityForm {
            body: form,
            profile,
            time_unit,
            declaration_index,
            activation,
        } = projected;
        let (scheduler, fairness, fairness_declaring) = match &read.scheduler {
            ProbabilisticScheduler::Workload(workload) => {
                let workload = context.key(workload)?;
                let workload = context
                    .node(self, &workload)?
                    .and_then(|node| group_member(&node.body, "name"))
                    .and_then(text)
                    .ok_or_else(malformed)?
                    .to_owned();
                (ProbScheduler::Workload(workload), Vec::new(), Vec::new())
            }
            ProbabilisticScheduler::Every(members) => {
                let (bounds, storage) = ProbabilityRoute::Timed(context).limits();
                let admitted = members
                    .iter()
                    .map(|member| {
                        let declaring = self
                            .protocol_role_model(&member.declaring, bounds, storage)
                            .map_err(|failure| {
                                if failure.stop().is_some() {
                                    failure
                                } else {
                                    malformed()
                                }
                            })?;
                        let kind = match member.kind {
                            filament_contract_model::CheckedFairnessKind::Weak => {
                                FairnessKind::Weak
                            }
                            filament_contract_model::CheckedFairnessKind::Strong => {
                                FairnessKind::Strong
                            }
                        };
                        let granularity = match member.granularity {
                            filament_contract_model::CheckedFairnessGranularity::Whole => {
                                FairnessGranularity::Whole
                            }
                            filament_contract_model::CheckedFairnessGranularity::Each => {
                                FairnessGranularity::Each
                            }
                        };
                        let key = declaring.original();
                        let declaration = Some(DeclarationKey {
                            package: key.package().to_owned(),
                            node: key.node().to_owned(),
                        });
                        Ok((
                            FairnessConstraint::new(
                                kind,
                                FairnessOperation::new(declaring, member.operation.to_string()),
                                granularity,
                            ),
                            declaration,
                        ))
                    })
                    .collect::<Result<Vec<_>, BareSelectionFailure>>()?;
                let (constraints, declaring): (Vec<_>, Vec<_>) = admitted.into_iter().unzip();
                (ProbScheduler::Every, constraints, declaring)
            }
        };
        let subject = context.key(&read.subject)?;
        let subject = self
            .model_selections()
            .into_iter()
            .find(|model| model.identity == subject.package())
            .ok_or_else(malformed)?;
        let over = read
            .over
            .as_ref()
            .map(|over| {
                let key = context.key(over)?;
                let parameter = context.node(self, &key)?.ok_or_else(malformed)?;
                let name = group_member(&parameter.body, "name")
                    .and_then(text)
                    .ok_or_else(malformed)?
                    .to_owned();
                let object = self
                    .exact_type_projections()
                    .get(&parameter.node_id)
                    .and_then(|projection| projection.as_ref().ok())
                    .and_then(|projection| match projection.value_type() {
                        ValueType::Reference(object) => Some(object.clone()),
                        _ => None,
                    })
                    .ok_or_else(malformed)?;
                Ok::<_, ProbabilityReadFailure>((name, object))
            })
            .transpose()?;
        let (bounds, storage) = ProbabilityRoute::Timed(context).limits();
        let confidence = read
            .confidence
            .as_ref()
            .map(|stated| {
                let rational = |value: &filament_contract_model::CheckedRational| -> Result<
                    Rational,
                    ProbabilityReadFailure,
                > {
                    spelled_ratio(&value.numerator, &value.denominator, bounds, storage)
                        .map_err(preparation_stop)?
                        .ok_or_else(|| malformed().into())
                };
                Ok::<_, ProbabilityReadFailure>(fsl_semantics::check::admit_confidence(
                    rational(&stated.alpha)?,
                    rational(&stated.beta)?,
                    rational(&stated.indifference)?,
                ))
            })
            .transpose()?;
        Ok(PackageProbabilityClaimForm {
            occurrence: claim.clone(),
            name: row.name.to_string(),
            span: fsl_foundation::Span {
                start: usize::try_from(row.declaration_region.start).map_err(|_| malformed())?,
                end: usize::try_from(row.declaration_region.end).map_err(|_| malformed())?,
            },
            subject: ModelSubjectRef {
                alias: subject.identity.clone(),
                package: subject,
            },
            profile,
            scheduler,
            fairness,
            fairness_declaring,
            over,
            over_node: read
                .over
                .as_ref()
                .map(|over| context.key(over))
                .transpose()?,
            time_unit,
            activation,
            confidence,
            form,
            declaration_index,
        })
    }

    /// Whether one of `predicates` of `claim` is a `clock_predicate`
    /// expression (FSpec FR-322 "Clock-reading predicate expression").
    #[implements("FR-254-AC-16", "FR-940-AC-67")]
    fn reads_a_clock_predicate<'a>(
        &self,
        claim: &OccurrenceKey,
        predicates: impl IntoIterator<Item = &'a CheckedNodeId>,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<bool, ProbabilityReadFailure> {
        for predicate in predicates {
            let key = context.key(predicate)?;
            let (_, kind) = context.node_and_kind(self, &key)?.ok_or_else(|| {
                BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(
                    claim.node().clone(),
                ))
            })?;
            if kind == CheckedNodeKind::Expression(ExpressionForm::ClockPredicate) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    #[implements("FR-254-AC-16", "FR-254-AC-17", "FR-940-AC-67")]
    fn probability_policy(
        &self,
        claim: &OccurrenceKey,
        read: &filament_contract_model::CheckedProbabilisticClaimNode,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<(), ProbabilityReadFailure> {
        let (first, second) = match &read.form {
            ProbabilisticClaimForm::Reach { target, .. } => match target {
                ProbabilisticReachTarget::Eventually(id) | ProbabilisticReachTarget::Always(id) => {
                    (Some(id), None)
                }
                ProbabilisticReachTarget::Until(left, right) => (Some(left), Some(right)),
            },
            ProbabilisticClaimForm::ExpectedReward { until, .. }
            | ProbabilisticClaimForm::ExpectedElapsed { until, .. } => (Some(until), None),
            ProbabilisticClaimForm::LongRunFraction { predicate, .. } => (Some(predicate), None),
            ProbabilisticClaimForm::Probability {
                event: ProbabilisticEvent::Compare { measure, .. },
                ..
            }
            | ProbabilisticClaimForm::Quantile { measure, .. }
            | ProbabilisticClaimForm::MeanOfFraction { measure, .. } => match measure {
                ProbabilisticMeasure::Steps { from, until, .. }
                | ProbabilisticMeasure::Accumulate { from, until, .. }
                | ProbabilisticMeasure::Elapsed { from, until, .. } => (Some(from), Some(until)),
                ProbabilisticMeasure::Fraction { predicate, .. } => (Some(predicate), None),
            },
            ProbabilisticClaimForm::Probability {
                event: ProbabilisticEvent::Formula(_),
                ..
            } => (None, None),
        };
        let guard = match &read.activation {
            ProbabilisticActivation::Origin => None,
            ProbabilisticActivation::Each { guard, .. } => Some(guard),
        };
        if self.reads_a_clock_predicate(
            claim,
            [first, second, guard].into_iter().flatten(),
            context,
        )? {
            return Err(self.clock_policy_refusal(&read.node, context)?.into());
        }
        Ok(())
    }

    #[implements("FR-254-AC-16", "FR-254-AC-17", "FR-940-AC-67")]
    fn clock_policy_refusal(
        &self,
        node: &CheckedNodeId,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<ProbabilityPolicyRefusal, ProbabilityReadFailure> {
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "probability-claim-input",
        };
        fsl_package_base::internal::native_row::node(
            &mut **context.preparation.borrow_mut(),
            locus,
            node,
        )
        .map_err(crate::input_preparation::InputPreparationFailure::from)?;
        context.work(0)?;
        let node = node.clone();
        context.work(0)?;
        Ok(ProbabilityPolicyRefusal {
            construct: TimedConstruct::ClockReadingPredicate,
            fact: "probabilistic-clock-predicate",
            node,
        })
    }

    /// Convert an admitted quantity threshold to the timed subject's unit.
    /// The subject root and both units come from the checked package graph;
    /// the scale comes from the same admitted unit table as time admission.
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn elapsed_bound(
        &self,
        subject: &CheckedNodeId,
        bound: &ProbabilisticBound,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<Option<(Rational, NodeKey)>, ProbabilityReadFailure> {
        let ProbabilisticExact::Quantity { unit, magnitude } = &bound.value else {
            return Ok(None);
        };
        let Some(root) = self.probability_timed_root(subject, context)? else {
            return Ok(None);
        };
        let time_unit = context.key(&root.source.unit)?;
        let unit_name = |id: &CheckedNodeId| -> Result<Option<String>, ProbabilityReadFailure> {
            let key = context.key(id)?;
            let Some(node) = context.node(self, &key)? else {
                return Ok(None);
            };
            let Some(name) = node
                .declaration
                .as_ref()
                .and_then(|declaration| declaration.qualified_name.last())
            else {
                return Ok(None);
            };
            context.work(name.len() as u128 + 1)?;
            context.storage::<String>()?;
            Ok(Some(name.to_string()))
        };
        let Some(quantity_unit) = unit_name(unit)? else {
            return Ok(None);
        };
        let Some(model_unit) = unit_name(&root.source.unit)? else {
            return Ok(None);
        };
        context.work(quantity_unit.len() as u128 + model_unit.len() as u128 + 1)?;
        let Some(quantity_scale) = self.time_unit_scale(&quantity_unit) else {
            return Ok(None);
        };
        let Some(model_scale) = self.time_unit_scale(&model_unit) else {
            return Ok(None);
        };
        context
            .work(magnitude.numerator.len() as u128 + magnitude.denominator.len() as u128 + 1)?;
        let (bounds, storage) = ProbabilityRoute::Timed(context).limits();
        let Some(magnitude) = spelled_ratio(
            &magnitude.numerator,
            &magnitude.denominator,
            bounds,
            storage,
        )
        .map_err(preparation_stop)?
        else {
            return Ok(None);
        };
        if model_scale.numerator().is_zero() {
            return Ok(None);
        }
        let arithmetic = |operation| {
            crate::exact::completed(filament_exact::evaluate_rational_arithmetic(
                operation, None, bounds, storage,
            ))
            .map_err(preparation_stop)
        };
        let scale = arithmetic(filament_exact::RationalArithmetic::Divide(
            quantity_scale,
            model_scale,
        ))?;
        let elapsed = arithmetic(filament_exact::RationalArithmetic::Multiply(
            &magnitude, &scale,
        ))?;
        Ok(Some((elapsed, time_unit)))
    }

    #[implements("FR-940-AC-39")]
    fn probability_declaration_index(
        &self,
        claim: &OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<usize, BareSelectionFailure> {
        self.probability_declaration_index_in(claim, ProbabilityRoute::Plain(bounds, storage))
            .map_err(legacy_probability_selection)
    }

    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn probability_declaration_index_in(
        &self,
        claim: &OccurrenceKey,
        context: ProbabilityRoute<'_, '_, '_>,
    ) -> Result<usize, ProbabilityReadFailure> {
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let node = self
            .probability_node(claim.node(), context)?
            .ok_or_else(malformed)?;
        let mut own = None;
        for entry in self.package().source_map() {
            self.probability_work(context)?;
            if entry.role == CheckedOccurrenceRole::Claim
                && entry.ordinal == claim.origin().ordinal()
                && self.probability_equal(&entry.node_id, &node.node_id, context)?
            {
                own = entry.regions.first();
                break;
            }
        }
        let own = own.ok_or_else(malformed)?;
        let mut index = 0;
        for entry in self.package().source_map() {
            self.probability_work(context)?;
            if !matches!(
                entry.role,
                CheckedOccurrenceRole::Claim | CheckedOccurrenceRole::Declaration
            ) {
                continue;
            }
            let mut matched = false;
            for node in &self.package().resolved_graph().nodes {
                if self.probability_equal(&node.node_id, &entry.node_id, context)? {
                    matched = matches!(
                        self.package().node_kind(&node.node_id),
                        Some(
                            CheckedNodeKind::Probabilistic(_)
                                | CheckedNodeKind::Claim(ClaimForm::ProbabilisticClaim)
                        )
                    );
                    break;
                }
            }
            if let Some(region) = entry.regions.first() {
                if let Some(context) = context.timed() {
                    context.work(1)?;
                }
                if matched && region.source == own.source && region.start < own.start {
                    index += 1;
                }
            }
        }
        Ok(index)
    }

    /// Project the target predicate of a supported exact package claim from
    /// its authenticated claim node, preserving its original predicate site.
    ///
    /// # Errors
    ///
    /// A missing or unsupported claim, or a refused expression projection.
    #[implements("FR-940-AC-39")]
    pub fn project_probability_predicate(
        &self,
        claim: &OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareStatePredicate, BareSelectionFailure> {
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let (_, read, _) = self.probability_claim_read(claim, bounds, storage)?;
        let predicate = match &read.form {
            ProbabilisticClaimForm::Reach {
                target: ProbabilisticReachTarget::Eventually(predicate),
                ..
            } => predicate,
            ProbabilisticClaimForm::ExpectedElapsed { until, .. } => until,
            _ => return Err(malformed()),
        };
        let predicate = self
            .probability_key(predicate, ProbabilityRoute::Plain(bounds, storage))
            .map_err(legacy_probability_selection)?
            .ok_or_else(malformed)?;
        self.project_probability_predicate_node(claim, &predicate, bounds, storage)
    }

    /// Project one predicate node of a supported exact package claim.
    #[implements("FR-940-AC-39", "FR-940-AC-58")]
    pub fn project_probability_predicate_node(
        &self,
        claim: &OccurrenceKey,
        predicate: &NodeKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareStatePredicate, BareSelectionFailure> {
        self.project_probability_predicate_at(
            claim,
            predicate,
            self.probability_declaration_index(claim, bounds, storage)?,
            bounds,
            storage,
        )
    }

    /// The admitted `on each` binder, its object type and guard node of
    /// `read`, with the guard projected over the claim's binders.
    #[implements("FR-940-AC-39", "FR-940-AC-58")]
    fn package_each_activation(
        &self,
        claim: &OccurrenceKey,
        read: &filament_contract_model::CheckedProbabilisticClaimNode,
        declaration_index: usize,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<Option<fsl_semantics::check::PackageEachActivation>, ProbabilityReadFailure> {
        let bounds = context.preparation.borrow().bounds();
        let storage = context.preparation.borrow().storage_owner();
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let ProbabilisticActivation::Each { trigger, guard } = &read.activation else {
            return Ok(None);
        };
        let trigger = context.key(trigger)?;
        let parameter = context.node(self, &trigger)?.ok_or_else(malformed)?;
        let binder = group_member(&parameter.body, "name")
            .and_then(text)
            .ok_or_else(malformed)?
            .to_owned();
        let value_type = self
            .exact_type_projections()
            .get(&parameter.node_id)
            .and_then(|projection| projection.as_ref().ok())
            .ok_or_else(malformed)?
            .value_type()
            .checked_copy(bounds, storage)
            .map_err(preparation_stop)?;
        let guard = context.key(guard)?;
        let slots = self
            .project_probability_predicate_at_in(
                claim,
                &guard,
                declaration_index,
                ProbabilityRoute::Timed(context),
            )?
            .projection()
            .frame_slots();
        Ok(Some(fsl_semantics::check::PackageEachActivation {
            binder,
            value_type,
            trigger,
            guard: Some((guard, slots)),
        }))
    }

    #[implements("FR-940-AC-39", "FR-940-AC-58")]
    fn project_probability_predicate_at(
        &self,
        claim: &OccurrenceKey,
        predicate: &NodeKey,
        declaration_index: usize,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareStatePredicate, BareSelectionFailure> {
        self.project_probability_predicate_at_in(
            claim,
            predicate,
            declaration_index,
            ProbabilityRoute::Plain(bounds, storage),
        )
        .map_err(legacy_probability_selection)
    }

    #[implements("FR-940-AC-39", "FR-940-AC-58", "FR-940-AC-67")]
    fn project_probability_predicate_at_in(
        &self,
        claim: &OccurrenceKey,
        predicate: &NodeKey,
        declaration_index: usize,
        context: ProbabilityRoute<'_, '_, '_>,
    ) -> Result<BareStatePredicate, ProbabilityReadFailure> {
        let (bounds, storage) = context.limits();
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let (_, read, _) = self.probability_claim_read_in(claim, context)?;
        let mut keys = Vec::new();
        let mut names = Vec::new();
        let binders = read.over.iter().chain(match &read.activation {
            ProbabilisticActivation::Each { trigger, .. } => Some(trigger),
            ProbabilisticActivation::Origin => None,
        });
        for over in binders {
            self.probability_work(context)?;
            let key = self.probability_key(over, context)?.ok_or_else(malformed)?;
            let parameter = self
                .probability_node(&key, context)?
                .ok_or_else(malformed)?;
            names.push(
                group_member(&parameter.body, "name")
                    .and_then(text)
                    .ok_or_else(malformed)?
                    .to_owned(),
            );
            keys.push(key);
        }
        let (_, identities) = self.witness()?;
        let lookup = context.timed().map(|context| {
            crate::reader_protocol_projection::LookupPreparation::new(&context.preparation)
        });
        let walker = match context {
            ProbabilityRoute::Timed(context) => BareWalker::new_with_retained_graph(
                self.package(),
                identities,
                self.equality_decisions(),
                self.exact_type_projections(),
                self.dependency_views(),
                context.keys,
                lookup
                    .as_ref()
                    .expect("the native context retains its lookup loan"),
            )
            .map_err(ProbabilityReadFailure::Preparation)?,
            ProbabilityRoute::Plain(..) => BareWalker::new(
                self.package(),
                identities,
                self.equality_decisions(),
                self.exact_type_projections(),
                self.dependency_views(),
                bounds,
                storage,
            )
            .map_err(BareSelectionFailure::walker("bare-probability-walker"))?,
        }
        .with_populations_prepared(self)
        .map_err(ProbabilityReadFailure::Preparation)?;
        let projection = walker.project_term(
            predicate,
            &keys,
            filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
                name: format!("probabilistic {declaration_index} expression 0"),
            },
        );
        if let Some(original) = lookup.as_ref().and_then(|lookup| lookup.take_failure()) {
            return Err(ProbabilityReadFailure::Preparation(original));
        }
        let projection = projection.map_err(walk_failure)?;
        let world = self.world(bounds, storage)?;
        if projection
            .has_unrepresented_types(world.types(), bounds, storage)
            .map_err(crate::BareSelectionFailure::stopped(
                "bare-type-representation",
            ))?
        {
            return Err(BareSelectionFailure::Unsupported(Box::new(
                UnsupportedView::missing_type(self.package().name(), predicate.clone()),
            ))
            .into());
        }
        let parameters = names
            .into_iter()
            .zip(&keys)
            .map(|(name, key)| {
                projection
                    .local_slot(key)
                    .map(|slot| (name, slot))
                    .ok_or_else(|| fault("bare-probability-binder-has-a-local-slot"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(BareStatePredicate::new(parameters, projection))
    }
}
