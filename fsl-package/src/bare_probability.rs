// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact probability claims and predicates read from admitted package nodes.

use filament_checked::key::DeclarationKey;
use filament_checked::model::probabilistic::{
    Bound, CheckedTemporalFormula, ModelSubjectRef, ProbScheduler,
};
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::model::temporal::UnaryTemporal;
use filament_contract_model::{
    BoundDirection, CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole, CheckedSelectionRole,
    ClaimForm, ExpressionForm, ProbabilisticActivation, ProbabilisticBound, ProbabilisticClaimForm,
    ProbabilisticEvent, ProbabilisticExact, ProbabilisticMeasure, ProbabilisticReachTarget,
    ProbabilisticScheduler,
};
use filament_exact::{Integer, NodeKey, Rational, ValueType};
use filament_semantic_value::fairness::{
    FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::selection::DefinitionRef;
use fsl_semantics::check::{
    package_probabilistic_predicate, package_temporal_formula, PackageFormulaNode,
    PackageProbabilityClaimBody, PackageProbabilityClaimForm,
};
use std::collections::BTreeMap;

use crate::bare_slot::BareSelectionFailure;
use crate::bare_term::{fault, walk_failure, BareClauseRefusal};
use crate::protocol_selection::SlotSelectionFailure;
use crate::protocol_view::{group_member, text};
use crate::reader_protocol_projection::{BareWalker, UnsupportedView};
use crate::{BarePackage, BareStatePredicate, TimedModelNodes};
use ix_trace_rs::{implements, string_edge};

mod projection;

struct ProjectedProbabilityForm {
    body: PackageProbabilityClaimBody,
    profile: DefinitionRef,
    time_unit: Option<NodeKey>,
    declaration_index: usize,
    activation: Option<fsl_semantics::check::PackageEachActivation>,
}

impl BarePackage<'_> {
    /// Project closed step F/G syntax and package predicate handles, without
    /// running a monitor or reconstructing a source expression body.
    #[implements("FR-940-AC-39", "FR-940-AC-58")]
    fn bounded_probability_formula(
        &self,
        claim: &OccurrenceKey,
        root: &CheckedNodeId,
        row: &filament_contract_model::ClaimNameRow,
    ) -> Result<(CheckedTemporalFormula, u64), BareClauseRefusal> {
        use crate::checked_views::{formula_graph_with_predicates, FormulaOperation};
        use filament_semantic_value::bound::TemporalUpper;
        let pending = |fact| BareClauseRefusal::Pending {
            fact,
            node: root.clone(),
        };
        // The probabilistic read names a structural key; the formula view
        // walks the document-held IDs of the admitted graph.
        let root_key = self
            .node_key(root)
            .ok_or_else(|| pending("probabilistic-bounded-formula"))?;
        let root_node = self
            .node_by_key(&root_key)?
            .ok_or_else(|| pending("probabilistic-bounded-formula"))?;
        let (uses, leaves) = formula_graph_with_predicates(self.package(), &root_node.node_id)
            .map_err(|_| pending("probabilistic-bounded-formula"))?;
        let [leaf] = leaves.as_slice() else {
            return Err(pending("probabilistic-bounded-formula"));
        };
        let predicate = self
            .node_key(leaf)
            .ok_or_else(|| pending("probabilistic-bounded-formula"))?;
        if self.reads_a_clock_predicate(claim, std::slice::from_ref(&predicate))? {
            return Err(pending("probabilistic-clock-predicate"));
        }
        let declaration_index = self.probability_declaration_index(claim)?;
        let projected =
            self.project_probability_predicate_at(claim, &predicate, declaration_index)?;
        let mut nodes = Vec::with_capacity(uses.len());
        let mut conditions = BTreeMap::new();
        for (index, entry) in uses.iter().enumerate() {
            let node = match entry.kind() {
                Some(FormulaOperation::Holds)
                    if entry.operands.is_empty() && index + 1 == uses.len() =>
                {
                    conditions.insert(
                        index,
                        package_probabilistic_predicate(
                            claim.clone(),
                            predicate.clone(),
                            projected.projection().frame_slots(),
                        ),
                    );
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
                    let interval = entry
                        .interval
                        .as_ref()
                        .and_then(crate::bare_term::checked_interval)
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
        package_temporal_formula(claim, &nodes, conditions)
            .map_err(|_| pending("probabilistic-bounded-formula"))
    }

    #[implements("FR-940-AC-39", "FR-940-AC-58")]
    #[string_edge]
    #[implements("FR-531-AC-74")]
    fn bounded_probability_profile(
        &self,
        node: &CheckedNodeId,
    ) -> Result<DefinitionRef, BareClauseRefusal> {
        let pending = || BareClauseRefusal::Pending {
            fact: "probabilistic-bounded-profile",
            node: node.clone(),
        };
        let mut profiles = self
            .package()
            .lock()
            .profile_selections
            .iter()
            .filter(|row| {
                row.role == CheckedSelectionRole::TemporalProfile
                    && row.definition.authority.as_ref() == "agent-ix"
                    && row.definition.identity.as_ref()
                        == TemporalProfile::EventPositionFalseExtension.identity()
            });
        let Some(profile) = profiles.next() else {
            return Err(pending());
        };
        if profiles.next().is_some() {
            return Err(pending());
        }
        DefinitionRef::new(
            profile.definition.authority.as_ref(),
            profile.definition.identity.as_ref(),
        )
        .map_err(|_| pending())
    }

    fn probability_claim_read(
        &self,
        claim: &OccurrenceKey,
    ) -> Result<
        (
            &filament_contract_model::CheckedSemanticNodeV2,
            &filament_contract_model::CheckedProbabilisticClaimNode,
            &filament_contract_model::ClaimNameRow,
        ),
        BareSelectionFailure,
    > {
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let node = self.node_by_key(claim.node())?.ok_or_else(malformed)?;
        let row = self
            .package()
            .claim_names()
            .unwrap_or_default()
            .iter()
            .find(|row| {
                row.declaration == node.node_id
                    && row.occurrence.role == CheckedOccurrenceRole::Claim
                    && row.occurrence.ordinal == claim.origin().ordinal()
            })
            .ok_or_else(malformed)?;
        let read = self
            .package()
            .probabilistic_claims()
            .iter()
            .find(|read| self.node_key(&read.node).as_ref() == Some(claim.node()))
            .ok_or_else(malformed)?;
        Ok((node, read, row))
    }

    /// Read an admitted exact probability claim with origin activation and
    /// an admitted scheduler. Predicates retain package node identities;
    /// unread forms remain typed pending selections.
    ///
    /// # Errors
    ///
    /// A selection fault for inconsistent admitted facts, or a pending fact
    /// for a probability form outside this package projection.
    #[implements("FR-940-AC-39", "FR-940-AC-58", "FR-531-AC-80")]
    pub fn probability_claim_form(
        &self,
        claim: &OccurrenceKey,
    ) -> Result<PackageProbabilityClaimForm, BareClauseRefusal> {
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let (node, read, row) = self.probability_claim_read(claim)?;
        if let Some(projected) = self.additional_probability_form(claim, read, row)? {
            return self.complete_probability_form(claim, read, row, projected);
        }
        let pending = |fact| BareClauseRefusal::Pending {
            fact,
            node: node.node_id.clone(),
        };
        let mut bounded_formula = None;
        let (predicate, bound, mean_time, elapsed_quantile) = match &read.form {
            ProbabilisticClaimForm::Probability {
                event: ProbabilisticEvent::Formula(root),
                bound,
            } => {
                bounded_formula = Some(self.bounded_probability_formula(claim, root, row)?);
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
        let predicate = self.node_key(predicate).ok_or_else(malformed)?;
        // No package route reads a `clock_predicate` yet (FSpec TC-353
        // PF-34), so a claim holding one stays typed pending, whatever else
        // it states.
        let mut predicates = vec![predicate.clone()];
        if let Some((_, from, _)) = &elapsed_quantile {
            predicates.push(self.node_key(from).ok_or_else(malformed)?);
        }
        if self.reads_a_clock_predicate(claim, &predicates)? {
            return Err(pending("probabilistic-clock-predicate"));
        }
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
            self.bounded_probability_profile(&node.node_id)?
        } else {
            let definition =
                fsl_semantics::check::temporal_profile_definition(TemporalProfile::InfiniteTrace);
            DefinitionRef::new(definition.authority, definition.identity)
                .map_err(|_| malformed())?
        };
        let (rational, time_unit) = if mean_time {
            self.elapsed_bound(&read.subject, bound)
                .map(|(rational, unit)| (rational, Some(unit)))
                .ok_or_else(|| pending("probabilistic-exact-eventual-form"))?
        } else {
            let rational = match &bound.value {
                ProbabilisticExact::Integer(value) => {
                    Rational::from_integer(value.to_string().parse().map_err(|_| malformed())?)
                }
                ProbabilisticExact::Rational(value) => Rational::new(
                    value.numerator.parse().map_err(|_| malformed())?,
                    value.denominator.parse().map_err(|_| malformed())?,
                )
                .map_err(|_| malformed())?,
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
        let declaration_index = self.probability_declaration_index(claim)?;
        let form = if let Some((formula, horizon)) = bounded_formula {
            PackageProbabilityClaimBody::Formula {
                formula,
                horizon,
                bound,
            }
        } else {
            let projected =
                self.project_probability_predicate_at(claim, &predicate, declaration_index)?;
            if let Some((level, from, within)) = elapsed_quantile {
                let q = Rational::new(
                    level.numerator.parse().map_err(|_| malformed())?,
                    level.denominator.parse().map_err(|_| malformed())?,
                )
                .map_err(|_| malformed())?;
                let within = self
                    .elapsed_bound(
                        &read.subject,
                        &ProbabilisticBound {
                            direction: BoundDirection::AtMost,
                            value: within.clone(),
                        },
                    )
                    .filter(|(_, unit)| time_unit.as_ref() == Some(unit))
                    .map(|(value, _)| value)
                    .ok_or_else(|| pending("probabilistic-exact-eventual-form"))?;
                let from = self.node_key(from).ok_or_else(malformed)?;
                let projected_from =
                    self.project_probability_predicate_at(claim, &from, declaration_index)?;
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
        let activation = self.package_each_activation(claim, read, declaration_index)?;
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
        )
    }

    #[implements("FR-940-AC-39", "FR-940-AC-58", "FR-531-AC-80")]
    fn complete_probability_form(
        &self,
        claim: &OccurrenceKey,
        read: &filament_contract_model::CheckedProbabilisticClaimNode,
        row: &filament_contract_model::ClaimNameRow,
        projected: ProjectedProbabilityForm,
    ) -> Result<PackageProbabilityClaimForm, BareClauseRefusal> {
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
                let workload = self.node_key(workload).ok_or_else(malformed)?;
                let workload = self
                    .node_by_key(&workload)?
                    .and_then(|node| group_member(&node.body, "name"))
                    .and_then(text)
                    .ok_or_else(malformed)?
                    .to_owned();
                (ProbScheduler::Workload(workload), Vec::new(), Vec::new())
            }
            ProbabilisticScheduler::Every(members) => {
                let admitted = members
                    .iter()
                    .map(|member| {
                        let declaring = self
                            .protocol_role_model(&member.declaring)
                            .map_err(|_| malformed())?;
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
        let subject = self.node_key(&read.subject).ok_or_else(malformed)?;
        let subject = self
            .model_selections()
            .into_iter()
            .find(|model| model.identity == subject.package())
            .ok_or_else(malformed)?;
        let over = read
            .over
            .as_ref()
            .map(|over| {
                let key = self.node_key(over).ok_or_else(malformed)?;
                let parameter = self.node_by_key(&key)?.ok_or_else(malformed)?;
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
                Ok::<_, BareSelectionFailure>((name, object))
            })
            .transpose()?;
        let confidence = read
            .confidence
            .as_ref()
            .map(|stated| {
                let rational = |value: &filament_contract_model::CheckedRational| {
                    Rational::new(
                        value.numerator.parse().map_err(|_| malformed())?,
                        value.denominator.parse().map_err(|_| malformed())?,
                    )
                    .map_err(|_| malformed())
                };
                Ok::<_, BareSelectionFailure>(fsl_semantics::check::admit_confidence(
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
                .map(|over| self.node_key(over).ok_or_else(malformed))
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
    #[implements("FR-254-AC-16")]
    fn reads_a_clock_predicate(
        &self,
        claim: &OccurrenceKey,
        predicates: &[NodeKey],
    ) -> Result<bool, BareSelectionFailure> {
        for predicate in predicates {
            let node = self.node_by_key(predicate)?.ok_or_else(|| {
                BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(
                    claim.node().clone(),
                ))
            })?;
            if self.package().node_kind(&node.node_id)
                == Some(CheckedNodeKind::Expression(ExpressionForm::ClockPredicate))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Convert an admitted quantity threshold to the timed subject's unit.
    /// The subject root and both units come from the checked package graph;
    /// the scale comes from the same admitted unit table as time admission.
    #[implements("FR-940-AC-39")]
    fn elapsed_bound(
        &self,
        subject: &CheckedNodeId,
        bound: &ProbabilisticBound,
    ) -> Option<(Rational, NodeKey)> {
        let ProbabilisticExact::Quantity { unit, magnitude } = &bound.value else {
            return None;
        };
        let roots = TimedModelNodes::from_admitted(self.package()).ok()?;
        let mut matching_roots = roots
            .iter()
            .filter(|root| root.model.package == subject.package);
        let root = matching_roots.next()?;
        if matching_roots.next().is_some() {
            return None;
        }
        let time_unit = self.node_key(&root.source.unit)?;
        let unit_name = |id: &CheckedNodeId| {
            let key = self.node_key(id)?;
            let node = self.node_by_key(&key).ok()??;
            node.declaration
                .as_ref()?
                .qualified_name
                .last()
                .map(|name| name.to_string())
        };
        let quantity_unit = unit_name(unit)?;
        let model_unit = unit_name(&root.source.unit)?;
        let quantity_scale = self.time_unit_scale(&quantity_unit)?;
        let model_scale = self.time_unit_scale(&model_unit)?;
        let magnitude = Rational::new(
            magnitude.numerator.parse::<Integer>().ok()?,
            magnitude.denominator.parse::<Integer>().ok()?,
        )
        .ok()?;
        Some((magnitude.mul(&quantity_scale.div(&model_scale)?), time_unit))
    }

    #[ix_trace_rs::string_edge]
    fn probability_declaration_index(
        &self,
        claim: &OccurrenceKey,
    ) -> Result<usize, BareSelectionFailure> {
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let node = self.node_by_key(claim.node())?.ok_or_else(malformed)?;
        let own = self
            .package()
            .source_map()
            .iter()
            .find(|entry| {
                entry.node_id == node.node_id
                    && entry.role == CheckedOccurrenceRole::Claim
                    && entry.ordinal == claim.origin().ordinal()
            })
            .and_then(|entry| entry.regions.first())
            .ok_or_else(malformed)?;
        Ok(self
            .package()
            .source_map()
            .iter()
            .filter(|entry| {
                matches!(
                    entry.role,
                    CheckedOccurrenceRole::Claim | CheckedOccurrenceRole::Declaration
                ) && self.package().resolved_graph().nodes.iter().any(|node| {
                    node.node_id == entry.node_id
                        && matches!(
                            self.package().node_kind(&node.node_id),
                            Some(
                                CheckedNodeKind::Probabilistic(_)
                                    | CheckedNodeKind::Claim(ClaimForm::ProbabilisticClaim)
                            )
                        )
                }) && entry
                    .regions
                    .first()
                    .is_some_and(|region| region.source == own.source && region.start < own.start)
            })
            .count())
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
    ) -> Result<BareStatePredicate, BareSelectionFailure> {
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let (_, read, _) = self.probability_claim_read(claim)?;
        let predicate = match &read.form {
            ProbabilisticClaimForm::Reach {
                target: ProbabilisticReachTarget::Eventually(predicate),
                ..
            } => predicate,
            ProbabilisticClaimForm::ExpectedElapsed { until, .. } => until,
            _ => return Err(malformed()),
        };
        let predicate = self.node_key(predicate).ok_or_else(malformed)?;
        self.project_probability_predicate_node(claim, &predicate)
    }

    /// Project one predicate node of a supported exact package claim.
    #[implements("FR-940-AC-39", "FR-940-AC-58")]
    pub fn project_probability_predicate_node(
        &self,
        claim: &OccurrenceKey,
        predicate: &NodeKey,
    ) -> Result<BareStatePredicate, BareSelectionFailure> {
        self.project_probability_predicate_at(
            claim,
            predicate,
            self.probability_declaration_index(claim)?,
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
    ) -> Result<Option<fsl_semantics::check::PackageEachActivation>, BareSelectionFailure> {
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let ProbabilisticActivation::Each { trigger, guard } = &read.activation else {
            return Ok(None);
        };
        let trigger = self.node_key(trigger).ok_or_else(malformed)?;
        let parameter = self.node_by_key(&trigger)?.ok_or_else(malformed)?;
        let binder = group_member(&parameter.body, "name")
            .and_then(text)
            .ok_or_else(malformed)?
            .to_owned();
        let value_type = self
            .exact_type_projections()
            .get(&parameter.node_id)
            .and_then(|projection| projection.as_ref().ok())
            .map(|projection| projection.value_type().clone())
            .ok_or_else(malformed)?;
        let guard = self.node_key(guard).ok_or_else(malformed)?;
        let slots = self
            .project_probability_predicate_at(claim, &guard, declaration_index)?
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
    ) -> Result<BareStatePredicate, BareSelectionFailure> {
        let malformed = || {
            BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(claim.node().clone()))
        };
        let (_, read, _) = self.probability_claim_read(claim)?;
        let mut keys = Vec::new();
        let mut names = Vec::new();
        let binders = read.over.iter().chain(match &read.activation {
            ProbabilisticActivation::Each { trigger, .. } => Some(trigger),
            ProbabilisticActivation::Origin => None,
        });
        for over in binders {
            let key = self.node_key(over).ok_or_else(malformed)?;
            let parameter = self.node_by_key(&key)?.ok_or_else(malformed)?;
            names.push(
                group_member(&parameter.body, "name")
                    .and_then(text)
                    .ok_or_else(malformed)?
                    .to_owned(),
            );
            keys.push(key);
        }
        let (_, identities) = self.witness()?;
        let walker = BareWalker::new(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
        )
        .map_err(SlotSelectionFailure::Fault)?
        .with_populations(self);
        let projection = walker
            .project_term(
                predicate,
                &keys,
                filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
                    name: format!("probabilistic {declaration_index} expression 0"),
                },
            )
            .map_err(walk_failure)?;
        let world = self.world()?;
        if projection.has_unrepresented_types(world.types()) {
            return Err(BareSelectionFailure::Unsupported(Box::new(
                UnsupportedView::missing_type(self.package().name(), predicate.clone()),
            )));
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
