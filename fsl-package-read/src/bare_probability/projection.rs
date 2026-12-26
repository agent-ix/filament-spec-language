// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-decided exact forms read from admitted probability claim facts.

use super::{ProbabilityReadFailure, ProbabilityRoute, ProjectedProbabilityForm};
use crate::bare_term::BareClauseRefusal;
use crate::bare_timed::probability::TimedReadContext;
use crate::probabilistic_read::ProbabilisticReadFault;
use crate::protocol_view::{group_member, text};
use crate::BarePackage;
use filament_checked::model::probabilistic::{
    Bound, BoundedMeasure, CheckedPredicate, Event, ProbForm, ReachTarget, Weighting,
};
use filament_checked::model::temporal::TemporalProfile;
use filament_contract_model::{
    BoundDirection, CheckedNodeId, CheckedProbabilisticClaimNode, ProbabilisticActivation,
    ProbabilisticBound, ProbabilisticClaimForm, ProbabilisticEvent, ProbabilisticExact,
    ProbabilisticMeasure, ProbabilisticReachTarget, ProbabilisticWeighting,
};
use filament_exact::{Identifier, NodeKey, Rational, ValueType};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::selection::DefinitionRef;
use fsl_semantics::check::{package_fraction_measure, PackageProbabilityClaimBody};
use ix_trace_rs::implements;

struct Reader<'a, 'p, 'context, 'loan, 'budget> {
    context: &'context TimedReadContext<'loan, 'budget>,
    package: &'a BarePackage<'p>,
    claim: &'a OccurrenceKey,
    read: &'a CheckedProbabilisticClaimNode,
    row: &'a filament_contract_model::ClaimNameRow,
    declaration_index: usize,
}

impl BarePackage<'_> {
    #[implements("FR-940-AC-39")]
    pub(super) fn additional_probability_form(
        &self,
        claim: &OccurrenceKey,
        read: &CheckedProbabilisticClaimNode,
        row: &filament_contract_model::ClaimNameRow,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<Option<ProjectedProbabilityForm>, ProbabilityReadFailure> {
        if matches!(
            &read.form,
            ProbabilisticClaimForm::Probability {
                event: ProbabilisticEvent::Formula(_),
                ..
            }
        ) {
            return Ok(None);
        }
        if matches!(
            &read.form,
            ProbabilisticClaimForm::Reach {
                target: ProbabilisticReachTarget::Eventually(_),
                ..
            }
        ) && (!matches!(read.activation, ProbabilisticActivation::Origin)
            || read.confidence.is_some())
        {
            return Ok(None);
        }
        let reader = Reader {
            context,
            package: self,
            claim,
            read,
            row,
            declaration_index: self
                .probability_declaration_index_in(claim, ProbabilityRoute::Timed(context))?,
        };
        if !matches!(read.activation, ProbabilisticActivation::Origin) || read.confidence.is_some()
        {
            return Err(reader.pending("probabilistic-origin-exact-form"));
        }
        let mut time_unit = None;
        let mut elapsed_spans = Vec::new();
        let (form, bounded) = match &read.form {
            ProbabilisticClaimForm::Reach { target, bound } => {
                let target = match target {
                    ProbabilisticReachTarget::Always(predicate) => {
                        ReachTarget::Always(reader.predicate(predicate)?)
                    }
                    ProbabilisticReachTarget::Until(left, right) => {
                        ReachTarget::Until(reader.predicate(left)?, reader.predicate(right)?)
                    }
                    ProbabilisticReachTarget::Eventually(predicate) => {
                        ReachTarget::Eventually(reader.predicate(predicate)?)
                    }
                };
                (
                    ProbForm::Reach {
                        target,
                        bound: reader.bound(bound, None)?,
                    },
                    false,
                )
            }
            ProbabilisticClaimForm::ExpectedElapsed { until, bound } => {
                let (value, unit) = self
                    .elapsed_bound(&read.subject, bound, context)?
                    .ok_or_else(|| reader.pending("probabilistic-measure-unit"))?;
                time_unit = Some(unit);
                let bound = match bound.direction {
                    BoundDirection::AtLeast => Bound::AtLeast(value),
                    BoundDirection::AtMost => Bound::AtMost(value),
                };
                (
                    ProbForm::MeanTime {
                        bound,
                        until: reader.predicate(until)?,
                    },
                    false,
                )
            }
            ProbabilisticClaimForm::ExpectedReward { until, bound } => {
                let (reward, unit) = reader.reward()?;
                (
                    ProbForm::ExpectedReward {
                        reward,
                        until: reader.predicate(until)?,
                        bound: reader.bound(bound, unit.as_ref())?,
                    },
                    false,
                )
            }
            ProbabilisticClaimForm::LongRunFraction {
                predicate,
                weighting,
                bound,
            } => (
                ProbForm::LongRunFraction {
                    predicate: reader.predicate(predicate)?,
                    weight: reader.weight(*weighting)?,
                    bound: reader.bound(bound, None)?,
                },
                false,
            ),
            ProbabilisticClaimForm::MeanOfFraction { measure, bound } => {
                let BoundedMeasure::Fraction(fraction) =
                    reader.measure(measure, &mut time_unit, &mut elapsed_spans)?
                else {
                    return Err(reader.pending("probabilistic-fraction-measure"));
                };
                (
                    ProbForm::MeanOfFraction {
                        fraction,
                        bound: reader.bound(bound, None)?,
                    },
                    true,
                )
            }
            ProbabilisticClaimForm::Quantile {
                level,
                measure,
                bound,
            } => {
                let unit = reader.measure_unit(measure)?;
                (
                    ProbForm::Quantile {
                        q: reader.rational(&level.numerator, &level.denominator)?,
                        measure: reader.measure(measure, &mut time_unit, &mut elapsed_spans)?,
                        threshold: reader.bound(bound, unit.as_ref())?,
                    },
                    true,
                )
            }
            ProbabilisticClaimForm::Probability {
                event: ProbabilisticEvent::Compare { measure, bound },
                bound: probability,
            } => {
                let unit = reader.measure_unit(measure)?;
                (
                    ProbForm::Probability {
                        bound: reader.bound(probability, None)?,
                        event: Event::Compare {
                            measure: reader.measure(measure, &mut time_unit, &mut elapsed_spans)?,
                            bound: reader.bound(bound, unit.as_ref())?,
                        },
                    },
                    true,
                )
            }
            ProbabilisticClaimForm::Probability {
                event: ProbabilisticEvent::Formula(_),
                ..
            } => return Ok(None),
        };
        let profile = if bounded {
            reader.profile(&[
                TemporalProfile::EventPositionFalseExtension,
                TemporalProfile::Timed,
            ])?
        } else if matches!(form, ProbForm::LongRunFraction { .. }) {
            reader.long_run_profile()?
        } else {
            let profile =
                fsl_semantics::check::temporal_profile_definition(TemporalProfile::InfiniteTrace);
            DefinitionRef::new(profile.authority, profile.identity)
                .map_err(|_| reader.pending("probabilistic-claim-profile"))?
        };
        Ok(Some(ProjectedProbabilityForm {
            body: PackageProbabilityClaimBody::Projected {
                form: Box::new(form),
                elapsed_spans,
            },
            profile,
            time_unit,
            declaration_index: reader.declaration_index,
            activation: None,
        }))
    }
}

impl Reader<'_, '_, '_, '_, '_> {
    fn pending(&self, fact: &'static str) -> ProbabilityReadFailure {
        ProbabilityReadFailure::Form(BareClauseRefusal::Pending {
            fact,
            node: self.read.node.clone(),
        })
    }

    /// The timed read's bounds and storage owner.
    fn limits(&self) -> (&filament_exact::Bounds, &filament_exact::StorageBudget) {
        ProbabilityRoute::Timed(self.context).limits()
    }

    #[implements("FR-940-AC-39")]
    fn predicate(&self, id: &CheckedNodeId) -> Result<CheckedPredicate, ProbabilityReadFailure> {
        let node = self.context.key(id)?;
        self.package
            .probability_predicate(self.claim, &node, self.declaration_index, self.context)
    }

    /// The temporal profile the source chose for this `long_run_fraction`
    /// claim, read from the claim node itself (FSpec FR-640-AC-16). No lock
    /// row, lock order or default supplies it.
    #[implements("FR-531-AC-79", "FR-640-AC-16")]
    fn long_run_profile(&self) -> Result<DefinitionRef, ProbabilityReadFailure> {
        let selected = self
            .read
            .temporal_profile
            .as_ref()
            .ok_or_else(|| self.pending("probabilistic-measure-profile"))?;
        if !is_long_run_profile(selected.authority.as_ref(), selected.identity.as_ref()) {
            return Err(self.pending("probabilistic-measure-profile"));
        }
        DefinitionRef::new(selected.authority.as_ref(), selected.identity.as_ref())
            .map_err(|_| self.pending("probabilistic-measure-profile"))
    }

    #[implements("FR-940-AC-39")]
    #[implements("FR-531-AC-75")]
    fn profile(
        &self,
        allowed: &[TemporalProfile],
    ) -> Result<DefinitionRef, ProbabilityReadFailure> {
        let profile = self
            .read
            .temporal_profile
            .as_ref()
            .ok_or_else(|| self.pending("probabilistic-measure-profile"))?;
        if profile.authority.as_ref() != "agent-ix"
            || !allowed
                .iter()
                .any(|allowed| allowed.identity() == profile.identity.as_ref())
        {
            return Err(self.pending("probabilistic-measure-profile"));
        }
        DefinitionRef::new(profile.authority.as_ref(), profile.identity.as_ref())
            .map_err(|_| self.pending("probabilistic-measure-profile"))
    }

    fn rational(
        &self,
        numerator: &str,
        denominator: &str,
    ) -> Result<Rational, ProbabilityReadFailure> {
        let (bounds, storage) = self.limits();
        super::spelled_ratio(numerator, denominator, bounds, storage)
            .map_err(super::preparation_stop)?
            .ok_or_else(|| self.pending("probabilistic-exact-value"))
    }

    #[implements("FR-940-AC-39")]
    fn value(
        &self,
        value: &ProbabilisticExact,
        target: Option<&NodeKey>,
    ) -> Result<Rational, ProbabilityReadFailure> {
        match value {
            ProbabilisticExact::Integer(value) if target.is_none() => {
                let (bounds, storage) = self.limits();
                let value = crate::exact::integer(&value.to_string(), bounds, storage)
                    .map_err(super::preparation_stop)?
                    .ok_or_else(|| self.pending("probabilistic-exact-value"))?;
                crate::exact::of_integer(&value, bounds, storage).map_err(super::preparation_stop)
            }
            ProbabilisticExact::Rational(value) if target.is_none() => {
                self.rational(&value.numerator, &value.denominator)
            }
            ProbabilisticExact::Quantity { unit, magnitude } => {
                let magnitude = self.rational(&magnitude.numerator, &magnitude.denominator)?;
                let source = self.context.key(unit)?;
                let target = target.ok_or_else(|| self.pending("probabilistic-measure-unit"))?;
                if &source == target {
                    return Ok(magnitude);
                }
                let (bounds, storage) = self.limits();
                self.package
                    .units
                    .probability_quantity_value(&magnitude, &source, target, bounds, storage)
                    .map_err(super::preparation_stop)?
                    .ok_or_else(|| self.pending("probabilistic-measure-unit"))
            }
            _ => Err(self.pending("probabilistic-measure-unit")),
        }
    }

    #[implements("FR-940-AC-39")]
    fn bound(
        &self,
        bound: &ProbabilisticBound,
        unit: Option<&NodeKey>,
    ) -> Result<Bound, ProbabilityReadFailure> {
        let value = self.value(&bound.value, unit)?;
        Ok(match bound.direction {
            BoundDirection::AtLeast => Bound::AtLeast(value),
            BoundDirection::AtMost => Bound::AtMost(value),
        })
    }

    #[implements("FR-940-AC-39")]
    fn reward(&self) -> Result<(Identifier, Option<NodeKey>), ProbabilityReadFailure> {
        let mut selected_name = None;
        let mut selected_functions = std::collections::BTreeSet::new();
        for id in &self.read.rewards {
            let key = self.context.key(id)?;
            let node = self
                .context
                .node(self.package, &key)?
                .ok_or_else(|| self.pending("probabilistic-reward"))?;
            let name = group_member(&node.body, "name")
                .and_then(text)
                .ok_or_else(|| self.pending("probabilistic-reward"))?;
            if selected_name
                .as_ref()
                .is_some_and(|selected: &String| selected != name)
            {
                return Err(self.pending("probabilistic-reward"));
            }
            selected_name = Some(name.to_owned());
            let Some(filament_contract_model::CheckedTerm::Reference { target }) =
                group_member(&node.body, "expression")
            else {
                return Err(self.pending("probabilistic-reward"));
            };
            selected_functions.insert(self.context.key(target)?);
        }
        let name = selected_name.ok_or_else(|| self.pending("probabilistic-reward"))?;
        let (bounds, storage) = self.limits();
        let read = self
            .package
            .probabilistic(bounds, storage)
            .map_err(|fault| match fault {
                ProbabilisticReadFault::Stopped(stop) => super::preparation_stop(stop),
                ProbabilisticReadFault::Malformed(_) => self.pending("probabilistic-reward"),
            })?;
        let mut result = None;
        for reward in read
            .rewards
            .iter()
            .filter(|reward| selected_functions.contains(&reward.function))
        {
            let projection =
                self.package
                    .project_clause_function(&reward.function, bounds, storage)?;
            let selected = projection
                .selected_function()
                .ok_or_else(|| self.pending("probabilistic-reward-unit"))?;
            let unit = match &selected.result_type {
                ValueType::Integer | ValueType::Int(_) => None,
                ValueType::Quantity(unit) => Some(
                    unit.declared_key()
                        .ok_or_else(|| self.pending("probabilistic-reward-unit"))?
                        .clone(),
                ),
                ValueType::BoundedQuantity(value) => Some(
                    value
                        .unit()
                        .declared_key()
                        .ok_or_else(|| self.pending("probabilistic-reward-unit"))?
                        .clone(),
                ),
                _ => return Err(self.pending("probabilistic-reward-unit")),
            };
            if result.as_ref().is_some_and(|previous| previous != &unit) {
                return Err(self.pending("probabilistic-reward-unit"));
            }
            result = Some(unit);
        }
        let unit = result.ok_or_else(|| self.pending("probabilistic-reward-unit"))?;
        let name = crate::exact::identifier(&name, bounds, storage)
            .map_err(super::preparation_stop)?
            .ok_or_else(|| self.pending("probabilistic-reward"))?;
        Ok((name, unit))
    }

    #[implements("FR-940-AC-39")]
    fn weight(
        &self,
        weighting: ProbabilisticWeighting,
    ) -> Result<Option<Weighting>, ProbabilityReadFailure> {
        Ok(match weighting {
            ProbabilisticWeighting::None => None,
            ProbabilisticWeighting::Delay => Some(Weighting::Delay),
            ProbabilisticWeighting::Reward => Some(Weighting::Reward(self.reward()?.0)),
        })
    }

    #[implements("FR-940-AC-39")]
    fn measure_unit(
        &self,
        measure: &ProbabilisticMeasure,
    ) -> Result<Option<NodeKey>, ProbabilityReadFailure> {
        match measure {
            ProbabilisticMeasure::Accumulate { .. } => Ok(self.reward()?.1),
            ProbabilisticMeasure::Elapsed { within, .. } => self
                .package
                .elapsed_bound(
                    &self.read.subject,
                    &ProbabilisticBound {
                        direction: BoundDirection::AtMost,
                        value: within.clone(),
                    },
                    self.context,
                )?
                .map(|(_, unit)| Some(unit))
                .ok_or_else(|| self.pending("probabilistic-measure-unit")),
            _ => Ok(None),
        }
    }

    #[implements("FR-940-AC-39")]
    fn horizon(
        &self,
        exact: &ProbabilisticExact,
        time_unit: &mut Option<NodeKey>,
    ) -> Result<(u64, Option<Rational>), ProbabilityReadFailure> {
        if let ProbabilisticExact::Integer(value) = exact {
            return value
                .to_string()
                .parse()
                .map(|value| (value, None))
                .map_err(|_| self.pending("probabilistic-measure-horizon"));
        }
        let (value, unit) = self
            .package
            .elapsed_bound(
                &self.read.subject,
                &ProbabilisticBound {
                    direction: BoundDirection::AtMost,
                    value: exact.clone(),
                },
                self.context,
            )?
            .ok_or_else(|| self.pending("probabilistic-measure-horizon"))?;
        *time_unit = Some(unit);
        Ok((0, Some(value)))
    }

    #[implements("FR-940-AC-39")]
    fn measure(
        &self,
        measure: &ProbabilisticMeasure,
        time_unit: &mut Option<NodeKey>,
        elapsed_spans: &mut Vec<fsl_foundation::Span>,
    ) -> Result<BoundedMeasure, ProbabilityReadFailure> {
        match measure {
            ProbabilisticMeasure::Fraction {
                predicate,
                window,
                weighting,
            } => {
                let (window, timed_window) = self.horizon(window, time_unit)?;
                Ok(BoundedMeasure::Fraction(package_fraction_measure(
                    self.predicate(predicate)?,
                    window,
                    timed_window,
                    self.weight(*weighting)?,
                )))
            }
            ProbabilisticMeasure::Elapsed {
                from,
                until,
                within,
            } => {
                let (_, within) = self.horizon(within, time_unit)?;
                elapsed_spans.push(fsl_foundation::Span {
                    start: usize::try_from(self.row.declaration_region.start)
                        .map_err(|_| self.pending("probabilistic-measure-span"))?,
                    end: usize::try_from(self.row.declaration_region.end)
                        .map_err(|_| self.pending("probabilistic-measure-span"))?,
                });
                Ok(BoundedMeasure::Elapsed {
                    from: Box::new(self.predicate(from)?),
                    until: Box::new(self.predicate(until)?),
                    within: within.ok_or_else(|| self.pending("probabilistic-measure-horizon"))?,
                })
            }
            ProbabilisticMeasure::Steps {
                from,
                until,
                within,
            }
            | ProbabilisticMeasure::Accumulate {
                from,
                until,
                within,
            } => {
                let (within, timed_within) = self.horizon(within, time_unit)?;
                let from = Box::new(self.predicate(from)?);
                let until = Box::new(self.predicate(until)?);
                if matches!(measure, ProbabilisticMeasure::Steps { .. }) {
                    Ok(BoundedMeasure::Steps {
                        from,
                        until,
                        within,
                        timed_within,
                    })
                } else {
                    Ok(BoundedMeasure::Accumulate {
                        reward: self.reward()?.0,
                        from,
                        until,
                        within,
                        timed_within,
                    })
                }
            }
        }
    }
}

/// Whether a retained claim selection names a profile a `long_run_fraction`
/// claim is checked under: an `agent-ix` event-position or infinite-trace
/// definition. Anything else is not a profile the evaluator can run.
#[implements("FR-531-AC-79")]
fn is_long_run_profile(authority: &str, identity: &str) -> bool {
    authority == "agent-ix"
        && matches!(
            fsl_semantics::check::temporal_profile_from_identity(identity),
            Some(TemporalProfile::EventPositionFalseExtension | TemporalProfile::InfiniteTrace)
        )
}

#[cfg(test)]
mod tests {
    use super::is_long_run_profile;
    use ix_trace_rs::trace;

    #[trace("FR-531-AC-79")]
    #[test]
    fn a_long_run_selection_must_be_a_known_agent_ix_profile() {
        assert!(is_long_run_profile(
            "agent-ix",
            "filament.temporal.infinite-trace/v1"
        ));
        assert!(is_long_run_profile(
            "agent-ix",
            "filament.temporal.event-position.false-extension/v1"
        ));
        assert!(!is_long_run_profile(
            "agent-ix",
            "filament.temporal.unknown/v1"
        ));
        assert!(!is_long_run_profile(
            "other",
            "filament.temporal.infinite-trace/v1"
        ));
    }
}
