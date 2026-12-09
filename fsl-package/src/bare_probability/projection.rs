// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-decided exact forms read from admitted probability claim facts.

use super::ProjectedProbabilityForm;
use crate::bare_term::BareClauseRefusal;
use crate::protocol_view::{group_member, text};
use crate::BarePackage;
use filament_checked::model::probabilistic::Weighting;
use filament_checked::model::probabilistic::{
    Bound, BoundedMeasure, CheckedPredicate, Event, FractionMeasure, ProbForm, ReachTarget,
};
use filament_checked::model::temporal::TemporalProfile;
use filament_contract_model::{
    BoundDirection, CheckedNodeId, CheckedProbabilisticClaimNode, CheckedSelectionRole,
    ProbabilisticActivation, ProbabilisticBound, ProbabilisticClaimForm, ProbabilisticEvent,
    ProbabilisticExact, ProbabilisticMeasure, ProbabilisticReachTarget, ProbabilisticWeighting,
};
use filament_exact::{Identifier, NodeKey, Rational, ValueType};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::selection::DefinitionRef;
use fsl_semantics::check::PackageProbabilityClaimBody;
use ix_trace_rs::implements;

struct Reader<'a, 'p> {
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
    ) -> Result<Option<ProjectedProbabilityForm>, BareClauseRefusal> {
        if matches!(
            &read.form,
            ProbabilisticClaimForm::Probability {
                event: ProbabilisticEvent::Formula(_),
                ..
            } | ProbabilisticClaimForm::Reach {
                target: ProbabilisticReachTarget::Eventually(_),
                ..
            } | ProbabilisticClaimForm::ExpectedElapsed { .. }
                | ProbabilisticClaimForm::Quantile {
                    measure: ProbabilisticMeasure::Elapsed { .. },
                    ..
                }
        ) {
            return Ok(None);
        }
        let reader = Reader {
            package: self,
            claim,
            read,
            row,
            declaration_index: self.probability_declaration_index(claim)?,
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
                    ProbabilisticReachTarget::Eventually(_) => return Ok(None),
                };
                (
                    ProbForm::Reach {
                        target,
                        bound: reader.bound(bound, None)?,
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
            }
            | ProbabilisticClaimForm::ExpectedElapsed { .. } => return Ok(None),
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
        // Each `elapsed` measure of the form is located at the claim's
        // declaration region (the provider measure carries no span).
        let elapsed = match &read.form {
            ProbabilisticClaimForm::Quantile { measure, .. }
            | ProbabilisticClaimForm::Probability {
                event: ProbabilisticEvent::Compare { measure, .. },
                ..
            } => usize::from(matches!(measure, ProbabilisticMeasure::Elapsed { .. })),
            _ => 0,
        };
        let elapsed_spans = if elapsed == 0 {
            Vec::new()
        } else {
            let span = fsl_foundation::Span {
                start: usize::try_from(reader.row.declaration_region.start)
                    .map_err(|_| reader.pending("probabilistic-measure-span"))?,
                end: usize::try_from(reader.row.declaration_region.end)
                    .map_err(|_| reader.pending("probabilistic-measure-span"))?,
            };
            vec![span; elapsed]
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

impl Reader<'_, '_> {
    fn pending(&self, fact: &'static str) -> BareClauseRefusal {
        BareClauseRefusal::Pending {
            fact,
            node: self.read.node.clone(),
        }
    }

    #[implements("FR-940-AC-39")]
    fn predicate(&self, id: &CheckedNodeId) -> Result<CheckedPredicate, BareClauseRefusal> {
        let node = self
            .package
            .node_key(id)
            .ok_or_else(|| self.pending("probabilistic-predicate"))?;
        if self
            .package
            .reads_a_clock_predicate(self.claim, std::slice::from_ref(&node))?
        {
            return Err(self.pending("probabilistic-clock-predicate"));
        }
        let projected = self.package.project_probability_predicate_at(
            self.claim,
            &node,
            self.declaration_index,
        )?;
        Ok(
            filament_checked::construct::checked_probabilistic_predicate(
                None,
                Some((self.claim.clone(), node)),
                projected.projection().frame_slots(),
            ),
        )
    }

    /// The temporal profile the source chose for this `long_run_fraction`
    /// claim, read from the claim node itself (FSpec FR-640-AC-16). No lock
    /// row, lock order or default supplies it.
    #[implements("FR-531-AC-79", "FR-640-AC-16")]
    fn long_run_profile(&self) -> Result<DefinitionRef, BareClauseRefusal> {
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
    fn profile(&self, allowed: &[TemporalProfile]) -> Result<DefinitionRef, BareClauseRefusal> {
        let mut profiles = self
            .package
            .package()
            .lock()
            .profile_selections
            .iter()
            .filter(|profile| {
                profile.role == CheckedSelectionRole::TemporalProfile
                    && profile.definition.authority.as_ref() == "agent-ix"
                    && allowed
                        .iter()
                        .any(|allowed| allowed.identity() == profile.definition.identity.as_ref())
            });
        let profile = profiles
            .next()
            .ok_or_else(|| self.pending("probabilistic-measure-profile"))?;
        if profiles.next().is_some() {
            return Err(self.pending("probabilistic-measure-profile"));
        }
        DefinitionRef::new(
            profile.definition.authority.as_ref(),
            profile.definition.identity.as_ref(),
        )
        .map_err(|_| self.pending("probabilistic-measure-profile"))
    }

    fn rational(&self, numerator: &str, denominator: &str) -> Result<Rational, BareClauseRefusal> {
        Rational::new(
            numerator
                .parse()
                .map_err(|_| self.pending("probabilistic-exact-value"))?,
            denominator
                .parse()
                .map_err(|_| self.pending("probabilistic-exact-value"))?,
        )
        .map_err(|_| self.pending("probabilistic-exact-value"))
    }

    #[implements("FR-940-AC-39")]
    fn value(
        &self,
        value: &ProbabilisticExact,
        target: Option<&NodeKey>,
    ) -> Result<Rational, BareClauseRefusal> {
        match value {
            ProbabilisticExact::Integer(value) if target.is_none() => Ok(Rational::from_integer(
                value
                    .to_string()
                    .parse()
                    .map_err(|_| self.pending("probabilistic-exact-value"))?,
            )),
            ProbabilisticExact::Rational(value) if target.is_none() => {
                self.rational(&value.numerator, &value.denominator)
            }
            ProbabilisticExact::Quantity { unit, magnitude } => {
                let magnitude = self.rational(&magnitude.numerator, &magnitude.denominator)?;
                let source = self
                    .package
                    .node_key(unit)
                    .ok_or_else(|| self.pending("probabilistic-measure-unit"))?;
                let target = target.ok_or_else(|| self.pending("probabilistic-measure-unit"))?;
                if &source == target {
                    return Ok(magnitude);
                }
                self.package
                    .units
                    .probability_quantity_value(&magnitude, &source, target)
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
    ) -> Result<Bound, BareClauseRefusal> {
        let value = self.value(&bound.value, unit)?;
        Ok(match bound.direction {
            BoundDirection::AtLeast => Bound::AtLeast(value),
            BoundDirection::AtMost => Bound::AtMost(value),
        })
    }

    #[implements("FR-940-AC-39")]
    fn reward(&self) -> Result<(Identifier, Option<NodeKey>), BareClauseRefusal> {
        let mut selected_name = None;
        let mut selected_functions = std::collections::BTreeSet::new();
        for id in &self.read.rewards {
            let key = self
                .package
                .node_key(id)
                .ok_or_else(|| self.pending("probabilistic-reward"))?;
            let node = self
                .package
                .node_by_key(&key)?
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
            selected_functions.insert(
                self.package
                    .node_key(target)
                    .ok_or_else(|| self.pending("probabilistic-reward"))?,
            );
        }
        let name = selected_name.ok_or_else(|| self.pending("probabilistic-reward"))?;
        let read = self
            .package
            .probabilistic()
            .map_err(|_| self.pending("probabilistic-reward"))?;
        let mut result = None;
        for reward in read
            .rewards
            .iter()
            .filter(|reward| selected_functions.contains(&reward.function))
        {
            let projection = self.package.project_clause_function(&reward.function)?;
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
        let name = Identifier::new(name).map_err(|_| self.pending("probabilistic-reward"))?;
        Ok((name, unit))
    }

    #[implements("FR-940-AC-39")]
    fn weight(
        &self,
        weighting: ProbabilisticWeighting,
    ) -> Result<Option<Weighting>, BareClauseRefusal> {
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
    ) -> Result<Option<NodeKey>, BareClauseRefusal> {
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
                )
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
    ) -> Result<(u64, Option<Rational>), BareClauseRefusal> {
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
            )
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
    ) -> Result<BoundedMeasure, BareClauseRefusal> {
        match measure {
            ProbabilisticMeasure::Fraction {
                predicate,
                window,
                weighting,
            } => {
                let (window, timed_window) = self.horizon(window, time_unit)?;
                Ok(BoundedMeasure::Fraction(
                    filament_checked::construct::fraction_measure(
                        self.predicate(predicate)?,
                        window,
                        timed_window,
                        self.weight(*weighting)?,
                    ),
                ))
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
