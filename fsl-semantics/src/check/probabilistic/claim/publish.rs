// SPDX-License-Identifier: AGPL-3.0-or-later
//! Publication of a checked probabilistic claim (FR-400): the provider's
//! `CheckedProbabilisticClaim` and the FSL-only [`ClaimFacts`] that go with
//! it, built once from the checker's [`ClaimDraft`], and the package
//! admission of a claim.

use std::collections::BTreeMap;

use filament_checked::construct;
use filament_checked::model::probabilistic as provider;
use fsl_foundation::Span;

use super::{
    ActivationDraft, ClaimDraft, ClockPartDraft, EventDraft, FractionDraft, MeasureDraft,
    PackageProbabilityClaimBody, PackageProbabilityClaimForm, PredicateBody, PredicateDraft,
    ProbFormDraft, ReachDraft, TemporalFormulaDraft,
};
use crate::check::source_facts::{ClaimFacts, ClaimPredicateFacts, ClockPartFacts};

/// What publication collects beside the provider records, in the order of
/// [`crate::check::source_facts::form_predicates`].
#[derive(Default)]
struct Collected {
    predicates: Vec<ClaimPredicateFacts>,
    formula_normal_forms: Vec<Option<Vec<u8>>>,
    elapsed_spans: Vec<Span>,
}

impl Collected {
    fn predicate(&mut self, predicate: PredicateDraft) -> provider::CheckedPredicate {
        let (predicate, facts) = predicate.publish();
        self.predicates.push(facts);
        predicate
    }

    fn fraction(&mut self, fraction: FractionDraft) -> provider::FractionMeasure {
        let FractionDraft {
            predicate,
            window,
            timed_window,
            weight,
        } = fraction;
        construct::fraction_measure(self.predicate(predicate), window, timed_window, weight)
    }

    fn measure(&mut self, measure: MeasureDraft) -> provider::BoundedMeasure {
        match measure {
            MeasureDraft::Accumulate {
                reward,
                from,
                until,
                within,
                timed_within,
            } => provider::BoundedMeasure::Accumulate {
                reward,
                from: Box::new(self.predicate(*from)),
                until: Box::new(self.predicate(*until)),
                within,
                timed_within,
            },
            MeasureDraft::Steps {
                from,
                until,
                within,
                timed_within,
            } => provider::BoundedMeasure::Steps {
                from: Box::new(self.predicate(*from)),
                until: Box::new(self.predicate(*until)),
                within,
                timed_within,
            },
            MeasureDraft::Elapsed {
                span,
                from,
                until,
                within,
            } => {
                self.elapsed_spans.push(span);
                provider::BoundedMeasure::Elapsed {
                    from: Box::new(self.predicate(*from)),
                    until: Box::new(self.predicate(*until)),
                    within,
                }
            }
            MeasureDraft::Fraction(fraction) => {
                provider::BoundedMeasure::Fraction(self.fraction(fraction))
            }
        }
    }

    fn event(&mut self, event: EventDraft) -> provider::Event {
        match event {
            EventDraft::Formula {
                formula,
                horizon,
                timed_horizon,
            } => {
                let TemporalFormulaDraft {
                    formula,
                    conditions,
                    normal_form,
                } = formula;
                self.formula_normal_forms.push(normal_form);
                let conditions = conditions
                    .into_iter()
                    .map(|(index, condition)| (index, self.predicate(condition)))
                    .collect();
                provider::Event::Formula {
                    formula: construct::checked_probabilistic_temporal_formula(formula, conditions),
                    horizon,
                    timed_horizon,
                }
            }
            EventDraft::Compare { measure, bound } => provider::Event::Compare {
                measure: self.measure(measure),
                bound,
            },
        }
    }

    fn form(&mut self, form: ProbFormDraft) -> provider::ProbForm {
        match form {
            ProbFormDraft::Probability { bound, event } => provider::ProbForm::Probability {
                bound,
                event: self.event(event),
            },
            ProbFormDraft::Quantile {
                q,
                measure,
                threshold,
            } => provider::ProbForm::Quantile {
                q,
                measure: self.measure(measure),
                threshold,
            },
            ProbFormDraft::MeanOfFraction { bound, fraction } => {
                provider::ProbForm::MeanOfFraction {
                    bound,
                    fraction: self.fraction(fraction),
                }
            }
            ProbFormDraft::LongRunFraction {
                bound,
                predicate,
                weight,
            } => provider::ProbForm::LongRunFraction {
                bound,
                predicate: self.predicate(predicate),
                weight,
            },
            ProbFormDraft::Reach { bound, target } => provider::ProbForm::Reach {
                bound,
                target: match target {
                    ReachDraft::Eventually(predicate) => {
                        provider::ReachTarget::Eventually(self.predicate(predicate))
                    }
                    ReachDraft::Until(left, right) => {
                        let left = self.predicate(left);
                        provider::ReachTarget::Until(left, self.predicate(right))
                    }
                    ReachDraft::Always(predicate) => {
                        provider::ReachTarget::Always(self.predicate(predicate))
                    }
                },
            },
            ProbFormDraft::ExpectedReward {
                bound,
                reward,
                until,
            } => provider::ProbForm::ExpectedReward {
                bound,
                reward,
                until: self.predicate(until),
            },
            ProbFormDraft::MeanTime { bound, until } => provider::ProbForm::MeanTime {
                bound,
                until: self.predicate(until),
            },
        }
    }
}

impl PredicateDraft {
    /// The provider predicate and its facts. A clock-reading predicate keeps
    /// its parts, each with its constraints' sites and its data predicate.
    pub(crate) fn publish(mut self) -> (provider::CheckedPredicate, ClaimPredicateFacts) {
        let slot_names = std::mem::take(&mut self.slot_names);
        let normal_form = self.normal_form.take();
        let slots = self.slots;
        let body = std::mem::replace(&mut self.body, PredicateBody::Clocked);
        if let Some(parts) = self.clock.take() {
            let mut published = Vec::with_capacity(parts.len());
            let mut part_facts = Vec::with_capacity(parts.len());
            for part in parts {
                let ClockPartDraft { data, clocks } = part;
                let (data, data_facts) = match data {
                    None => (None, None),
                    Some(data) => {
                        let (data, facts) = (*data).publish();
                        (Some(data), Some(Box::new(facts)))
                    }
                };
                let (constraints, sites): (Vec<_>, Vec<_>) = clocks.into_iter().unzip();
                published.push(construct::claim_clock_part(data, constraints));
                part_facts.push(ClockPartFacts {
                    sites,
                    data: data_facts,
                });
            }
            return (
                construct::checked_clocked_predicate(slots, published),
                ClaimPredicateFacts {
                    slot_names,
                    normal_form,
                    parts: part_facts,
                },
            );
        }
        let (body, package) = match body {
            PredicateBody::Source(body) => (Some(body), None),
            PredicateBody::Package { claim, node } => (None, Some((claim, node))),
            PredicateBody::Clocked => (None, None),
        };
        (
            construct::checked_probabilistic_predicate(body, package, slots),
            ClaimPredicateFacts {
                slot_names,
                normal_form,
                parts: Vec::new(),
            },
        )
    }
}

impl ClaimDraft {
    /// The provider claim and its facts. Every stage that builds a claim has
    /// run: the draft is consumed.
    pub(crate) fn publish(self) -> (provider::CheckedProbabilisticClaim, ClaimFacts) {
        let Self {
            name,
            span,
            subject,
            profile,
            scheduler,
            fairness,
            fairness_declaring,
            activation,
            form,
            confidence,
            over,
            normal_form,
            declared,
            content,
            occurrence,
            time_unit,
            statement,
        } = self;
        let mut collected = Collected::default();
        let (activation, guard_slot_names, guard_normal_form) = match activation {
            ActivationDraft::Origin => (
                construct::claim_activation(None, None, None),
                Vec::new(),
                None,
            ),
            ActivationDraft::Each {
                binder,
                value_type,
                guard,
                guard_slots,
                guard_slot_names,
                guard_normal_form,
                package_guard,
            } => {
                let guard = match (guard, package_guard) {
                    (Some(body), _) => Some(construct::checked_probabilistic_predicate(
                        Some(*body),
                        None,
                        guard_slots,
                    )),
                    (None, Some(package)) => Some(construct::checked_probabilistic_predicate(
                        None,
                        Some((package.claim, package.node)),
                        guard_slots,
                    )),
                    (None, None) => None,
                };
                (
                    construct::claim_activation(Some(binder), Some(value_type), guard),
                    guard_slot_names,
                    guard_normal_form,
                )
            }
        };
        let form = collected.form(form);
        let temporal = crate::check::temporal_profile_from_identity(profile.identity())
            .expect("checked probabilistic claims have a recognized temporal profile");
        let claim = construct::checked_probabilistic_claim(
            name,
            subject,
            temporal,
            scheduler,
            fairness,
            activation,
            form,
            confidence,
            over.map(|over| {
                let node = over.node().cloned();
                (over.name, over.value_type, node)
            }),
        );
        let facts = ClaimFacts {
            span,
            profile: Some(profile),
            fairness_declaring,
            normal_form,
            declared,
            content,
            occurrence,
            time_unit,
            statement,
            guard_slot_names,
            guard_normal_form,
            predicates: collected.predicates,
            formula_normal_forms: collected.formula_normal_forms,
            elapsed_spans: collected.elapsed_spans,
        };
        (claim, facts)
    }
}

/// FR-940-AC-39, FR-940-AC-58: the provider claim of an admitted exact
/// claim, without a source body or checked graph, and its facts. The caller
/// supplies the facts from the strict package reader and retains the claim
/// in the model it builds with `package_probabilistic_model`.
///
/// FSL-only facts it sets: `span`, `profile`, `fairness_declaring`,
/// `declared` (the declaration index), `occurrence` and `time_unit`; the
/// normal form, content, statement, guard slot names, guard normal form,
/// predicate facts and formula normal form stay empty, and the `elapsed`
/// measure's span is the one the form names.
#[ix_trace_rs::implements("FR-940-AC-39", "FR-940-AC-58", "FR-531-AC-80")]
pub fn package_claim(
    form: PackageProbabilityClaimForm,
) -> (provider::CheckedProbabilisticClaim, ClaimFacts) {
    let PackageProbabilityClaimForm {
        occurrence,
        name,
        span,
        declaration_index,
        subject,
        profile,
        scheduler,
        fairness,
        fairness_declaring,
        over,
        over_node,
        time_unit,
        activation,
        confidence,
        form,
    } = form;
    let package_predicate = |node, slots| {
        construct::checked_probabilistic_predicate(None, Some((occurrence.clone(), node)), slots)
    };
    let mut elapsed_spans = Vec::new();
    let form = match form {
        PackageProbabilityClaimBody::Projected {
            form,
            elapsed_spans: spans,
        } => {
            elapsed_spans = spans;
            *form
        }
        PackageProbabilityClaimBody::Formula {
            formula,
            horizon,
            bound,
        } => provider::ProbForm::Probability {
            bound,
            event: provider::Event::Formula {
                formula,
                horizon,
                timed_horizon: None,
            },
        },
        PackageProbabilityClaimBody::Eventually {
            predicate,
            slots,
            bound,
        } => provider::ProbForm::Reach {
            bound,
            target: provider::ReachTarget::Eventually(package_predicate(predicate, slots)),
        },
        PackageProbabilityClaimBody::MeanTime {
            until,
            slots,
            bound,
        } => provider::ProbForm::MeanTime {
            bound,
            until: package_predicate(until, slots),
        },
        PackageProbabilityClaimBody::ElapsedQuantile {
            q,
            from,
            from_slots,
            until,
            until_slots,
            span,
            within,
            threshold,
        } => {
            elapsed_spans.push(span);
            provider::ProbForm::Quantile {
                q,
                measure: provider::BoundedMeasure::Elapsed {
                    from: Box::new(package_predicate(from, from_slots)),
                    until: Box::new(package_predicate(until, until_slots)),
                    within,
                },
                threshold: *threshold,
            }
        }
    };
    let activation = match activation {
        None => construct::claim_activation(None, None, None),
        Some(each) => {
            let slots = each.guard.as_ref().map_or(0, |(_, slots)| *slots);
            let guard = each.guard.map(|(node, _)| {
                construct::checked_probabilistic_predicate(
                    None,
                    Some((occurrence.clone(), node)),
                    slots,
                )
            });
            construct::claim_activation(Some(each.binder), Some(Box::new(each.value_type)), guard)
        }
    };
    let temporal = crate::check::temporal_profile_from_identity(profile.identity())
        .expect("admitted probabilistic claims have a recognized temporal profile");
    let claim = construct::checked_probabilistic_claim(
        name,
        subject,
        temporal,
        scheduler,
        fairness,
        activation,
        form,
        confidence,
        over.map(|(name, object)| {
            (
                name,
                filament_exact::ValueType::Reference(object),
                over_node,
            )
        }),
    );
    let facts = ClaimFacts {
        span,
        profile: Some(profile),
        fairness_declaring,
        declared: declaration_index,
        occurrence: Some(occurrence),
        time_unit,
        elapsed_spans,
        predicates: Vec::new(),
        normal_form: None,
        content: None,
        statement: None,
        guard_slot_names: Vec::new(),
        guard_normal_form: None,
        formula_normal_forms: Vec::new(),
    };
    (claim, facts)
}

/// FR-940-AC-39, FR-940-AC-58: the provider temporal formula of an admitted
/// bounded formula whose atoms are package predicates of `claim`, and its
/// checked step horizon.
///
/// # Errors
/// The package arena or horizon refusal, or `Shape` for a missing, extra,
/// source-backed or foreign-claim predicate.
#[ix_trace_rs::implements("FR-940-AC-39", "FR-940-AC-58")]
pub fn package_temporal_formula(
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    nodes: &[crate::check::temporal_clause::PackageFormulaNode],
    conditions: BTreeMap<usize, provider::CheckedPredicate>,
) -> Result<
    (provider::CheckedTemporalFormula, u64),
    crate::check::temporal_clause::PackageClauseRefusal,
> {
    use crate::check::temporal_clause::{package_horizon, PackageClauseRefusal};
    use filament_checked::model::temporal::FormulaNode;
    let (formula, _) = crate::check::temporal_clause::package::package_formula(nodes)?;
    let atoms = formula
        .nodes()
        .iter()
        .enumerate()
        .filter_map(|(index, node)| matches!(node, FormulaNode::Holds { .. }).then_some(index))
        .collect::<Vec<_>>();
    if atoms.len() != conditions.len()
        || atoms.iter().any(|index| {
            conditions
                .get(index)
                .is_none_or(|predicate| predicate.package_claim() != Some(claim))
        })
    {
        return Err(PackageClauseRefusal::Shape);
    }
    let horizon = package_horizon(formula.nodes())?;
    Ok((
        construct::checked_probabilistic_temporal_formula(formula, conditions),
        horizon,
    ))
}
