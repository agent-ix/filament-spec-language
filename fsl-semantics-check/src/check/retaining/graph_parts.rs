// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pieces of the retaining stages that read only their inputs.

use super::*;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_forms::{ExpressionSpans, ProtocolDeclarationForm};
use fsl_foundation::Span;

/// The refusals for declarations that check but that no S4 emission writes
/// yet: empty when each enabled emission writes them all.
pub(super) fn unwritten_members(
    emit_refinements: bool,
    emit_timed: bool,
    declarations: &[RefinementDeclaration],
    refinements: &[RefinementDraft],
    timed_models: &[timed_model::TimedModelDraft],
) -> Vec<SemanticCheckRefusal> {
    let mut unwritten = Vec::new();
    if !emit_refinements {
        unwritten.extend(declarations.iter().filter_map(|declaration| {
            // FR-136-AC-12: a subject without exactly one state machine is
            // refused by name before the generic not-emitted refusal. S3
            // checked every declaration (an unchecked one refused above
            // and returned), so a declaration with no checked refinement
            // is a broken invariant, never a silent not-emitted.
            let Some(checked) = refinements
                .iter()
                .find(|checked| checked.name() == declaration.form.name.name)
            else {
                return Some(SemanticCheckRefusal {
                    location: Location::root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "S3",
                            "refinement-declaration-checked",
                        ),
                    )))),
                });
            };
            (!checked.v2_emittable()).then(|| {
                refinement::not_emitted(declaration.form.name.name.clone(), declaration.form.span)
            })
            // `None` means this checked declaration is included by the
            // current V2 emission slice.
        }));
    }
    if !emit_timed {
        unwritten.extend(timed_models.iter().filter_map(timed_model::not_emitted));
    }
    unwritten
}

/// The class table each protocol declaration contributes to the graph.
pub(super) fn protocol_classes(
    self_protocols: &[ProtocolDeclarationForm],
    protocol_places: &[Option<usize>],
    protocol_bindings: &[Vec<protocol_clause::BoundAttempt>],
    checked_protocols: &[protocol_clause::ProtocolDraft],
    lowered_protocol_members: &BTreeMap<String, crate::check::lowering::AdmittedProtocolMembers>,
    types: &TypeEnvironment,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<BTreeMap<String, refinement::ImportedProtocolClasses>, filament_exact::Stop> {
    self_protocols
        .iter()
        .enumerate()
        .filter_map(|(source_index, form)| {
            let checked_index = protocol_places.get(source_index).copied().flatten()?;
            Some((
                form,
                protocol_bindings.get(checked_index)?,
                checked_protocols.get(checked_index)?,
            ))
        })
        .map(|(form, attempts, checked)| {
            let mut classes =
                refinement::ProtocolClasses::of(form, checked, attempts, types, exact)?;
            if let Some(keys) = lowered_protocol_members
                .iter()
                .find(|(name, _)| *name == &form.name.name)
                .map(|(_, keys)| keys)
            {
                let mut binder_type_nodes = BTreeMap::new();
                for binder in &keys.binders {
                    if let Some(introducing) = binder.introducing() {
                        binder_type_nodes
                            .entry(introducing)
                            .or_insert_with(Vec::new)
                            .push(binder.semantic_type().clone());
                    }
                }
                classes.binder_type_nodes = Some(binder_type_nodes);
                classes.trigger_type_nodes = match &form.activation {
                    fsl_forms::ActivationForm::Each { parameter, .. } => Some(
                        keys.binders
                            .iter()
                            .filter(|binder| binder.name() == parameter.name.name)
                            .map(|binder| binder.semantic_type().clone())
                            .collect(),
                    ),
                    fsl_forms::ActivationForm::Origin => None,
                };
            }
            Ok((
                form.name.name.clone(),
                refinement::ImportedProtocolClasses {
                    classes,
                    model_selections: checked
                        .roles
                        .iter()
                        .filter_map(|role| role.model_selection().map(str::to_owned))
                        .collect(),
                    object_types: checked
                        .roles
                        .iter()
                        .filter_map(|role| role.context().cloned())
                        .collect(),
                },
            ))
        })
        .collect()
}

/// Locate each hyper clause's slots, skips, fairness constraints and finite
/// bodies (FR-488 "Outputs") at the clause or conjunct that declares them.
pub(super) fn record_hyper_spans(
    checked_hyper: &[hyper_clause::HyperClauseDraft],
    checked_finite_hyper: &[hyper_clause::CheckedFiniteHyperClause],
    type_spans: &mut BTreeMap<String, Span>,
    site_spans: &mut BTreeMap<String, ExpressionSpans>,
) {
    for (index, clause) in checked_hyper.iter().enumerate() {
        use hyper_clause::lowering::{hyper_site, Site};
        for slot in 0..clause.atom_slots().len() {
            type_spans.insert(hyper_site(index, Site::Slot(slot)), clause.span());
        }
        for skipped in 0..clause.align_skip().len() {
            type_spans.insert(hyper_site(index, Site::AlignSkip(skipped)), clause.span());
        }
        for (quantifier, spans) in clause.facts.fairness_spans().iter().enumerate() {
            for (constraint, span) in spans.iter().enumerate() {
                type_spans.insert(
                    hyper_site(index, Site::Fairness(quantifier, constraint)),
                    *span,
                );
            }
        }
        for (part, at) in clause.facts.conjuncts() {
            let (conjunct, facts, make): (_, _, fn(usize, usize) -> Site) = match part {
                hyper_clause::MatchPart::Universal => (
                    clause.mu_universal().get(at),
                    clause.facts.mu_universal().get(at),
                    Site::UniversalSlot,
                ),
                hyper_clause::MatchPart::Existential => (
                    clause.mu_existential().get(at),
                    clause.facts.mu_existential().get(at),
                    Site::ExistentialSlot,
                ),
            };
            let (Some(conjunct), Some(facts)) = (conjunct, facts) else {
                continue;
            };
            for slot in 0..conjunct.slots().len() {
                type_spans.insert(hyper_site(index, make(at, slot)), facts.span());
            }
        }
    }
    for (finite_index, clause) in checked_finite_hyper.iter().enumerate() {
        use hyper_clause::lowering::{hyper_site, Site};
        let index = checked_hyper.len() + finite_index;
        type_spans.insert(hyper_site(index, Site::Claim), clause.span());
        type_spans.insert(hyper_site(index, Site::FiniteDomain), clause.span());
        site_spans.insert(
            format!("finite hyper {} body", clause.name()),
            clause.body_spans().clone(),
        );
        for slot in 0..clause.body_parameters().len() {
            type_spans.insert(hyper_site(index, Site::FiniteSlot(slot)), clause.span());
        }
    }
}

/// Lower each `urgent when` predicate's expression node, which its `urgency`
/// node references (FR-230, FSpec FR-322 "Timed-model nodes"). Whether the
/// check was cancelled meanwhile.
pub(super) fn lower_urgency_predicates(
    lowering: &mut crate::check::lowering::Lowering<'_>,
    timed_models: &mut [timed_model::TimedModelDraft],
    refusals: &mut Vec<SemanticCheckRefusal>,
    cancel: &Cancel,
) -> bool {
    for model in timed_models.iter_mut() {
        let mut lowered = Vec::new();
        for (index, predicate) in model.urgency_predicates() {
            let Some(filament_checked::model::timed::CheckedUrgency::When {
                context,
                alternatives,
                ..
            }) = model.urgency().get(index)
            else {
                continue;
            };
            let sites: Vec<_> = predicate
                .sites
                .iter()
                .map(|(site, _)| timed_model::site_location(site))
                .collect();
            match lowering.timed_state(
                model.clocks(),
                context.clone(),
                alternatives,
                model.urgency_alternative_facts(index),
                &sites,
            ) {
                Ok(key) => lowered.push((index, key)),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return true;
                    }
                }
            }
        }
        model.set_urgency_predicate_nodes(lowered);
    }
    false
}
