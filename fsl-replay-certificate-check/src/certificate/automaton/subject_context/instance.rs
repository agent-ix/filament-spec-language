// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker instancing over resolved checked declarations and the admitted model.

use filament_checked::model::temporal::Activation;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::{NodeKey, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::automaton::{
    ContextBinding, ContextBindingValue, NotTranslated, SubjectKind, TranslationRefusal,
};
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{ModelCheckInput, ModelSystem};
use fsl_foundation::exec::Exec;
use ix_trace_rs::implements;

use super::super::shape::{closure_shape, invariant_atom};
use super::super::translate::{translate, translate_counted, AutomatonKind, PropertyAutomaton};
use super::bounded::Bounded;
use super::buchi::BuchiKeys;
use super::context;
use super::safety::{is_safety_translated, Safety, SafetyKeys};
use crate::certificate::subject::own_invariant;
use fsl_replay_base::model_check::identity::ClauseRootRefusal;
use fsl_replay_base::model_check::item::{CheckItem, ItemRefusal};

/// Checker execution strategies; their contents are built here from checked syntax.
#[derive(Debug)]
pub(crate) enum Translation {
    Safety(Safety),
    Monitored(SafetyKeys),
    Bounded(Bounded),
    Liveness(Box<LivenessTranslation>),
}

/// The checker's own strategy state, reconstructed from its checked clause.
#[derive(Debug)]
pub(crate) struct LivenessTranslation {
    pub(crate) automaton: PropertyAutomaton,
    pub(crate) keys: BuchiKeys,
}

/// Settings that determine how a checked clause is translated for one subject.
pub(crate) struct TranslationOptions {
    pub(crate) subject_kind: SubjectKind,
    pub(crate) max_automaton_states: u64,
    pub(crate) identity: IdentityLimits,
    pub(crate) capture_read: bool,
    pub(crate) each_activate: bool,
}

impl Translation {
    /// Resolve a carried native key before it participates in membership.
    #[implements("FR-338-AC-25")]
    #[implements("FR-259-AC-7")]
    pub(crate) fn admit(&self, octets: &[u8]) -> Result<(), fsl_eval::automaton::KeyRefusal> {
        match self {
            Self::Safety(translation) => translation.admit(octets).map(|_| ()),
            Self::Monitored(keys) => keys.admit(octets).map(|_| ()),
            Self::Bounded(translation) => translation.admit(octets).map(|_| ()),
            Self::Liveness(translation) => translation.keys.admit(octets).map(|_| ()),
        }
    }
}

/// Build each checker's execution strategy in the model's canonical binding order.
///
/// `clause` and `over_parameter` come from the checker's retained declaration
/// lookup for `item`, including its existing emission/read budget and cancellation
/// handling. Neither is a producer translation or a producer-selected identity.
/// The model and input are the checker's admitted values, with the invocation's
/// original reference ledger; this function creates no input, system or ledger.
#[implements("FR-338-AC-1", "FR-338-AC-4", "FR-338-AC-25", "FR-951-AC-1")]
#[implements("FR-255-AC-49", "FR-259-AC-6", "FR-259-AC-7")]
#[implements("FR-338-AC-27")]
pub(crate) fn instances_for(
    item: &CheckItem<'_>,
    clause: Option<&CheckedTemporalClause>,
    over_parameter: Option<&NodeKey>,
    input: &ModelCheckInput<'_>,
    system: &ModelSystem<'_>,
    options: TranslationOptions,
    exec: &Exec<'_>,
) -> Result<Vec<(Option<ModelInstance>, Translation)>, ItemRefusal> {
    let TranslationOptions {
        subject_kind,
        max_automaton_states,
        identity,
        capture_read,
        each_activate,
    } = options;
    let derived = |translation| vec![(None, Translation::Safety(translation))];
    match item {
        CheckItem::DeadlockFreedom => Ok(derived(
            Safety::deadlock_freedom_with_limits(identity)
                .map_err(|_| ItemRefusal::DeadlockContext)?,
        )),
        CheckItem::RaceFreedom => Ok(derived(
            Safety::race_freedom_with_limits(identity).map_err(|_| ItemRefusal::RaceContext)?,
        )),
        CheckItem::Invariant { node, claim } => {
            let declaration = own_invariant(input, node, claim)?;
            let occurrence =
                OccurrenceKey::new(declaration.node.clone(), declaration.claim.clone());
            Ok(derived(
                Safety::state_invariant_with_limits(occurrence, identity)
                    .map_err(|_| ItemRefusal::InvariantContext)?,
            ))
        }
        CheckItem::LoopInvariant { repeat } => Ok(derived(
            Safety::loop_invariant_with_limits(*repeat, identity)
                .map_err(|_| ItemRefusal::LoopProofContext)?,
        )),
        CheckItem::LoopTermination { repeat } => Ok(derived(
            Safety::loop_termination_with_limits(*repeat, identity)
                .map_err(|_| ItemRefusal::LoopProofContext)?,
        )),
        CheckItem::Clause { claim } => {
            let clause = clause.ok_or_else(|| {
                ItemRefusal::Fault(InternalFault::new(
                    "check-item",
                    "a-clause-item-has-its-clause",
                ))
            })?;
            let cancel = exec.bounds().cancel();
            if cancel.poll() {
                let cause = cancel.cause().ok_or_else(|| {
                    ItemRefusal::Fault(InternalFault::new(
                        "model-check-item",
                        "a-cancelled-handle-has-a-cause",
                    ))
                })?;
                return Err(ItemRefusal::ClauseRoot(ClauseRootRefusal::Cancelled(cause)));
            }
            let over = &clause.over().1;
            let evaluator_clause = clause;
            let bindings = system
                .claim_bindings(over)
                .map_err(ItemRefusal::Unbounded)?
                .into_instances();
            let maximum = u64::BITS as usize;
            if bindings.len() > maximum {
                return Err(ItemRefusal::TooManyBindings {
                    count: bindings.len(),
                    max: maximum,
                });
            }
            bindings
                .into_iter()
                .map(|instance| {
                    let binding = match (over_parameter, over) {
                        (Some(parameter), ValueType::Reference(object_type)) => {
                            system
                                .bound_reference(object_type.clone(), &instance)
                                .map_err(ItemRefusal::Fault)?;
                            vec![ContextBinding {
                                parameter: parameter.clone(),
                                value: ContextBindingValue::Instance(instance.key.clone()),
                            }]
                        }
                        _ => Vec::new(),
                    };
                    let mut context = context::clause(evaluator_clause, (*claim).clone(), binding);
                    if each_activate {
                        context.activation = fsl_eval::automaton::ContextActivation::EachActivate;
                    }
                    let translation = if capture_read {
                        Translation::Monitored(SafetyKeys::clause_with_limits(
                            evaluator_clause,
                            &context,
                            subject_kind,
                            identity,
                        )?)
                    } else if closure_shape(evaluator_clause).is_some() {
                        if matches!(clause.activation(), Activation::Each { .. })
                            && subject_kind == SubjectKind::Protocol
                        {
                            return Err(TranslationRefusal::NotTranslated(NotTranslated).into());
                        }
                        Translation::Bounded(Bounded::clause_with_limits(
                            evaluator_clause,
                            &context,
                            identity,
                        )?)
                    } else if clause.property_form() == Some(PropertyForm::Liveness) {
                        let automaton = match subject_kind {
                            SubjectKind::Ordinary => {
                                translate(evaluator_clause, max_automaton_states)
                            }
                            SubjectKind::Protocol => {
                                translate_counted(evaluator_clause, max_automaton_states)
                            }
                        }
                        .map_err(ItemRefusal::Automaton)?;
                        if automaton.kind() == AutomatonKind::Liveness {
                            let keys = BuchiKeys::clause_with_limits(
                                evaluator_clause,
                                &context,
                                subject_kind,
                                identity,
                            )
                            .map_err(ItemRefusal::Translation)?;
                            Translation::Liveness(Box::new(LivenessTranslation { automaton, keys }))
                        } else {
                            Translation::Safety(Safety::reachable_invariant_with_limits(
                                evaluator_clause,
                                &context,
                                identity,
                            )?)
                        }
                    } else if invariant_atom(evaluator_clause).is_none()
                        && is_safety_translated(evaluator_clause)
                    {
                        Translation::Monitored(
                            SafetyKeys::clause_with_limits(
                                evaluator_clause,
                                &context,
                                subject_kind,
                                identity,
                            )
                            .map_err(ItemRefusal::Translation)?,
                        )
                    } else {
                        Translation::Safety(Safety::reachable_invariant_with_limits(
                            evaluator_clause,
                            &context,
                            identity,
                        )?)
                    };
                    Ok((Some(instance), translation))
                })
                .collect()
        }
    }
}
