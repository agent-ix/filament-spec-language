// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned atom binding, cross-component agreement and match evaluation.
//!
//! Actual B6 model observations, rows and literal admission are borrowed from
//! the original systems. Checked bodies execute only through the independent
//! checker body adapter, on the caller's original per-evaluation meter.

use crate::model_check::hyper_replay::matcher::step_value;
use crate::certificate::subject::SubjectPackage;
use crate::model_check::finite_hyper_replay::checked_body;
use filament_checked::key::DeclarationKey;
use filament_checked::model::hyper::{CheckedHyperClause, QuantifierKind, StepRead};
use filament_checked::model::temporal::{FormulaNode, FormulaNodeId};
use filament_checked::node::NodeKind;
use filament_eval::CallFailure;
use filament_exact::{Cancel, EffectiveId, Meter, ObjectReference, Value};
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::hyper::{
    HyperSlot, MatchIncomplete, MatchPart, MatchReading, ParameterBinding, StepLabel,
};
use fsl_eval::model_subject::{AtomStop, ModelInstance};
use fsl_eval::simulation::model::{
    rows_of, state_document, verdict, ClauseOutcome, LettersRefusal, ModelSimState, ModelSystem,
    ObservedModelState as Observed, ReferenceBinding, ReferenceBindings, Verdict,
};
use fsl_eval::simulation::{ExpansionStop, StateKey};
use fsl_eval::temporal::AtomReading;
use fsl_semantics::CheckedGraph;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

type Cached = Option<(StateKey, Rc<Observed>)>;

pub(crate) struct Reader<'r, 's> {
    package: &'r SubjectPackage<'s>,
    clause: &'r CheckedHyperClause,
    systems: Vec<&'r ModelSystem<'s>>,
    reference_bindings: Vec<ReferenceBindings>,
    overlapping: Vec<BTreeSet<DeclarationKey>>,
    observed: Vec<RefCell<Cached>>,
    cancel: &'r Cancel,
}

impl<'r, 's> Reader<'r, 's> {
    pub(crate) fn new(
        package: &'r SubjectPackage<'s>,
        clause: &'r CheckedHyperClause,
        systems: Vec<&'r ModelSystem<'s>>,
        cancel: &'r Cancel,
    ) -> Result<Self, LettersRefusal> {
        if systems.len() != clause.quantifiers().len() {
            return Err(LettersRefusal::ComponentsMismatch);
        }
        let evaluator = systems
            .first()
            .ok_or(LettersRefusal::ComponentsMismatch)?
            .input()
            .evaluator;
        let mut reference_bindings = Vec::with_capacity(systems.len());
        for system in &systems {
            // This is the existing B6 subject-reference admission operation,
            // not atom evaluation or hyper-product construction.
            reference_bindings.push(evaluator.hyper_reference_bindings(clause, system)?);
        }
        let literals = literals(package, clause)?;
        for (object_type, identity) in &literals {
            let mut first: Option<(usize, Option<&ReferenceBinding>)> = None;
            for (component, (system, bindings)) in
                systems.iter().zip(&reference_bindings).enumerate()
            {
                if system
                    .reference_model()
                    .type_key(object_type.clone())
                    .is_none()
                {
                    continue;
                }
                let current = bindings.get(object_type, identity);
                if let Some((first_component, first_binding)) = first {
                    if first_binding != current {
                        let identity = identity
                            .iter()
                            .map(|byte| format!("{byte:02x}"))
                            .collect::<String>();
                        return Err(LettersRefusal::ReferenceBindingsDisagree {
                            object_type: format!("{object_type:?}"),
                            identity,
                            components: vec![first_component, component],
                            bindings: vec![format!("{first_binding:?}"), format!("{current:?}")],
                        });
                    }
                } else {
                    first = Some((component, current));
                }
            }
        }
        let mut overlapping = Vec::new();
        for slot in clause.atom_slots() {
            let object = parameter_type(clause, slot.parameter())?;
            let system = systems
                .get(slot.trace())
                .ok_or(LettersRefusal::ComponentsMismatch)?;
            system
                .reference_model()
                .type_key(object.clone())
                .ok_or(LettersRefusal::OverTypeUndeclared)?;
            overlapping.push(
                system
                    .populations()
                    .iter()
                    .filter(|population| system.overlaps(population, object.clone()))
                    .map(|population| population.key.clone())
                    .collect(),
            );
        }
        Ok(Self {
            package,
            clause,
            observed: systems.iter().map(|_| RefCell::new(None)).collect(),
            systems,
            reference_bindings,
            overlapping,
            cancel,
        })
    }

    fn observe(&self, component: usize, state: &ModelSimState) -> Result<Rc<Observed>, AtomStop> {
        let system = self
            .systems
            .get(component)
            .ok_or_else(|| fault("a-component-has-a-system"))?;
        let cache = self
            .observed
            .get(component)
            .ok_or_else(|| fault("a-component-has-a-system"))?;
        let key = system
            .canonical_state_key(state)
            .map_err(|_| AtomStop::Unobservable(stop(BROKEN)))?;
        let known = cache
            .borrow()
            .as_ref()
            .filter(|(known, _)| *known == key)
            .map(|(_, observed)| Rc::clone(observed));
        if let Some(observed) = known {
            return Ok(observed);
        }
        let observation = system
            .reference_model()
            .observation(state.state(), state_document())
            .map_err(|_| AtomStop::Unobservable(stop(BROKEN)))?;
        let rows = rows_of(system, state.state()).map_err(AtomStop::Unobservable)?;
        let observed = Rc::new(Observed { observation, rows });
        *cache.borrow_mut() = Some((key, Rc::clone(&observed)));
        Ok(observed)
    }

    fn slot(
        &self,
        index: usize,
        observed: &Observed,
        instance: &ModelInstance,
    ) -> Result<HyperSlot, AtomStop> {
        let slot = self
            .clause
            .atom_slots()
            .get(index)
            .ok_or_else(|| fault("a-slot-is-a-slot-of-the-clause"))?;
        let system = self
            .systems
            .get(slot.trace())
            .ok_or_else(|| fault("a-component-has-a-system"))?;
        let object = parameter_type(self.clause, slot.parameter())
            .map_err(|_| fault("a-parameter-is-a-parameter-of-the-clause"))?;
        let overlapping = self
            .overlapping
            .get(index)
            .ok_or_else(|| fault("a-slot-has-overlapping-populations"))?;
        let bound = observed
            .rows
            .iter()
            .find(|row| {
                row.key == instance.key
                    && overlapping.contains(&row.population)
                    && system
                        .input()
                        .types
                        .conforms(row.reference.object_type().clone(), object.clone())
            })
            .map(|row| row.reference.clone());
        match bound {
            Some(reference) => Ok(HyperSlot::Bound(Value::Reference(reference))),
            None => {
                let type_key = system
                    .reference_model()
                    .type_key(object)
                    .ok_or_else(|| fault("a-parameter-type-is-declared"))?;
                let key: ObjectReference = system
                    .reference_model()
                    .object_reference(type_key, &instance.key)
                    .map_err(|_| fault("instance-key-names-a-reference"))?;
                Ok(HyperSlot::Absent {
                    key,
                    population: instance.population.node.clone(),
                })
            }
        }
    }

    pub(crate) fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &[ParameterBinding],
        states: &[&ModelSimState],
        meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        if states.len() != self.systems.len() {
            return Err(fault("one-state-for-each-trace-variable"));
        }
        let observed = states
            .iter()
            .enumerate()
            .map(|(component, state)| self.observe(component, state))
            .collect::<Result<Vec<_>, _>>()?;
        let mut slots = Vec::with_capacity(self.clause.atom_slots().len());
        for (index, slot) in self.clause.atom_slots().iter().enumerate() {
            let parameter = self
                .clause
                .parameters()
                .get(slot.parameter())
                .ok_or_else(|| fault("a-parameter-is-a-parameter-of-the-clause"))?;
            let binding = instance
                .iter()
                .find(|binding| binding.parameter == parameter.name())
                .ok_or_else(|| fault("the-instance-binds-every-parameter"))?;
            let component = observed
                .get(slot.trace())
                .ok_or_else(|| fault("a-component-has-a-state"))?;
            slots.push(self.slot(index, component, &binding.instance)?);
        }
        let environments: Vec<_> = observed
            .iter()
            .map(|observed| &observed.observation.environment)
            .collect();
        let reference_bindings: Vec<_> = self.reference_bindings.iter().collect();
        let evaluation = checked_body::evaluate_hyper_atom(
            self.package,
            self.clause,
            atom,
            slots,
            &environments,
            Some(&reference_bindings),
            meter,
            self.cancel,
        )
        .map_err(|failure| match failure {
            CallFailure::Fault(internal) => AtomStop::Fault(internal),
            _ => fault("the-evaluation-is-admitted"),
        })?;
        match verdict(&evaluation.outcome) {
            Verdict::True => Ok(AtomReading::True),
            Verdict::False => Ok(AtomReading::False),
            Verdict::Undecided(outcome) => {
                if let Some(cause) = outcome.undefined_cause() {
                    Ok(AtomReading::Undefined(cause))
                } else if let ClauseOutcome::Incomplete(incomplete) = outcome {
                    Err(AtomStop::Incomplete(incomplete))
                } else if let ClauseOutcome::FamilyIncomplete(cause) = outcome {
                    Err(AtomStop::FamilyIncomplete(cause))
                } else {
                    Err(AtomStop::Refused(outcome))
                }
            }
        }
    }

    pub(crate) fn universal(
        &self,
        _instance: &[ParameterBinding],
        labels: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        self.read(MatchPart::Universal, labels, meter)
    }

    pub(crate) fn existential(
        &self,
        _instance: &[ParameterBinding],
        labels: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        self.read(MatchPart::Existential, labels, meter)
    }

    fn read(
        &self,
        part: MatchPart,
        labels: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        let (conjuncts, expected) = match part {
            MatchPart::Universal => (
                self.clause.mu_universal(),
                self.clause
                    .quantifiers()
                    .iter()
                    .filter(|q| q.kind() == QuantifierKind::Forall)
                    .count(),
            ),
            MatchPart::Existential => (
                self.clause.mu_existential(),
                self.clause.quantifiers().len(),
            ),
        };
        let ended: Vec<_> = self
            .clause
            .quantifiers()
            .iter()
            .zip(labels)
            .filter(|(_, label)| matches!(label, StepLabel::Ended))
            .map(|(q, _)| q.variable())
            .collect();
        for (conjunct, predicate) in conjuncts.iter().enumerate() {
            if predicate
                .variables()
                .iter()
                .any(|variable| ended.contains(&variable.as_str()))
            {
                continue;
            }
            if labels.len() != expected {
                return Ok(MatchReading::Fault(InternalFault::new(
                    "S6a",
                    "step-predicate-reads-one-label-per-trace",
                )));
            }
            let mut arguments = Vec::with_capacity(predicate.slots().len());
            for read in predicate.slots() {
                let trace = match read {
                    StepRead::Operation { trace } | StepRead::Receiver { trace, .. } => trace,
                    StepRead::Argument(argument) => argument.trace(),
                    StepRead::Stutter => {
                        return Ok(MatchReading::Fault(InternalFault::new(
                            "S6a",
                            "step-predicate-slot-is-a-read",
                        )))
                    }
                };
                let Some(label) = self
                    .clause
                    .quantifiers()
                    .iter()
                    .position(|q| q.variable() == trace)
                    .and_then(|index| labels.get(index))
                else {
                    return Ok(MatchReading::Fault(InternalFault::new(
                        "S6a",
                        "step-predicate-label-of-a-trace",
                    )));
                };
                let Ok(value) = step_value::slot_value(read, label) else {
                    return Ok(MatchReading::Fault(InternalFault::new(
                        "S6a",
                        "step-label-decodes-at-its-type",
                    )));
                };
                arguments.push(value);
            }
            let evaluation = match checked_body::evaluate_hyper_match_condition(
                self.package,
                self.clause,
                part,
                conjunct,
                arguments,
                meter,
                self.cancel,
            ) {
                Ok(evaluation) => evaluation,
                Err(CallFailure::Fault(fault)) => return Ok(MatchReading::Fault(fault)),
                Err(_) => {
                    return Ok(MatchReading::Fault(InternalFault::new(
                        "hyper-match",
                        "a-conjunct-evaluates",
                    )))
                }
            };
            match verdict(&evaluation.outcome) {
                Verdict::True => {}
                Verdict::False => return Ok(MatchReading::Fails),
                Verdict::Undecided(outcome) => {
                    if let Some(cause) = outcome.undefined_cause() {
                        return Ok(MatchReading::Undefined { conjunct, cause });
                    }
                    return match outcome {
                        ClauseOutcome::Incomplete(incomplete) => Err(MatchIncomplete {
                            conjunct,
                            incomplete,
                        }),
                        outcome => Ok(MatchReading::Refused { conjunct, outcome }),
                    };
                }
            }
        }
        Ok(MatchReading::Holds)
    }
}

fn parameter_type(
    clause: &CheckedHyperClause,
    index: usize,
) -> Result<EffectiveId, LettersRefusal> {
    clause
        .parameters()
        .get(index)
        .map(|parameter| parameter.object().clone())
        .ok_or(LettersRefusal::OverTypeUndeclared)
}

fn fault(invariant: &'static str) -> AtomStop {
    AtomStop::Fault(InternalFault::new("hyper-letters", invariant))
}
const BROKEN: CatalogCode = CatalogCode::new("runtime_invariant", "established-invariant-broken");
fn stop(cause: CatalogCode) -> ExpansionStop {
    ExpansionStop { cause, limit: None }
}

fn literals(
    package: &SubjectPackage<'_>,
    clause: &CheckedHyperClause,
) -> Result<BTreeSet<(EffectiveId, Vec<u8>)>, LettersRefusal> {
    match package {
        SubjectPackage::Source { package, .. } => {
            let graph = package.graph();
            let mut literals = BTreeSet::new();
            for (index, formula) in clause.formula().nodes().iter().enumerate() {
                if !matches!(formula, FormulaNode::Holds) {
                    continue;
                }
                if let Some(condition) = clause.condition(FormulaNodeId::from_arena_index(index)) {
                    let mut pending = vec![condition.body().root()];
                    let mut visited = BTreeSet::new();
                    while let Some(node) = pending.pop() {
                        pending.extend(node.children());
                        match node.kind() {
                            NodeKind::ReferenceLiteral {
                                object_type,
                                identity,
                            } => {
                                literals.insert((object_type.clone(), identity.clone()));
                            }
                            NodeKind::Call { function, .. } if visited.insert(*function) => {
                                if let Some(function) = graph.function_state(*function) {
                                    source_literals(graph, function.body, &mut literals);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            Ok(literals)
        }
        SubjectPackage::Package(input) => {
            let claim = clause
                .occurrence()
                .ok_or(LettersRefusal::PackageHyperReferences)?;
            let claim = OccurrenceKey::new(claim.node().clone(), claim.origin().clone());
            for (index, formula) in clause.formula().nodes().iter().enumerate() {
                if !matches!(formula, FormulaNode::Holds) {
                    continue;
                }
                let term = input
                    .package()
                    .project_hyper_holds(&claim, index)
                    .map_err(|_| LettersRefusal::PackageHyperReferences)?;
                let mut index = 0;
                while let Some(kind) = term.projection().kind(index) {
                    if matches!(kind, NodeKind::ReferenceLiteral { .. }) {
                        return Err(LettersRefusal::PackageHyperReferences);
                    }
                    index += 1;
                }
            }
            Ok(BTreeSet::new())
        }
    }
}

fn source_literals(
    graph: &CheckedGraph,
    root: fsl_semantics::source::CheckedNode<'_>,
    literals: &mut BTreeSet<(EffectiveId, Vec<u8>)>,
) {
    let mut pending = vec![root];
    let mut visited = BTreeSet::new();
    while let Some(node) = pending.pop() {
        pending.extend(node.children_iter());
        match node.kind() {
            NodeKind::ReferenceLiteral {
                object_type,
                identity,
            } => {
                literals.insert((object_type.clone(), identity.clone()));
            }
            NodeKind::Call { function, .. } if visited.insert(*function) => {
                if let Some(function) = graph.function_state(*function) {
                    pending.push(function.body);
                }
            }
            _ => {}
        }
    }
}
