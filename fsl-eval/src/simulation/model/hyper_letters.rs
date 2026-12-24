// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-487 "The clause seams": the production [`HyperLetters`] of a checked
//! hyper clause over the [`ModelSystem`] of each of its trace variables.
//!
//! A `holds` atom is evaluated through the one clause evaluator (FR-107)
//! ([`CheckedPackageEvaluation::evaluate_hyper_holds`]) over the synthesized
//! observation of each component's state, each model read in the component
//! the clause's S3 check recorded for it (ADR-023 HS-4). Slot (`t`, `p`) is
//! bound as [`super::ClauseLetters`] binds a temporal clause's `over`
//! parameter, in the component `t`: to the reference of the object held under
//! `p`'s instance key, or, where component `t`'s state holds none, to the
//! absent-key reading of FR-125 Instancing. Each slot is read independently.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use filament_checked::key::DeclarationKey;
use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::temporal::{FormulaNodeId, TemporalProfile};
use filament_eval::CallFailure;
use filament_exact::{ObjectReference, Stop, Value};
use fsl_foundation::diagnostic::Spelling;
use fsl_package_base::CheckedPackage;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use super::contracts::{verdict, ClauseEvaluationVerdict};
use super::letters::{LettersRefusal, Observed};
use super::reference_bindings::{ReferenceBinding, ReferenceBindings, ReferenceLiteralKey};
use super::walk::{rows_of, stop};
use super::ModelEvaluator;
use super::{state_document, ClauseOutcome, ModelSimState, ModelSystem, BROKEN};
use crate::context::EvalContext;
use crate::hyper::{HyperLetters, HyperSlot, ParameterBinding};
use crate::model_subject::{AtomStop, ModelInstance};
use crate::simulation::StateKey;
use crate::temporal::AtomReading;

/// A component's observation of the state it was last read at.
type Cached = Option<(StateKey, Rc<Observed>)>;

/// The `holds` atoms of one checked hyper clause, read at the joint positions
/// of the [`ModelSystem`]s of its trace variables.
///
/// A refused or faulted `holds` evaluation, a state that cannot be observed
/// and a broken invariant are each an [`AtomStop`] of [`HyperLetters::atom`],
/// never a panic. Each component state is observed once however many atoms
/// and instances read it: the state's key selects the last observation of the
/// component, which is kept for the reads that follow. The observation is not
/// part of the engine's evaluation.
pub struct CheckedHyperLetters<'s, 'a> {
    package: &'s dyn ModelEvaluator,
    clause: &'s CheckedHyperClause,
    /// One system per trace variable, in quantifier order.
    systems: Vec<&'s ModelSystem<'a>>,
    /// Each component's base subject bindings extended with this separately
    /// checked clause's reference literals.
    reference_bindings: Vec<ReferenceBindings>,
    /// For each atom slot, the populations of its component's system that
    /// overlap the type of its object parameter.
    overlapping: Vec<BTreeSet<DeclarationKey>>,
    package_components: BTreeMap<usize, Vec<usize>>,
    /// The last state of each component observed, by its canonical key.
    observed: Vec<RefCell<Cached>>,
}

impl<'s, 'a> CheckedHyperLetters<'s, 'a> {
    /// The letters of `clause`, evaluated through `package`, over `systems`,
    /// one per trace variable in quantifier order (two variables of one alias
    /// may share a system).
    ///
    /// # Errors
    ///
    /// [`LettersRefusal::ComponentsMismatch`] when `systems` holds other than
    /// one system per trace variable, and
    /// [`LettersRefusal::OverTypeUndeclared`] when the model of a slot's
    /// component declares no type for the slot's object parameter, and
    /// [`LettersRefusal::Stopped`] when the preparation stops.
    pub fn new(
        package: &'s CheckedPackage,
        clause: &'s CheckedHyperClause,
        systems: Vec<&'s ModelSystem<'a>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, LettersRefusal> {
        Self::for_evaluator(package, clause, systems, ctx)
    }

    /// Read letters through either authenticated evaluator route.
    ///
    /// # Errors
    /// Preserves component, reference binding and population admission refusals.
    pub fn for_evaluator(
        package: &'s dyn ModelEvaluator,
        clause: &'s CheckedHyperClause,
        systems: Vec<&'s ModelSystem<'a>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, LettersRefusal> {
        if systems.len() != clause.quantifiers().len() {
            return Err(LettersRefusal::ComponentsMismatch);
        }
        let mut reference_bindings = Vec::with_capacity(systems.len());
        for system in &systems {
            let extended =
                package.hyper_reference_bindings(clause, system, ctx.bounds(), ctx.builder())?;
            reference_bindings.push(extended);
        }
        let mut package_components = BTreeMap::new();
        let components = (clause.profile() == TemporalProfile::EventPositionFalseExtension)
            .then_some(&mut package_components);
        let literals =
            package.hyper_reference_literals(clause, components, ctx.bounds(), ctx.builder())?;
        for (object_type, identity) in &literals {
            let declaring = systems
                .iter()
                .zip(&reference_bindings)
                .enumerate()
                .filter(|(_, (system, _))| system.model.type_key(object_type.clone()).is_some())
                .map(|(component, (_, bindings))| (component, bindings.get(object_type, identity)));
            if let Some([first, other]) = disagreement(declaring) {
                let identity = identity
                    .iter()
                    .map(|byte| format!("{byte:02x}"))
                    .collect::<String>();
                return Err(LettersRefusal::ReferenceBindingsDisagree {
                    object_type: object_type
                        .to_debug_text(ctx.bounds(), ctx.builder())?
                        .as_str()
                        .to_owned(),
                    identity,
                    components: vec![first.0, other.0],
                    bindings: vec![spell_binding(first.1, ctx)?, spell_binding(other.1, ctx)?],
                });
            }
        }
        let mut overlapping = Vec::new();
        for slot in clause.atom_slots() {
            let object = parameter_type(clause, slot.parameter())?;
            let system = systems
                .get(slot.trace())
                .ok_or(LettersRefusal::ComponentsMismatch)?;
            system
                .model
                .type_key(object.clone())
                .ok_or(LettersRefusal::OverTypeUndeclared)?;
            let mut populations = BTreeSet::new();
            for population in system.populations.iter() {
                if system.overlaps(population, &object, ctx.bounds(), ctx.builder())? {
                    populations.insert(population.key.clone());
                }
            }
            overlapping.push(populations);
        }
        Ok(Self {
            package,
            clause,
            observed: systems.iter().map(|_| RefCell::new(None)).collect(),
            systems,
            reference_bindings,
            overlapping,
            package_components,
        })
    }

    /// `state`, the state of component `component`, observed once however
    /// many reads follow.
    fn observe(
        &self,
        component: usize,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Rc<Observed>, AtomStop> {
        let system = self.systems.get(component).ok_or_else(|| {
            crate::model_subject::atom_stop("hyper-letters", "a-component-has-a-system")
        })?;
        let cache = self.observed.get(component).ok_or_else(|| {
            crate::model_subject::atom_stop("hyper-letters", "a-component-has-a-system")
        })?;
        let key = system
            .canonical_state_key(state, ctx)
            .map_err(|error| match error {
                crate::simulation::StateKeyError::Stopped(stopped) => AtomStop::from(stopped),
                crate::simulation::StateKeyError::Encoding(_) => {
                    AtomStop::Unobservable(stop(BROKEN))
                }
                crate::simulation::StateKeyError::NotAStop(stop) => {
                    AtomStop::Unobservable(crate::simulation::ExpansionFailure::from_stop(stop.0))
                }
            })?;
        let known = cache
            .borrow()
            .as_ref()
            .filter(|(known, _)| *known == key)
            .map(|(_, observed)| Rc::clone(observed));
        if let Some(observed) = known {
            return Ok(observed);
        }
        let observation = system
            .model
            .observation(state.state(), state_document(), ctx.bounds(), ctx.builder())
            .map_err(|failure| match failure {
                AdmissionFailure::Stopped(stopped) => AtomStop::from(stopped),
                AdmissionFailure::Recorded(record) => AtomStop::Stopped(record),
                _ => AtomStop::Unobservable(stop(BROKEN)),
            })?;
        let rows = rows_of(system, state.state(), ctx).map_err(AtomStop::Unobservable)?;
        let observed = Rc::new(Observed { observation, rows });
        *cache.borrow_mut() = Some((key, Rc::clone(&observed)));
        Ok(observed)
    }

    /// The binding of the atom slot `index` under `instance`'s key in the
    /// `observed` state of its component.
    fn slot(
        &self,
        index: usize,
        observed: &Observed,
        instance: &ModelInstance,
        ctx: &EvalContext<'_>,
    ) -> Result<HyperSlot, AtomStop> {
        let slot = self.clause.atom_slots().get(index).ok_or_else(|| {
            crate::model_subject::atom_stop("hyper-letters", "a-slot-is-a-slot-of-the-clause")
        })?;
        let system = self.systems.get(slot.trace()).ok_or_else(|| {
            crate::model_subject::atom_stop("hyper-letters", "a-component-has-a-system")
        })?;
        let object = parameter_type(self.clause, slot.parameter()).map_err(|_| {
            crate::model_subject::atom_stop(
                "hyper-letters",
                "a-parameter-is-a-parameter-of-the-clause",
            )
        })?;
        let overlapping = self.overlapping.get(index).ok_or_else(|| {
            crate::model_subject::atom_stop("hyper-letters", "a-slot-has-overlapping-populations")
        })?;
        let mut bound = None;
        for row in &observed.rows {
            if row.key == instance.key
                && overlapping.contains(&row.population)
                && system
                    .types
                    .conforms(
                        row.reference.object_type(),
                        &object,
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .map_err(AtomStop::from)?
            {
                bound = Some(row.reference.clone());
                break;
            }
        }
        match bound {
            Some(reference) => Ok(HyperSlot::Bound(Value::Reference(reference))),
            None => {
                let type_key = system.model.type_key(object).ok_or_else(|| {
                    crate::model_subject::atom_stop("hyper-letters", "a-parameter-type-is-declared")
                })?;
                let key: ObjectReference = system
                    .model
                    .object_reference(type_key, &instance.key, ctx.bounds(), ctx.builder())
                    .map_err(|failure| match failure {
                        AdmissionFailure::Stopped(stopped) => AtomStop::from(stopped),
                        AdmissionFailure::Recorded(record) => AtomStop::Stopped(record),
                        _ => crate::model_subject::atom_stop(
                            "hyper-letters",
                            "instance-key-names-a-reference",
                        ),
                    })?;
                Ok(HyperSlot::Absent {
                    key,
                    population: PopulationKey::from_declaration(&instance.population),
                })
            }
        }
    }
}

/// The reference literals whose subject binding affects this hyper clause.
#[implements("FR-1000-AC-11")]
pub(super) fn reference_literals(
    graph: &filament_checked::CheckedGraph,
    clause: &CheckedHyperClause,
) -> BTreeSet<ReferenceLiteralKey> {
    let mut literals = BTreeSet::new();
    for (index, formula) in clause.formula().nodes().iter().enumerate() {
        if !matches!(
            formula,
            filament_checked::model::temporal::FormulaNode::Holds
        ) {
            continue;
        }
        let Some(condition) = clause.condition(FormulaNodeId::from_arena_index(index)) else {
            continue;
        };
        super::reference_bindings::collect_hyper_literals(
            graph,
            condition.body().root(),
            &mut literals,
        );
    }
    literals
}

/// The object type that the parameter `index` of `clause` declares.
fn parameter_type(
    clause: &CheckedHyperClause,
    index: usize,
) -> Result<filament_exact::EffectiveId, LettersRefusal> {
    clause
        .parameters()
        .get(index)
        .map(|parameter| parameter.object())
        .cloned()
        .ok_or(LettersRefusal::OverTypeUndeclared)
}

/// A broken invariant of the letters.
impl HyperLetters for CheckedHyperLetters<'_, '_> {
    #[implements("FR-173-AC-6", "FR-940-AC-17")]
    fn package_atom_components(&self, atom: FormulaNodeId) -> Option<&[usize]> {
        self.package_components
            .get(&atom.index())
            .map(Vec::as_slice)
    }

    /// # Errors
    ///
    /// [`AtomStop::Stopped`] when a bound, storage or cancellation stop ends the evaluation;
    /// [`AtomStop::Refused`] when the evaluation is refused or completes no
    /// Boolean; [`AtomStop::Unobservable`] when a component state is no state
    /// of its system; and [`AtomStop::Fault`] when `atom` is no `holds` atom
    /// of the clause, `states` or `instance` do not fit the clause, an
    /// instance key names no reference, or the evaluator faults.
    #[implements("FR-090-AC-27")]
    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &[ParameterBinding],
        states: &[&ModelSimState],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        if states.len() != self.systems.len() {
            return Err(crate::model_subject::atom_stop(
                "hyper-letters",
                "one-state-for-each-trace-variable",
            ));
        }
        let observed = states
            .iter()
            .enumerate()
            .map(|(component, state)| self.observe(component, state, ctx))
            .collect::<Result<Vec<_>, _>>()?;
        let mut slots = Vec::with_capacity(self.clause.atom_slots().len());
        for (index, slot) in self.clause.atom_slots().iter().enumerate() {
            let parameter = self
                .clause
                .parameters()
                .get(slot.parameter())
                .ok_or_else(|| {
                    crate::model_subject::atom_stop(
                        "hyper-letters",
                        "a-parameter-is-a-parameter-of-the-clause",
                    )
                })?;
            let binding = instance
                .iter()
                .find(|binding| binding.parameter == parameter.name())
                .ok_or_else(|| {
                    crate::model_subject::atom_stop(
                        "hyper-letters",
                        "the-instance-binds-every-parameter",
                    )
                })?;
            let component = observed.get(slot.trace()).ok_or_else(|| {
                crate::model_subject::atom_stop("hyper-letters", "a-component-has-a-state")
            })?;
            slots.push(self.slot(index, component, &binding.instance, ctx)?);
        }
        let environments: Vec<_> = observed
            .iter()
            .map(|observed| &observed.observation.environment)
            .collect();
        let reference_bindings: Vec<_> = self.reference_bindings.iter().collect();
        let evaluation = self
            .package
            .evaluate_bound_hyper_holds(
                self.clause,
                atom,
                slots,
                &environments,
                &reference_bindings,
                ctx,
            )
            .map_err(|failure| match failure {
                CallFailure::Fault(internal) => AtomStop::Fault(internal),
                _ => crate::model_subject::atom_stop("hyper-letters", "the-evaluation-is-admitted"),
            })?;
        match verdict(evaluation.outcome, evaluation.location.as_ref()) {
            ClauseEvaluationVerdict::True => Ok(AtomReading::True),
            ClauseEvaluationVerdict::False => Ok(AtomReading::False),
            ClauseEvaluationVerdict::Undecided(outcome) => {
                if let Some(cause) = outcome.undefined_cause() {
                    Ok(AtomReading::Undefined(cause))
                } else if let ClauseOutcome::KernelStopped(stop) = outcome {
                    Err(AtomStop::Stopped(stop))
                } else if let ClauseOutcome::FamilyIncomplete(cause) = outcome {
                    Err(AtomStop::FamilyIncomplete(cause))
                } else {
                    Err(AtomStop::Refused(Box::new(outcome)))
                }
            }
        }
    }
}

/// The first declaring component and the first later one whose binding of a
/// literal differs from it, by value.
fn disagreement<'b>(
    declaring: impl IntoIterator<Item = (usize, Option<&'b ReferenceBinding>)>,
) -> Option<[(usize, Option<&'b ReferenceBinding>); 2]> {
    let mut declaring = declaring.into_iter();
    let first = declaring.next()?;
    declaring
        .find(|(_, binding)| *binding != first.1)
        .map(|other| [first, other])
}

/// The complete spelling of one component's binding in a refusal: the
/// kernel's `Debug` of an identity does not name it.
fn spell_binding(
    binding: Option<&ReferenceBinding>,
    ctx: &EvalContext<'_>,
) -> Result<String, Stop> {
    Ok(match binding {
        None => "None".to_owned(),
        Some(ReferenceBinding::Fixed(reference)) => format!(
            "Fixed(universe {}, type {}, object {})",
            Spelling::new(ctx.bounds(), ctx.builder()).key(reference.universe().root_type())?,
            reference
                .object_type()
                .to_debug_text(ctx.bounds(), ctx.builder())?
                .as_str(),
            reference.object().as_str(),
        ),
        Some(ReferenceBinding::CreatedObject {
            object_type,
            identity,
            population,
            populations,
        }) => format!(
            "CreatedObject(type {}, identity {identity:?}, population {population:?}, \
             populations {populations:?})",
            object_type
                .to_debug_text(ctx.bounds(), ctx.builder())?
                .as_str(),
        ),
    })
}

#[cfg(test)]
mod tests {
    use super::{disagreement, spell_binding, EvalContext, ReferenceBinding};
    use crate::context::StorageSettings;
    use filament_eval::StorageLimits;
    use filament_exact::{ObjectId, ObjectReference};

    /// FR-1000-AC-11: two components binding one literal to distinct
    /// references disagree, though the kernel's `Debug` of the two is one text.
    #[ix_trace_rs::trace("TC-2957", "FR-1000-AC-11")]
    #[test]
    fn distinct_references_that_debug_alike_disagree() {
        let (bounds, _) = crate::test_support::context();
        let ctx = EvalContext::route_root(
            &bounds,
            StorageLimits {
                pending_bytes: 1 << 20,
                builder_bytes: 1 << 20,
            },
            StorageSettings {
                pending: "storage.session_bytes",
                builder: "storage.builder_bytes",
            },
        );
        let fixed = |universe: &str| {
            ReferenceBinding::Fixed(crate::test_support::built(ObjectReference::construct(
                crate::test_ids::universe_id(universe),
                crate::test_ids::effective_id("M::Vault"),
                crate::test_support::built(ObjectId::construct(
                    "w".to_owned(),
                    ctx.bounds(),
                    ctx.builder(),
                )),
                ctx.bounds(),
                ctx.builder(),
            )))
        };
        let (a, b) = (fixed("a"), fixed("b"));
        assert_eq!(format!("{a:?}"), format!("{b:?}"), "the premise");

        assert!(disagreement([(0, Some(&a)), (1, Some(&a))]).is_none());
        let [first, other] = disagreement([(0, Some(&a)), (1, Some(&a)), (2, Some(&b))])
            .expect("distinct references disagree");
        assert_eq!((first.0, other.0), (0, 2));
        assert_ne!(
            spell_binding(first.1, &ctx).unwrap(),
            spell_binding(other.1, &ctx).unwrap()
        );
    }
}
