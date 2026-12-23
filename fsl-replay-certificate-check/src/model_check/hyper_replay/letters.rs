// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned `holds` atom reading of one hyper clause.
//!
//! A `holds` atom is read through the checker's own checked-body evaluation
//! ([`checked_body::evaluate_hyper_atom`]) over the observation of each
//! component's state, each model read in the system of its trace variable.
//! Slot (`t`, `p`) is bound in component `t` to the reference of the object
//! held under the instance key of parameter `p`, or, where that component's
//! state holds none, to the absent-key reading of FR-125 Instancing. The
//! reference literals of the clause are bound per component and must agree
//! across the components that declare their type.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::key::DeclarationKey;
use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::temporal::{FormulaNodeId, TemporalProfile};
use filament_eval::CallFailure;
use filament_exact::{EffectiveId, ObjectReference, Value};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{HyperSlot, ParameterBinding};
use fsl_eval::model_subject::{AtomStop, ModelInstance};
use fsl_eval::simulation::model::{
    rows_of, verdict, ClauseEvaluationVerdict, ClauseOutcome, ModelEvaluator, ModelSimState,
    ModelSystem, ReferenceBinding, ReferenceBindings,
};
use fsl_eval::temporal::AtomReading;
use fsl_semantics::model::key::PopulationKey;
use ix_trace_rs::implements;

use crate::certificate::subject::SubjectPackage;
use crate::model_check::finite_hyper_replay::checked_body;

/// Why the atoms of a clause cannot be read over its systems.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum LettersRefusal {
    /// The systems are not one per trace variable.
    ComponentsMismatch,
    /// A slot's component declares no type for its object parameter.
    OverTypeUndeclared,
    /// The evaluator refused the clause's reference literals.
    Bindings(String),
    /// A reference literal binds differently in two components.
    ReferenceBindingsDisagree {
        /// The literal's object type.
        object_type: String,
        /// The first two disagreeing components.
        components: [usize; 2],
    },
    /// The kernel stopped reading the bindings.
    Stopped(filament_exact::Stop),
}

/// The `holds` atoms of one checked hyper clause over the systems of its
/// trace variables.
pub(crate) struct ReplayLetters<'r, 'p, 's> {
    package: &'r SubjectPackage<'p>,
    clause: &'r CheckedHyperClause,
    /// One system per trace variable, in quantifier order.
    systems: Vec<&'r ModelSystem<'s>>,
    /// Each component's subject bindings extended with the clause's literals.
    bindings: Vec<ReferenceBindings>,
    /// For each atom slot, the populations of its component that overlap the
    /// type of its object parameter.
    overlapping: Vec<BTreeSet<DeclarationKey>>,
    package_components: BTreeMap<usize, Vec<usize>>,
}

fn broken(cause: &'static str) -> AtomStop {
    AtomStop::Fault(InternalFault::new("hyper-replay-letters", cause))
}

impl<'r, 'p, 's> ReplayLetters<'r, 'p, 's> {
    /// The letters of `clause` over `systems`, one per trace variable in
    /// quantifier order.
    ///
    /// # Errors
    ///
    /// A [`LettersRefusal`] for a component mismatch, an undeclared parameter
    /// type, a refused reference literal or literal bindings that disagree.
    #[implements("FR-487-AC-13")]
    pub(crate) fn new(
        package: &'r SubjectPackage<'p>,
        evaluator: &dyn ModelEvaluator,
        clause: &'r CheckedHyperClause,
        systems: Vec<&'r ModelSystem<'s>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, LettersRefusal> {
        if systems.len() != clause.quantifiers().len() {
            return Err(LettersRefusal::ComponentsMismatch);
        }
        let mut bindings = Vec::with_capacity(systems.len());
        for system in &systems {
            bindings.push(
                evaluator
                    .hyper_reference_bindings(clause, system, ctx.bounds(), ctx.builder())
                    .map_err(|refusal| LettersRefusal::Bindings(format!("{refusal:?}")))?,
            );
        }
        let mut package_components = BTreeMap::new();
        let components = (clause.profile() == TemporalProfile::EventPositionFalseExtension)
            .then_some(&mut package_components);
        let literals = evaluator
            .hyper_reference_literals(clause, components, ctx.bounds(), ctx.builder())
            .map_err(|refusal| LettersRefusal::Bindings(format!("{refusal:?}")))?;
        for (object_type, identity) in &literals {
            let mut first: Option<(usize, Option<&ReferenceBinding>)> = None;
            for (component, (system, component_bindings)) in
                systems.iter().zip(&bindings).enumerate()
            {
                if system
                    .reference_model()
                    .type_key(object_type.clone())
                    .is_none()
                {
                    continue;
                }
                let current = component_bindings.get(object_type, identity);
                match &first {
                    Some((earlier, binding)) if *binding != current => {
                        return Err(LettersRefusal::ReferenceBindingsDisagree {
                            object_type: object_type
                                .to_debug_text(ctx.bounds(), ctx.builder())
                                .map_err(LettersRefusal::Stopped)?
                                .as_str()
                                .to_owned(),
                            components: [*earlier, component],
                        });
                    }
                    Some(_) => {}
                    None => first = Some((component, current)),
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
            let types = system.reference_model().type_environment();
            let mut keys = BTreeSet::new();
            for population in system.populations() {
                let mut overlaps = false;
                for member_type in &population.member_types {
                    let Some(member) = system.type_identity(member_type) else {
                        continue;
                    };
                    let conforms = |sub: &EffectiveId, sup: &EffectiveId| {
                        types
                            .conforms(sub, sup, ctx.bounds(), ctx.builder())
                            .map_err(LettersRefusal::Stopped)
                    };
                    if conforms(&member, &object)? || conforms(&object, &member)? {
                        overlaps = true;
                        break;
                    }
                }
                if overlaps {
                    keys.insert(population.key.clone());
                }
            }
            overlapping.push(keys);
        }
        Ok(Self {
            package,
            clause,
            systems,
            bindings,
            overlapping,
            package_components,
        })
    }

    /// The binding of atom slot `index` under `instance`'s key in the rows of
    /// its component's observed state.
    fn slot(
        &self,
        index: usize,
        rows: &[fsl_eval::simulation::model::ModelRow],
        instance: &ModelInstance,
        ctx: &EvalContext<'_>,
    ) -> Result<HyperSlot, AtomStop> {
        let slot = self
            .clause
            .atom_slots()
            .get(index)
            .ok_or_else(|| broken("a-slot-is-a-slot-of-the-clause"))?;
        let system = self
            .systems
            .get(slot.trace())
            .ok_or_else(|| broken("a-component-has-a-system"))?;
        let object = parameter_type(self.clause, slot.parameter())
            .map_err(|_| broken("a-parameter-is-a-parameter-of-the-clause"))?;
        let overlapping = self
            .overlapping
            .get(index)
            .ok_or_else(|| broken("a-slot-has-overlapping-populations"))?;
        let types = system.input().types;
        let mut bound = None;
        for row in rows {
            if row.key == instance.key
                && overlapping.contains(&row.population)
                && types
                    .conforms(
                        row.reference.object_type(),
                        &object,
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .map_err(|stop| match ctx.portable_stop(stop, None) {
                        Ok(record) => AtomStop::Stopped(*record),
                        Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                            AtomStop::Unobservable(fsl_eval::simulation::ExpansionFailure::from(
                                stop,
                            ))
                        }
                    })?
            {
                bound = Some(row.reference.clone());
                break;
            }
        }
        match bound {
            Some(reference) => Ok(HyperSlot::Bound(Value::Reference(reference))),
            None => {
                let type_key = system
                    .reference_model()
                    .type_key(object)
                    .ok_or_else(|| broken("a-parameter-type-is-declared"))?;
                let key: ObjectReference = system
                    .object_reference(type_key, &instance.key, ctx)
                    .map_err(|_| broken("instance-key-names-a-reference"))?;
                Ok(HyperSlot::Absent {
                    key,
                    population: PopulationKey::from_declaration(&instance.population),
                })
            }
        }
    }
}

/// The object type that parameter `index` of `clause` declares.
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

impl ReplayLetters<'_, '_, '_> {
    /// A stop of the route's context is [`AtomStop::Stopped`], never a reading; a
    /// state that is no state of its component's system is
    /// [`AtomStop::Unobservable`].
    #[implements("FR-487-AC-3", "FR-487-AC-9", "FR-487-AC-12")]
    #[implements("FR-487-AC-13")]
    pub(crate) fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &[ParameterBinding],
        states: &[&ModelSimState],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        if states.len() != self.systems.len() {
            return Err(broken("one-state-for-each-trace-variable"));
        }
        let mut observations = Vec::with_capacity(states.len());
        let mut rows = Vec::with_capacity(states.len());
        for (system, state) in self.systems.iter().zip(states) {
            let observation = system
                .observe(state.state(), ctx)
                .map_err(AtomStop::Unobservable)?;
            rows.push(rows_of(system, state.state(), ctx).map_err(AtomStop::Unobservable)?);
            observations.push(observation);
        }
        let mut slots = Vec::with_capacity(self.clause.atom_slots().len());
        for (index, slot) in self.clause.atom_slots().iter().enumerate() {
            let parameter = self
                .clause
                .parameters()
                .get(slot.parameter())
                .ok_or_else(|| broken("a-parameter-is-a-parameter-of-the-clause"))?;
            let binding = instance
                .iter()
                .find(|binding| binding.parameter == parameter.name())
                .ok_or_else(|| broken("the-instance-binds-every-parameter"))?;
            let component = rows
                .get(slot.trace())
                .ok_or_else(|| broken("a-component-has-a-state"))?;
            slots.push(self.slot(index, component, &binding.instance, ctx)?);
        }
        let environments = self
            .systems
            .iter()
            .zip(&observations)
            .map(|(system, observation)| {
                system
                    .observation_environment(observation)
                    .ok_or_else(|| broken("an-observation-is-its-system-s-own"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let bindings: Vec<_> = self.bindings.iter().collect();
        let evaluation = checked_body::evaluate_hyper_atom(
            self.package,
            self.clause,
            atom,
            slots,
            &environments,
            Some(bindings.as_slice()),
            ctx.exec_mut(),
        )
        .map_err(|failure| match failure {
            CallFailure::Fault(internal) => AtomStop::Fault(internal),
            _ => broken("the-evaluation-is-admitted"),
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

impl fsl_eval::hyper::HyperLetters for ReplayLetters<'_, '_, '_> {
    #[implements("FR-173-AC-6", "FR-940-AC-17")]
    fn package_atom_components(&self, atom: FormulaNodeId) -> Option<&[usize]> {
        self.package_components
            .get(&atom.index())
            .map(Vec::as_slice)
    }

    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &[ParameterBinding],
        states: &[&ModelSimState],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        ReplayLetters::atom(self, atom, instance, states, ctx)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certificate::subject::subject_input;
    use crate::spine::{self, ComposedUnit};
    use filament_exact::{Cancel, CancelCause, ValueType};
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, PopulationUniverse,
    };
    use fsl_model_intake::package_input;
    use fsl_package_base::EmitLimits;
    use fsl_replay_base::test_support::prelude::*;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::intake::ModelPackageInput;
    use fsl_semantics::model::observation::{DocumentProvision, DocumentRef, ObservationLimits};
    use ix_trace_rs::trace;
    use serde_json::{json, Value as Json};

    const IDENTITY: &str = crate::reference_fixture::PACKAGE_IDENTITY;

    /// The checked unit: one hyper clause over two traces of ConfigVersion.
    fn unit(body: &str) -> ComposedUnit {
        let fixture = FixtureContext::new();
        let packages = package_input(
            [crate::reference_fixture::DOMAIN_PACKAGE.as_bytes()],
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the original ConfigVersion domain admits");
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             model Config = \"example/config-version\";\n\
             hyper Reads using inf over behaviours (v: Config::ConfigVersion) \
             forall trace a of Config forall trace b of Config {{ {body} }}\n"
        );
        spine::compose(
            crate::SourceIdentity::new("checker-letters", "replay-letters"),
            "replay-letters.native",
            source.as_bytes(),
            &packages,
            &spine::DependencyInput::default(),
            spine::SpineLimits::default(),
        )
        .expect("the genuine hyper clause checks and emits")
    }

    /// One system's inputs: the domain packages, the snapshot listing the
    /// given objects and the population the objects live in.
    struct Inputs {
        packages: ModelPackageInput,
        provisions: DocumentProvision,
        selected: DocumentRef,
        population: filament_checked::key::DeclarationKey,
        universe: Vec<String>,
    }

    fn inputs(listed: &[(&str, i64)], universe: &[&str], second_population: bool) -> Inputs {
        let fixture = FixtureContext::new();
        let mut document: Json = serde_json::from_str(crate::reference_fixture::DOMAIN_PACKAGE)
            .expect("the domain parses");
        // Creation stays finite: an absent universe key is a creatable object.
        for declaration in document["types"].as_array_mut().expect("types") {
            if let Some(operations) = declaration
                .get_mut("operations")
                .and_then(Json::as_array_mut)
            {
                for operation in operations {
                    operation["frame"]["creates"] =
                        json!([format!("ix://{IDENTITY}/ConfigVersion")]);
                }
            }
        }
        let population = document["populations"][0]["identity"]
            .as_str()
            .expect("a population")
            .to_owned();
        let mut listed_populations = vec![json!({
            "population": population,
            "complete": true,
            "objects": listed.iter().map(|(key, number)| json!({
                "key": key,
                "type": format!("ix://{IDENTITY}/ConfigVersion"),
                "fields": {"versionNumber": {"integer": number.to_string()}, "parent": {"absent": {}}}
            })).collect::<Vec<_>>(),
        })];
        if second_population {
            let other = format!("{population}-second");
            let mut second = document["populations"][0].clone();
            second["identity"] = json!(other);
            second["displayName"] = json!(other);
            second["origin"]["generated"]["generatorIdentity"] = json!(other);
            second["origin"]["generated"]["inputIdentities"] = json!([other]);
            document["populations"]
                .as_array_mut()
                .expect("populations")
                .push(second);
            listed_populations.push(json!({"population": other, "complete": true, "objects": []}));
        }
        let selected = DocumentRef {
            authority: "test".to_owned(),
            identity: "letters-initial".to_owned(),
        };
        let snapshot = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": selected.authority, "identity": selected.identity},
            "observation": "current",
            "anchor": {"kind": "initialization", "name": "start"},
            "model": {"identity": IDENTITY},
            "populations": listed_populations,
        });
        Inputs {
            packages: package_input(
                [serde_json::to_vec(&document)
                    .expect("the domain serializes")
                    .as_slice()],
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("the edited domain admits"),
            provisions: DocumentProvision::from([(
                selected.clone(),
                serde_json::to_vec(&snapshot).expect("the snapshot serializes"),
            )]),
            selected,
            population: filament_checked::key::DeclarationKey {
                package: IDENTITY.to_owned(),
                node: population,
            },
            universe: universe.iter().map(|key| (*key).to_owned()).collect(),
        }
    }

    fn system<'a>(unit: &'a ComposedUnit, inputs: &'a Inputs) -> ModelSystem<'a> {
        let root = crate::exec_fixture::Root::new();
        let mut ctx = root.ctx();
        ModelSystem::new(
            ModelSimulationRequest {
                input: ModelCheckInput::source(&unit.package),
                packages: &inputs.packages,
                snapshots: &inputs.provisions,
                initial: vec![inputs.selected.clone()],
                universes: vec![PopulationUniverse {
                    population: inputs.population.clone(),
                    keys: inputs.universe.clone(),
                }],
                limits: fsl_eval::simulation::model::SubjectRunLimits {
                    normalization: ModelNormalizationLimits::default(),
                    observation: ObservationLimits::default(),
                    expansion: ExpansionLimits {
                        max_candidates: 10_000,
                    },
                    emit: EmitLimits::new(16_777_216),
                },
            },
            &mut ctx,
        )
        .expect("the actual source model system admits")
    }

    fn instance(
        system: &ModelSystem<'_>,
        clause: &CheckedHyperClause,
        key: &str,
        ctx: &EvalContext<'_>,
    ) -> ParameterBinding {
        let over = ValueType::Reference(clause.parameters()[0].object().clone());
        let instance = system
            .instances(&over, ctx.bounds(), ctx.builder())
            .expect("the instances list")
            .into_iter()
            .find(|instance| instance.key == key)
            .expect("the key is in the universe");
        ParameterBinding {
            parameter: "v".to_owned(),
            instance,
        }
    }

    fn atom_of(clause: &CheckedHyperClause) -> FormulaNodeId {
        let index = clause
            .formula()
            .nodes()
            .iter()
            .position(|node| matches!(node, filament_checked::model::temporal::FormulaNode::Holds))
            .expect("the formula has an atom");
        FormulaNodeId::from_arena_index(index)
    }

    const EQUAL: &str = "always holds(v.versionNumber @ a = v.versionNumber @ b)";

    #[test]
    #[trace("FR-487-AC-3", "FR-487-AC-9")]
    fn atom_reads_each_component_state_in_its_own_system() {
        let unit = unit(EQUAL);
        let clause = &unit.package.checked().hyper_clauses()[0];
        let (one, two) = (
            inputs(&[("a", 1)], &["a"], false),
            inputs(&[("a", 2)], &["a"], false),
        );
        let (first, second) = (system(&unit, &one), system(&unit, &two));
        let package = SubjectPackage::Source {
            package: &unit.package,
            read: None,
        };
        let root = crate::exec_fixture::Root::new();
        let mut ctx = root.ctx();
        let evaluator = subject_input(&package).evaluator;
        let letters = ReplayLetters::new(&package, evaluator, clause, vec![&first, &second], &ctx)
            .expect("the letters admit");
        let bound = [instance(&first, clause, "a", &ctx)];
        let initial = |system: &ModelSystem<'_>| {
            system.initial_states(&ctx).expect("the initial state")[0].clone()
        };
        let (left, right) = (initial(&first), initial(&second));
        assert!(matches!(
            letters.atom(atom_of(clause), &bound, &[&left, &left], &mut ctx),
            Ok(AtomReading::True)
        ));
        assert!(matches!(
            letters.atom(atom_of(clause), &bound, &[&left, &right], &mut ctx),
            Ok(AtomReading::False)
        ));
    }

    #[test]
    #[trace("FR-487-AC-9", "FR-125-AC-17")]
    fn atom_over_a_key_the_state_does_not_hold_is_undefined_not_false() {
        let unit = unit(EQUAL);
        let clause = &unit.package.checked().hyper_clauses()[0];
        let world = inputs(&[("a", 1)], &["a", "b"], false);
        let holder = inputs(&[("a", 1), ("b", 1)], &["a", "b"], false);
        let only = system(&unit, &world);
        let with_b = system(&unit, &holder);
        let package = SubjectPackage::Source {
            package: &unit.package,
            read: None,
        };
        let root = crate::exec_fixture::Root::new();
        let mut ctx = root.ctx();
        let letters = ReplayLetters::new(
            &package,
            subject_input(&package).evaluator,
            clause,
            vec![&only, &only],
            &ctx,
        )
        .expect("the letters admit");
        let state = only.initial_states(&ctx).expect("the initial state")[0].clone();
        let reading = letters.atom(
            atom_of(clause),
            &[instance(&with_b, clause, "b", &ctx)],
            &[&state, &state],
            &mut ctx,
        );
        assert!(
            matches!(reading, Ok(AtomReading::Undefined(_))),
            "{reading:?}"
        );
    }

    #[test]
    #[trace("FR-487-AC-3")]
    fn atom_over_a_state_outside_its_system_is_unobservable() {
        let unit = unit(EQUAL);
        let clause = &unit.package.checked().hyper_clauses()[0];
        let (plain, wide) = (
            inputs(&[("a", 1)], &["a"], false),
            inputs(&[("a", 1)], &["a"], true),
        );
        let (own, other) = (system(&unit, &plain), system(&unit, &wide));
        let package = SubjectPackage::Source {
            package: &unit.package,
            read: None,
        };
        let root = crate::exec_fixture::Root::new();
        let mut ctx = root.ctx();
        let letters = ReplayLetters::new(
            &package,
            subject_input(&package).evaluator,
            clause,
            vec![&own, &own],
            &ctx,
        )
        .expect("the letters admit");
        let foreign = other.initial_states(&ctx).expect("the initial state")[0].clone();
        let reading = letters.atom(
            atom_of(clause),
            &[instance(&own, clause, "a", &ctx)],
            &[&foreign, &foreign],
            &mut ctx,
        );
        assert!(
            matches!(reading, Err(AtomStop::Unobservable(_))),
            "{reading:?}"
        );
    }

    #[test]
    #[trace("FR-487-AC-12")]
    fn a_stopped_context_is_a_stop_never_a_reading() {
        let unit = unit(EQUAL);
        let clause = &unit.package.checked().hyper_clauses()[0];
        let world = inputs(&[("a", 1)], &["a"], false);
        let only = system(&unit, &world);
        let package = SubjectPackage::Source {
            package: &unit.package,
            read: None,
        };
        let cancel = Cancel::new();
        let root = crate::exec_fixture::Root::with_cancel(&cancel);
        let mut ctx = root.ctx();
        let letters = ReplayLetters::new(
            &package,
            subject_input(&package).evaluator,
            clause,
            vec![&only, &only],
            &ctx,
        )
        .expect("the letters admit");
        let state = only.initial_states(&ctx).expect("the initial state")[0].clone();
        cancel.cancel(CancelCause::Deadline);
        let reading = letters.atom(
            atom_of(clause),
            &[instance(&only, clause, "a", &ctx)],
            &[&state, &state],
            &mut ctx,
        );
        assert!(matches!(reading, Err(AtomStop::Stopped(_))), "{reading:?}");
    }

    #[test]
    #[trace("FR-487-AC-13")]
    fn reference_literal_binding_disagreement_across_components_is_refused() {
        let unit = unit(
            "always holds((v = Config::ConfigVersion#\"b\") @ a or \
             v.versionNumber @ a = v.versionNumber @ b)",
        );
        let clause = &unit.package.checked().hyper_clauses()[0];
        let (fixed, created) = (
            inputs(&[("a", 1), ("b", 1)], &["a", "b"], false),
            inputs(&[("a", 1)], &["a", "b"], false),
        );
        let (fixed_system, created_system) = (system(&unit, &fixed), system(&unit, &created));
        let package = SubjectPackage::Source {
            package: &unit.package,
            read: None,
        };
        let evaluator = subject_input(&package).evaluator;
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let refusal = ReplayLetters::new(
            &package,
            evaluator,
            clause,
            vec![&fixed_system, &created_system],
            &ctx,
        )
        .err();
        assert!(
            matches!(
                refusal,
                Some(LettersRefusal::ReferenceBindingsDisagree {
                    components: [0, 1],
                    ..
                })
            ),
            "{refusal:?}"
        );
        assert!(ReplayLetters::new(
            &package,
            evaluator,
            clause,
            vec![&fixed_system, &fixed_system],
            &ctx,
        )
        .is_ok());
    }
}
