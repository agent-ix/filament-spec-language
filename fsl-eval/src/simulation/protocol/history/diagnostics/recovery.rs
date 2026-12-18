// SPDX-License-Identifier: AGPL-3.0-or-later
//! Continue genuine original constructor products through native H setup.

use ix_trace_rs::implements;

use std::cell::RefCell;
use std::cmp::Ordering;

use filament_eval::SessionLimits;
use filament_exact::{NodeKey, ObjectReference, Origin};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticProjectionError};
use fsl_foundation::diagnostic::{DiagnosticEvaluation, DiagnosticFrameError};

use super::super::admission::ProjectionStop;
use super::super::driver;
use super::super::entry;
use super::super::native;
use super::super::producer::Producers;
use super::super::values::ValueConstructionStop;
use super::source_factory::{before, complete, context_unavailable, FactoryInputs, Production};
use super::{
    field_setup_slot, point_fault, prepare_first_native_context, LoadBufferingDiagnostics,
    PreparedFieldProducts, SetupStop,
};
use crate::simulation::expansion::ExpansionStop;
use crate::simulation::model::{
    DiagnosticValueBuild, DiagnosticValueConstructor, ExpansionLimits, FootprintBuildError,
    ModelSystem, UniverseError,
};
use crate::simulation::protocol::program::Program;
use crate::simulation::protocol::ProtocolPreparation;

impl<'owner> LoadBufferingDiagnostics<'owner> {
    /// The original owned model binding and FIRST/O sequence. Both successful
    /// systems and constructor recovery immediately share this exact recipe.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn prepare_native_factory_model<'a>(
        &self,
        mut model: ModelSystem<'a>,
        producers: &mut Producers<'owner>,
        session: SessionLimits,
    ) -> Result<(ModelSystem<'a>, PreparedFieldProducts<'owner>), native::Stop> {
        model = model
            .for_diagnostics_with_budget(
                self.owner,
                ExpansionLimits {
                    max_candidates: self.grant.max_candidates,
                },
            )
            .map_err(|original| native::Stop::Projection(ProjectionStop::Owned(original)))?;
        let fields = prepare_first_native_context(&mut model, self.owner, producers, session)?;
        Ok((model, fields))
    }

    /// Consume only the original sealed preparation. Missing execution means
    /// its native constructor never admitted a usable Program/context, rather
    /// than an empty diagnostic relation. The main refusal remains separate.
    #[allow(
        clippy::result_large_err,
        clippy::too_many_arguments,
        reason = "Preserve genuine constructor and native result owners by move"
    )]
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn run_preparation_with_output<Where, Output>(
        &self,
        mut preparation: ProtocolPreparation<'_>,
        max_live_instances: u64,
        identity: IdentityLimits,
        session: SessionLimits,
        project: &mut impl FnMut(
            &NodeKey,
            &Origin,
            &DiagnosticBudget,
        ) -> Result<Where, DiagnosticProjectionError>,
        prepare_output: &mut impl FnMut(&DiagnosticBudget) -> Result<Output, BudgetStop>,
    ) -> (Production<Where>, Option<Output>) {
        let mut output = None;
        let result = (|| {
            let mut producers = self.producers.borrow_mut();
            let Some(execution) = preparation.execution.as_ref() else {
                // There is no Program from which to prove independent emptiness.
                // An actual already-produced native O failure still wins.
                if matches!(preparation.model.prepared_precheck_context(), Some(Err(_))) {
                    return match native::prepare_precheck_observation(
                        &mut preparation.model,
                        &mut producers,
                        session,
                    ) {
                        Err(original) => Err(before(original)),
                        Ok(()) => Err(before(point_fault(
                            "the-original-failed-o-cache-is-moved-by-its-native-owner",
                        ))),
                    };
                }
                return Ok((context_unavailable(), None));
            };
            if !entry::has_endpoints(&execution.program) || execution.over_values.len() == 0 {
                return Ok((complete(), None));
            }
            if matches!(preparation.model.prepared_precheck_state(), Some(None)) {
                return Ok((context_unavailable(), None));
            }
            if matches!(preparation.model.prepared_precheck_context(), Some(Err(_))) {
                return match native::prepare_precheck_observation(
                    &mut preparation.model,
                    &mut producers,
                    session,
                ) {
                    Err(original) => Err(before(original)),
                    Ok(()) => Err(before(point_fault(
                        "the-original-failed-o-cache-is-moved-by-its-native-owner",
                    ))),
                };
            }
            if matches!(
                preparation.model.prepared_precheck_context(),
                Some(Ok(None))
            ) {
                return Ok((context_unavailable(), None));
            }
            // Route, real endpoints/OVER domain and any published context
            // eligibility are known. Admit the shared stream envelope before
            // fallible native model/universe setup, then carry this same token
            // through either factory and every later early stop.
            output = Some(prepare_output(self.owner).map_err(|original| {
                before(native::Stop::Projection(ProjectionStop::Owned(original)))
            })?);
            let (model, fields) = self
                .prepare_native_factory_model(preparation.model, &mut producers, session)
                .map_err(before)?;
            preparation.model = model;
            match preparation.model.prepared_precheck_context() {
                Some(Ok(Some(_))) => {}
                Some(Ok(None)) => return Ok((context_unavailable(), None)),
                None | Some(Err(_)) => {
                    return Err(before(point_fault(
                        "the-original-context-owner-publishes-success-or-moves-its-error",
                    )))
                }
            }
            // Missing universes are produced only AFTER the native FIRST/O
            // owner has reused its original products or moved its exact error.
            let universes = role_universes(
                &preparation.model,
                &execution.program,
                identity,
                session,
                &mut producers,
                self.owner,
            )
            .map_err(|original| (Box::new(original), None, None))?;
            let protocol_name = match (execution.protocol, execution.package_subject) {
                (Some(protocol), None) => protocol.name(),
                (None, Some(subject)) => subject.protocol.as_str(),
                _ => {
                    return Err(before(point_fault(
                        "the-original-constructor-retains-one-authentic-protocol-route",
                    )))
                }
            };
            let inputs = FactoryInputs {
                model: &preparation.model,
                evaluator: execution.evaluator,
                protocol: execution.protocol,
                protocol_name,
                program: &execution.program,
                package_program: execution.package_program.as_ref(),
                over_values: &execution.over_values,
                selected_over_population: execution.selected_over_population,
                universes: &universes,
                max_live_instances,
                governing: &execution.governing,
                // Both original constructors initialize these to None. No
                // successful system's exploration overrides are reconstructed.
                delivery_reads: None,
                message_reads: None,
            };
            if inputs.protocol.is_some() {
                self.run_source_inputs_using(
                    inputs,
                    &fields,
                    &mut producers,
                    identity,
                    session,
                    project,
                    |data, universes, _| data.produced_universe_roots(universes),
                )
            } else {
                self.run_package_inputs_using(
                    inputs,
                    &fields,
                    &mut producers,
                    identity,
                    session,
                    project,
                    |data, universes, _| data.produced_universe_roots(universes),
                )
            }
        })();
        (result, output)
    }
}

/// Lend the SAME request constructor. Its first actual projection record wins
/// its generic expansion unwind; original model-native causes also move before
/// the owning model drops. No allowance, fake result, or cause clone is made.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn constructing<T>(
    model: &ModelSystem<'_>,
    producers: &mut Producers<'_>,
    session: SessionLimits,
    use_constructor: impl FnOnce(&DiagnosticValueConstructor<'_>) -> Result<T, ExpansionStop>,
) -> Result<T, SetupStop> {
    if let Some(cause) = model.take_diagnostic_stop() {
        return Err(native_cause(cause));
    }
    let first = RefCell::new(None);
    let producers = RefCell::new(producers);
    let result = use_constructor(&|build: &mut DiagnosticValueBuild<'_>| match producers
        .borrow_mut()
        .construct_value(build, session)
    {
        Ok(value) => Ok(value),
        Err(ValueConstructionStop::Projection(original)) => {
            let mut held = first.borrow_mut();
            if held.is_none() {
                *held = Some(original);
            }
            Err(ExpansionStop {
                cause: crate::simulation::model::EXHAUSTED,
                limit: None,
                allocation_requested: None,
            })
        }
        Err(ValueConstructionStop::Expansion(original)) => Err(original),
    });
    if let Some(original) = first.into_inner() {
        return Err(SetupStop::native(native::Stop::Projection(original)));
    }
    if let Some(cause) = model.take_diagnostic_stop() {
        return Err(native_cause(cause));
    }
    result.map_err(|original| SetupStop::native(native::Stop::Expansion(original)))
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn native_cause(cause: fsl_foundation::budget::DiagnosticStop) -> SetupStop {
    SetupStop::native(native::Stop::evaluation(DiagnosticEvaluation::Stopped {
        cause,
        location: None,
        locus: None,
    }))
}

/// SAME replicated-role instance/written-reference recipe as native
/// ProtocolSystem::role_universes. The only changes are actual funded original
/// primitive loans and fallible in-place stable ordering/de-duplication.
#[implements("FR-226-AC-13", "FR-125-AC-9")]
fn role_universes<'owner>(
    model: &ModelSystem<'_>,
    program: &Program<'_>,
    identity: IdentityLimits,
    session: SessionLimits,
    producers: &mut Producers<'owner>,
    owner: &'owner DiagnosticBudget,
) -> Result<Vec<Vec<ObjectReference>>, SetupStop> {
    let provision = PaidRoleUniverses {
        producers: RefCell::new(producers),
        owner,
        session,
        identity,
    };
    crate::simulation::protocol::preparation::role_universes_using(model, program, &provision)
}

struct PaidRoleUniverses<'run, 'owner> {
    producers: RefCell<&'run mut Producers<'owner>>,
    owner: &'owner DiagnosticBudget,
    session: SessionLimits,
    identity: IdentityLimits,
}
impl crate::simulation::protocol::preparation::RoleUniverseProvision for PaidRoleUniverses<'_, '_> {
    type Error = SetupStop;

    #[implements("FR-226-AC-13")]
    fn collect<T, I: Iterator<Item = Result<T, Self::Error>>>(
        &self,
        input: impl FnOnce() -> I,
    ) -> Result<Vec<T>, Self::Error> {
        let mut ready = Vec::new();
        driver::work(self.owner, 1)?;
        let mut input = input();
        loop {
            driver::work(self.owner, 1)?;
            let Some(child) = input.next() else { break };
            let child = child?;
            // Inner reference and outer universe children are complete before
            // their actual new initialized parent slot and associated reserve.
            field_setup_slot(self.owner, &mut ready)?;
            ready.push(child);
        }
        Ok(ready)
    }
    #[implements("FR-226-AC-13")]
    fn instances(
        &self,
        model: &ModelSystem<'_>,
        declared: &filament_exact::EffectiveId,
        _role: &str,
    ) -> Result<Vec<crate::model_subject::ModelInstance>, Self::Error> {
        constructing(
            model,
            &mut self.producers.borrow_mut(),
            self.session,
            |construct| {
                model.reference_instances_with_constructor(declared, self.identity, construct)
            },
        )?
        .map_err(SetupStop::Universe)
    }
    #[implements("FR-226-AC-13")]
    fn written_reference(
        &self,
        model: &ModelSystem<'_>,
        declared: &filament_exact::EffectiveId,
        instance: &crate::model_subject::ModelInstance,
        _role: &str,
    ) -> Result<ObjectReference, Self::Error> {
        constructing(
            model,
            &mut self.producers.borrow_mut(),
            self.session,
            |construct| model.written_reference_with_constructor(declared, instance, construct),
        )?
        .map_err(|original| {
            SetupStop::native(native::Stop::Frame(DiagnosticFrameError::Fault(original)))
        })
    }
    #[implements("FR-226-AC-13")]
    fn order_unique(&self, objects: &mut Vec<ObjectReference>) -> Result<(), Self::Error> {
        order_unique(objects, &mut self.producers.borrow_mut(), self.owner)
    }
}

#[implements("FR-226-AC-13")]
fn compare(
    left: &ObjectReference,
    right: &ObjectReference,
    producers: &mut Producers<'_>,
) -> Result<Ordering, SetupStop> {
    producers
        .with_metadata_admission(
            |admission| -> Result<_, fsl_semantics::model::footprint::FootprintDerivationError> {
                crate::simulation::footprint::admit_object_comparisons(left, right, 1, admission)?;
                Ok(left.cmp(right))
            },
        )
        .map_err(SetupStop::from)?
        .map_err(|original| {
            SetupStop::Universe(UniverseError::Build(FootprintBuildError::Derivation(
                original,
            )))
        })
}

#[implements("FR-226-AC-13")]
fn order_unique(
    objects: &mut Vec<ObjectReference>,
    producers: &mut Producers<'_>,
    owner: &DiagnosticBudget,
) -> Result<(), SetupStop> {
    // Insertion sort has no scratch allocation. Strict-Greater swapping keeps
    // the original first equal reference, matching the ordinary stable sort.
    for position in 1..objects.len() {
        let mut at = position;
        while at > 0 {
            if compare(&objects[at - 1], &objects[at], producers)? != Ordering::Greater {
                break;
            }
            driver::work(owner, 1)?;
            objects.swap(at - 1, at);
            at -= 1;
        }
    }
    let mut at = 1;
    while at < objects.len() {
        if compare(&objects[at - 1], &objects[at], producers)? == Ordering::Equal {
            // One removed native cell and its actual suffix moves; no new
            // initialized payload or physical allocation occurs here.
            driver::work(owner, objects.len() - at)?;
            objects.remove(at);
        } else {
            at += 1;
        }
    }
    Ok(())
}
