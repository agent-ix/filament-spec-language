// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facts for protocol and hyper settlement over the checked owner. Only
//! diagnostic values and typed stops cross the checker boundary.
use crate::certificate::subject::{
    protocol_subject, subject_simulation, CheckedProductSubject, ProtocolCheckSubject,
};
use crate::execute::ReplayRefusal;
use crate::model_check::hyper_replay::subject::with_subjects;
use filament_exact::{Value, ValueType};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSystem, ProtocolDefinition};
use fsl_eval::simulation::protocol::{
    load_buffering_shapes, package_load_buffering_shapes, PackageProtocolProgram, ProtocolRefusal,
};
use fsl_eval::simulation::{ExpansionFailure, TransitionSystem};
use fsl_replay_base::proof_result::RecordWarning;
use fsl_semantics::model::observation::AdmissionFailure;

/// Whether the admitted protocol carries a channel bound.
#[doc(hidden)]
pub fn has_channels(subject: &ProtocolCheckSubject<'_>) -> bool {
    subject_simulation(&subject.model)
        .input
        .protocol_definition(&subject.protocol)
        .is_some_and(|definition| match definition {
            ProtocolDefinition::Source(protocol) => !protocol.channels().is_empty(),
            ProtocolDefinition::Package(form) => !form.channels.is_empty(),
        })
}

/// Whether the instance bound is per activation.
#[doc(hidden)]
pub fn activates_on_each(subject: &ProtocolCheckSubject<'_>) -> bool {
    let input = subject_simulation(&subject.model).input;
    input
        .protocol_definition(&subject.protocol)
        .is_some_and(|definition| input.protocol_activates_on_each(&definition))
}

/// FR-226: EN-1's pre-check warnings for `subject`, one per load-buffering
/// shape of a `parallel` resolved to `ra`.
///
/// # Errors
///
/// The stop when the pre-check stops on a budget (FR-220), and `None` when
/// it cannot classify the subject otherwise, which the run already did.
#[doc(hidden)]
pub fn load_buffering_warnings(
    subject: &ProtocolCheckSubject<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<RecordWarning>, Option<ExpansionFailure>> {
    let subject =
        protocol_subject(subject, &*ctx).map_err(|stop| Some(ExpansionFailure::from(stop)))?;
    let model =
        ModelSystem::new(subject.model.simulation.clone(), ctx).map_err(
            |failure| match failure {
                AdmissionFailure::Stopped(stop) => Some(ExpansionFailure::from(stop)),
                AdmissionFailure::Recorded(record) => Some(ExpansionFailure::from(record)),
                _ => None,
            },
        )?;
    let input = &subject.model.simulation.input;
    let definition = input.protocol_definition(&subject.protocol).ok_or(None)?;
    let shapes = match definition {
        ProtocolDefinition::Source(protocol) => load_buffering_shapes(
            &model,
            protocol,
            &subject.memory,
            &subject.over,
            &subject.capacities,
            ctx,
        ),
        ProtocolDefinition::Package(form) => {
            let package =
                PackageProtocolProgram::with_memory(input, *form, subject.memory.clone(), ctx)
                    .map_err(|_| None)?;
            let capacities = fsl_eval::simulation::protocol::Capacities::admit_input(
                input,
                &subject.protocol,
                &subject.capacities,
            )
            .map_err(|_| None)?;
            // FR-882-AC-3: a scalar `over` ranges over its bounded domain, so
            // the engine enumerates it; a reference `over` is the subject's own.
            let over = match &package.over_type {
                ValueType::Reference(object_type) => Some(Value::Reference(
                    model
                        .written_reference(
                            object_type.clone(),
                            &subject.over,
                            ctx.bounds(),
                            ctx.builder(),
                        )
                        .map_err(|stop| Some(ExpansionFailure::from(stop)))?
                        .map_err(|_| None)?,
                )),
                _ => None,
            };
            package_load_buffering_shapes(&model, &package, over.as_ref(), &capacities, ctx)
        }
    }
    .map_err(|refusal| match refusal {
        ProtocolRefusal::Stopped(stop) => Some(ExpansionFailure::Stopped(stop)),
        _ => None,
    })?;
    Ok(shapes
        .into_iter()
        .map(|shape| RecordWarning::LoadBufferingShape {
            load: shape.load,
            store: shape.store,
        })
        .collect())
}

/// Initial-state facts required before an inductive hyper proof can settle.
#[doc(hidden)]
pub enum HyperInitials {
    Empty,
    Stopped(ExpansionFailure),
    Present { universal_match: bool },
}

/// Rebuild the same alias systems as witness replay without handing out a system.
#[doc(hidden)]
pub fn hyper_initials(
    subject: &CheckedProductSubject<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<HyperInitials, ReplayRefusal> {
    with_subjects(subject, ctx, |clause, systems, ctx| {
        for system in systems {
            match system.try_initial(ctx) {
                Ok(initial) if initial.is_empty() => return Ok(HyperInitials::Empty),
                Ok(_) => {}
                Err(stop) => return Ok(HyperInitials::Stopped(stop)),
            }
        }
        Ok(HyperInitials::Present {
            universal_match: fsl_semantics::source::has_universal_match(clause),
        })
    })
}
