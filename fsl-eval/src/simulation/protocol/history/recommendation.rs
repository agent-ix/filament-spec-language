// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original preconditions-only calls; recommendations never apply a post-state.

use std::cell::RefCell;

use filament_checked::model::protocol::ProtocolNodeId;
use fsl_foundation::diagnostic::DiagnosticEvaluation;

use super::driver::{self, Configuration, Produced, Production, ThreadIndex};
use super::native::{Effect, EffectData, Kind, Native, Stop};
use super::operation::remember;
use super::producer::Producers;
use super::values::ValueConstructionStop;
use crate::simulation::model::{
    CandidateCount, DiagnosticRecommendation, DiagnosticValueBuild, OperationRef,
};
use crate::simulation::ExpansionFailure;

/// The native recommendation loop enumerates the actual receiver/arguments
/// and selected preconditions. It never constructs a result or checks a post
/// clause merely to decide whether this result-free protocol node is enabled.
pub(super) fn produce(
    native: &Native<'_, '_, '_>,
    configuration: &Configuration,
    thread: ThreadIndex,
    node: ProtocolNodeId,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<Produced, Stop> {
    let recommendation = native.program.recommendations.get(&node).ok_or_else(|| {
        crate::simulation::protocol::ProtocolRefusal::fault("a-recommend-node-has-a-call")
    })?;
    let frame = native.frame(configuration, thread, node)?;
    let operation = OperationRef {
        declaring: producers.copy_effective(&recommendation.declaring)?,
        receiver: producers.copy_effective(&recommendation.receiver)?,
        name: &recommendation.operation,
    };
    let select = |clause| recommendation.contracts.contains(&clause);
    let producers = RefCell::new(producers);
    let failed = RefCell::new(None);
    let alternatives = RefCell::new(Vec::new());
    let construct_origins = |raw| match producers.borrow_mut().construct_origins(raw) {
        Ok(origins) => Ok(origins),
        Err(original) => {
            remember(&failed, Stop::Projection(original));
            Err(unwind())
        }
    };
    let construct_value = |build: &mut DiagnosticValueBuild<'_>| match producers
        .borrow_mut()
        .construct_value(build, native.session())
    {
        Ok(value) => Ok(value),
        Err(ValueConstructionStop::Projection(original)) => {
            remember(&failed, Stop::Projection(original));
            Err(unwind())
        }
        Err(ValueConstructionStop::Expansion(original)) => Err(original),
    };
    let receiver_origin = |population: &filament_exact::NodeKey| match producers
        .borrow_mut()
        .receiver_origins(population)
    {
        Ok(origins) => Ok(origins),
        Err(original) => {
            remember(&failed, Stop::Projection(original));
            Err(unwind())
        }
    };
    let clause_stop = |evaluation| {
        remember(
            &failed,
            match evaluation {
                Ok(original) => Stop::evaluation(original),
                Err(original) => Stop::Call(original),
            },
        );
        unwind()
    };
    let clause_storage =
        |original, ready: &mut dyn FnMut() -> Result<(), filament_eval::CallFailure>| {
            super::operation::with_clause_storage(&failed, original, ready)
        };
    let visit = |_: DiagnosticRecommendation| {
        let result = (|| -> Result<(), Stop> {
            let producers = &mut *producers.borrow_mut();
            if !native.constraint(node, recommendation.constraint, &frame, producers)? {
                return Ok(());
            }
            let footprint = native.reader_footprint(node, &frame, producers, true)?;
            let effect = Effect::new(
                EffectData {
                    footprint,
                    kind: Kind::Reader,
                },
                native.owner,
            )?;
            let mut alternatives = alternatives.borrow_mut();
            super::witness::reserve_one(&mut alternatives, native.owner, 256)?;
            alternatives.push(Production {
                actor: None,
                // The original recommend step binds no result or call record.
                producer: None,
                effect,
                queue: driver::QueueUpdate::None,
                progress: driver::Progress::Complete,
            });
            Ok(())
        })();
        result.map_err(|original| {
            remember(&failed, original);
            unwind()
        })
    };
    let findings = native.model.visit_diagnostic_recommendations(
        crate::simulation::model::DiagnosticOperationInputs {
            observed: native.observed,
            observation: native.observation,
            identity: native.identity,
            points: native.points,
            package_clauses: match &native.expressions {
                super::native::Expressions::Source(_) => None,
                super::native::Expressions::Package(prepared) => {
                    let (world, declarations) = prepared.context()?;
                    Some((world, declarations, prepared.operation_clauses))
                }
            },
            operation: &operation,
            select: &select,
            budget: candidates,
            construct: &construct_origins,
            construct_value: &construct_value,
            receiver_origin: &receiver_origin,
            clause_stop: &clause_stop,
            clause_storage: &clause_storage,
        },
        &visit,
        &mut super::admission::diagnostic_context(native.owner),
    );
    if let Some(original) = failed.into_inner() {
        return Err(original);
    }
    if let Some(cause) = native.model.take_diagnostic_stop() {
        return Err(Stop::evaluation(DiagnosticEvaluation::Stopped {
            cause,
            location: None,
            locus: None,
        }));
    }
    for finding in findings.map_err(Stop::Expansion)? {
        native.application_finding(finding)?;
    }
    let alternatives = alternatives.into_inner();
    if alternatives.is_empty() {
        Ok(Produced::Rejected)
    } else {
        Ok(Produced::Alternatives(alternatives))
    }
}

fn unwind() -> ExpansionFailure {
    ExpansionFailure {
        cause: crate::simulation::model::EXHAUSTED,
        limit: None,
        allocation_requested: None,
        kernel: None,
    }
}
