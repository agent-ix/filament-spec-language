// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow actual native applications before identity projection or deduplication.

use ix_trace_rs::implements;

use std::cell::RefCell;

use filament_checked::model::protocol::ProtocolNodeId;
use fsl_semantics::model::object_environment::ReferenceOrigins;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::driver::{self, Configuration, Produced, Production, ThreadIndex};
use super::native::{Effect, EffectData, Kind, Native, Stop};
use super::producer::{Producers, Site};
use super::values::ValueConstructionStop;
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::model::{CandidateCount, DiagnosticOutcome, OperationRef};

/// A native operation uses the actual fixed supplied observation. The native
/// walker visits all admitted rows/argument/result/post choices; its ordinary
/// FirstResult cache is never consulted by this entry.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn attempt(
    native: &Native<'_, '_, '_>,
    configuration: &Configuration,
    thread: ThreadIndex,
    node: ProtocolNodeId,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<Produced, Stop> {
    let attempt = native.program.attempts.get(&node).ok_or_else(|| {
        crate::simulation::protocol::ProtocolRefusal::fault("an-attempt-node-is-an-attempt")
    })?;
    let mut frame = native.frame(configuration, thread, node)?;
    let parents = driver::reserve(frame.len(), 16, native.owner)?;
    let mut parents = parents;
    parents.extend_from_slice(&frame);
    let operation = OperationRef {
        declaring: producers.copy_effective(&attempt.declaring)?,
        receiver: producers.copy_effective(&attempt.receiver)?,
        name: &attempt.operation,
    };
    let select = |clause| attempt.contracts.contains(&clause);
    let mut alternatives = Vec::new();
    visit_applications(
        native,
        &operation,
        &select,
        producers,
        candidates,
        |_, _, _| Ok(()),
        |outcome, producers| {
            if let Some(production) = admit(
                native,
                AdmissionRequest {
                    configuration,
                    thread,
                    node,
                    readable: &frame,
                    parents: &parents,
                    outcome: &outcome,
                    producers,
                },
            )? {
                native.owner.retain(256).map_err(ProjectionStop::Owned)?;
                alternatives
                    .try_reserve_exact(1)
                    .map_err(|_| driver::allocation::<Production>(alternatives.len() + 1))?;
                alternatives.push(production);
            }
            Ok(())
        },
    )?;
    frame.clear();
    if alternatives.is_empty() {
        Ok(Produced::Rejected)
    } else {
        Ok(Produced::Alternatives(alternatives))
    }
}

/// Visit the same original operation walker from an ordinary attempt or a
/// compensation attempt. Both borrow actual outcomes before projection and
/// preserve every first native construction, clause and callback failure.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
#[implements("FR-893-AC-6")]
pub(super) fn visit_applications<'owner>(
    native: &Native<'_, '_, '_>,
    operation: &OperationRef<'_>,
    select: &dyn Fn(filament_exact::NodeKey) -> bool,
    producers: &mut Producers<'owner>,
    candidates: &mut CandidateCount,
    on_dispatch: impl FnMut(
        &filament_exact::ObjectReference,
        &[(String, filament_exact::Value)],
        &mut Producers<'owner>,
    ) -> Result<(), Stop>,
    on_outcome: impl FnMut(DiagnosticOutcome<'_>, &mut Producers<'owner>) -> Result<(), Stop>,
) -> Result<(), Stop> {
    let producers = RefCell::new(producers);
    // These are first-failure slots, not new counters or reconstructed causes.
    // Every callback stops the native walk immediately after filling one.
    let failed = RefCell::new(None::<Stop>);
    let construct = |raw| match producers.borrow_mut().construct_origins(raw) {
        Ok(origins) => Ok(origins),
        Err(original) => {
            remember(&failed, Stop::Projection(original));
            Err(unwind())
        }
    };
    let construct_value = |build: &mut crate::simulation::model::DiagnosticValueBuild<'_>| {
        let result = producers
            .borrow_mut()
            .construct_value(build, native.session());
        match result {
            Ok(value) => Ok(value),
            Err(ValueConstructionStop::Projection(original)) => {
                remember(&failed, Stop::Projection(original));
                Err(unwind())
            }
            Err(ValueConstructionStop::Expansion(original)) => Err(original),
        }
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
            with_clause_storage(&failed, original, ready)
        };
    let on_dispatch = RefCell::new(on_dispatch);
    let dispatch =
        |receiver: &filament_exact::ObjectReference,
         arguments: &[(String, filament_exact::Value)],
         _: &filament_semantic_value::model_transition::ModelTransition| {
            match on_dispatch.borrow_mut()(receiver, arguments, &mut producers.borrow_mut()) {
                Ok(()) => Ok(std::ops::ControlFlow::Continue(())),
                Err(original) => {
                    remember(&failed, original);
                    Err(unwind())
                }
            }
        };
    let on_outcome = RefCell::new(on_outcome);
    let visit = |outcome: DiagnosticOutcome<'_>| match on_outcome.borrow_mut()(
        outcome,
        &mut producers.borrow_mut(),
    ) {
        Ok(()) => Ok(()),
        Err(original) => {
            remember(&failed, original);
            Err(unwind())
        }
    };
    let findings = native.model.visit_diagnostic_operation(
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
            operation,
            select,
            budget: candidates,
            construct: &construct,
            construct_value: &construct_value,
            receiver_origin: &receiver_origin,
            clause_stop: &clause_stop,
            clause_storage: &clause_storage,
        },
        &dispatch,
        &visit,
        &mut super::admission::diagnostic_context(native.owner),
    );
    // Callback failure and native first-stop records are inspected before the
    // generic ExpansionFailure used only for unwinding the original native walk.
    if let Some(original) = failed.into_inner() {
        return Err(original);
    }
    if let Some(original) = native.model.take_diagnostic_stop() {
        return Err(Stop::evaluation(
            fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
                cause: original,
                location: None,
                locus: None,
            },
        ));
    }
    let findings = findings.map_err(Stop::Expansion)?;
    for finding in findings {
        native.application_finding(finding)?;
    }
    Ok(())
}

/// The original cause is already produced before this ready-slot admission.
/// Keep it in the SAME actual callback failure slot during that operation;
/// adequate storage moves it back for the original false-dominance policy.
/// No cause/token clone, allocation, accounting event or replacement ledger.
pub(super) fn with_clause_storage(
    failed: &RefCell<Option<Stop>>,
    original: fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
    ready: &mut dyn FnMut() -> Result<(), filament_eval::CallFailure>,
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
    filament_eval::CallFailure,
> {
    let prior_native = matches!(&*failed.borrow(), Some(Stop::Evaluation(_)));
    if prior_native {
        // A still earlier actual undecided clause already owns this exact
        // synchronous loan. Adequate metadata returns the current native
        // result; a denial leaves that earlier original cause unchanged.
        ready()?;
        return Ok(original);
    }
    if failed.borrow().is_some() {
        return Err(filament_eval::CallFailure::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "diagnostic-clause-storage",
                "an-earlier-original-stop-precedes-this-result",
            ),
        ));
    }
    *failed.borrow_mut() = Some(Stop::evaluation(original));
    ready()?;
    match failed.borrow_mut().take() {
        Some(Stop::Evaluation(original)) => Ok(*original),
        _ => Err(filament_eval::CallFailure::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "diagnostic-clause-storage",
                "the-original-owned-result-remains-in-its-slot",
            ),
        )),
    }
}

struct AdmissionRequest<'borrow, 'outcome, 'owner> {
    configuration: &'borrow Configuration,
    thread: ThreadIndex,
    node: ProtocolNodeId,
    readable: &'borrow [Binding],
    parents: &'borrow [Binding],
    outcome: &'borrow DiagnosticOutcome<'outcome>,
    producers: &'borrow mut Producers<'owner>,
}

fn admit(
    native: &Native<'_, '_, '_>,
    request: AdmissionRequest<'_, '_, '_>,
) -> Result<Option<Production>, Stop> {
    let AdmissionRequest {
        configuration,
        thread,
        node,
        readable,
        parents,
        outcome,
        producers,
    } = request;
    let attempt = native.program.attempts.get(&node).ok_or_else(|| {
        crate::simulation::protocol::ProtocolRefusal::fault("an-attempt-node-is-an-attempt")
    })?;
    let origins = match (outcome.result, outcome.result_origins) {
        (Some(_), Some(origins)) => origins,
        (None, None) => empty_origins(),
        _ => {
            return Err(crate::simulation::protocol::ProtocolRefusal::fault(
                "an-actual-result-has-its-original-aligned-origin-carrier",
            )
            .into())
        }
    };
    let produced =
        producers.promote_borrowed(Site::Control(node), outcome.result, origins, parents)?;
    let mut frame = driver::reserve(readable.len(), 16, native.owner)?;
    frame.extend_from_slice(readable);
    if let Some(slot) = attempt.binds {
        let value = frame.get_mut(slot).ok_or_else(|| {
            crate::simulation::protocol::ProtocolRefusal::fault(
                "an-attempt-binder-has-its-native-slot",
            )
        })?;
        *value = Binding::Produced(produced);
    }
    if !native.constraint(node, attempt.constraint, &frame, producers)?
        || !native.related(node, &frame, producers)?
    {
        return Ok(None);
    }
    // Both footprint and unchanged-cell facts are per ACTUAL post alternative.
    // A local field/result change cannot turn a no-write shared RMW into Store.
    let footprint = native.operation_footprint(node, outcome, producers)?;
    let unchanged = native.unchanged_cells(&footprint, outcome, producers)?;
    let effect = Effect::new(
        EffectData {
            footprint,
            kind: Kind::Attempt {
                transition: native.copy_transition(outcome.transition)?,
                ordering: native.ordering(node)?,
                unchanged,
            },
        },
        native.owner,
    )?;
    // The static node may have no readable result, but this actual invocation
    // still has a production occurrence with its exact inherited lineage.
    let _ = (configuration, thread);
    Ok(Some(Production {
        actor: None,
        producer: Some(produced),
        effect,
        queue: driver::QueueUpdate::None,
        progress: driver::Progress::Complete,
    }))
}

fn empty_origins() -> &'static ReferenceOrigins {
    static EMPTY: std::sync::OnceLock<ReferenceOrigins> = std::sync::OnceLock::new();
    EMPTY.get_or_init(ReferenceOrigins::default)
}

pub(super) fn remember(slot: &RefCell<Option<Stop>>, original: Stop) {
    let mut slot = slot.borrow_mut();
    if slot.is_none() {
        *slot = Some(original);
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
