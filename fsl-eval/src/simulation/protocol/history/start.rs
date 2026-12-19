// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual source instance-start production at the fixed diagnostic observation.

use ix_trace_rs::implements;

use filament_exact::Value;
use fsl_foundation::budget::{DiagnosticBudget, DiagnosticStop};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_semantics::model::object_environment::ReferenceOrigins;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::native::{Native, Stop};
use super::producer::{ProducerIndex, Producers, Site};
use crate::simulation::model::{CandidateCount, ModelKeyError};
use crate::simulation::protocol::program::{ActivationGuard, CaptureInitializer};
use crate::simulation::protocol::ProtocolRefusal;

/// The actual admitted root and actual selected trigger candidate. The
/// driver assigns runtime ordinals separately using native allocation rules;
/// no runtime ordinal is manufactured from this evidence reference.
#[derive(Clone, Copy)]
pub(super) struct Roots {
    pub(super) over: ProducerIndex,
    pub(super) trigger: Option<ProducerIndex>,
}

/// One native instance start, including every frozen capture in authored order.
/// Even starts with no captures retain distinct private evidence roots. Their
/// native ordinals may later be reused without equating the starts.
pub(super) struct Started {
    pub(super) epoch: ProducerIndex,
    pub(super) roots: Roots,
    pub(super) captures: Vec<Binding>,
}

/// The shared native Program supplies guard route, capture order and actual
/// activation-slot presence. It does not merge starts with equal native values.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
pub(super) fn program(
    native: &Native<'_, '_, '_>,
    roots: Roots,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<Option<Started>, Stop> {
    if !enabled(native, roots, producers, candidates)? {
        return Ok(None);
    }
    let program = native.program;
    let mut prefix = super::driver::capacity(program.slots.len(), native.owner)?;
    super::driver::push_ready(&mut prefix, Binding::Produced(roots.over), 16, native.owner)?;
    if let Some(trigger) = roots.trigger {
        super::driver::push_ready(&mut prefix, Binding::Produced(trigger), 16, native.owner)?;
    }
    let epoch = producers.promote(Site::Start, None, ReferenceOrigins::default(), &prefix)?;
    let mut captures = super::driver::capacity(program.captures.len(), native.owner)?;
    for (index, capture) in program.captures.iter().enumerate() {
        candidates
            .charge(&mut super::admission::diagnostic_context(native.owner))
            .map_err(Stop::Expansion)?;
        let original = match &capture.initializer {
            CaptureInitializer::Source(body) => {
                native.evaluate(Some(body), None, &prefix, producers)?
            }
            CaptureInitializer::Package(slot) => {
                let mut frame = reserve(program.slots.len(), native.owner)?;
                frame.resize(program.slots.len(), Binding::Unvisited);
                *frame.get_mut(0).ok_or_else(|| {
                    ProtocolRefusal::fault("an-initializer-frame-has-its-over-slot")
                })? = Binding::Produced(roots.over);
                if let Some(trigger) = roots.trigger {
                    *program
                        .activation_slot
                        .and_then(|slot| frame.get_mut(slot))
                        .ok_or_else(|| {
                            ProtocolRefusal::fault("an-each-initializer-has-its-trigger-slot")
                        })? = Binding::Produced(trigger);
                }
                for (capture, value) in captures.iter().enumerate() {
                    *program
                        .capture_slots
                        .get(capture)
                        .and_then(|slot| frame.get_mut(*slot))
                        .ok_or_else(|| {
                            ProtocolRefusal::fault("an-earlier-capture-has-its-program-slot")
                        })? = *value;
                }
                native.evaluate(None, Some(slot), &frame, producers)?
            }
        };
        let DiagnosticEvaluation::Completed { value, origins } = original else {
            return Err(Stop::evaluation(original));
        };
        let mut parents = reserve(
            prefix.len().checked_add(1).ok_or_else(overflow)?,
            native.owner,
        )?;
        parents.extend_from_slice(&prefix);
        parents.push(Binding::Produced(epoch));
        let value = producers.promote(Site::Capture(index), Some(value), origins, &parents)?;
        super::driver::push_ready(&mut captures, Binding::Produced(value), 16, native.owner)?;
        super::driver::push_ready(&mut prefix, Binding::Produced(value), 16, native.owner)?;
    }
    Ok(Some(Started {
        epoch,
        roots,
        captures,
    }))
}

/// The original activation guard, also evaluated at the actual instance
/// bound before deciding that no new instance transition is expanded.
#[implements("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn enabled(
    native: &Native<'_, '_, '_>,
    roots: Roots,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<bool, Stop> {
    let program = native.program;
    if program.activation.is_some() != roots.trigger.is_some() {
        return Err(
            ProtocolRefusal::fault("an-instance-start-has-its-native-activation-root").into(),
        );
    }
    if let Some(activation) = &program.activation {
        if let Some(guard) = &activation.guard {
            let trigger = roots
                .trigger
                .ok_or_else(|| ProtocolRefusal::fault("an-each-guard-has-its-selected-trigger"))?;
            candidates
                .charge(&mut super::admission::diagnostic_context(native.owner))
                .map_err(Stop::Expansion)?;
            let result = match guard {
                ActivationGuard::Source(body) => native.evaluate(
                    Some(body),
                    None,
                    &[Binding::Produced(trigger), Binding::Produced(roots.over)],
                    producers,
                )?,
                ActivationGuard::Package(slot) => {
                    let mut frame = reserve(program.slots.len(), native.owner)?;
                    frame.resize(program.slots.len(), Binding::Unvisited);
                    let over = frame.get_mut(0).ok_or_else(|| {
                        ProtocolRefusal::fault("an-activation-frame-has-its-over-slot")
                    })?;
                    *over = Binding::Produced(roots.over);
                    let trigger_slot = program
                        .activation_slot
                        .and_then(|slot| frame.get_mut(slot))
                        .ok_or_else(|| {
                            ProtocolRefusal::fault("an-each-guard-has-its-trigger-slot")
                        })?;
                    *trigger_slot = Binding::Produced(trigger);
                    native.evaluate(None, Some(slot), &frame, producers)?
                }
            };
            match result {
                DiagnosticEvaluation::Completed {
                    value: Value::Boolean(true),
                    ..
                } => {}
                DiagnosticEvaluation::Completed {
                    value: Value::Boolean(false),
                    ..
                } => return Ok(false),
                DiagnosticEvaluation::Completed { .. } => {
                    return Err(Stop::evaluation(DiagnosticEvaluation::Stopped {
                        cause: DiagnosticStop::NonBoolean,
                        location: None,
                        locus: None,
                    }))
                }
                original => return Err(Stop::evaluation(original)),
            }
        }
    }
    Ok(true)
}

impl Started {
    /// Enter the original program with a path allocated by the native instance
    /// allocator. The private epoch remains separate from that reusable ordinal.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn into_configuration(
        self,
        path: crate::simulation::protocol::identity::ThreadPath,
        program: &crate::simulation::protocol::program::Program<'_>,
        owner: &DiagnosticBudget,
    ) -> Result<super::driver::Configuration, Stop> {
        if !path.steps.is_empty() {
            return Err(ProtocolRefusal::fault("a-start-enters-its-native-root-thread").into());
        }
        // New control owns three initially empty native counter maps. This
        // charges their logical entry overhead, without manufacturing entries.
        owner.retain(3 * 256).map_err(ProjectionStop::Owned)?;
        let lifecycle = super::lifecycle::initial(path.instance, owner)?;
        let mut threads = super::driver::reserve(1, 256, owner)?;
        threads.push(self.into_thread(path, program));
        Ok(super::driver::Configuration {
            threads,
            parallels: Vec::new(),
            queues: super::queue::Queues::new(),
            lifecycle,
            sends: super::send_history::SendHistory::new(),
            trace: Vec::new(),
            summary: super::summary::Summary::new(owner)?,
            queue_context: None,
        })
    }
    /// Append a genuine new native instance to this joint configuration.
    /// Existing queues, transfer, lifecycle and all other C0 frames survive.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn append_to(
        self,
        configuration: &mut super::driver::Configuration,
        path: crate::simulation::protocol::identity::ThreadPath,
        program: &crate::simulation::protocol::program::Program<'_>,
        owner: &DiagnosticBudget,
    ) -> Result<super::driver::ThreadIndex, Stop> {
        if !path.steps.is_empty() {
            return Err(ProtocolRefusal::fault("a-start-enters-its-native-root-thread").into());
        }
        super::driver::work(owner, configuration.lifecycle.len().saturating_add(1))?;
        if configuration.lifecycle.contains_key(&path.instance) {
            return Err(
                ProtocolRefusal::fault("a-new-instance-uses-its-original-free-ordinal").into(),
            );
        }
        owner.retain(3 * 256).map_err(ProjectionStop::Owned)?;
        super::driver::work(owner, configuration.lifecycle.len().saturating_add(1))?;
        owner.retain(256).map_err(ProjectionStop::Owned)?;
        super::witness::reserve_one(&mut configuration.threads, owner, 256)?;
        let index = super::driver::ThreadIndex(configuration.threads.len());
        configuration
            .lifecycle
            .insert(path.instance, Default::default());
        configuration.threads.push(self.into_thread(path, program));
        configuration.queue_context = None;
        Ok(index)
    }

    #[implements("FR-226-AC-9", "FR-226-AC-11")]
    fn into_thread(
        self,
        path: crate::simulation::protocol::identity::ThreadPath,
        program: &crate::simulation::protocol::program::Program<'_>,
    ) -> super::driver::Thread {
        super::driver::Thread {
            path,
            start: self.epoch,
            over: self.roots.over,
            trigger: self.roots.trigger.map(Binding::Produced),
            captures: self.captures,
            bindings: super::bindings::Bindings::new(),
            control: super::control::Control::new(program.root),
            status: super::driver::Status::Running,
            parent: None,
            alive: true,
            branch: None,
        }
    }
}

fn reserve(entries: usize, owner: &DiagnosticBudget) -> Result<Vec<Binding>, ProjectionStop> {
    // Remaining callers immediately initialize every ready primitive binding.
    // Allocation failures preserve actual native buffer bytes, not logical
    // header/slot units as a physical request.
    super::driver::reserve(entries, 16, owner)
}
fn overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}
