// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recover a rejected observation without offering it to exploration.

use super::{
    default_expansion_stop, Cursor, Cut, ExpansionFailure, Gathered, MemoryModel,
    ObservedIdentities, ProtocolState, ProtocolSystem, ProtocolThreadDisposition,
    ProtocolTransition, Rest, ThreadStep,
};
use crate::context::EvalContext;
use ix_trace_rs::implements;

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    /// Explain a disabled event only if a binding rejected by a relationship
    /// would otherwise reproduce the supplied transition and its post-state.
    /// The observer checks the wire identity, including the send record and key.
    /// Neither the binding nor its post-state enters the enabled expansion.
    ///
    /// # Errors
    /// Propagates the evaluator's expansion stop and any original candidate
    /// cancellation recorded during that expansion, or the observer's error.
    #[implements("FR-731-AC-3", "FSpec-FR-051-AC-9", "FR-941-AC-16")]
    pub fn rejected_relationship<E>(
        &self,
        state: &ProtocolState<M>,
        requested: &str,
        mut begin: impl FnMut() -> Result<(), E>,
        mut matches: impl FnMut(&ProtocolTransition, &ProtocolState<M>) -> Result<bool, E>,
        (stopped, denied): (
            impl Fn(ExpansionFailure, Option<filament_exact::CancelCause>) -> E,
            impl Fn(fsl_foundation::stop_record::StopRecord) -> E,
        ),
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<(&str, &str)>, E> {
        for (ordinal, instance) in &state.instances {
            for (path, thread) in &instance.threads {
                if thread.disposition != ProtocolThreadDisposition::Running {
                    continue;
                }
                let (node, after) = match thread.rest {
                    Rest::Node(node) => (node, Cursor::Exit(node)),
                    Rest::Await(wait) => {
                        let awaited = self
                            .program
                            .awaited(wait)
                            .map_err(ExpansionFailure::from)
                            .map_err(|stop| stopped(stop, None))?;
                        (awaited.event, Cursor::Enter(awaited.then))
                    }
                    _ => continue,
                };
                let Some(clauses) = self.program.related.get(&node) else {
                    continue;
                };
                let text = self
                    .program
                    .text(node)
                    .map_err(ExpansionFailure::from)
                    .map_err(|stop| stopped(stop, None))?;
                if text != requested {
                    continue;
                }
                begin()?;
                let mut budget = self.model.budget();
                let identities = ObservedIdentities::new(&state.model);
                let accesses = self
                    .state_accesses_observing(state, &mut budget, &identities, ctx)
                    .map_err(|stop| stopped(stop, ctx.bounds().cancel().cause()))?;
                let mut gathered = Gathered {
                    rejected: Some(Vec::new()),
                    identity: super::super::identity_limits(),
                    budget,
                    successors: Vec::new(),
                    findings: Vec::new(),
                    cut: Cut::default(),
                };
                self.by_owner_with_identity(
                    instance,
                    self.program.acting.get(&node).copied(),
                    None,
                    &mut gathered,
                    |gathered| {
                        self.event_node(
                            state,
                            ThreadStep {
                                ordinal: *ordinal,
                                path,
                                node,
                            },
                            after,
                            super::Observing {
                                accesses: &accesses,
                                identities: &identities,
                            },
                            gathered,
                            ctx,
                        )
                    },
                )
                .map_err(default_expansion_stop)
                .map_err(|stop| stopped(stop, ctx.bounds().cancel().cause()))?;
                if let Some(stop) =
                    crate::simulation::model::ModelSystem::finite_replay_denial(&gathered.findings)
                {
                    return Err(denied(stop));
                }
                // One binding can generate zero, one or many delivery/actor
                // variants. Equal starts discard bindings with no successor.
                let rejected = gathered.rejected.as_deref().unwrap_or_default();
                for (offset, (transition, post)) in gathered.successors.iter().enumerate() {
                    let end = rejected.partition_point(|(start, _)| *start <= offset);
                    if let Some((_, clause)) = rejected[..end].last() {
                        if transition.node() == Some(text) && matches(transition, post)? {
                            return Ok(Some((text, clauses[*clause].alias)));
                        }
                    }
                }
            }
        }
        Ok(None)
    }
}
