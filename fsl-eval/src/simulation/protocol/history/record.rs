// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native ranged records with the exact current correlated binder frame.

use filament_checked::model::protocol::ProtocolNodeId;
use fsl_foundation::budget::{DiagnosticContextUnavailable, DiagnosticStop};
use fsl_foundation::diagnostic::DiagnosticEvaluation;

use super::bindings::Binding;
use super::driver::{self, Configuration, Produced, Production, ThreadIndex};
use super::native::{Effect, EffectData, Kind, Native, Stop};
use super::producer::{Producers, Site};
use crate::simulation::model::CandidateCount;

pub(super) fn event(
    native: &Native<'_, '_, '_>,
    configuration: &Configuration,
    thread: ThreadIndex,
    node: ProtocolNodeId,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<Produced, Stop> {
    if native.program.recommendations.contains_key(&node) {
        return super::recommendation::produce(
            native,
            configuration,
            thread,
            node,
            producers,
            candidates,
        );
    }
    let record = native.program.events.get(&node).ok_or_else(|| {
        crate::simulation::protocol::ProtocolRefusal::fault("an-event-node-has-its-native-record")
    })?;
    if let Some(attempt) = native.program.effects.get(&node) {
        let thread = configuration.threads.get(thread.0).ok_or_else(|| {
            crate::simulation::protocol::ProtocolRefusal::fault("an-effect-has-its-native-thread")
        })?;
        // This dependency is the actual native ST-2 effect keeper, including
        // result-free attempts. Presence is not inferred from a result value.
        match thread.bindings.get(*attempt, native.owner)? {
            Binding::Produced(_) => {}
            Binding::Rejected => {
                // Native ST-2 does not enable an effect without its admitted
                // attempt. This is the exhausted keeper, not a lazy expression
                // read and not an unexplored production obligation.
                return Ok(Produced::Rejected);
            }
            Binding::Unvisited => {
                return Err(Stop::evaluation(DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::ContextUnavailable(
                        DiagnosticContextUnavailable::DependencyUnvisited,
                    ),
                    location: None,
                    locus: None,
                }));
            }
        }
    }
    let readable = native.frame(configuration, thread, node)?;
    let mut alternatives = Vec::new();
    super::range::visit(
        native,
        &record.record_type,
        producers,
        candidates,
        |value, origins, producers, _counter| {
            let produced =
                producers.promote_choice(Site::Control(node), value, origins, &readable)?;
            let mut frame = driver::reserve(readable.len(), 16, native.owner)?;
            frame.extend_from_slice(&readable);
            *frame.get_mut(record.slot).ok_or_else(|| {
                crate::simulation::protocol::ProtocolRefusal::fault(
                    "a-ranged-record-has-its-native-binder-slot",
                )
            })? = Binding::Produced(produced);
            if !native.constraint(node, record.constraint, &frame, producers)?
                || !native.related(node, &frame, producers)?
            {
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
            native
                .owner
                .retain(256)
                .map_err(super::admission::ProjectionStop::Owned)?;
            alternatives.try_reserve_exact(1).map_err(|_| {
                driver::allocation::<Production>(alternatives.len().saturating_add(1))
            })?;
            alternatives.push(Production {
                actor: None,
                producer: Some(produced),
                effect,
                queue: driver::QueueUpdate::None,
                progress: driver::Progress::Complete,
            });
            Ok(())
        },
    )?;
    if alternatives.is_empty() {
        Ok(Produced::Rejected)
    } else {
        Ok(Produced::Alternatives(alternatives))
    }
}
