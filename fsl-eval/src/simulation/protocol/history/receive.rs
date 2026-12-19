// SPDX-License-Identifier: AGPL-3.0-or-later
//! Receive the actual queued datum and its immutable admission-time sender root.

use std::sync::Arc;

use filament_checked::model::protocol::ProtocolNodeId;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::driver::{self, Configuration, Produced, Production, ThreadIndex};
use super::native::{Effect, EffectData, Kind, Native, Stop};
use super::producer::{Producers, Site};
use super::queue::Change;
use crate::simulation::model::CandidateCount;
use crate::simulation::protocol::ProtocolRefusal;

/// An empty queue waits at this control. Completed false constraints reject
/// only their actual queued inputs; a later thread or queue move can expose a
/// different eligible payload on a separate compatible history.
pub(super) fn receive(
    native: &Native<'_, '_, '_>,
    configuration: &Configuration,
    thread: ThreadIndex,
    node: ProtocolNodeId,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<Produced, Stop> {
    let message = native
        .program
        .messages
        .get(&node)
        .ok_or_else(|| ProtocolRefusal::fault("a-message-node-is-a-message"))?;
    let current = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-receive-has-its-native-thread"))?;
    if message.from.is_none() {
        return Err(ProtocolRefusal::fault("a-receive-names-its-send").into());
    }
    let readable = native.frame(configuration, thread, node)?;
    let mut alternatives = Vec::new();
    let mut inspected_payload = false;
    configuration.queues.visit_deliverable::<Stop>(
        message.channel,
        current.start,
        message.from,
        native.owner,
        |key, position, entry| {
            candidates
                .charge(&mut super::admission::diagnostic_context(native.owner))
                .map_err(Stop::Expansion)?;
            inspected_payload = true;
            // The queue position itself supplies this root. No current sender
            // binding, payload comparison or canonical occurrence lookup does.
            if producers.value(entry.sender)?.is_none() {
                return Err(
                    ProtocolRefusal::fault("a-queued-send-retains-its-native-payload").into(),
                );
            }
            let mut parents = driver::reserve(
                readable.len().checked_add(1).ok_or_else(driver::overflow)?,
                16,
                native.owner,
            )?;
            parents.extend_from_slice(&readable);
            parents.push(Binding::Produced(entry.sender));
            let received = producers
                .derive(Site::Control(node), entry.sender, &parents)?
                .ok_or_else(|| ProtocolRefusal::fault("a-queued-send-has-its-original-producer"))?;
            let mut frame = driver::reserve(readable.len(), 16, native.owner)?;
            frame.extend_from_slice(&readable);
            *frame
                .get_mut(message.record.slot)
                .ok_or_else(|| ProtocolRefusal::fault("a-receive-has-its-native-binder-slot"))? =
                Binding::Produced(received);
            if !native.constraint(node, message.record.constraint, &frame, producers)?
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
            // Arc clone and vector growth are distinct actual retained refs.
            native
                .owner
                .retain(8 + 256)
                .map_err(ProjectionStop::Owned)?;
            alternatives.try_reserve_exact(1).map_err(|_| {
                driver::allocation::<Production>(alternatives.len().saturating_add(1))
            })?;
            alternatives.push(Production {
                actor: None,
                producer: Some(received),
                effect,
                queue: driver::QueueUpdate::Change(Change::Receive {
                    key: Arc::clone(key),
                    start: current.start,
                    position,
                    of: entry.send,
                }),
                progress: driver::Progress::Complete,
            });
            Ok(())
        },
    )?;
    if !alternatives.is_empty() {
        Ok(Produced::Alternatives(alternatives))
    } else if inspected_payload {
        Ok(Produced::Rejected)
    } else {
        // No named-send payload is currently deliverable. In particular this
        // is not evidence that an expression read an unvisited producer.
        Ok(Produced::Deferred)
    }
}
