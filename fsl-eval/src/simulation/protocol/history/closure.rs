// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native evidence for a quiescent named-receive's exhausted input relation.

use filament_checked::model::protocol::ProtocolNodeId;

use super::driver::{self, Configuration, ParallelIndex, Status, Stop, ThreadIndex};
use super::native::Native;
use crate::simulation::protocol::ProtocolRefusal;

/// This proves a bounded closed case, not an absence-of-payload heuristic.
/// The named sender was exhaustively rejected in THIS instance history and
/// every other actor has retired (apart from native joins awaiting this
/// receiver). No live sibling can still supply an unvisited sender context.
/// The caller has already exhausted native queue alternatives for this state.
pub(super) fn rejected_sender_closed(
    configuration: &Configuration,
    receiver: ThreadIndex,
    node: ProtocolNodeId,
    native: &Native<'_, '_, '_>,
) -> Result<bool, Stop> {
    let current = configuration
        .threads
        .get(receiver.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-closed-receive-retains-its-native-thread"))?;
    let send = native
        .program
        .messages
        .get(&node)
        .and_then(|message| message.from)
        .ok_or_else(|| ProtocolRefusal::fault("a-closed-receive-names-its-native-send"))?;
    for (index, thread) in configuration.threads.iter().enumerate() {
        driver::work(native.owner, 1)?;
        if index == receiver.0 || !thread.alive || thread.start != current.start {
            continue;
        }
        match thread.status {
            Status::Complete | Status::Cancelled => {}
            Status::Waiting(_)
                if ancestor(configuration, receiver, ThreadIndex(index), native)? => {}
            Status::Running | Status::Waiting(_) => return Ok(false),
        }
    }
    // This row is maintained only by actual native send outcomes. Keeping
    // it in the proof key prevents an earlier false iteration from standing
    // in for a later send with a different production history.
    Ok(configuration
        .sends
        .outcome(current.start, send, native.owner)?
        == Some(false))
}

fn ancestor(
    configuration: &Configuration,
    descendant: ThreadIndex,
    wanted: ThreadIndex,
    native: &Native<'_, '_, '_>,
) -> Result<bool, Stop> {
    let mut next = configuration
        .threads
        .get(descendant.0)
        .and_then(|thread| thread.parent);
    let mut visited = 0usize;
    while let Some(ParallelIndex(index)) = next {
        driver::work(native.owner, 1)?;
        // This is the actual native tree's size, not a context/history cap.
        visited = visited.checked_add(1).ok_or_else(driver::overflow)?;
        if visited > configuration.parallels.len() {
            return Err(ProtocolRefusal::fault("native-parallel-parent-links-are-acyclic").into());
        }
        let parent = configuration
            .parallels
            .get(index)
            .ok_or_else(|| ProtocolRefusal::fault("a-receiver-parent-parallel-is-retained"))?
            .parent;
        if parent == wanted {
            return Ok(true);
        }
        next = configuration
            .threads
            .get(parent.0)
            .ok_or_else(|| {
                ProtocolRefusal::fault("a-parent-parallel-retains-its-native-parent-thread")
            })?
            .parent;
    }
    Ok(false)
}
