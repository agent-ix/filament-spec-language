// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-205: the step identities a checked item reads, which its protocol
//! system's cycle key keeps apart.

use fsl_eval::simulation::protocol::StepReads;
use fsl_replay_base::model_check::item::ModelCheckItem;
use ix_trace_rs::implements;

/// The identity reads of `item`, as its protocol system resolves them into
/// the cycle key.
///
/// A clause reads the step identities its `filament::protocol::{message,
/// delivery, effect}` terms name (FSpec FR-828), which its letters report.
/// Every other item reads no step identity, so every message, delivery and
/// effect ordinal canonicalizes (FR-205-AC-12, FR-205-AC-16). The match is
/// exhaustive so that a new kind of item must state what it reads.
#[must_use]
#[implements("FR-205-AC-17")]
pub(super) fn of_item(item: &ModelCheckItem<'_>) -> StepReads {
    match item {
        ModelCheckItem::Clause { letters, .. } => letters.step_reads(),
        ModelCheckItem::DeadlockFreedom
        | ModelCheckItem::RaceFreedom
        | ModelCheckItem::Invariant { .. }
        | ModelCheckItem::LoopInvariant { .. }
        | ModelCheckItem::LoopTermination { .. } => StepReads::Unread,
    }
}
