// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-205: the step identities a checked item reads, which its protocol
//! system's cycle key keeps apart.

use fsl_eval::simulation::protocol::CycleReads;
use fsl_replay::ModelCheckItem;

/// The identity reads of `item`, as the cycle key of the protocol system that
/// checks it keeps them.
///
/// An item that reads no step identity reads none, so every message, delivery
/// and effect ordinal canonicalizes (FR-205-AC-12, FR-205-AC-16). A clause can
/// express no step read today: the `filament::protocol::{message, delivery,
/// effect}` terms (FSpec FR-828) are not yet a form of the checked clause. So
/// each item gives [`CycleReads::unread`], and this is the one place where the
/// reads derived from a clause's checked step reads enter the cycle key. The
/// match is exhaustive so that a new kind of item must state what it reads.
#[must_use]
pub(super) fn of_item(item: &ModelCheckItem<'_>) -> CycleReads {
    match item {
        ModelCheckItem::Clause { .. }
        | ModelCheckItem::DeadlockFreedom
        | ModelCheckItem::RaceFreedom
        | ModelCheckItem::Invariant { .. }
        | ModelCheckItem::LoopInvariant { .. }
        | ModelCheckItem::LoopTermination { .. } => CycleReads::unread(),
    }
}
