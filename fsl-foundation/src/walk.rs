// SPDX-License-Identifier: AGPL-3.0-or-later
//! The iterative walks of nested structures FSL adds to the shared walker
//! toolkit (`filament-walk`): a fold and a `Debug` writer that keep their
//! own heap stack.

mod debug;
mod fold;
pub use debug::{debug_tree, DebugField, DebugNode};
pub use filament_walk::{Denied as ReservationDenied, Refusal as ReservationRefusal, Reservation};
pub use fold::{fold, fold_reserved, Entered, Flow, Fold, Kids, StorageReservation};
