// SPDX-License-Identifier: AGPL-3.0-or-later
//! Isolated heavy CX-1 refinement liveness integration test.

#[path = "support/claims.rs"]
pub mod claims;
#[path = "../../tests/support/refinement_aux.rs"]
mod refinement_aux;
#[path = "it/refinement_liveness_cx1.rs"]
mod refinement_liveness_cx1;
#[path = "it/refinement_liveness_support.rs"]
mod refinement_liveness_support;
#[path = "../../tests/support/ring_world.rs"]
mod ring_world;
#[path = "support/route.rs"]
#[allow(
    dead_code,
    reason = "shared integration fixture helpers span multiple test binaries"
)]
mod route;
