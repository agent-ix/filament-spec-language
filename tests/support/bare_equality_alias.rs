// SPDX-License-Identifier: AGPL-3.0-or-later
//! `bare_equality` as the `it` binary sees it under `checked-handoff`: the
//! handoff helpers and the TC-1070 fixture, without the module's tests (they
//! belong to `it_handoff`). The fixture keeps its `bare_equality::tc1070`
//! path, so its one test keeps its id.

#[path = "bare_equality_helpers.rs"]
mod helpers;
pub(crate) use helpers::{fixture_request, handoff, tree};

#[path = "../../fsl-semantics/tests/support/tc1070.rs"]
pub(crate) mod tc1070;
