// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `support` module of `it_handoff`: the shared helpers, plus the
//! probabilistic model fixture only the handoff modules use. Loading that
//! fixture in one binary keeps its one test from running once per binary.

#[path = "mod.rs"]
mod common;
pub(crate) use common::*;

#[allow(
    dead_code,
    unused_imports,
    reason = "the handoff modules use the part of the fixture they need"
)]
#[path = "../../fsl-semantics/tests/support/abstraction.rs"]
pub(crate) mod probabilistic_model;
