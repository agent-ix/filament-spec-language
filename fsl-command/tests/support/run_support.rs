// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `support` module of `it_run`: the shared helpers, plus the
//! probabilistic model fixture only the run modules use. Loading that
//! fixture in one binary keeps its one test from running once per binary.

#![allow(
    dead_code,
    unused_imports,
    reason = "each binary uses the part of the shared support its modules need"
)]

#[path = "mod.rs"]
mod common;
pub(crate) use common::*;

#[path = "../../../fsl-semantics/tests/support/abstraction.rs"]
pub(crate) mod probabilistic_model;
