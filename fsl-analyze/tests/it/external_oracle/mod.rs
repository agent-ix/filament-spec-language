// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 "Agreement evidence from external tools": the named cases, the
//! legs that need no external tool and the export of each case. The legs that
//! run a tool are the separate cross-check target.

mod cases;
pub(crate) mod probabilistic;
pub(crate) mod runner;
