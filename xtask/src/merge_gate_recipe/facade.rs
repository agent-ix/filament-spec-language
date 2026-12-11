// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `fsl-semantics` facade holds named re-exports only (ADR-041), so a
//! change to it selects what a change to the check crate behind it selects.

use super::{LibRule, Rule, TIMED_CONSUMER};

pub(super) const RULE: Rule = Rule {
    prefix: "fsl-semantics/src/",
    package: Some("fsl-semantics-check"),
    lib: Some(LibRule::SourceModule),
    it_filters: TIMED_CONSUMER,
    large_input: &[],
    note: Some("fsl-semantics facade path: ran the check crate's route"),
    skips: &[],
    threads: None,
};
