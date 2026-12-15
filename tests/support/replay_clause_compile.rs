// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Original private clause compilation inputs, retaining both format oracles.
use crate::clause_request_fixture::source;
use crate::nodes_fixture::unit_and_packages;

include!("replay_clause_compose.rs");

pub(crate) fn compiled() -> ComposedUnit {
    let (unit, packages) = unit_and_packages();
    compose(
        source(),
        "clause-run.native",
        unit.as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap_or_else(|refusal| panic!("compile refused: {refusal:?}"))
}
