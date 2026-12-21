// SPDX-License-Identifier: AGPL-3.0-or-later
//! Validate all public source execution/evidence facts before selection.

use super::super::{ModelTerminalDeclaration, TerminalWhen};
use super::*;
use fsl_package_read::source_read::{resolve_terminals, PackageTerminalDeclaration};
use ix_trace_rs::implements;

#[implements("FR-752-AC-24")]
pub(super) fn source_owner<'a>(
    input: &ModelCheckInput<'a>,
) -> Result<&'a fsl_package_base::CheckedPackage, ModelBasedTestRefusal> {
    let invalid = || refuse_binding("package");
    let owner = input.reference_source_owner().ok_or_else(invalid)?;
    let graph = owner.checked();
    if !std::ptr::eq(input.probabilistic, graph.probabilistic_model())
        || !input
            .source_probabilistic
            .is_some_and(|table| std::ptr::eq(table, graph.probabilistic_model()))
        || input.read_rewards.is_some()
        || input
            .source_read
            .is_some_and(|read| !read.has_source_owner(owner))
        || input.state_clauses.len() != graph.state_clauses().len()
        || !input
            .state_clauses
            .iter()
            .zip(graph.state_clauses())
            .all(|(actual, expected)| {
                actual.name == expected.name()
                    && actual.identity == *expected.identity()
                    && actual.claim == *expected.claim()
                    && actual.context == *expected.context()
                    && actual.observation == expected.observation()
                    && actual.invariant
                        == (expected.kind()
                            == filament_semantic_value::temporal::StateClauseKind::Invariant)
                    && match (&actual.operation, expected.operation()) {
                        (None, None) => true,
                        (Some((declaring, name)), Some(operation)) => {
                            declaring == operation.declaring()
                                && name == operation.declaration().name()
                        }
                        _ => false,
                    }
            })
    {
        return Err(invalid());
    }
    let canonical = resolve_terminals(owner);
    let terminals_match = match (&input.terminals, &canonical) {
        (Err(actual), Err(expected)) => actual == expected,
        (Ok(actual), Ok(expected)) => {
            actual.len() == expected.len()
                && actual.iter().zip(expected).all(|(actual, expected)| {
                    actual.model.identity() == expected.package
                        && actual.model.label() == expected.model
                        && actual.model.ordinal() == expected.ordinal
                        && actual.node == expected.node
                        && match (actual.declaration, expected.declaration) {
                            (ModelTerminalDeclaration::Any, PackageTerminalDeclaration::Any) => {
                                true
                            }
                            (
                                ModelTerminalDeclaration::When(TerminalWhen::Source(actual)),
                                PackageTerminalDeclaration::When(expected),
                            ) => std::ptr::eq(actual, expected),
                            _ => false,
                        }
                })
        }
        _ => false,
    };
    if !terminals_match {
        return Err(invalid());
    }
    Ok(owner)
}
