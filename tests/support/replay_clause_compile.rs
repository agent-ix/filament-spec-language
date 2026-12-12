// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Original private clause compilation inputs, retaining both format oracles.
use crate::clause_request_fixture::source;
use crate::composition_fixture::ComposedUnit;
use crate::nodes_fixture::unit_and_packages;
use fsl_replay_spine::spine::{CompileRefusal, DependencyInput, SpineLimits};
// Keep the oracle where the private fixture's actual package input is owned.
// Original refusals remain typed refusals; only a successful public S4 emission
// reaches the strict formatted-package comparison.
pub(crate) fn compose(
    identity: fsl_foundation::SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
) -> Result<ComposedUnit, Box<fsl_replay_spine::spine::CompileRefusal>> {
    let original = crate::composition_fixture::compose(
        identity.clone(),
        path,
        bytes,
        packages,
        dependencies,
        limits,
    )?;
    let parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser_context,
        identity.clone(),
        path,
        bytes,
        limits.source,
    )
    .expect("the original fixture passed S1");
    let formatted = fsl_cst::format::format_with_limit(&parsed, usize::MAX)
        .expect("the admitted private fixture formats");
    let mut formatted_limits = limits;
    formatted_limits.source.source_bytes = limits.source.source_bytes.max(formatted.len());
    let formatted_identity = identity;
    let reparsed = fsl_cst::parse(
        &parser_context,
        formatted_identity.clone(),
        path,
        formatted.as_bytes(),
        formatted_limits.source,
    )
    .expect("formatted S1 retains the owning limits");
    assert_eq!(
        fsl_cst::format::format_with_limit(&reparsed, usize::MAX).unwrap(),
        formatted,
        "{path}: private fixture second-pass bytes",
    );
    crate::composition_fixture::compose(
        formatted_identity,
        path,
        formatted.as_bytes(),
        packages,
        dependencies,
        formatted_limits,
    )
    .unwrap_or_else(|refusal| panic!("{path}: formatted private fixture refuses: {refusal:?}"));
    Ok(original)
}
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
