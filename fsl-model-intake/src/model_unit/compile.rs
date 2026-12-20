// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

#[implements("FR-710-AC-4")]
pub(super) fn canonicalize(
    parsed: &FormsSource,
    identity: String,
    document: &Value,
    encoded: &[u8],
    object_links: &[ObjectLinks],
    input_bytes: u64,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<CompiledModelUnit, CompileFailure> {
    validate_nonobject_links(document, encoded, object_links, parsed, bounds, storage)?;
    let tree = filament_canonical::read(encoded, input_bytes)
        .map_err(|error| {
            vec![diagnostic(
                parsed,
                CompleteCode::RuntimeInvariant,
                CompleteCause::EstablishedInvariantBroken,
                Span { start: 0, end: 0 },
                format!("model-unit document could not be read for canonicalization: {error}"),
            )]
        })
        .map_err(CompileFailure::Diagnostics)?;
    let bytes = filament_canonical::to_vec(&tree, filament_canonical::Limits::new(input_bytes))
        .map_err(|error| {
            vec![diagnostic(
                parsed,
                CompleteCode::RuntimeInvariant,
                CompleteCause::EstablishedInvariantBroken,
                Span { start: 0, end: 0 },
                format!("model-unit document could not be canonicalized: {error}"),
            )]
        })
        .map_err(CompileFailure::Diagnostics)?;
    Ok(CompiledModelUnit { identity, bytes })
}
