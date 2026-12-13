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
) -> Result<CompiledModelUnit, Vec<CompleteDiagnostic>> {
    validate_nonobject_links(document, encoded, object_links, parsed)?;
    let tree = filament_canonical::read(encoded, input_bytes).map_err(|error| {
        vec![diagnostic(
            parsed,
            CompleteCode::RuntimeInvariant,
            CompleteCause::EstablishedInvariantBroken,
            Span { start: 0, end: 0 },
            format!("model-unit document could not be read for canonicalization: {error}"),
        )]
    })?;
    let bytes = filament_canonical::to_vec(&tree, filament_canonical::Limits::new(input_bytes))
        .map_err(|error| {
            vec![diagnostic(
                parsed,
                CompleteCode::RuntimeInvariant,
                CompleteCause::EstablishedInvariantBroken,
                Span { start: 0, end: 0 },
                format!("model-unit document could not be canonicalized: {error}"),
            )]
        })?;
    Ok(CompiledModelUnit { identity, bytes })
}
