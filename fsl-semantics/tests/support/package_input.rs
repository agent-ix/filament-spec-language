// SPDX-License-Identifier: AGPL-3.0-or-later
//! The neutral FSL input every `fsl-semantics` integration binary builds from
//! hand-authored JSON fixtures.

/// Builds a neutral FSL input for pure semantics tests from hand-authored
/// JSON fixtures. This deliberately performs no FCD parsing or validation.
pub(crate) fn package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<fsl_semantics::model::intake::ModelPackageInput, String> {
    use fsl_semantics::model::intake::{ModelPackageDocument, ModelPackageInput};

    let mut input = ModelPackageInput::new();
    for bytes in documents {
        let mut deserializer = serde_json::Deserializer::from_slice(bytes);
        deserializer.disable_recursion_limit();
        let value: serde_json::Value = serde::Deserialize::deserialize(&mut deserializer)
            .map_err(|error| error.to_string())?;
        let identity = value
            .get("package")
            .and_then(|package| package.get("identity"))
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| "fixture has no package.identity".to_owned())?
            .to_owned();
        input
            .insert(
                identity,
                ModelPackageDocument::from_value(value),
                bytes.len() as u64,
            )
            .map_err(|duplicate| duplicate.to_string())?;
    }
    Ok(input)
}
