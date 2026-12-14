// SPDX-License-Identifier: AGPL-3.0-or-later
//! The comparison of an admitted package with the package its listed sources
//! compile to (FR-665-AC-7).

use ix_trace_rs::implements;

use super::Error;

/// Compare the admitted package with the one the listed sources compile to:
/// the sources its `source_map` names first, then everything but the regions.
#[implements("FR-665-AC-7")]
pub(super) fn check_sources(admitted: &[u8], compiled: &[u8]) -> Result<(), Error> {
    let document = |bytes: &[u8]| {
        serde_json::from_slice::<serde_json::Value>(bytes).map_err(|_| Error::SourceDiffers)
    };
    let (mut admitted, mut compiled) = (document(admitted)?, document(compiled)?);
    if mapped_sources(&admitted) != mapped_sources(&compiled) {
        return Err(Error::SourceIdentityDiffers);
    }
    for package in [&mut admitted, &mut compiled] {
        if let Some(members) = package.as_object_mut() {
            members.remove("source_map");
        }
    }
    if admitted == compiled {
        Ok(())
    } else {
        Err(Error::SourceDiffers)
    }
}

/// The distinct sources the package's `source_map` regions lie in.
fn mapped_sources(package: &serde_json::Value) -> std::collections::BTreeSet<String> {
    package["source_map"]
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|entry| entry["regions"].as_array().into_iter().flatten())
        .map(|region| region["source"].to_string())
        .collect()
}
