// SPDX-License-Identifier: AGPL-3.0-or-later
//! Access to published FSpec files through the qualification crate that owns its dependency.

/// Exact bytes of a file published by the pinned FSpec package.
pub(crate) fn file(path: &str) -> &'static [u8] {
    fsl_qualification::test_support::fspec_standard::published_file(path)
        .unwrap_or_else(|| panic!("FSpec does not publish {path}"))
}

/// JSON value from a file published by the pinned FSpec package.
pub(crate) fn json(path: &str) -> serde_json::Value {
    serde_json::from_slice(file(path)).unwrap_or_else(|error| panic!("{path} is not JSON: {error}"))
}
