// SPDX-License-Identifier: AGPL-3.0-or-later
// Serialized model input retained by the native call fixtures.

pub(crate) struct LookupDriverFixture {
    pub(crate) source: String,
    pub(crate) packages: fsl_semantics::model::intake::ModelPackageInput,
    /// The model document `packages` was read from.
    pub(crate) _document: Vec<u8>,
}
