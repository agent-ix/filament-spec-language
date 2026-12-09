// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-108 (TC-469): the ConfigVersion spine unit text and the domain
//! package it selects. `spine.rs` builds its spine files from these, and
//! `fsl-package`'s emission-to-admission corpus (FR-093-AC-19) emits the
//! same unit, so both read one datum. Nothing here depends on a crate.

/// `example/config-version`'s Semantic IR 2.0.0 domain package (FR-103-AC-1
/// declarations: `ConfigVersion` with `versionNumber: Int[0, 1000]` and
/// optional `parent`, population `config_history`, operation `attemptUpdate`
/// with frame `modifies [versionNumber]`). AGPL-3.0-only, like the generated
/// unit below: one example, one licence (its own
/// `model.semantic-ir.json.license` sidecar carries the SPDX header, since
/// the Semantic IR 2.0.0 schema (`agent-ix-semantic-ir`) forbids an extra
/// top-level member such as `license` -- confirmed against the pinned
/// `filament-core-data` revision's `schema.rs::semantic_ir`, which
/// `forbid_extra`s every member outside its own closed `IR_OPTIONAL_MEMBERS`
/// list).
pub(crate) const DOMAIN_PACKAGE: &str = include_str!("model.semantic-ir.json");

/// The package identity FR-108's own unit text selects:
/// `model Config = "example/config-version";`.
pub(crate) const PACKAGE_IDENTITY: &str = "example/config-version";

/// FR-108's own `1-draft` unit text, selecting [`DOMAIN_PACKAGE`] by its
/// identity: one fixed unit, shared by
/// every case (the corpus table selects different clauses and functions
/// *within* it, never a different unit).
pub(crate) fn unit_text() -> String {
    format!(
        "// SPDX-License-Identifier: AGPL-3.0-only\n\
         language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {PACKAGE_IDENTITY:?};\n\
         invariant ParentOrder using v on Config::ConfigVersion at current {{ \
         present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber }}\n\
         invariant NoCycle using v on Config::ConfigVersion at current {{ \
         not reaches(self, self, parent) }}\n\
         post VersionAdvances using v on Config::ConfigVersion::attemptUpdate {{ \
         (result implies convert<Integer>(self.versionNumber) = pre(self.versionNumber) + 1) \
         and (not result implies self.versionNumber = pre(self.versionNumber)) }}\n\
         function sameIdentity using v(a: Config::ConfigVersion, b: Config::ConfigVersion): \
         Boolean pure {{ a = b }}\n",
    )
}
