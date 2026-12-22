// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-108 (TC-469): the ConfigVersion spine unit text and the domain
//! package it selects. `spine.rs` builds its spine files from these, and
//! `fsl-package`'s emission-to-admission corpus (FR-093-AC-19) emits the
//! same unit, so both read one datum. Nothing here depends on a crate.

#[path = "spine_unit_data.rs"]
mod data;
pub(crate) use data::{DOMAIN_PACKAGE, PACKAGE_IDENTITY};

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
         invariant ValueLimitProbe using v on Config::ConfigVersion at current {{ \
         advance(convert<Integer>(self.versionNumber)) != convert<Integer>(self.versionNumber) }}\n\
         function advance using v(candidate: Integer): Integer pure {{ candidate + 1 }}\n\
         function sameIdentity using v(a: Config::ConfigVersion, b: Config::ConfigVersion): \
         Boolean pure {{ a = b }}\n",
    )
}
