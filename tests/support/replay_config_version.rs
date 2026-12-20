// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! The original private ConfigVersion package input shared by owner tests.
include!("replay_config_version_document.rs");

/// The unit text selecting [`config_version_domain_document`] as model alias
/// `Config`: FR-108's own `ParentOrder`, `NoCycle` and `VersionUnchanged`
/// clauses, plus `sameIdentity` and `n`.
///
/// FR-105 implements the `state`/`state_clause`,
/// `state`/`operation_anchor` and `state`/`frame` emission a postcondition
/// of `attemptUpdate` needs to reach S5: before it, any clause naming the
/// operation refused `EmitRefusal::UnlocatedOccurrence` at S5
/// (`fsl_package::emit`), because S4 emitted no `state` node
/// at all ("Today FSL emits no `state` node",
/// `spec/functional/FR-105-emit-state-nodes.md`). `VersionUnchanged` below
/// is that postcondition, now reachable through `run_clause` end to end.
pub(crate) fn config_version_unit_and_packages(
) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    config_version_unit_and_packages_for(config_version_domain_document())
}

/// [`config_version_unit_and_packages`]'s unit, selecting `document` (a
/// variant of [`config_version_domain_document`]) as model `Config`.
pub(crate) fn config_version_unit_and_packages_for(
    document: Vec<u8>,
) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let packages =
        fsl_model_intake::package_input([document.as_slice()], fixture.bounds(), fixture.storage())
            .unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {CONFIG_VERSION_PACKAGE_IDENTITY:?};\n\
         invariant ParentOrder using v on Config::ConfigVersion at current {{ \
         present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber }}\n\
         invariant NoCycle using v on Config::ConfigVersion at current {{ \
         not reaches(self, self, parent) }}\n\
         post VersionUnchanged using v on Config::ConfigVersion::attemptUpdate {{ \
         self.versionNumber = pre(self.versionNumber) }}\n\
         function sameIdentity using v(a: Config::ConfigVersion, b: Config::ConfigVersion): \
         Boolean pure {{ a = b }}\n\
         function n using v(a: Config::ConfigVersion): Integer pure {{ 1 }}\n"
    );
    (unit, packages)
}
