// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared ConfigVersion domain bytes and package identity.

/// `example/config-version`'s Semantic IR 2.0.0 domain package (FR-103-AC-1
/// declarations: `ConfigVersion` with `versionNumber: Int[0, 1000]` and
/// optional `parent`, population `config_history`, operation `attemptUpdate`
/// with frame `modifies [versionNumber]`). AGPL-3.0-only, like the generated
/// unit in `spine_unit.rs`: one example, one licence (its own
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
