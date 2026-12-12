// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! The original private ConfigVersion package input shared by owner tests.
use serde_json::json;
pub(crate) const CONFIG_VERSION_PACKAGE_IDENTITY: &str = "test/config-version";

pub(crate) fn config_version_type() -> String {
    format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/ConfigVersion")
}

pub(crate) fn config_version_population_identity() -> String {
    format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/config_history")
}

/// FR-108's own bound: `versionNumber` is `Int[0, 1000]`, a package-declared
/// `VersionNumber` value type (FR-056's `value-type/v1` scalar reader),
/// not the native `Integer` this fixture formerly used --
/// the below-range and above-range corpus cases need a real domain bound to
/// refuse against.
pub(crate) fn version_number_type() -> String {
    format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/VersionNumber")
}

/// The `test/config-version` domain package: `ConfigVersion` (`versionNumber:
/// VersionNumber` (`Int[0, 1000]`), `parent: Reference<ConfigVersion>?`),
/// one operation `attemptUpdate` (FR-105-AC-1's own frame, `modifies
/// [versionNumber]` only, no parameters, returns `Boolean`), one closed
/// population `config_history`.
pub(crate) fn config_version_domain_document() -> Vec<u8> {
    config_version_domain_document_with_operations(Vec::new())
}

/// [`config_version_domain_document`], with `extra_operations` appended
/// after `attemptUpdate` (TC-466 step 3): the one fact "what
/// `ConfigVersion` operations exist" stays in this one builder rather than
/// a second, hand-duplicated envelope for step 3's `probe`.
pub(crate) fn config_version_domain_document_with_operations(
    extra_operations: Vec<serde_json::Value>,
) -> Vec<u8> {
    let config_version = config_version_type();
    let version_number = version_number_type();
    let version_number_identity = format!("{config_version}/versionNumber");
    let parent_identity = format!("{config_version}/parent");
    let operation_identity = format!("{config_version}/attemptUpdate");
    let population = config_version_population_identity();
    let bound = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{version_number}/constraints/{keyword}"),
            "keyword": keyword,
            "operands": {"value": value},
            "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"),
            "origin": {
                "generated": {
                    "generatorIdentity": version_number.clone(),
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [version_number.clone()],
                }
            },
        })
    };
    let mut operations = vec![json!({
        "identity": operation_identity,
        "name": "attemptUpdate",
        "params": [],
        "returns": {
            "typeRef": "ix://filament/native/Boolean",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "nullable": false,
        },
        "pre": [],
        "post": [],
        "origin": {
            "source": {
                "sourceIdentity": format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/spec"),
                "path": "spec.fspec",
                "startLine": 1,
                "startColumn": 1,
            },
        },
        // FR-105-AC-1: `attemptUpdate`'s frame modifies exactly
        // `versionNumber`, never `parent`.
        "frame": {
            "modifies": [version_number_identity],
            "creates": [],
            "deletes": [],
        },
    })];
    operations.extend(extra_operations);
    let envelope = json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {
            "identity": format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/spec"),
            "version": "1.0.0",
            "dialect": "spec-bundle",
        },
        "package": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
            "version": "1.0.0",
            "mappingVersions": [],
            "profileVersions": [],
        },
        "occurrences": [],
        "extensions": [],
        "constructs": [
            {
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "object_type"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": "record",
                    "members": {},
                    "meaning": "filament.meaning.model.object-type/v1",
                },
            },
            {
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "population"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": "record",
                    "members": {},
                    "meaning": "filament.meaning.model.population/v1",
                },
            },
            {
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "value_type"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": "record",
                    "members": {},
                    "meaning": "filament.meaning.model.value-type/v1",
                },
            },
        ],
        "types": [
            {
                "identity": version_number.clone(),
                "displayName": version_number.clone(),
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "value_type"},
                "roles": [],
                "origin": {
                    "generated": {
                        "generatorIdentity": version_number.clone(),
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [version_number.clone()],
                    }
                },
                "extensions": [],
                "unknownPolicy": "reject",
                "scalar": "integer",
                "constraints": [bound("min", "0"), bound("max", "1000")],
            },
            {
                "identity": config_version,
                "displayName": config_version,
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "object_type"},
                "roles": [],
                "origin": {
                    "generated": {
                        "generatorIdentity": config_version,
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [config_version],
                    }
                },
                "constraints": [],
                "extensions": [],
                "unknownPolicy": "reject",
                "supertypes": [],
                "fields": [
                    {
                        "identity": version_number_identity,
                        "name": "versionNumber",
                        "typeRef": version_number,
                        "presence": "required",
                        "nullable": false,
                        "defaultKind": "none",
                        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                        "origin": {
                            "generated": {
                                "generatorIdentity": version_number_identity,
                                "generatorVersion": "1.0.0",
                                "inputIdentities": [version_number_identity],
                            }
                        },
                    },
                    {
                        "identity": parent_identity,
                        "name": "parent",
                        "typeRef": config_version,
                        "presence": "optional",
                        "nullable": false,
                        "defaultKind": "none",
                        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                        "origin": {
                            "generated": {
                                "generatorIdentity": parent_identity,
                                "generatorVersion": "1.0.0",
                                "inputIdentities": [parent_identity],
                            }
                        },
                    },
                ],
                "operations": operations,
            },
        ],
        "populations": [
            {
                "identity": population,
                "displayName": population,
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "population"},
                "members": [config_version],
                "extent": "closed",
                "origin": {
                    "generated": {
                        "generatorIdentity": population,
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [population],
                    }
                },
            },
        ],
    });
    envelope.to_string().into_bytes()
}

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
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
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
