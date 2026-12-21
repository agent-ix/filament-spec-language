// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-458: FR-103's spine intake and assembly of a domain package's
//! operations and frames, over a hand-written `example/config-version`
//! Semantic IR 2.0.0 document (the shape TC-458 itself describes), admitted
//! through `model::intake::unit::admit_unit` and assembled by
//! `PackageDeclarations::assemble` -- the same `admit_unit` ->
//! `PackageDeclarations::assemble` pipeline `fsl_package::emit::tests`'
//! `assemble_with_models` already exercises for a model-bearing unit, built
//! locally here since this crate does not depend on `fsl-package`.
//!
//! `versionNumber` is a package-declared bound integer scalar
//! (`VersionNumber`, `Int[0, 1000]`), per TC-458's own fixture text, read
//! through `filament.meaning.model.value-type/v1` (`meaning::VALUE_TYPE`,
//! `read_value_type`, `fsl-semantics/src/model/intake.rs`) --
//! [`version_number_value_type`] builds the shared `VersionNumber`
//! construct/type pair every `ConfigVersion` fixture in this file uses.
//! [`bound_integer_value_type_admits_and_assembles`] below exercises the
//! same reader end to end over a second, dedicated fixture (a `Widget`
//! object type with a `VersionNumber`-typed field), independent of
//! `ConfigVersion`. AC-3's second parameter, `delta`, is typed by the same
//! `VersionNumber` declaration and assembles to the same `Int[0, 1000]`.

use filament_checked::key::DeclarationKey;
use filament_checked::model::operation::OperationDeclaration;
use filament_exact::{Presence, ValueType};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::declaration::ObjectTypeDeclaration;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::meaning;
use fsl_semantics::model::intake::UnitIntakeCause;
use ix_trace_rs::trace;
use serde_json::{json, Value};

// The fixtures live in a support file so the other binaries can compile them
// without these tests.
#[allow(dead_code, reason = "some fixtures are used only by other binaries")]
#[path = "../support/model_operations_fixtures.rs"]
mod fixtures;
pub(crate) use fixtures::*;
#[path = "../support/kernel.rs"]
mod kernel;
pub(crate) use kernel::operation_copy;

/// FR-103-AC-1 (TC-458 step 1): the `ConfigVersion` domain package admits.
/// `Config::ConfigVersion` has `versionNumber: Int[0, 1000]` (required) and
/// `parent: Reference<Config::ConfigVersion>` (optional), and `attemptUpdate`
/// has no parameters, result `Boolean`, and an effect whose `modifies` is
/// exactly the `versionNumber` field key.
#[trace("TC-458", "FR-103-AC-1")]
#[test]
fn an_operation_and_its_frame_admit_and_assemble() {
    let document = config_version_document(
        attempt_update(
            json!([]),
            json!({
                "modifies": [config_version_identity("versionNumber")],
                "creates": [],
                "deletes": [],
            }),
        ),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let declarations = admit_and_assemble(&document).expect("the fixture admits and assembles");
    assert_eq!(declarations.models.len(), 1);

    let (unit, packages) = config_unit(&document);
    let built = parse_and_build(&unit);
    let views = crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the package admits");
    let config_version_key = DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: format!("ix://{PACKAGE_IDENTITY}/ConfigVersion"),
    };
    let config_version_id = views[0].view.type_identities()[&config_version_key].clone();
    let declared = declarations
        .types
        .object_type(config_version_id.clone())
        .expect("ConfigVersion is declared");
    assert_eq!(declared.name(), "Config::ConfigVersion");

    let version_number = declared
        .attributes()
        .iter()
        .find(|field| field.name() == "versionNumber")
        .expect("versionNumber is an attribute");
    assert_eq!(version_number.value_type(), &version_number_bound());
    assert_eq!(version_number.presence(), Presence::Required);

    let parent = declared
        .attributes()
        .iter()
        .find(|field| field.name() == "parent")
        .expect("parent is an attribute");
    assert_eq!(
        parent.value_type(),
        &ValueType::Reference(config_version_id.clone())
    );
    assert_eq!(parent.presence(), Presence::Optional);

    let operation = declarations
        .operations
        .declared_by(config_version_id)
        .iter()
        .find(|operation| operation.name() == "attemptUpdate")
        .expect("attemptUpdate is declared on ConfigVersion");
    assert_eq!(operation.parameters(), &[]);
    assert_eq!(operation.result(), Some(&ValueType::Boolean));
    assert_eq!(
        operation.effect().modifies,
        vec![frame_key("versionNumber")]
    );
    assert_eq!(operation.effect().creates, Vec::new());
    assert_eq!(operation.effect().deletes, Vec::new());
}

/// FR-103-AC-1's own bound-scalar half, over a small dedicated fixture
/// independent of `ConfigVersion`: the same package-declared `VersionNumber`
/// value type ([`version_number_value_type`]) and an object type `Widget`
/// with one required field of that type -- proving FR-056's `value-type/v1`
/// scalar reader all the way through this file's own
/// `admit_unit`/`PackageDeclarations::assemble` pipeline with no other
/// declaration beside it: `Widget.num` assembles to `Int[0, 1000]`.
#[trace("TC-458", "FR-103-AC-1")]
#[test]
fn bound_integer_value_type_admits_and_assembles() {
    let (version_number_construct, version_number_type, version_number) =
        version_number_value_type();
    let widget = format!("ix://{PACKAGE_IDENTITY}/Widget");
    let document = wire_envelope(
        json!([
            wire_construct("object_type", meaning::OBJECT_TYPE, json!({})),
            version_number_construct,
        ]),
        json!([
            version_number_type,
            wire_type(
                &widget,
                "object_type",
                json!({
                    "supertypes": [],
                    "operations": [],
                    "relationships": [],
                    "fields": [wire_field(
                        &format!("{widget}/num"),
                        "num",
                        &version_number,
                        "required",
                        1,
                    )],
                }),
            ),
        ]),
        json!([]),
    )
    .to_string()
    .into_bytes();
    let declarations =
        admit_and_assemble(&document).expect("the bound-scalar fixture admits and assembles");

    let (unit, packages) = config_unit(&document);
    let built = parse_and_build(&unit);
    let views = crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the package admits");
    let widget_key = DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: widget.clone(),
    };
    let widget_id = views[0].view.type_identities()[&widget_key].clone();
    let declared = declarations
        .types
        .object_type(widget_id)
        .expect("Widget is declared");
    let num = declared
        .attributes()
        .iter()
        .find(|field| field.name() == "num")
        .expect("num is an attribute");
    assert_eq!(num.value_type(), &version_number_bound());
    assert_eq!(num.presence(), Presence::Required);
}

/// FR-322's model operation owners include persistence interfaces. An
/// admitted interface remains an original-only model declaration, so its
/// storage metadata and operation signatures must not make assembly reject a
/// package that does not select an interface operation in native source.
#[trace("FSpec-FR-322-AC-25", "TC-235")]
#[test]
fn persistence_interface_model_members_do_not_block_assembly() {
    let order = format!("ix://{PACKAGE_IDENTITY}/Order");
    let order_id = format!("{order}/id");
    let store = format!("ix://{PACKAGE_IDENTITY}/OrderStore");
    let operation = |name: &str| {
        let identity = format!("{store}/{name}");
        json!({
            "identity": identity,
            "name": name,
            "params": [],
            "pre": [],
            "post": [],
            "frame": {"modifies": [], "creates": [], "deletes": []},
            "origin": {
                "generated": {
                    "generatorIdentity": identity,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [identity],
                }
            },
        })
    };
    let document = wire_envelope(
        json!([
            wire_construct(
                "object_type",
                meaning::OBJECT_TYPE,
                json!({"identityFields": "required"}),
            ),
            wire_construct(
                "persistence_interface",
                meaning::PERSISTENCE_INTERFACE,
                json!({"persists": "required"}),
            ),
        ]),
        json!([
            wire_type(
                &order,
                "object_type",
                json!({
                    "identityFields": [order_id],
                    "fields": [wire_field(
                        &format!("{order}/id"),
                        "id",
                        "ix://filament/native/Boolean",
                        "required",
                        1,
                    )],
                    "operations": [],
                    "relationships": [],
                }),
            ),
            wire_type(
                &store,
                "persistence_interface",
                json!({
                    "fields": [],
                    "operations": [operation("get"), operation("save")],
                    "persists": [order],
                }),
            ),
        ]),
        json!([]),
    )
    .to_string()
    .into_bytes();

    admit_and_assemble(&document)
        .expect("an original-only persistence interface must not block model assembly");
}

/// FR-322's model operation owners include processes. A process's identified
/// runs use the object-type surface, so assembly must keep its fields,
/// supertypes and operation signatures while its ordered steps remain domain
/// package data.
#[trace("FSpec-FR-322-AC-25", "TC-235")]
#[test]
fn process_model_members_assemble_as_an_identified_run_type() {
    let workflow = format!("ix://{PACKAGE_IDENTITY}/Workflow");
    let workflow_id = format!("{workflow}/id");
    let workflow_step = format!("{workflow}/begin");
    let process = format!("ix://{PACKAGE_IDENTITY}/Fulfilment");
    let correlation = format!("{process}/correlation_id");
    let restart = format!("{process}/restart");
    let step = format!("{process}/receive");
    let document = wire_envelope(
        json!([wire_construct(
            "process",
            meaning::PROCESS,
            json!({"identityFields": "required", "steps": "required"}),
        )]),
        json!([
            wire_type(
                &workflow,
                "process",
                json!({
                    "identityFields": [workflow_id],
                    "fields": [wire_field(
                        &format!("{workflow}/id"),
                        "id",
                        "ix://filament/native/Boolean",
                        "required",
                        1,
                    )],
                    "operations": [],
                    "steps": [{
                        "identity": workflow_step,
                        "name": "begin",
                        "stepKind": "command",
                        "consumes": [],
                        "emits": [],
                        "origin": {
                            "generated": {
                                "generatorIdentity": workflow_step,
                                "generatorVersion": "1.0.0",
                                "inputIdentities": [workflow_step],
                            }
                        },
                    }],
                }),
            ),
            wire_type(
                &process,
                "process",
                json!({
                "identityFields": [correlation],
                "supertypes": [workflow],
                "fields": [wire_field(
                    &format!("{process}/correlation_id"),
                    "correlation_id",
                    "ix://filament/native/UUID",
                    "required",
                    1,
                )],
                "operations": [{
                    "identity": restart,
                    "name": "restart",
                    "params": [],
                    "returns": {
                        "typeRef": "ix://filament/native/Boolean",
                        "multiplicity": {
                            "lower": 1,
                            "upper": 1,
                            "ordered": false,
                            "unique": true,
                        },
                        "nullable": false,
                    },
                    "pre": [],
                    "post": [],
                    "frame": {
                        "modifies": [],
                        "creates": [process],
                        "deletes": [process],
                    },
                    "origin": {
                        "generated": {
                            "generatorIdentity": restart,
                            "generatorVersion": "1.0.0",
                            "inputIdentities": [restart],
                        }
                    },
                }],
                "steps": [{
                    "identity": step,
                    "name": "receive",
                    "stepKind": "command",
                    "consumes": [],
                    "emits": [],
                    "origin": {
                        "generated": {
                            "generatorIdentity": step,
                            "generatorVersion": "1.0.0",
                            "inputIdentities": [step],
                        }
                    },
                }],
                }),
            ),
        ]),
        json!([]),
    )
    .to_string()
    .into_bytes();

    let declarations = admit_and_assemble(&document).expect(
        "a process's identified-run members and process-valued create/delete frame entries must assemble",
    );

    let (unit, packages) = config_unit(&document);
    let built = parse_and_build(&unit);
    let views = crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the process package admits");
    let identities = views[0].view.type_identities();
    let key = |node: &str| DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: node.to_owned(),
    };
    let workflow_effective = identities[&key(&workflow)].clone();
    let process_effective = identities[&key(&process)].clone();
    let declared = declarations
        .types
        .object_type(process_effective.clone())
        .expect("Fulfilment is projected as an identified run type");
    assert_eq!(declared.name(), "Config::Fulfilment");
    assert_eq!(declared.supertypes(), &[workflow_effective]);
    let correlation = declared
        .attributes()
        .iter()
        .find(|field| field.name() == "correlation_id")
        .expect("the process correlation field is projected");
    assert_eq!(correlation.value_type(), &ValueType::Uuid);
    assert_eq!(correlation.presence(), Presence::Required);

    let operation = declarations
        .operations
        .declared_by(process_effective)
        .iter()
        .find(|operation| operation.name() == "restart")
        .expect("the process operation is projected");
    assert_eq!(operation.parameters(), &[]);
    assert_eq!(operation.result(), Some(&ValueType::Boolean));
    assert_eq!(operation.effect().modifies, Vec::new());
    assert_eq!(operation.effect().creates, vec![key(&process)]);
    assert_eq!(operation.effect().deletes, vec![key(&process)]);
}

/// FR-322 model-owned fields project from a state-machine owner through the
/// same checked object surface used for its operations.
#[trace("FSpec-FR-322-AC-30", "TC-235")]
#[test]
fn state_machine_fields_assemble_on_the_state_owner() {
    let machine = format!("ix://{PACKAGE_IDENTITY}/OrderLifecycle");
    let placed = format!("{machine}/placed");
    let place = format!("{machine}/place");
    let transition = format!("{machine}/place_transition");
    let state = |name: &str| {
        let identity = format!("{machine}/{name}");
        json!({
            "identity": identity,
            "name": name,
            "origin": {
                "generated": {
                    "generatorIdentity": identity,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [identity],
                }
            },
        })
    };
    let document = wire_envelope(
        json!([wire_construct(
            "state_machine",
            meaning::STATE_MACHINE,
            json!({"states": "required", "transitions": "required"}),
        )]),
        json!([wire_type(
            &machine,
            "state_machine",
            json!({
                "fields": [wire_field(
                    &placed,
                    "placed",
                    "ix://filament/native/Boolean",
                    "required",
                    1,
                )],
                "operations": [{
                    "identity": place,
                    "name": "place",
                    "params": [],
                    "pre": [],
                    "post": [],
                    "frame": {"modifies": [placed], "creates": [], "deletes": []},
                    "origin": {
                        "generated": {
                            "generatorIdentity": place,
                            "generatorVersion": "1.0.0",
                            "inputIdentities": [place],
                        }
                    },
                }],
                "clauses": [],
                "supertypes": [],
                "states": [state("Draft"), state("Placed")],
                "transitions": [{
                    "identity": transition,
                    "from": format!("{machine}/Draft"),
                    "to": format!("{machine}/Placed"),
                    "trigger": place,
                    "emits": [],
                    "origin": {
                        "generated": {
                            "generatorIdentity": transition,
                            "generatorVersion": "1.0.0",
                            "inputIdentities": [transition],
                        }
                    },
                }],
            }),
        )]),
        json!([]),
    )
    .to_string()
    .into_bytes();

    let declarations = admit_and_assemble(&document)
        .expect("a representable state-machine field assembles on its state owner");
    let (unit, packages) = config_unit(&document);
    let built = parse_and_build(&unit);
    let views = crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the state-machine package admits");
    let machine_key = DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: machine,
    };
    let machine_effective = views[0].view.type_identities()[&machine_key].clone();
    let declared = declarations
        .types
        .object_type(machine_effective)
        .expect("OrderLifecycle is projected on the checked object surface");
    let placed = declared
        .attributes()
        .iter()
        .find(|field| field.name() == "placed")
        .expect("the state-machine field is projected");
    assert_eq!(placed.value_type(), &ValueType::Boolean);
    assert_eq!(placed.presence(), Presence::Required);
}

/// Native UUID identity fields project on ordinary object owners as well as
/// process-owned run types.
#[trace("FSpec-FR-322-AC-31", "TC-235")]
#[test]
fn object_uuid_field_projects_as_uuid() {
    let order = format!("ix://{PACKAGE_IDENTITY}/Order");
    let order_id = format!("{order}/order_id");
    let document = wire_envelope(
        json!([wire_construct(
            "object_type",
            meaning::OBJECT_TYPE,
            json!({"identityFields": "required"}),
        )]),
        json!([wire_type(
            &order,
            "object_type",
            json!({
                "identityFields": [order_id],
                "fields": [wire_field(
                    &format!("{order}/order_id"),
                    "order_id",
                    "ix://filament/native/UUID",
                    "required",
                    1,
                )],
                "operations": [],
                "relationships": [],
                "supertypes": [],
            }),
        )]),
        json!([]),
    )
    .to_string()
    .into_bytes();

    let declarations = admit_and_assemble(&document)
        .expect("an object UUID identity field is assembled as a native UUID");
    let (unit, packages) = config_unit(&document);
    let built = parse_and_build(&unit);
    let views = crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the object package admits");
    let order_key = DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: order,
    };
    let order_effective = views[0].view.type_identities()[&order_key].clone();
    let declared = declarations
        .types
        .object_type(order_effective)
        .expect("Order is projected on the checked object surface");
    let order_id = declared
        .attributes()
        .iter()
        .find(|field| field.name() == "order_id")
        .expect("the object UUID identity field is projected");
    assert_eq!(order_id.value_type(), &ValueType::Uuid);
    assert_eq!(order_id.presence(), Presence::Required);
}

/// FR-103-AC-2 (TC-458 step 2, part 1): `modifies` naming no declaration of
/// the package refuses `missing_declaration`/`missing-name` at that entry,
/// and no declaration is admitted.
///
/// The FCD schema validator (`agent-ix-semantic-ir`, the version Cargo.lock resolves)
/// has its own, coarser frame-path resolution rule
/// (`UNRESOLVED_FRAME_PATH`), which would otherwise preempt this reader's
/// own, strictly finer classification (`resolve_pending_frames`) for every
/// case this AC and FND-003/SR-722 draw a real distinction over --
/// `validate_with_semantic_ir` filters that one diagnostic out so this
/// reader's own classification always decides (see its own doc comment).
#[trace("TC-458", "FR-103-AC-2")]
#[test]
fn a_modifies_entry_naming_no_declaration_refuses_missing_declaration() {
    let missing = config_version_identity("missing");
    let document = config_version_document(
        attempt_update(
            json!([]),
            json!({
                "modifies": [missing.clone()],
                "creates": [],
                "deletes": [],
            }),
        ),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let refusal = admit(&document).expect_err("a missing frame entry refuses");
    let UnitIntakeCause::Refused(refusals) = refusal.cause else {
        panic!("{refusal:?}: expected a Refused cause");
    };
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_eq!(refusals[0].code.as_str(), "missing_declaration");
    assert_eq!(refusals[0].cause.as_str(), "missing-name");
    let fsl_semantics::model::refusal::ModelRefusalCause::FrameEntryMissing {
        node,
        entry,
        artifact,
        span,
        ..
    } = &refusals[0].cause
    else {
        panic!("{:?}: expected FrameEntryMissing", refusals[0].cause);
    };
    assert_eq!(node, &config_version_identity("attemptUpdate"));
    assert_eq!(entry, &missing);
    assert!(
        artifact.is_some(),
        "the operation's source artifact identity is retained"
    );
    let coordinates = span.expect("the original operation coordinates are retained");
    assert_eq!(coordinates.start.line.get(), 1);
    assert_eq!(coordinates.start.column.get(), 1);
    assert_eq!(coordinates.end, coordinates.start);
}

/// FR-103-AC-2 (TC-458 step 2, part 2): `modifies` naming an object type
/// (not a field) refuses `invalid_model_binding`/`malformed-declaration` at
/// that entry.
#[trace("TC-458", "FR-103-AC-2")]
#[test]
fn a_modifies_entry_naming_an_object_type_refuses_malformed_declaration() {
    let config_version = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion");
    let document = config_version_document(
        attempt_update(
            json!([]),
            json!({
                "modifies": [config_version.clone()],
                "creates": [],
                "deletes": [],
            }),
        ),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let refusal = admit(&document).expect_err("modifies naming an object type refuses");
    let UnitIntakeCause::Refused(refusals) = refusal.cause else {
        panic!("{refusal:?}: expected a Refused cause");
    };
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_eq!(refusals[0].code.as_str(), "invalid_model_binding");
    assert_eq!(refusals[0].cause.as_str(), "malformed-declaration");
    let fsl_semantics::model::refusal::ModelRefusalCause::FrameEntryMalformed {
        node, entry, ..
    } = &refusals[0].cause
    else {
        panic!("{:?}: expected FrameEntryMalformed", refusals[0].cause);
    };
    assert_eq!(node, &config_version_identity("attemptUpdate"));
    assert_eq!(entry, &config_version);
}

/// FR-103-AC-2 (TC-458 step 2, part 3): `creates` naming a field refuses
/// `invalid_model_binding`/`malformed-declaration` at that entry.
#[trace("TC-458", "FR-103-AC-2")]
#[test]
fn a_creates_entry_naming_a_field_refuses_malformed_declaration() {
    let version_number = config_version_identity("versionNumber");
    let document = config_version_document(
        attempt_update(
            json!([]),
            json!({
                "modifies": [],
                "creates": [version_number.clone()],
                "deletes": [],
            }),
        ),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let refusal = admit(&document).expect_err("creates naming a field refuses");
    let UnitIntakeCause::Refused(refusals) = refusal.cause else {
        panic!("{refusal:?}: expected a Refused cause");
    };
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_eq!(refusals[0].code.as_str(), "invalid_model_binding");
    assert_eq!(refusals[0].cause.as_str(), "malformed-declaration");
    let fsl_semantics::model::refusal::ModelRefusalCause::FrameEntryMalformed {
        node, entry, ..
    } = &refusals[0].cause
    else {
        panic!("{:?}: expected FrameEntryMalformed", refusals[0].cause);
    };
    assert_eq!(node, &config_version_identity("attemptUpdate"));
    assert_eq!(entry, &version_number);
}

/// FR-103-AC-2 (TC-458 step 2, part 4): with a relationship `Supersedes`
/// declared, `modifies [Supersedes]` admits and the operation's effect
/// modifies `Supersedes`.
#[trace("TC-458", "FR-103-AC-2")]
#[test]
fn a_modifies_entry_naming_a_relationship_admits_as_a_grant() {
    let supersedes = supersedes_identity();
    let document = config_version_document(
        attempt_update(
            json!([]),
            json!({
                "modifies": [supersedes.clone()],
                "creates": [],
                "deletes": [],
            }),
        ),
        Vec::new(),
        Vec::new(),
        json!([supersedes_relationship()]),
    );
    let declarations =
        admit_and_assemble(&document).expect("modifies naming a relationship admits and assembles");
    let (unit, packages) = config_unit(&document);
    let built = parse_and_build(&unit);
    let views = crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the package admits");
    let owner = DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: format!("ix://{PACKAGE_IDENTITY}/ConfigVersion"),
    };
    let owner_id = views[0].view.type_identities()[&owner].clone();
    let operation = declarations
        .operations
        .declared_by(owner_id)
        .iter()
        .find(|operation| operation.name() == "attemptUpdate")
        .expect("attemptUpdate is declared on ConfigVersion");
    assert_eq!(
        operation.effect().modifies,
        vec![DeclarationKey {
            package: PACKAGE_IDENTITY.to_owned(),
            node: supersedes,
        }]
    );
    assert!(operation.effect().creates.is_empty() && operation.effect().deletes.is_empty());
}

/// FR-103-AC-2 (TC-458 step 2, part 5a): `creates` naming the relationship
/// refuses `invalid_model_binding`/`malformed-declaration` at that entry.
#[trace("TC-458", "FR-103-AC-2")]
#[test]
fn a_creates_entry_naming_a_relationship_refuses_malformed_declaration() {
    let supersedes = supersedes_identity();
    let document = config_version_document(
        attempt_update(
            json!([]),
            json!({
                "modifies": [],
                "creates": [supersedes.clone()],
                "deletes": [],
            }),
        ),
        Vec::new(),
        Vec::new(),
        json!([supersedes_relationship()]),
    );
    let refusal = admit(&document).expect_err("creates naming a relationship refuses");
    let UnitIntakeCause::Refused(refusals) = refusal.cause else {
        panic!("{refusal:?}: expected a Refused cause");
    };
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_eq!(refusals[0].code.as_str(), "invalid_model_binding");
    assert_eq!(refusals[0].cause.as_str(), "malformed-declaration");
    let fsl_semantics::model::refusal::ModelRefusalCause::FrameEntryMalformed {
        node, entry, ..
    } = &refusals[0].cause
    else {
        panic!("{:?}: expected FrameEntryMalformed", refusals[0].cause);
    };
    assert_eq!(node, &config_version_identity("attemptUpdate"));
    assert_eq!(entry, &supersedes);
}

/// FR-103-AC-2 (TC-458 step 2, part 5): with both `modifies` naming a
/// missing declaration and `creates` naming a field, only the `modifies`
/// refusal is reported (document order: `modifies`, then `creates`, then
/// `deletes`; `resolve_pending_frames` checks each member in that order and
/// stops at the first that fails).
#[trace("TC-458", "FR-103-AC-2")]
#[test]
fn only_the_modifies_refusal_is_reported_when_both_members_are_invalid() {
    let missing = config_version_identity("missing");
    let version_number = config_version_identity("versionNumber");
    let document = config_version_document(
        attempt_update(
            json!([]),
            json!({
                "modifies": [missing.clone()],
                "creates": [version_number],
                "deletes": [],
            }),
        ),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let refusal = admit(&document).expect_err("modifies still refuses first");
    let UnitIntakeCause::Refused(refusals) = refusal.cause else {
        panic!("{refusal:?}: expected a Refused cause");
    };
    assert_eq!(refusals.len(), 1, "{refusals:?}: only one refusal reported");
    assert_eq!(refusals[0].code.as_str(), "missing_declaration");
    assert_eq!(refusals[0].cause.as_str(), "missing-name");
    let fsl_semantics::model::refusal::ModelRefusalCause::FrameEntryMissing { entry, .. } =
        &refusals[0].cause
    else {
        panic!("{:?}: expected FrameEntryMissing", refusals[0].cause);
    };
    assert_eq!(
        entry, &missing,
        "the reported entry is modifies', not creates'"
    );
}

/// FR-103-AC-3, FR-056-AC-43 (TC-458 step 3, part 1; TC-897 step 5): a
/// parameter typed `Decimal` is admitted once its wire policy is supplied and
/// has no checked type. The outer adapter owns producer-policy rejection.
#[trace("TC-458", "FR-103-AC-3", "TC-897")]
#[test]
fn a_decimal_typed_parameter_admits_with_its_policy() {
    let mut note = parameter("note", "ix://filament/native/Decimal");
    let document_with_note = |note| {
        config_version_document(
            attempt_update(
                json!([note]),
                json!({"modifies": [], "creates": [], "deletes": []}),
            ),
            Vec::new(),
            Vec::new(),
            json!([]),
        )
    };
    note["decimal"] = json!({"precision": 5, "scale": 2});
    admit(&document_with_note(note)).expect("a Decimal parameter with its policy is admitted");
}

/// FR-056-AC-11, FR-056-AC-43 (TC-897 steps 3 and 5): a parameter whose
/// `typeRef` is the bare `ix://filament/native/Text` is admitted with no checked
/// type.
#[trace("TC-897", "FR-056-AC-11")]
#[test]
fn a_bare_native_text_parameter_is_admitted() {
    let note = parameter("note", "ix://filament/native/Text");
    let document = config_version_document(
        attempt_update(
            json!([note]),
            json!({"modifies": [], "creates": [], "deletes": []}),
        ),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    admit(&document).expect("a bare native Text parameter is admitted");
}

/// FR-103-AC-3 (TC-458 step 3, part 2): a parameter typed `VersionNumber`
/// admits it typed the bound `Int[0, 1000]`, alongside `attemptUpdate`'s
/// existing no-op frame.
#[trace("TC-458", "FR-103-AC-3")]
#[test]
fn a_version_number_typed_parameter_admits_and_is_typed_bound_integer() {
    // `config_version_document` already declares `VersionNumber`
    // (`version_number_value_type`) for `versionNumber` itself; `delta`
    // reuses that same declaration by identity rather than redeclaring it.
    let version_number = version_number_identity();
    let document = config_version_document(
        attempt_update(
            json!([parameter("delta", &version_number)]),
            json!({"modifies": [], "creates": [], "deletes": []}),
        ),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let declarations = admit_and_assemble(&document).expect("a VersionNumber parameter admits");
    let (unit, packages) = config_unit(&document);
    let built = parse_and_build(&unit);
    let views = crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the package admits");
    let config_version_key = DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: format!("ix://{PACKAGE_IDENTITY}/ConfigVersion"),
    };
    let config_version_id = views[0].view.type_identities()[&config_version_key].clone();
    declarations
        .types
        .object_type(config_version_id.clone())
        .expect("ConfigVersion is declared");
    let operation = declarations
        .operations
        .declared_by(config_version_id)
        .iter()
        .find(|operation| operation.name() == "attemptUpdate")
        .expect("attemptUpdate is declared");
    assert_eq!(
        operation.parameters(),
        &[("delta".to_owned(), version_number_bound())]
    );
}

/// FR-103-AC-4 (TC-458 step 4): a record value type `Address { street:
/// VersionNumber }` and `ConfigVersion.address: Address` assemble beside
/// `attemptUpdate`, which modifies `ConfigVersion/address`; a clause reading
/// `self.address.street` checks; `address` is typed by the record's
/// composite, not a `Reference`; and no `UnsupportedModelMember` names it.
#[trace("TC-458", "FR-103-AC-4")]
#[test]
fn a_record_value_type_beside_an_admitted_operation_assembles() {
    let address = format!("ix://{PACKAGE_IDENTITY}/Address");
    let construct = wire_construct("record_value_type", meaning::RECORD_VALUE_TYPE, json!({}));
    let address_type = wire_type(
        &address,
        "record_value_type",
        json!({
            "supertypes": [],
            "operations": [],
            "fields": [wire_field(
                &format!("{address}/street"),
                "street",
                &version_number_identity(),
                "required",
                1,
            )],
        }),
    );
    let bytes = config_version_document(
        attempt_update(
            json!([]),
            json!({
                "modifies": [config_version_identity("address")],
                "creates": [],
                "deletes": [],
            }),
        ),
        vec![construct],
        vec![address_type],
        json!([]),
    );
    let mut document: Value = serde_json::from_slice(&bytes).expect("the fixture is JSON");
    let config_version = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion");
    let owner = document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["identity"] == config_version.as_str())
        .expect("ConfigVersion is declared");
    owner["fields"].as_array_mut().unwrap().push(wire_field(
        &config_version_identity("address"),
        "address",
        &address,
        "required",
        1,
    ));
    let bytes = serde_json::to_vec(&document).unwrap();

    let body = "invariant AddressStreet using v on Config::ConfigVersion at current { \
                self.address.street >= 0 }\n";
    let declarations =
        admit_and_assemble_with_body(&bytes, body).expect("a record value type assembles");

    let (unit, packages) = config_unit(&bytes);
    let built = parse_and_build(&unit);
    let views = crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the package admits");
    let config_version_id = views[0].view.type_identities()[&DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: config_version.clone(),
    }]
        .clone();
    let declared = declarations
        .types
        .object_type(config_version_id)
        .expect("ConfigVersion is declared");
    let field = declared
        .attributes()
        .iter()
        .find(|field| field.name() == "address")
        .expect("address is an attribute");
    assert!(
        matches!(field.value_type(), ValueType::Composite(_)),
        "address is typed by the record value type, not a Reference: {:?}",
        field.value_type()
    );
    assert!(
        declarations
            .types
            .composites()
            .any(|composite| composite.name() == "Config::Address"),
        "the record value type Address is declared"
    );
    declarations
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the clause reading self.address.street checks");
}

/// FR-103-AC-5 (TC-458 step 5): admission is deterministic. Admitting the
/// `ConfigVersion` package twice, and admitting it with its operation and
/// population records moved to the end of the document, gives equal
/// effective ids for `ConfigVersion` and equal resolved effect key lists.
#[trace("TC-458", "FR-103-AC-5")]
#[test]
fn admission_is_deterministic_regardless_of_document_order() {
    // A genuinely reordered document (SR-722 FND-002): a second object type
    // (`AuditLog`) the operation's own frame names, placed after
    // `ConfigVersion` in one document and before it in the other, so the
    // frame resolves a cross-type forward reference in one ordering and a
    // backward one in the other -- proving `resolve_pending_frames`'
    // two-phase design (queue while reading, resolve once every node of the
    // document is read) rather than a no-op comparison of a document with
    // itself.
    let audit_log = format!("ix://{PACKAGE_IDENTITY}/AuditLog");
    let audit_note = format!("{audit_log}/note");
    let audit_type = wire_type(
        &audit_log,
        "object_type",
        json!({
            "supertypes": [],
            "fields": [wire_field(
                &audit_note,
                "note",
                "ix://filament/native/Integer",
                "required",
                1,
            )],
            "operations": [],
            "relationships": [],
        }),
    );
    let frame = json!({
        "modifies": [audit_note],
        "creates": [],
        "deletes": [],
    });
    let config_version = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion");
    let (version_number_construct, version_number_type, version_number) =
        version_number_value_type();
    let config_version_type = wire_type(
        &config_version,
        "object_type",
        json!({
            "supertypes": [],
            "fields": [
                wire_field(
                    &config_version_identity("versionNumber"),
                    "versionNumber",
                    &version_number,
                    "required",
                    1,
                ),
                wire_field(
                    &config_version_identity("parent"),
                    "parent",
                    &config_version,
                    "optional",
                    1,
                ),
            ],
            "operations": [attempt_update(json!([]), frame)],
            "relationships": [],
        }),
    );
    let constructs = json!([
        wire_construct("object_type", meaning::OBJECT_TYPE, json!({})),
        wire_construct("population", meaning::POPULATION, json!({})),
        version_number_construct,
    ]);
    let population_identity = format!("ix://{PACKAGE_IDENTITY}/config_history");
    let population = json!({
        "identity": population_identity.clone(),
        "displayName": population_identity.clone(),
        "kind": {"module": PACKAGE_IDENTITY, "name": "population"},
        "members": [config_version.clone()],
        "extent": "closed",
        "origin": {
            "generated": {
                "generatorIdentity": population_identity.clone(),
                "generatorVersion": "1.0.0",
                "inputIdentities": [population_identity],
            }
        },
    });
    let forward = wire_envelope(
        constructs.clone(),
        json!([
            version_number_type.clone(),
            config_version_type.clone(),
            audit_type.clone()
        ]),
        json!([population.clone()]),
    )
    .to_string()
    .into_bytes();
    let backward = wire_envelope(
        constructs,
        json!([audit_type, config_version_type, version_number_type]),
        json!([population]),
    )
    .to_string()
    .into_bytes();
    assert_ne!(
        forward, backward,
        "the two documents are genuinely reordered"
    );

    type Assembled = (ObjectTypeDeclaration, Vec<OperationDeclaration>);
    let assembled_of = |document: &[u8]| -> (Assembled, Assembled) {
        let declarations = admit_and_assemble(document).expect("the fixture admits and assembles");
        let (unit, packages) = config_unit(document);
        let built = parse_and_build(&unit);
        let views = crate::kernel::admit_unit(
            &built.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
        )
        .expect("the package admits");
        let identities = views[0].view.type_identities();
        let config_version_id = identities[&DeclarationKey {
            package: PACKAGE_IDENTITY.to_owned(),
            node: config_version.clone(),
        }]
            .clone();
        let audit_log_id = identities[&DeclarationKey {
            package: PACKAGE_IDENTITY.to_owned(),
            node: audit_log.clone(),
        }]
            .clone();
        let declared = |id: filament_exact::EffectiveId| {
            (
                declarations
                    .types
                    .object_type(id.clone())
                    .expect("the object type is declared")
                    .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage())
                    .expect("copied"),
                declarations
                    .operations
                    .declared_by(id)
                    .iter()
                    .map(crate::operation_copy)
                    .collect::<Vec<_>>(),
            )
        };
        (declared(config_version_id), declared(audit_log_id))
    };

    let (config_version_a, audit_log_a) = assembled_of(&forward);
    let (config_version_b, audit_log_b) = assembled_of(&backward);
    assert_eq!(
        config_version_a, config_version_b,
        "ConfigVersion's assembled declaration (fields, operations, effect) agrees regardless \
         of document order"
    );
    assert_eq!(
        audit_log_a, audit_log_b,
        "AuditLog's assembled declaration agrees regardless of document order"
    );

    let effect = |(_, operations): &Assembled| {
        operations
            .iter()
            .find(|operation| operation.name() == "attemptUpdate")
            .expect("attemptUpdate is declared")
            .effect()
            .clone()
    };
    let resolved = effect(&config_version_a);
    assert_eq!(resolved.modifies, vec![frame_key_of(&audit_log, "note")]);
    assert_eq!(resolved.creates, Vec::new());
    assert_eq!(resolved.deletes, Vec::new());
}

/// SR-766 FND-001: `PackageDeclarations::alias_names`'s model-alias half
/// (assembled from `selections.models` -- the `.chain(selections.models
/// ...)` line -- not just `selections.profiles`), which the requirement's binder
/// no-shadowing rule reads to refuse a binder naming a model
/// alias the same way it refuses one naming a profile alias. Every other
/// shadowing test in `fsl-semantics::check::protocol_clause` only ever
/// exercises the profile-alias half (a fixture's own `v`), since that
/// module's own `assemble` test helper admits no real domain package;
/// deleting the model-alias half of `alias_names`'s assembly would leave
/// every one of those green while this one goes red.
#[test]
fn a_models_own_alias_is_recorded_in_the_packages_alias_names() {
    let document = config_version_document(
        attempt_update(
            json!([]),
            json!({"modifies": [], "creates": [], "deletes": []}),
        ),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let declarations = admit_and_assemble(&document).expect("the fixture admits and assembles");
    assert_eq!(
        declarations.alias_names.get("Config"),
        Some(&fsl_semantics::check::AliasKind::Model),
        "{:?}",
        declarations.alias_names
    );
}

/// FR-480-AC-11 (QSL-1578): with the package selected as `History` first and
/// as `Config` second, `Config::Sub` names the subtype the first alias
/// declares. Its inherited fields and inherited operation resolve through the
/// second alias, including the inherited `parent` reference to the
/// supertype: one generalization over both spellings.
#[trace("FR-480-AC-11")]
#[test]
fn inherited_members_resolve_through_a_second_alias() {
    let body = "invariant SubVersion using v on Config::Sub at current { \
                self.versionNumber >= 0 }\n\
                post SubUpdate using v on Config::Sub::attemptUpdate { \
                self.versionNumber >= 0 }\n\
                invariant SubParent using v on Config::Sub at current { \
                present(self.parent) implies \
                deref(value(self.parent)).versionNumber >= 0 }\n";
    let declarations = admit_and_assemble_with_profiles(
        &tc465_document_with_sub_subtype(),
        &format!("model History = {PACKAGE_IDENTITY:?};\n"),
        body,
    )
    .unwrap_or_else(|refusal| panic!("the unit assembles: {refusal:?}"));
    let mut object_types: Vec<_> = declarations
        .types
        .object_types()
        .map(|declared| declared.name().to_owned())
        .collect();
    object_types.sort();
    assert_eq!(
        object_types,
        ["ClockReference", "History::ConfigVersion", "History::Sub"],
        "domain object types are declared once under the first alias, beside the native clock target"
    );
    let bounds = crate::kernel::bounds();
    let storage = crate::kernel::storage();
    let original_clock = filament_exact::OriginalDeclarationKey::construct(
        "filament/native".to_owned(),
        "Clock".to_owned(),
        &bounds,
        &storage,
    )
    .expect("the native clock's original identity is admitted");
    let native_clock = filament_exact::EffectiveId::construct(
        None,
        original_clock,
        &bounds,
        &storage,
    )
    .expect("the native clock identity is admitted");
    let clock_type = declarations
        .types
        .object_type(native_clock.clone())
        .expect("the synthetic clock target uses its canonical native identity");
    assert_eq!(clock_type.name(), "ClockReference");
    assert_eq!(clock_type.key(), native_clock);
    let checked = declarations
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    assert_eq!(checked.checked().state_clauses().len(), 3);
}
