// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-235 state-machine binder vectors (FR-208).

use super::*;
use ix_trace_rs::trace;

fn lifecycle_state(owner: &str, name: &str) -> Value {
    let node = format!("{owner}/{name}");
    json!({"identity": id(&node), "name": name, "origin": origin(&node)})
}

#[trace("FSpec-FR-154-AC-54")]
#[trace("FR-056-AC-33")]
#[test]
fn filament_clause_language_admission_retains_loci_and_refuses_legacy_and_foreign_guards() {
    use fsl_semantics::model::normalize::normalize;
    let original = json!({"source": {
        "sourceIdentity": "ix://test/orders/language-source", "path": "orders.md",
        "startLine": 7, "startColumn": 3,
    }});
    let valid = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["clauses"][0]["origin"] = original.clone();
        type_named_mut(document, "OrderLifecycle")["clauses"][0]["sourceSpan"] = json!({
            "sourceIdentity": "ix://test/orders/language-source", "path": "orders.md",
            "startLine": 7, "startColumn": 3, "endLine": 7, "endColumn": 20,
        });
    });
    let package = read_k2(&valid).expect("filament guard is admitted");
    let NormalizeOutcome::Completed(view) =
        crate::kernel::normalize(&package, ModelNormalizationLimits::default())
    else {
        panic!("filament guard normalizes");
    };
    assert_eq!(
        view.type_clause_roles()
            .role(&package_key("OrderLifecycle/NotYetPlaced")),
        Some(fsl_semantics::model::type_invariant::ClauseRole::Guard)
    );
    assert_eq!(
        package
            .original(&package_key("OrderLifecycle/NotYetPlaced"))
            .unwrap()
            .origin,
        original
    );
    for language in ["quire", "fsl", "Filament", "QUIRE", "", "unknown"] {
        let mut invalid = valid.clone();
        type_named_mut(&mut invalid, "OrderLifecycle")["clauses"][0]["language"] = json!(language);
        let errors = read_k2(&invalid)
            .expect_err("strict language admission must refuse before normalization");
        let refusal = errors.iter().find(|error| matches!(&error.cause, ModelRefusalCause::IntakeMalformedDeclaration { member, .. } if member.to_string().ends_with(".language"))).expect("typed refusal at the language member");
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        let ModelRefusalCause::IntakeMalformedDeclaration {
            node,
            artifact,
            span,
            member,
        } = &refusal.cause
        else {
            unreachable!()
        };
        assert_eq!(node, &id("OrderLifecycle/NotYetPlaced"));
        assert_eq!(
            artifact.as_deref(),
            Some("ix://test/orders/language-source")
        );
        let coordinates = span.expect("the language refusal retains authored coordinates");
        assert_eq!(coordinates.start.line.get(), 7);
        assert_eq!(coordinates.start.column.get(), 3);
        assert_eq!(coordinates.end, coordinates.start);
        assert_eq!(member.to_string(), "TypeDefinition.clauses[0].language");
    }
    for language in ["ocl", "sysml", "fretish", "acme:tla"] {
        let mut foreign = valid.clone();
        let machine = type_named_mut(&mut foreign, "OrderLifecycle");
        machine["clauses"][0]["language"] = json!(language);
        let package = read_k2(&foreign).expect("foreign language passes schema admission");
        let NormalizeOutcome::Refused(errors) =
            crate::kernel::normalize(&package, ModelNormalizationLimits::default())
        else {
            panic!("foreign transition guard must refuse");
        };
        assert!(errors.iter().any(|error| error.code == Code::InvalidModelBinding && matches!(&error.cause, ModelRefusalCause::IntakeMalformedDeclaration { member, .. } if member.to_string() == "TypeDefinition.transitions[0].guard")));
        type_named_mut(&mut foreign, "OrderLifecycle")["transitions"][0]
            .as_object_mut()
            .unwrap()
            .remove("guard");
        let package = read_k2(&foreign).expect("non-guard foreign clause is retained");
        let NormalizeOutcome::Completed(view) =
            crate::kernel::normalize(&package, ModelNormalizationLimits::default())
        else {
            panic!("non-guard foreign clause must normalize");
        };
        let key = package_key("OrderLifecycle/NotYetPlaced");
        assert_eq!(
            view.type_clause_roles().role(&key),
            Some(fsl_semantics::model::type_invariant::ClauseRole::Unevaluated)
        );
        assert_eq!(
            view.domain_package().original(&key).unwrap().origin,
            original
        );
    }
}

fn lifecycle_transition(
    owner: &str,
    name: &str,
    from: &str,
    to: &str,
    trigger: &str,
    emits: Vec<String>,
) -> Value {
    let node = format!("{owner}/{name}");
    // A state already qualified as `Owner/State` names a state of another type.
    let qualify = |state: &str| {
        if state.contains('/') {
            state.to_owned()
        } else {
            format!("{owner}/{state}")
        }
    };
    let (from, to) = (qualify(from), qualify(to));
    json!({
        "identity": id(&node), "from": id(&from),
        "to": id(&to),
        "trigger": id(&qualify(trigger)),
        "emits": emits, "origin": origin(&node),
    })
}

/// A typed `missing_declaration`/`missing-name` naming the state machine
/// `OrderLifecycle` itself (not a transition node), at reader pointer `path`.
fn assert_missing_name(
    refusal: &ModelRefusal,
    path: &str,
    member_path: &str,
    reference: Option<&str>,
) {
    assert_missing_name_for(refusal, &id("OrderLifecycle"), path, member_path, reference);
}

fn assert_missing_name_for(
    refusal: &ModelRefusal,
    expected_node: &str,
    path: &str,
    member_path: &str,
    reference: Option<&str>,
) {
    assert_eq!(refusal.code, Code::MissingDeclaration);
    assert_eq!(refusal.cause.as_str(), "missing-name");
    let ModelRefusalCause::IntakeMissingDeclaration {
        node,
        reference: absent,
        path: actual,
        member: actual_member,
        ..
    } = &refusal.cause
    else {
        panic!("expected intake missing-name, got {refusal:?}");
    };
    assert_eq!(actual_member, &member(member_path));
    assert_eq!(node, expected_node);
    assert_eq!(actual.as_str(), path);
    if let Some(reference) = reference {
        assert_eq!(absent, &id(reference));
    }
}

/// A typed `conflicting-binding` whose key is the repeated declaration.
fn assert_conflicting_binding(refusal: &ModelRefusal, key: &str, path: &str) {
    assert_eq!(refusal.code, Code::InvalidModelBinding);
    assert_eq!(refusal.cause.as_str(), "conflicting-binding");
    let ModelRefusalCause::ConflictingBinding {
        key: actual,
        member: actual_member,
    } = &refusal.cause
    else {
        panic!("expected conflicting-binding, got {refusal:?}");
    };
    assert_eq!(actual.node, id(key));
    assert_eq!(actual_member.as_ref(), Some(&member(path)));
}

/// M05: resolve transition targets, triggers, guards, and emitted event types
/// at the K2 intake/normalization boundary without accepting invalid forms.
/// The semantic-IR reader refuses a reference that names nothing, ending
/// intake; a reference of the wrong kind is refused at normalization.
#[test]
fn tc235_m05_state_machine_transition_reference_vectors() {
    let cases = [
        (
            "to",
            json!(id("OrderLifecycle/Shipped")),
            "/types/4/transitions/0/to",
            "OrderLifecycle/Shipped",
        ),
        (
            "trigger",
            json!(id("OrderLifecycle/ship")),
            "/types/4/transitions/0/trigger",
            "OrderLifecycle/ship",
        ),
        (
            "guard",
            json!("Unknown"),
            "/types/4/transitions/0/guard",
            "OrderLifecycle/Unknown",
        ),
    ];
    for (member, value, path, reference) in cases {
        let document = mutate_k2(|document| {
            type_named_mut(document, "OrderLifecycle")["transitions"][0][member] = value;
        });
        let refusals = intake_refusals(&document);
        assert_eq!(refusals.len(), 1, "M05 {member}: {refusals:?}");
        let member_path = format!("TypeDefinition.transitions[0].{member}");
        assert_missing_name(&refusals[0], path, &member_path, Some(reference));
    }

    let wrong_emitted_kind = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["transitions"][0]["emits"] =
            json!([id("Order")]);
    });
    let refusals = normalized_refusals(&wrong_emitted_kind, 21);
    assert_eq!(refusals.len(), 1);
    assert_malformed_at(
        &refusals[0],
        &id("OrderLifecycle"),
        "TypeDefinition.transitions[0].emits[0]",
    );

    let unknown_emitted_node = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["transitions"][0]["emits"] =
            json!([id("OrderShipped")]);
    });
    let refusals = intake_refusals(&unknown_emitted_node);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_missing_name(
        &refusals[0],
        "/types/4/transitions/0/emits/0",
        "TypeDefinition.transitions[0].emits[0]",
        Some("OrderShipped"),
    );

    let wrong_guard_language = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["clauses"][0]["language"] = json!("ocl");
    });
    let refusals = normalized_refusals(&wrong_guard_language, 21);
    assert_eq!(refusals.len(), 1);
    assert_malformed_at(
        &refusals[0],
        &id("OrderLifecycle"),
        "TypeDefinition.transitions[0].guard",
    );
}

/// M06: require nonempty operations, states, and transitions; distinguish
/// invariant clauses from transition guards; refuse duplicate local names.
/// Emptying operations or states leaves transitions naming nothing, which the
/// semantic-IR reader refuses; each emptiness refusal of normalization is read
/// from the same machine with its transitions emptied too.
#[test]
fn tc235_m06_state_machine_required_members_and_bindings() {
    let empty_operations = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["operations"] = json!([]);
    });
    let refusals = intake_refusals(&empty_operations);
    assert_eq!(refusals.len(), 3, "{refusals:?}");
    for (position, (refusal, reference)) in refusals
        .iter()
        .zip(["place", "cancel", "cancel"])
        .enumerate()
    {
        assert_missing_name(
            refusal,
            &format!("/types/4/transitions/{position}/trigger"),
            &format!("TypeDefinition.transitions[{position}].trigger"),
            Some(&format!("OrderLifecycle/{reference}")),
        );
    }

    let no_operations_or_transitions = mutate_k2(|document| {
        let machine = type_named_mut(document, "OrderLifecycle");
        machine["operations"] = json!([]);
        machine["transitions"] = json!([]);
    });
    let refusals = normalized_refusals(&no_operations_or_transitions, 19);
    assert_eq!(refusals.len(), 2, "{refusals:?}");
    for (refusal, path) in refusals
        .iter()
        .zip(["TypeDefinition.operations", "TypeDefinition.transitions"])
    {
        assert_malformed_at(refusal, &id("OrderLifecycle"), path);
    }

    let empty_states = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["states"] = json!([]);
    });
    let refusals = intake_refusals(&empty_states);
    let dangling = [
        (0, "from", "Draft"),
        (0, "to", "Placed"),
        (1, "from", "Draft"),
        (1, "to", "Cancelled"),
        (2, "from", "Placed"),
        (2, "to", "Cancelled"),
    ];
    assert_eq!(refusals.len(), dangling.len(), "{refusals:?}");
    for (refusal, (position, member, state)) in refusals.iter().zip(dangling) {
        assert_missing_name(
            refusal,
            &format!("/types/4/transitions/{position}/{member}"),
            &format!("TypeDefinition.transitions[{position}].{member}"),
            Some(&format!("OrderLifecycle/{state}")),
        );
    }

    let no_states_or_transitions = mutate_k2(|document| {
        let machine = type_named_mut(document, "OrderLifecycle");
        machine["states"] = json!([]);
        machine["transitions"] = json!([]);
    });
    let refusals = normalized_refusals(&no_states_or_transitions, 21);
    assert_eq!(refusals.len(), 2, "{refusals:?}");
    for (refusal, path) in refusals
        .iter()
        .zip(["TypeDefinition.states", "TypeDefinition.transitions"])
    {
        assert_malformed_at(refusal, &id("OrderLifecycle"), path);
    }

    let empty_transitions = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["transitions"] = json!([]);
    });
    let refusals = normalized_refusals(&empty_transitions, 21);
    assert_eq!(refusals.len(), 1);
    assert_malformed_at(
        &refusals[0],
        &id("OrderLifecycle"),
        "TypeDefinition.transitions",
    );

    let extra_invariant = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["clauses"]
            .as_array_mut()
            .unwrap()
            .push(clause(
                "OrderLifecycle",
                "Extra",
                "self.placed or not self.placed",
            ));
    });
    let package = read_k2(&extra_invariant).expect("an unreferenced invariant is valid");
    record_charges(&package, 22);
    // M06 run 4: a machine's invariants are its owned `quire` clauses that no
    // transition names as a guard (FR-208). `Extra` is one; `NotYetPlaced` is
    // the guard of `[0]` and so is no invariant. (The FR-094 clause kind is
    // chosen in check/lowering, outside this model-layer check.)
    let machine = package
        .records
        .iter()
        .find_map(|record| match record {
            DomainPackageRecord::StateMachine(machine)
                if machine.key.node == id("OrderLifecycle") =>
            {
                Some(machine)
            }
            _ => None,
        })
        .expect("OrderLifecycle retains its state machine");
    assert_eq!(
        machine.transitions[0].guard.as_deref(),
        Some("NotYetPlaced")
    );
    let guards: Vec<_> = machine
        .transitions
        .iter()
        .filter_map(|transition| transition.guard.as_deref())
        .map(|guard| id(&format!("OrderLifecycle/{guard}")))
        .collect();
    let invariants: Vec<_> = package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::Clause(clause)
                if clause.owner == machine.key
                    && clause.language == "filament"
                    && !guards.contains(&clause.key.node) =>
            {
                Some(clause.key.node.clone())
            }
            _ => None,
        })
        .collect();
    assert_eq!(invariants, [id("OrderLifecycle/Extra")]);

    let duplicate_state = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["states"]
            .as_array_mut()
            .unwrap()
            .push(lifecycle_state("OrderLifecycle", "Draft"));
    });
    let refusals = intake_refusals(&duplicate_state);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_conflicting_binding(
        &refusals[0],
        "OrderLifecycle/Draft",
        "TypeDefinition.states[3]",
    );

    let duplicate_transition = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["transitions"]
            .as_array_mut()
            .unwrap()
            .push(lifecycle_transition(
                "OrderLifecycle",
                "transition3",
                "Draft",
                "Cancelled",
                "cancel",
                vec![],
            ));
    });
    let refusals = normalized_refusals(&duplicate_transition, 21);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_conflicting_binding(
        &refusals[0],
        "OrderLifecycle/transition3",
        "TypeDefinition.transitions[3]",
    );

    let operation_postcondition = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["operations"][0]["post"] =
            json!(["NotYetPlaced"]);
    });
    let package = read_k2(&operation_postcondition).expect("operation postcondition is valid");
    // "no added declaration": the same 21 charges as K2 itself.
    record_charges(&package, 21);
}

/// M06 run 7 (FR-103-AC-7): `self.placed` is kept and bound as the
/// postcondition of `place`, with its source identity.
#[trace("FR-103-AC-7", "FR-103-AC-13", "TC-993", "FSpec-FR-154-AC-54")]
#[test]
fn tc235_m06_run7_postcondition_is_bound_to_place() {
    let document = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["clauses"] = json!([
            clause("OrderLifecycle", "NotYetPlaced", "not self.placed"),
            {
            "identity": id("OrderLifecycle/PlacedPostcondition"),
            "language": "filament",
            "clauseId": "PlacedPostcondition",
            "text": "self.placed",
            "sourceSpan": {
                "sourceIdentity": "ix://test/orders/source",
                "path": "orders.quire",
                "startLine": 7,
                "startColumn": 3,
                "endLine": 7,
                "endColumn": 20,
            },
            "origin": {"source": {
                "sourceIdentity": "ix://test/orders/source",
                "path": "orders.quire",
                "startLine": 7,
                "startColumn": 3,
            }},
        }]);
        type_named_mut(document, "OrderLifecycle")["operations"][0]["post"] =
            json!(["PlacedPostcondition"]);
    });
    let package = read_k2(&document).expect("operation postcondition is valid");
    let place = package
        .records
        .iter()
        .find_map(|record| match record {
            DomainPackageRecord::OperationMember(operation)
                if operation.key.node == id("OrderLifecycle/place") =>
            {
                Some(operation)
            }
            _ => None,
        })
        .expect("K2 declares OrderLifecycle/place");
    assert!(place.requires.is_empty());
    assert_eq!(place.ensures.len(), 1);
    let ensures = &place.ensures[0];
    assert_eq!(ensures.operation, place.key);
    assert_eq!(ensures.position, 0);
    assert_eq!(ensures.language, "filament");
    assert_eq!(ensures.text, "self.placed");
    assert_eq!(ensures.artifact.as_deref(), Some("ix://test/orders/source"));
    let coordinates = ensures
        .span
        .expect("the postcondition retains authored coordinates");
    assert_eq!(coordinates.start.line.get(), 7);
    assert_eq!(coordinates.start.column.get(), 3);
    assert_eq!(coordinates.end, coordinates.start);
    record_charges(&package, 22);
}

/// FR-103-AC-13: operation contract ids resolve against the owning type's
/// clause table and keep the declared text in list order.
#[trace("FR-103-AC-13", "TC-993")]
#[test]
fn operation_pre_is_kept_as_requires_in_order() {
    let document = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["clauses"] = json!([
            clause("OrderLifecycle", "NotYetPlaced", "not self.placed"),
            clause("OrderLifecycle", "BeforePlace", "not self.placed"),
            clause("OrderLifecycle", "AfterPlace", "self.placed"),
        ]);
        type_named_mut(document, "OrderLifecycle")["operations"][0]["pre"] =
            json!(["BeforePlace", "AfterPlace"]);
    });
    let package = read_k2(&document).expect("operation precondition ids resolve");
    let place = package
        .records
        .iter()
        .find_map(|record| match record {
            DomainPackageRecord::OperationMember(operation)
                if operation.key.node == id("OrderLifecycle/place") =>
            {
                Some(operation)
            }
            _ => None,
        })
        .expect("K2 declares OrderLifecycle/place");
    let kept: Vec<_> = place
        .requires
        .iter()
        .map(|clause| {
            (
                clause.position,
                clause.language.as_str(),
                clause.text.as_str(),
            )
        })
        .collect();
    assert_eq!(
        kept,
        [
            (0, "filament", "not self.placed"),
            (1, "filament", "self.placed")
        ]
    );
    assert!(place.ensures.is_empty());
}

/// FR-103-AC-13: an unresolved operation clause id refuses at its exact list
/// entry rather than guessing from another type or inventing clause text.
#[trace("FR-103-AC-13", "TC-993")]
#[test]
fn operation_clause_id_missing_from_owner_refuses_at_entry() {
    for member in ["pre", "post"] {
        let document = mutate_k2(|document| {
            type_named_mut(document, "Fulfilment")["clauses"] =
                json!([clause("Fulfilment", "MissingClause", "true")]);
            type_named_mut(document, "OrderLifecycle")["operations"][0][member] =
                json!(["MissingClause"]);
        });
        let refusals = intake_refusals(&document);
        assert_eq!(refusals.len(), 1, "{member}: {refusals:?}");
        let member_path = format!("Operation.{member}[0]");
        let type_position = document["types"]
            .as_array()
            .unwrap()
            .iter()
            .position(|declaration| declaration["identity"] == id("OrderLifecycle"))
            .unwrap();
        let pointer = format!("/types/{type_position}/operations/0/{member}/0");
        assert_missing_name_for(
            &refusals[0],
            &id("OrderLifecycle"),
            &pointer,
            &member_path,
            Some("OrderLifecycle/MissingClause"),
        );
    }
}

/// An ancestor's clause id is not a declaration of the operation's owner.
#[trace("FR-103-AC-13", "TC-993")]
#[test]
fn operation_clause_id_declared_only_on_ancestor_refuses_at_entry() {
    let mut document = k2();
    let mut child = express_lifecycle("OrderLifecycle", &["Expedited"], "OrderLifecycle/Placed");
    child["operations"][0]["pre"] = json!(["NotYetPlaced"]);
    let position = document["types"].as_array().unwrap().len();
    document["types"].as_array_mut().unwrap().push(child);

    let refusals = intake_refusals(&document);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_missing_name_for(
        &refusals[0],
        &id("ExpressLifecycle"),
        &format!("/types/{position}/operations/0/pre/0"),
        "Operation.pre[0]",
        Some("ExpressLifecycle/NotYetPlaced"),
    );
}

/// FR-103-AC-13: the retained language comes from the declaration matched by
/// clause id.
#[trace("FR-103-AC-13", "TC-993")]
#[test]
fn operation_clause_language_is_copied_from_declared_clause() {
    let document = mutate_k2(|document| {
        let declared = clause("OrderLifecycle", "External", "ocl expression");
        type_named_mut(document, "OrderLifecycle")["clauses"] = json!([{
            "identity": id("OrderLifecycle/NotYetPlaced"),
            "language": "filament",
            "clauseId": "NotYetPlaced",
            "text": "not self.placed",
            "origin": origin("OrderLifecycle/NotYetPlaced"),
        }, {
            "identity": declared["identity"],
            "language": "ocl",
            "clauseId": "External",
            "text": "ocl expression",
            "origin": declared["origin"],
        }]);
        type_named_mut(document, "OrderLifecycle")["operations"][0]["pre"] = json!(["External"]);
    });
    let package = read_k2(&document).expect("the clause reference resolves");
    let place = package
        .records
        .iter()
        .find_map(|record| match record {
            DomainPackageRecord::OperationMember(operation)
                if operation.key.node == id("OrderLifecycle/place") =>
            {
                Some(operation)
            }
            _ => None,
        })
        .expect("K2 declares OrderLifecycle/place");
    assert_eq!(place.requires.len(), 1);
    assert_eq!(place.requires[0].language, "ocl");
    assert_eq!(place.requires[0].text, "ocl expression");
}

/// M11: only object/event/record/state-machine/process meanings admit
/// same-meaning supertypes; unsupported meanings must not be malformed refs.
#[test]
fn tc235_m11_state_machine_supertype_meaning_rules() {
    let with_object_supertype = |node: &str| {
        mutate_k2(|document| {
            type_named_mut(document, node)["supertypes"] = json!([id("Order")]);
        })
    };
    for node in ["Money", "OrderPlaced", "OrderLifecycle"] {
        let refusals = intake_refusals(&with_object_supertype(node));
        assert_eq!(refusals.len(), 1, "{node}: {refusals:?}");
        assert_malformed_at(&refusals[0], &id(node), "TypeDefinition.supertypes[0]");
    }
    // Intake leaves a process's supertype meaning to normalization.
    let refusals = normalized_refusals(&with_object_supertype("Fulfilment"), 21);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_malformed_at(
        &refusals[0],
        &id("Fulfilment"),
        "TypeDefinition.supertypes[0]",
    );
    for node in ["OrderStore", "OrderManagement"] {
        let refusals = intake_refusals(&with_object_supertype(node));
        assert_eq!(refusals.len(), 1, "{node}: {refusals:?}");
        assert_unsupported_at(&refusals[0], &id(node), "TypeDefinition.supertypes");
    }
}

/// A value-type constraint named `supertypes` is a typed declaration refusal,
/// not a reader-stopping supertype member; intake still reports unrelated
/// declaration refusals alongside it (FR-056-AC-5).
#[trace("FR-056-AC-5")]
#[test]
fn value_type_supertypes_constraint_keeps_other_intake_refusals() {
    let document = mutate_k2(|document| {
        for (type_name, constraint_identity, keyword, operand) in [
            (
                "SupertypeNumber",
                "SupertypeNumber/constraint/supertypes",
                "supertypes",
                "1",
            ),
            (
                "OtherNumber",
                "OtherNumber/constraint/unsupported",
                "unsupportedBound",
                "2",
            ),
        ] {
            document["types"].as_array_mut().unwrap().push(declaration(
                type_name,
                "value",
                json!({
                    "scalar": "integer",
                    "constraints": [{
                        "identity": id(constraint_identity),
                        "keyword": keyword,
                        "operands": {"value": operand},
                        "appliesTo": "ix://filament/native/Integer",
                        "diagnosticCode": format!("constraint.{keyword}"),
                        "origin": origin(constraint_identity),
                    }],
                }),
            ));
        }
    });

    let refusals = normalized_refusals(&document, 23);
    assert_eq!(refusals.len(), 2, "{refusals:?}");
    assert!(
        refusals
            .iter()
            .all(|refusal| refusal.code == fsl_foundation::Code::UnsupportedConstruct),
        "expected two unsupported-construct refusals, got {refusals:?}"
    );
    assert_unsupported_at(
        &refusals[0],
        &id("OtherNumber/constraint/unsupported"),
        "TypeDefinition.constraints[0]",
    );
    assert_unsupported_at(
        &refusals[1],
        &id("SupertypeNumber/constraint/supertypes"),
        "TypeDefinition.constraints[0]",
    );
}

/// M12: the explicit construct meaning is authoritative over a lifecycle or
/// saga kind name and shape.
#[test]
fn tc235_m12_state_machine_meaning_is_explicit() {
    for (kind, node) in [("lifecycle", "OrderLifecycle"), ("saga", "Fulfilment")] {
        let document = mutate_k2(|document| {
            let construct = document["constructs"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|entry| entry["kind"]["name"] == kind)
                .expect("K2 construct exists");
            construct["construct"]["meaning"] = json!(if kind == "lifecycle" {
                "filament.meaning.state-machine"
            } else {
                "filament.meaning.process"
            });
        });
        let refusals = normalized_refusals(&document, 21);
        assert_eq!(refusals.len(), 1, "{node}: {refusals:?}");
        assert_malformed_at(&refusals[0], &id(node), "constructs[].meaning");
    }
}

/// The summary of one effective state or transition: its declaring machine's
/// node, its key's node and its position.
type Entry = (String, String, usize);

fn entry(declaring: &DeclarationKey, key: &DeclarationKey, position: usize) -> Entry {
    (declaring.node.clone(), key.node.clone(), position)
}

fn expected_entries(entries: &[(&str, &str, usize)]) -> Vec<Entry> {
    entries
        .iter()
        .map(|(declaring, key, position)| (id(declaring), id(key), *position))
        .collect()
}

/// M19 runs 1 and 7 (FR-081-AC-17, AC-19, AC-21), asserted through the view:
/// `ExpressLifecycle`'s effective states and transitions are its own then
/// `OrderLifecycle`'s, ordered by declaring machine key bytes then position,
/// with `NotYetPlaced` guarding the inherited `[0]` and, when `own_guard`, its
/// own `[0]`.
fn assert_express_effective_machine(view: &EffectiveView, own_guard: bool) {
    let express = view
        .state_machine(&package_key("ExpressLifecycle"))
        .expect("ExpressLifecycle is a state machine of the package");
    assert_eq!(
        express
            .states
            .iter()
            .map(|state| entry(state.declaring, state.key, state.position))
            .collect::<Vec<_>>(),
        expected_entries(&[
            ("ExpressLifecycle", "ExpressLifecycle/Expedited", 0),
            ("OrderLifecycle", "OrderLifecycle/Draft", 0),
            ("OrderLifecycle", "OrderLifecycle/Placed", 1),
            ("OrderLifecycle", "OrderLifecycle/Cancelled", 2),
        ]),
    );
    assert_eq!(
        express
            .states
            .iter()
            .map(|state| state.name)
            .collect::<Vec<_>>(),
        ["Expedited", "Draft", "Placed", "Cancelled"]
    );
    assert_eq!(
        express
            .transitions
            .iter()
            .map(|transition| entry(transition.declaring, transition.key, transition.position))
            .collect::<Vec<_>>(),
        expected_entries(&[
            ("ExpressLifecycle", "ExpressLifecycle/transition0", 0),
            ("OrderLifecycle", "OrderLifecycle/transition0", 0),
            ("OrderLifecycle", "OrderLifecycle/transition1", 1),
            ("OrderLifecycle", "OrderLifecycle/transition2", 2),
        ]),
    );
    let own = &express.transitions[0];
    assert_eq!(own.from.node, id("OrderLifecycle/Placed"));
    assert_eq!(own.to.node, id("ExpressLifecycle/Expedited"));
    assert_eq!(own.trigger.node, id("ExpressLifecycle/expedite"));
    assert_eq!(own.guard, own_guard.then_some("NotYetPlaced"));
    assert!(own.emits.is_empty());
    let inherited = &express.transitions[1];
    assert_eq!(inherited.from.node, id("OrderLifecycle/Draft"));
    assert_eq!(inherited.to.node, id("OrderLifecycle/Placed"));
    assert_eq!(inherited.trigger.node, id("OrderLifecycle/place"));
    assert_eq!(inherited.guard, Some("NotYetPlaced"));
    assert_eq!(
        inherited
            .emits
            .iter()
            .map(|key| &key.node)
            .collect::<Vec<_>>(),
        [&id("OrderPlaced")]
    );
    assert!(view.conforms(
        &package_key("ExpressLifecycle"),
        &package_key("OrderLifecycle")
    ));
}

pub(super) fn assert_derivation_conflict(
    refusal: &ModelRefusal,
    type_: &str,
    member: &str,
    redefiner: &str,
) {
    assert_eq!(refusal.code, Code::InvalidModelBinding);
    let ModelRefusalCause::DerivationConflict {
        type_: actual_type,
        member: actual_member,
        redefiners,
        ..
    } = &refusal.cause
    else {
        panic!(
            "expected a typed derivation conflict, got {:?}",
            refusal.cause
        );
    };
    assert_eq!(actual_type.node, id(type_), "{refusal:?}");
    assert_eq!(actual_member.node, id(member), "{refusal:?}");
    assert_eq!(
        redefiners.iter().map(|key| &key.node).collect::<Vec<_>>(),
        [&id(redefiner)],
        "{refusal:?}"
    );
}

/// `ExpressLifecycle`, a subtype whose one transition runs from `from` to its
/// own `Expedited`, as the TC-235 M19 row declares it.
fn express_lifecycle(supertype: &str, states: &[&str], from: &str) -> Value {
    let own_states: Vec<Value> = states
        .iter()
        .map(|name| lifecycle_state("ExpressLifecycle", name))
        .collect();
    declaration(
        "ExpressLifecycle",
        "lifecycle",
        json!({
            "supertypes": [id(supertype)],
            "operations": [operation("ExpressLifecycle", "expedite")],
            "states": own_states,
            "transitions": [lifecycle_transition(
                "ExpressLifecycle", "transition0", from, "Expedited", "expedite", vec![],
            )],
        }),
    )
}

/// M19: inherited states/transitions form the subtype's effective machine;
/// duplicate local names and ancestor transitions to subtype-only states are
/// rejected at their authored declaration paths. Runs 1 and 7 and the run 2
/// and 4 refusals (a refused package has no view) are TC-1049 steps 1, 5 and 6.
#[trace(
    "FSpec-TC-235",
    "TC-1049",
    "FR-081-AC-17",
    "FR-081-AC-19",
    "FR-081-AC-21"
)]
#[test]
fn tc235_m19_state_machine_specialization_vectors() {
    let inherited = "OrderLifecycle/Placed";

    // Run 1.
    let positive = mutate_k2(|document| {
        document["types"]
            .as_array_mut()
            .unwrap()
            .push(express_lifecycle(
                "OrderLifecycle",
                &["Expedited"],
                inherited,
            ));
    });
    let package = read_k2(&positive).expect("same-meaning state-machine subtype is valid");
    let view = record_charges(&package, 23);
    let express = view.type_identities()[&DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("ExpressLifecycle"),
    }]
        .clone();
    let mut effective: Vec<_> = view
        .declarations()
        .iter()
        .filter(|entry| entry.visible() && entry.owner_effective_type() == Some(express.clone()))
        .map(|entry| entry.original().node.clone())
        .collect();
    effective.sort();
    // The declarations carry operations, fields and clauses; states and
    // transitions are read through `state_machine`.
    let mut expected: Vec<_> = [
        // Operations place, cancel, expedite; field placed; the guard clause.
        "OrderLifecycle/place",
        "OrderLifecycle/cancel",
        "ExpressLifecycle/expedite",
        "OrderLifecycle/placed",
        "OrderLifecycle/NotYetPlaced",
    ]
    .into_iter()
    .map(id)
    .collect();
    expected.sort();
    assert_eq!(effective, expected);
    assert_express_effective_machine(&view, false);

    // Run 7: `NotYetPlaced` guards the subtype's transition too.
    let inherited_state_and_guard = mutate_k2(|document| {
        document["types"]
            .as_array_mut()
            .unwrap()
            .push(express_lifecycle(
                "OrderLifecycle",
                &["Expedited"],
                inherited,
            ));
        type_named_mut(document, "ExpressLifecycle")["transitions"][0]["guard"] =
            json!("NotYetPlaced");
    });
    let package = read_k2(&inherited_state_and_guard)
        .expect("a subtype can name an inherited state and inherited transition guard");
    let view = record_charges(&package, 23);
    let child_key = DeclarationKey {
        package: PACKAGE.to_owned(),
        node: id("ExpressLifecycle"),
    };
    assert!(view.type_identities().contains_key(&child_key));
    assert_express_effective_machine(&view, true);

    // Run 2: `Placed` redeclared beside the inherited one.
    let duplicate_state = mutate_k2(|document| {
        document["types"]
            .as_array_mut()
            .unwrap()
            .push(express_lifecycle(
                "OrderLifecycle",
                &["Expedited", "Placed"],
                "Placed",
            ));
    });
    let refusals = normalized_refusals(&duplicate_state, 23);
    assert_eq!(refusals.len(), 1);
    assert_derivation_conflict(
        &refusals[0],
        "ExpressLifecycle",
        "OrderLifecycle/Placed",
        "ExpressLifecycle/Placed",
    );
    assert_derivation_paths(
        &refusals[0],
        &[
            ("ExpressLifecycle", "TypeDefinition.states[1]"),
            ("OrderLifecycle", "TypeDefinition.states[1]"),
        ],
    );

    // Run 3: a transition repeating the inherited `Draft -> Placed` on `place`.
    let duplicate_transition = mutate_k2(|document| {
        let mut declaration = express_lifecycle("OrderLifecycle", &["Expedited"], inherited);
        declaration["transitions"]
            .as_array_mut()
            .unwrap()
            .push(lifecycle_transition(
                "ExpressLifecycle",
                "transition1",
                "OrderLifecycle/Draft",
                "OrderLifecycle/Placed",
                "OrderLifecycle/place",
                vec![],
            ));
        document["types"].as_array_mut().unwrap().push(declaration);
    });
    let refusals = normalized_refusals(&duplicate_transition, 23);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_derivation_conflict(
        &refusals[0],
        "ExpressLifecycle",
        "OrderLifecycle/transition0",
        "ExpressLifecycle/transition1",
    );
    assert_derivation_paths(
        &refusals[0],
        &[
            ("ExpressLifecycle", "TypeDefinition.transitions[1]"),
            ("OrderLifecycle", "TypeDefinition.transitions[0]"),
        ],
    );

    // Run 4: an ancestor transition to a subtype-only state.
    let ancestor_to_subtype_state = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["transitions"]
            .as_array_mut()
            .unwrap()
            .push(lifecycle_transition(
                "OrderLifecycle",
                "transition3",
                "Draft",
                "ExpressLifecycle/Expedited",
                "cancel",
                vec![],
            ));
        document["types"]
            .as_array_mut()
            .unwrap()
            .push(express_lifecycle(
                "OrderLifecycle",
                &["Expedited"],
                inherited,
            ));
    });
    let refusals = normalized_refusals(&ancestor_to_subtype_state, 23);
    assert_eq!(refusals.len(), 1);
    assert_malformed_at(
        &refusals[0],
        &id("OrderLifecycle"),
        "TypeDefinition.transitions[3].to",
    );

    // Run 5: the row's literal input, `supertypes: [Fulfilment]`. The
    // semantic-IR reader's single refusal is at `supertypes[0]`; the `from` it
    // also leaves unresolvable is a phase-3 finding that never runs after an
    // intake refusal.
    let wrong_supertype = mutate_k2(|document| {
        document["types"]
            .as_array_mut()
            .unwrap()
            .push(express_lifecycle("Fulfilment", &["Expedited"], inherited));
    });
    let refusals = intake_refusals(&wrong_supertype);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_malformed_at(
        &refusals[0],
        &id("ExpressLifecycle"),
        "TypeDefinition.supertypes[0]",
    );
}

/// M19 run 6 (FR-208-AC-12): a subtype transition whose guard names an
/// ancestor's invariant that no ancestor transition names would remove that
/// invariant from the subtype.
#[trace("FSpec-TC-235", "FSpec-FR-208-AC-12")]
#[test]
fn tc235_m19_run6_a_subtype_guard_naming_an_ancestor_invariant_is_malformed() {
    let document = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["clauses"]
            .as_array_mut()
            .unwrap()
            .push(clause(
                "OrderLifecycle",
                "Extra",
                "self.placed or not self.placed",
            ));
        document["types"]
            .as_array_mut()
            .unwrap()
            .push(express_lifecycle(
                "OrderLifecycle",
                &["Expedited"],
                "OrderLifecycle/Placed",
            ));
        type_named_mut(document, "ExpressLifecycle")["transitions"][0]["guard"] = json!("Extra");
    });
    let refusals = normalized_refusals(&document, 24);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_malformed_at(
        &refusals[0],
        &id("ExpressLifecycle"),
        "TypeDefinition.transitions[0].guard",
    );
}

/// FR-208: a machine naming a state, operation or clause of a machine that is
/// not its ancestor is malformed in phase 3, not a missing name.
#[trace("FSpec-TC-235")]
#[test]
fn tc235_a_reference_to_a_non_ancestor_machines_member_is_malformed() {
    for member in ["from", "to", "trigger", "guard"] {
        let document = mutate_k2(|document| {
            document["types"].as_array_mut().unwrap().push(declaration(
                "Standalone",
                "lifecycle",
                json!({
                    "operations": [operation("Standalone", "act")],
                    "states": [lifecycle_state("Standalone", "Idle")],
                    "transitions": [lifecycle_transition(
                        "Standalone", "transition0", "Idle", "Idle", "act", vec![],
                    )],
                }),
            ));
            let transition = &mut type_named_mut(document, "Standalone")["transitions"][0];
            match member {
                "from" => transition["from"] = json!(id("OrderLifecycle/Placed")),
                "to" => transition["to"] = json!(id("OrderLifecycle/Placed")),
                "trigger" => transition["trigger"] = json!(id("OrderLifecycle/place")),
                _ => transition["guard"] = json!("NotYetPlaced"),
            }
        });
        let refusals = normalized_refusals(&document, 23);
        assert_eq!(refusals.len(), 1, "{member}: {refusals:?}");
        assert_malformed_at(
            &refusals[0],
            &id("Standalone"),
            &format!("TypeDefinition.transitions[0].{member}"),
        );
    }
}

/// FR-208: a state redeclared against a grandparent's is a derivation
/// conflict with that grandparent, not only with the direct supertype.
#[trace("FSpec-TC-235")]
#[test]
fn tc235_a_grandparent_state_redeclaration_is_a_derivation_conflict() {
    let document = mutate_k2(|document| {
        let types = document["types"].as_array_mut().unwrap();
        types.push(express_lifecycle(
            "OrderLifecycle",
            &["Expedited"],
            "OrderLifecycle/Placed",
        ));
        types.push(declaration(
            "UrgentLifecycle",
            "lifecycle",
            json!({
                "supertypes": [id("ExpressLifecycle")],
                "operations": [operation("UrgentLifecycle", "rush")],
                "states": [lifecycle_state("UrgentLifecycle", "Placed")],
                "transitions": [lifecycle_transition(
                    "UrgentLifecycle", "transition0", "Placed", "Placed", "rush", vec![],
                )],
            }),
        ));
    });
    let refusals = normalized_refusals(&document, 25);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_derivation_conflict(
        &refusals[0],
        "UrgentLifecycle",
        "OrderLifecycle/Placed",
        "UrgentLifecycle/Placed",
    );
}

/// FR-208: a trigger or guard naming an operation or clause that only an
/// object type declares names nothing of any state machine, so it is a
/// missing name, not a phase-3 malformed declaration.
#[trace("FSpec-TC-235")]
#[test]
fn tc235_a_reference_to_an_object_types_member_is_a_missing_name() {
    for (member, reference) in [
        ("trigger", "Order/only_on_order"),
        ("guard", "OrderLifecycle/OnlyOnOrder"),
    ] {
        let document = mutate_k2(|document| {
            let order = type_named_mut(document, "Order");
            for (collection, entry) in [
                ("clauses", clause("Order", "OnlyOnOrder", "true")),
                ("operations", operation("Order", "only_on_order")),
            ] {
                order
                    .as_object_mut()
                    .unwrap()
                    .entry(collection)
                    .or_insert_with(|| json!([]))
                    .as_array_mut()
                    .unwrap()
                    .push(entry);
            }
            let transition = &mut type_named_mut(document, "OrderLifecycle")["transitions"][0];
            match member {
                "trigger" => transition["trigger"] = json!(id("Order/only_on_order")),
                _ => transition["guard"] = json!("OnlyOnOrder"),
            }
        });
        let refusals = intake_refusals(&document);
        assert_eq!(refusals.len(), 1, "{member}: {refusals:?}");
        assert_missing_name(
            &refusals[0],
            &format!("/types/4/transitions/0/{member}"),
            &format!("TypeDefinition.transitions[0].{member}"),
            Some(reference),
        );
    }
}

/// M19 runs 2-3: the derivation conflict carries both sides' member paths as
/// typed values, for a repeated state and for a repeated transition.
#[test]
fn tc235_m19_derivation_conflict_member_paths() {
    let state = mutate_k2(|document| {
        document["types"]
            .as_array_mut()
            .unwrap()
            .push(express_lifecycle(
                "OrderLifecycle",
                &["Expedited", "Placed"],
                "Placed",
            ));
    });
    let refusals = normalized_refusals(&state, 23);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_derivation_paths(
        &refusals[0],
        &[
            ("ExpressLifecycle", "TypeDefinition.states[1]"),
            ("OrderLifecycle", "TypeDefinition.states[1]"),
        ],
    );

    let transition = mutate_k2(|document| {
        let mut declaration =
            express_lifecycle("OrderLifecycle", &["Expedited"], "OrderLifecycle/Placed");
        declaration["transitions"]
            .as_array_mut()
            .unwrap()
            .push(lifecycle_transition(
                "ExpressLifecycle",
                "transition1",
                "OrderLifecycle/Draft",
                "OrderLifecycle/Placed",
                "OrderLifecycle/place",
                vec![],
            ));
        document["types"].as_array_mut().unwrap().push(declaration);
    });
    let refusals = normalized_refusals(&transition, 23);
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_derivation_paths(
        &refusals[0],
        &[
            ("ExpressLifecycle", "TypeDefinition.transitions[1]"),
            ("OrderLifecycle", "TypeDefinition.transitions[0]"),
        ],
    );
}

/// A state machine cycle is a `specialization-cycle`, at each machine on it.
#[trace("TC-1020", "FR-082-AC-15")]
#[test]
fn a_state_machine_cycle_is_a_specialization_cycle() {
    let document = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["supertypes"] = json!([id("ExpressLifecycle")]);
        document["types"]
            .as_array_mut()
            .unwrap()
            .push(express_lifecycle(
                "OrderLifecycle",
                &["Expedited"],
                "OrderLifecycle/Placed",
            ));
    });
    let cycle = ["ExpressLifecycle", "OrderLifecycle"];
    assert_specialization_cycles(
        &document,
        &[("ExpressLifecycle", &cycle), ("OrderLifecycle", &cycle)],
    );
}

/// A clause named like an operation of its owner refuses `conflicting-binding`
/// (FSpec TC-235 / FR-154-AC-12, cited by id). Typed code, cause and member
/// path only.
#[trace("FSpec-TC-235", "FSpec-FR-154-AC-12")]
#[test]
fn tc235_m32_run2_clause_named_like_an_operation_is_conflicting_binding() {
    let document = mutate_k2(|document| {
        type_named_mut(document, "OrderLifecycle")["clauses"]
            .as_array_mut()
            .unwrap()
            .push(clause(
                "OrderLifecycle",
                "cancel",
                "self.placed or not self.placed",
            ));
    });
    let refusals = intake_refusals(&document);
    assert_eq!(refusals.len(), 1, "one refusal: {refusals:?}");
    assert_conflicting_binding(
        &refusals[0],
        "OrderLifecycle/cancel",
        "TypeDefinition.clauses[1]",
    );
}

/// `ExpressLifecycleCopy`: a full machine sharing `ExpressLifecycle`'s display
/// name but not its key, with no supertypes.
fn express_lifecycle_copy() -> Value {
    let mut copy = declaration(
        "ExpressLifecycleCopy",
        "lifecycle",
        json!({
            "operations": [operation("ExpressLifecycleCopy", "expedite")],
            "states": [lifecycle_state("ExpressLifecycleCopy", "Expedited")],
            "transitions": [lifecycle_transition(
                "ExpressLifecycleCopy", "transition0", "Expedited", "Expedited", "expedite", vec![],
            )],
        }),
    );
    copy["displayName"] = json!("ExpressLifecycle");
    copy
}

/// TC-1049 steps 2 to 4: the view answers `state_machine` for machines only,
/// answers `conforms` by key and not by display name, and exposes neither as
/// a declaration or identity change.
#[trace("TC-1049", "FR-081-AC-18", "FR-081-AC-20")]
#[test]
fn tc1049_view_exposes_machine_scope_and_conformance_by_key() {
    let document = mutate_k2(|document| {
        let types = document["types"].as_array_mut().unwrap();
        types.push(express_lifecycle(
            "OrderLifecycle",
            &["Expedited"],
            "OrderLifecycle/Placed",
        ));
        types.push(express_lifecycle_copy());
    });
    let package = read_k2(&document).expect("the copy is an admissible machine");
    let view = record_charges(&package, 25);
    let order = package_key("OrderLifecycle");
    let express = package_key("ExpressLifecycle");
    let copy = package_key("ExpressLifecycleCopy");

    // A second normalization of the package, which no accessor has read: its
    // identities are the baseline for the read view.
    let without_calls = {
        let (outcome, _) = crate::kernel::normalize_with_meter(&package, ModelNormalizationLimits::default());
        let NormalizeOutcome::Completed(fresh) = outcome else {
            panic!("normalization must complete");
        };
        fresh
    };

    let own = view
        .state_machine(&order)
        .expect("OrderLifecycle is a machine");
    assert_eq!(
        own.states
            .iter()
            .map(|state| state.name)
            .collect::<Vec<_>>(),
        ["Draft", "Placed", "Cancelled"]
    );
    assert_eq!(
        own.transitions
            .iter()
            .map(|transition| entry(transition.declaring, transition.key, transition.position))
            .collect::<Vec<_>>(),
        expected_entries(&[
            ("OrderLifecycle", "OrderLifecycle/transition0", 0),
            ("OrderLifecycle", "OrderLifecycle/transition1", 1),
            ("OrderLifecycle", "OrderLifecycle/transition2", 2),
        ]),
    );
    assert_eq!(own.transitions[0].guard, Some("NotYetPlaced"));
    assert_eq!(
        own.transitions[0]
            .emits
            .iter()
            .map(|key| &key.node)
            .collect::<Vec<_>>(),
        [&id("OrderPlaced")]
    );

    // Step 2: an object type and an absent key are no machine.
    assert_eq!(view.state_machine(&package_key("Order")), None);
    assert_eq!(view.state_machine(&package_key("Absent")), None);

    // Step 3.
    assert!(view.conforms(&express, &order));
    assert!(view.conforms(&express, &express));
    assert!(!view.conforms(&order, &express));
    assert!(!view.conforms(&express, &package_key("Fulfilment")));
    assert!(!view.conforms(&copy, &express));
    assert!(!view.conforms(&copy, &order));
    assert!(!view.conforms(&express, &copy));

    // Step 4: the accessors changed nothing a caller can observe.
    assert_eq!(view.declarations(), without_calls.declarations());
    assert_eq!(view.type_identities(), without_calls.type_identities());
    assert!(view.declarations().iter().all(|entry| {
        let node = &entry.original().node;
        !node.contains("/transition") && !node.ends_with("/Draft") && !node.ends_with("/Expedited")
    }));
}
