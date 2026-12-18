// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1286 (FR-496-AC-1 to AC-5): the optional FR-322 `operation_effects`
//! member carries one row per operation of every `object_type`, `process`
//! and `state_machine` node of the selected documents, each row equal to the
//! operation's frame lift, sorted by `(document, declaring, operation)`.
//! Every package goes through the real compile and emission and is admitted
//! by IR's strict reader, whose typed rows the tests read. The packages are
//! the shapes of FSpec's `operation-effect-vectors.json` cases OEC-01 to
//! OEC-07, written here from the case descriptions.

use filament_contract_model::{
    CheckedFieldScope, CheckedFrameModification, CheckedNodeId, CheckedNodeOwner,
    CheckedOperationEffect, CheckedOperationEffectOrigin, CheckedOperationEffectProvenance,
    CheckedPackage as IrCheckedPackage, CheckedScopedDeletion,
};
use filament_semantic_value::checking::CheckMode;

use super::*;

use super::receiver_frames::fixture::{self, base as k2};

type Row = (
    String,
    CheckedNodeId,
    String,
    CheckedOperationEffect,
    CheckedOperationEffectProvenance,
);

/// A package emitted from one model document and the unit naming its
/// operations.
struct Emitted {
    wire: Value,
    admitted: IrCheckedPackage,
    evidence: CheckedPackageEvidence,
}

fn unit(clauses: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = {package:?};\n\
         {clauses}",
        package = fixture::PACKAGE,
    )
}

fn compile(document: &Value, clauses: &str) -> (CheckedPackage, Vec<u8>) {
    let bytes = crate::emit::tests::wire_bytes(document).expect("the fixture serializes");
    let packages = fsl_model_intake::package_input([bytes.as_slice()]).unwrap();
    let graph = assemble_with_models(unit(clauses).as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    (CheckedPackage::link(graph), bytes)
}

fn admit(emission: &Emission, document: &[u8]) -> Emitted {
    let mut evidence = read_evidence(emission);
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .expect("the selected document is retained as evidence");
    let admitted = match filament_contract_model::CheckedPackage::read(
        emission.package().bytes(),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageReadResult::Admitted(admitted) => admitted,
        other => panic!("IR admits the emitted package: {other:?}"),
    };
    Emitted {
        wire: wire(emission),
        admitted: *admitted,
        evidence,
    }
}

fn emit(document: &Value, clauses: &str) -> Emitted {
    let (checked, bytes) = compile(document, clauses);
    let emission = emit_checked(&checked).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    admit(&emission, &bytes)
}

#[test]
#[trace("FR-531-AC-84", "FR-531-AC-68")]
fn emitted_model_aliases_use_the_original_producer_allowance_and_cancel() {
    use fsl_package_base::internal::emission_model_aliases;
    use fsl_semantics::check::SourceUseLocus;

    struct Probe<'a> {
        cancel: &'a filament_exact::Cancel,
        cancel_at_aliases: bool,
    }
    impl EmitProbe for Probe<'_> {
        fn event(&mut self, event: EmitProbeEvent<'_>) {
            if self.cancel_at_aliases
                && matches!(
                    event,
                    EmitProbeEvent::PhaseStarted(S4Phase::RetainedEmissionAssembly)
                )
            {
                self.cancel.cancel(filament_exact::CancelCause::Requested);
            }
        }
    }

    let bytes = crate::emit::tests::wire_bytes(&k2::k2()).unwrap();
    let packages = fsl_model_intake::package_input([bytes.as_slice()]).unwrap();
    let run = |limits, cancel_at_aliases| {
        let cancel = filament_exact::Cancel::new();
        let mut owner = crate::UseEmissionBudget::new(limits, &cancel);
        let declarations = assemble_with_models(unit("").as_bytes(), &packages).unwrap();
        let graph = owner
            .check_source(
                declarations,
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
                false,
            )
            .unwrap_or_else(|refusal| panic!("{refusal:?}"));
        let checked = crate::link_prepared(graph, owner).unwrap();
        let mut owner = crate::UseEmissionBudget::from_shared(Arc::clone(
            crate::test_support::source_use_owner_for_test(&checked).expect("original owner"),
        ));
        let mut probe = Probe {
            cancel: &cancel,
            cancel_at_aliases,
        };
        let result = emit_package_nodes(
            &checked,
            |location| checked.checker_record().region(location),
            |_| None,
            &cancel,
            EmitPackagePlan {
                decodes: &ir_decodes,
                temporal_selections: &[],
                limits,
            },
            false,
            None,
            &mut probe,
            Some(&mut owner),
        );
        (result, owner.consumed())
    };
    let (measured, (work, storage)) = run(EmitLimits::fixture(), false);
    let (measured, _) = measured.expect("the real alias emits");
    let binding = [(String::from("M"), String::from(fixture::PACKAGE))];
    assert_eq!(emission_model_aliases(&measured), &binding);
    let exact = EmitLimits::fixture().with_use_location_limits(work, storage);
    let (at_limit, consumed) = run(exact, false);
    assert_eq!(consumed, (work, storage));
    assert_eq!(emission_model_aliases(&at_limit.unwrap().0), &binding);
    for (bound, want) in [
        (exact.with_use_location_limits(work - 1, storage), work),
        (exact.with_use_location_limits(work, storage - 1), storage),
    ] {
        let (result, _) = run(bound, false);
        let refusal = result.expect_err("one short stops the real alias copy");
        let (native, native_locus) = refusal.native_use_charge().expect("original charge");
        assert!(native.amount > 0);
        assert_eq!(native_locus.form, "identities.model_aliases");
        let EmitRefusal::UseLocationLimit { limit, locus, .. } = refusal else {
            panic!("{refusal:?}");
        };
        assert_eq!(locus, SourceUseLocus::ModelAlias(0));
        assert_eq!(limit.configured_bound(), want - 1);
        assert_eq!(limit.actual(), u128::from(want));
    }
    assert!(matches!(
        run(exact, true).0,
        Err(EmitRefusal::Cancelled {
            cause: filament_exact::CancelCause::Requested
        })
    ));
}

impl Emitted {
    fn verified(&self) -> bool {
        matches!(
            read_v2(
                &jcs(&self.wire),
                library(),
                V2ReadLimits::fixture(),
                &self.evidence,
            ),
            Read::Verified { .. }
        )
    }

    /// The structural id of the model declaration `name`.
    fn declaration(&self, name: &str) -> CheckedNodeId {
        let found: Vec<_> = self
            .admitted
            .resolved_graph()
            .nodes
            .iter()
            .filter(|node| {
                matches!(
                    &node.owner,
                    Some(CheckedNodeOwner::Model { identity, node })
                        if identity.as_ref() == fixture::PACKAGE
                            && node.as_ref() == fixture::id(name)
                )
            })
            .collect();
        let [node] = found[..] else {
            panic!("{name} is one model node of the package: {found:?}");
        };
        node.node_id.clone()
    }

    /// The admitted `operation_effects` rows, `None` when the member is
    /// absent.
    fn rows(&self) -> Option<Vec<Row>> {
        self.admitted.operation_effects().map(|rows| {
            rows.map(|row| {
                (
                    row.document().to_owned(),
                    row.declaring().clone(),
                    row.operation().to_owned(),
                    row.effect().clone(),
                    row.provenance().clone(),
                )
            })
            .collect()
        })
    }
}

fn effect(
    modifies: Vec<CheckedFrameModification>,
    creates: Vec<CheckedNodeId>,
    deletes: Vec<CheckedNodeId>,
    deletes_scoped: Vec<CheckedScopedDeletion>,
) -> CheckedOperationEffect {
    CheckedOperationEffect {
        modifies,
        creates,
        deletes,
        deletes_scoped,
    }
}

fn field(
    declaration: &CheckedNodeId,
    name: &str,
    scope: CheckedFieldScope,
) -> CheckedFrameModification {
    CheckedFrameModification::Field {
        declaration: declaration.clone(),
        name: name.into(),
        scope,
    }
}

fn parameter(name: &str) -> CheckedScopedDeletion {
    CheckedScopedDeletion::Parameter { name: name.into() }
}

fn provenance(owner: &str, operation: &str) -> CheckedOperationEffectProvenance {
    CheckedOperationEffectProvenance {
        origin: CheckedOperationEffectOrigin::ModelDocumentOperationFrame,
        member: fixture::id(&format!("{owner}/{operation}")).into(),
    }
}

/// The relationship identity `Counter` declares and `link` modifies.
fn relationship() -> String {
    fixture::id("relationship/Counter-supersedes-Counter")
}

/// The Counter fixture with the extra operations `link` (modifies the
/// relationship) and `spawn` (creates a `Gauge`), and `Counter` declaring the
/// relationship.
pub(super) fn document(operations: &[&str], reverse: bool) -> Value {
    let overrides = vec![
        (
            "link",
            json!({"modifies": [relationship()], "creates": [], "deletes": []}),
        ),
        (
            "spawn",
            json!({"modifies": [], "creates": [fixture::id("Gauge")], "deletes": []}),
        ),
    ];
    let mut document = fixture::document(operations, &overrides);
    let one = json!({"lower": 1, "upper": 1, "ordered": false, "unique": true});
    let types = document["types"].as_array_mut().unwrap();
    types[0]["relationships"] = json!([{
        "identity": relationship(),
        "sourceEnd": {"type": fixture::id("Counter"), "role": "newer", "multiplicity": one},
        "targetEnd": {"type": fixture::id("Counter"), "multiplicity": one},
        "category": "structural",
        "composite": false,
        "direction": "source-to-target",
        "origin": {"source": {
            "sourceIdentity": fixture::id("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1,
        }},
    }]);
    if reverse {
        types.reverse();
        let operations = types
            .iter_mut()
            .find(|declared| declared["identity"] == fixture::id("Counter"))
            .unwrap()["operations"]
            .as_array_mut()
            .unwrap();
        operations.reverse();
        for operation in operations {
            for member in ["modifies", "modifies_receiver", "deletes_parameters"] {
                if let Some(entries) = operation["frame"]
                    .get_mut(member)
                    .and_then(Value::as_array_mut)
                {
                    entries.reverse();
                }
            }
        }
    }
    document
}

pub(super) const OPERATIONS: [&str; 9] = [
    "bump", "merge", "noop", "own", "all", "drop", "dispose", "link", "spawn",
];

/// The rows `OPERATIONS` of `Counter` must emit, in key order.
fn counter_rows(emitted: &Emitted) -> Vec<Row> {
    let counter = emitted.declaration("Counter");
    let gauge = emitted.declaration("Gauge");
    let relationship = emitted.declaration("relationship/Counter-supersedes-Counter");
    let receiver = CheckedScopedDeletion::Receiver;
    let mut rows = vec![
        (
            "all",
            effect(
                vec![field(&counter, "value", CheckedFieldScope::EveryObject)],
                vec![],
                vec![],
                vec![],
            ),
        ),
        (
            "bump",
            effect(
                vec![
                    field(&counter, "step", CheckedFieldScope::Receiver),
                    field(&counter, "value", CheckedFieldScope::EveryObject),
                ],
                vec![],
                vec![],
                vec![receiver.clone()],
            ),
        ),
        (
            "dispose",
            effect(vec![], vec![], vec![gauge.clone()], vec![receiver.clone()]),
        ),
        (
            "drop",
            effect(vec![], vec![], vec![], vec![receiver.clone()]),
        ),
        (
            "link",
            effect(
                vec![CheckedFrameModification::Relationship {
                    declaration: relationship,
                }],
                vec![],
                vec![],
                vec![],
            ),
        ),
        (
            "merge",
            effect(
                vec![],
                vec![],
                vec![counter.clone()],
                vec![receiver, parameter("a"), parameter("b")],
            ),
        ),
        ("noop", effect(vec![], vec![], vec![], vec![])),
        (
            "own",
            effect(
                vec![field(&counter, "value", CheckedFieldScope::Receiver)],
                vec![],
                vec![],
                vec![],
            ),
        ),
        ("spawn", effect(vec![], vec![gauge], vec![], vec![])),
    ];
    rows.sort_by(|left, right| left.0.cmp(right.0));
    rows.into_iter()
        .map(|(operation, effect)| {
            (
                fixture::PACKAGE.to_owned(),
                counter.clone(),
                operation.to_owned(),
                effect,
                provenance("Counter", operation),
            )
        })
        .collect()
}

/// FR-496-AC-1, AC-2 (OEC-01 to OEC-07): an object type whose operations
/// modify a field under each scope and a relationship, create and delete an
/// object type and delete the receiver and reference parameters emits one row
/// per operation, each equal to its frame lift member by member; an
/// operation with no frame entry has a row of four empty members.
#[trace("FR-496-AC-1", "FR-496-AC-2", "TC-1286")]
#[test]
fn every_operation_emits_one_row_equal_to_its_frame_lift() {
    let document = document(&OPERATIONS, false);
    let clauses = fixture::posts(&OPERATIONS);
    let emitted = emit(&document, &clauses);
    assert!(emitted.verified());
    assert_eq!(emitted.rows(), Some(counter_rows(&emitted)));
}

/// FR-496-AC-3 (OEC-06, OEC-07): permuting the source declaration order, the
/// member order and the frame entry order of one package emits an equal
/// `operation_effects` member, sorted by `(document, declaring, operation)`
/// with every entry in FR-340 order.
#[trace("FR-496-AC-3", "TC-1286")]
#[test]
fn permuting_source_order_emits_an_equal_member() {
    let straight = emit(&document(&OPERATIONS, false), &fixture::posts(&OPERATIONS));
    let mut reversed_names = OPERATIONS;
    reversed_names.reverse();
    let permuted = emit(
        &document(&reversed_names, true),
        &fixture::posts(&reversed_names),
    );
    let rows = straight.rows().expect("the package carries the member");
    assert_eq!(permuted.rows().as_ref(), Some(&rows));
    assert!(
        rows.windows(2)
            .all(|pair| (&pair[0].0, &pair[0].1, &pair[0].2) < (&pair[1].0, &pair[1].1, &pair[1].2)),
        "rows are strictly ascending by (document, declaring, operation)"
    );
}

/// `frame` as the frame of the operation `owner`/`name` of the k2 document.
pub(super) fn frame(document: &mut Value, owner: &str, name: &str, frame: Value) {
    let declared = document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|declared| declared["identity"] == k2::id(owner))
        .unwrap();
    let node = format!("{owner}/{name}");
    if declared["operations"].is_null() {
        declared["operations"] = json!([]);
    }
    let operations = declared["operations"].as_array_mut().unwrap();
    match operations
        .iter_mut()
        .find(|operation| operation["identity"] == k2::id(&node))
    {
        Some(operation) => operation["frame"] = frame,
        None => {
            let mut operation = k2::operation(owner, name);
            operation["frame"] = frame;
            operations.push(operation);
        }
    }
}

/// FR-496-AC-4 (TC-1286 step 2): a state machine, a process and an object
/// type each emit rows for the operations they declare; a subtype that only
/// inherits an operation emits none, and no row is declared by a node of
/// another form (a relationship, a persistence interface or a systems
/// interface declares no FR-013 frame).
#[trace("FR-496-AC-4", "TC-1286")]
#[test]
fn state_machines_processes_and_object_types_emit_rows_and_a_subtype_does_not() {
    let mut document = k2::k2();
    document["types"]
        .as_array_mut()
        .unwrap()
        .push(k2::declaration(
            "Rush",
            "thing",
            json!({
                "supertypes": [k2::id("Order")],
                "identityFields": [k2::id("Rush/rush_id")],
                "fields": [k2::field("Rush", "rush_id", "ix://filament/native/UUID")],
                "operations": [],
            }),
        ));
    frame(
        &mut document,
        "Order",
        "settle",
        json!({"modifies": [], "creates": [], "deletes": [],
               "modifies_receiver": [k2::id("Order/total")]}),
    );
    frame(
        &mut document,
        "Fulfilment",
        "run",
        json!({"modifies": [k2::id("Fulfilment/correlation_id")],
               "creates": [k2::id("Order")], "deletes": []}),
    );
    frame(
        &mut document,
        "OrderLifecycle",
        "place",
        json!({"modifies": [k2::id("OrderLifecycle/placed")], "creates": [], "deletes": []}),
    );
    let clauses = "\
        function keep using v(r: M::Rush): Boolean pure { true }\n\
        post Settled using v on M::Order::settle { true }\n\
        post Ran using v on M::Fulfilment::run { true }\n\
        post Placed using v on M::OrderLifecycle::place { true }\n\
        post Cancelled using v on M::OrderLifecycle::cancel { true }\n";
    let emitted = emit(&document, clauses);
    assert!(emitted.verified());
    // The lifecycle's first transition emits the event type `OrderPlaced`, so
    // its node is in the package though no clause names it: it carries the
    // model owner and the package reads back through the strict reader.
    let event = emitted.declaration("OrderPlaced");
    let event_node = emitted
        .admitted
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == event)
        .expect("the event type is a node of the package");
    assert_eq!(&*event_node.semantic_form, "event_type");
    assert!(matches!(
        &event_node.owner,
        Some(CheckedNodeOwner::Model { node, .. }) if node.as_ref() == fixture::id("OrderPlaced")
    ));
    let order = emitted.declaration("Order");
    let fulfilment = emitted.declaration("Fulfilment");
    let lifecycle = emitted.declaration("OrderLifecycle");
    let mut expected: Vec<Row> = [
        (
            &order,
            "Order",
            "settle",
            effect(
                vec![field(&order, "total", CheckedFieldScope::Receiver)],
                vec![],
                vec![],
                vec![],
            ),
        ),
        (
            &fulfilment,
            "Fulfilment",
            "run",
            effect(
                vec![field(
                    &fulfilment,
                    "correlation_id",
                    CheckedFieldScope::EveryObject,
                )],
                vec![order.clone()],
                vec![],
                vec![],
            ),
        ),
        (
            &lifecycle,
            "OrderLifecycle",
            "place",
            effect(
                vec![field(&lifecycle, "placed", CheckedFieldScope::EveryObject)],
                vec![],
                vec![],
                vec![],
            ),
        ),
        (
            &lifecycle,
            "OrderLifecycle",
            "cancel",
            effect(vec![], vec![], vec![], vec![]),
        ),
    ]
    .into_iter()
    .map(|(declaring, owner, operation, effect)| {
        (
            fixture::PACKAGE.to_owned(),
            declaring.clone(),
            operation.to_owned(),
            effect,
            provenance(owner, operation),
        )
    })
    .collect();
    expected
        .sort_by(|left, right| (&left.0, &left.1, &left.2).cmp(&(&right.0, &right.1, &right.2)));
    assert_eq!(emitted.rows(), Some(expected));
    let rush = emitted.declaration("Rush");
    assert!(
        emitted.rows().unwrap().iter().all(|row| row.1 != rush),
        "a subtype that only inherits an operation has no row"
    );
}

/// FR-496-AC-5 (TC-1286 step 4): when an operation's effect names a
/// declaration the package does not carry, the member is omitted whole, never
/// emitted partial, and the remaining package still reads back `Verified`.
#[trace("FR-496-AC-5", "TC-1286")]
#[test]
fn an_unavailable_effect_omits_the_whole_member() {
    let document = document(&OPERATIONS, false);
    let (checked, bytes) = compile(&document, &fixture::posts(&OPERATIONS));
    let cannot_decode_relationship = |tag: CheckedNodeTag, form: &str| {
        !(tag == CheckedNodeTag::Relation && form == "relationship")
            && CheckedNodeKind::decode(tag, form).is_some()
    };
    let emission = emit_package_decoding(
        &checked,
        |location| checked.checker_record().region(location),
        &cannot_decode_relationship,
        crate::EmitLimits::fixture(),
    )
    .expect("the remaining nodes emit");
    assert!(
        !emission.omitted().is_empty(),
        "the relationship and the nodes naming it are omitted"
    );
    let emitted = admit(&emission, &bytes);
    assert!(emitted.wire.get("operation_effects").is_none());
    assert_eq!(emitted.rows(), None);
    assert!(emitted.verified());
}

/// FR-496-AC-5, one arm of the carried-node check per case: the k2 package
/// carries `operation_effects`, and when IR cannot decode the process form the
/// one node that arm names is omitted, so the whole member goes with it and the
/// remaining package still reads back `Verified`. Each case names the process
/// `Fulfilment` as only that arm's node: a creates target, a deletes target, a
/// field's owner, or the declaring node.
#[trace("FR-496-AC-5", "TC-1286")]
#[test]
fn each_node_an_effect_names_omits_the_whole_member_when_the_package_lacks_it() {
    let process = k2::id("Fulfilment");
    let settle = |frame: Value| ("Order", "settle", frame);
    let cases = [
        (
            "creates",
            settle(json!({"modifies": [], "creates": [process], "deletes": []})),
        ),
        (
            "deletes",
            settle(json!({"modifies": [], "creates": [], "deletes": [process]})),
        ),
        (
            "field owner",
            settle(json!({"modifies": [k2::id("Fulfilment/correlation_id")],
                          "creates": [], "deletes": []})),
        ),
        (
            "declaring",
            (
                "Fulfilment",
                "run",
                json!({"modifies": [], "creates": [], "deletes": []}),
            ),
        ),
    ];
    let cannot_decode_process = |tag: CheckedNodeTag, form: &str| {
        !(tag == CheckedNodeTag::Model && form == "process")
            && CheckedNodeKind::decode(tag, form).is_some()
    };
    for (arm, (owner, operation, operation_frame)) in cases {
        let mut document = k2::k2();
        frame(&mut document, owner, operation, operation_frame);
        let clauses = format!("post Named using v on M::{owner}::{operation} {{ true }}\n");
        let bytes = crate::emit::tests::wire_bytes(&document).expect("the fixture serializes");
        let (checked, _) = compile(&document, &clauses);

        let carried = emit_checked(&checked).expect("the package emits");
        assert_eq!(carried.omitted(), [], "{arm}");
        let with = admit(&carried, &bytes);
        assert!(
            with.rows().is_some(),
            "{arm}: the package carries the member"
        );
        assert!(with.verified(), "{arm}");

        let emission = emit_package_decoding(
            &checked,
            |location| checked.checker_record().region(location),
            &cannot_decode_process,
            crate::EmitLimits::fixture(),
        )
        .expect("the remaining nodes emit");
        assert!(
            !emission.omitted().is_empty(),
            "{arm}: the process is omitted"
        );
        let without = admit(&emission, &bytes);
        assert!(
            without.wire.get("operation_effects").is_none(),
            "{arm}: the member is omitted whole"
        );
        assert_eq!(without.rows(), None, "{arm}");
        assert!(without.verified(), "{arm}");
    }
}

/// The wire of `package` re-encoded by IR's typed writer with every sidecar it
/// carries except `operation_effects`.
fn wire_without_member(package: &IrCheckedPackage) -> Value {
    let correlation = match package.protocol_correlation_provenance() {
        filament_contract_model::ProtocolCorrelationProvenance::Unavailable(_) => None,
        filament_contract_model::ProtocolCorrelationProvenance::Complete(table) => Some(
            table
                .groups()
                .flat_map(|group| group.clauses().iter().cloned())
                .collect::<Vec<_>>(),
        ),
    };
    let schedulability_claims: Vec<_> = package
        .schedulability_claims()
        .map(
            |claim| filament_contract_model::CheckedSchedulabilityClaimRow {
                declaration: claim.declaration().clone(),
                occurrence: claim.occurrence().ordinal,
                task_set: claim.task_set().into(),
                release_bindings: claim
                    .release_bindings()
                    .map(
                        |binding| filament_contract_model::CheckedSchedulabilityReleaseBinding {
                            task_name: binding.task_name().into(),
                            selected_model_identity: binding.selected_model_identity().into(),
                            operation_declaring_identity: binding
                                .operation_declaring_identity()
                                .clone(),
                            operation_member: binding.operation_member().into(),
                        },
                    )
                    .collect(),
                mode_switch_bindings: claim
                    .mode_switch_bindings()
                    .map(|binding| {
                        filament_contract_model::CheckedSchedulabilityModeSwitchBinding {
                            selected_model_identity: binding.selected_model_identity().into(),
                            operation_declaring_identity: binding
                                .operation_declaring_identity()
                                .clone(),
                            operation_member: binding.operation_member().into(),
                        }
                    })
                    .collect(),
            },
        )
        .collect();
    let graph = package.graph().to_owned_wire();
    let mut ledger = crate::NativeJoinBudget::new(u64::MAX, u64::MAX);
    let cancel = filament_exact::Cancel::new();
    let mut funded =
        filament_contract_model::CheckedNativeTraversalBudget::new(&mut ledger, &cancel);
    let type_invariant_forms: Option<Vec<_>> = package
        .type_invariant_forms_with_budget(&mut funded)
        .expect("an unbounded ledger funds the table read")
        .map(|forms| forms.into_iter().map(|form| form.row.clone()).collect());
    let bytes = filament_contract_model::encode_checked_package_with_type_invariant_forms(
        package.name(),
        package.lock(),
        &graph,
        filament_contract_model::CheckedPackageSourceCorrespondenceRef {
            source_map: package.source_map(),
            refinement_step_rows: package.refinement_step_rows(),
        },
        filament_contract_model::CheckedPackageSidecarsRef {
            checked_term_data: package.checked_term_data(),
            temporal_bindings: package.temporal_bindings(),
            temporal_clause_names: package.temporal_clause_names(),
            claim_names: package.claim_names(),
            operation_effects: None,
            operation_bodies: package.operation_body_rows(),
            schedulability_claims: (!schedulability_claims.is_empty())
                .then_some(schedulability_claims.as_slice()),
        },
        (!package.requirement_items().is_empty()).then_some(package.requirement_items()),
        correlation.as_deref(),
        (!package.path_condition_frames().is_empty()).then_some(package.path_condition_frames()),
        type_invariant_forms.as_deref(),
        package.capability_report(),
        package.diagnostics(),
        fsl_package_base::internal::canonical_limits(ceiling()),
    )
    .expect("the typed writer encodes an admitted package");
    let mut wire = serde_json::from_slice(&bytes).expect("the wire is JSON");
    crate::wire_id::resolve_operand_slots(&mut wire).expect("every operand slot names a row entry");
    wire
}

/// FR-496-AC-5: the member is the only difference. A package with the member
/// and the same package written without it have equal wire members and equal
/// node identities everywhere else.
#[trace("FR-496-AC-5", "TC-1286")]
#[test]
fn the_member_is_the_only_difference_from_the_package_without_it() {
    let with = emit(&document(&OPERATIONS, false), &fixture::posts(&OPERATIONS));
    let without = wire_without_member(&with.admitted);
    assert!(without.get("operation_effects").is_none());
    let mut stripped = with.wire.clone();
    stripped
        .as_object_mut()
        .unwrap()
        .remove("operation_effects")
        .expect("the package carries the member");
    let keys =
        |wire: &Value| -> BTreeSet<String> { wire.as_object().unwrap().keys().cloned().collect() };
    assert_eq!(
        keys(&stripped),
        keys(&without),
        "the two wires have the same top-level members"
    );
    let differing: Vec<_> = stripped
        .as_object()
        .unwrap()
        .iter()
        .filter(|(key, value)| without.get(key.as_str()) != Some(*value))
        .map(|(key, _)| key.as_str())
        .collect();
    assert_eq!(
        differing,
        Vec::<&str>::new(),
        "no member other than operation_effects differs"
    );
    assert_eq!(nodes(&with.wire), nodes(&without));
}

#[trace("FR-496-AC-5", "FR-531-AC-65", "FR-531-AC-68")]
#[test]
fn omitted_root_metadata_uses_one_exact_original_allowance_and_cancellation() {
    use filament_exact::{Cancel, CancelCause};
    #[derive(Default)]
    struct Spend<'a> {
        work: u64,
        storage: u64,
        stop: Option<&'a Cancel>,
    }
    impl EmitProbe for Spend<'_> {
        fn event(&mut self, event: EmitProbeEvent<'_>) {
            if matches!(
                event,
                EmitProbeEvent::PhaseStarted(S4Phase::ProducerTemporalClaimTerm)
            ) {
                if let Some(cancel) = self.stop {
                    cancel.cancel(CancelCause::Requested);
                }
            }
        }
        fn use_location_spend(&mut self, work: u64, storage: u64) {
            self.work = work;
            self.storage = storage;
        }
    }
    let document = document(&OPERATIONS, false);
    let clauses = fixture::posts(&OPERATIONS);
    let decodes = |tag: CheckedNodeTag, form: &str| {
        !(tag == CheckedNodeTag::Relation && form == "relationship")
            && CheckedNodeKind::decode(tag, form).is_some()
    };
    let run = |limits: EmitLimits, cancel: &Cancel, probe: &mut Spend<'_>| {
        let (package, _) = compile(&document, &clauses);
        emit_package_nodes(
            &package,
            |location| package.checker_record().region(location),
            |_| None,
            cancel,
            EmitPackagePlan {
                decodes: &decodes,
                temporal_selections: &[],
                limits,
            },
            false,
            None,
            probe,
            None,
        )
    };
    let mut spend = Spend::default();
    let (expected, _) = run(EmitLimits::fixture(), &Cancel::new(), &mut spend).unwrap();
    assert!(!expected.omitted().is_empty());
    let exact = EmitLimits::fixture().with_use_location_limits(spend.work, spend.storage);
    let (actual, _) = run(exact, &Cancel::new(), &mut Spend::default()).unwrap();
    assert_eq!(actual.package().bytes(), expected.package().bytes());
    for (work, storage, kind) in [
        (
            spend.work - 1,
            spend.storage,
            filament_contract_model::NativeJoinChargeKind::Work,
        ),
        (
            spend.work,
            spend.storage - 1,
            filament_contract_model::NativeJoinChargeKind::Storage,
        ),
        (
            0,
            spend.storage,
            filament_contract_model::NativeJoinChargeKind::Work,
        ),
        (
            spend.work,
            0,
            filament_contract_model::NativeJoinChargeKind::Storage,
        ),
    ] {
        let refusal = run(
            EmitLimits::fixture().with_use_location_limits(work, storage),
            &Cancel::new(),
            &mut Spend::default(),
        )
        .unwrap_err();
        let (native, _) = refusal
            .native_use_charge()
            .expect("the original first unpaid charge");
        assert_eq!(native.kind, kind);
        assert!(native.amount > 0);
        let EmitRefusal::UseLocationLimit { limit, .. } = refusal else {
            panic!("the original limit envelope is retained");
        };
        assert_eq!(
            limit.setting(),
            if kind == filament_contract_model::NativeJoinChargeKind::Work {
                fsl_foundation::Setting::EmitUseLocationWorkUnits
            } else {
                fsl_foundation::Setting::EmitUseLocationStorage
            }
        );
        assert_eq!(
            limit.configured_bound(),
            if kind == filament_contract_model::NativeJoinChargeKind::Work {
                work
            } else {
                storage
            }
        );
        assert!(limit.actual() > u128::from(limit.configured_bound()));
    }
    let before = Cancel::new();
    before.cancel(CancelCause::Requested);
    assert!(matches!(
        run(exact, &before, &mut Spend::default()),
        Err(EmitRefusal::Cancelled {
            cause: CancelCause::Requested
        })
    ));
    let during = Cancel::new();
    assert!(matches!(
        run(
            exact,
            &during,
            &mut Spend {
                stop: Some(&during),
                ..Spend::default()
            }
        ),
        Err(EmitRefusal::Cancelled {
            cause: CancelCause::Requested
        })
    ));
}
