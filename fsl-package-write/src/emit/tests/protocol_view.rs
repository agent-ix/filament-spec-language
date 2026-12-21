// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-519 (TC-1314): the protocol read surface of an admitted checked package,
//! over the TC-134 workflow package: its causal relation, its protocol view
//! and the typed views of the record-to-node map.

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeSet;

use filament_checked::model::protocol::{CheckedProtocol, EdgeKind as InEdge, Port as InPort};
use filament_contract_model::{
    CheckedNodeId, CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm,
};

use super::protocol_requirements::fixture_w::{
    document, tc134_clock, tc134_selections, tc134_source, TIMED_PROFILES_W, W,
};
use super::*;
use crate::protocol_view::{
    attempts_maximum, attempts_over, await_anchor, binder, causal_relation, channel_connection,
    channel_endpoints, channel_ordering, choice_visibility, control_operation, declaration,
    delivery, dependency, fifo_key, locus, operation_identity, owner_model,
    protocol_execution_view, protocol_view, queue_capacity, queue_channel, queue_overflow,
    relation_over, selection, source, temporal_binding, AwaitAnchor, AwaitAnchorKind,
    ChannelOrdering, ChoiceVisibility, ControlBody, ControlOperation, Delivery, FifoKey, Overflow,
    QueueCapacity, Scheduling, ViewRefusal,
};
use filament_semantic_value::protocol::LossSelector;

/// The TC-134 workflow plus an `await` anchored at an event, so every edge
/// rule of FSpec FR-464 has an edge.
fn source_text() -> String {
    tc134_source()
        .replace(
            "on origin { always true }",
            "on origin { always[0,3] true }",
        )
        .replace(
            "    commit Finalized by Orders",
            "    await WaitEvent after Main::PaymentRetries::ChargeCycle::Applied using T \
             clock \"ticks\" within [0,1] \
             match event SeenEvent by Orders as (seenEvent: Boolean) { true }; \
             then sequence AfterEvent { } timeout sequence LateEvent { }\n\
             commit Finalized by Orders",
        )
}

/// Checker premises retain admitted binder types and application locations,
/// while the public FR-390 member table continues to exclude proof slots.
#[trace("FR-1048-AC-4", "TC-3215", "FR-390-AC-74")]
#[test]
fn package_protocol_forms_checker_proofs_keep_binders_and_application_provenance() {
    let (bounds, storage) = crate::emit::tests::execution();
    let text = source_text().replace(
        "max 3 while { westRes.ok }",
        "max 3 invariant { not not westRes.ok } variant { if westRes.ok then 1 else 0 } while { westRes.ok }",
    );
    assert!(
        text.contains("invariant { not not westRes.ok }"),
        "the fixture includes both checker premises"
    );
    let fixture = fixture_over(&text);
    let bare = crate::BarePackage::new(&fixture.fsl_read)
        .with_supply(
            crate::BareSupply {
                identities: &fixture.identity_rows,
                equality: None,
            },
            &mut crate::V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
        )
        .expect("the authentic identity witness is admitted");
    let form = crate::AnalysisView::protocol_execution_named(&bare, "OrderFlow")
        .expect("the protocol projection")
        .expect("OrderFlow is declared");
    let repeat = form
        .controls
        .iter()
        .find(|control| control.path.last().is_some_and(|name| name == "Poll"))
        .expect("the Poll repeat");
    let key = bare
        .node_key(&repeat.node.node_id, &bounds, &storage)
        .expect("the admitted repeat identity")
        .expect("the admitted repeat identity");
    for member in ["proof.invariant", "proof.variant"] {
        assert!(
            matches!(
                bare.select_protocol_slot(&crate::ProtocolSlotDescriptor::new(
                    key.clone(),
                    member,
                    None
                ), &bounds, &storage),
                Err(crate::BareSelectionFailure::Slot(_))
            ),
            "checker premises are not ProtocolSlots"
        );
    }
    let invariant = bare
        .select_protocol_proof(&key, crate::ProtocolProofKind::Invariant, &bounds, &storage)
        .expect("the typed checker invariant");
    assert_eq!(invariant.value_type(), &filament_exact::ValueType::Boolean);
    assert!(
        invariant
            .sources()
            .iter()
            .any(|source| source.name() == "westRes"),
        "the proof retains its admitted body binder"
    );
    let projection = bare
        .project_protocol_proof(&invariant, &bounds, &storage)
        .expect("the invariant projection retains its origin rows");
    assert!(
        projection.location(projection.root()).is_some(),
        "the invariant's application has producer provenance"
    );
    let variant = bare
        .select_protocol_proof(&key, crate::ProtocolProofKind::Variant, &bounds, &storage)
        .expect("the typed checker variant");
    assert_eq!(variant.value_type(), &filament_exact::ValueType::Integer);
    assert!(variant
        .sources()
        .iter()
        .any(|source| source.name() == "westRes"));
    bare.project_protocol_proof(&variant, &bounds, &storage)
        .expect("the nonliteral variant projects with its original application locations");
}

struct Fixture {
    wire: Value,
    /// IR's own read of the emitted bytes.
    admitted: Box<CheckedPackageV2>,
    /// FSL's I2 read of the same bytes.
    fsl_read: Arc<CheckedPackageV2>,
    /// The selected identity rows of the emitted package.
    identity_rows: crate::ReadIdentityRows,
    package: crate::CheckedPackage,
    activation_rows: Vec<filament_contract_model::CheckedProtocolActivationRow>,
}

impl Fixture {
    fn protocol(&self) -> &CheckedProtocol {
        &self.package.checker_record().checked().protocols()[0]
    }
}

fn fixture_over(text: &str) -> Fixture {
    let domain = document();
    let packages = crate::emit::tests::model_input([domain.as_slice()]).expect("model intake");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n{TIMED_PROFILES_W}\
         model M = \"acme/orders\";\n{text}\n"
    );
    let (graph, owner) = check_prepared(
        assemble_with_models(source.as_bytes(), &packages).expect("unit assembles"),
        CheckMode::Linked,
        CheckingLimits::default(),
    )
    .unwrap_or_else(|refusals| panic!("the workflow checks: {refusals:?}"));
    let selections = tc134_selections(&graph);
    assert_eq!(graph.checked().protocols().len(), 1, "one protocol");
    let package =
        crate::link_prepared(graph, owner).expect("the original source owner links");
    let activation_rows = fsl_package_read::protocol_activation::protocol_activation_relation(&package);
    let emission =
        super::temporal_clause::emit_selected(&package, &selections, crate::EmitLimits::fixture())
            .expect("the package emits");
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(&document()[..]), &document()[..])
        .expect("a fresh evidence key");
    let admitted = match filament_contract_model::read_checked_package(
        emission.package().bytes(),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(admitted) => admitted,
        other => panic!("IR admits the package: {other:?}"),
    };
    let Read::Verified {
        admitted: fsl_read, ..
    } = read_with(&emission, &evidence)
    else {
        panic!("FSL's I2 reader admits the package");
    };
    let identity_rows = crate::emit::identity_rows::identity_rows(
        &emission,
        &fsl_read,
        &mut filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000),
    )
    .expect("final identity rows");
    Fixture {
        wire: wire(&emission),
        admitted,
        fsl_read,
        identity_rows,
        package,
        activation_rows,
    }
}

fn fixture() -> Fixture {
    fixture_over(&source_text())
}

fn node<'p>(package: &'p CheckedPackageV2, id: &CheckedNodeId) -> &'p CheckedSemanticNodeV2 {
    package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &node.node_id == id)
        .expect("a node of the package")
}

/// The qualified name of the declared node `id`, as texts.
fn name(package: &CheckedPackageV2, id: &CheckedNodeId) -> Vec<String> {
    node(package, id)
        .declaration
        .as_ref()
        .expect("a declared node")
        .qualified_name
        .iter()
        .map(ToString::to_string)
        .collect()
}

fn clause(package: &CheckedPackageV2) -> &CheckedSemanticNodeV2 {
    package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &*node.semantic_form == "protocol_clause")
        .expect("one protocol clause")
}

fn path(segments: &[&str]) -> Vec<String> {
    segments.iter().map(ToString::to_string).collect()
}

/// The qualified name the in-process control `control` is emitted under: the
/// clause name, `run`, and the control names, without the `branch` and `case`
/// positions, which add no segment.
fn emitted_name(
    protocol: &CheckedProtocol,
    control: &filament_checked::model::protocol::CheckedControl,
) -> Vec<String> {
    let mut out = path(&[protocol.name(), "run"]);
    for (depth, segment) in control.path().iter().enumerate() {
        let prefix = &control.path()[..=depth];
        let held = protocol
            .controls()
            .controls()
            .iter()
            .find(|candidate| candidate.path() == prefix)
            .expect("an ancestor control");
        if !matches!(
            held.kind(),
            filament_semantic_value::protocol::ProtocolNodeKind::Branch
                | filament_semantic_value::protocol::ProtocolNodeKind::Case
        ) {
            out.push(segment.clone());
        }
    }
    out
}

type Pair = (Vec<String>, InPort, Vec<String>, InPort, InEdge);

/// The compiled edge relation of the checked clause, with each control named
/// by its emitted qualified name.
fn in_process_pairs(protocol: &CheckedProtocol) -> BTreeSet<Pair> {
    let named = |node| {
        emitted_name(
            protocol,
            protocol
                .controls()
                .control(node)
                .expect("a control of the tree"),
        )
    };
    protocol
        .edges()
        .iter()
        .map(|edge| {
            (
                named(edge.from().node()),
                edge.from().port(),
                named(edge.to().node()),
                edge.to().port(),
                edge.kind(),
            )
        })
        .collect()
}

fn derived_pairs(package: &CheckedPackageV2) -> Vec<Pair> {
    let clause = clause(package);
    causal_relation(package, &clause.node_id)
        .expect("the relation derives")
        .edges()
        .iter()
        .map(|edge| {
            (
                name(package, &edge.from.node),
                edge.from.port,
                name(package, &edge.to.node),
                edge.to.port,
                edge.kind,
            )
        })
        .collect()
}

/// The controls of the checked tree in the order the nodes carry them: a
/// control before the controls it holds, the cases and branches in label
/// order, the `branch` and `case` positions themselves omitted.
fn in_process_layout(protocol: &CheckedProtocol) -> Vec<Vec<String>> {
    use filament_semantic_value::protocol::ProtocolNodeKind as Kind;
    let tree = &protocol.controls();
    let mut layout = Vec::new();
    let mut pending = vec![tree.root().expect("a run root").node()];
    while let Some(id) = pending.pop() {
        let control = tree.control(id).expect("a control of the tree");
        if !matches!(control.kind(), Kind::Branch | Kind::Case) {
            layout.push(emitted_name(protocol, control));
        }
        let mut held = control.children().to_vec();
        if matches!(control.kind(), Kind::Choice | Kind::Parallel) {
            held.sort_by_key(|child| tree.control(*child).expect("a child").name().to_owned());
        }
        pending.extend(held.into_iter().rev());
    }
    layout
}

/// Leading templates and synthetic branch/case declarations remain part of
/// the runtime identity numbering even though labels have no wire node.
#[trace("FR-1048-AC-2", "FR-1048-AC-4", "TC-3215")]
#[test]
fn package_protocol_forms_declaration_ordinals_include_templates_branches_and_cases() {
    use filament_semantic_value::protocol::ProtocolNodeKind;
    let fixture = fixture();
    let package = &fixture.admitted;
    let form = protocol_execution_view(package, &clause(package).node_id)
        .expect("the admitted execution view");
    assert_eq!(
        form.protocol.compensations().len(),
        2,
        "the fixture exercises leading template declarations"
    );
    let expected = fixture
        .protocol()
        .controls()
        .controls()
        .iter()
        .filter(|control| {
            !matches!(
                control.kind(),
                ProtocolNodeKind::Branch | ProtocolNodeKind::Case
            )
        })
        .map(|control| (emitted_name(fixture.protocol(), control), control.node()))
        .collect::<std::collections::BTreeMap<_, _>>();
    let actual = form
        .controls
        .iter()
        .map(|control| (name(package, &control.node.node_id), control.id))
        .collect::<std::collections::BTreeMap<_, _>>();
    assert_eq!(
        actual, expected,
        "every admitted control retains its source declaration ordinal"
    );
    for control in &form.controls {
        let source = fixture
            .protocol()
            .controls()
            .control(control.id)
            .expect("the admitted ordinal names its source control");
        assert_eq!(
            control.path,
            source.path(),
            "static paths include every branch and case label"
        );
    }
    assert_eq!(
        form.controls
            .iter()
            .map(|control| name(package, &control.node.node_id))
            .collect::<Vec<_>>(),
        in_process_layout(fixture.protocol()),
        "the physical control vector keeps its canonical layout order"
    );
    let done = form
        .controls
        .iter()
        .find(|control| control.path.last().is_some_and(|name| name == "Done"))
        .expect("the first authored case");
    let failed = form
        .controls
        .iter()
        .find(|control| control.path.last().is_some_and(|name| name == "Failed"))
        .expect("the second authored case");
    assert!(
        done.id < failed.id,
        "source numbering is independent of lexical case order"
    );
}

/// FR-519-AC-1, FR-383-AC-16 (TC-1314 row 1; it calls
/// `protocol_view::causal_relation`; FR-519-AC-2's "no second derivation" is
/// not checked here): the relation derived from the emitted nodes holds the (source port, target port) pairs of the checked
/// clause's compiled edge relation, every edge rule present, the `repeat` back
/// edge included, strictly ascending and duplicate-free; the package read by IR
/// and the package read by FSL's I2 reader derive the same relation.
#[trace("FR-519-AC-1", "FR-383-AC-16", "TC-1314")]
#[test]
fn the_causal_relation_equals_the_checked_clauses_edge_relation() {
    let fixture = fixture();
    let expected = in_process_pairs(fixture.protocol());
    let derived = derived_pairs(&fixture.admitted);
    let kinds: BTreeSet<InEdge> = derived.iter().map(|pair| pair.4).collect();
    assert_eq!(
        kinds,
        BTreeSet::from([
            InEdge::Sequence,
            InEdge::Branch,
            InEdge::Join,
            InEdge::RepeatProgress,
            InEdge::RepeatBack,
            InEdge::AwaitSuccess,
            InEdge::AwaitTimeout,
            InEdge::AwaitAnchor,
            InEdge::Message,
            InEdge::Effect,
        ]),
        "every edge rule of FSpec FR-464 contributes an edge"
    );
    assert_eq!(derived.iter().cloned().collect::<BTreeSet<_>>(), expected);

    let relation = causal_relation(&fixture.admitted, &clause(&fixture.admitted).node_id).unwrap();
    assert!(
        relation.edges().windows(2).all(|pair| pair[0] < pair[1]),
        "strictly ascending, no duplicate"
    );
    let back: Vec<_> = relation
        .edges()
        .iter()
        .filter(|edge| edge.kind == InEdge::RepeatBack)
        .collect();
    assert_eq!(back.len(), 2, "the repeats `PaymentRetries` and `Poll`");
    for edge in back {
        assert_eq!(edge.from.node, edge.to.node, "the body's exit to its entry");
        assert_eq!(
            (edge.from.port, edge.to.port),
            (InPort::Exit, InPort::Enter)
        );
    }

    assert_eq!(
        causal_relation(&fixture.fsl_read, &clause(&fixture.fsl_read).node_id).unwrap(),
        relation,
        "the relation does not depend on which reader admitted the package"
    );
}

/// FR-519-AC-3 (TC-1314 row 3): the view lists the clause, roles, channels,
/// queues, controls in layout order, compensations, the required temporal
/// clause, `terminal`, `scheduling` and the activation rows, each equal to what
/// the in-process checked clause holds.
#[trace("FR-519-AC-3", "FR-383-AC-19", "TC-1314")]
#[test]
fn the_protocol_view_lists_the_nodes_the_checked_clause_rebuilds() {
    let (bounds, storage) = crate::emit::tests::execution();
    let fixture = fixture();
    let package = &*fixture.admitted;
    let clause_node = clause(package);
    let view = protocol_view(package, &clause_node.node_id).unwrap();
    let protocol = &fixture.protocol();
    let prefix = |kind: &str, last: &str| path(&[protocol.name(), kind, last]);

    assert_eq!(view.clause(), &clause_node.node_id);
    let names = |ids: &[&CheckedNodeId]| -> Vec<Vec<String>> {
        ids.iter().map(|id| name(package, id)).collect()
    };
    let sorted = |mut names: Vec<Vec<String>>| {
        names.sort();
        names
    };
    assert_eq!(
        sorted(names(view.roles())),
        sorted(
            protocol
                .roles()
                .iter()
                .map(|role| prefix("role", role.name()))
                .collect()
        )
    );
    assert_eq!(
        sorted(names(view.channels())),
        sorted(
            protocol
                .channels()
                .iter()
                .map(|channel| prefix("channel", channel.name()))
                .collect()
        )
    );
    assert_eq!(
        view.queues().len(),
        protocol.channels().len(),
        "one queue per channel"
    );
    assert!(view
        .queues()
        .iter()
        .all(|id| node(package, id).declaration.is_none()));
    assert_eq!(
        sorted(names(view.compensations())),
        sorted(
            protocol
                .obligations()
                .compensations()
                .iter()
                .map(|template| prefix("compensate", template.name()))
                .collect()
        )
    );
    let [required] = view.requirements() else {
        panic!("one required temporal clause");
    };
    assert_eq!(&*node(package, required).semantic_form, "temporal_clause");
    assert_eq!(
        view.terminal().map(|id| name(package, id)),
        Some(path(&[protocol.name(), "terminal"]))
    );
    assert_eq!(view.scheduling(), Some(Scheduling::Adversarial));
    assert_eq!(
        name(package, view.finish()),
        path(&[protocol.name(), "finish", "Closed"])
    );
    assert_eq!(
        name(package, view.run()),
        path(&[protocol.name(), "run", "Main"])
    );

    // Layout order: a sequence in execution order, the branches and cases in
    // label order, a repeat's body then its exhausted control, an await's
    // event, then and timeout.
    let layout: Vec<String> = view
        .controls()
        .iter()
        .map(|id| name(package, id).last().cloned().unwrap())
        .collect();
    assert_eq!(
        layout,
        [
            "Main",
            "Requested",
            "Received",
            "PaymentRetries",
            "ChargeCycle",
            "Charged",
            "Applied",
            "RetriesExhausted",
            "Shipments",
            "East",
            "West",
            "Outcome",
            "Failed",
            "Done",
            "Poll",
            "Polled",
            "Limit",
            "WaitEvent",
            "SeenEvent",
            "AfterEvent",
            "LateEvent",
            "Finalized",
        ]
    );
    assert_eq!(
        names(view.controls()),
        in_process_layout(protocol),
        "the controls are the checked control tree's, in layout order"
    );

    // The activation rows are the in-process rows, node for node.
    let graph = crate::wire_id::WireGraph::of_package_value(&fixture.wire, &bounds, &storage).unwrap();
    let structural = |id: &CheckedNodeId| {
        crate::wire_id::structural_id(
            &graph
                .key_of_value(&serde_json::to_value(id).unwrap(), &bounds, &storage)
                .unwrap(),
        )
    };
    let [row] = view.activation() else {
        panic!("one activation row");
    };
    let [expected] = fixture.activation_rows.as_slice() else {
        panic!("one in-process row");
    };
    use filament_contract_model::{
        CheckedProtocolActivation as Activation, CheckedProtocolActivationRow,
    };
    assert_eq!(
        CheckedProtocolActivationRow {
            clause: structural(&row.clause),
            activation: match &row.activation {
                Activation::Origin => Activation::Origin,
                Activation::Each { trigger } => Activation::Each {
                    trigger: structural(trigger),
                },
            },
            required_temporal: structural(&row.required_temporal),
        },
        *expected,
        "the whole row: clause, activation trigger and required clause"
    );
}

/// FR-519-AC-1 (TC-1314 row 1): a `parallel` whose join names only some of its
/// branches gets a `join` edge from those branch bodies alone, and the relation
/// still equals the checked clause's.
#[trace("FR-519-AC-1", "FR-383-AC-16", "TC-1314")]
#[test]
fn a_parallel_joins_only_the_branches_its_join_names() {
    let fixture = fixture_over(
        "protocol Flow using P over (view: M::OrderView) on origin {\n\
         role Orders on M::OrderView;\n\
         run sequence Main {\n\
         parallel Par { branch a sequence Ay { } branch b sequence Bee { } } join any [a] outstanding cancel;\n\
         }\n\
         finish End as (outcome: Boolean) { true };\n}",
    );
    let derived = derived_pairs(&fixture.admitted);
    assert_eq!(
        derived.iter().cloned().collect::<BTreeSet<_>>(),
        in_process_pairs(fixture.protocol())
    );
    let joins: Vec<_> = derived
        .iter()
        .filter(|pair| pair.4 == InEdge::Join)
        .collect();
    assert_eq!(
        joins,
        [&(
            path(&["Flow", "run", "Main", "Par", "Ay"]),
            InPort::Exit,
            path(&["Flow", "run", "Main", "Par"]),
            InPort::Exit,
            InEdge::Join
        )],
        "only branch a is joined"
    );
    let branches = derived
        .iter()
        .filter(|pair| pair.4 == InEdge::Branch)
        .count();
    assert_eq!(branches, 2, "the fork enters both branches");
}

/// FR-519-AC-1 (TC-1314 row 1): an `await` anchored at a compensation checks,
/// emits `after` as kind `compensation` naming the template, and takes its
/// anchor edge from the enter port of the template's forward effect.
#[trace("FR-519-AC-1", "FSpec-FR-466-AC-6", "TC-1314", "FSpec-TC-948")]
#[test]
fn an_await_after_a_compensation_is_anchored_at_the_forward_effect() {
    let text = source_text().replace(
        "after Main::PaymentRetries::ChargeCycle::Applied",
        "after Refund",
    );
    assert!(text.contains("await WaitEvent after Refund using T"));
    let fixture = fixture_over(&text);
    let package = &*fixture.admitted;
    let clause_id = clause(package).node_id.clone();
    let refund = by_name(package, "Refund").node_id.clone();
    let forward = by_name(package, "Applied").node_id.clone();
    let wait = by_name(package, "WaitEvent");

    let CheckedTerm::Application { arguments, .. } = &wait.body else {
        panic!("an application body");
    };
    let after = arguments
        .iter()
        .find_map(|argument| match argument {
            CheckedTerm::Binding { name, value, .. } if &**name == "after" => Some(&**value),
            _ => None,
        })
        .expect("an after argument");
    let CheckedTerm::Aggregate { members, .. } = after else {
        panic!("after is a group");
    };
    let (mut kind, mut target) = (None, None);
    for member in members {
        match member {
            CheckedTerm::Binding { name, value, .. } if &**name == "kind" => {
                let CheckedTerm::Literal { value, .. } = &**value else {
                    panic!("a text kind");
                };
                kind = Some(value.clone());
            }
            CheckedTerm::Binding { name, value, .. } if &**name == "target" => {
                target = Some((**value).clone());
            }
            _ => {}
        }
    }
    assert_eq!(
        kind,
        Some(
            filament_contract_model::CheckedJson::from_serializable(&json!("compensation"))
                .unwrap()
        )
    );
    assert_eq!(target, Some(CheckedTerm::reference(refund)));

    assert_eq!(
        derived_pairs(package).into_iter().collect::<BTreeSet<_>>(),
        in_process_pairs(fixture.protocol()),
        "the emitted relation equals the checked clause's own"
    );

    let wait = wait.node_id.clone();
    let anchors: Vec<_> = causal_relation(package, &clause_id)
        .unwrap()
        .edges()
        .iter()
        .filter(|edge| edge.kind == InEdge::AwaitAnchor)
        .map(|edge| (edge.from.clone(), edge.to.clone()))
        .collect();
    use crate::protocol_view::PortRef;
    assert_eq!(
        anchors,
        [(
            PortRef {
                node: forward,
                port: InPort::Enter
            },
            PortRef {
                node: wait,
                port: InPort::Enter
            }
        )],
        "the forward effect's enter port, not an event's exit port"
    );
}

/// Two awaits after one template read one template node, and a template with
/// `commit never` is anchored at its forward effect alone. Both emit and
/// derive the same relation as the checked clause.
#[trace("FR-519-AC-1", "FSpec-FR-466-AC-6", "TC-1314", "FSpec-TC-948")]
#[test]
fn awaits_after_one_template_and_a_template_without_a_commit_check() {
    let second = "await WaitAgain after Refund using T clock \"ticks\" within [0,1] \
         match event SeenAgain by Orders as (seenAgain: Boolean) { true }; \
         then sequence AfterAgain { } timeout sequence LateAgain { }\n\
         await WaitPartial after PartialRefund using T clock \"ticks\" within [0,1] \
         match event SeenPartial by Orders as (seenPartial: Boolean) { true }; \
         then sequence AfterPartial { } timeout sequence LatePartial { }\n\
         commit Finalized by Orders";
    let text = source_text()
        .replace(
            "after Main::PaymentRetries::ChargeCycle::Applied",
            "after Refund",
        )
        .replace("commit Finalized by Orders", second);
    let fixture = fixture_over(&text);
    let package = &*fixture.admitted;
    let forward = by_name(package, "Applied").node_id.clone();
    let targets = ["WaitEvent", "WaitAgain", "WaitPartial"].map(|wait| {
        let CheckedTerm::Application { arguments, .. } = &by_name(package, wait).body else {
            panic!("an application body");
        };
        let after = arguments.iter().find_map(|argument| match argument {
            CheckedTerm::Binding { name, value, .. } if &**name == "after" => Some(&**value),
            _ => None,
        });
        let Some(CheckedTerm::Aggregate { members, .. }) = after else {
            panic!("after is a group");
        };
        members
            .iter()
            .find_map(|member| match member {
                CheckedTerm::Binding { name, value, .. } if &**name == "target" => {
                    Some((**value).clone())
                }
                _ => None,
            })
            .expect("a target")
    });
    let refund = CheckedTerm::reference(by_name(package, "Refund").node_id.clone());
    let partial = CheckedTerm::reference(by_name(package, "PartialRefund").node_id.clone());
    assert_eq!(targets, [refund.clone(), refund, partial]);

    assert_eq!(
        derived_pairs(package).into_iter().collect::<BTreeSet<_>>(),
        in_process_pairs(fixture.protocol())
    );
    let clause_id = clause(package).node_id.clone();
    let anchored: BTreeSet<_> = causal_relation(package, &clause_id)
        .unwrap()
        .edges()
        .iter()
        .filter(|edge| edge.kind == InEdge::AwaitAnchor)
        .map(|edge| (edge.from.node.clone(), edge.from.port))
        .collect();
    assert_eq!(anchored, BTreeSet::from([(forward, InPort::Enter)]));
    assert_eq!(
        causal_relation(package, &clause_id)
            .unwrap()
            .edges()
            .iter()
            .filter(|edge| edge.kind == InEdge::AwaitAnchor)
            .count(),
        3
    );
}

/// FR-519-AC-3 (TC-1314 row 3): a control held by two positions is refused
/// rather than listed twice.
#[trace("FR-519-AC-3", "TC-1314")]
#[test]
fn a_control_held_twice_is_refused_not_listed_twice() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let clause_id = clause(package).node_id.clone();
    let main = by_name(package, "Main").node_id.clone();
    let requested = by_name(package, "Requested").node_id.clone();
    let mut nodes = package.resolved_graph().nodes.clone();
    let node = nodes.iter_mut().find(|node| node.node_id == main).unwrap();
    let CheckedTerm::Application { arguments, .. } = &mut node.body else {
        panic!("an application body");
    };
    for argument in arguments {
        if let CheckedTerm::Binding { name, value, .. } = argument {
            if &**name == "children" {
                let CheckedTerm::Aggregate { members, .. } = &mut **value else {
                    panic!("children is a list");
                };
                members.push(CheckedTerm::reference(requested.clone()));
            }
        }
    }
    assert_eq!(
        relation_over(package, &nodes, &clause_id).unwrap_err(),
        ViewRefusal::MalformedMember {
            node: clause_id,
            member: "run"
        }
    );
}

/// FR-519-AC-4 (TC-1314 row 4): an absent id and a non-protocol node refuse
/// `UnknownProtocol`; a `protocol_reference` carrier refuses
/// `NotAProtocolClause`; the relation and the view refuse alike.
#[trace("FR-519-AC-4", "TC-1314")]
#[test]
fn an_unknown_or_non_clause_node_refuses_without_a_partial_result() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let clause_id = clause(package).node_id.clone();
    let mut absent = clause_id.clone();
    absent.ordinal += 1000;
    let temporal = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &*node.semantic_form == "temporal_clause")
        .expect("a temporal clause")
        .node_id
        .clone();
    for id in [&absent, &temporal] {
        let expected = ViewRefusal::UnknownProtocol { node: id.clone() };
        assert_eq!(protocol_view(package, id).unwrap_err(), expected);
        assert_eq!(causal_relation(package, id).unwrap_err(), expected);
    }

    // A predicate join over a function that reads its own protocol closes the
    // cycle through a `protocol_reference` carrier.
    let carrier_source = "function both using v(a: Boolean, b: Boolean): Boolean pure \
         { a and b and protocol Flow }\n\
         protocol Flow using p over (input: M::Order) on origin {\n\
         role Buyer on M::Order;\n\
         run parallel Par { branch a sequence Ay { } branch b sequence Bee { } } \
         join predicate(both) [a, b] outstanding cancel;\n\
         finish End as (outcome: Boolean) { true };\n}\n";
    let lowered = super::reachability::lower_with(
        super::protocol_graph::model(),
        super::protocol_graph::PROFILES,
        carrier_source,
    );
    let package = lowered.ir.as_ref().expect("the cyclic package is admitted");
    let carrier = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &*node.semantic_form == "protocol_reference")
        .expect("a protocol_reference carrier")
        .node_id
        .clone();
    let expected = ViewRefusal::NotAProtocolClause {
        node: carrier.clone(),
    };
    assert_eq!(protocol_view(package, &carrier).unwrap_err(), expected);
    assert_eq!(causal_relation(package, &carrier).unwrap_err(), expected);
    assert!(
        protocol_view(package, &clause(package).node_id).is_ok(),
        "the clause of the same package reads"
    );
}

fn by_name<'p>(package: &'p CheckedPackageV2, last: &str) -> &'p CheckedSemanticNodeV2 {
    package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            node.declaration
                .as_ref()
                .is_some_and(|declared| declared.qualified_name.last().map(|n| &**n) == Some(last))
        })
        .unwrap_or_else(|| panic!("a node declared {last}"))
}

fn wire_node<'w>(wire: &'w Value, id: &CheckedNodeId) -> &'w Value {
    let id = serde_json::to_value(id).unwrap();
    nodes(wire)
        .iter()
        .find(|node| node["node_id"] == id)
        .expect("a wire node")
}

/// FR-519-AC-5 (TC-1314 row 5), declaration, operation, binder and model:
/// each view returns the member the map names, equal to the value the emitted
/// wire carries, and refuses naming the member once the node lacks it.
#[trace("FR-519-AC-5", "FR-519-AC-8", "TC-1314")]
#[test]
fn the_node_views_return_the_map_successors_and_refuse_a_removed_member() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let clause_node = clause(package);

    // Declaration with its identity triple.
    let charged = by_name(package, "Charged");
    let (identity, qualified) = declaration(charged).unwrap();
    assert_eq!(identity, &charged.node_id);
    assert_eq!(
        qualified
            .iter()
            .map(|segment| &**segment)
            .collect::<Vec<_>>(),
        [
            "OrderFlow",
            "run",
            "Main",
            "PaymentRetries",
            "ChargeCycle",
            "Charged"
        ]
    );
    let mut stripped = charged.clone();
    stripped.declaration = None;
    assert_eq!(
        declaration(&stripped).unwrap_err(),
        ViewRefusal::MissingMember {
            node: charged.node_id.clone(),
            member: "declaration"
        }
    );

    // The control operation, from the operator the body applies.
    for (declared, operation) in [
        ("Main", ControlOperation::Sequence),
        ("Requested", ControlOperation::Send),
        ("Received", ControlOperation::Receive),
        ("Charged", ControlOperation::Attempt),
        ("Applied", ControlOperation::Effect),
        ("Shipments", ControlOperation::Parallel),
        ("Outcome", ControlOperation::Choice),
        ("Done", ControlOperation::Check),
        ("Poll", ControlOperation::Repeat),
        ("WaitEvent", ControlOperation::Await),
        ("SeenEvent", ControlOperation::Event),
        ("Finalized", ControlOperation::Commit),
        ("Refund", ControlOperation::Compensate),
        ("Closed", ControlOperation::Finish),
        ("Orders", ControlOperation::Role),
        ("Charges", ControlOperation::Channel),
    ] {
        let found = by_name(package, declared);
        assert_eq!(control_operation(found).unwrap(), operation, "{declared}");
        assert_eq!(
            operation_identity(found).unwrap(),
            "filament.op.protocol.control"
        );
    }
    assert_eq!(
        control_operation(clause_node).unwrap(),
        ControlOperation::Protocol
    );
    let mut bodiless = charged.clone();
    bodiless.body = CheckedTerm::reference(charged.node_id.clone());
    assert_eq!(
        control_operation(&bodiless).unwrap_err(),
        ViewRefusal::MissingMember {
            node: charged.node_id.clone(),
            member: "operation"
        }
    );

    // The temporal and value operation identities of the applications.
    let temporal = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &*node.semantic_form == "temporal_clause")
        .unwrap();
    assert_eq!(
        operation_identity(temporal).unwrap(),
        "filament.op.temporal.clause"
    );
    assert!(
        package.resolved_graph().nodes.iter().any(|node| {
            operation_identity(node).is_ok_and(|identity| identity == "filament.op.boolean.not")
        }),
        "the choice guard's `not` is a value operation node"
    );

    // The binder and its level, against the wire's own binder node.
    let sent = by_name(package, "Requested");
    let found = binder(package, sent).unwrap();
    let wire_binder = wire_node(&fixture.wire, found.node);
    let level = |term: &Value| term["members"][1]["value"]["value"].clone();
    assert_eq!(
        wire_binder["body"]["members"][0]["value"]["value"],
        found.name
    );
    assert_eq!(level(&wire_binder["body"]), json!(found.level.to_string()));
    assert_eq!(found.name, "sent");
    assert_eq!(found.level, 3, "over 0, the trigger 1, the capture 2");
    let mut unbound = sent.clone();
    let CheckedTerm::Application { arguments, .. } = &mut unbound.body else {
        panic!("an application body");
    };
    arguments.retain(
        |argument| !matches!(argument, CheckedTerm::Binding { name, .. } if &**name == "binder"),
    );
    assert_eq!(
        binder(package, &unbound).unwrap_err(),
        ViewRefusal::MissingMember {
            node: sent.node_id.clone(),
            member: "binder"
        }
    );

    // The owner model.
    assert_eq!(
        owner_model(clause_node).unwrap(),
        clause_node.owner_model.as_ref().unwrap()
    );
    assert_eq!(
        serde_json::to_value(owner_model(clause_node).unwrap()).unwrap(),
        wire_node(&fixture.wire, &clause_node.node_id)["owner_model"]
    );
    let mut ownerless = clause_node.clone();
    ownerless.owner_model = None;
    assert_eq!(
        owner_model(&ownerless).unwrap_err(),
        ViewRefusal::MissingMember {
            node: clause_node.node_id.clone(),
            member: "owner_model"
        }
    );
}

/// FR-519-AC-5, channel delivery and queue capacity: the delivery policy word
/// and a declared interval (FR-509), the literal and the symbolic capacity.
/// FR-509-AC-8: the delivery view admits `[0,3]`, `[0,0]`, `[2,2]` and
/// `[0,18446744073709551615]` and refuses every other spelling as
/// `MalformedMember` naming `delivery`, never `MissingMember`.
#[trace("FR-519-AC-5", "FR-519-AC-8", "FR-509-AC-8", "TC-1304", "TC-1314")]
#[test]
fn the_channel_and_queue_views_return_delivery_and_capacity() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let charges = by_name(package, "Charges");
    assert_eq!(delivery(charges).unwrap(), Delivery::AtLeastOnce);
    let held = fixture
        .protocol()
        .channels()
        .iter()
        .find(|channel| channel.name() == "Charges")
        .expect("the checked clause holds the channel");
    assert_eq!(
        (held.delivery(), held.capacity()),
        (
            filament_semantic_value::protocol::ChannelDelivery::AtLeastOnce,
            &filament_semantic_value::protocol::ChannelCapacity::Literal(4)
        ),
        "the value the checked clause holds in memory"
    );
    let view = protocol_view(package, &clause(package).node_id).unwrap();
    let [queue] = view.queues() else {
        panic!("one queue");
    };
    assert_eq!(
        queue_capacity(node(package, queue)).unwrap(),
        QueueCapacity::Literal(4)
    );

    let mut undelivered = charges.clone();
    let CheckedTerm::Application { arguments, .. } = &mut undelivered.body else {
        panic!("an application body");
    };
    arguments.retain(
        |argument| !matches!(argument, CheckedTerm::Binding { name, .. } if &**name == "delivery"),
    );
    assert_eq!(
        delivery(&undelivered).unwrap_err(),
        ViewRefusal::MissingMember {
            node: charges.node_id.clone(),
            member: "delivery"
        }
    );

    // A declared interval (FR-509) uses canonical decimal bounds.
    let with_text = |text: &str| {
        let mut channel = charges.clone();
        let CheckedTerm::Application { arguments, .. } = &mut channel.body else {
            panic!("an application body");
        };
        for argument in arguments {
            if let CheckedTerm::Binding { name, value, .. } = argument {
                if &**name == "delivery" {
                    if let CheckedTerm::Literal { value, .. } = &mut **value {
                        *value =
                            filament_contract_model::CheckedJson::from_serializable(&json!(text))
                                .unwrap();
                    }
                }
            }
        }
        channel
    };
    assert_eq!(
        delivery(&with_text("[0,3]")).unwrap(),
        Delivery::Between { lower: 0, upper: 3 }
    );
    assert_eq!(
        delivery(&with_text("[0,0]")).unwrap(),
        Delivery::Between { lower: 0, upper: 0 }
    );
    assert_eq!(
        delivery(&with_text("[2,2]")).unwrap(),
        Delivery::Between { lower: 2, upper: 2 }
    );
    assert_eq!(
        delivery(&with_text("[0,18446744073709551615]")).unwrap(),
        Delivery::Between {
            lower: 0,
            upper: u64::MAX
        }
    );
    for bad in [
        "[4,3]",
        "[0, 3]",
        "[ 2 , 2 ]",
        "[00,3]",
        "[+0,3]",
        "[-1,3]",
        "[0.5,3]",
        "[0,18446744073709551616]",
        "[3]",
        "[0,3",
        "0,3",
        "[3",
        "[a,b]",
        "sometimes",
        "[1,2,3]",
    ] {
        assert_eq!(
            delivery(&with_text(bad)).unwrap_err(),
            ViewRefusal::MalformedMember {
                node: charges.node_id.clone(),
                member: "delivery"
            },
            "{bad}"
        );
    }

    for (words, expected, capacity) in [
        (
            "delivery at-least-once capacity symbolic(Bound) overflow block",
            Delivery::AtLeastOnce,
            QueueCapacity::Symbolic("Bound"),
        ),
        (
            "delivery exactly-once-premise capacity 0 overflow block",
            Delivery::ExactlyOncePremise,
            QueueCapacity::Literal(0),
        ),
        (
            "delivery unknown capacity 2 overflow block",
            Delivery::Unknown,
            QueueCapacity::Literal(2),
        ),
        (
            "delivery at-most-once capacity 2 overflow block",
            Delivery::AtMostOnce,
            QueueCapacity::Literal(2),
        ),
    ] {
        let members = format!(
            "role Buyer on M::Order;\nrole Seller on M::Person;\n\
             channel Pay from Buyer to Seller carries Boolean ordering unordered {words};"
        );
        let lowered = super::reachability::lower_with(
            super::protocol_graph::model(),
            super::protocol_graph::PROFILES,
            &super::protocol_graph::flow_over("M::Order", "on origin", &members),
        );
        let package = lowered.ir.as_ref().expect("the package is admitted");
        assert_eq!(
            delivery(by_name(package, "Pay")).unwrap(),
            expected,
            "{words}"
        );
        let view = protocol_view(package, &clause(package).node_id).unwrap();
        let [queue] = view.queues() else {
            panic!("one queue");
        };
        assert_eq!(
            queue_capacity(node(package, queue)).unwrap(),
            capacity,
            "{words}"
        );
    }
}

/// FR-509-AC-4 (TC-1304): emission writes normalized interval spelling and
/// the strict typed reader returns the same checked bounds.
#[trace("FR-509-AC-4", "TC-1304")]
#[test]
fn an_interval_channel_emits_and_reads_back_its_delivery_premise() {
    let source = tc134_source().replace("delivery at-least-once", "delivery [ 0 , 3 ]");
    let fixture = fixture_over(&source);
    let charge = by_name(&fixture.admitted, "Charges");
    assert_eq!(
        delivery(charge).unwrap(),
        Delivery::Between { lower: 0, upper: 3 }
    );
    assert_eq!(
        fixture.protocol().channels()[0].delivery(),
        filament_semantic_value::protocol::ChannelDelivery::Between { lower: 0, upper: 3 }
    );
    let fsl_charge = by_name(&fixture.fsl_read, "Charges");
    assert_eq!(
        delivery(fsl_charge).unwrap(),
        Delivery::Between { lower: 0, upper: 3 }
    );
}

/// FR-509-AC-6 (TC-1304): a `delivery [1,2]` channel in a unit whose header
/// selects the protocol profile and no temporal profile checks and emits; the
/// interval reads no clock, so the package has no temporal binding and no
/// temporal clause or clock place node, and the reader returns the bounds.
#[trace("FR-509-AC-6", "TC-1304")]
#[test]
fn an_interval_channel_needs_no_temporal_profile_and_reads_no_clock() {
    let members = "role Buyer on M::Order;\nrole Seller on M::Person;\n\
         channel Pay from Buyer to Seller carries Boolean ordering unordered \
         delivery [1,2] capacity 2 overflow block;";
    let lowered = super::reachability::lower_with(
        super::protocol_graph::model(),
        "profile p = \"filament.protocol.finite-global/v1\";\n",
        &super::protocol_graph::flow_over("M::Order", "on origin", members),
    );
    assert!(
        lowered.ir.is_ok(),
        "{:?}\n{}",
        lowered.ir.as_ref().err(),
        lowered.text
    );
    assert!(lowered.verified, "{}", lowered.text);
    assert!(
        !lowered.text.contains("filament.temporal"),
        "the header selects no temporal profile"
    );
    let package = lowered.ir.as_ref().expect("the package is admitted");
    let execution = protocol_execution_view(package, &clause(package).node_id)
        .expect("the admitted protocol has an execution view");
    assert_eq!(
        execution.protocol.controls().len(),
        execution.controls.len()
    );
    for (id, control) in execution
        .protocol
        .controls()
        .iter()
        .zip(&execution.controls)
    {
        assert_eq!(*id, &control.node.node_id);
        assert_eq!(control.operation, control_operation(control.node).unwrap());
    }
    assert_eq!(
        delivery(by_name(package, "Pay")).unwrap(),
        Delivery::Between { lower: 1, upper: 2 }
    );
    assert_eq!(
        package.temporal_bindings(),
        None,
        "the interval reads no clock"
    );
    assert!(
        package
            .resolved_graph()
            .nodes
            .iter()
            .all(|node| !matches!(&*node.semantic_form, "temporal_clause" | "clock_place")),
        "no temporal clause or clock place node is emitted"
    );
}

/// The package execution view reads the attempt facts from the admitted
/// protocol nodes, including the role, operation, contracts and ordering.
#[trace("FR-519-AC-5", "TC-1314")]
#[test]
fn the_execution_view_reads_attempt_facts_from_package_nodes() {
    let (bounds, storage) = crate::emit::tests::execution();
    // The compensation clause carries a clock reference the package reader does
    // not yet admit, and this test reads no compensation.
    let start = W
        .find("  compensate Refund")
        .expect("the compensation clause");
    let end = W.find("  terminal any;").expect("the terminal clause");
    let source = format!("{}{}", &W[..start], &W[end..])
        .replace("parallel Shipments {", "parallel Shipments memory tso {");
    let fixture = fixture_over(&source);
    let package = &fixture.admitted;
    let execution = protocol_execution_view(package, &clause(package).node_id).unwrap();
    let bare = crate::BarePackage::new(&fixture.fsl_read)
        .with_supply(
            crate::BareSupply {
                identities: &fixture.identity_rows,
                equality: None,
            },
            &mut crate::V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
        )
        .expect("the fixture budget admits the supply");
    let via_analysis_view = crate::AnalysisView::protocol_execution_named(&bare, "OrderFlow")
        .unwrap()
        .expect("AnalysisView resolves the declared protocol name");
    assert_eq!(
        via_analysis_view.protocol.clause(),
        execution.protocol.clause()
    );
    assert_eq!(
        &*node(package, execution.protocol.over()).semantic_form,
        "parameter"
    );
    assert_eq!(&*execution.finish.node.semantic_form, "obligation");
    assert_eq!(
        &*node(package, execution.finish.binder).semantic_form,
        "parameter"
    );
    assert!(execution.finish.constraint.is_some());
    let attempt = execution
        .controls
        .iter()
        .find(|control| control.operation == ControlOperation::Attempt)
        .expect("the protocol has an attempt");
    let ControlBody::Attempt {
        role,
        operation,
        ordering,
        contracts,
        binder,
        ..
    } = &attempt.body
    else {
        panic!("an attempt has its checked package form");
    };
    assert_eq!(
        name(package, role),
        path(&["OrderFlow", "role", "Payments"])
    );
    assert_eq!(&*node(package, operation).semantic_form, "operation_anchor");
    let operation = bare
        .protocol_operation(operation, &bounds, &storage)
        .expect("the attempt anchor resolves through the package identity rows");
    let selected_role = execution
        .roles
        .iter()
        .find(|candidate| &candidate.node.node_id == *role)
        .expect("the attempt role belongs to the protocol");
    let crate::protocol_view::ProtocolRoleModel::Type(model) = selected_role.model else {
        panic!("the Payments role selects its declared model type");
    };
    assert_eq!(
        bare.protocol_role_model(model, &bounds, &storage)
            .expect("the static role model resolves through package identity rows"),
        operation.declaring
    );
    assert!(!operation.operation.is_empty());
    assert!(!contracts.is_empty());
    assert_eq!(&*node(package, binder).semantic_form, "parameter");
    assert_eq!(*ordering, None);
    assert!(execution.controls.iter().any(|control| {
        control.operation == ControlOperation::Parallel
            && control.memory == Some(filament_semantic_value::memory::MemoryModelName::Tso)
    }));
}

/// FR-519-AC-5, locus: the package source-map entry of a node; and the clock
/// binding row of a temporal clause.
#[trace("FR-519-AC-5", "FR-519-AC-8", "TC-1314")]
#[test]
fn the_locus_and_the_clock_binding_are_the_packages_entries() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let clause_id = &clause(package).node_id;
    let entries = locus(package.source_map(), clause_id).unwrap();
    assert_eq!(entries.len(), 1, "the clause's declaration occurrence");
    let wire_entry: Vec<&Value> = fixture.wire["source_map"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| entry["node_id"] == serde_json::to_value(clause_id).unwrap())
        .collect();
    let [wire_entry] = wire_entry[..] else {
        panic!("one wire entry");
    };
    assert_eq!(
        serde_json::to_value(entries[0]).unwrap(),
        *wire_entry,
        "the view returns the wire's entry"
    );
    assert_eq!(
        locus(&[], clause_id).unwrap_err(),
        ViewRefusal::MissingMember {
            node: clause_id.clone(),
            member: "source_map"
        }
    );

    let temporal = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &*node.semantic_form == "temporal_clause")
        .expect("a temporal clause");
    let rows = package
        .temporal_bindings()
        .expect("the timed package carries bindings");
    let row = temporal_binding(rows, &temporal.node_id).unwrap();
    assert_eq!(row.clock, tc134_clock());
    assert_eq!(&*row.clock_name, "model-steps");
    assert_eq!(
        temporal_binding(&[], &temporal.node_id).unwrap_err(),
        ViewRefusal::MissingMember {
            node: temporal.node_id.clone(),
            member: "temporal_bindings"
        },
        "the row removed"
    );
    assert_eq!(
        temporal_binding(rows, clause_id).unwrap_err(),
        ViewRefusal::MissingMember {
            node: clause_id.clone(),
            member: "temporal_bindings"
        }
    );
}

/// FR-519-AC-5, lock members: the locked source, the profile selection and
/// the dependency selection each equal the wire's lock row, and each is refused
/// by name once absent.
#[trace("FR-519-AC-5", "FR-519-AC-8", "TC-1314")]
#[test]
fn the_lock_views_return_the_selections_and_refuse_an_absent_one() {
    use filament_contract_model::CheckedSelectionRole as Role;
    let fixture = fixture();
    let lock = fixture.admitted.lock();
    let wire_lock = &fixture.wire["lock"];

    let wire_source = &wire_lock["sources"][0];
    let identity = wire_source["identity"].as_str().unwrap();
    assert_eq!(
        serde_json::to_value(source(lock, identity).unwrap()).unwrap(),
        *wire_source
    );
    assert_eq!(
        source(lock, "no/such/source").unwrap_err(),
        ViewRefusal::MissingSelection {
            member: "sources",
            name: "no/such/source".into()
        }
    );

    for (role, wire_role) in [
        (Role::ProtocolProfile, "protocol_profile"),
        (Role::TemporalProfile, "temporal_profile"),
    ] {
        let expected = wire_lock["profile_selections"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["role"] == wire_role)
            .expect("the wire selects the profile");
        assert_eq!(
            serde_json::to_value(selection(lock, role).unwrap()).unwrap(),
            expected["definition"]
        );
    }
    let mut without = lock.clone();
    without.profile_selections.clear();
    assert_eq!(
        selection(&without, Role::TemporalProfile).unwrap_err(),
        ViewRefusal::MissingSelection {
            member: "profile_selections",
            name: "TemporalProfile".into()
        }
    );

    // A package that imports a library carries its dependency selection.
    let middle = linked(
        "test/b",
        vec![import("test/units", super::dependency("test/units"))],
    );
    let root = crate::link_with(
        root_graph(),
        vec![import("test/b", middle)],
        crate::EmitLimits::fixture(),
    )
    .expect("the root links");
    let emission = emit(&root);
    let mut evidence = read_evidence(&emission);
    crate::supply_closure(
        &root,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        crate::V2ReadLimits::fixture(),
        ceiling(),
        &mut evidence,
    )
    .expect("each dependency reads back");
    let Read::Verified { admitted, .. } = read_with(&emission, &evidence) else {
        panic!("the root reads back");
    };
    let wire_dependency = &wire(&emission)["lock"]["dependency_selections"][0];
    assert_eq!(wire_dependency["identity"], "test/b");
    assert_eq!(
        serde_json::to_value(dependency(admitted.lock(), "test/b").unwrap()).unwrap(),
        *wire_dependency
    );
    assert_eq!(
        dependency(admitted.lock(), "test/units").unwrap_err(),
        ViewRefusal::MissingSelection {
            member: "dependency_selections",
            name: "test/units".into()
        },
        "only the direct dependency is selected"
    );
}

/// FR-519-AC-6 (TC-1314 row 6): the resolved dependency graph of `fsl-package`
/// (`Cargo.lock`) holds no `filament-protocol`, and the view module names no
/// byte reader.
#[trace("FR-519-AC-6", "TC-1314")]
#[test]
fn the_dependency_graph_holds_no_filament_protocol_and_the_views_read_no_bytes() {
    use std::collections::BTreeMap;
    let lock = include_str!("../../../../Cargo.lock");
    let mut edges: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut current = "";
    let mut listing = false;
    for line in lock.lines() {
        if let Some(name) = line.strip_prefix("name = \"") {
            current = name.trim_end_matches('"');
            edges.entry(current).or_default();
        } else if line.starts_with("dependencies = [") {
            listing = true;
        } else if listing && line.trim() == "]" {
            listing = false;
        } else if listing {
            let entry = line.trim().trim_matches(|c| c == '"' || c == ',');
            edges
                .entry(current)
                .or_default()
                .push(entry.split(' ').next().unwrap_or(entry));
        }
    }
    assert!(
        edges.contains_key("fsl-package"),
        "the lock lists fsl-package"
    );
    let mut seen = BTreeSet::new();
    let mut pending = vec!["fsl-package"];
    while let Some(package) = pending.pop() {
        if seen.insert(package) {
            pending.extend(edges.get(package).into_iter().flatten().copied());
        }
    }
    assert!(seen.len() > 10, "the closure is read: {}", seen.len());
    assert!(!seen.contains("filament-protocol"), "{seen:?}");

    let text = include_str!("../../../../fsl-package-read/src/protocol_view.rs");
    for reader in [
        "read_checked_package",
        "from_slice",
        "from_str",
        "filament_canonical",
        "CheckedPackageV2::read",
    ] {
        assert!(!text.contains(reader), "protocol_view.rs names {reader}");
    }
}

/// FR-519-AC-10 (TC-1314): `protocol_view`, `causal_relation` and `binder` each
/// take `&CheckedPackageV2`, and the node references they return are
/// `CheckedNodeId`s.
#[trace("FR-519-AC-10", "TC-1314")]
#[test]
fn the_package_views_take_the_admitted_package_and_return_node_ids() {
    let fixture = fixture();
    let package: &CheckedPackageV2 = &fixture.admitted;
    let clause_id: &CheckedNodeId = &clause(package).node_id;
    let view = protocol_view(package, clause_id).unwrap();
    let _: &CheckedNodeId = view.clause();
    let _: Vec<&CheckedNodeId> = view.controls().to_vec();
    let relation = causal_relation(package, clause_id).unwrap();
    let _: &CheckedNodeId = &relation.edges()[0].from.node;
    let requested = by_name(package, "Requested");
    let found = binder(package, requested).unwrap();
    let _: &CheckedNodeId = found.node;
    assert_eq!(found.name, "sent");
}

/// FR-519-AC-11 (TC-1314 row 11), over the protocol_view fixture (the TC-134
/// workflow plus an invariant over the signed-64 extrema): the `semantic_type` nodes and the literal
/// and reference terms that stand for the retired `Type`, `Value` and `Number`
/// records are read through `CheckedPackageV2::term` and equal the values the
/// emitter built in memory, with each number in the FR-322 encoding (a decimal
/// text, never a JSON number). The workflow gains an invariant over the
/// signed-64 extrema so that the numbers reach the extremes of the encoding.
#[trace("FR-519-AC-11", "TC-1314")]
#[test]
fn types_values_and_numbers_are_the_terms_the_emitter_built() {
    let text = format!(
        "{}\ninvariant Wide using v on M::OrderView at current {{ \
         self.order <= 9223372036854775807 and self.order >= -9223372036854775808 }}\n",
        source_text()
    );
    let fixture = fixture_over(&text);
    let package = &*fixture.admitted;

    let mut types = 0;
    let mut literals = Vec::new();
    let mut negated = Vec::new();
    for emitted in nodes(&fixture.wire) {
        let id: CheckedNodeId = serde_json::from_value(emitted["node_id"].clone()).unwrap();
        let read = node(package, &id);
        let form = emitted["semantic_form"].as_str().unwrap();
        if matches!(form, "boolean" | "integer" | "text" | "reference") {
            types += 1;
            assert_eq!(&*read.semantic_form, form);
            assert_eq!(serde_json::to_value(read).unwrap(), *emitted, "{form}");
        }
        let Some(term) = package.term(&id) else {
            continue;
        };
        assert_eq!(
            serde_json::to_value(term).unwrap(),
            emitted["body"],
            "the term of {form}"
        );
        match term {
            CheckedTerm::Literal {
                value_kind: LiteralKind::Integer,
                value,
                ..
            } => {
                literals.push(
                    value
                        .as_str()
                        .expect("an integer is a decimal text")
                        .to_owned(),
                );
            }
            CheckedTerm::Application { arguments, .. }
                if emitted["body"]["operation"]["identity"] == "filament.op.integer.negate" =>
            {
                negated.push(serde_json::to_value(&arguments[0]).unwrap()["value"].clone());
            }
            _ => {}
        }
    }
    assert!(
        types >= 3,
        "boolean, integer and text scalar types: {types}"
    );
    literals.sort();
    assert_eq!(
        literals,
        ["9223372036854775807"],
        "the maximum is a literal decimal text"
    );
    assert_eq!(
        negated,
        ["9223372036854775808"],
        "the signed minimum is the negation of its magnitude"
    );
}

/// FR-519-AC-12 (TC-1314 row 12): the population declaration node of the
/// model, selected from the admitted package by its node id, equals the node
/// the emitter built in memory, with its `max` bound in the FR-322 encoding.
/// R of FR-517 declares no population, so, as the merged FR-519-AC-12 states, this
/// runs over TC-1054's model (TC-1046's fixture with `orders` and `people`).
#[trace("FR-519-AC-12", "TC-1314")]
#[test]
fn the_population_declaration_node_is_selected_by_its_id() {
    let lowered = super::reachability::lower_over(
        super::population_bound::document(),
        &format!(
            "bound OrdersBound on M::orders [3]\n{}",
            super::reachability::NO_LOOP
        ),
    );
    let package = lowered.ir.as_ref().expect("IR admits the package");
    let populations: Vec<&Value> = nodes(&lowered.wire)
        .iter()
        .filter(|node| node["semantic_form"] == "model_population")
        .collect();
    let [emitted] = populations.as_slice() else {
        panic!("one population node");
    };
    let id: CheckedNodeId = serde_json::from_value(emitted["node_id"].clone()).unwrap();
    let read = node(package, &id);
    assert_eq!(&*read.semantic_form, "model_population");
    assert_eq!(serde_json::to_value(read).unwrap(), **emitted);
    let term = package.term(&id).expect("the node has a body term");
    assert_eq!(serde_json::to_value(term).unwrap(), emitted["body"]);
    let maximum = emitted["body"]["members"]
        .as_array()
        .unwrap()
        .iter()
        .find(|member| member["name"] == "max")
        .expect("the bound's max");
    assert_eq!(maximum["value"]["value"], "3");
}

/// The TC-134 workflow with both compensations' bound authored as `count`.
fn fixture_with_attempts(count: &str) -> Fixture {
    fixture_over(
        &source_text()
            .replace(
                "attempts 2 of M::RefundAttempt;",
                &format!("attempts {count} of M::RefundAttempt;"),
            )
            .replace(
                "attempts 1 of M::RefundAttempt;",
                &format!("attempts {count} of M::RefundAttempt;"),
            ),
    )
}

/// The graph nodes of `package` with the `maximum` member of the compensation
/// `id`'s `attempts` group replaced by `replacement` (removed when `None`).
fn nodes_with_maximum(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
    replacement: Option<&dyn Fn(&mut CheckedTerm)>,
) -> Vec<CheckedSemanticNodeV2> {
    let mut nodes = package.resolved_graph().nodes.clone();
    let node = nodes.iter_mut().find(|node| &node.node_id == id).unwrap();
    let CheckedTerm::Application { arguments, .. } = &mut node.body else {
        panic!("an application body");
    };
    let group = arguments
        .iter_mut()
        .find_map(|argument| match argument {
            CheckedTerm::Binding { name, value, .. } if &**name == "attempts" => Some(&mut **value),
            _ => None,
        })
        .expect("the attempts argument");
    let CheckedTerm::Aggregate { members, .. } = group else {
        panic!("attempts is a group");
    };
    let at = members
        .iter()
        .position(
            |member| matches!(member, CheckedTerm::Binding { name, .. } if &**name == "maximum"),
        )
        .expect("the maximum member");
    match replacement {
        None => {
            members.remove(at);
        }
        Some(change) => {
            let CheckedTerm::Binding { value, .. } = &mut members[at] else {
                panic!("a binding");
            };
            change(value);
        }
    }
    nodes
}

/// FR-519-AC-14 (TC-1314 row 14): the bound read through `attempts_maximum`
/// equals the count the checked clause holds in memory for each template, at
/// the authored count 3 of **R**'s shape and at the fixture boundaries 1 and
/// `u64::MAX`, which **R** does not author.
#[trace("FR-519-AC-14", "TC-1314")]
#[test]
fn the_attempts_maximum_equals_the_authored_count_at_the_boundaries() {
    for (count, expected) in [("3", 3), ("1", 1), ("18446744073709551615", u64::MAX)] {
        let fixture = fixture_with_attempts(count);
        let package = &*fixture.admitted;
        let templates = &fixture.protocol().obligations().compensations();
        assert_eq!(templates.len(), 2);
        for (declared, name) in [("Refund", "Refund"), ("PartialRefund", "PartialRefund")] {
            let template = templates.iter().find(|t| t.name() == name).unwrap();
            assert_eq!(template.maximum_attempts(), expected);
            let id = &by_name(package, declared).node_id;
            assert_eq!(
                attempts_maximum(package, id),
                Ok(expected),
                "{declared} {count}"
            );
            assert_eq!(
                attempts_maximum(&fixture.fsl_read, id),
                Ok(expected),
                "{declared} {count}: FSL's read"
            );
        }
    }
    // The two templates keep their own counts.
    let fixture = fixture();
    let package = &*fixture.admitted;
    assert_eq!(
        attempts_maximum(package, &by_name(package, "Refund").node_id),
        Ok(2)
    );
    assert_eq!(
        attempts_maximum(package, &by_name(package, "PartialRefund").node_id),
        Ok(1)
    );
}

/// FR-519-AC-15 (TC-1314 row 15): a copy of the template without `maximum`
/// refuses `MissingMember` naming `attempts.maximum`.
#[trace("FR-519-AC-15", "TC-1314")]
#[test]
fn a_compensation_without_a_maximum_refuses_missing_member() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let id = by_name(package, "Refund").node_id.clone();
    let nodes = nodes_with_maximum(package, &id, None);
    assert_eq!(
        attempts_over(package, &nodes, &id),
        Err(ViewRefusal::MissingMember {
            node: id.clone(),
            member: "attempts.maximum"
        })
    );
    assert_eq!(
        attempts_over(package, &package.resolved_graph().nodes, &id),
        Ok(2)
    );
}

/// FR-519-AC-16 (TC-1314 row 16): an absent id, a role and a control refuse
/// `NotACompensation` naming the id.
#[trace("FR-519-AC-16", "TC-1314")]
#[test]
fn a_node_that_is_no_compensation_refuses_naming_the_id() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let mut absent = by_name(package, "Refund").node_id.clone();
    absent.ordinal += 1000;
    for id in [
        absent,
        by_name(package, "Orders").node_id.clone(),
        by_name(package, "Main").node_id.clone(),
        clause(package).node_id.clone(),
    ] {
        assert_eq!(
            attempts_maximum(package, &id),
            Err(ViewRefusal::NotACompensation { node: id.clone() })
        );
    }
}

/// FR-519-AC-17 (TC-1314 row 17): a copy with `maximum` zero, a text, or a
/// value past `u64` refuses `MalformedMember` naming `attempts.maximum`.
#[trace("FR-519-AC-17", "TC-1314")]
#[test]
fn a_zero_or_non_integer_maximum_refuses_malformed_member() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let id = by_name(package, "Refund").node_id.clone();
    let set = |kind: filament_contract_model::LiteralKind, payload: &'static str| {
        move |term: &mut CheckedTerm| {
            let CheckedTerm::Literal {
                value_kind, value, ..
            } = term
            else {
                panic!("the authored maximum is a literal");
            };
            *value_kind = kind;
            *value =
                filament_contract_model::CheckedJson::from_serializable(&json!(payload)).unwrap();
        }
    };
    let integer = filament_contract_model::LiteralKind::Integer;
    let target = id.clone();
    let reference = move |term: &mut CheckedTerm| *term = CheckedTerm::reference(target.clone());
    let malformed: [&dyn Fn(&mut CheckedTerm); 6] = [
        &set(integer, "0"),
        &set(filament_contract_model::LiteralKind::Text, "3"),
        &reference,
        &set(integer, "18446744073709551616"),
        &set(integer, "+3"),
        &set(integer, ""),
    ];
    for change in malformed {
        let nodes = nodes_with_maximum(package, &id, Some(change));
        assert_eq!(
            attempts_over(package, &nodes, &id),
            Err(ViewRefusal::MalformedMember {
                node: id.clone(),
                member: "attempts.maximum"
            })
        );
    }
    let nodes = nodes_with_maximum(package, &id, Some(&set(integer, "7")));
    assert_eq!(attempts_over(package, &nodes, &id), Ok(7));
}

/// A copy of `node` with the argument `name` removed from its body.
fn without_argument(node: &CheckedSemanticNodeV2, name: &str) -> CheckedSemanticNodeV2 {
    let mut copy = node.clone();
    let CheckedTerm::Application { arguments, .. } = &mut copy.body else {
        panic!("an application body");
    };
    arguments.retain(
        |argument| !matches!(argument, CheckedTerm::Binding { name: bound, .. } if &**bound == name),
    );
    copy
}

/// FR-519-AC-18 (TC-1314 row 18): the await's `after` kind and target, and
/// the refusals on a copy that lacks or garbles the anchor.
#[trace("FR-519-AC-18", "TC-1314")]
#[test]
fn the_await_anchor_is_the_kind_and_target_the_node_carries() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let wait = by_name(package, "WaitEvent");
    let applied = by_name(package, "Applied").node_id.clone();
    assert_eq!(
        await_anchor(wait).unwrap(),
        AwaitAnchor {
            kind: AwaitAnchorKind::Event,
            target: &applied
        }
    );

    let text = source_text().replace(
        "after Main::PaymentRetries::ChargeCycle::Applied",
        "after Refund",
    );
    let after_template = fixture_over(&text);
    let package = &*after_template.admitted;
    let refund = by_name(package, "Refund").node_id.clone();
    assert_eq!(
        await_anchor(by_name(package, "WaitEvent")).unwrap(),
        AwaitAnchor {
            kind: AwaitAnchorKind::Compensation,
            target: &refund
        }
    );

    let wait = by_name(package, "WaitEvent");
    assert_eq!(
        await_anchor(&without_argument(wait, "after")).unwrap_err(),
        ViewRefusal::MissingMember {
            node: wait.node_id.clone(),
            member: "after"
        }
    );
    let malformed = |edit: &dyn Fn(&mut CheckedTerm)| {
        let mut copy = wait.clone();
        let CheckedTerm::Application { arguments, .. } = &mut copy.body else {
            panic!("an application body");
        };
        for argument in arguments {
            if let CheckedTerm::Binding { name, value, .. } = argument {
                if &**name == "after" {
                    edit(value);
                }
            }
        }
        await_anchor(&copy).unwrap_err()
    };
    let expected = ViewRefusal::MalformedMember {
        node: wait.node_id.clone(),
        member: "after",
    };
    for member in ["kind", "target"] {
        assert_eq!(
            malformed(&|after| {
                let CheckedTerm::Aggregate { members, .. } = after else {
                    panic!("after is a group");
                };
                members.retain(
                    |m| !matches!(m, CheckedTerm::Binding { name, .. } if &**name == member),
                );
            }),
            expected,
            "{member} removed"
        );
    }
    assert_eq!(
        malformed(&|after| {
            let CheckedTerm::Aggregate { members, .. } = after else {
                panic!("after is a group");
            };
            for m in members {
                if let CheckedTerm::Binding { name, value, .. } = m {
                    if &**name == "kind" {
                        if let CheckedTerm::Literal { value, .. } = &mut **value {
                            *value = filament_contract_model::CheckedJson::from_serializable(
                                &json!("sink"),
                            )
                            .unwrap();
                        }
                    }
                }
            }
        }),
        expected,
        "an unknown kind word"
    );
}

/// FR-519-AC-19 (TC-1314 row 19): a channel's sender, receiver and message
/// type, and the refusals on a copy that lacks one.
#[trace("FR-519-AC-19", "TC-1314")]
#[test]
fn a_channels_ends_and_message_type_are_the_nodes_it_references() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    assert!(!fixture.protocol().channels().is_empty());
    for held in fixture.protocol().channels() {
        let channel = by_name(package, held.name());
        let ends = channel_endpoints(channel).unwrap();
        assert_eq!(channel_connection(channel).unwrap(), None);
        assert_eq!(
            name(package, ends.sender).last(),
            Some(&held.from().to_owned())
        );
        assert_eq!(
            name(package, ends.receiver).last(),
            Some(&held.to().to_owned())
        );
        assert_eq!(&*node(package, ends.sender).semantic_form, "role");
        assert_eq!(&*node(package, ends.receiver).semantic_form, "role");
        let referenced = |member: &str| match channel_argument(channel, member) {
            CheckedTerm::Reference { target } => target.clone(),
            other => panic!("{member} is a reference, not {other:?}"),
        };
        assert_eq!(ends.sender, &referenced("from"));
        assert_eq!(ends.receiver, &referenced("to"));
        assert_eq!(ends.message_type, &referenced("carries"));
    }
    let charges = by_name(package, "Charges");
    let mut texted = charges.clone();
    let CheckedTerm::Application { arguments, .. } = &mut texted.body else {
        panic!("an application body");
    };
    for argument in arguments {
        if let CheckedTerm::Binding { name, value, .. } = argument {
            if &**name == "from" {
                **value = channel_argument(charges, "delivery").clone();
            }
        }
    }
    assert_eq!(
        channel_endpoints(&texted).unwrap_err(),
        ViewRefusal::MalformedMember {
            node: charges.node_id.clone(),
            member: "from"
        }
    );
    for (argument, member) in [("from", "from"), ("to", "to"), ("carries", "carries")] {
        assert_eq!(
            channel_endpoints(&without_argument(charges, argument)).unwrap_err(),
            ViewRefusal::MissingMember {
                node: charges.node_id.clone(),
                member
            }
        );
    }
}

/// The argument `name` of the channel node `channel`, read from its body.
fn channel_argument<'n>(channel: &'n CheckedSemanticNodeV2, name: &str) -> &'n CheckedTerm {
    let CheckedTerm::Application { arguments, .. } = &channel.body else {
        panic!("an application body");
    };
    arguments
        .iter()
        .find_map(|argument| match argument {
            CheckedTerm::Binding {
                name: bound, value, ..
            } if &**bound == name => Some(&**value),
            _ => None,
        })
        .unwrap_or_else(|| panic!("a {name} argument"))
}

/// FR-519-AC-20 (TC-1314 row 20): a choice's owner and visible set, and the
/// refusals on a copy that lacks or garbles them.
#[trace("FR-519-AC-20", "TC-1314")]
#[test]
fn a_choices_owner_and_visible_set_are_the_nodes_it_references() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let outcome = by_name(package, "Outcome");
    let argument = |node: &CheckedSemanticNodeV2, member: &str| match channel_argument(node, member)
    {
        CheckedTerm::Aggregate { members, .. } => members
            .iter()
            .map(|entry| match entry {
                CheckedTerm::Reference { target } => target.clone(),
                other => panic!("{member} holds a reference, not {other:?}"),
            })
            .collect::<Vec<_>>(),
        CheckedTerm::Reference { target } => vec![target.clone()],
        other => panic!("{member} is a set or reference, not {other:?}"),
    };
    let found = choice_visibility(outcome).unwrap();
    let owner = argument(outcome, "owner");
    let visible = argument(outcome, "visible");
    assert_eq!(found.choice, &outcome.node_id);
    assert_eq!(vec![found.owner.clone()], owner);
    assert_eq!(&*node(package, found.owner).semantic_form, "role");
    assert!(!visible.is_empty());
    assert_eq!(
        found
            .visible
            .iter()
            .map(|id| (*id).clone())
            .collect::<Vec<_>>(),
        visible
    );
    for id in &found.visible {
        assert_eq!(&*node(package, id).node_tag, "expression");
        assert_eq!(&*node(package, id).semantic_form, "query");
    }
    let ChoiceVisibility {
        choice: _,
        owner: _,
        visible: _,
    } = found;

    for member in ["owner", "visible"] {
        assert_eq!(
            choice_visibility(&without_argument(outcome, member)).unwrap_err(),
            ViewRefusal::MissingMember {
                node: outcome.node_id.clone(),
                member
            }
        );
    }
    let mut texted = outcome.clone();
    let CheckedTerm::Application { arguments, .. } = &mut texted.body else {
        panic!("an application body");
    };
    for argument in arguments {
        if let CheckedTerm::Binding { name, value, .. } = argument {
            if &**name == "owner" {
                **value = CheckedTerm::Aggregate {
                    members: Vec::new(),
                    temporal_profile: None,
                };
            }
        }
    }
    assert_eq!(
        choice_visibility(&texted).unwrap_err(),
        ViewRefusal::MalformedMember {
            node: outcome.node_id.clone(),
            member: "owner"
        }
    );
    let mut scalar = outcome.clone();
    let CheckedTerm::Application { arguments, .. } = &mut scalar.body else {
        panic!("an application body");
    };
    for argument in arguments {
        if let CheckedTerm::Binding { name, value, .. } = argument {
            if &**name == "visible" {
                **value = CheckedTerm::reference(outcome.node_id.clone());
            }
        }
    }
    assert_eq!(
        choice_visibility(&scalar).unwrap_err(),
        ViewRefusal::MalformedMember {
            node: outcome.node_id.clone(),
            member: "visible"
        }
    );
    assert_eq!(
        choice_visibility(by_name(package, "Poll")).unwrap_err(),
        ViewRefusal::MalformedMember {
            node: by_name(package, "Poll").node_id.clone(),
            member: "operator"
        }
    );
}

/// The argument `name` of `node`, replaced by `value`.
fn with_argument(
    node: &CheckedSemanticNodeV2,
    name: &str,
    value: CheckedTerm,
) -> CheckedSemanticNodeV2 {
    let mut copy = node.clone();
    let CheckedTerm::Application { arguments, .. } = &mut copy.body else {
        panic!("an application body");
    };
    for argument in arguments {
        if let CheckedTerm::Binding {
            name: bound,
            value: held,
            ..
        } = argument
        {
            if &**bound == name {
                **held = value.clone();
            }
        }
    }
    copy
}

/// A text literal term shaped like the emitter's.
fn text_term(like: &CheckedTerm, word: &str) -> CheckedTerm {
    let mut term = like.clone();
    if let CheckedTerm::Literal { value, .. } = &mut term {
        *value = filament_contract_model::CheckedJson::from_serializable(&json!(word)).unwrap();
    }
    term
}

/// FR-519-AC-21 (TC-1314 row 21): a channel's ordering policy and FIFO key.
#[trace("FR-519-AC-21", "TC-1314")]
#[test]
fn a_channels_ordering_and_fifo_key_are_the_nodes_it_references() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let charges = by_name(package, "Charges");
    assert_eq!(channel_ordering(charges).unwrap(), ChannelOrdering::Fifo);
    let ordering = channel_argument(charges, "ordering");
    let referenced = |member: &str| match crate::protocol_view::group_member(ordering, member)
        .expect("a member")
    {
        CheckedTerm::Reference { target } => target.clone(),
        other => panic!("{member} is a reference, not {other:?}"),
    };
    let FifoKey { binder, key } = fifo_key(charges).unwrap();
    assert_eq!(binder, &referenced("binder"));
    assert_eq!(key, &referenced("key"));
    assert_eq!(&*node(package, key).node_tag, "expression");

    let members = "role Buyer on M::Order;\nrole Seller on M::Person;\n\
         channel Pay from Buyer to Seller carries Boolean ordering unordered \
         delivery unknown capacity 2 overflow block;";
    let lowered = super::reachability::lower_with(
        super::protocol_graph::model(),
        super::protocol_graph::PROFILES,
        &super::protocol_graph::flow_over("M::Order", "on origin", members),
    );
    let unordered = lowered.ir.as_ref().expect("the package is admitted");
    let pay = by_name(unordered, "Pay");
    assert_eq!(channel_ordering(pay).unwrap(), ChannelOrdering::Unordered);
    let refused = ViewRefusal::MalformedMember {
        node: pay.node_id.clone(),
        member: "ordering",
    };
    assert_eq!(fifo_key(pay).unwrap_err(), refused);

    let missing = ViewRefusal::MissingMember {
        node: charges.node_id.clone(),
        member: "ordering",
    };
    let removed = without_argument(charges, "ordering");
    assert_eq!(channel_ordering(&removed).unwrap_err(), missing);
    assert_eq!(fifo_key(&removed).unwrap_err(), missing);
    let unknown = with_argument(
        charges,
        "ordering",
        CheckedTerm::Aggregate {
            members: vec![CheckedTerm::Binding {
                name: "kind".into(),
                binder: None,
                value: Box::new(text_term(channel_argument(charges, "delivery"), "sorted")),
            }],
            temporal_profile: None,
        },
    );
    let malformed = ViewRefusal::MalformedMember {
        node: charges.node_id.clone(),
        member: "ordering",
    };
    assert_eq!(channel_ordering(&unknown).unwrap_err(), malformed);
    assert_eq!(fifo_key(&unknown).unwrap_err(), malformed);
}

/// FR-519-AC-22 (TC-1314 row 22): a queue's overflow policy and selector.
#[trace("FR-519-AC-22", "TC-1314")]
#[test]
fn a_queues_overflow_policy_is_what_the_checked_clause_holds() {
    let fixture = fixture();
    let package = &*fixture.admitted;
    let view = protocol_view(package, &clause(package).node_id).unwrap();
    let [queue] = view.queues() else {
        panic!("one queue");
    };
    assert_eq!(
        queue_overflow(node(package, queue)).unwrap(),
        Overflow::Reject
    );
    let held = node(package, queue);
    assert_eq!(
        queue_channel(held).unwrap(),
        &by_name(package, "Charges").node_id
    );
    assert_eq!(
        queue_channel(&with_argument(
            held,
            "channel",
            text_term(channel_argument(held, "overflow"), "Charges")
        ))
        .unwrap_err(),
        ViewRefusal::MalformedMember {
            node: held.node_id.clone(),
            member: "channel"
        }
    );
    assert_eq!(
        queue_channel(&without_argument(held, "channel")).unwrap_err(),
        ViewRefusal::MissingMember {
            node: held.node_id.clone(),
            member: "channel"
        }
    );

    for (words, expected) in [
        ("overflow reject", Overflow::Reject),
        ("overflow block", Overflow::Block),
        ("overflow loss head", Overflow::Loss(LossSelector::Head)),
        ("overflow loss tail", Overflow::Loss(LossSelector::Tail)),
        ("overflow loss new", Overflow::Loss(LossSelector::New)),
    ] {
        let members = format!(
            "role Buyer on M::Order;\nrole Seller on M::Person;\n\
             channel Pay from Buyer to Seller carries Boolean ordering fifo by (m: Boolean) {{ m }} \
             delivery unknown capacity 2 {words};"
        );
        let lowered = super::reachability::lower_with(
            super::protocol_graph::model(),
            super::protocol_graph::PROFILES,
            &super::protocol_graph::flow_over("M::Order", "on origin", &members),
        );
        let package = lowered.ir.as_ref().expect("the package is admitted");
        let view = protocol_view(package, &clause(package).node_id).unwrap();
        let [queue] = view.queues() else {
            panic!("one queue");
        };
        assert_eq!(
            queue_overflow(node(package, queue)).unwrap(),
            expected,
            "{words}"
        );
    }

    let queue = node(package, queue);
    let overflow = channel_argument(queue, "overflow");
    let selector = |word: &str| CheckedTerm::Aggregate {
        members: vec![text_term(overflow, word)],
        temporal_profile: None,
    };
    let node_id = &queue.node_id;
    for member in ["overflow", "loss"] {
        assert_eq!(
            queue_overflow(&without_argument(queue, member)).unwrap_err(),
            ViewRefusal::MissingMember {
                node: node_id.clone(),
                member
            }
        );
    }
    let cases = [
        (
            with_argument(queue, "overflow", text_term(overflow, "drop")),
            "overflow",
        ),
        (with_argument(queue, "loss", selector("head")), "loss"),
        (
            with_argument(
                &with_argument(queue, "overflow", text_term(overflow, "block")),
                "loss",
                selector("head"),
            ),
            "loss",
        ),
        (
            with_argument(queue, "overflow", text_term(overflow, "loss")),
            "loss",
        ),
        (
            with_argument(
                &with_argument(queue, "overflow", text_term(overflow, "loss")),
                "loss",
                selector("oldest"),
            ),
            "loss",
        ),
    ];
    for (copy, member) in cases {
        assert_eq!(
            queue_overflow(&copy).unwrap_err(),
            ViewRefusal::MalformedMember {
                node: node_id.clone(),
                member
            }
        );
    }
}

/// FR-519-AC-23 (TC-1314 row 23): the surface renders no protocol-node value
/// path.
#[trace("FR-519-AC-23", "TC-1314")]
#[test]
fn the_protocol_view_surface_returns_no_value_path() {
    let source = include_str!("../../../../fsl-package-read/src/protocol_view.rs");
    assert!(
        !source.to_lowercase().contains("value_path")
            && !source.to_lowercase().contains("valuepath"),
        "protocol_view names no value path"
    );
}
