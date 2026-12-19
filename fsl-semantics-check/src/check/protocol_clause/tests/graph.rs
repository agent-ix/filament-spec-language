// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-218 (TC-663, TC-1056): the checked control tree, the compiled causal
//! edge relation and its two structural rules, the node kinds' own roles
//! and channels, and the `choice` and `repeat` decisions over constant
//! guards.

use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::protocol::ProtocolNodeKind;
use ix_trace_rs::trace;

use super::{assemble, assemble_with, checks, protocol_causes, refusals, HEADER};
use crate::check::refusal::{ArmFault, ObservationReason, ProtocolAnchorCause, SlotKind};
use crate::check::{CheckCause, SemanticCheckRefusal, SourceCheckedGraph};
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::protocol::{
    CausalEdge, CheckedControl, CheckedControlTree, EdgeKind, Port, PortRef,
};

/// A protocol `Flow` with roles `R` and `S` on `M::Actor`, a record type
/// `Plain`, the `members` written before `run` and the `run` control.
fn flow(members: &str, run: &str) -> String {
    format!(
        "record Plain {{ ready: Boolean; done: Boolean; }}\n\
         protocol Flow using pp over (input: M::Actor) on origin {{\n\
         role R on M::Actor;\n\
         role S on M::Actor;\n\
         {members}\n\
         run {run}\n\
         finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    )
}

/// An `attempt` named `name` by `R`, its binder the name in lower case.
fn attempt(name: &str) -> String {
    format!(
        "attempt {name} by R on M::Actor::op contracts [] as ({}: Boolean) {{ true }};",
        name.to_lowercase()
    )
}

/// A channel `name` from `R` to `S` carrying `carries`.
fn channel(name: &str, carries: &str) -> String {
    format!(
        "channel {name} from R to S carries {carries} ordering unordered delivery unknown \
         capacity 2 overflow block;"
    )
}

/// The id of the node `name` of `kind` in the one protocol `source` holds.
fn node(source: &str, name: &str, kind: ProtocolNodeKind) -> ProtocolNodeId {
    let (_, assembled) = assemble(source);
    let index = assembled.protocols[0]
        .declarations
        .iter()
        .position(|declaration| declaration.name.name == name && declaration.kind == kind)
        .unwrap_or_else(|| panic!("a {kind:?} {name}"));
    ProtocolNodeId::new(index)
}

fn at_path<'t>(tree: &'t CheckedControlTree, path: &[&str]) -> Option<&'t CheckedControl> {
    tree.controls().iter().find(|control| {
        control
            .path()
            .iter()
            .map(String::as_str)
            .eq(path.iter().copied())
    })
}

fn port(node: ProtocolNodeId, port: Port) -> PortRef {
    filament_checked::construct::protocol_port(node, port)
}

fn edges(graph: &SourceCheckedGraph) -> &[CausalEdge] {
    graph
        .checked()
        .protocol("Flow")
        .expect("the checked protocol")
        .edges()
}

/// The protocol causes of `source`'s refusals, with the unit's text.
fn causes(source: &str) -> (String, Vec<ProtocolAnchorCause>) {
    let (text, found) = refusals(source);
    let causes = found
        .into_iter()
        .map(|refusal| match *refusal.cause {
            CheckCause::ProtocolAnchor(cause) => cause.into_inner(),
            other => panic!("a protocol anchor cause, got {other:?}"),
        })
        .collect();
    (text, causes)
}

fn located<'t>(text: &'t str, cause: &ProtocolAnchorCause) -> &'t str {
    let span = cause.span();
    &text[span.start..span.end]
}

/// TC-663, the edges of ADR-027 §7's `Fill` and of FR-212's `Chatter`
/// (FR-218-AC-1 is not claimed: its replicated-role protocol is refused as
/// not yet implemented). `Fill`'s relation holds in -> `A`,
/// in -> `B`, `A` -> join and `B` -> join; `Chatter`'s holds `Tx`.out ->
/// `Rx`.in.
#[trace("TC-663")]
#[test]
fn the_edge_relation_holds_the_branch_join_and_message_edges() {
    let fill = flow(
        "",
        &format!(
            "sequence Main {{ parallel Both {{ branch left {} branch right {} }} \
             join all [left, right]; }}",
            attempt("A"),
            attempt("B")
        ),
    );
    let graph = checks(&fill);
    let both = node(&fill, "Both", ProtocolNodeKind::Parallel);
    for name in ["A", "B"] {
        let leaf = node(&fill, name, ProtocolNodeKind::Attempt);
        let relation = edges(&graph);
        assert!(relation.contains(&filament_checked::construct::causal_edge(
            EdgeKind::Branch,
            port(both, Port::Enter),
            port(leaf, Port::Enter)
        )));
        assert!(relation.contains(&filament_checked::construct::causal_edge(
            EdgeKind::Join,
            port(leaf, Port::Exit),
            port(both, Port::Exit)
        )));
    }

    let chatter = flow(
        &channel("ch", "Boolean"),
        "parallel Both { \
         branch s sequence Talk { send Tx via ch as (tx: Boolean) { true }; } \
         branch r receive Rx via ch of s::Talk::Tx as (rx: Boolean) { true }; \
         } join all [s, r];",
    );
    let graph = checks(&chatter);
    assert!(
        edges(&graph).contains(&filament_checked::construct::causal_edge(
            EdgeKind::Message,
            port(node(&chatter, "Tx", ProtocolNodeKind::Send), Port::Exit),
            port(node(&chatter, "Rx", ProtocolNodeKind::Receive), Port::Enter)
        ))
    );
}

/// FR-218-AC-4: a `parallel` nested inside a `repeat` inside a branch of
/// another `parallel`, three levels deep, checks, and the checked tree holds
/// all three levels with their paths.
#[trace("TC-663", "FR-218-AC-4")]
#[test]
fn three_nested_levels_check_with_their_paths() {
    let source = flow(
        "",
        &format!(
            "parallel Outer {{ \
             branch east repeat Loop by R visible () while {{ true }} \
             parallel Inner {{ branch up {} branch down {} }} join all [up, down]; \
             branch west {} \
             }} join all [east, west];",
            attempt("Up"),
            attempt("Down"),
            attempt("West")
        ),
    );
    let graph = checks(&source);
    let tree = &graph
        .checked()
        .protocol("Flow")
        .expect("the checked protocol")
        .controls();
    for (path, kind) in [
        (&["Outer"][..], ProtocolNodeKind::Parallel),
        (&["Outer", "east", "Loop"][..], ProtocolNodeKind::Repeat),
        (
            &["Outer", "east", "Loop", "Inner"][..],
            ProtocolNodeKind::Parallel,
        ),
        (
            &["Outer", "east", "Loop", "Inner", "up", "Up"][..],
            ProtocolNodeKind::Attempt,
        ),
        (&["Outer", "west", "West"][..], ProtocolNodeKind::Attempt),
    ] {
        let control =
            at_path(tree, path).unwrap_or_else(|| panic!("a node at {path:?}: {tree:?}"));
        assert_eq!(control.kind(), kind, "{path:?}");
    }
    let root = tree.root().expect("the root");
    assert_eq!(root.name(), "Outer");
    assert_eq!(root.children().len(), 2);
}

/// The one refusal of `source`, with its cause and the unit's text.
fn only(
    source: &str,
) -> (
    String,
    (&'static str, Option<&'static str>),
    ProtocolAnchorCause,
) {
    let (text, mut found) = refusals(source);
    assert_eq!(found.len(), 1, "{source}: one refusal, got {found:?}");
    let refusal = found.pop().expect("one refusal");
    let pair = (refusal.cause.code().as_str(), refusal.cause.cause());
    let CheckCause::ProtocolAnchor(cause) = *refusal.cause else {
        panic!("a protocol anchor refusal, got {refusal:?}");
    };
    (text, pair, cause.into_inner())
}

/// FR-218-AC-5: a `repeat` whose body is one attempt checks with a maximum,
/// with an invariant and variant and no maximum, with both, and with
/// neither, and the checked clause records the maximum, invariant and
/// variant each has; a `repeat` whose body is only a `check`, or a `choice`
/// with an attempt in one case and an empty `sequence` in the other, refuses
/// `unsupported_construct`/`declaration-form` at the `repeat`, naming it.
#[trace("TC-663", "FR-218-AC-5", "FR-884-AC-5")]
#[test]
fn a_repeat_records_its_parts_and_needs_progress() {
    let body = attempt("Work");
    for (head, max, proof) in [
        ("max 3 while { true }", Some(3), false),
        (
            "invariant { true } variant { 4 } while { true }",
            None,
            true,
        ),
        (
            "max 2 invariant { true } variant { 4 } while { true }",
            Some(2),
            true,
        ),
        ("while { true }", None, false),
    ] {
        let exhausted = if max.is_some() {
            " exhausted sequence Done { }"
        } else {
            ""
        };
        let source = flow(
            "",
            &format!("repeat Loop by R visible () {head} {body}{exhausted}"),
        );
        let graph = checks(&source);
        let [repeat] = graph
            .checked()
            .protocol("Flow")
            .expect("checked")
            .slots()
            .repeats()
        else {
            panic!("one checked repeat");
        };
        assert_eq!(repeat.maximum(), max, "{head}");
        assert_eq!(repeat.loop_proof().is_some(), proof, "{head}");
        assert_eq!(repeat.owner(), 0);
    }

    for body in [
        "check Only using v { true };".to_owned(),
        format!(
            "choice Pick by R visible () {{ case work when {{ true }} {} \
             case idle when {{ false }} sequence Idle {{ }} }}",
            attempt("Work")
        ),
    ] {
        let source = flow(
            "",
            &format!("repeat Loop by R visible () while {{ true }} {body}"),
        );
        let (text, pair, cause) = only(&source);
        assert_eq!(pair, ("unsupported_construct", Some("declaration-form")));
        let ProtocolAnchorCause::NoProgress {
            repeat, profile, ..
        } = &cause
        else {
            panic!("a no-progress refusal, got {cause:?}");
        };
        assert_eq!(repeat, "Loop");
        // `flow` selects the finite-global protocol profile.
        assert_eq!(
            profile.as_deref(),
            Some("filament.protocol.finite-global/v1")
        );
        assert_eq!(located(&text, &cause), "Loop");
    }
}

/// FR-218-AC-6: a `send Tx` on channel `ch` that follows `receive Rx` on the
/// same thread, while `Rx` receives only from `Tx`, refuses
/// `invalid_package`/`definition-cycle` naming `Tx` and `Rx`; with `Tx` on
/// one branch and `Rx` on another the protocol checks.
#[trace("TC-663", "FR-218-AC-6", "FR-884-AC-5")]
#[test]
fn a_receive_before_its_own_send_is_a_causal_cycle() {
    let source = flow(
        &channel("ch", "Boolean"),
        "sequence Main { receive Rx via ch of Tx as (rx: Boolean) { true }; \
         send Tx via ch as (tx: Boolean) { true }; }",
    );
    let (text, pair, cause) = only(&source);
    assert_eq!(pair, ("invalid_package", Some("definition-cycle")));
    let ProtocolAnchorCause::CausalCycle { nodes, .. } = &cause else {
        panic!("a cycle, got {cause:?}");
    };
    assert_eq!(nodes, &["Rx".to_owned(), "Tx".to_owned()]);
    assert_eq!(located(&text, &cause), "Rx");

    checks(&flow(
        &channel("ch", "Boolean"),
        "parallel Both { branch s send Tx via ch as (tx: Boolean) { true }; \
         branch r receive Rx via ch of s::Tx as (rx: Boolean) { true }; } join all [s, r];",
    ));
}

/// The `await` named `name`, after `after`, with an empty `then` and
/// `timeout`.
fn await_control(name: &str, after: &str) -> String {
    format!(
        "await {name} after {after} using e clock \"c\" within [0,1] \
         match event Seen{name} by R as (seen{}: Boolean) {{ true }}; \
         then sequence Then{name} {{ }} timeout sequence Timeout{name} {{ }}",
        name.to_lowercase()
    )
}

/// FR-218-AC-7: a `repeat` whose body is a `choice` with an attempt in one
/// case and a nested repeat with a feasible skip around an attempt in the other refuses
/// `unsupported_construct`/`declaration-form` at the outer `repeat`; a
/// `repeat` whose body is one `await` with a `timeout` control, or one
/// `parallel` with a `join`, checks.
#[trace("TC-663", "FR-218-AC-7", "FR-884-AC-5")]
#[test]
fn a_skippable_nested_repeat_gives_no_progress() {
    let source = flow(
        "",
        &format!(
            "repeat Outer by R visible () while {{ true }} \
             choice Pick by R visible () {{ \
             case work when {{ true }} {} \
             case more when {{ false }} repeat Inner by R visible () while {{ false }} {} }}",
            attempt("Work"),
            attempt("More")
        ),
    );
    let (text, pair, cause) = only(&source);
    assert_eq!(pair, ("unsupported_construct", Some("declaration-form")));
    assert!(
        matches!(cause, ProtocolAnchorCause::NoProgress { ref repeat, .. } if repeat == "Outer")
    );
    assert_eq!(located(&text, &cause), "Outer");

    checks(&flow(
        "",
        &format!(
            "sequence Main {{ {} repeat Loop by R visible () while {{ true }} {} }}",
            attempt("Start"),
            await_control("Wait", "Start")
        ),
    ));
    checks(&flow(
        "",
        &format!(
            "repeat Loop by R visible () while {{ true }} parallel Both {{ \
             branch a {} branch b {} }} join all [a, b];",
            attempt("A"),
            attempt("B")
        ),
    ));
}

/// An `await` anchored at a later control closes a cycle (FSpec FR-464-AC-9
/// as FR-218 states it), and the `repeat` back edge is not one.
/// FR-218-AC-35 states this cycle and repeat-back-edge pair as its last
/// sentence.
#[trace("TC-663", "FR-218-AC-35", "FR-884-AC-5")]
#[test]
fn an_await_after_a_later_control_is_a_cycle() {
    let source = flow(
        "",
        &format!(
            "sequence Main {{ {} {} }}",
            await_control("Wait", "Later"),
            attempt("Later")
        ),
    );
    let (_, pair, cause) = only(&source);
    assert_eq!(pair, ("invalid_package", Some("definition-cycle")));
    let ProtocolAnchorCause::CausalCycle { nodes, .. } = &cause else {
        panic!("a cycle, got {cause:?}");
    };
    assert!(nodes.contains(&"Wait".to_owned()) && nodes.contains(&"Later".to_owned()));

    let graph = checks(&flow(
        "",
        &format!(
            "repeat Loop by R visible () while {{ true }} {}",
            attempt("Work")
        ),
    ));
    assert!(edges(&graph)
        .iter()
        .any(|edge| edge.kind() == EdgeKind::RepeatBack));
}

/// An `await` after `Start` matching `matched`, with `within` and an empty
/// `then` and `timeout`, in a `Main` sequence after the attempt `Start`.
fn awaiting(members: &str, within: &str, matched: &str) -> String {
    flow(
        members,
        &format!(
            "sequence Main {{ {} await Wait after Start using e clock \"wall\" within {within} \
             match {matched} then sequence Then {{ }} timeout sequence Late {{ }} }}",
            attempt("Start")
        ),
    )
}

/// FSpec FR-466 "Per-operator checks" 2 and 6 and FR-464 "Profiles and
/// laws": an `await` matching an `event` in a closed window checks and
/// records its clock and window; matching a `send` or an `attempt` refuses
/// `unsupported_construct`/`declaration-form` at the `await`, naming the
/// form; an inverted or open `within` refuses `ill_typed`/`type-mismatch`
/// at the interval; a unit selecting no temporal profile refuses
/// `missing_declaration`/`missing-selection` at the `await`, and
/// `MissingProfile` at the undeclared alias the `await` names. The `receive`
/// and `effect` matches FR-218-AC-35 also states are in
/// `an_await_matches_a_receive_and_an_effect_as_it_matches_an_event`.
#[trace("TC-663", "FR-218-AC-35", "FR-884-AC-5")]
#[test]
fn an_await_matches_an_event_in_a_closed_window_under_a_temporal_profile() {
    let event = "event Seen by R as (seen: Boolean) { true };";
    let source = awaiting("", "[2,5]", event);
    let (text, graph) = super::check_refusals(&source);
    let graph = graph.expect("the await checks");
    let protocol = graph
        .checked()
        .protocol("Flow")
        .expect("the checked protocol");
    let await_span = graph.protocol_facts()[0].await_span(0).expect("await span");
    assert!(text[await_span.start..await_span.end].starts_with("await Wait"));
    assert_eq!(
        protocol.awaits(),
        [filament_checked::construct::checked_await(
            node(&source, "Wait", ProtocolNodeKind::Await),
            "Wait".to_owned(),
            "wall".to_owned(),
            filament_checked::construct::checked_deadline(2, 5),
            Some(filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension)
        )]
    );

    let matches = [
        (
            awaiting(
                &channel("ch", "Boolean"),
                "[0,1]",
                "send Out via ch as (sent: Boolean) { true };",
            ),
            "send",
            "Out",
        ),
        (
            awaiting(
                "",
                "[0,1]",
                "attempt Try by R on M::Actor::op contracts [] as (try_it: Boolean) { true };",
            ),
            "attempt",
            "Try",
        ),
    ];
    for (source, expected_form, expected_event) in matches {
        let (text, pair, cause) = only(&source);
        assert_eq!(
            pair,
            ("unsupported_construct", Some("declaration-form")),
            "{expected_form}"
        );
        let ProtocolAnchorCause::AwaitedForm {
            node,
            event,
            form,
            profile,
            ..
        } = &cause
        else {
            panic!("an awaited-form refusal, got {cause:?}");
        };
        assert_eq!(
            (node.as_str(), event.as_str(), *form),
            ("Wait", expected_event, expected_form)
        );
        assert_eq!(
            profile.as_deref(),
            Some("filament.protocol.finite-global/v1")
        );
        assert_eq!(located(&text, &cause), "Wait");
    }

    for (within, upper) in [("[5,1]", Some(1)), ("[0,*]", None)] {
        let (text, pair, cause) = only(&awaiting("", within, event));
        assert_eq!(pair, ("ill_typed", Some("type-mismatch")));
        let ProtocolAnchorCause::AwaitWindow {
            node,
            lower,
            upper: written,
            ..
        } = &cause
        else {
            panic!("a window refusal, got {cause:?}");
        };
        assert_eq!(node, "Wait");
        assert_eq!(*written, upper);
        assert_eq!(*lower, if upper.is_some() { 5 } else { 0 });
        assert_eq!(located(&text, &cause), within);
    }

    // No temporal profile at all: the header drops both temporal aliases.
    let header = HEADER
        .replace("profile t = \"filament.temporal.infinite-trace/v1\";\n", "")
        .replace(
            "profile e = \"filament.temporal.event-position.false-extension/v1\";\n",
            "",
        );
    assert_eq!(
        header.matches("filament.temporal.").count(),
        0,
        "the header selects no temporal profile"
    );
    let (text, assembled) = assemble_with(&header, &source);
    let found = assembled
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
            &crate::check::TestRoute::new().exec(),
        )
        .expect_err("an await under no temporal profile refuses");
    // The protocol profile's emission refusal is not this check's subject.
    let found: Vec<SemanticCheckRefusal> = found
        .into_iter()
        .filter(|refusal| {
            !matches!(
                            refusal.cause.as_ref(),
            crate::check::CheckCause::ProtocolReference(cause)
            if matches!(**cause, crate::check::refusal::ProtocolReferenceCause::NotEmitted { .. })
                        )
        })
        .collect();
    // The unit selects no temporal profile (the original refusal, at the
    // `await`), and the alias `e` the `await` names is not declared.
    let causes = protocol_causes(&found);
    let [missing_alias, missing_selection] = causes[..] else {
        panic!("two refusals: {found:?}");
    };
    assert_eq!(
        (missing_selection.code().as_str(), missing_selection.tag()),
        ("missing_declaration", "missing-selection")
    );
    assert!(matches!(
        missing_selection,
        ProtocolAnchorCause::MissingTemporalProfile { node, .. } if node == "Wait"
    ));
    assert_eq!(located(&text, missing_selection), "Wait");
    assert!(matches!(
        missing_alias,
        ProtocolAnchorCause::MissingProfile { alias, .. } if alias == "e"
    ));
    assert_eq!(
        (missing_alias.code().as_str(), missing_alias.tag()),
        ("missing_declaration", "missing-name")
    );
    assert_eq!(located(&text, missing_alias), "e");
}

/// FR-218-AC-35: the same `await Wait after Start` with `within [2,5]`
/// checks and records the same `Wait` (clock `wall`, window 2 to 5, the
/// selected temporal profile) when it matches a `receive` over a channel
/// of a `send`, and when it matches an `effect` of an `attempt`.
#[trace("TC-663", "FR-218-AC-35", "FR-884-AC-5")]
#[test]
fn an_await_matches_a_receive_and_an_effect_as_it_matches_an_event() {
    let received = flow(
        &channel("ch", "Boolean"),
        &format!(
            "sequence Main {{ {} send Out via ch as (sent: Boolean) {{ true }}; \
             await Wait after Start using e clock \"wall\" within [2,5] \
             match receive Got via ch of Out as (got: Boolean) {{ true }}; \
             then sequence Then {{ }} timeout sequence Late {{ }} }}",
            attempt("Start")
        ),
    );
    let applied = awaiting(
        "",
        "[2,5]",
        "effect Applied of Start as (applied: Boolean) { true };",
    );
    for source in [received, applied] {
        let (text, graph) = super::check_refusals(&source);
        let graph = graph.expect("the await checks");
        let protocol = graph
            .checked()
            .protocol("Flow")
            .expect("the checked protocol");
        let await_span = graph.protocol_facts()[0].await_span(0).expect("await span");
        assert!(text[await_span.start..await_span.end].starts_with("await Wait"));
        assert_eq!(
            protocol.awaits(),
            [filament_checked::construct::checked_await(
                node(&source, "Wait", ProtocolNodeKind::Await),
                "Wait".to_owned(),
                "wall".to_owned(),
                filament_checked::construct::checked_deadline(2, 5),
                Some(
                    filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
                )
            )],
            "{source}"
        );
    }
}

/// FR-218-AC-11: a `send` via a name that is no channel refuses
/// `missing_declaration`/`missing-name` at the name; a `send` or `receive`
/// whose binder type differs from the channel's `carries` type refuses
/// `ill_typed`/`type-mismatch` at the binder type, retaining channel,
/// expected and actual; the same nodes with the channel's type check, and a
/// `receive` via another channel than its `send`'s still refuses as
/// FR-113-AC-7 states.
#[trace("TC-1056", "FR-218-AC-11", "FR-884-AC-5")]
#[test]
fn a_message_names_a_channel_and_carries_its_type() {
    let members = format!("{}\n{}", channel("ch", "Plain"), channel("other", "Plain"));
    let pair = |send: &str, receive: &str| {
        flow(
            &members,
            &format!("parallel Both {{ branch s {send} branch r {receive} }} join all [s, r];"),
        )
    };
    let send = "send Tx via ch as (tx: Plain) { true };";
    let receive = "receive Rx via ch of s::Tx as (rx: Plain) { true };";
    checks(&pair(send, receive));

    let (text, catalog_pair, cause) = only(&flow(
        &members,
        "sequence Main { send Tx via nowhere as (tx: Plain) { true }; }",
    ));
    assert_eq!(catalog_pair, ("missing_declaration", Some("missing-name")));
    let ProtocolAnchorCause::MissingChannel { node, name, .. } = &cause else {
        panic!("a missing channel, got {cause:?}");
    };
    assert_eq!((node.as_str(), name.as_str()), ("Tx", "nowhere"));
    assert_eq!(located(&text, &cause), "nowhere");

    for (send_type, receive_type, at) in [
        ("Boolean", "Plain", "Boolean"),
        ("Plain", "Boolean", "Boolean"),
    ] {
        let (text, pair, cause) = only(&pair(
            &send.replacen("(tx: Plain)", &format!("(tx: {send_type})"), 1),
            &receive.replacen("(rx: Plain)", &format!("(rx: {receive_type})"), 1),
        ));
        assert_eq!(pair, ("ill_typed", Some("type-mismatch")));
        let ProtocolAnchorCause::CarriesMismatch {
            channel,
            expected,
            actual,
            ..
        } = &cause
        else {
            panic!("a carries mismatch, got {cause:?}");
        };
        assert_eq!(channel, "ch");
        assert_ne!(expected, actual);
        assert_eq!(**actual, filament_exact::ValueType::Boolean);
        assert_eq!(located(&text, &cause), at);
    }

    let (_, causes) = causes(&pair(send, &receive.replacen("via ch", "via other", 1)));
    assert!(
        causes
            .iter()
            .any(|cause| matches!(cause, ProtocolAnchorCause::ChannelMismatch { .. })),
        "{causes:?}"
    );
}

/// FR-218 "Choice and repeat decisions", the owner and the constant
/// guards (guards over visible facts are FR-218-AC-17's and AC-19's tests
/// below): a `choice` or `repeat` owned by an
/// undeclared role refuses `missing_declaration`/`missing-name` at the
/// owner; constant guards that both hold refuse
/// `undefined_expression`/`unproved-exhaustiveness` with `duplicate-arm`,
/// guards that both fail with `missing-arm`, each naming the cases; one true
/// and one false check and are recorded.
#[trace("TC-1056", "FR-884-AC-5")]
#[test]
fn a_choice_owner_is_a_role_and_its_constant_guards_partition() {
    let choice = |owner: &str, first: &str, second: &str| {
        flow(
            "",
            &format!(
                "choice Pick by {owner} visible () {{ case yes when {{ {first} }} {} \
                 case no when {{ {second} }} {} }}",
                attempt("Yes"),
                attempt("No")
            ),
        )
    };
    let (text, pair, cause) = only(&choice("Nobody", "true", "false"));
    assert_eq!(pair, ("missing_declaration", Some("missing-name")));
    let ProtocolAnchorCause::NodeRole { node, name, .. } = &cause else {
        panic!("a node role refusal, got {cause:?}");
    };
    assert_eq!((node.as_str(), name.as_str()), ("Pick", "Nobody"));
    assert_eq!(located(&text, &cause), "Nobody");

    let repeat = flow(
        "",
        &format!(
            "repeat Loop by Nobody visible () while {{ true }} {}",
            attempt("Work")
        ),
    );
    let (_, _, cause) = only(&repeat);
    assert!(matches!(cause, ProtocolAnchorCause::NodeRole { node, .. } if node == "Loop"));

    for (first, second, failed, cases) in [
        (
            "true",
            "not false",
            ArmFault::DuplicateArm,
            vec!["yes", "no"],
        ),
        ("false", "not true", ArmFault::MissingArm, vec!["yes", "no"]),
    ] {
        let (text, pair, cause) = only(&choice("R", first, second));
        assert_eq!(
            pair,
            ("undefined_expression", Some("unproved-exhaustiveness"))
        );
        let ProtocolAnchorCause::Exhaustiveness {
            choice,
            cases: found,
            failed: faults,
            ..
        } = &cause
        else {
            panic!("an exhaustiveness refusal, got {cause:?}");
        };
        assert_eq!(choice, "Pick");
        assert_eq!(faults.iter().copied().collect::<Vec<_>>(), [failed]);
        assert_eq!(found, &cases);
        assert_eq!(located(&text, &cause), "choice Pick by R");
    }

    let graph = checks(&choice("S", "true and true", "false"));
    let [checked] = graph
        .checked()
        .protocol("Flow")
        .expect("checked")
        .slots()
        .choices()
    else {
        panic!("one checked choice");
    };
    assert_eq!(checked.owner(), 1);
    let names: Vec<&str> = checked.cases().iter().map(|case| case.name()).collect();
    assert_eq!(names, ["yes", "no"]);
}

/// FR-218 "Constructs": an `event` or `commit` written `by` an undeclared
/// role refuses `missing_declaration`/`missing-name` at the role, and a
/// `check` written `using` a name that is no profile selection refuses as a
/// protocol's `using` does.
#[trace("TC-663")]
#[test]
fn a_node_role_and_a_check_profile_resolve() {
    for (node_text, name) in [
        ("event Seen by Nobody as (seen: Boolean) { true };", "Seen"),
        ("commit Done by Nobody as (done: Boolean) { true };", "Done"),
    ] {
        let source = flow("", &format!("sequence Main {{ {node_text} }}"));
        let (text, pair, cause) = only(&source);
        assert_eq!(pair, ("missing_declaration", Some("missing-name")));
        assert!(matches!(cause, ProtocolAnchorCause::NodeRole { ref node, .. } if node == name));
        assert_eq!(located(&text, &cause), "Nobody");
    }
    let source = flow("", "sequence Main { check Fine using nothing { true }; }");
    let (text, pair, cause) = only(&source);
    assert_eq!(pair, ("missing_declaration", Some("missing-name")));
    assert!(matches!(cause, ProtocolAnchorCause::MissingProfile { .. }));
    assert_eq!(located(&text, &cause), "nothing");
    checks(&flow("", "sequence Main { check Fine using v { true }; }"));
}

/// A `send Tx` via `ch` to `S` and its `receive Rx`, then `decision`: the
/// receive's record `rx` is a fact of `S`, the channel's `to` role.
fn received(decision: &str) -> String {
    flow(
        &channel("ch", "Plain"),
        &format!(
            "sequence Main {{ send Tx via ch as (tx: Plain) {{ true }}; \
             receive Rx via ch of Tx as (rx: Plain) {{ true }}; {decision} }}"
        ),
    )
}

/// A two-case `choice Pick` by `owner` over `visible`, with the two guards.
fn pick(owner: &str, visible: &str, yes: &str, no: &str) -> String {
    format!(
        "choice Pick by {owner} visible ({visible}) {{ \
         case yes when {{ {yes} }} sequence Yes {{ }} \
         case no when {{ {no} }} sequence No {{ }} }}"
    )
}

/// The refusals of `source`, each as its cause and the text at its span.
fn located_causes(source: &str) -> Vec<(ProtocolAnchorCause, String)> {
    let (text, causes) = causes(source);
    causes
        .into_iter()
        .map(|cause| {
            let at = located(&text, &cause).to_owned();
            (cause, at)
        })
        .collect()
}

/// FR-218-AC-17: a `choice` owned by an undeclared role refuses
/// `missing-name` at the owner (above); an owner that is the channel's `to`
/// role decides on its `receive` record's Boolean field listed individually
/// in `visible`; the other role, a `send`, `effect` or `commit` record, the
/// protocol's activation binder, an unlisted fact and a fact reachable only
/// inside a composite entry each refuse `wrong_snapshot`/
/// `wrong-observation` at the read, retaining node, owner, read and reason;
/// a `finish` record read by a decision, and a read that is out of scope and
/// also unlisted, refuse `missing_declaration`/`missing-name` as
/// out-of-scope reads only;
/// a discarded `let` that reads a fact still needs the fact listed; a read
/// of the `over` input refuses `ill_typed`/`operator-ineligible` at the read,
/// naming the guard; a read of a protocol capture checks without listing.
#[trace(
    "TC-1056",
    "FR-218-AC-17",
    "FR-218-AC-18",
    "FR-884-AC-1",
    "FR-884-AC-5",
    "FR-513-AC-12"
)]
#[test]
fn a_decision_reads_only_listed_facts_of_its_owner() {
    let graph = checks(&received(&pick(
        "S",
        "rx.ready",
        "rx.ready",
        "not rx.ready",
    )));
    let [choice] = graph
        .checked()
        .protocol("Flow")
        .expect("checked")
        .slots()
        .choices()
    else {
        panic!("one checked choice");
    };
    assert_eq!((choice.owner(), choice.visible().len()), (1, 1));

    let observed = |expected_owner: &str,
                    source: &str|
     -> Vec<(String, Option<String>, ObservationReason, String)> {
        located_causes(source)
            .into_iter()
            .map(|(cause, at)| match cause {
                ProtocolAnchorCause::WrongObservation {
                    node,
                    owner,
                    binder,
                    field,
                    reason,
                    ..
                } => {
                    assert_eq!(node, "Pick");
                    assert_eq!(owner, expected_owner);
                    (binder, field, reason, at)
                }
                other => panic!("a wrong observation, got {other:?}"),
            })
            .collect()
    };
    let read = |binder: &str, reason, at: &str| {
        (
            binder.to_owned(),
            Some("ready".to_owned()),
            reason,
            at.to_owned(),
        )
    };
    assert_eq!(
        observed(
            "R",
            &received(&pick("R", "rx.ready", "rx.ready", "not rx.ready"))
        ),
        vec![read("rx", ObservationReason::OtherRole, "rx.ready"); 3]
    );
    assert_eq!(
        observed(
            "S",
            &received(&pick("S", "tx.ready", "tx.ready", "not tx.ready"))
        ),
        vec![read("tx", ObservationReason::IneligibleKind, "tx.ready"); 3]
    );
    assert_eq!(
        observed("S", &received(&pick("S", "", "rx.ready", "not rx.ready"))),
        [
            read("rx", ObservationReason::Unlisted, "rx.ready"),
            read("rx", ObservationReason::Unlisted, "rx.ready"),
        ]
    );
    assert_eq!(
        observed(
            "S",
            &received(&pick(
                "S",
                "rx.ready and rx.done",
                "rx.ready",
                "not rx.ready"
            ))
        ),
        [
            read("rx", ObservationReason::Unlisted, "rx.ready"),
            read("rx", ObservationReason::Unlisted, "rx.ready"),
        ]
    );
    assert_eq!(
        observed(
            "S",
            &received(&pick("S", "", "let unused = rx.ready in true", "false"))
        ),
        [read("rx", ObservationReason::Unlisted, "rx.ready")]
    );
    assert_eq!(
        observed("S", &received(&pick("S", "", "true or rx.ready", "false"))),
        [read("rx", ObservationReason::Unlisted, "rx.ready")],
        "a short-circuited operand still has to be listed"
    );
    assert_eq!(
        observed("R", &received(&pick("R", "", "true or rx.ready", "false"))),
        [read("rx", ObservationReason::OtherRole, "rx.ready")],
        "a short-circuited operand cannot read another role's fact"
    );
    let skipped_sibling_binder = flow(
        &channel("ch", "Plain"),
        "parallel Both { \
         branch left sequence Left { event Early by R as (rx: Plain) { true }; } \
         branch right sequence Right { send Tx via ch as (tx: Plain) { true }; \
         receive Rx via ch of Tx as (incoming: Plain) { true }; \
         choice Pick by S visible () { case yes when { true or rx.ready } sequence Yes { } \
         case no when { false } sequence No { } } } } join all [left, right];",
    );
    let sibling_refusals = located_causes(&skipped_sibling_binder);
    assert!(
        sibling_refusals.iter().any(|(cause, at)| {
            at == "rx" && matches!(cause,
                ProtocolAnchorCause::SlotClause { cause, .. }
                    if matches!(cause.as_ref(), crate::check::CheckCause::MissingName(name) if name == "rx"))
        }),
        "a sibling branch binder in a skipped guard operand is refused: {sibling_refusals:?}"
    );

    let same_spelled_other_owner = flow(
        &channel("ch", "Plain"),
        "parallel Both { \
         branch left sequence Left { event Early by R as (rx: Plain) { true }; } \
         branch right sequence Right { send Tx via ch as (tx: Plain) { true }; \
         receive Rx via ch of Tx as (rx: Plain) { true }; \
         choice Pick by R visible () { case yes when { true or rx.ready } sequence Yes { } \
         case no when { false } sequence No { } } } } join all [left, right];",
    );
    let same_name_refusals = located_causes(&same_spelled_other_owner);
    assert!(
        same_name_refusals.iter().any(|(cause, at)| {
            at == "rx" && matches!(cause, ProtocolAnchorCause::Shadow { name, .. } if name == "rx")
        }),
        "the duplicate same-spelled binder is refused before guard checking: {same_name_refusals:?}"
    );
    let right_binder = same_spelled_other_owner
        .rfind("rx: Plain")
        .expect("the receive in the right branch declares rx")
        + HEADER.len();
    assert!(
        same_name_refusals.iter().any(|(cause, _)| {
            matches!(cause,
                ProtocolAnchorCause::Shadow {
                    name,
                    shadowed: crate::check::refusal::ShadowedDeclaration::Binder(_),
                    span,
                } if name == "rx" && span.start == right_binder)
        }),
        "the later right-branch binder owns the shadow refusal: {same_name_refusals:?}"
    );
    assert!(
        !same_name_refusals.iter().any(|(cause, at)| {
            at == "true"
                && matches!(cause,
                    ProtocolAnchorCause::SlotClause {
                        node,
                        slot: SlotKind::Finish,
                        cause,
                        ..
                    } if node == "End"
                        && matches!(cause.as_ref(), crate::check::CheckCause::AmbiguousName { name, .. } if name == "rx"))
        }),
        "a literal finish predicate does not carry the duplicate-name refusal: {same_name_refusals:?}"
    );
    for (binder, node) in [
        (
            "applied",
            format!(
                "{} effect Applied of Did as (applied: Plain) {{ true }};",
                attempt("Did")
            ),
        ),
        (
            "done_",
            "commit Done by R as (done_: Plain) { true };".to_owned(),
        ),
    ] {
        let source = flow(
            "",
            &format!(
                "sequence Main {{ {node} {} }}",
                pick(
                    "R",
                    &format!("{binder}.ready"),
                    &format!("{binder}.ready"),
                    &format!("not {binder}.ready")
                )
            ),
        );
        assert_eq!(
            observed("R", &source),
            vec![
                read(
                    binder,
                    ObservationReason::IneligibleKind,
                    &format!("{binder}.ready")
                );
                3
            ]
        );
        let skipped = flow(
            "",
            &format!(
                "sequence Main {{ {node} {} }}",
                pick("R", "", &format!("true or {binder}.ready"), "false")
            ),
        );
        assert_eq!(
            observed("R", &skipped),
            [read(
                binder,
                ObservationReason::IneligibleKind,
                &format!("{binder}.ready")
            )],
            "a short-circuited effect/commit binder remains ineligible"
        );
    }
    let activated = flow("", &pick("R", "tick.ready", "tick.ready", "not tick.ready")).replacen(
        "on origin",
        "on each (tick: Plain)",
        1,
    );
    assert_eq!(
        observed("R", &activated),
        vec![read("tick", ObservationReason::IneligibleKind, "tick.ready"); 3]
    );

    let over = located_causes(&received(&pick("S", "", "input.ready", "not input.ready")));
    let [(ProtocolAnchorCause::SlotModelState { node, slot, .. }, at), _] = over.as_slice() else {
        panic!("two model-state refusals, got {over:?}");
    };
    assert_eq!(
        (node.as_str(), *slot, at.as_str()),
        ("Pick", SlotKind::Guard, "input.ready")
    );

    // A `finish` record, and a read both out of scope and unlisted, refuse
    // only as out-of-scope reads: the scope refusal precedes the
    // decision-fact refusal, so no wrong observation is reported (TC-1056
    // rows 49 and 50).
    let unscoped = |source: &str, binder: &str| {
        let found = located_causes(source);
        assert!(!found.is_empty(), "{source}: refuses");
        for (cause, at) in &found {
            let ProtocolAnchorCause::SlotClause { cause: inner, .. } = cause else {
                panic!("an out-of-scope read, got {cause:?}");
            };
            assert_eq!(
                (cause.code().as_str(), cause.tag()),
                ("missing_declaration", "missing-name")
            );
            assert!(
                matches!(inner.as_ref(), crate::check::CheckCause::MissingName(name) if name == binder),
                "{inner:?}"
            );
            assert_eq!(at, binder);
        }
    };
    unscoped(
        &flow("", &pick("R", "outcome", "outcome", "not outcome")),
        "outcome",
    );
    unscoped(
        &flow(
            &channel("ch", "Plain"),
            &format!(
                "parallel Both {{ branch left sequence Left {{ send Tx via ch as (tx: Plain) \
                 {{ true }}; receive Rx via ch of Tx as (rx: Plain) {{ true }}; }} \
                 branch right {} }} join all [left, right];",
                pick("S", "true and true", "rx.ready", "not rx.ready")
            ),
        ),
        "rx",
    );

    let captured = received(&pick("S", "", "kept", "not kept")).replacen(
        "role R on",
        "capture kept: Boolean = input.ready;\nrole R on",
        1,
    );
    checks(&captured);
}

/// FR-218-AC-18: a sibling branch's record before its join, an optional
/// choice branch's record and an `await` match read after the `await` refuse
/// `missing_declaration`/`missing-name` at every original use, retaining
/// `name`.
#[trace("TC-1056", "FR-218-AC-18", "FR-884-AC-5")]
#[test]
fn a_record_outside_its_scope_is_an_unresolved_name() {
    let reader = |binder: &str| {
        pick(
            "R",
            &format!("{binder}.ready"),
            &format!("{binder}.ready"),
            &format!("not {binder}.ready"),
        )
    };
    let event =
        |name: &str, binder: &str| format!("event {name} by R as ({binder}: Plain) {{ true }};");
    let cases = [
        (
            "sibling",
            format!(
                "parallel Both {{ branch a {} branch b {} }} join all [a, b];",
                event("Early", "early"),
                reader("early")
            ),
        ),
        (
            "optional",
            format!(
                "sequence Main {{ choice Maybe by R visible () {{ \
                 case filled when {{ true }} {} case vacant when {{ false }} sequence Skip {{ }} }} {} }}",
                event("Early", "early"),
                reader("early")
            ),
        ),
        (
            "await",
            format!(
                "sequence Main {{ {} await Wait after Start using e clock \"c\" within [0,1] \
                 match {} then sequence Then {{ }} timeout sequence Timeout {{ }} {} }}",
                attempt("Start"),
                event("Early", "early"),
                reader("early")
            ),
        ),
    ];
    for (case, run) in cases {
        let found = located_causes(&flow("", &run));
        let reads: Vec<(&str, &str)> = found
            .iter()
            .map(|(refused, at)| match refused {
                ProtocolAnchorCause::SlotClause { cause, .. } => {
                    assert_eq!(
                        (refused.code().as_str(), refused.tag()),
                        ("missing_declaration", "missing-name"),
                        "{case}"
                    );
                    let crate::check::CheckCause::MissingName(name) = cause.as_ref() else {
                        panic!("{case}: a missing name, got {cause:?}");
                    };
                    (name.as_str(), at.as_str())
                }
                other => panic!("{case}: a slot refusal, got {other:?}"),
            })
            .collect();
        assert_eq!(reads, vec![("early", "early"); 3], "{case}");
    }
    // The same reads where the record is readable check: after an
    // all-branch join, and on the `await`'s `then` path.
    checks(&flow(
        "",
        &format!(
            "sequence Main {{ parallel Both {{ branch a {} branch b sequence B {{ }} }} \
             join all [a, b]; {} }}",
            event("Early", "early"),
            reader("early")
        ),
    ));
}

/// FR-218-AC-33: a repeat's own visible clause and guard read the body
/// binder from the most recently completed iteration; its guard makes it a
/// post-test repeat. A guard that reads no body binder remains pre-test.
#[trace("TC-1268", "FR-218-AC-33", "FR-884-AC-5")]
#[test]
fn repeat_decisions_read_the_latest_body_output_and_classify_the_guard() {
    let source = flow(
        "",
        "repeat Loop by R visible (early.ready) while { early.ready } \
         parallel Body { branch a sequence A { \
         event Early by R as (early: Plain) { true }; } \
         branch b sequence B { } } join all [a, b];",
    );
    let graph = checks(&source);
    let checked = graph.checked().protocol("Flow").expect("checked protocol");
    let repeat = checked.slots().repeats().first().expect("checked repeat");
    assert!(repeat.post_test());
    let readers = checked
        .slots()
        .scopes()
        .readers()
        .iter()
        .find(|(binder, _)| binder == "early")
        .expect("the repeat binder readers");
    assert_eq!(readers.1, [repeat.node()]);

    let pre_test = flow(
        "",
        &format!(
            "repeat Loop by R visible () max 1 while {{ true }} {} exhausted sequence Done {{ }}",
            attempt("Work")
        ),
    );
    let graph = checks(&pre_test);
    assert!(!graph
        .checked()
        .protocol("Flow")
        .expect("checked protocol")
        .slots()
        .repeats()[0]
        .post_test());

    // A guard that reads a binder readable at the repeat's entry, not one
    // its body declares, is pre-test (SR-1737002 FND-001): its `max 0` is
    // admitted.
    let entry_guard = flow(
        "",
        &format!(
            "sequence Main {{ {} repeat Loop by R visible (start) max 0 while {{ not start }} \
             {} exhausted sequence Done {{ }} }}",
            attempt("Start"),
            attempt("Work")
        ),
    );
    let graph = checks(&entry_guard);
    assert!(!graph
        .checked()
        .protocol("Flow")
        .expect("checked protocol")
        .slots()
        .repeats()[0]
        .post_test());

    let max_zero = flow(
        "",
        &format!(
            "repeat Loop by R visible () max 0 while {{ work }} {} exhausted sequence Done {{ }}",
            attempt("Work")
        ),
    );
    let (_, pair, cause) = only(&max_zero);
    assert_eq!(pair, ("invalid_package", Some("invalid-value")));
    assert!(matches!(
        cause,
        ProtocolAnchorCause::RepeatMaxConflict { .. }
    ));
}

/// FR-218-AC-19: over two visible facts, guards that leave both facts true
/// uncovered, that overlap on both true, that read one fact alone, and
/// constant guards `true`/`not false` or `false`/`not true` each refuse
/// `undefined_expression`/`unproved-exhaustiveness` at the choice, retaining
/// `failed` and the case names; complementary guards over the individually
/// listed facts check.
#[trace("TC-1056", "FR-218-AC-19", "FR-884-AC-5")]
#[test]
fn guards_partition_the_visible_facts() {
    let facts = "rx.ready, rx.done";
    for (yes, no, failed) in [
        (
            "rx.ready and not rx.done",
            "not rx.ready",
            vec![ArmFault::MissingArm],
        ),
        (
            "rx.ready",
            "rx.done or not rx.ready",
            vec![ArmFault::DuplicateArm],
        ),
        (
            "rx.ready",
            "rx.ready and rx.done",
            vec![ArmFault::MissingArm, ArmFault::DuplicateArm],
        ),
        ("true", "not false", vec![ArmFault::DuplicateArm]),
        ("false", "not true", vec![ArmFault::MissingArm]),
    ] {
        let source = received(&pick("S", facts, yes, no));
        let (text, pair, cause) = only(&source);
        assert_eq!(
            pair,
            ("undefined_expression", Some("unproved-exhaustiveness")),
            "{yes} / {no}"
        );
        let ProtocolAnchorCause::Exhaustiveness {
            choice,
            cases,
            failed: found,
            ..
        } = &cause
        else {
            panic!("an exhaustiveness refusal, got {cause:?}");
        };
        assert_eq!(choice, "Pick");
        assert_eq!(
            found.iter().copied().collect::<Vec<_>>(),
            failed,
            "{yes} / {no}"
        );
        assert_eq!(cases, &["yes".to_owned(), "no".to_owned()], "{yes} / {no}");
        assert_eq!(located(&text, &cause), "choice Pick by S");
    }
    checks(&received(&pick(
        "S",
        facts,
        "rx.ready and rx.done",
        "not (rx.ready and rx.done)",
    )));
}

/// FR-218 "Scopes", the reader set (FR-218-AC-3 is not claimed: its
/// replicated-role region is not checked yet): in `Fill` with a `check`
/// after the join that reads `a`, the checked clause records that `check`
/// as `a`'s only reader, and a node in branch `right` that reads `a` refuses
/// as an unresolved name.
#[trace("TC-663")]
#[test]
fn a_binder_records_the_nodes_that_read_it() {
    let fill = |right: &str| {
        flow(
            "",
            &format!(
                "sequence Main {{ parallel Both {{ branch left {} branch right {right} }} \
                 join all [left, right]; check Read using v {{ a }}; }}",
                attempt("A")
            ),
        )
    };
    let source = fill(&attempt("B"));
    let graph = checks(&source);
    let readers = &graph
        .checked()
        .protocol("Flow")
        .expect("checked")
        .slots()
        .scopes()
        .readers();
    let a = readers
        .iter()
        .find(|(binder, _)| binder == "a")
        .expect("a's readers");
    assert_eq!(a.1, [node(&source, "Read", ProtocolNodeKind::Check)]);

    let found = located_causes(&fill(
        "attempt B by R on M::Actor::op contracts [] as (b: Boolean) { a };",
    ));
    let [(ProtocolAnchorCause::SlotClause { node, cause, .. }, at)] = found.as_slice() else {
        panic!("one slot refusal, got {found:?}");
    };
    assert_eq!(node, "B");
    assert!(matches!(cause.as_ref(), crate::check::CheckCause::MissingName(name) if name == "a"));
    assert_eq!(at, "a");
}
