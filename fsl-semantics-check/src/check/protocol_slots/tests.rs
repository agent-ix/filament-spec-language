// SPDX-License-Identifier: AGPL-3.0-or-later
//! The C1b3 protocol members over fixture R of the protocol obligation
//! tests (FR-211, FR-218): the `terminal when` predicate, replicated roles
//! and the binder reader sets with the `scope` region.

use filament_exact::{IllTypedCause, ValueType};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_forms::build_unit;
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;

use super::{CheckedLifetime, CheckedTerminalMember};
use crate::check::refusal::{ProtocolAnchorCause, ProtocolReferenceCause, SlotKind};
use crate::check::{CheckCause, PackageDeclarations, SemanticCheckRefusal, SourceCheckedGraph};
use filament_checked::model::protocol::ProtocolNodeId;

mod fixture {
    use crate as semantics;
    include!("../../../tests/fixtures/protocol_obligations.rs");
}
use fixture::{obligation_model_with, HEADER};

/// ADR-027 §7's `Fill` over `k: M::Node`, activated `activation`, with
/// `members` written before `run`.
fn fill(activation: &str, members: &str) -> String {
    format!(
        "{HEADER}protocol Fill using p over (k: M::Node) {activation} {{\n\
         capture start: M::Total = k.total;\n\
         role w on M::Node;\n\
         {members}\n\
         run sequence Main {{\n\
         parallel Both {{\n\
         branch left attempt A by w on M::Node::step contracts [] as (a: M::Flag) {{ true }};\n\
         branch right attempt B by w on M::Node::step contracts [] as (b: M::Flag) {{ true }};\n\
         }} join all [left, right];\n\
         }}\n\
         finish Done as (d: M::Receipt) {{ true }};\n\
         }}\n"
    )
}

const ORIGIN: &str = "on origin";
const EACH: &str = "on each (opened: M::Tick) when (opened.ready)";

/// Fixture R with the populations `nodes` of its `Node`s and `jobs` of a
/// second object type `Job`.
fn obligation_model() -> crate::model::intake::SelectedModel {
    use crate::model::domain_package::{
        DomainPackageRecord, Extent, ObjectTypeRecord, PopulationRecord,
    };
    use filament_checked::key::DeclarationKey;
    let key = |name: &str| DeclarationKey {
        package: "example/protocol-obligations".to_owned(),
        node: format!("ix://example/protocol-obligations/{name}"),
    };
    let population = |name: &str, member: &str| {
        DomainPackageRecord::Population(PopulationRecord {
            key: key(name),
            member_types: vec![key(member)],
            extent: Extent::Closed,
            symmetric: false,
        })
    };
    obligation_model_with(vec![
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key("Job"),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        }),
        population("nodes", "Node"),
        population("jobs", "Job"),
    ])
}

fn assembled(text: &str) -> PackageDeclarations {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![obligation_model()],
        Vec::new(),
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    .unwrap_or_else(|refusal| panic!("{text}: the assembler refuses: {refusal:?}"))
}

fn check(text: &str) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    assembled(text).check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::check::test_support::ZeroRewardEvaluator,
    )
}

/// The checked graph of `text`, which must raise no refusal other than an
/// emission refusal (`NotEmitted`): these tests read the S3 check of the
/// protocol's slots, and what the lowering stage emits is its own contract.
fn checks(text: &str) -> SourceCheckedGraph {
    let graph = assembled(text)
        .check_with_protocol_results(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{text}: {refusals:?}"));
    let refusals: Vec<&SemanticCheckRefusal> = graph
        .protocol_refusals()
        .iter()
        .flat_map(|result| result.refusals.iter())
        .filter(|refusal| {
            !matches!(
                refusal.cause.as_ref(),
                CheckCause::ProtocolReference(cause)
                    if matches!(**cause, ProtocolReferenceCause::NotEmitted { .. })
            )
        })
        .collect();
    assert!(refusals.is_empty(), "{text}: {refusals:?}");
    graph
}

/// The one refusal's cause, its catalog pair and the text at its span.
fn only(text: &str) -> (AnchorRefusal, (&'static str, Option<&'static str>), &str) {
    let refusals = check(text).map(|_| ()).expect_err("the protocol refuses");
    if refusals.len() != 1 {
        panic!("{text}: one refusal, got {refusals:?}");
    }
    let refusal = refusals.into_iter().next().expect("one refusal");
    let CheckCause::ProtocolAnchor(cause) = refusal.cause.as_ref() else {
        panic!("a protocol cause, got {refusal:?}");
    };
    let span = cause.span();
    let pair = (refusal.cause.code().as_str(), refusal.cause.cause());
    (AnchorRefusal(refusal), pair, &text[span.start..span.end])
}

#[derive(Debug)]
struct AnchorRefusal(SemanticCheckRefusal);

impl std::ops::Deref for AnchorRefusal {
    type Target = ProtocolAnchorCause;

    fn deref(&self) -> &Self::Target {
        let CheckCause::ProtocolAnchor(cause) = self.0.cause.as_ref() else {
            unreachable!("the owned refusal is a protocol anchor")
        };
        cause
    }
}

fn terminal(graph: &SourceCheckedGraph) -> &CheckedTerminalMember {
    graph
        .checked()
        .protocol("Fill")
        .expect("the checked protocol")
        .terminal()
}

fn decision(construct: &str, visible: &str) -> String {
    let control = match construct {
        "choice" => format!(
            "choice Decide by w visible ({visible}) {{ \
             case yes when {{ got.ready }} check A using v {{ true }}; \
             case no when {{ not got.ready }} check B using v {{ true }}; }}"
        ),
        "repeat" => format!(
            "repeat Again by w visible ({visible}) max 1 while {{ got.ready }} \
             sequence Body {{ event Tick by w as (tick: M::Flag) {{ true }}; }} \
             exhausted sequence Exhausted {{ }}"
        ),
        other => panic!("unknown decision construct: {other}"),
    };
    format!(
        "{HEADER}protocol Decisions using p over (k: M::Node) on origin {{\n\
         capture lim: M::Total = k.total;\nrole w on M::Node;\n\
         run sequence Main {{ event Got by w as (got: M::Flag) {{ true }};\
         {control}\n}}\nfinish Done as (d: M::Receipt) {{ true }};\n}}\n"
    )
}

/// FR-218-AC-34 (TC-1056 rows 52–53): S3 refuses a bare literal and a bare
/// capture at the visible entry for both decision constructs, while a
/// composite entry containing the same literal/capture remains admissible.
#[trace("TC-1056", "FR-218-AC-34")]
#[test]
fn visible_entries_are_expressions_for_choices_and_repeats() {
    for (construct, entry, expected) in [
        ("choice", "true", "true"),
        ("choice", "lim", "lim"),
        ("repeat", "true", "true"),
        ("repeat", "lim", "lim"),
    ] {
        let text = decision(construct, &format!("got.ready, {entry}"));
        let (cause, pair, at) = only(&text);
        assert_eq!(pair, ("ill_typed", Some("operator-ineligible")));
        assert_eq!(at, expected, "{construct} visible entry {entry}");
        let ProtocolAnchorCause::SlotClause {
            node, slot, cause, ..
        } = &*cause
        else {
            panic!("a visible slot refusal, got {cause:?}");
        };
        assert_eq!(
            (node.as_str(), slot),
            (
                if construct == "choice" {
                    "Decide"
                } else {
                    "Again"
                },
                &SlotKind::Visible
            )
        );
        assert!(matches!(
            cause.as_ref(),
            CheckCause::IllTyped(IllTypedCause::OperatorIneligible)
        ));
    }

    for construct in ["choice", "repeat"] {
        let graph = checks(&decision(construct, "got.ready, true and lim >= 0"));
        let checked = graph
            .checked()
            .protocol("Decisions")
            .expect("checked protocol");
        let visible = match construct {
            "choice" => &checked.slots().choices()[0].visible(),
            "repeat" => &checked.slots().repeats()[0].visible(),
            _ => unreachable!(),
        };
        assert_eq!(visible.len(), 2, "{construct} retains two entries");
        assert_eq!(
            visible[0].root().value_type(),
            &ValueType::Boolean,
            "the individually visible decision fact remains checked"
        );
        assert_eq!(
            visible[1].root().value_type(),
            &ValueType::Boolean,
            "the composite entry containing a literal and capture is checked"
        );
    }
}

/// FR-211 "The `terminal` member" (FR-211-AC-1's checking half; its
/// package-identity half waits on FR-383's emission of the member): `Fill`
/// checks with no `terminal` member, with `terminal when` a Boolean
/// predicate over `k`'s field and with `terminal any`, and records each.
/// A predicate that reads binder `a` refuses `missing_declaration`/
/// `missing-name` at the read, as FR-104 refuses a non-state read in an
/// invariant, and a non-Boolean predicate refuses `non-boolean-root`.
#[trace("TC-656")]
#[test]
fn a_terminal_predicate_reads_the_model_observation_and_the_captures() {
    assert!(matches!(
        terminal(&checks(&fill(ORIGIN, ""))),
        CheckedTerminalMember::None
    ));
    assert!(matches!(
        terminal(&checks(&fill(ORIGIN, "terminal any;"))),
        CheckedTerminalMember::Any
    ));
    let graph = checks(&fill(
        ORIGIN,
        "terminal when { k.total = 1 and start >= 0 };",
    ));
    let CheckedTerminalMember::When { predicate, .. } = terminal(&graph) else {
        panic!("a `when` member");
    };
    assert_eq!(predicate.root().value_type(), &ValueType::Boolean);

    let text = fill(ORIGIN, "terminal when { a.ready };");
    let (cause, pair, at) = only(&text);
    assert_eq!(pair, ("missing_declaration", Some("missing-name")));
    let ProtocolAnchorCause::SlotClause {
        node, slot, cause, ..
    } = &*cause
    else {
        panic!("a slot refusal, got {cause:?}");
    };
    assert_eq!((node.as_str(), *slot), ("Fill", SlotKind::Terminal));
    assert!(matches!(cause.as_ref(), CheckCause::MissingName(name) if name == "a"));
    assert_eq!(at, "a");

    let (cause, pair, _) = only(&fill(ORIGIN, "terminal when { k.total };"));
    assert_eq!(pair, ("ill_typed", Some("non-boolean-root")));
    assert!(matches!(
        &*cause,
        ProtocolAnchorCause::SlotClause {
            slot: SlotKind::Terminal,
            ..
        }
    ));
}

/// FSpec FR-429 "The `terminal` member": under `activation on each` the
/// predicate has no instance binder, so a read of a protocol capture or of
/// the activation binder refuses `missing_declaration`/`missing-name` at the
/// read; the `over` input is still read.
#[trace("TC-656")]
#[test]
fn an_on_each_terminal_predicate_reads_no_capture_and_no_activation_binder() {
    checks(&fill(EACH, "terminal when { k.total = 1 };"));
    for (read, name) in [("start >= 0", "start"), ("opened.ready", "opened")] {
        let text = fill(EACH, &format!("terminal when {{ {read} }};"));
        let (cause, pair, at) = only(&text);
        assert_eq!(
            pair,
            ("missing_declaration", Some("missing-name")),
            "{read}"
        );
        let ProtocolAnchorCause::SlotClause { cause, .. } = &*cause else {
            panic!("a slot refusal, got {cause:?}");
        };
        assert!(matches!(cause.as_ref(), CheckCause::MissingName(found) if found == name));
        assert_eq!(at, name);
    }
}

/// FR-208-AC-1's protocol over fixture R: a replicated role `r` drawn from
/// `nodes`, with `lifetime`, and an `event Work by r` inside `sequence S`,
/// followed by a `check` outside it.
fn workers(lifetime: &str) -> String {
    format!(
        "{HEADER}protocol Workers using p over (k: M::Node) on origin {{\n\
         capture start: M::Total = k.total;\n\
         role w on M::Node;\n\
         role r each M::Node from nodes max 1 lifetime {lifetime};\n\
         run sequence Main {{\n\
         sequence S {{ event Work by r as (worked: M::Flag) {{ true }}; }}\n\
         check After using v {{ true }};\n\
         }}\n\
         finish Done as (d: M::Receipt) {{ true }};\n\
         }}\n"
    )
}

/// The id of the node `name` of the one protocol `text` declares.
fn node_id(text: &str, name: &str) -> ProtocolNodeId {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    let assembled = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![obligation_model()],
        Vec::new(),
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    .expect("the assembler admits the unit");
    let index = assembled.protocols[0]
        .declarations
        .iter()
        .position(|declaration| declaration.name.name == name)
        .unwrap_or_else(|| panic!("a node {name}"));
    ProtocolNodeId::new(index)
}

/// FR-218 "Scopes" and FSpec FR-465 "Role": FR-208-AC-1's replicated role
/// checks with each lifetime and records its population, maximum and
/// lifetime; its `until(p)` is a Boolean over `C0` and the role's own
/// binder, typed `Reference` to its object type, so a read of the instance
/// and of the `over` input checks, a read of a `run`-tree binder refuses
/// `missing_declaration`/`missing-name` at the read and a non-Boolean
/// predicate `non-boolean-root`; `max 0` refuses `ill_typed`/`type-mismatch`
/// at the maximum.
#[trace("TC-653")]
#[test]
fn a_replicated_role_records_its_population_maximum_and_lifetime() {
    let graph = checks(&workers("until(r.total > 0 and k.total >= start)"));
    let protocol = graph.checked().protocol("Workers").expect("checked");
    let [role] = protocol.slots().replicated_roles() else {
        panic!("one replicated role");
    };
    assert_eq!(
        (role.role(), role.population().node.as_str(), role.max()),
        (1, "ix://example/protocol-obligations/nodes", 1)
    );
    let CheckedLifetime::Until {
        predicate: until, ..
    } = &role.lifetime()
    else {
        panic!("an until lifetime, got {:?}", role.lifetime());
    };
    assert_eq!(until.root().value_type(), &ValueType::Boolean);
    let graph = checks(&workers("workflow"));
    assert!(matches!(
        graph
            .checked()
            .protocol("Workers")
            .expect("checked")
            .slots()
            .replicated_roles()[0]
            .lifetime(),
        CheckedLifetime::Workflow
    ));

    let text = workers("until(worked.ready)");
    let (cause, pair, at) = only(&text);
    assert_eq!(pair, ("missing_declaration", Some("missing-name")));
    let ProtocolAnchorCause::SlotClause {
        node, slot, cause, ..
    } = &*cause
    else {
        panic!("a slot refusal, got {cause:?}");
    };
    assert_eq!((node.as_str(), *slot), ("r", SlotKind::Lifetime));
    assert!(matches!(cause.as_ref(), CheckCause::MissingName(name) if name == "worked"));
    assert_eq!(at, "worked");

    let (_, pair, _) = only(&workers("until(r.total)"));
    assert_eq!(pair, ("ill_typed", Some("non-boolean-root")));

    let text = workers("workflow").replacen("max 1", "max 0", 1);
    let (cause, pair, at) = only(&text);
    assert_eq!(pair, ("ill_typed", Some("type-mismatch")));
    assert!(matches!(
        &*cause,
        ProtocolAnchorCause::RoleMax { role, minimum: 1, actual: 0, .. }
            if role == "r"
    ));
    assert_eq!(at, "0");
}

/// FR-218-AC-3: in `Fill` with a `check` after the join that reads `a`, the
/// checked clause records that `check` as `a`'s only reader, and a node in
/// branch `right` that reads `a` refuses `missing_declaration`/
/// `missing-name` as FR-113 refuses an unresolved name; in FR-208-AC-1's
/// protocol with lifetime `scope`, the recorded region is `S`, the
/// smallest control holding `Work`, and with a second `by r` node after `S`
/// it is `Main`.
#[trace("TC-663", "FR-218-AC-3")]
#[test]
fn readers_are_recorded_and_a_scope_role_records_its_region() {
    let read_after = fill(ORIGIN, "").replacen(
        "} join all [left, right];\n",
        "} join all [left, right];\ncheck Read using v { a.ready };\n",
        1,
    );
    let graph = checks(&read_after);
    let readers = &graph
        .checked()
        .protocol("Fill")
        .expect("checked")
        .slots()
        .scopes()
        .readers();
    let a = readers
        .iter()
        .find(|(binder, _)| binder == "a")
        .expect("a's readers");
    assert_eq!(a.1, [node_id(&read_after, "Read")]);

    let text =
        fill(ORIGIN, "").replacen("as (b: M::Flag) { true }", "as (b: M::Flag) { a.ready }", 1);
    let (cause, pair, at) = only(&text);
    assert_eq!(pair, ("missing_declaration", Some("missing-name")));
    let ProtocolAnchorCause::SlotClause { node, cause, .. } = &*cause else {
        panic!("a slot refusal, got {cause:?}");
    };
    assert_eq!(node, "B");
    assert!(matches!(cause.as_ref(), CheckCause::MissingName(name) if name == "a"));
    assert_eq!(at, "a");

    let text = workers("scope");
    let graph = checks(&text);
    let CheckedLifetime::Scope(held) = graph
            .checked()
            .protocol("Workers")
            .expect("checked")
            .slots()
            .replicated_roles()[0]
            .lifetime() else {
        panic!("a scope lifetime");
    };
    assert_eq!(held, &Some(node_id(&text, "S")));
    let text = workers("scope").replacen(
        "check After using v { true };",
        "event Again by r as (again: M::Flag) { true };",
        1,
    );
    let graph = checks(&text);
    let CheckedLifetime::Scope(held) = graph
            .checked()
            .protocol("Workers")
            .expect("checked")
            .slots()
            .replicated_roles()[0]
            .lifetime() else {
        panic!("a scope lifetime");
    };
    assert_eq!(held, &Some(node_id(&text, "Main")));
}

/// FR-218-AC-28 (TC-663): `role w each M::Worker from workers` checks when
/// `workers` is a population of the role's type and the checked role holds
/// that population; an undeclared name refuses `missing_declaration`/
/// `missing-name` and a population of another type `ill_typed`/
/// `type-mismatch`, each at the name and retaining the role and population.
#[trace("TC-663", "FR-218-AC-28")]
#[test]
fn a_replicated_roles_population_resolves_in_the_package_of_its_type() {
    let graph = checks(&workers("workflow"));
    let [role] = graph
        .checked()
        .protocol("Workers")
        .expect("checked")
        .slots()
        .replicated_roles()
    else {
        panic!("one replicated role");
    };
    assert_eq!(
        role.population().node,
        "ix://example/protocol-obligations/nodes"
    );

    for (name, pair, missing) in [
        (
            "ghosts",
            ("missing_declaration", Some("missing-name")),
            true,
        ),
        ("jobs", ("ill_typed", Some("type-mismatch")), false),
    ] {
        let text = workers("workflow").replacen("from nodes", &format!("from {name}"), 1);
        let (cause, found, at) = only(&text);
        assert_eq!(found, pair, "{name}");
        assert_eq!(at, name);
        assert!(
            matches!(
                &*cause,
                ProtocolAnchorCause::MissingRolePopulation { role, population, .. }
                    if missing && role == "r" && population.as_str() == name
            ) || matches!(
                &*cause,
                ProtocolAnchorCause::RolePopulationType { role, population, .. }
                    if !missing && role == "r" && population.as_str() == name
            )
        );
    }
}

/// FR-218-AC-29 (TC-663): with channels `from w to c` and `from c to w` the
/// checked clause holds the owner `w` for the `send` and `c` for the
/// `receive` on the first, and `c` for the `send` and `w` for the `receive`
/// on the second; a `scope` role `w` with its `Work` inside `sequence S` and
/// a `send` from `w` after `S` has the region `Main`, `S`'s parent control,
/// not `S`.
#[trace("TC-663", "FR-218-AC-29")]
#[test]
fn send_and_receive_are_owned_by_their_channel_roles_and_count_in_the_region() {
    let text = format!(
        "{HEADER}protocol Duplex using p over (k: M::Node) on origin {{\n\
         role c on M::Node;\n\
         role w each M::Node from nodes max 1 lifetime workflow;\n\
         channel out from w to c carries M::Flag ordering unordered delivery unknown \
         capacity 2 overflow block;\n\
         channel back from c to w carries M::Flag ordering unordered delivery unknown \
         capacity 2 overflow block;\n\
         terminal any;\n\
         run sequence Main {{\n\
         parallel Go {{\n\
           branch a send Tx via out as (tx: M::Flag) {{ true }};\n\
           branch b receive Rx via out of a::Tx as (rx: M::Flag) {{ true }};\n\
         }} join all [a, b];\n\
         parallel Return {{\n\
           branch d send Ty via back as (ty: M::Flag) {{ true }};\n\
           branch e receive Ry via back of d::Ty as (ry: M::Flag) {{ true }};\n\
         }} join all [d, e];\n\
         }}\n\
         finish Done as (f: M::Receipt) {{ true }};\n\
         }}\n"
    );
    let graph = checks(&text);
    let protocol = graph.checked().protocol("Duplex").expect("checked");
    let owner = |node: &str| {
        let node = node_id(&text, node);
        protocol
            .owners()
            .iter()
            .find(|owner| owner.node() == node)
            .map(|owner| protocol.roles()[owner.role()].name())
    };
    assert_eq!(
        [owner("Tx"), owner("Rx"), owner("Ty"), owner("Ry")],
        [Some("w"), Some("c"), Some("c"), Some("w")]
    );

    let scoped = workers("scope")
        .replacen(
            "run sequence Main",
            "channel ch from r to w carries M::Flag ordering unordered delivery unknown \
             capacity 2 overflow block;\nrun sequence Main",
            1,
        )
        .replacen(
            "check After using v { true };",
            "send Out via ch as (o: M::Flag) { true };",
            1,
        );
    let graph = checks(&scoped);
    let CheckedLifetime::Scope(held) = graph
            .checked()
            .protocol("Workers")
            .expect("checked")
            .slots()
            .replicated_roles()[0]
            .lifetime() else {
        panic!("a scope lifetime");
    };
    assert_eq!(held, &Some(node_id(&scoped, "Main")));
}

/// FR-218-AC-17: a receive record belongs to the channel's `to` role and
/// an individually listed field of that record is a decision fact.
#[trace("FR-218-AC-17")]
#[test]
fn a_choice_can_decide_on_a_listed_field_of_its_channel_receive() {
    let text = format!(
        "{HEADER}protocol Decisions using p over (k: M::Node) on origin {{\n\
         role sender on M::Node;\nrole receiver on M::Node;\n\
         channel ch from sender to receiver carries M::Tick ordering unordered delivery unknown capacity 2 overflow block;\n\
         run sequence Main {{\n\
           send Sent via ch as (sent: M::Tick) {{ true }};\n\
           receive Received via ch of Sent as (received: M::Tick) {{ true }};\n\
           choice Verdict by receiver visible (received.ready) {{\n\
             case yes when {{ received.ready }} sequence Yes {{}}\n\
             case no when {{ not received.ready }} sequence No {{}}\n\
           }}\n\
         }}\nfinish Done as (f: M::Receipt) {{ true }};\n}}\n"
    );

    checks(&text);

    let unlisted = text.replace("not received.ready", "received.count >= 0");
    let (cause, pair, at) = only(&unlisted);
    assert_eq!(pair, ("wrong_snapshot", Some("wrong-observation")));
    assert_eq!(at, "received.count");
    assert!(matches!(
        &*cause,
        ProtocolAnchorCause::WrongObservation {
            owner,
            reason: super::super::refusal::ObservationReason::Unlisted,
            ..
        } if owner == "receiver"
    ));

    let overlapping = text.replace(
        "case no when { not received.ready } sequence No {}",
        "case again when { received.ready } sequence Again {}\n\
         case no when { not received.ready } sequence No {}",
    );
    let (cause, pair, _) = only(&overlapping);
    assert_eq!(
        pair,
        ("undefined_expression", Some("unproved-exhaustiveness"))
    );
    assert!(matches!(
        &*cause,
        ProtocolAnchorCause::Exhaustiveness {
            failed,
            ..
        } if failed.iter().copied().collect::<Vec<_>>()
            == [super::super::refusal::ArmFault::DuplicateArm]
    ));

    let repeat = format!(
        "{HEADER}protocol RepeatDecision using p over (k: M::Node) on origin {{\n\
         role sender on M::Node;\nrole receiver on M::Node;\n\
         channel ch from sender to receiver carries M::Tick ordering unordered delivery unknown capacity 2 overflow block;\n\
         run sequence Main {{\n\
           send Sent via ch as (sent: M::Tick) {{ true }};\n\
           receive Received via ch of Sent as (received: M::Tick) {{ true }};\n\
           repeat Again by receiver visible (received.ready) max 1 while {{ received.ready }}\n\
             sequence Body {{ event Tick by receiver as (tick: M::Tick) {{ true }}; }}\n\
             exhausted sequence Exhausted {{}}\n\
         }}\nfinish Done as (f: M::Receipt) {{ true }};\n}}\n"
    );
    checks(&repeat);
}

/// TC-1056 cases 31–32: fields read inside a composite `visible` expression
/// are not individually listed decision facts.
#[trace("TC-1056", "FR-218-AC-17")]
#[test]
fn a_composite_visible_entry_does_not_list_its_receive_field_operand() {
    let text = decision("choice", "true and got.ready").replace("not got.ready", "true");
    let (cause, pair, at) = only(&text);
    assert_eq!(pair, ("wrong_snapshot", Some("wrong-observation")));
    assert_eq!(at, "got.ready");
    assert!(matches!(
        &*cause,
        ProtocolAnchorCause::WrongObservation {
            owner,
            reason: super::super::refusal::ObservationReason::Unlisted,
            ..
        } if owner == "w"
    ));
}

/// TC-1056 case 32: neither receive field inside a two-receive composite
/// entry is exposed to the decision.
#[trace("TC-1056", "FR-218-AC-17")]
#[test]
fn a_composite_of_two_receive_fields_lists_neither_operand() {
    let text = format!(
        "{HEADER}protocol Decisions using p over (k: M::Node) on origin {{\n\
         role sender on M::Node;\nrole receiver on M::Node;\n\
         channel ch from sender to receiver carries M::Tick ordering unordered delivery unknown capacity 2 overflow block;\n\
         run sequence Main {{\n\
           send SentA via ch as (sentA: M::Tick) {{ true }};\n\
           receive ReceivedA via ch of SentA as (firstReceived: M::Tick) {{ true }};\n\
           send SentB via ch as (sentB: M::Tick) {{ true }};\n\
           receive ReceivedB via ch of SentB as (secondReceived: M::Tick) {{ true }};\
           choice Verdict by receiver visible (firstReceived.ready and secondReceived.ready) {{\n\
             case yes when {{ firstReceived.ready }} sequence Yes {{}}\n\
             case no when {{ not secondReceived.ready }} sequence No {{}}\n\
           }}\n\
         }}\nfinish Done as (f: M::Receipt) {{ true }};\n}}\n"
    );
    let refusals = check(&text).expect_err("neither operand is individually visible");
    let mut reads = Vec::new();
    for refusal in refusals {
        let CheckCause::ProtocolAnchor(cause) = refusal.cause.as_ref() else {
            panic!("protocol anchor refusal, got {refusal:?}");
        };
        let ProtocolAnchorCause::WrongObservation {
            binder,
            field,
            reason,
            ..
        } = cause.as_ref()
        else {
            panic!("wrong-observation refusal, got {cause:?}");
        };
        reads.push((binder.clone(), field.clone(), *reason));
    }
    assert_eq!(
        reads,
        [
            (
                "firstReceived".to_owned(),
                Some("ready".to_owned()),
                super::super::refusal::ObservationReason::Unlisted,
            ),
            (
                "secondReceived".to_owned(),
                Some("ready".to_owned()),
                super::super::refusal::ObservationReason::Unlisted,
            ),
        ]
    );
}

/// FR-218 "Scopes" (TC-663): a `commit` written `by` a `scope` role is a node
/// `by` that role, so with its `Work` inside `sequence S` and a `commit`
/// after `S`, the region is `Main`, which holds the commit, not `S`.
#[trace("TC-663")]
#[test]
fn a_commit_by_a_scope_role_counts_in_its_region() {
    let text = workers("scope").replacen(
        "check After using v { true };",
        "commit Cm by r as (cm: M::Receipt) { true };",
        1,
    );
    let graph = checks(&text);
    let CheckedLifetime::Scope(held) = graph
            .checked()
            .protocol("Workers")
            .expect("checked")
            .slots()
            .replicated_roles()[0]
            .lifetime() else {
        panic!("a scope lifetime");
    };
    assert_eq!(held, &Some(node_id(&text, "Main")));
}

/// ADR-027 RR-2, RR-4: the checked protocol records the role that owns each
/// node a role acts at: in FR-208-AC-1's protocol, `Work` is owned by the
/// replicated role `r`, and the `check` and the `finish` node by none.
#[trace("TC-653")]
#[test]
fn a_node_records_the_role_that_owns_it() {
    let text = workers("workflow");
    let graph = checks(&text);
    let protocol = graph.checked().protocol("Workers").expect("checked");
    assert_eq!(
        protocol.owners(),
        [filament_checked::construct::checked_owner(
            node_id(&text, "Work"),
            1,
        )]
    );
    assert_eq!(protocol.roles()[1].name(), "r");
    assert!(protocol.roles()[1].replicated());
}

/// ADR-027 §7.1's `Pay` over fixture R: an attempt, its effect with a
/// refund template, and a failure event.
const PAY: &str = "protocol Pay using p over (k: M::Node) on origin {\n\
    role w on M::Node;\n\
    compensate Refund for Main::Paid as (fwd: M::Receipt)\n\
        by w on M::Node::undo using e clock \"c\" {\n\
      activate first (f: M::Flag) when { f.ready } { }\n\
      within [0, 10];\n\
      attempts 1 of M::Attempt;\n\
      retry (earlier: M::Attempt, later: M::Attempt) { false };\n\
      commit never;\n\
      recover (recovered: M::Receipt) { recovered.n = 0 };\n\
    }\n\
    run sequence Main {\n\
      attempt C by w on M::Node::step contracts [] as (c: M::Flag) { true };\n\
      effect Paid of Main::C as (pd: M::Receipt) { true };\n\
      event Fail by w as (failure: M::Flag) { true };\n\
    }\n\
    finish Done as (d: M::Receipt) { true };\n\
    }\n";

/// FR-212's `Chatter` over fixture R: a send and an attempt in one branch,
/// the receive in the other, over a channel of capacity 2.
const CHATTER: &str = "protocol Chatter using p over (k: M::Node) on origin {\n\
    role w on M::Node;\n\
    channel ch from w to w carries M::Flag ordering unordered delivery unknown \
    capacity 2 overflow block;\n\
    terminal any;\n\
    run parallel Both {\n\
      branch s sequence Talk { send Tx via ch as (tx: M::Flag) { true };\n\
        attempt Flip by w on M::Node::step contracts [] as (flipped: M::Flag) { true }; }\n\
      branch r receive Rx via ch of s::Talk::Tx as (rx: M::Flag) { true };\n\
    } join all [s, r];\n\
    finish Done as (d: M::Receipt) { true };\n\
    }\n";

/// FR-218-AC-1: ADR-027 §7's `Fill`, §7.1's `Pay`, FR-212's `Chatter` and
/// FR-208-AC-1's replicated-role protocol each check to a checked clause,
/// none refusing `unsupported_construct`/`not-yet-implemented`; `Fill`'s
/// relation holds in -> `A`, in -> `B`, `A` -> join and `B` -> join, and
/// `Chatter`'s `Tx`.out -> `Rx`.in.
#[trace("TC-663", "FR-218-AC-1")]
#[test]
fn the_reference_protocols_check_with_their_edges() {
    use filament_checked::construct;
    use filament_checked::model::protocol::{EdgeKind, Port};
    let port = |node, port| construct::protocol_port(node, port);

    let fill_text = fill(ORIGIN, "");
    let graph = checks(&fill_text);
    let both = node_id(&fill_text, "Both");
    let edges = &graph.checked().protocol("Fill").expect("checked").edges();
    for leaf in ["A", "B"] {
        let leaf = node_id(&fill_text, leaf);
        assert!(edges.contains(&filament_checked::construct::causal_edge(
            EdgeKind::Branch,
            port(both, Port::Enter),
            port(leaf, Port::Enter)
        )));
        assert!(edges.contains(&filament_checked::construct::causal_edge(
            EdgeKind::Join,
            port(leaf, Port::Exit),
            port(both, Port::Exit)
        )));
    }

    let pay = format!("{HEADER}{PAY}");
    let graph = checks(&pay);
    assert_eq!(
        graph
            .checked()
            .protocol("Pay")
            .expect("checked")
            .obligations()
            .compensations()
            .len(),
        1
    );

    let chatter = format!("{HEADER}{CHATTER}");
    let graph = checks(&chatter);
    assert!(graph
        .checked()
        .protocol("Chatter")
        .expect("checked")
        .edges()
        .contains(&filament_checked::construct::causal_edge(
            EdgeKind::Message,
            port(node_id(&chatter, "Tx"), Port::Exit),
            port(node_id(&chatter, "Rx"), Port::Enter)
        )));

    let graph = checks(&workers("until(r.total > 0)"));
    assert_eq!(
        graph
            .checked()
            .protocol("Workers")
            .expect("checked")
            .slots()
            .replicated_roles()
            .len(),
        1
    );
}

/// FR-092-AC-18, FR-383-AC-7: a replicated-role protocol whose `event` and
/// `check` controls and capture are all written is checked to a package with a
/// selected protocol profile, and a post-test `repeat` it holds is the one
/// construct refused, naming STD-493.
#[trace("FR-880-AC-8", "TC-2502")]
#[test]
fn a_post_test_repeat_checks_with_its_body_binder() {
    let with_profile = |text: &str| {
        text.replacen(
            "model M",
            "profile pp = \"filament.protocol.finite-global/v1\";\nmodel M",
            1,
        )
    };
    check(&with_profile(&workers("workflow")))
        .unwrap_or_else(|refusals| panic!("the controls are written: {refusals:?}"));
    let choosing = workers("workflow").replacen(
        "check After using v { true };",
        "repeat Again by r visible (seen.ready) while { not seen.ready } \
         sequence Body { event E by r as (seen: M::Flag) { true }; }",
        1,
    );
    check(&with_profile(&choosing))
        .unwrap_or_else(|refusals| panic!("the post-test repeat is written: {refusals:?}"));
}

/// NFR-011-AC-1: the forms read by checking and lowering a protocol grow
/// linearly with its controls, not with their square.
#[trace("NFR-011-AC-1")]
#[test]
fn protocol_forms_are_read_a_linear_number_of_times() {
    let steps = |controls: usize| {
        let parallels: String = (0..controls)
            .map(|i| {
                format!(
                    "parallel P{i} {{\n\
                     branch l{i} attempt A{i} by w on M::Node::step contracts [] \
                     as (a{i}: M::Flag) {{ true }};\n\
                     branch r{i} attempt B{i} by w on M::Node::step contracts [] \
                     as (b{i}: M::Flag) {{ true }};\n\
                     }} join all [l{i}, r{i}];\n"
                )
            })
            .collect();
        let text = format!(
            "{HEADER}protocol Fill using p over (k: M::Node) {ORIGIN} {{\n\
             capture start: M::Total = k.total;\n\
             role w on M::Node;\n\
             run sequence Main {{\n\
             {parallels}\
             }}\n\
             finish Done as (d: M::Receipt) {{ true }};\n\
             }}\n"
        );
        crate::check::lookup::steps::taken_by(|| {
            checks(&text);
        })
    };
    let (small, large) = (steps(8), steps(16));
    assert!(small > 0);
    assert!(large <= 2 * small, "{small} then {large}");
}

/// NFR-011-AC-1: finding each scope-lifetime role's scope reads the protocol's
/// nodes once for all roles, not once per role.
#[trace("NFR-011-AC-1")]
#[test]
fn role_scopes_are_found_in_a_linear_number_of_reads() {
    let steps = |roles: usize| {
        let declared: String = (0..roles)
            .map(|i| format!("role r{i} each M::Node from nodes max 1 lifetime scope;\n"))
            .collect();
        let events: String = (0..roles)
            .map(|i| format!("event Work{i} by r{i} as (worked{i}: M::Flag) {{ true }};\n"))
            .collect();
        let text = format!(
            "{HEADER}protocol Workers using p over (k: M::Node) on origin {{\n\
             capture start: M::Total = k.total;\n\
             role w on M::Node;\n\
             {declared}\
             run sequence Main {{\n\
             sequence S {{\n{events}}}\n\
             check After using v {{ true }};\n\
             }}\n\
             finish Done as (d: M::Receipt) {{ true }};\n\
             }}\n"
        );
        crate::check::lookup::steps::taken_by(|| {
            checks(&text);
        })
    };
    let (small, large) = (steps(8), steps(16));
    assert!(small > 0);
    assert!(large <= 2 * small, "{small} then {large}");
}
