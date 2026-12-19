// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-218 "Relationships" (TC-1056) over fixture R of the protocol
//! obligation tests, extended with TC-1056 fixture P's object type `Peer`,
//! its record `Plain` and its relationships `pipe` and `owns` from `Peer` to
//! `Node`.

use filament_exact::ValueType;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_forms::build_unit;
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;

use crate::check::refusal::{
    ProtocolAnchorCause, ProtocolConstruct, ProtocolReferenceCause, RelatedEnd,
};
use crate::check::{CheckCause, PackageDeclarations, SemanticCheckRefusal, SourceCheckedGraph};
use crate::model::domain_package::{
    ComponentRecord, DomainPackageRecord, EndpointRecord, FieldMemberRecord, Multiplicity,
    NativeValueType, ObjectTypeRecord, PortDirection, RecordValueTypeRecord, RelationshipDirection,
    RelationshipEnd, RelationshipRecord, ValueTypeRef,
};
use filament_checked::key::DeclarationKey;

// The fixture's plain constructor serves the other protocol tests.
#[allow(dead_code)]
mod fixture {
    use crate as semantics;
    include!("../../../tests/fixtures/protocol_obligations.rs");
}
use fixture::{obligation_model_with, HEADER};

fn key(name: &str) -> DeclarationKey {
    DeclarationKey {
        package: "example/protocol-obligations".to_owned(),
        node: format!("ix://example/protocol-obligations/{name}"),
    }
}

fn field(owner: &str, name: &str, value_type: ValueTypeRef) -> DomainPackageRecord {
    DomainPackageRecord::FieldMember(FieldMemberRecord {
        key: key(&format!("{owner}/{name}")),
        owner: key(owner),
        value_type,
        multiplicity: Multiplicity {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        },
        presence: filament_exact::Presence::Required,
        subsets: Vec::new(),
        redefines: None,
        position: 0,
    })
}

fn relationship(name: &str) -> DomainPackageRecord {
    let end = |type_name: &str| RelationshipEnd {
        type_identity: key(type_name),
        role: None,
        multiplicity: None,
    };
    DomainPackageRecord::Relationship(RelationshipRecord::test_support(
        key(name),
        None,
        end("Peer"),
        end("Node"),
        RelationshipDirection::SourceToTarget,
        false,
    ))
}

/// Fixture P's additions to fixture R.
fn extra() -> Vec<DomainPackageRecord> {
    vec![
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key("Peer"),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        }),
        field("Peer", "id", ValueTypeRef::Package(key("Digit"))),
        DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
            key: key("Plain"),
            identity_fields: Vec::new(),
            supertypes: Vec::new(),
        }),
        field(
            "Plain",
            "ready",
            ValueTypeRef::Native(NativeValueType::Boolean),
        ),
        field("Plain", "id", ValueTypeRef::Package(key("Digit"))),
        field("Plain", "peer", ValueTypeRef::Package(key("Peer"))),
        relationship("pipe"),
        relationship("owns"),
    ]
}

fn connection_extra() -> Vec<DomainPackageRecord> {
    let one = Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    };
    let mut records = extra();
    records.extend([
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key("Sys"),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        }),
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key("Pump"),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        }),
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key("Tank"),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        }),
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key("Flow"),
            interface_features: Some(Vec::new()),
            abstract_type: false,
            supertypes: Vec::new(),
        }),
        DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
            key: key("Note"),
            identity_fields: Vec::new(),
            supertypes: Vec::new(),
        }),
        DomainPackageRecord::Component(ComponentRecord {
            key: key("sys_pump"),
            owning_type: key("Sys"),
            value_type: key("Pump"),
            multiplicity: one,
            has_part_signature: true,
        }),
        DomainPackageRecord::Component(ComponentRecord {
            key: key("sys_tank"),
            owning_type: key("Sys"),
            value_type: key("Tank"),
            multiplicity: one,
            has_part_signature: true,
        }),
        DomainPackageRecord::Endpoint(EndpointRecord {
            key: key("pump_out"),
            owning_component: key("sys_pump"),
            value_type: key("Flow"),
            direction: Some(PortDirection::Out),
            multiplicity: one,
        }),
        DomainPackageRecord::Endpoint(EndpointRecord {
            key: key("tank_in"),
            owning_component: key("sys_tank"),
            value_type: key("Flow"),
            direction: Some(PortDirection::In),
            multiplicity: one,
        }),
        DomainPackageRecord::Relationship(RelationshipRecord::test_support(
            key("link"),
            None,
            RelationshipEnd {
                type_identity: key("pump_out"),
                role: None,
                multiplicity: Some(one),
            },
            RelationshipEnd {
                type_identity: key("tank_in"),
                role: None,
                multiplicity: Some(one),
            },
            RelationshipDirection::SourceToTarget,
            false,
        )),
    ]);
    records
}

fn connection_protocol(channel: &str) -> String {
    format!(
        "{HEADER}protocol Pipeline using p over (view: M::Node) on origin {{\n\
         role Outlet on M::pump_out;\n\
         role Inlet on M::tank_in;\n\
         relationship Link = M::link;\n\
         {channel}\n\
         run sequence Main {{ }}\n\
         finish Closed as (closed: M::Receipt) {{ true }};\n\
         }}\n"
    )
}

fn check_connection_protocol(text: &str) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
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
        vec![obligation_model_with(connection_extra())],
        Vec::new(),
        &crate::check::TestRoute::new().exec(),
    )
    .unwrap_or_else(|refusal| panic!("{text}: the assembler refuses: {refusal:?}"))
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::check::test_support::ZeroRewardEvaluator,
        &crate::check::TestRoute::new().exec(),
    )
}

/// FR-897-AC-1 (TC-2533): a channel over an admitted systems Connection
/// retains the selected model relationship key and checks the source-port
/// interface type.
#[trace("FR-897-AC-1", "TC-2533")]
#[test]
fn a_channel_binds_to_a_connection_between_port_roles() {
    let text = connection_protocol(
        "channel Feed from Outlet to Inlet via Link carries M::Flow ordering unordered \
         delivery exactly-once-premise capacity 2 overflow reject;",
    );
    let graph =
        check_connection_protocol(&text).unwrap_or_else(|refusals| panic!("{text}: {refusals:?}"));
    let channel = graph
        .checked()
        .protocol("Pipeline")
        .unwrap()
        .channels()
        .first()
        .unwrap();
    assert_eq!(channel.connection(), Some(&key("link")));
}

/// FR-897-AC-3/AC-4: reverse port order and a nonconforming payload refuse at
/// the corresponding connection or carries name.
#[trace("FR-897-AC-3", "FR-897-AC-4", "TC-2533")]
#[test]
fn a_channel_refuses_reversed_ports_and_incompatible_carries() {
    let reversed = connection_protocol(
        "channel Feed from Inlet to Outlet via Link carries M::Flow ordering unordered \
         delivery exactly-once-premise capacity 2 overflow reject;",
    );
    let refusals = check_connection_protocol(&reversed).unwrap_err();
    assert!(refusals.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::ChannelConnectionEnds { .. })
    )));

    let incompatible = connection_protocol(
        "channel Feed from Outlet to Inlet via Link carries M::Note ordering unordered \
         delivery exactly-once-premise capacity 2 overflow reject;",
    );
    let refusals = check_connection_protocol(&incompatible).unwrap_err();
    assert!(refusals.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::ChannelConnectionCarries { .. })
    )));
}

/// FR-897-AC-2/AC-3: `via` resolves only protocol relationship members, the
/// relationship must be a Connection, and both channel roles must bind to
/// Ports.
#[trace("FR-897-AC-2", "FR-897-AC-3", "TC-2533")]
#[test]
fn a_channel_refuses_missing_connections_navigation_relationships_and_non_port_roles() {
    let missing = connection_protocol(
        "channel Feed from Outlet to Inlet via Missing carries M::Flow ordering unordered \
         delivery exactly-once-premise capacity 2 overflow reject;",
    );
    let refusals = check_connection_protocol(&missing).unwrap_err();
    assert!(refusals.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::MissingChannelConnection { .. })
    )));

    let navigation = connection_protocol(
        "channel Feed from Outlet to Inlet via Pipe carries M::Flow ordering unordered \
         delivery exactly-once-premise capacity 2 overflow reject;",
    )
    .replace(
        "relationship Link = M::link;",
        "relationship Link = M::link;\nrelationship Pipe = M::pipe;",
    );
    let refusals = check_connection_protocol(&navigation).unwrap_err();
    assert!(refusals.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::ChannelConnectionExport { required: "connection", actual: "relationship", .. })
    )));

    let component_role = connection_protocol(
        "channel Feed from Outlet to Inlet via Link carries M::Flow ordering unordered \
         delivery exactly-once-premise capacity 2 overflow reject;",
    )
    .replace("role Outlet on M::pump_out;", "role Outlet on M::Sys;");
    let refusals = check_connection_protocol(&component_role).unwrap_err();
    assert!(refusals.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::ChannelPortRole { role, .. } if role == "Outlet")
    )));
}

/// FR-897-AC-5: a Connection cannot be used by `related by`, and it does not
/// become a role binding target.
#[trace("FR-897-AC-5", "TC-2533")]
#[test]
fn a_connection_relates_no_values_and_cannot_bind_a_role() {
    let related = connection_protocol(
        "channel Feed from Outlet to Inlet via Link carries M::Flow ordering unordered \
         delivery exactly-once-premise capacity 2 overflow reject;",
    )
    .replace(
        "run sequence Main { }",
        "run sequence Main { send Sent via Feed as (sent: M::Flow) { true }; \
         receive Got via Feed of Main::Sent as (got: M::Flow) related by Link (sent, got) { true }; }",
    );
    let refusals = check_connection_protocol(&related).unwrap_err();
    assert!(refusals.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::RelatedConnection { message, .. } if *message == "a connection relates ports, not values; bind it to a channel with via")
    )));

    let role_on_connection = connection_protocol(
        "channel Feed from Outlet to Inlet via Link carries M::Flow ordering unordered \
         delivery exactly-once-premise capacity 2 overflow reject;",
    )
    .replace("role Outlet on M::pump_out;", "role Outlet on M::link;");
    assert!(check_connection_protocol(&role_on_connection).is_err());
}

/// TC-1056's base protocol `Pipeline` with the `members` written before
/// `run` and the `related` clauses on its `receive Got`.
fn pipeline(members: &str, related: &str) -> String {
    format!(
        "{HEADER}protocol Pipeline using p over (view: M::Node) on origin {{\n\
         role Seller on M::Node;\n\
         role Buyer on M::Node;\n\
         {members}\n\
         channel Pay from Seller to Buyer carries M::Plain ordering unordered \
         delivery at-least-once capacity 2 overflow block;\n\
         run sequence Main {{\n\
         send Sent via Pay as (sent: M::Plain) {{ true }};\n\
         receive Got via Pay of Main::Sent as (got: M::Plain) {related} {{ true }};\n\
         }}\n\
         finish Closed as (closed: M::Receipt) {{ true }};\n\
         }}\n"
    )
}

fn check(text: &str) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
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
        vec![obligation_model_with(extra())],
        Vec::new(),
        &crate::check::TestRoute::new().exec(),
    )
    .unwrap_or_else(|refusal| panic!("{text}: the assembler refuses: {refusal:?}"))
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::check::test_support::ZeroRewardEvaluator,
        &crate::check::TestRoute::new().exec(),
    )
}

fn checks(text: &str) -> SourceCheckedGraph {
    check(text).unwrap_or_else(|refusals| panic!("{text}: {refusals:?}"))
}

/// One refusal's cause, its catalog pair and the text at its span.
type Refused<'t> = (
    ProtocolAnchorCause,
    (&'static str, Option<&'static str>),
    &'t str,
);

/// Every refusal's cause, catalog pair and the text at its span.
fn refused(text: &str) -> Vec<Refused<'_>> {
    let refusals = check(text).map(|_| ()).expect_err("the protocol refuses");
    refusals
        .into_iter()
        .map(|refusal| {
            let code = refusal.cause.code().as_str();
            let tag = refusal.cause.cause();
            let CheckCause::ProtocolAnchor(cause) = *refusal.cause else {
                panic!("a protocol cause, got {refusal:?}");
            };
            let span = cause.span();
            (cause.into_inner(), (code, tag), &text[span.start..span.end])
        })
        .collect()
}

fn reference(graph: &SourceCheckedGraph, name: &str) -> ValueType {
    ValueType::Reference(
        graph
            .scope()
            .object_type_named(None, name)
            .unwrap_or_else(|| panic!("the object type {name}")),
    )
}

/// FR-218-AC-14: `relationship Pipe = M::pipe;` binds the checked
/// relationship to the export's key and its end types `Peer`, `Node` in
/// that order; `M::nothing` refuses `missing_declaration`/`missing-name` at
/// the name; `M::Node`, an object type, and `M::Flag`, a record, refuse
/// `invalid_model_binding`/`wrong-export` there, retaining the required
/// kind, the actual kind and the export's key; two relationships `Pipe`
/// refuse `ambiguous_declaration`/`ambiguous-name` at both, and a channel
/// and a relationship of one name check (FR-218-AC-10's last case).
#[trace("TC-1056", "FR-218-AC-10")]
#[test]
fn a_relationship_binds_its_model_relationship() {
    let graph = checks(&pipeline("relationship Pipe = M::pipe;", ""));
    let [pipe] = graph
        .checked()
        .protocol("Pipeline")
        .expect("checked")
        .relationships()
    else {
        panic!("one relationship");
    };
    assert_eq!(pipe.name(), "Pipe");
    assert_eq!(pipe.key(), &key("pipe"));
    assert_eq!(
        pipe.ends(),
        &[reference(&graph, "M::Peer"), reference(&graph, "M::Node")]
    );
    checks(&pipeline("relationship Pay = M::pipe;", ""));

    let text = pipeline("relationship Pipe = M::nothing;", "");
    let [(cause, pair, at)] = refused(&text).try_into().expect("one refusal");
    assert_eq!(pair, ("missing_declaration", Some("missing-name")));
    assert!(matches!(
        cause,
        ProtocolAnchorCause::MissingRelationship { .. }
    ));
    assert_eq!(at, "M::nothing");

    for (target, kind) in [("Node", "object type"), ("Flag", "record value type")] {
        let text = pipeline(&format!("relationship Pipe = M::{target};"), "");
        let [(cause, pair, at)] = refused(&text).try_into().expect("one refusal");
        assert_eq!(pair, ("invalid_model_binding", Some("wrong-export")));
        let ProtocolAnchorCause::RelationshipExport {
            required,
            actual,
            export,
            ..
        } = &cause
        else {
            panic!("a wrong-export refusal, got {cause:?}");
        };
        assert_eq!((*required, *actual), ("relationship", kind));
        assert_eq!(**export, key(target));
        assert_eq!(at, format!("M::{target}"));
    }

    let text = pipeline(
        "relationship Pipe = M::pipe;\nrelationship Pipe = M::owns;",
        "",
    );
    let found = refused(&text);
    assert_eq!(found.len(), 2, "{found:?}");
    for (cause, pair, at) in &found {
        assert_eq!(*pair, ("ambiguous_declaration", Some("ambiguous-name")));
        assert!(matches!(cause, ProtocolAnchorCause::Ambiguous { name, .. } if name == "Pipe"));
        assert_eq!(*at, "Pipe");
    }
    assert!(found[0].0.span().start < found[1].0.span().start);
}

/// FR-218-AC-15: `related by Pipe (sent.peer, view)` checks and `Got` holds
/// the clause; `related by Absent (..)` refuses `missing_declaration`/
/// `missing-name` at `Absent`; swapped ends refuse `ill_typed`/
/// `type-mismatch` at each end, retaining the relationship, `end`, expected
/// and actual, and so does an end of a scalar id; two clauses on one node
/// are held in source order.
#[trace("TC-1056", "FR-218-AC-15")]
#[test]
fn a_related_clause_types_each_end_by_its_relationship() {
    let members = "relationship Pipe = M::pipe;\nrelationship Owns = M::owns;";
    let graph = checks(&pipeline(members, "related by Pipe (sent.peer, view)"));
    let checked = graph.checked().protocol("Pipeline").expect("checked");
    let [clause] = checked.slots().related() else {
        panic!("one related clause");
    };
    assert_eq!(
        checked.relationships()[clause.relationship()].name(),
        "Pipe"
    );
    let peer = reference(&graph, "M::Peer");
    let node = reference(&graph, "M::Node");
    assert_eq!(clause.ends()[0].root().value_type(), &peer);
    assert_eq!(clause.ends()[1].root().value_type(), &node);

    let graph = checks(&pipeline(
        members,
        "related by Pipe (sent.peer, view) related by Owns (sent.peer, view) \
         related by Pipe (sent.peer, view)",
    ));
    let checked = graph.checked().protocol("Pipeline").expect("checked");
    let names: Vec<&str> = checked
        .slots()
        .related()
        .iter()
        .map(|clause| checked.relationships()[clause.relationship()].name())
        .collect();
    assert_eq!(names, ["Pipe", "Owns", "Pipe"]);

    let text = pipeline(members, "related by Absent (sent.peer, view)");
    let [(cause, pair, at)] = refused(&text).try_into().expect("one refusal");
    assert_eq!(pair, ("missing_declaration", Some("missing-name")));
    assert!(matches!(
        cause,
        ProtocolAnchorCause::MissingRelated { node, name, .. }
            if node == "Got" && name == "Absent"
    ));
    assert_eq!(at, "Absent");

    let text = pipeline(members, "related by Pipe (view, sent.peer)");
    let found = refused(&text);
    let expected = [
        (RelatedEnd::First, &peer, &node, "view"),
        (RelatedEnd::Second, &node, &peer, "sent.peer"),
    ];
    assert_eq!(found.len(), 2, "{found:?}");
    for ((cause, pair, at), (end, wanted, got, written)) in found.iter().zip(expected) {
        assert_eq!(*pair, ("ill_typed", Some("type-mismatch")));
        let ProtocolAnchorCause::RelatedEnd {
            relationship,
            end: found_end,
            expected,
            actual,
            ..
        } = cause
        else {
            panic!("a related-end refusal, got {cause:?}");
        };
        assert_eq!(relationship, "Pipe");
        assert_eq!(*found_end, end);
        assert_eq!(expected.as_ref(), wanted);
        assert_eq!(actual.as_ref(), got);
        assert_eq!(*at, written);
    }

    // Two equal scalar ids never satisfy a relationship end.
    let text = pipeline(members, "related by Pipe (sent.id, view)");
    let [(cause, pair, at)] = refused(&text).try_into().expect("one refusal");
    assert_eq!(pair, ("ill_typed", Some("type-mismatch")));
    assert!(matches!(
        cause,
        ProtocolAnchorCause::RelatedEnd {
            end: RelatedEnd::First,
            ..
        }
    ));
    assert_eq!(at, "sent.id");
}

/// The constructs the production check (no `with_unwritten_protocols`)
/// refuses `text` for, in order, with a protocol profile selected. Every
/// refusal must be a `NotEmitted` one.
fn unwritten(text: &str) -> Vec<ProtocolConstruct> {
    let text = text.replacen(
        "model M",
        "profile pp = \"filament.protocol.finite-global/v1\";\nmodel M",
        1,
    );
    let refusals = check(&text).map(|_| ()).expect_err("the protocol refuses");
    refusals
        .iter()
        .map(|refusal| match refusal.cause.as_ref() {
            CheckCause::ProtocolReference(cause) => match cause.as_ref() {
                ProtocolReferenceCause::NotEmitted { construct } => *construct,
            },
            other => panic!("{text}: only NotEmitted refusals, got {other:?}"),
        })
        .collect()
}

/// A protocol over the checked R fixture with `members` before `run`, an
/// empty `run` sequence and a `finish`, so the only construct it names is
/// what `members` and `activation` write.
fn bare(activation: &str, members: &str, finish: &str) -> String {
    let (captures, members) = members
        .strip_prefix("capture ")
        .map_or(("", members), |_| (members, ""));
    format!(
        "{HEADER}protocol Bare using p over (view: M::Node) {activation} {{\n\
         {captures}\n\
         role Seller on M::Node;\n\
         {members}\n\
         run sequence Main {{ }}\n\
         finish Closed as (closed: M::Receipt) {{ {finish} }};\n\
         }}\n"
    )
}

/// FR-092-AC-18, FR-383: a protocol with a protocol profile selected that
/// names a construct whose node is not written yet never checks to a package
/// that lacks that part of its graph: it refuses `NotEmitted`, naming the
/// construct and the ticket that writes it, for every such construct.
#[trace("FR-092-AC-18", "FR-383-AC-1")]
#[test]
fn every_unwritten_construct_refuses_the_protocol_naming_its_ticket() {
    use ProtocolConstruct as C;
    let cases: Vec<(String, Vec<C>, &str)> = vec![
        (bare("on origin", "", "true"), vec![], ""),
        (
            bare("on origin", "relationship Pipe = M::pipe;", "true"),
            vec![],
            "",
        ),
        (
            bare("on origin", "capture start: M::Total = view.total;", "true"),
            vec![],
            "",
        ),
        (
            bare("on each (opened: M::Tick) when (opened.ready)", "", "true"),
            vec![],
            "",
        ),
        // QSL-1121g: a body that calls a function is keyed after it.
        (
            bare("on origin", "capture start: Boolean = ok();", "true"),
            vec![],
            "",
        ),
        (
            bare("on each (opened: M::Tick) when (ok())", "", "true"),
            vec![],
            "",
        ),
        (
            bare("on origin", "terminal when { ok() };", "true"),
            vec![],
            "",
        ),
        (bare("on origin", "", "ok()"), vec![], ""),
        // FR-880: a direct protocol reference in its own body is written.
        (bare("on origin", "", "protocol Bare"), vec![], ""),
    ];
    for (text, expected, ticket) in cases {
        let text = text.replacen(
            "protocol Bare",
            "function ok using v(): Boolean pure { true }\n\
             function back using v(): Boolean pure { protocol Bare }\nprotocol Bare",
            1,
        );
        if expected.is_empty() {
            let packaged = text.replacen(
                "model M",
                "profile pp = \"filament.protocol.finite-global/v1\";\nmodel M",
                1,
            );
            checks(&packaged);
            continue;
        }
        // A reference to the cycle's protocol refuses too, with the same
        // construct.
        let mut found = unwritten(&text);
        found.dedup();
        assert_eq!(found, expected, "{text}");
        // The cycle, when named, is QSL-844; every other construct is the
        // case's ticket.
        for construct in expected {
            let tracked = if construct == C::ReferenceCycle {
                "QSL-844"
            } else {
                ticket
            };
            assert_eq!(construct.tracking(), tracked, "{construct:?}");
        }
    }
}
