// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828 at check time (TC-2068): the three reads, the identity
//! types and the refusals, over fixture R of the protocol obligation tests.

use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_forms::build_unit;
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;

use crate::check::PackageDeclarations;

mod fixture {
    use crate as semantics;
    include!("../../../tests/fixtures/protocol_obligations.rs");
}
use fixture::{obligation_model, HEADER};

/// A protocol `name` with one channel, a `send`, a `receive` of it, an
/// `attempt` and the `effect` of that attempt; `members` follow the channel.
fn protocol(name: &str, members: &str) -> String {
    format!(
        "protocol {name} using p over (k: M::Node) on origin {{\n\
         role w on M::Node;\n\
         channel ch from w to w carries M::Flag ordering fifo by (m: M::Flag) {{ m.ready }} \
         delivery at-least-once capacity 2 overflow reject;\n\
         {members}\n\
         run sequence Main {{\n\
         send Snd via ch as (s: M::Flag) {{ true }};\n\
         receive Rcv via ch of Snd as (r: M::Flag) {{ true }};\n\
         attempt Pay by w on M::Node::step contracts [] as (a: M::Flag) {{ true }};\n\
         effect Paid of Pay as (applied: M::Flag) {{ true }};\n\
         }}\n\
         finish Done as (d: M::Receipt) {{ true }};\n\
         }}\n"
    )
}

/// A temporal clause `name` over `M::Node` holding `body`, `on origin`.
fn temporal(name: &str, body: &str) -> String {
    format!("temporal {name} using t over (c: M::Node) on origin {{ {body} }}\n")
}

/// The catalog `(code, cause)` of every refusal of checking `declarations`.
fn refusals(declarations: &str) -> Vec<(String, Option<String>)> {
    let ctx = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}");
    let parsed = fsl_cst::parse(
        &ctx,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    let assembled = match PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![obligation_model()],
        Vec::new(),
        &crate::check::TestRoute::new().exec(),
    ) {
        Ok(assembled) => assembled,
        Err(refusal) => {
            return refusal
                .errors()
                .iter()
                .map(|error| {
                    let found = error.cause.catalog_code();
                    (found.code().to_owned(), Some(found.cause().to_owned()))
                })
                .collect();
        }
    };
    assembled
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
            &crate::check::TestRoute::new().exec(),
        )
        .err()
        .unwrap_or_default()
        .into_iter()
        .map(|refusal| {
            (
                refusal.cause.code().as_str().to_owned(),
                refusal.cause.cause().map(str::to_owned),
            )
        })
        .collect()
}

fn refused_with(declarations: &str, code: &str, cause: &str) {
    let found = refusals(declarations);
    assert!(
        found
            .iter()
            .any(|(c, k)| c == code && k.as_deref() == Some(cause)),
        "{declarations}: expected {code}/{cause}, got {found:?}"
    );
}

/// FSpec FR-828-AC-1: the three reads check to their `Option` identity types
/// and a capture of an identity type checks.
#[trace("FSpec-TC-2068")]
#[test]
fn the_three_reads_and_an_identity_capture_check() {
    let unit = format!(
        "{}{}{}",
        protocol("P", ""),
        temporal(
            "Reads",
            "always holds(present(filament::protocol::message(P::Snd)) \
             and present(filament::protocol::message(P::Rcv)) \
             and present(filament::protocol::delivery(P::Rcv)) \
             and present(filament::protocol::effect(P::Paid)))"
        ),
        "temporal Cap using t over (c: M::Node) on origin {\n\
         capture d: Option<filament::protocol::Delivery> = filament::protocol::delivery(P::Rcv);\n\
         capture o: Option<filament::protocol::Message> = filament::protocol::message(P::Snd);\n\
         always holds(true) }\n\
         "
    );
    assert_eq!(refusals(&unit), Vec::new());
}

#[trace("FSpec-FR-828-AC-1", "FSpec-FR-828-AC-9")]
#[test]
fn delivery_components_have_integer_and_message_types() {
    let unit = format!(
        "{}{}",
        protocol("P", ""),
        temporal(
            "Components",
            "always holds(let d = filament::protocol::delivery(P::Rcv) in \
         let m = filament::protocol::message(P::Rcv) in \
         if present(d) and present(m) then \
         value(d).index + 1 >= 1 and value(d).message = value(m) \
         else true)"
        )
    );
    assert_eq!(refusals(&unit), Vec::new());
}

#[trace("FSpec-FR-828-AC-9")]
#[test]
fn identity_components_refuse_wrong_members_and_operand_kinds() {
    for expression in [
        "value(filament::protocol::delivery(P::Rcv)).ordinal = 0",
        "value(filament::protocol::delivery(P::Rcv)).message.ordinal = 0",
        "value(filament::protocol::message(P::Snd)).index = 0",
        "value(filament::protocol::effect(P::Paid)).message = value(filament::protocol::message(P::Snd))",
    ] {
        let unit = format!("{}{}", protocol("P", ""), temporal("Bad", &format!("always holds({expression})")));
        refused_with(&unit, "ill_typed", "operator-ineligible");
    }
}

/// FSpec FR-828-AC-2: the refusals of a read at the call, its argument and a
/// function body, and of an ordering over identities, with no package. An
/// import-only protocol name and a read in a state clause or protocol check
/// block are not asserted here.
#[trace("FSpec-TC-2068", "FSpec-FR-828-AC-2")]
#[test]
fn a_misplaced_or_malformed_read_refuses() {
    let clause = |read: &str| {
        format!(
            "{}{}",
            protocol("P", ""),
            temporal("Bad", &format!("always holds(present({read}))"))
        )
    };
    for (read, code, cause) in [
        (
            "filament::protocol::delivery(P::Snd)",
            "ill_typed",
            "operator-ineligible",
        ),
        (
            "filament::protocol::effect(P::Rcv)",
            "ill_typed",
            "operator-ineligible",
        ),
        (
            "filament::protocol::message(P::Missing)",
            "missing_declaration",
            "missing-name",
        ),
        (
            "filament::protocol::message(Nope::Snd)",
            "missing_declaration",
            "missing-name",
        ),
        (
            "filament::protocol::message(1)",
            "ill_typed",
            "operator-ineligible",
        ),
        (
            "filament::protocol::message()",
            "ill_typed",
            "operator-ineligible",
        ),
        (
            "filament::protocol::message(P::Snd, P::Rcv)",
            "ill_typed",
            "operator-ineligible",
        ),
    ] {
        refused_with(&clause(read), code, cause);
    }
    // An identity has no order.
    refused_with(
        &format!(
            "{}{}",
            protocol("P", ""),
            temporal(
                "Order",
                "always holds(filament::protocol::message(P::Snd) < filament::protocol::message(P::Rcv))"
            )
        ),
        "ill_typed",
        "operator-ineligible",
    );
    // A read outside a temporal clause's own expressions.
    let predicate = format!(
        "{}function reads using v(): Boolean pure {{ present(filament::protocol::message(P::Snd)) }}\n",
        protocol("P", "")
    );
    refused_with(&predicate, "ill_typed", "operator-ineligible");
}

/// FSpec FR-828-AC-9: the identity types are admitted only as a capture's
/// type.
#[trace("FSpec-TC-2068")]
#[test]
fn an_identity_type_outside_a_capture_refuses() {
    for declaration in [
        "record Holder { m: filament::protocol::Message; }\n",
        "function f using v(m: filament::protocol::Delivery): Boolean pure { true }\n",
        "function f using v(): Set<filament::protocol::EffectOccurrence>[0,3] pure { set[] }\n",
    ] {
        refused_with(declaration, "ill_typed", "operator-ineligible");
    }
}

/// FSpec FR-828-AC-9: a clause that reads a node of its own protocol and is
/// required by it is a definition cycle; the same clause required by a
/// protocol it does not read checks.
#[trace("FSpec-TC-2068")]
#[test]
fn a_required_clause_that_reads_its_protocol_is_a_definition_cycle() {
    let due = temporal(
        "Due",
        "always holds(present(filament::protocol::delivery(P::Rcv)))",
    );
    let cyclic = format!("{due}{}", protocol("P", "requires temporal Due;"));
    refused_with(&cyclic, "invalid_package", "definition-cycle");
    // Without attempts, so neither protocol's nodes wait on the other's
    // (a clause that reads an attempt-bearing protocol and is required by a
    // second protocol is left to QSL-4240's ordering).
    let plain = |name: &str, members: &str| {
        protocol(name, members)
            .replace(
                "attempt Pay by w on M::Node::step contracts [] as (a: M::Flag) { true };\n",
                "",
            )
            .replace("effect Paid of Pay as (applied: M::Flag) { true };\n", "")
    };
    let drain = format!(
        "{due}{}{}",
        plain("P", ""),
        plain("Drain", "requires temporal Due;")
    );
    assert_eq!(refusals(&drain), Vec::new());
}

/// A clause `name` that captures `Option<Delivery>` as `d` and the message of
/// `Snd` as `o`, then asserts `body`.
fn with_captures(name: &str, body: &str) -> String {
    format!(
        "{}temporal {name} using t over (c: M::Node) on origin {{\n\
         capture d: Option<filament::protocol::Delivery> = filament::protocol::delivery(P::Rcv);\n\
         capture o: Option<filament::protocol::Message> = filament::protocol::message(P::Snd);\n\
         always holds({body}) }}\n",
        protocol("P", "")
    )
}

/// FSpec FR-828 "Identities and types" (TC-2068): an identity is compared with an
/// identity of the same kind, `Option` kept, and with `none`.
#[trace("FSpec-TC-2068")]
#[test]
fn identities_of_one_kind_compare_with_equality() {
    for body in [
        "filament::protocol::delivery(P::Rcv) = d",
        "filament::protocol::delivery(P::Rcv) != d",
        "filament::protocol::message(P::Snd) = o",
        "filament::protocol::delivery(P::Rcv) = none",
        "filament::protocol::delivery(P::Rcv) != none",
        "present(d) and filament::protocol::delivery(P::Rcv) = d",
    ] {
        assert_eq!(refusals(&with_captures("Eq", body)), Vec::new(), "{body}");
    }
}

/// FSpec FR-828 "Identities and types": identities of two kinds, or an identity and a
/// value that is not one, are not comparable; no order and no member apply.
#[trace("FSpec-TC-2068")]
#[test]
fn identities_of_different_kinds_or_a_non_identity_refuse() {
    for body in [
        "filament::protocol::delivery(P::Rcv) = o",
        "filament::protocol::message(P::Snd) = d",
        "filament::protocol::message(P::Snd) = filament::protocol::delivery(P::Rcv)",
        "filament::protocol::delivery(P::Rcv) = true",
        "filament::protocol::delivery(P::Rcv) = 1",
        "present(d) = filament::protocol::delivery(P::Rcv)",
    ] {
        let found = refusals(&with_captures("Bad", body));
        assert!(
            found.iter().any(|(code, _)| code == "ill_typed"),
            "{body}: {found:?}"
        );
    }
}

/// FSpec FR-828 "Identities and types" (TC-2068): an identity is never comparable with
/// `Bytes`, though its evaluator value is bytes. Without the same-kind guard
/// `read = n` with `n: Option<Bytes>` would type as `Option<Bytes>` against
/// `Option<Bytes>` and be admitted.
#[trace("FSpec-TC-2068")]
#[test]
fn an_identity_is_not_comparable_with_bytes() {
    for read in [
        "filament::protocol::message(P::Snd)",
        "filament::protocol::delivery(P::Rcv)",
    ] {
        for body in [
            format!("{read} = n"),
            format!("n = {read}"),
            format!("{read} != n"),
        ] {
            let text = with_captures("Bad", &body).replace(
                "always holds",
                "capture n: Option<Bytes> = none;\n always holds",
            );
            let found = refusals(&text);
            assert!(
                found.iter().any(|(code, _)| code == "ill_typed"),
                "{body}: {found:?}"
            );
        }
    }
}

/// The tuple slot used by equality is private to the identity encoding.
#[trace("FSpec-TC-2068", "FSpec-FR-322-AC-482")]
#[test]
fn an_identity_encoding_is_not_a_public_tuple_projection() {
    for body in [
        "present(d) and value(d)[0] = value(d)[0]",
        "present(o) and value(o)[0] = value(o)[0]",
    ] {
        refused_with(
            &with_captures("Bad", body),
            "ill_typed",
            "operator-ineligible",
        );
    }
}

/// The causes of every refusal of checking `declarations`.
fn causes(declarations: &str) -> Vec<crate::check::CheckCause> {
    let ctx = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}");
    let parsed = fsl_cst::parse(
        &ctx,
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
        &crate::check::TestRoute::new().exec(),
    )
    .expect("assembles");
    assembled
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
            &crate::check::TestRoute::new().exec(),
        )
        .err()
        .unwrap_or_default()
        .into_iter()
        .map(|refusal| *refusal.cause)
        .collect()
}

/// FSpec FR-828-AC-2: the refusal of a read that names a node of a kind the
/// read does not admit carries that node's kind.
#[trace("FSpec-FR-828-AC-2")]
#[test]
fn a_read_of_the_wrong_node_kind_names_the_kind() {
    let unit = format!(
        "{}{}",
        protocol("P", ""),
        temporal(
            "Bad",
            "always holds(present(filament::protocol::delivery(P::Snd)))"
        )
    );
    let kinds: Vec<_> = causes(&unit)
        .into_iter()
        .filter_map(|cause| match cause {
            crate::check::CheckCause::StepReadTargetKind { node_kind } => Some(node_kind),
            _ => None,
        })
        .collect();
    assert_eq!(kinds, vec!["send"]);
}

/// FSpec FR-828-AC-2: a read in a state clause, in a protocol `check` block
/// and by a protocol name this unit does not declare is refused.
#[trace("FSpec-FR-828-AC-2")]
#[test]
fn reads_outside_a_temporal_clause_or_of_an_undeclared_protocol_refuse() {
    let state = format!(
        "{}invariant Inv using v on M::Node at current {{ present(filament::protocol::message(P::Snd)) }}\n",
        protocol("P", "")
    );
    refused_with(&state, "ill_typed", "operator-ineligible");
    let block = protocol("P", "").replace(
        "send Snd via",
        "check Stop using v { present(filament::protocol::message(P::Snd)) };\nsend Snd via",
    );
    refused_with(&block, "ill_typed", "operator-ineligible");
    // `Imported` is a protocol of another unit: this unit declares no node
    // of it, so the read names nothing.
    let imported = temporal(
        "Imp",
        "always holds(present(filament::protocol::message(Imported::Snd)))",
    );
    refused_with(&imported, "missing_declaration", "missing-name");
}

/// The names the `missing-name` refusals of checking `declarations` spell,
/// in the order the checker reports them.
fn missing_names(declarations: &str) -> Vec<String> {
    let ctx = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}");
    let parsed = fsl_cst::parse(
        &ctx,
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
        &crate::check::TestRoute::new().exec(),
    )
    .expect("the unit assembles");
    assembled
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
            &crate::check::TestRoute::new().exec(),
        )
        .err()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|refusal| match *refusal.cause {
            crate::check::CheckCause::MissingName(spelled) => Some(spelled),
            _ => None,
        })
        .collect()
}

fn reading(body: &str) -> Vec<String> {
    missing_names(&format!(
        "{}{}",
        protocol("P", ""),
        temporal("Reads", &format!("always holds({body})"))
    ))
}

/// FSpec FR-828-AC-10: a read of a missing protocol alone is one refusal.
#[trace("FSpec-FR-828-AC-10")]
#[test]
fn a_read_of_a_missing_protocol_refuses_once() {
    assert_eq!(
        reading("present(filament::protocol::message(Nope::Snd))"),
        ["Nope::Snd"]
    );
}

/// FSpec FR-828-AC-10: a read of a missing node of a declared protocol is
/// one refusal.
#[trace("FSpec-FR-828-AC-10")]
#[test]
fn a_read_of_a_missing_node_refuses_once() {
    assert_eq!(
        reading("present(filament::protocol::message(P::Missing))"),
        ["P::Missing"]
    );
}

/// FSpec FR-828-AC-10: a read naming a missing protocol and a missing node
/// is one refusal, the protocol checked first, so the node is not reported
/// separately.
#[trace("FSpec-FR-828-AC-10")]
#[test]
fn a_read_missing_both_protocol_and_node_refuses_once_for_the_protocol() {
    assert_eq!(
        reading("present(filament::protocol::message(Nope::Missing))"),
        ["Nope::Missing"]
    );
}

/// FSpec FR-828-AC-10: several missing reads are each refused once, in
/// source order, whichever of the protocol or the node misses.
#[trace("FSpec-FR-828-AC-10")]
#[test]
fn several_missing_reads_refuse_each_once_in_source_order() {
    assert_eq!(
        reading(
            "present(filament::protocol::message(P::Gone)) \
             and present(filament::protocol::delivery(Nope::Rcv)) \
             and present(filament::protocol::message(P::Snd)) \
             and present(filament::protocol::effect(Nope::Missing)) \
             and present(filament::protocol::message(P::Gone))"
        ),
        ["P::Gone", "Nope::Rcv", "Nope::Missing", "P::Gone"]
    );
}

/// The `missing-name` and kind refusals of checking `declarations`, in the
/// order reported: `missing:<spelled>`, `kind`, or the catalog cause.
fn step_causes(declarations: &str) -> Vec<String> {
    let ctx = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}");
    let parsed = fsl_cst::parse(
        &ctx,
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
        &crate::check::TestRoute::new().exec(),
    )
    .expect("the unit assembles");
    assembled
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
            &crate::check::TestRoute::new().exec(),
        )
        .err()
        .unwrap_or_default()
        .into_iter()
        .map(|refusal| match *refusal.cause {
            crate::check::CheckCause::MissingName(spelled) => format!("missing:{spelled}"),
            crate::check::CheckCause::StepReadTargetKind { .. } => "kind".to_owned(),
            other => format!("{other:?}"),
        })
        .collect()
}

/// A clause over `P` with the given activation guard, capture initialiser
/// and `holds` condition, each a boolean or identity read expression.
fn guarded(guard: &str, capture: &str, holds: &str) -> String {
    format!(
        "{}temporal Order using t over (c: M::Node) on each (q: M::Node) when ({guard}) {{\n\
         capture d: Option<filament::protocol::Message> = {capture};\n\
         always holds({holds}) }}\n",
        protocol("P", "")
    )
}

const GUARD_READ_ONLY: &str = "present(filament::protocol::message(P::Snd))";

/// FSpec FR-828-AC-10: the misses of the `when` guard are all reported, in
/// order, once each.
#[trace("FSpec-FR-828-AC-10")]
#[test]
fn missing_reads_in_a_when_guard_are_all_reported_in_order() {
    let unit = guarded(
        "present(filament::protocol::message(Nope::Snd)) \
         and present(filament::protocol::delivery(P::Gone))",
        "filament::protocol::message(P::Snd)",
        GUARD_READ_ONLY,
    );
    assert_eq!(step_causes(&unit), ["missing:Nope::Snd", "missing:P::Gone"]);
}

/// FSpec FR-828-AC-10: across one clause the order is the guard, then the
/// captures, then the `holds` atoms.
#[trace("FSpec-FR-828-AC-10")]
#[test]
fn missing_reads_across_a_clause_are_reported_guard_captures_holds() {
    let unit = guarded(
        "present(filament::protocol::message(P::GuardGone))",
        "filament::protocol::message(P::CaptureGone)",
        "present(filament::protocol::message(P::HoldsGone))",
    );
    assert_eq!(
        step_causes(&unit),
        [
            "missing:P::GuardGone",
            "missing:P::CaptureGone",
            "missing:P::HoldsGone"
        ]
    );
}

/// FSpec FR-828-AC-10: a miss followed by a read of the wrong node kind
/// reports the miss, then the kind refusal, and stops: a later miss in the
/// `holds` atom is not reported.
#[trace("FSpec-FR-828-AC-10")]
#[test]
fn a_miss_then_a_wrong_kind_read_reports_both_and_stops() {
    let unit = guarded(
        "present(filament::protocol::message(P::Gone)) \
         and present(filament::protocol::delivery(P::Snd))",
        "filament::protocol::message(P::Snd)",
        "present(filament::protocol::message(P::LaterGone))",
    );
    assert_eq!(step_causes(&unit), ["missing:P::Gone", "kind"]);
}

/// FSpec FR-337 "`on each` activation at S3" and FR-828-AC-10: a guard
/// holding only missing reads, over a body the clause check refuses, reports
/// the guard's misses and not the body refusal (the activation wins).
#[trace("FSpec-FR-828-AC-10")]
#[test]
fn a_guard_miss_precedes_and_hides_a_body_refusal() {
    let unit = format!(
        "{}temporal Order using t over (c: M::Node) on each (q: M::Node) \
         when (present(filament::protocol::message(P::Gone))) {{\n\
         eventually[2, 1] holds(true) }}\n",
        protocol("P", "")
    );
    let control = unit.replace("present(filament::protocol::message(P::Gone))", "true");
    let body = step_causes(&control);
    assert!(
        !body.is_empty() && body.iter().all(|cause| !cause.starts_with("missing:")),
        "{body:?}"
    );
    assert_eq!(step_causes(&unit), ["missing:P::Gone"]);
}
