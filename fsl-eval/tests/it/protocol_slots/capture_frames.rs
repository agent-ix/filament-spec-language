// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-390: a capture initializer's frame holds exactly the binders the checker
//! binds before it, so a query, `let` or aggregate binder of the initializer
//! never takes the frame position of a binder that is not in scope.

use crate::support::route;
use super::*;
use filament_exact::Outcome;

/// The protocol of this fixture binds, before any capture, the `over` input
/// `input` and the activation binder `opened`. The checker's binder order for
/// every capture stage is then: the stage's own first binder (when it has
/// one), the roots, the earlier captures, and only then the initializer's
/// own `let`, query and aggregate binders.
fn source(protocol_captures: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
         model M = {:?};\n\
         protocol P using p over (input: M::Ledger) on each (opened: Boolean) when (opened) {{\n\
           {protocol_captures}\n\
           role R on M::Ledger;\n\
           compensate Refund for Main::Applied as (fwd: M::Money)\n\
             by R on M::Ledger::pay using t clock \"refund-clock\" {{\n\
             capture saved: M::Money = fwd;\n\
             capture twice: Integer = let m = fwd.amount_minor in m + m;\n\
             capture matching: Boolean = exists(o in M::orders: o.total.amount_minor = fwd.amount_minor);\n\
             activate first (trigger: M::Money) when {{ trigger.amount_minor < saved.amount_minor }} {{\n\
               capture big: Boolean = let t = trigger.amount_minor in t > 3;\n\
               capture seen: Integer = count(o in M::orders where o.total.amount_minor = trigger.amount_minor);\n\
             }}\n\
             within [0,10]; attempts 1 of M::Money;\n\
             retry (earlier: M::Money, later: M::Money) {{\n\
               earlier.amount_minor < later.amount_minor\n\
             }};\n\
             commit never;\n\
             recover (recovered: M::Money) {{ recovered.amount_minor = saved.amount_minor }};\n\
           }}\n\
           run sequence Main {{\n\
             attempt Update by R on M::Ledger::pay contracts [] as (tried: M::Money) {{ true }};\n\
             effect Applied of Update as (applied: M::Money) {{ true }};\n\
           }}\n\
           finish End as (outcome: Boolean) {{ true }};\n\
         }}\n",
        compensation_model::PACKAGE,
    )
}

const PROTOCOL_CAPTURES: &str = "capture three: Integer = let k = 2 in k + 1;\n\
     capture any_positive: Boolean = exists(o in M::orders: o.total.amount_minor > 0);\n\
     capture positives: Integer = count(o in M::orders where o.total.amount_minor > 0);\n\
     capture after_all: Boolean = three = 3;";

fn package_of(source: &str) -> Result<CheckedPackage, String> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let model = serde_json::to_vec(&compensation_model::document())
        .expect("the compensation model fixture serializes");
    let package_input = fsl_model_intake::package_input([model.as_slice()], &route::bounds(), &route::builder(route::STORAGE_BYTES)).unwrap();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("protocol-slots", "unit.native"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the capture fixture");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the capture unit");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &package_input,
        ModelNormalizationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("I1 admits the compensation model");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        models,
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the capture unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .map(CheckedPackage::link)
    .map_err(|refusals| format!("{refusals:?}"))
}

fn captures_package() -> CheckedPackage {
    package_of(&source(PROTOCOL_CAPTURES)).expect("the capture unit checks")
}

/// The frame length the slot's selection reports.
fn frame_len(
    package: &CheckedPackage,
    node: &filament_exact::NodeKey,
    member: &str,
    index: usize,
) -> usize {
    fsl_package::evaluation_view::evaluation_view(package)
        .select_protocol_slot(&fsl_package::ProtocolSlotDescriptor::new(
            node.clone(),
            member,
            Some(index),
        ), &route::bounds(), &route::builder(route::STORAGE_BYTES))
        .unwrap_or_else(|_| panic!("{member}[{index}] selects"))
        .frame_len()
}

fn completed(output: ProtocolSlotEvaluation) -> Value {
    let ProtocolSlotEvaluation::Evaluated(
        filament_eval::Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Completed(value)),
            ..
        },
        _,
    ) = output
    else {
        panic!("expected a completed capture: {output:?}");
    };
    value
}

/// FR-390-AC-3 and AC-12: the frame of protocol capture `i` is the input, the
/// activation binder and the `i` captures before it; its own binder and the
/// later captures are not in the frame, whatever `let`, query or aggregate
/// binders its initializer declares.
#[trace("FR-390-AC-3", "FR-390-AC-12")]
#[test]
fn a_protocol_capture_frame_is_the_roots_and_the_captures_before_it() {
    let package = captures_package();
    let keys = package.checked().protocol_node_keys("P").expect("P exists");
    let clause = keys.clause().cloned().expect("P has a clause");
    // `three` is a `let`, `any_positive` a query, `positives` an aggregate and
    // `after_all` reads `three` alone.
    for (index, expected) in [2, 3, 4, 5].into_iter().enumerate() {
        assert_eq!(
            frame_len(&package, &clause, "captures", index),
            expected,
            "protocol capture {index}"
        );
    }
}

/// FR-390-AC-1 and AC-2: the `let` capture of a protocol evaluates from an
/// empty supply to 2 + 1, and a later capture reads only the value supplied
/// for it.
#[trace("FR-390-AC-1", "FR-390-AC-2")]
#[test]
fn a_let_protocol_capture_evaluates_and_a_later_capture_reads_the_supplied_value() {
    let package = captures_package();
    let keys = package.checked().protocol_node_keys("P").expect("P exists");
    let clause = keys.clause().cloned().expect("P has a clause");
    let slot = |index| ProtocolSlot {
        node: clause.clone(),
        member: "captures".to_owned(),
        index: Some(index),
    };
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let three = completed(
        package
            .evaluate_protocol_slot(
                &slot(0),
                &ProtocolSupply {
                    binders: Vec::new(),
                    observation: None,
                },
                &mut meter,
            )
            .expect("a capture that reads no binder evaluates from an empty supply"),
    );
    assert!(matches!(&three, Value::Integer(value) if *value == 3_i64.into()));
    let three_binder = keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "three")
        .expect("the protocol emits the capture binder")
        .node()
        .clone();
    for (supplied, expected) in [(3_i64, true), (4, false)] {
        let after = completed(
            package
                .evaluate_protocol_slot(
                    &slot(3),
                    &ProtocolSupply {
                        binders: vec![(
                            three_binder.clone(),
                            protocol_value(SuppliedValue::Value(Value::Integer(supplied.into()))),
                        )],
                        observation: None,
                    },
                    &mut meter,
                )
                .expect("the later capture reads the supplied `three`"),
        );
        assert!(matches!(after, Value::Boolean(actual) if actual == expected));
    }
}

/// FR-390-AC-3 and AC-12: a compensation capture's frame ends at the binders
/// the checker binds before it. Registration capture `i` sees the forward
/// binder, the input, the activation binder, the four protocol captures and
/// the `i` registration captures before it; activation capture `i` sees the
/// trigger, the input, the four protocol captures, all
/// three registration captures and the `i` activation captures before it. The
/// capture's own binder is not bound, so a `let`, query or aggregate binder of
/// its initializer must not find it in the frame.
#[trace("FR-390-AC-3", "FR-390-AC-12")]
#[test]
fn a_compensation_capture_frame_ends_before_its_own_binder() {
    let package = captures_package();
    let keys = package.checked().protocol_node_keys("P").expect("P exists");
    let refund = keys.compensations()[&0].clone();
    for (index, expected) in [7, 8, 9].into_iter().enumerate() {
        assert_eq!(
            frame_len(&package, &refund, "registration_captures", index),
            expected,
            "registration capture {index}"
        );
    }
    for (index, expected) in [9, 10].into_iter().enumerate() {
        assert_eq!(
            frame_len(&package, &refund, "activation_captures", index),
            expected,
            "activation capture {index}"
        );
    }
}

/// FR-390-AC-1 and AC-2: the `let` capture of a registration and of an
/// activation evaluates to the value the spec gives, `fwd + fwd` and
/// `trigger > 3`.
#[trace("FR-390-AC-1", "FR-390-AC-2")]
#[test]
fn let_compensation_captures_evaluate_over_their_supplied_binders() {
    let package = captures_package();
    let keys = package.checked().protocol_node_keys("P").expect("P exists");
    let refund = keys.compensations()[&0].clone();
    let binder = |name: &str| {
        keys.binders()
            .iter()
            .find(|binder| binder.name() == name)
            .unwrap_or_else(|| panic!("the protocol emits binder {name}"))
            .node()
            .clone()
    };
    let run = |member: &str, index: usize, name: &str, amount: i64| {
        let meter_bounds = route::bounds();
        let mut meter = route::root(&meter_bounds);
        completed(
            package
                .evaluate_protocol_slot(
                    &ProtocolSlot {
                        node: refund.clone(),
                        member: member.to_owned(),
                        index: Some(index),
                    },
                    &ProtocolSupply {
                        binders: vec![(
                            binder(name),
                            protocol_value(SuppliedValue::Value(money(&package, amount))),
                        )],
                        observation: None,
                    },
                    &mut meter,
                )
                .expect("the capture evaluates over its supplied binder"),
        )
    };
    for amount in [0, 5, 9] {
        assert!(
            matches!(run("registration_captures", 1, "fwd", amount),
                Value::Integer(twice) if twice == (2 * amount).into()),
            "twice of {amount}"
        );
    }
    for (amount, expected) in [(3, false), (4, true), (9, true)] {
        assert!(
            matches!(run("activation_captures", 0, "trigger", amount),
                Value::Boolean(big) if big == expected),
            "big of {amount}"
        );
    }
}

/// FR-390-AC-12: a capture cannot take the name of the `over` input or of the
/// activation binder, so the capture's frame prefix cannot be cut at the
/// wrong root by a name match.
#[trace("FR-390-AC-12")]
#[test]
fn a_capture_cannot_share_a_name_with_a_root_binder() {
    for name in ["input", "opened"] {
        let refusal = package_of(&source(&format!("capture {name}: Integer = 1;")))
            .err()
            .unwrap_or_else(|| panic!("a capture named {name} checks"));
        assert!(!refusal.is_empty(), "{name}");
    }
}
