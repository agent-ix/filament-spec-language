// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original checked Text and String conversions agree with native execution.

use super::*;
use filament_eval::{Evaluation, FamilyOutcome};
use filament_exact::{
    admit_text, IeeeFlag, IeeeValue, Outcome, Refusal, SemanticStop, Stop, TextPayload, Undefined,
};
use filament_semantic_value::loss::ValueLoss;
use fsl_package::{BarePackage, BareSupply, EvaluationWitnessSupplier, SourceWitnessSupplier};
use fsl_proof_ir::law::{Law, OperationId, ScalarObservation};
use fsl_proof_ir::term::Cause;
use std::fmt::Write;

struct Conversion {
    name: &'static str,
    target: &'static str,
    operations: [OperationId; 2],
    good: [&'static str; 2],
    malformed: [(&'static str, u64); 2],
}

const CONVERSIONS: [Conversion; 6] = [
    Conversion {
        name: "integer",
        target: "Int[0, 99]",
        operations: [OperationId::TextToInteger, OperationId::StringToInteger],
        good: ["４２", "42"],
        malformed: [("+5", 0), ("４２", 0)],
    },
    Conversion {
        name: "decimal",
        target: "Decimal[0, 1000; 0, 2; nearest-even]",
        operations: [OperationId::TextToDecimal, OperationId::StringToDecimal],
        good: ["1.235"; 2],
        malformed: [(".5", 0); 2],
    },
    Conversion {
        name: "rational",
        target: "Rational[-9, 9; 1, 9]",
        operations: [OperationId::TextToRational, OperationId::StringToRational],
        good: ["6/4"; 2],
        malformed: [("1/0", 2); 2],
    },
    Conversion {
        name: "float32",
        target: "Float32[nearest-even]",
        operations: [OperationId::TextToFloat32, OperationId::StringToFloat32],
        good: ["0.1"; 2],
        malformed: [("1E3", 1); 2],
    },
    Conversion {
        name: "float64",
        target: "Float64[nearest-even]",
        operations: [OperationId::TextToFloat64, OperationId::StringToFloat64],
        good: ["0.1"; 2],
        malformed: [("５e", 2), ("５e", 0)],
    },
    Conversion {
        name: "quantity",
        target: "Quantity<m>",
        operations: [OperationId::TextToQuantity, OperationId::StringToQuantity],
        good: ["3 m"; 2],
        malformed: [("3 s", 2); 2],
    },
];

const SOURCE_TYPES: [(&str, &str); 2] = [("text", "Text[0, 64; nfkc]"), ("string", "String")];

#[test]
#[trace(
    "FSpec-FR-478-AC-2",
    "FSpec-FR-478-AC-3",
    "FSpec-FR-478-AC-13",
    "FSpec-FR-840-AC-6"
)]
fn original_text_and_string_parse_rows_match_native_completion_loss_and_malformed_stop() {
    let (bounds, storage) = execution();
    let mut source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
dimension Length;
unit m : Length = rational(1, 1);
"#
    .to_owned();
    for (family, input) in SOURCE_TYPES {
        for Conversion { name, target, .. } in &CONVERSIONS {
            writeln!(
                source,
                "function {family}_{name} using v(input: {input}): {target} pure {{ convert<{target}>(input) }}"
            )
            .unwrap();
        }
    }
    let compiled = compile_fixture(&source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    let emission = compiled.package().shared_emission();
    let rows = fsl_package::identity_rows(emission, &package, &bounds, &storage).unwrap();
    let equality = fsl_package::equality_witness(emission, &package, &bounds, &storage).unwrap();
    let bare = BarePackage::new(&package)
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &bounds,
            &storage,
        )
        .unwrap();
    let units = bare.admitted_unit_world(&bounds, &storage).unwrap();
    let identities = SourceWitnessSupplier::new(emission)
        .supply(&package, &bounds, &storage)
        .unwrap()
        .identities
        .unwrap();
    for (index, (family, _)) in SOURCE_TYPES.into_iter().enumerate() {
        for case in &CONVERSIONS {
            let name = format!("{family}_{}", case.name);
            with_conversion_goal(
                &package,
                OriginalTypes {
                    identities: &identities,
                    nominal: None,
                    quantity_scope: (case.name == "quantity").then_some(&units),
                },
                &name,
                &bounds,
                &storage,
                |goal, input| {
                    compare_with_native(goal, input, &compiled, case, index, &bounds, &storage)
                },
            );
        }
    }
}

fn with_conversion_goal(
    package: &CheckedPackageV2,
    types: OriginalTypes<'_>,
    name: &str,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
    check: impl FnOnce(Goal<'_, '_>, &ValueType),
) {
    let function = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            matches!(
                package.node_kind(&node.node_id),
                Some(CheckedNodeKind::Function(_))
            ) && node.declaration.as_ref().is_some_and(|declaration| {
                declaration.qualified_name.len() == 1
                    && declaration.qualified_name[0].as_ref() == name
            })
        })
        .unwrap_or_else(|| panic!("strict package has no authored function {name}"));
    let declaration = function
        .occurrences
        .iter()
        .find(|occurrence| occurrence.role == CheckedOccurrenceRole::Declaration)
        .unwrap();
    let original = Occurrence::from_checked(package, &function.node_id, declaration).unwrap();
    let (_, body) = checked_function_parts(&function.body).unwrap();
    let CheckedTerm::Reference { target: result } = body else {
        panic!("one authored conversion body");
    };
    let result_type = package
        .project_exact_type_bounded(result, types.identities, bounds, storage)
        .unwrap();
    let selected = MemberOrigin::Function(original);
    let census = original_reads(
        selected,
        RuleKind::Function,
        original,
        &Invocation::<&str, Abi>::InputsOnly,
        bounds,
        storage,
    )
    .unwrap();
    let mut bindings = census.bindings();
    let binding = bindings.next().expect("one original source operand");
    assert!(bindings.next().is_none());
    let input_type = package
        .project_exact_type_bounded(binding.target(), types.identities, bounds, storage)
        .unwrap();
    let member = OriginalMember {
        occurrence: original,
        selected,
        types: &types,
        rule: RuleKind::Function,
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads: vec![
            binding.project(input_type.value_type()).unwrap(),
            ReadSite::project(original, Phase::Entry, 0, body, result_type.value_type()),
        ],
        invocation: Invocation::InputsOnly,
    };
    let prepared = prepare_member(&member, bounds, storage)
        .unwrap_or_else(|failure| panic!("{name} checked preparation failed: {failure:?}"));
    check(
        prepared.program().goals().next().unwrap(),
        input_type.value_type(),
    );
}

fn parse_input(
    spelling: &str,
    domain: &ValueType,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> Value {
    match domain {
        ValueType::Text(text) => {
            let payload = TextPayload::construct(spelling, None, bounds, storage).unwrap();
            Value::Text(
                admit_text(&payload, text, bounds, storage)
                    .completed()
                    .unwrap(),
            )
        }
        ValueType::String => Value::string(spelling, bounds, storage).unwrap(),
        other => panic!("expected original Text or String input, got {other:?}"),
    }
}

enum Expected {
    Value,
    Malformed(u64),
    OutsideIntegerDomain,
}

fn compare_with_native(
    goal: Goal<'_, '_>,
    input: &ValueType,
    compiled: &CheckedClosureCompilation,
    case: &Conversion,
    index: usize,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) {
    let conversion = goal
        .program()
        .site_instructions()
        .find(|instruction| instruction.id() == goal.site())
        .expect("the authored conversion supplies the goal");
    let Op::Apply(law_id) = conversion.operation() else {
        panic!("the goal must run the checked conversion");
    };
    let Some(Law::Catalog(law)) = goal.program().law(*law_id) else {
        panic!("the operation must supply the original catalog law");
    };
    assert_eq!(law.operation(), case.operations[index]);
    assert!(std::ptr::eq(
        law.checked(),
        conversion.checked_application().unwrap()
    ));
    assert_eq!(conversion.inputs().len(), 1);

    let handle = compiled.handle();
    let key = compiled
        .context()
        .wire_graph()
        .key(&goal.origin().original().node_id, bounds, storage)
        .unwrap();
    let selection = handle
        .lookup_callable(handle.package_name(), &key, bounds, storage)
        .unwrap();
    let environment = fsl_replay::ApplicationEnvironment::new(Default::default());
    let (parameters, _) = checked_function_parts(&goal.origin().original().body).unwrap();
    let [CheckedTerm::Reference { target: parameter }] = parameters else {
        panic!("one authored conversion argument");
    };
    let (malformed, scalar_index) = case.malformed[index];
    let mut inputs = vec![
        (case.good[index], Expected::Value),
        (malformed, Expected::Malformed(scalar_index)),
    ];
    if case.name == "float64" && index == 0 {
        inputs.push(("⑩e!", Expected::Malformed(3)));
    }
    if case.name == "integer" {
        inputs.push(("100", Expected::OutsideIntegerDomain));
    }
    for (spelling, expected) in inputs {
        let argument = || parse_input(spelling, input, bounds, storage);
        let mut registry = handle.registry();
        let mut context =
            fsl_eval::context::EvalContext::route_root_with_owner(bounds, storage.clone());
        let native = registry
            .begin_call_default(
                &selection,
                vec![argument()],
                &environment,
                context.exec_mut(),
            )
            .unwrap()
            .run()
            .unwrap();
        let native_operation = native.stop.as_ref().and_then(|stop| stop.operation);
        if matches!(expected, Expected::Malformed(_)) {
            let operation = conversion.checked_application().unwrap().identity().unwrap();
            assert_eq!(native_operation, Some(operation));
        } else {
            assert_eq!(native_operation, None);
        }
        let mut events = Vec::new();
        let mut read = false;
        let checked = goal
            .evaluate_observing(
                |_, site| {
                    assert_eq!(site.read().binding().unwrap().target(), parameter);
                    assert!(!std::mem::replace(&mut read, true));
                    Eval::Val(argument(), ())
                },
                |site, observation| {
                    assert_eq!(site, conversion.id());
                    events.push(observation);
                    Ok(())
                },
            )
            .unwrap();
        assert!(read);
        if matches!(expected, Expected::Value) {
            let FamilyOutcome::Evaluated(Outcome::Completed(native_value)) = &native.outcome else {
                panic!(
                    "{case_name} {spelling:?} native failure: {native:?}",
                    case_name = case.name
                );
            };
            let Eval::Val(GoalValue::Defined(checked_value), ()) = checked else {
                panic!(
                    "{case_name} {spelling:?} checked failure: {checked:?}",
                    case_name = case.name
                );
            };
            let domain = conversion.site().unwrap().read().domain();
            assert_value(&checked_value, domain, case);
            assert_value(native_value, domain, case);
            assert_events(events, native, case);
        } else {
            assert_fault(native, checked, expected, conversion.id(), *law_id);
            assert!(events.is_empty());
        }
    }
}

fn assert_fault(
    native: Evaluation,
    checked: Eval<GoalValue, ()>,
    expected: Expected,
    site: fsl_proof_ir::term::SiteId,
    law: fsl_proof_ir::term::LawId,
) {
    assert!(native.location.is_some());
    let FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(native))) = native.outcome else {
        panic!("the original native conversion must stop");
    };
    match (checked, expected) {
        (
            Eval::Undefined(reached, Cause::Semantic(reached_law, cause)),
            Expected::Malformed(scalar_index),
        ) => {
            assert_eq!((reached, reached_law), (site, law));
            assert_eq!(cause, native);
            assert_eq!(
                cause,
                SemanticStop::Undefined(Undefined::MalformedNumber { scalar_index })
            );
        }
        (
            Eval::Refused(reached, Cause::Semantic(reached_law, cause)),
            Expected::OutsideIntegerDomain,
        ) => {
            assert_eq!((reached, reached_law), (site, law));
            assert_eq!(cause, native);
            assert!(matches!(
                cause,
                SemanticStop::Refused(Refusal::IntegerOutOfDomain { .. })
            ));
        }
        (other, _) => panic!("unexpected checked conversion outcome: {other:?}"),
    }
}

fn assert_value(actual: &Value, domain: &ValueType, case: &Conversion) {
    match (case.name, actual) {
        ("integer", Value::Integer(value)) => assert_eq!(value, &Integer::from(42_i64)),
        ("decimal", Value::Decimal(value)) => {
            assert_eq!(
                value.representation().coefficient(),
                &Integer::from(124_i64)
            );
            assert_eq!(value.representation().scale(), 2);
        }
        ("rational", Value::Rational(value)) => {
            assert_eq!(value.numerator(), &Integer::from(3_i64));
            assert_eq!(value.denominator(), &Integer::from(2_i64));
        }
        ("float32", Value::Float(value)) => assert_eq!(*value, IeeeValue::binary32(0x3dcc_cccd)),
        ("float64", Value::Float(value)) => {
            assert_eq!(*value, IeeeValue::binary64(0x3fb9_9999_9999_999a))
        }
        ("quantity", Value::Quantity(value)) => {
            let ValueType::Quantity(unit) = domain else {
                panic!("the authored target retains its declared unit");
            };
            assert_eq!(value.unit(), unit);
            assert_eq!(value.magnitude().numerator(), &Integer::from(3_i64));
            assert_eq!(value.magnitude().denominator(), &Integer::one());
        }
        (name, value) => panic!("unexpected {name} conversion value: {value:?}"),
    }
}

fn assert_events(events: Vec<ScalarObservation>, native: Evaluation, case: &Conversion) {
    let native_events = native
        .losses
        .into_iter()
        .map(|entry| match entry.loss {
            ValueLoss::Decimal(loss) => ScalarObservation::DecimalLoss(loss),
            ValueLoss::IeeeFlags(flags) => ScalarObservation::IeeeFlags(flags),
            other => panic!("unexpected native parse loss: {other:?}"),
        })
        .collect::<Vec<_>>();
    assert_eq!(events, native_events);
    match (case.name, events.as_slice()) {
        ("decimal", [ScalarObservation::DecimalLoss(loss)]) => {
            assert_eq!(loss.rounded_coefficient(), &Integer::from(124_i64));
            assert_eq!(loss.rounded_scale(), 2);
        }
        ("float32" | "float64", [ScalarObservation::IeeeFlags(flags)]) => {
            assert_eq!(flags.iter().collect::<Vec<_>>(), [IeeeFlag::Inexact]);
        }
        ("integer" | "rational" | "quantity", []) => {}
        (name, losses) => panic!("unexpected observations for {name}: {losses:?}"),
    }
}
