// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-800 to FR-802: a plan synthesis types the plan value its goal and
//! objective read (`Reach.length`, `.final`, `.initial`, `.steps`), refuses a
//! plan length that is not a non-negative integer range, and refuses a read
//! of a member the plan value does not have.

use crate::bounded::{link_dispatch, package_input_from_sources};
use crate::kernel::{admit_unit, assemble, bounds, built, integer_text, storage};
use crate::{reward_evaluator, TEST_PACKAGE_NAME};
use filament_exact::ValueType;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_semantics::check::{CheckedSynthesis, SourceCheckedGraph};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;

const SHOP: &str = "language \"ix:native\" edition \"1-draft\";
domain \"example/shop\";
object Order identity (id) {
  id: Int[0, 999];
  total: Int[0, 100];
  operation pay(): Boolean modifies self.total {
    pre CanPay { self.total > 0 };
    post Paid { self.total = pre(self.total) - 1 };
  }
}
population orders: Order;
";

/// The checked graph of a unit, read as its one synthesis.
struct Checked(SourceCheckedGraph);

impl std::ops::Deref for Checked {
    type Target = CheckedSynthesis;

    fn deref(&self) -> &CheckedSynthesis {
        self.0
            .syntheses()
            .first()
            .expect("the unit declares one synthesis")
    }
}

impl std::fmt::Debug for Checked {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&**self, formatter)
    }
}

/// Checks a unit declaring `Lengths` as `lengths` and one plan synthesis with
/// `objective` and `goal`; the checked plan synthesis, or the refusals.
fn check(lengths: &str, objective: &str, goal: &str) -> Result<Checked, String> {
    check_model(SHOP, lengths, objective, goal)
}

fn check_model(
    model_text: &str,
    lengths: &str,
    objective: &str,
    goal: &str,
) -> Result<Checked, String> {
    check_model_with_types(model_text, lengths, objective, goal, "")
}

fn check_step_sum(lengths: &str, objective: &str, goal: &str) -> Result<Checked, String> {
    check_step_sum_with_types(lengths, objective, goal, "")
}

fn check_step_sum_with_types(
    lengths: &str,
    objective: &str,
    goal: &str,
    types: &str,
) -> Result<Checked, String> {
    let model = SHOP
        .replace(
            "object Order identity (id)",
            "type OrderId = Int[0,999];\ntype OrderTotal = Int[0,100];\nobject Order identity (id)",
        )
        .replace("id: Int[0, 999]", "id: OrderId")
        .replace("total: Int[0, 100]", "total: OrderTotal");
    check_model_with_types(&model, lengths, objective, goal, types)
}

fn check_model_with_types(
    model_text: &str,
    lengths: &str,
    objective: &str,
    goal: &str,
    types: &str,
) -> Result<Checked, String> {
    check_under(
        model_text,
        lengths,
        objective,
        goal,
        types,
        CheckingLimits::default(),
    )
}

fn check_under(
    model_text: &str,
    lengths: &str,
    objective: &str,
    goal: &str,
    types: &str,
    limits: CheckingLimits,
) -> Result<Checked, String> {
    let model = fsl_cst::diagnostic::read_source(
        fsl_foundation::SourceIdentity::new("agent-ix", "test:shop-model"),
        "shop.fsl",
        model_text.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .expect("the model source is admitted");
    let packages =
        package_input_from_sources([("example/shop", &model)]).expect("the model unit compiles");
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.temporal.infinite-trace/v1\";\n\
         model M = \"example/shop\";\n\
         type Lengths = {lengths};\n\
         {types}\n\
         synthesis Reach using v grammar M::Order domain Lengths {objective} \
         satisfies {{ {goal} }};\n"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "plan-value"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .map_err(|refusal| format!("{refusal:?}"))?;
    let mut declarations = assemble(
        parsed.source().reference().clone(),
        TEST_PACKAGE_NAME.to_owned(),
        built,
        models,
        Vec::new(),
    )
    .map_err(|refusal| format!("{refusal:?}"))?;
    link_dispatch(&mut declarations, ModelNormalizationLimits::default())
        .map_err(|refusal| format!("{refusal:?}"))?;
    let graph = declarations
        .check(
            CheckMode::Linked,
            limits,
            &reward_evaluator::ZeroRewardEvaluator,
        )
        .map_err(|refusals| format!("{refusals:?}"))?;
    Ok(Checked(graph))
}

#[trace("FSpec-FR-800")]
#[test]
fn a_plan_goal_reads_the_typed_plan_value() {
    let checked = check(
        "Int[0, 3]",
        "",
        "Reach.length >= 1 and Reach.final.total >= 0 and Reach.initial.total >= 0",
    )
    .expect("the goal reads the length and the state records");
    let plan = checked
        .plan()
        .expect("a plan synthesis carries its plan value");
    assert_eq!(
        plan.shape()
            .operations()
            .iter()
            .map(|operation| operation.name())
            .collect::<Vec<_>>(),
        ["pay"]
    );
}

#[trace("FR-1036-AC-2", "FSpec-FR-322-AC-467")]
#[test]
fn a_deterministic_plan_declares_only_its_four_record_fields() {
    use filament_semantic_value::declaration::CompositeShape;

    let checked =
        check("Int[0, 3]", "", "Reach.length >= 1").expect("the deterministic plan goal checks");
    let plan = checked.plan().expect("a checked plan value");
    let facts = checked
        .plan_facts()
        .expect("a checked plan carries its facts");
    assert!(facts.probability().is_none());
    let CompositeShape::Record(fields) = built(facts.scope().types().composite(
        plan.shape().plan(),
        &bounds(),
        &storage(),
    ))
    .expect("the generated plan declaration")
    .shape() else {
        panic!("the plan value has a record declaration");
    };
    assert_eq!(
        fields.iter().map(|field| field.name()).collect::<Vec<_>>(),
        ["length", "final", "initial", "steps"]
    );
}

#[trace("FSpec-FR-802")]
#[test]
fn a_plan_objective_is_typed_without_an_expected_domain_type() {
    let checked = check("Int[0, 3]", "minimize Reach.length", "Reach.length >= 1")
        .expect("`minimize Reach.length` checks");
    assert!(checked.objective().is_some());
    assert_eq!(checked.objective_direction(), Some("minimize"));
}

#[trace("FSpec-FR-806-AC-2", "FSpec-TC-1956")]
#[test]
fn a_plan_declaration_refuses_what_the_plan_value_does_not_have() {
    let refusals = check("Int[-1, 3]", "", "Reach.length >= 1")
        .expect_err("a negative plan length is refused");
    assert!(refusals.contains("TypeMismatch"), "{refusals}");
    let refusals = check("Int[0, 3]", "minimize Reach.elapsed", "Reach.length >= 1")
        .expect_err("an untimed plan has no `elapsed`");
    assert!(
        refusals.contains("PlanUnknownField") && refusals.contains("field: \"elapsed\""),
        "{refusals}"
    );
    let refusals =
        check("Int[0, 3]", "", "Reach.unknown = 0").expect_err("an unknown plan field is refused");
    assert!(
        refusals.contains("PlanUnknownField") && refusals.contains("field: \"unknown\""),
        "{refusals}"
    );
}

/// Unbounded parameters refuse at their model signature; finite argument
/// fields retain their exact declared enum or reference type.
#[trace("FSpec-FR-800")]
#[test]
fn finite_arguments_preserve_types_and_refuse_unbounded_signatures() {
    let model = SHOP.replace("operation pay()", "operation pay(amount: Integer)");
    let refusal =
        check_model(&model, "Int[0,1]", "", "true").expect_err("Integer has no finite extent");
    assert!(refusal.contains("PlanUnboundedParameter"), "{refusal}");
    assert!(
        refusal.contains("parameter: \"amount\"")
            && refusal.contains("component: \"Integer\"")
            && refusal.contains("shop.fsl"),
        "{refusal}"
    );
    for (parameter, declarations) in [("Order", ""), ("Choice", "enum Choice { First, Second }\n")]
    {
        let model = SHOP.replace(
            "operation pay()",
            &format!("operation pay(amount: {parameter})"),
        );
        let model = model.replace("object Order", &format!("{declarations}object Order"));
        let synthesis = check_model(
            &model,
            "Int[0,1]",
            "",
            "forall(s in Reach.steps: s.arguments.amount = s.arguments.amount)",
        )
        .expect("a finite argument is carried by the sealed source record");
        let plan = synthesis.plan().unwrap();
        let fields = plan.shape().argument_fields();
        assert_eq!(fields.len(), 1);
        assert_eq!(fields[0].0, "amount");
        match parameter {
            "Order" => assert!(
                matches!(&fields[0].1, ValueType::Reference(target) if target == plan.shape().grammar())
            ),
            _ => assert!(
                matches!(&fields[0].1, ValueType::Enum(shape) if shape.variants().count() == 2)
            ),
        }
    }
    let model = SHOP
        .replace("operation pay()", "operation pay(amount: Boolean)")
        .replace(
            "population orders:",
            "type OtherAmount = Int[0,3];\nobject Other { operation change(amount: OtherAmount): Boolean; }\npopulation orders:",
        );
    let refusal = check_model(&model, "Int[0,1]", "", "true")
        .expect_err("conflicting argument fields cannot be silently omitted");
    assert!(refusal.contains("PlanUnsupported"), "{refusal}");
    assert!(
        refusal.contains("parameter amount has conflicting types or declared presence in operations pay and change"),
        "{refusal}"
    );
}

#[test]
#[trace("FSpec-FR-800", "FSpec-FR-806-AC-6")]
fn finite_arguments_keep_distinct_reference_and_enum_types_separate() {
    for (first, second, declarations) in [
        ("Order", "Other", "object Other { operation change(amount: Other); }\n"),
        ("First", "Second", "enum First { A, B } enum Second { A, B } object Other { operation change(amount: Second); }\n"),
    ] {
        let model=SHOP.replace("operation pay()",&format!("operation pay(amount: {first})"))
            .replace("population orders",&format!("{declarations}population orders"));
        let refusal=check_model(&model,"Int[0,1]","","true").expect_err("same labels or conformance cannot widen the shared argument field");
        assert!(refusal.contains("PlanUnsupported") && refusal.contains("parameter amount") && refusal.contains("operations pay and change"),"{first}/{second}: {refusal}");
    }
}

/// The existing authored Semantic-IR fixture builder can express declared
/// optional presence even though the native model-unit syntax cannot yet.
/// Equal Boolean types must not hide a presence-only arguments collision.
#[test]
#[trace("FSpec-FR-800")]
fn conflicting_declared_parameter_presence_names_both_operations() {
    use super::model_operations::{
        assemble_units, config_version_document_with_operations, empty_frame, operation,
        operation_parameter,
    };
    use serde_json::json;

    for optional_first in [false, true] {
        let required = operation(
            "acceptRequired",
            json!([operation_parameter(
                "acceptRequired",
                "amount",
                "ix://filament/native/Boolean"
            )]),
            None,
            empty_frame(),
        );
        let mut parameter =
            operation_parameter("acceptOptional", "amount", "ix://filament/native/Boolean");
        parameter["presence"] = json!("optional");
        let optional = operation("acceptOptional", json!([parameter]), None, empty_frame());
        let operations = if optional_first {
            vec![optional, required]
        } else {
            vec![required, optional]
        };
        let document = config_version_document_with_operations(operations);
        let mut declarations = assemble_units(
            &[(
                "presence-collision",
                r#"
profile v = "filament.temporal.infinite-trace/v1";
model Config = "example/config-version";
type Lengths = Int[0,1];
synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies { true };
"#,
            )],
            &[document.as_slice()],
        );
        link_dispatch(&mut declarations, ModelNormalizationLimits::default())
            .expect("the two operations link");
        let refusals = match declarations.check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &reward_evaluator::ZeroRewardEvaluator,
        ) {
            Err(refusals) => refusals,
            Ok(_) => panic!("a presence-only arguments collision must refuse"),
        };
        assert!(
            refusals
                .iter()
                .any(|refusal| matches!(refusal.cause.as_ref(),
            fsl_semantics::check::CheckCause::PlanUnsupported { form, .. }
                if form.contains("amount") && form.contains("declared presence")
                    && form.contains("acceptRequired") && form.contains("acceptOptional"))),
            "{refusals:?}"
        );
    }
}

/// Mixed receiver declarations use an existing sealed source union whose
/// members retain their exact reference payload type and settled identity.
#[test]
#[trace("FSpec-FR-800")]
fn mixed_operation_receivers_use_a_sealed_typed_union() {
    use filament_exact::{Presence, ValueType};
    use filament_semantic_value::declaration::CompositeShape;
    let model = SHOP.replace(
        "population orders",
        "object Other { operation idle(): Boolean; }\npopulation orders",
    );
    let checked = check_model(
        &model,
        "Int[1,1]",
        "",
        "forall(s in Reach.steps: s.receiver = s.receiver and s.operation = M::Op::pay and present(s.outcome_ordinal))",
    )
    .expect("the receiver and optional ordinal are source-readable");
    let plan = checked.plan().unwrap();
    let shape = plan.shape();
    let facts = checked
        .plan_facts()
        .expect("a checked plan carries its facts");
    assert_eq!(
        shape
            .operations()
            .iter()
            .map(|operation| operation.name())
            .collect::<Vec<_>>(),
        ["pay", "idle"],
        "native invocation order remains declaration order"
    );
    assert!(!facts
        .operation_enum()
        .declaration
        .declaration()
        .is_ordered());
    assert_eq!(
        facts
            .operation_enum()
            .members
            .iter()
            .map(|member| member.case())
            .collect::<Vec<_>>(),
        ["idle", "pay"],
        "unordered nominal cases use FR141 canonical order"
    );
    let handle = shape
        .receiver_union()
        .expect("distinct receiver types use a union");
    let CompositeShape::Union(members) = built(facts.scope().types().composite(
        handle,
        &bounds(),
        &storage(),
    ))
    .unwrap()
    .shape() else {
        panic!("receiver union");
    };
    assert_eq!(members.len(), 2);
    for (member, (expected_type, expected_case)) in members.iter().zip(shape.receiver_cases()) {
        assert_eq!(member.identifier(), expected_case.as_str());
        assert_eq!(
            member.positions(),
            &[ValueType::Reference(expected_type.clone())]
        );
        let sealed = member
            .member()
            .expect("a generated receiver case is sealed");
        assert_ne!(
            sealed.declaration(),
            handle,
            "private handles are not member identities"
        );
    }
    assert_eq!(
        members[0].member().unwrap().declaration(),
        members[1].member().unwrap().declaration()
    );
    let CompositeShape::Record(fields) = built(facts.scope().types().composite(
        shape.step(),
        &bounds(),
        &storage(),
    ))
    .unwrap()
    .shape() else {
        panic!("step record");
    };
    let receiver = fields
        .iter()
        .find(|field| field.name() == "receiver")
        .unwrap();
    assert_eq!(receiver.value_type(), &ValueType::Composite(handle.clone()));
    assert_eq!(receiver.presence(), Presence::Required);
    let ordinal = fields
        .iter()
        .find(|field| field.name() == "outcome_ordinal")
        .unwrap();
    assert_eq!(ordinal.value_type(), &ValueType::Integer);
    assert_eq!(ordinal.presence(), Presence::Optional);
}

/// Optional X and required Option<X> normalize to one record value type;
/// their native invocation omission flags remain a separate concern.
#[test]
#[trace("FSpec-FR-800")]
fn normalized_option_parameters_do_not_report_a_shared_record_collision() {
    use super::model_operations::{
        assemble_units, config_version_document_with_operations, empty_frame, operation,
        operation_parameter,
    };
    use serde_json::{json, Value};
    for optional_first in [false, true] {
        let required = operation(
            "requiredOption",
            json!([operation_parameter(
                "requiredOption",
                "amount",
                "ix://example/config-version/MaybeBool"
            )]),
            None,
            empty_frame(),
        );
        let mut parameter =
            operation_parameter("optionalBool", "amount", "ix://filament/native/Boolean");
        parameter["presence"] = json!("optional");
        let optional = operation("optionalBool", json!([parameter]), None, empty_frame());
        let operations = if optional_first {
            vec![optional, required]
        } else {
            vec![required, optional]
        };
        let mut document: Value =
            serde_json::from_slice(&config_version_document_with_operations(operations)).unwrap();
        let identity = "ix://example/config-version/MaybeBool";
        document["types"].as_array_mut().unwrap().push(json!({
            "identity":identity, "displayName":"MaybeBool", "kind":"option", "roles":[],
            "inner":"ix://filament/native/Boolean", "constraints":[], "extensions":[], "unknownPolicy":"reject",
            "origin":{"generated":{"generatorIdentity":identity,"generatorVersion":"1.0.0","inputIdentities":[identity]}}
        }));
        let bytes = serde_json::to_vec(&document).unwrap();
        let mut declarations = assemble_units(
            &[(
                "normalized-arguments",
                r#"
profile v = "filament.temporal.infinite-trace/v1";
model Config = "example/config-version";
type Lengths = Int[0,1];
synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies { true };
"#,
            )],
            &[bytes.as_slice()],
        );
        link_dispatch(&mut declarations, ModelNormalizationLimits::default())
            .expect("both normalized declarations admit and link");
        let refusals = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &reward_evaluator::ZeroRewardEvaluator,
            )
            .expect_err("the individual Option/optional form remains explicitly staged");
        assert!(
            refusals
                .iter()
                .any(|refusal| matches!(refusal.cause.as_ref(),
            fsl_semantics::check::CheckCause::PlanUnsupported { form, .. }
                if form.contains("amount") && !form.contains("conflicting")
                    && !(form.contains("requiredOption") && form.contains("optionalBool")))),
            "{refusals:?}"
        );
    }
}

#[trace("FSpec-FR-802-AC-1", "FSpec-TC-1952")]
#[test]
fn a_step_sum_types_its_binder_as_the_step_record() {
    let checked = check_step_sum(
        "Int[0, 3]",
        "minimize Reach.steps.sum(s => s.index + s.after.total)",
        "Reach.length >= 1",
    )
    .expect("`s` is the plan step record with `index` and `after`");
    let objective = checked.objective().expect("the objective is checked");
    assert_eq!(objective.root().value_type(), &ValueType::Integer);
    let refusals = check_step_sum(
        "Int[0, 3]",
        "minimize Reach.steps.sum(s => s.cost)",
        "Reach.length >= 1",
    )
    .expect_err("the step record has no `cost`");
    assert!(refusals.contains("cost"), "{refusals}");
}

#[trace("FSpec-FR-802-AC-1", "FSpec-FR-802-AC-7", "FSpec-TC-1952")]
#[test]
fn a_decimal_step_sum_retains_its_complete_declared_summand_type() {
    for term in [
        "let cost: Cost = if s.index < 2 then 0.10 else 0.05 in cost",
        "convert<Cost>(0.10)",
        "convert<Cost>(decimal(10,2))",
        "convert<Cost>(0.10) + 0.05",
        "let amount: Decimal[0,100;1,1;exact] = 0.1 in convert<Cost>(amount)",
    ] {
        let checked = check_step_sum_with_types(
            "Int[0, 3]",
            &format!("minimize Reach.steps.sum(s => {term})"),
            "Reach.length >= 1",
            "type Cost = Decimal[0,10000;2,2;exact];",
        )
        .expect("an FR-140 typed context supplies the complete decimal type");
        let objective = checked.objective().expect("the objective is checked");
        let ValueType::Decimal(total) = objective.root().value_type() else {
            panic!(
                "the total is a decimal: {:?}",
                objective.root().value_type()
            );
        };
        assert_eq!(integer_text(total.lower()), "0");
        assert_eq!(integer_text(total.upper()), "10000");
        assert_eq!((total.min_scale(), total.max_scale()), (2, 2));
        assert_eq!(total.rounding(), filament_exact::RoundingMode::Exact);
    }
}

#[trace("FSpec-FR-802-AC-8")]
#[test]
fn a_decimal_step_sum_without_a_typed_context_refuses_ambiguity() {
    for term in [
        "if s.index < 2 then 0.10 else 0.05",
        "if s.index < 2 then decimal(10,2) else decimal(5,2)",
        "let cost = 0.10 in cost",
    ] {
        let refusals = check_step_sum(
            "Int[0, 3]",
            &format!("minimize Reach.steps.sum(s => {term})"),
            "true",
        )
        .expect_err("the objective and decimal spelling cannot supply a type");
        assert!(refusals.contains("AmbiguousLiteral"), "{term}: {refusals}");
    }
}

#[trace("FSpec-FR-802-AC-1", "FSpec-FR-194-AC-9", "FSpec-TC-1952")]
#[test]
fn a_step_sum_whose_term_is_not_numeric_is_ill_typed() {
    for term in ["true", "s.operation", "s.after"] {
        let refusals = check_step_sum(
            "Int[0, 3]",
            &format!("minimize Reach.steps.sum(s => {term})"),
            "Reach.length >= 1",
        )
        .expect_err(term);
        assert!(refusals.contains("TypeMismatch"), "{term}: {refusals}");
    }
}

/// A synthesis goal is typed under the check's own `s3.*` limits: the goal
/// `true and true and true` holds five expression nodes (three literals under
/// two conjunctions), so `s3.nodes` 4 refuses at the fifth and 5 admits it.
#[trace("FR-255-AC-41")]
#[test]
fn a_synthesis_goal_is_typed_under_the_callers_node_limit() {
    let at = |nodes: u64| {
        check_under(
            SHOP,
            "Int[0, 3]",
            "",
            "true and true and true",
            "",
            CheckingLimits::default().with_nodes(nodes),
        )
    };
    at(5).expect("five nodes fit a limit of five");
    let refused = at(4).expect_err("five nodes pass a limit of four");
    assert!(
        refused.contains("stage: Typing, kind: Nodes, limit: 4, actual: 5"),
        "{refused}"
    );
}

/// A float occurring only in a synthesis objective activates the same literal
/// policy as other authored expressions, without a declared float type.
#[trace("FR-397-AC-10")]
#[test]
fn a_synthesis_objective_alone_admits_its_ieee_literal() {
    let checked = check(
        "Int[0, 3]",
        "minimize float64(bits:0x3ff0000000000000)",
        "true",
    )
    .expect("the objective's own IEEE literal is admitted");
    let root = checked.objective().expect("the authored objective").root();
    let ValueType::Float(float) = root.value_type() else {
        panic!(
            "the objective keeps its float type: {:?}",
            root.value_type()
        );
    };
    assert_eq!(float.width(), filament_exact::IeeeWidth::Binary64);
    assert_eq!(float.rounding(), filament_exact::RoundingMode::Exact);
    let filament_checked::node::NodeKind::Literal(literal) = root.kind() else {
        panic!("the authored IEEE literal");
    };
    let filament_exact::Value::Float(value) = &literal.0 else {
        panic!("the original literal carries an IEEE value");
    };
    assert_eq!(value.width(), filament_exact::IeeeWidth::Binary64);
    assert_eq!(value.bits(), 0x3ff0000000000000);
}

/// A float occurring only in `satisfies` selects the original IEEE policy too;
/// the otherwise integer-only plan objective supplies no float trigger.
#[trace("FR-397-AC-10", "FR-397-AC-12")]
#[test]
fn a_synthesis_predicate_alone_admits_its_ieee_literals() {
    let checked = check(
        "Int[0, 3]",
        "minimize Reach.length",
        "float64(bits:0x0000000000000000) = float64(bits:0x8000000000000000)",
    )
    .expect("the predicate's own IEEE literals are admitted");
    assert_eq!(
        checked
            .objective()
            .expect("the integer objective")
            .root()
            .value_type(),
        &ValueType::Integer
    );
    let root = checked.satisfies().root();
    assert_eq!(root.value_type(), &ValueType::Boolean);
    let filament_checked::node::NodeKind::IeeeNumericEquality(left, right) = root.kind() else {
        panic!("IEEE numeric equality: {:?}", root.kind());
    };
    for (child, bits) in [(*left, 0x0000000000000000), (*right, 0x8000000000000000)] {
        let operand = root.at(child);
        let ValueType::Float(float) = operand.value_type() else {
            panic!("the operand retains its float type");
        };
        assert_eq!(float.width(), filament_exact::IeeeWidth::Binary64);
        assert_eq!(float.rounding(), filament_exact::RoundingMode::Exact);
        let filament_checked::node::NodeKind::Literal(literal) = operand.kind() else {
            panic!("the original IEEE literal");
        };
        let filament_exact::Value::Float(value) = &literal.0 else {
            panic!("the original operand carries an IEEE value");
        };
        assert_eq!(value.width(), filament_exact::IeeeWidth::Binary64);
        assert_eq!(value.bits(), bits);
    }
}
