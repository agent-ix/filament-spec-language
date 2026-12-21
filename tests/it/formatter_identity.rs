// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-003: actual checked identities through S1, S2, S3 and S4.

use filament_semantic_value::checking::CheckMode;
use fsl_package::EmitLimits;
use std::collections::BTreeMap;

use fsl_foundation::SourceIdentity;
use fsl_replay::spine::DependencyInput;
use ix_trace_rs::trace;

use crate::support::front_end::{emitted, semantic_graph_without_regions};

#[trace("TC-931", "FR-003-AC-3", "FR-003-AC-9")]
#[test]
fn exact_format_output_bound_keeps_the_original_checked_identity() {
    let text = format!(
        "{}\n// café λ\n",
        include_str!("../fixtures/spine-compile.native")
    );
    let source = SourceIdentity::new("test", "format-output-bound");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        source.clone(),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    assert!(parsed.is_admissible());
    let complete = fsl_cst::format::format_with_limits(
        &parsed,
        fsl_cst::format::FormatLimits::default().with_output_bytes(usize::MAX),
    )
    .unwrap();
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = DependencyInput::default();
    emitted(
        source,
        "unit.native",
        text.as_bytes(),
        &packages,
        &dependencies,
    )
    .expect("the original fixture reaches public S4");
    for bound in [complete.len(), complete.len() + 1] {
        let limits = fsl_cst::format::FormatLimits::default().with_output_bytes(bound);
        let formatted = fsl_cst::format::format_with_limits(&parsed, limits).unwrap();
        assert_eq!(formatted, complete);
        let identity = SourceIdentity::new("test", "format-output-bound");
        let reparsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            identity.clone(),
            "unit.native",
            formatted.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        assert!(reparsed.is_admissible());
        assert_eq!(
            fsl_cst::format::format_with_limits(&reparsed, limits).unwrap(),
            formatted
        );
        emitted(
            identity,
            "unit.native",
            formatted.as_bytes(),
            &packages,
            &dependencies,
        )
        .expect("the bounded formatted fixture reaches public S4");
    }
}

#[path = "../../fsl-semantics/tests/it/model_operations.rs"]
#[expect(
    dead_code,
    reason = "two model APIs belong to the owning observation tests"
)]
mod semantic_models;

#[path = "../support/decimal_value_fixture.rs"]
mod producer_decimal_fixture;

/// Reader-owned negatives use actual producer bytes, sharing the authored
/// fixtures with the neutral model controls.
mod producer_validation {
    use super::{producer_decimal_fixture as decimal, semantic_models};
    use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};
    use fsl_semantics::model::intake::ReadFailure;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    fn valid(document: &Value) {
        fsl_model_intake::parse_document(
            &serde_json::to_vec(document).unwrap(),
            fsl_foundation::IntakeLimits::default(),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("the actual producer accepts the base before mutation");
    }

    fn refused(document: &Value) -> ModelRefusal {
        match fsl_model_intake::parse_document(
            &serde_json::to_vec(document).unwrap(),
            fsl_foundation::IntakeLimits::default(),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect_err("producer-invalid bytes create no neutral package document") {
            ReadFailure::Refused(refusal) => refusal,
            ReadFailure::Stopped(stop) => panic!("bounded producer fixture stopped: {stop:?}"),
        }
    }

    fn query(parameters: Value) -> Value {
        semantic_models::operation(
            "advance",
            parameters,
            Some("ix://filament/native/Integer"),
            semantic_models::empty_frame(),
        )
    }

    fn operations(operations: Vec<Value>) -> Value {
        serde_json::from_slice(&semantic_models::config_version_document_with_operations(
            operations,
        ))
        .unwrap()
    }

    #[trace("FR-056-AC-63", "FR-260-AC-6")]
    #[test]
    fn policy_less_cash_alias_member_refuses_once() {
        let document = decimal::policy_less_cash_alias_document();
        let mut with_policy = document.clone();
        decimal::type_mut(&mut with_policy, "Cash")["decimal"] =
            json!({"precision": 5, "scale": 2});
        valid(&with_policy);
        let refusal = refused(&document);
        assert_eq!(refusal.code.as_str(), "invalid_model_binding");
        assert!(
            matches!(&refusal.cause, ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
            if node == "ix://test/decimal/Meter/cash" && member.to_string() == "TypeDefinition.fields[8]"),
            "{refusal:?}"
        );
        assert!(
            refusal.detail.contains("DECIMAL_POLICY_MISSING"),
            "{refusal:?}"
        );
        assert!(
            refusal.detail.contains("/ir/types/8/target")
                && refusal.detail.contains("ix://test/decimal/Cash"),
            "{refusal:?}"
        );
    }

    #[trace("FR-056-AC-19", "FR-260-AC-6")]
    #[test]
    fn cyclic_decimal_alias_refuses_at_intake() {
        let mut document = decimal::golden();
        let amount = decimal::rename_rate_to_amount(&mut document);
        amount["constraints"] = json!([]);
        amount["decimal"] = json!({"precision": 5, "scale": 2});
        valid(&document);
        decimal::type_mut(&mut document, "Amount")["target"] = json!("ix://test/decimal/Amount");
        let refusal = refused(&document);
        assert_eq!(refusal.code.as_str(), "invalid_model_binding");
        assert!(
            matches!(&refusal.cause, ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
            if node == "ix://test/decimal/Amount" && member.to_string() == "TypeDefinition.target"),
            "{refusal:?}"
        );
        assert!(refusal.detail.contains("ALIAS_CYCLE"), "{refusal:?}");
    }

    #[trace("FR-056-AC-72")]
    #[test]
    fn decimal_policy_defects_refuse_once() {
        valid(&decimal::golden());
        for (name, document, cause, diagnostic, _) in
            decimal::policy_defects().into_iter().filter(|case| case.4)
        {
            let refusal = refused(&document);
            assert_eq!(
                refusal.code.as_str(),
                "invalid_model_binding",
                "{name}: {refusal:?}"
            );
            assert_eq!(refusal.cause.as_str(), cause, "{name}: {refusal:?}");
            assert!(
                matches!(
                    refusal.cause,
                    ModelRefusalCause::IntakeMalformedDeclaration { .. }
                ),
                "{name}: {refusal:?}"
            );
            assert!(refusal.detail.contains(diagnostic), "{name}: {refusal:?}");
        }
    }

    #[trace("FR-512-AC-1")]
    #[test]
    fn a_population_cannot_acquire_an_operations_member() {
        let mut document = operations(vec![]);
        valid(&document);
        document["populations"][0]["operations"] = json!([query(json!([]))]);
        let refusal = refused(&document);
        assert_eq!(refusal.code.as_str(), "invalid_model_binding");
        assert!(
            refusal.detail.contains("/ir/populations/0") && refusal.detail.contains("operations"),
            "{refusal:?}"
        );
    }

    fn repeated_parameter_name_document() -> Value {
        let first = semantic_models::operation_parameter(
            "advance",
            "amount",
            "ix://filament/native/Integer",
        );
        let mut second = semantic_models::operation_parameter(
            "advance",
            "other",
            "ix://filament/native/Integer",
        );
        second["name"] = json!("amount");
        operations(vec![query(json!([first, second]))])
    }

    fn repeated_parameter_name_refusal(document: &Value) {
        let owner = document["types"]
            .as_array()
            .unwrap()
            .iter()
            .position(|node| node["identity"] == "ix://example/config-version/ConfigVersion")
            .unwrap();
        let refusal = refused(document);
        assert_eq!(refusal.code.as_str(), "invalid_model_binding");
        assert!(refusal.detail.contains("DUPLICATE_PARAM"), "{refusal:?}");
        assert!(
            refusal
                .detail
                .contains(&format!("/ir/types/{owner}/operations/0/params/1/name")),
            "{refusal:?}"
        );
        assert!(
            matches!(&refusal.cause, ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
            if member.to_string() == "TypeDefinition.operations[0].params[1].name"),
            "{refusal:?}"
        );
    }

    #[trace("FR-512-AC-8", "FR-260-AC-6")]
    #[test]
    fn duplicate_parameter_names_preserve_the_readers_exact_repeated_name() {
        valid(&operations(vec![query(json!([]))]));
        repeated_parameter_name_refusal(&repeated_parameter_name_document());
    }

    #[trace("FR-512-AC-8", "FR-512-AC-17", "FR-260-AC-6")]
    #[test]
    fn unrelated_record_order_keeps_the_readers_repeated_parameter_name_pointer() {
        let mut document = repeated_parameter_name_document();
        document["types"].as_array_mut().unwrap().insert(
            0,
            semantic_models::wire_type(
                "ix://example/config-version/Unrelated",
                "object_type",
                json!({"fields": [], "operations": [], "supertypes": []}),
            ),
        );
        repeated_parameter_name_refusal(&document);
        document["types"].as_array_mut().unwrap().reverse();
        repeated_parameter_name_refusal(&document);
    }

    #[trace(
        "FR-056-AC-19",
        "FR-056-AC-26",
        "FR-056-AC-30",
        "FR-512-AC-4",
        "FR-512-AC-7",
        "FR-260-AC-6"
    )]
    #[test]
    fn duplicate_reader_identities_keep_the_second_member_and_all_reader_details() {
        let operation = query(json!([]));
        valid(&operations(vec![operation.clone()]));
        let duplicate_operation = operations(vec![operation.clone(), operation]);
        let parameter = semantic_models::operation_parameter(
            "advance",
            "amount",
            "ix://filament/native/Integer",
        );
        let operation = query(json!([parameter.clone(), parameter]));
        let mut with_bad_frame = operation.clone();
        with_bad_frame["frame"]["modifies"] =
            json!(["ix://example/config-version/ConfigVersion/missingField"]);
        let first = refused(&operations(vec![with_bad_frame]));
        assert!(
            matches!(&first.cause, ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
            if node == "ix://example/config-version/ConfigVersion/advance"
                && member.to_string() == "Operation.frame.modifies[0]"),
            "{first:?}"
        );
        let frame = first
            .detail
            .find("UNRESOLVED_FRAME_PATH")
            .expect("first reader error");
        let identity = first
            .detail
            .find("DUPLICATE_IDENTITY")
            .expect("retained identity diagnostic");
        let parameter = first
            .detail
            .find("DUPLICATE_PARAM")
            .expect("retained parameter diagnostic");
        assert!(frame < identity && identity < parameter, "{first:?}");
        for (document, node, path, parameter) in [
            (
                duplicate_operation,
                "ix://example/config-version/ConfigVersion/advance",
                "TypeDefinition.operations[1]",
                false,
            ),
            (
                operations(vec![operation]),
                "ix://example/config-version/ConfigVersion/advance/amount",
                "TypeDefinition.operations[0].params[1]",
                true,
            ),
        ] {
            let refusal = refused(&document);
            assert_eq!(refusal.code.as_str(), "invalid_model_binding");
            assert!(
                matches!(&refusal.cause, ModelRefusalCause::ConflictingBinding { key, member: Some(member) }
                if key.node == node && member.to_string() == path),
                "{refusal:?}"
            );
            assert!(refusal.detail.contains("DUPLICATE_IDENTITY"), "{refusal:?}");
            if parameter {
                assert!(refusal.detail.contains("DUPLICATE_PARAM"), "{refusal:?}");
            }
        }
        let mut document = operations(vec![]);
        let mut construct = semantic_models::wire_construct(
            "variant_type",
            "filament.meaning.model.variant-type/v1",
            json!({"variants": "required"}),
        );
        construct["construct"]["shape"] = json!("enumeration");
        document["constructs"]
            .as_array_mut()
            .unwrap()
            .push(construct);
        let case = |name| {
            json!({
                "identity": "ix://example/config-version/variant/Tier-Gold", "name": name,
                "origin": {"source": {"sourceIdentity": "ix://example/config-version/spec", "path": "tier.fspec", "startLine": 10, "startColumn": 3}},
            })
        };
        document["types"]
            .as_array_mut()
            .unwrap()
            .push(semantic_models::wire_type(
                "ix://example/config-version/Tier",
                "variant_type",
                json!({"variants": [case("Gold")]}),
            ));
        valid(&document);
        let owner = document["types"].as_array().unwrap().len() - 1;
        for names in [["Gold", "Gold"], ["Gold", "Silver"], ["Silver", "Gold"]] {
            document["types"][owner]["variants"] = json!([case(names[0]), case(names[1])]);
            let refusal = refused(&document);
            assert!(
                matches!(&refusal.cause, ModelRefusalCause::ConflictingBinding { key, member: Some(member) }
                if key.node == "ix://example/config-version/variant/Tier-Gold" && member.to_string() == "TypeDefinition.variants[1]"),
                "{refusal:?}"
            );
            assert!(refusal.detail.contains("DUPLICATE_IDENTITY"), "{refusal:?}");
        }
    }
}

#[trace("TC-897", "FR-056-AC-43", "FR-260-AC-6")]
#[test]
fn the_outer_adapter_requires_a_decimal_parameter_policy() {
    let mut parameter = semantic_models::operation_parameter(
        "attemptUpdate",
        "note",
        "ix://filament/native/Decimal",
    );
    let document = |parameter| {
        semantic_models::config_version_document(
            semantic_models::attempt_update(
                serde_json::json!([parameter]),
                serde_json::json!({"modifies": [], "creates": [], "deletes": []}),
            ),
            Vec::new(),
            Vec::new(),
            serde_json::json!([]),
        )
    };
    parameter["decimal"] = serde_json::json!({"precision": 5, "scale": 2});
    fsl_model_intake::parse_document(
        &document(parameter.clone()),
        fsl_foundation::IntakeLimits::default(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the producer fixture admits with its authored policy before mutation");
    parameter
        .as_object_mut()
        .expect("the parameter is an object")
        .remove("decimal")
        .expect("remove only the admitted Decimal policy");
    let refused = fsl_model_intake::parse_document(
        &document(parameter.clone()),
        fsl_foundation::IntakeLimits::default(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect_err("the actual producer adapter rejects a missing Decimal policy");
    let refused = match refused {
        fsl_model_intake::ReadFailure::Refused(refusal) => refusal,
        fsl_model_intake::ReadFailure::Stopped(stop) => {
            panic!("bounded producer fixture stopped: {stop:?}")
        }
    };
    assert_eq!(refused.code.as_str(), "invalid_model_binding");
    assert!(
        matches!(
            &refused.cause,
            fsl_semantics::model::refusal::ModelRefusalCause::IntakeMalformedDeclaration {
                node, member, ..
            } if node == "ix://example/config-version/ConfigVersion/attemptUpdate/note"
                && member.to_string() == "TypeDefinition.operations[0].params[0]"
        ),
        "{refused:?}"
    );
    assert!(
        refused.detail.contains("DECIMAL_POLICY_MISSING"),
        "{refused:?}"
    );
    assert!(
        refused.detail.contains("/ir/types/1/operations/0/params/0"),
        "{refused:?}"
    );
    assert!(
        refused
            .detail
            .contains(parameter["identity"].as_str().expect("parameter identity")),
        "{refused:?}"
    );
}

mod protocol_attempt_fixture {
    use fsl_semantics as semantics;
    include!("../../fsl-semantics-check/tests/fixtures/protocol_attempt.rs");
}

fn private_tc465_identity(document: Vec<u8>) {
    private_state_source_identity(document, semantic_models::TC465_CLAUSES);
}

fn private_state_source_identity(document: Vec<u8>, body: &str) {
    let declarations = semantic_models::admit_and_assemble_with_body(&document, body)
        .expect("the original private TC465 fixture assembles");
    let graph = declarations
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("original private TC465 S3: {refusals:?}"));
    let original = fsl_package::emit(
        &fsl_package::CheckedPackage::link(graph),
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .unwrap_or_else(|refusal| panic!("original private TC465 public S4: {refusal:?}"));
    assert!(
        original.omitted().is_empty(),
        "private TC465 original S4 omissions"
    );
    let (text, packages) = semantic_models::config_unit_with_body(&document, body);
    emitted(
        SourceIdentity::new("test", "tc-459"),
        "unit.native",
        text.as_bytes(),
        &packages,
        &DependencyInput::default(),
    )
    .unwrap_or_else(|refusal| panic!("private TC465 formatter spine: {refusal:?}"));
}

macro_rules! private_tc465_cases {
    ($($name:ident => $document:expr),+ $(,)?) => {
        $(
            #[trace("FR-003-AC-9")]
            #[test]
            fn $name() { private_tc465_identity($document); }
        )+
    };
}

private_tc465_cases! {
    private_tc465_base_keeps_format_identity => semantic_models::tc465_document(),
    private_tc465_parent_only_frame_keeps_format_identity =>
        semantic_models::tc465_document_with_frame_modifies_parent_only(),
    private_tc465_set_field_keeps_format_identity => semantic_models::tc465_document_with_set_field(),
    private_tc465_note_type_keeps_format_identity => semantic_models::tc465_document_with_note_type(),
    private_tc465_tag_field_keeps_format_identity =>
        semantic_models::tc465_document_with_tag_type_sharing_a_field_name(),
    private_tc465_redefined_field_keeps_format_identity =>
        semantic_models::tc465_document_with_sub_redefining_version_number(),
    private_tc465_subtype_keeps_format_identity => semantic_models::tc465_document_with_sub_subtype(),
    private_tc465_archive_keeps_format_identity => semantic_models::tc465_document_with_archive_population(),
    private_tc465_narrow_archive_frame_keeps_format_identity =>
        semantic_models::tc465_document_with_archive_population_and_narrow_frame(),
    private_tc465_unrelated_population_keeps_format_identity =>
        semantic_models::with_unrelated_population(semantic_models::tc465_document()),
    private_tc465_version_only_frame_keeps_format_identity =>
        semantic_models::tc465_document_with(semantic_models::attempt_update_modifies_version_number()),
    private_tc465_deep_hierarchy_keeps_format_identity => semantic_models::tc465_deep_hierarchy_document(70),
    private_tc465_creates_subtype_keeps_format_identity => semantic_models::tc465_creates_subtype_document(),
}

#[trace("FR-003-AC-9")]
#[test]
fn private_frame_clause_source_keeps_format_identity() {
    private_state_source_identity(
        semantic_models::frame_test_document(),
        semantic_models::FRAME_CLAUSES,
    );
}

macro_rules! private_argument_cases {
    ($($name:ident => $factory:ident),+ $(,)?) => {
        $(
            #[trace("FR-003-AC-9")]
            #[test]
            fn $name() {
                let (document, body) = semantic_models::$factory();
                private_state_source_identity(document, &body);
            }
        )+
    };
}

private_argument_cases! {
    private_flag_clause_keeps_format_identity => tc464_flag_source,
    private_sub_target_clause_keeps_format_identity => tc464_sub_target_source,
    private_integer_argument_clause_keeps_format_identity => tc464_integer_argument_source,
}

fn protocol_attempt_identity(declarations: &str) {
    let text = format!("{}{declarations}\n", protocol_attempt_fixture::HEADER);
    let compile = |text: &str, revision: &str| {
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("a", "u"),
            "unit.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let forms = fsl_forms::build_unit(&parsed).unwrap();
        let declarations = fsl_semantics::check::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_string(),
            forms,
            vec![protocol_attempt_fixture::m_actor_model()],
            Vec::new(),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("the actual original SelectedModel resolves the protocol");
        let graph = declarations
            .check(
                CheckMode::Linked,
                filament_semantic_value::checking::CheckingLimits::default(),
                &crate::reward_evaluator::ZeroRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("{revision}: protocol S3 refuses: {refusals:?}"));
        let emission = fsl_package::emit(
            &fsl_package::CheckedPackage::link(graph),
            &fsl_package::EmitRequest::new(EmitLimits::fixture()),
        )
        .unwrap_or_else(|refusal| panic!("{revision}: protocol public S4 refuses: {refusal:?}"));
        assert!(emission.omitted().is_empty(), "protocol S4 omissions");
        parsed
    };
    let parsed = compile(&text, "1");
    let formatted = fsl_cst::format::format_with_limit(&parsed, usize::MAX).unwrap();
    let reparsed = compile(&formatted, "1-formatted");
    assert_eq!(
        fsl_cst::format::format_with_limit(&reparsed, usize::MAX).unwrap(),
        formatted,
        "private protocol second-pass bytes"
    );
}

#[trace("FR-003-AC-9")]
#[test]
fn private_protocol_empty_attempt_keeps_format_identity() {
    protocol_attempt_identity(&protocol_attempt_fixture::attempt_flow("Flow", ""));
}

#[trace("FR-003-AC-9")]
#[test]
fn private_protocol_shared_binder_keeps_format_identity() {
    protocol_attempt_identity(&protocol_attempt_fixture::shared_binder_protocols());
}

#[trace("FR-003-AC-9")]
#[test]
fn private_protocol_named_contract_keeps_format_identity() {
    let source =
        include_str!("../../fsl-semantics-check/src/check/protocol_clause/tests/attempts.rs");
    let template = function_literal(
        source,
        "an_empty_contracts_list_binds_with_no_refusal",
        "post Done ",
    );
    let declarations = template
        .replacen(
            "{}",
            &protocol_attempt_fixture::attempt_flow("Flow", "Done"),
            1,
        )
        .replace("{{", "{")
        .replace("}}", "}");
    protocol_attempt_identity(&declarations);
}

// Reuse the owning model constructors and authored clause literals. Each case
// remains a separate test so an original S4 refusal cannot hide later cases.
fn state_fixture(case: usize) -> (Vec<u8>, String) {
    use semantic_models as models;
    use serde_json::json;

    let fixture = include_str!("../../fsl-semantics/tests/it/state_clauses.rs");
    let update = || {
        models::operation(
            "attemptUpdate",
            json!([]),
            Some("ix://filament/native/Boolean"),
            json!({
                "modifies": [models::config_version_identity("versionNumber")],
                "creates": [], "deletes": []
            }),
        )
    };
    let literal = |function, prefix| function_literal(fixture, function, prefix);
    match case {
        0..=4 => {
            let document =
                models::config_version_document(update(), Vec::new(), Vec::new(), json!([]));
            let parent = source_literal(fixture, "PARENT_ORDER");
            let cycle = source_literal(fixture, "NO_CYCLE");
            let unchanged = source_literal(fixture, "VERSION_UNCHANGED");
            let body = match case {
                0 => format!("{parent}{cycle}{unchanged}"),
                1 => format!("{parent}{cycle}"),
                2 => format!("{unchanged}{cycle}{parent}"),
                3 => format!(
                    "{parent}{cycle}{unchanged}{}",
                    parent.replacen("ParentOrder", "ParentOrder2", 1)
                ),
                4 => literal(
                    "a_postcondition_reads_result_typed_as_the_operations_result",
                    "post R ",
                ),
                _ => unreachable!("bounded case range"),
            };
            (document, body)
        }
        5..=6 => (
            models::config_version_document(
                models::operation(
                    "attemptUpdate",
                    json!([]),
                    Some("ix://filament/native/Boolean"),
                    json!({
                        "modifies": [models::config_version_identity("versionNumber"),
                            models::config_version_identity("parent")],
                        "creates": [], "deletes": []
                    }),
                ),
                Vec::new(),
                Vec::new(),
                json!([]),
            ),
            literal(
                "postconditions_of_an_operation_that_modifies_parent",
                if case == 5 { "post B " } else { "post E " },
            ),
        ),
        7..=9 => (
            models::config_version_document(
                models::operation(
                    "probe",
                    json!([models::operation_parameter(
                        "probe",
                        "target",
                        "ix://example/config-version/ConfigVersion"
                    )]),
                    None,
                    models::empty_frame(),
                ),
                Vec::new(),
                Vec::new(),
                json!([]),
            ),
            literal(
                "clauses_of_an_operation_with_a_reference_typed_parameter",
                ["post A ", "pre B ", "post C "][case - 7],
            ),
        ),
        10..=11 => (
            models::config_version_document_with_operations(vec![
                models::operation(
                    "isStable",
                    json!([]),
                    Some("ix://filament/native/Boolean"),
                    models::empty_frame(),
                ),
                models::operation(
                    "versionTotal",
                    json!([]),
                    Some("ix://filament/native/Integer"),
                    models::empty_frame(),
                ),
            ]),
            literal(
                "frame_occurrence_ordinal_is_independent_of_clause_order",
                if case == 10 { "post A " } else { "post B " },
            ),
        ),
        12 => {
            let document = models::config_version_document_with_operations(vec![
                models::operation(
                    "isStable",
                    json!([]),
                    Some("ix://filament/native/Boolean"),
                    models::empty_frame(),
                ),
                models::operation(
                    "isFresh",
                    json!([]),
                    Some("ix://filament/native/Boolean"),
                    models::empty_frame(),
                ),
            ]);
            let bodies: Vec<_> = function_literals(
                fixture,
                "two_operations_with_equal_frames_each_keep_their_own_frame_record",
            )
            .into_iter()
            .filter(|body| body.starts_with("post A ") && body.contains("isFresh"))
            .collect();
            assert_eq!(bodies.len(), 1, "one owning equal-Boolean-frame source");
            (document, bodies.into_iter().next().unwrap())
        }
        13..=15 => {
            let (function, prefix) = [
                (
                    "population_coverage_is_by_conformance_and_absent_when_none_covers",
                    "invariant SubInvariant ",
                ),
                (
                    "population_domain_key_is_the_populations_own_member_type",
                    "invariant SubInvariant ",
                ),
                (
                    "operation_visibility_on_subtypes_inherits_or_refuses_ambiguous",
                    "post P ",
                ),
            ][case - 13];
            (
                models::subtype_document(update()),
                literal(function, prefix),
            )
        }
        16 => (
            models::ambiguous_operation_document(),
            literal(
                "population_coverage_is_by_conformance_and_absent_when_none_covers",
                "invariant LeftInvariant ",
            ),
        ),
        17 => (
            models::subtype_document_with_two_member_population(update()),
            literal(
                "population_with_several_members_has_one_canonical_domain_key",
                "invariant SubInvariant ",
            ),
        ),
        _ => panic!("unknown original state fixture {case}"),
    }
}

fn state_fixture_identity(case: usize) {
    let (document, body) = state_fixture(case);
    let graph = semantic_models::admit_and_assemble_with_body(&document, &body)
        .expect("the owning original state fixture assembles")
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("state fixture {case}: original S3: {refusals:?}"));
    if case == 13 {
        let (source, _) = semantic_models::config_unit_with_body(&document, &body);
        subtype_fixture_diagnostics(&graph, &source);
    }
    let original = fsl_package::emit(
        &fsl_package::CheckedPackage::link(graph),
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .unwrap_or_else(|refusal| panic!("state fixture {case}: original public S4: {refusal:?}"));
    assert!(
        original.omitted().is_empty(),
        "state fixture {case}: S4 omitted nodes"
    );
    let (source, packages) = semantic_models::config_unit_with_body(&document, &body);
    emitted(
        SourceIdentity::new("test", "tc-459"),
        "unit.native",
        source.as_bytes(),
        &packages,
        &DependencyInput::default(),
    )
    .unwrap_or_else(|refusal| panic!("state fixture {case}: formatter spine: {refusal:?}"));
}

fn subtype_fixture_diagnostics(graph: &fsl_semantics::check::SourceCheckedGraph, source: &str) {
    use filament_semantic_value::location::{
        ExpressionLocation as Location, ExpressionOwner as Origin,
    };

    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    eprintln!("state fixture 13: original S3 succeeded; source={source:?}");
    for node in graph.semantic_graph().nodes() {
        // The public structural terms retain the actual links, including
        // nominal links, without deriving an edge or node kind from a key.
        eprintln!(
            "state fixture 13: node={:?} tag={:?} form={} type={:?} declaration={:?} body={:?}",
            node.key(),
            node.node_tag(),
            node.semantic_form(),
            node.semantic_type(),
            node.declaration(),
            node.body()
        );
    }
    let mut unresolved_generated = 0;
    for (key, origin, location) in graph
        .occurrences(fixture.bounds(), fixture.storage())
        .expect("checked occurrences fit fixture bounds")
    {
        let node = graph
            .semantic_graph()
            .node(
                key.checked_copy(fixture.bounds(), fixture.storage())
                    .expect("occurrence node key copies within fixture bounds"),
            )
            .expect("the original subtype occurrence names a checked node");
        assert_eq!(
            graph.checked().occurrences().resolve(&key, &origin),
            Some(location)
        );
        let region = graph.occurrence_region(
            key.checked_copy(fixture.bounds(), fixture.storage())
                .expect("occurrence region key copies within fixture bounds"),
            &origin,
        );
        eprintln!(
            "state fixture 13: occurrence={key:?}/{origin:?} location={location:?} region={region:?}"
        );
        if origin.role().as_str() == "generated" && region.is_none() {
            unresolved_generated += 1;
            eprintln!(
                "state fixture 13: unresolved Generated node={key:?} role={} ordinal={} location={location:?} tag={:?} form={}",
                origin.role().as_str(),
                origin.ordinal(),
                node.node_tag(),
                node.semantic_form()
            );
        }
        let anchor_seed = matches!(
            &location.origin,
            Origin::Body { .. }
                | Origin::Measure { .. }
                | Origin::StateClause { .. }
                | Origin::ProtocolAttempt { .. }
        ) || (matches!(&location.origin, Origin::TypeDeclaration { .. })
            && location.depth() == 0);
        if anchor_seed {
            let root = Location::root(location.origin.clone());
            let root_region = graph.region(&root);
            eprintln!(
                "state fixture 13: anchor seed node={key:?} root={root:?} region={root_region:?}"
            );
            if let Some(region) = root_region {
                assert_eq!(region.source(), graph.source(), "original anchor source");
                assert!(
                    region.start() < region.end(),
                    "real anchor span is nonempty"
                );
                let start = usize::try_from(region.start()).unwrap();
                let end = usize::try_from(region.end()).unwrap();
                let bytes = source
                    .get(start..end)
                    .expect("the anchor span selects the original authored unit");
                eprintln!("state fixture 13: anchor root={root:?} authored bytes={bytes:?}");
                if let Origin::StateClause { clause, index } = &root.origin {
                    assert_eq!(
                        graph.checked().state_clauses()[*index].name(),
                        clause.as_str(),
                        "the anchor names its actual checked clause"
                    );
                }
            }
        }
    }
    eprintln!(
        "state fixture 13: unresolved Generated count={unresolved_generated}; strict S4 next"
    );
    assert_eq!(graph.requirements().len(), 1, "one original subtype claim");
    let record = graph.requirements().values().next().unwrap();
    let fsl_semantics::family::ClaimExtent::Unbounded(domains) = record.requirements().extent()
    else {
        panic!("the original subtype is covered by an unbounded population");
    };
    assert_eq!(domains.len(), 1, "one original covering population");
    let (domain, kind) = domains.iter().next().unwrap();
    assert_eq!(kind, fsl_foundation::bound::DomainKind::Population);
    let filament_semantic_value::bound::DomainKey::Population { member_type, .. } = domain else {
        panic!("the requirement names its population's own member type");
    };
    let member = member_type
        .checked_copy(fixture.bounds(), fixture.storage())
        .expect("population member key copies within fixture bounds");
    let node = graph
        .semantic_graph()
        .node(
            member
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("population member node key copies within fixture bounds"),
        )
        .unwrap();
    let Some(fsl_semantics::check::Owner::Model(owner)) = node.owner() else {
        panic!("the population member is the original model-owned type");
    };
    assert_eq!(owner.identity(), "example/config-version");
    assert_eq!(owner.node(), "ix://example/config-version/ConfigVersion");
    assert_eq!(node.semantic_form(), "object_type");
    let occurrences: Vec<_> = graph
        .occurrences(fixture.bounds(), fixture.storage())
        .expect("checked occurrences fit fixture bounds")
        .filter(|(key, origin, _)| *key == member && origin.role().as_str() == "type")
        .collect();
    assert_eq!(
        occurrences.len(),
        1,
        "one population member type occurrence"
    );
    let (_, origin, location) = &occurrences[0];
    assert_eq!(
        origin.role().as_str(),
        "type",
        "population type is recorded"
    );
    assert_eq!(origin.ordinal(), 0, "first population type occurrence");
    let Origin::StateClause { clause, index } = &location.origin else {
        panic!("the population type is placed at its actual clause: {location:?}");
    };
    assert_eq!(clause, "SubInvariant");
    assert_eq!(*index, 0);
    assert_eq!(location.depth(), 0);
    let region = graph
        .occurrence_region(
            member
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("population occurrence key copies within fixture bounds"),
            origin,
        )
        .expect("the population type has its real clause body region");
    assert_eq!(region.source(), graph.source());
    let start = source.find("{ true }").expect("original subtype body") + 2;
    assert_eq!(usize::try_from(region.start()).unwrap(), start);
    assert_eq!(usize::try_from(region.end()).unwrap(), start + "true".len());
    assert_eq!(&source[start..start + "true".len()], "true");

    let generated_roots: Vec<_> = graph
        .occurrences(fixture.bounds(), fixture.storage())
        .expect("checked occurrences fit fixture bounds")
        .filter(|(key, origin, _)| *key == member && origin.role().as_str() == "generated")
        .collect();
    assert_eq!(generated_roots.len(), 1, "one selected-model object root");
    let (_, root_origin, root_location) = &generated_roots[0];
    assert_eq!(root_origin.ordinal(), 0);
    assert!(matches!(
        &root_location.origin,
        Origin::TypeDeclaration { name } if name == "Config"
    ));
}

macro_rules! state_identity_tests {
    ($($name:ident: $case:literal),+ $(,)?) => {
        $(
            #[trace("TC-885", "FR-003-AC-9")]
            #[test]
            fn $name() {
                state_fixture_identity($case);
            }
        )+
    };
}

state_identity_tests! {
    state_all_three_clauses_keep_checked_identity: 0,
    state_parent_and_cycle_keep_checked_identity: 1,
    state_reordered_clauses_keep_checked_identity: 2,
    state_duplicate_parent_clause_keeps_checked_identity: 3,
    state_boolean_result_keeps_checked_identity: 4,
    state_modified_parent_present_keeps_checked_identity: 5,
    state_modified_parent_equality_keeps_checked_identity: 6,
    state_reference_parameter_post_keeps_checked_identity: 7,
    state_reference_parameter_pre_keeps_checked_identity: 8,
    state_reference_parameter_comparison_keeps_checked_identity: 9,
    state_forward_frame_order_keeps_checked_identity: 10,
    state_reverse_frame_order_keeps_checked_identity: 11,
    state_equal_boolean_frames_keep_checked_identity: 12,
    state_subtype_population_keeps_checked_identity: 13,
    state_population_member_type_keeps_checked_identity: 14,
    state_inherited_operation_keeps_checked_identity: 15,
    state_uncovered_population_keeps_checked_identity: 16,
    state_two_member_population_keeps_checked_identity: 17,
}

// generated-placement support for original state-clause roots. The
// enum/record vectors of AC-18 and formatting identity have separate controls.
#[test]
fn state_generated_occurrences_have_authored_regions() {
    use filament_semantic_value::location::ExpressionOwner as Origin;

    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let (document, body) = state_fixture(0);
    let (source, _) = semantic_models::config_unit_with_body(&document, &body);
    let graph = semantic_models::admit_and_assemble_with_body(&document, &body)
        .unwrap()
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the original three clauses check before emission");
    let authored_names = ["ParentOrder", "NoCycle", "VersionUnchanged"];
    assert_eq!(graph.checked().state_clauses().len(), authored_names.len());
    for (clause, expected) in graph.checked().state_clauses().iter().zip(authored_names) {
        assert_eq!(clause.name(), expected, "original authored clause order");
    }
    let mut generated_zero = 0;
    let mut operation_references = 0;
    let mut selected_model_roots = 0;
    for (key, origin, location) in graph
        .occurrences(fixture.bounds(), fixture.storage())
        .expect("checked occurrences fit fixture bounds")
    {
        if origin.role().as_str() != "generated" {
            continue;
        }
        if origin.ordinal() == 0 {
            generated_zero += 1;
        }
        let region = graph.region(location).unwrap_or_else(|| {
            panic!("generated occurrence {key:?}/{origin:?} at {location:?} has no authored region")
        });
        assert_eq!(
            region.source(),
            graph.source(),
            "the region names the actual unit"
        );
        assert!(
            region.start() < region.end(),
            "generated occurrence must be placed"
        );
        if matches!(&location.origin, Origin::TypeDeclaration { .. }) {
            let reference = &source
                [usize::try_from(region.start()).unwrap()..usize::try_from(region.end()).unwrap()];
            if !reference.ends_with("::attemptUpdate") {
                selected_model_roots += 1;
                assert!(reference.starts_with("model Config ="));
                continue;
            }
            operation_references += 1;
            // The frame's occurrence for the named operation sits at the
            // operation reference of the first clause naming it.
            assert_eq!(location.depth(), 0, "the reference is one position");
            let clause = source
                .find(" VersionUnchanged using ")
                .expect("the clause naming the operation");
            assert_eq!(
                usize::try_from(region.start()).unwrap(),
                clause + source[clause..].find(" on ").unwrap() + " on ".len(),
                "the reference follows the clause's `on`"
            );
            continue;
        }
        let Origin::StateClause {
            clause: name,
            index,
        } = &location.origin
        else {
            panic!("generated state-fixture node must name its enclosing clause: {location:?}");
        };
        let expected = authored_names
            .get(*index)
            .expect("the clause index names an original authored declaration");
        assert_eq!(name.as_str(), *expected, "authored clause name and index");
        assert_eq!(
            graph.checked().state_clauses()[*index].name(),
            name.as_str(),
            "the occurrence names its checked clause"
        );
        assert_eq!(
            location.depth(),
            0,
            "generated node uses the clause body root"
        );
        let declaration = source
            .find(&format!(" {name} using "))
            .expect("authored clause name");
        let start = declaration + source[declaration..].find('{').unwrap() + 1;
        let end = start + source[start..].find('}').unwrap();
        let actual_start = usize::try_from(region.start()).unwrap();
        let actual_end = usize::try_from(region.end()).unwrap();
        assert_eq!(
            &source[actual_start..actual_end],
            source[start..end].trim(),
            "generated occurrence {key:?}/{origin:?}: exact authored enclosing body"
        );
    }
    assert!(
        generated_zero > 0,
        "the original fixture exercises Generated ordinal 0"
    );
    assert_eq!(
        operation_references, 1,
        "the one named operation's frame occurrence is placed at its reference"
    );
    assert!(
        selected_model_roots > 0,
        "selected model object declarations have generated alias occurrences"
    );
    let original = fsl_package::emit(
        &fsl_package::CheckedPackage::link(graph),
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .expect("actual public S4 requires all original occurrences to be located");
    assert!(original.omitted().is_empty());
}

fn function_literals(test_source: &str, function: &str) -> Vec<String> {
    use syn::visit::Visit;
    struct Strings(Vec<String>);
    impl<'ast> Visit<'ast> for Strings {
        fn visit_lit_str(&mut self, literal: &'ast syn::LitStr) {
            self.0.push(literal.value());
        }
        fn visit_expr_macro(&mut self, expression: &'ast syn::ExprMacro) {
            use syn::parse::Parser;
            if let Ok(arguments) =
                syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated
                    .parse2(expression.mac.tokens.clone())
            {
                for argument in &arguments {
                    self.visit_expr(argument);
                }
            }
        }
    }
    let file = syn::parse_file(test_source).unwrap();
    fn find<'a>(items: &'a [syn::Item], name: &str) -> Option<&'a syn::Block> {
        items.iter().find_map(|item| match item {
            syn::Item::Fn(item) if item.sig.ident == name => Some(item.block.as_ref()),
            syn::Item::Impl(item) => item.items.iter().find_map(|item| match item {
                syn::ImplItem::Fn(item) if item.sig.ident == name => Some(&item.block),
                _ => None,
            }),
            syn::Item::Mod(item) => item
                .content
                .as_ref()
                .and_then(|(_, items)| find(items, name)),
            _ => None,
        })
    }
    let item = find(&file.items, function)
        .unwrap_or_else(|| panic!("owning fixture function {function} exists"));
    let mut strings = Strings(Vec::new());
    strings.visit_block(item);
    strings.0
}

fn function_literal(test_source: &str, function: &str, prefix: &str) -> String {
    let matches: Vec<_> = function_literals(test_source, function)
        .into_iter()
        .filter(|literal| literal.starts_with(prefix))
        .collect();
    assert_eq!(
        matches.len(),
        1,
        "{function}: exactly one authored literal starting {prefix:?}"
    );
    matches.into_iter().next().unwrap()
}

// Instantiate the named substitutions of an owning Rust format! literal.
// Braces in that literal are Rust's escaped braces, not newly authored FSL.
fn fixture_text(mut template: String, substitutions: &[(&str, &str)]) -> String {
    for (name, value) in substitutions {
        let placeholder = format!("{{{name}}}");
        assert!(
            template.contains(&placeholder),
            "fixture uses {placeholder}"
        );
        template = template.replace(&placeholder, value);
    }
    template.replace("{{", "{").replace("}}", "}")
}

fn literal_fixture_arguments(test_source: &str, callees: &[&str]) -> Vec<String> {
    use syn::visit::Visit;
    struct Calls<'a> {
        callees: &'a [&'a str],
        sources: std::collections::BTreeSet<String>,
    }
    impl<'ast> Visit<'ast> for Calls<'_> {
        fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
            if let syn::Expr::Path(path) = call.func.as_ref() {
                if path
                    .path
                    .get_ident()
                    .is_some_and(|name| self.callees.iter().any(|callee| name == callee))
                {
                    if let Some(syn::Expr::Lit(syn::ExprLit {
                        lit: syn::Lit::Str(source),
                        ..
                    })) = call.args.first()
                    {
                        self.sources.insert(source.value());
                    }
                }
            }
            syn::visit::visit_expr_call(self, call);
        }
    }
    let mut calls = Calls {
        callees,
        sources: std::collections::BTreeSet::new(),
    };
    calls.visit_file(&syn::parse_file(test_source).unwrap());
    assert!(
        !calls.sources.is_empty(),
        "owning fixture calls contain authored source literals"
    );
    calls.sources.into_iter().collect()
}

fn plain_fixture(text: &str) {
    emitted(
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
    )
    .expect("original owning fixture checks");
}

fn replay_fixture(text: &str) {
    emitted(
        SourceIdentity::new("agent-ix", "test:replay"),
        "test:replay",
        text.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
    )
    .unwrap();
}

/// S1–S4 under the evaluator's actual post-S2 profile injection.
fn ieee_fixture_identity(text: &str) {
    use fsl_semantics::check::PackageDeclarations;
    use fsl_semantics::value::{admit_ieee_profile, DefinitionRole};
    let compile = |text: &str, revision: &str| {
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("a", "u"),
            "unit.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        let built = fsl_forms::build_unit(&parsed).unwrap();
        let mut declarations = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_string(),
            built,
            Vec::new(),
            Vec::new(),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .unwrap();
        let definition = DefinitionRole::IeeeProfile.reference();
        declarations.ieee_profile = Some(admit_ieee_profile(&[definition], &[]).unwrap());
        let graph = declarations
            .check(
                CheckMode::Linked,
                filament_semantic_value::checking::CheckingLimits::default(),
                &crate::reward_evaluator::ZeroRewardEvaluator,
            )
            .expect("the owning IEEE profile admits the fixture");
        let emission = fsl_package::emit(
            &fsl_package::CheckedPackage::link(graph),
            &fsl_package::EmitRequest::new(EmitLimits::fixture()),
        )
        .unwrap();
        assert!(
            emission.omitted().is_empty(),
            "IEEE {revision}: emission omitted {:?}",
            emission.omitted()
        );
    };
    compile(text, "1");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    let formatted = fsl_cst::format::format(&parsed).unwrap();
    let reparsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("a", "u"),
        "unit.native",
        formatted.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    assert_eq!(
        fsl_cst::format::format(&reparsed).unwrap(),
        formatted,
        "IEEE second pass"
    );
    compile(&formatted, "1-formatted");
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn all_evaluator_rounding_units_keep_format_identity() {
    let fixture = include_str!("../../fsl-eval/tests/it/float_rounding.rs");
    let template = function_literal(fixture, "add", "language ");
    for float in [
        "Float64[nearest-even]",
        "Float64[nearest-away]",
        "Float64[toward-positive]",
        "Float64[toward-zero]",
        "Float64[toward-negative]",
        "Float64",
    ] {
        ieee_fixture_identity(&fixture_text(template.clone(), &[("float", float)]));
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn both_evaluator_name_variants_keep_format_identity() {
    let fixture = include_str!("../../fsl-eval/tests/it/evaluation_ignores_display_strings.rs");
    let template = function_literal(fixture, "unit", "{HEADER}");
    let header = source_literal(fixture, "HEADER");
    for (alias, inner, parameter, outer) in [
        ("Digit", "inc", "x", "twice"),
        ("Nibble", "bump", "operand", "double_step"),
    ] {
        plain_fixture(&fixture_text(
            template.clone(),
            &[
                ("HEADER", &header),
                ("alias", alias),
                ("inner", inner),
                ("parameter", parameter),
                ("outer", outer),
            ],
        ));
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn evaluator_enum_and_predicate_units_keep_format_identity() {
    let fixture = include_str!("../../fsl-eval/tests/it/source_call.rs");
    let template = function_literal(fixture, "package_of_with_mode", "language ");
    let declarations = literal_fixture_arguments(fixture, &["package_of"]);
    assert_eq!(
        declarations.len(),
        2,
        "both actual source-call generated units"
    );
    for declarations in declarations {
        plain_fixture(&fixture_text(
            template.clone(),
            &[("declarations", &declarations)],
        ));
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn emitter_authored_units_keep_format_identity() {
    let fixture = include_str!("../../fsl-package-write/src/emit/tests.rs");
    plain_fixture(&source_literal(fixture, "SPINE_TEXT"));
    let template = function_literal(fixture, "package_from_text", "language ");
    for declarations in literal_fixture_arguments(
        fixture,
        &[
            "package_from_text",
            "emit_from_text",
            "members_are_placed_at",
        ],
    ) {
        plain_fixture(&fixture_text(
            template.clone(),
            &[("declarations", &declarations)],
        ));
    }
    plain_fixture(&fixture_text(
        template,
        &[(
            "declarations",
            &source_literal(fixture, "ORDERED_COMPARISON"),
        )],
    ));
    let model = crate::support::spine_model::unit();
    let field = source_literal(fixture, "FIELD_ACCESS");
    let equality = source_literal(fixture, "CONFORMING_EQUALITY");
    let document = include_bytes!("../fixtures/spine-model.semantic-ir.json");
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    for removed in [
        &[field.as_str(), equality.as_str()][..],
        &[field.as_str()][..],
        &[equality.as_str()][..],
    ] {
        let source = removed.iter().fold(model.to_owned(), |source, removed| {
            assert!(
                source.contains(removed),
                "owning model fixture contains removed declaration"
            );
            source.replace(removed, "")
        });
        emitted(
            SourceIdentity::new("agent-ix", "test:spine-model"),
            "program.native",
            source.as_bytes(),
            &packages,
            &DependencyInput::default(),
        )
        .unwrap();
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn checked_claim_and_extent_fixture_units_keep_format_identity() {
    let claims = include_str!("../../fsl-semantics-check/src/check/claims/tests.rs");
    let header = source_literal(claims, "HEADER");
    let declarations: Vec<_> = function_literals(claims, "fixtures")
        .into_iter()
        .filter(|literal| literal.starts_with("function "))
        .collect();
    assert_eq!(
        declarations.len(),
        16,
        "every actual requirement-record fixture unit"
    );
    for declarations in declarations
        .into_iter()
        .chain(literal_fixture_arguments(
            claims,
            &["check", "family_claims"],
        ))
        .chain(
            function_literals(claims, "guard_fixtures")
                .into_iter()
                .filter(|literal| literal.starts_with("function ")),
        )
        .chain(
            function_literals(
                claims,
                "tc_160_sibling_lets_keep_their_extents_in_both_orders",
            )
            .into_iter()
            .filter(|literal| literal.starts_with("function ")),
        )
        .chain(
            function_literals(claims, "tc_160_fold_reduce_and_flat_map_binders_are_roots")
                .into_iter()
                .filter(|literal| literal.starts_with("type ")),
        )
        .chain(
            function_literals(claims, "tc_160_checking_a_unit_twice_gives_equal_records")
                .into_iter()
                .filter(|literal| literal.starts_with("function ")),
        )
    {
        plain_fixture(&format!("{header}{declarations}\n"));
    }
    let extent = include_str!("../../fsl-package-write/src/emit/extent_agreement.rs");
    let header = source_literal(extent, "HEADER");
    for declarations in literal_fixture_arguments(extent, &["emit_text"]) {
        plain_fixture(&format!("{header}{declarations}\n"));
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn assembler_checked_owner_and_declaration_variants_keep_format_identity() {
    let fixture = include_str!("../../fsl-semantics-check/src/check/assemble/tests.rs");
    let profile = source_literal(fixture, "PROFILE_V");
    let header = format!("language \"ix:native\" edition \"1-draft\";\n{profile}");
    for (function, prefix) in [
        (
            "the_assembler_resolves_aliases_and_signatures",
            "type Digit ",
        ),
        (
            "a_declared_type_resolves_to_its_names_region",
            "record Point ",
        ),
        (
            "a_predicate_assembles_as_a_function_of_kind_predicate",
            "predicate Positive ",
        ),
        (
            "predicate_and_enum_nodes_lower_to_their_fr_092_forms",
            "predicate Positive ",
        ),
        (
            "predicate_and_enum_nodes_lower_to_their_fr_092_forms",
            "function Positive ",
        ),
    ] {
        plain_fixture(&format!(
            "{header}{}\n",
            function_literal(fixture, function, prefix)
        ));
    }
    let status = source_literal(fixture, "STATUS");
    plain_fixture(&format!("{header}{status}\n"));
    plain_fixture(&format!(
        "{header}{}\n",
        fixture_text(
            function_literal(
                fixture,
                "enum_types_and_members_check_and_a_case_the_enum_lacks_refuses",
                "{STATUS}function isReady "
            ),
            &[("STATUS", &status)]
        )
    ));
    let declarations = function_literal(
        fixture,
        "records_and_tuples_are_keyed_over_the_units_owner",
        "record Point ",
    );
    for owner in ["u", "w"] {
        emitted(
            SourceIdentity::new("a", owner),
            "unit.native",
            format!("{header}{declarations}\n").as_bytes(),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
        )
        .unwrap();
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn syntax_and_legacy_file_fixtures_have_observed_original_refusals() {
    let header = include_str!("../fixtures/native-package/header.native");
    let prefix = format!("{header}model M = \"example/package-model\";\n");
    let rule = "invariant Rule on M::Node at current { true }";
    let second = "invariant Second on M::Node at current { false }";
    let mut fixtures: Vec<(String, Vec<u8>)> = vec![
        (
            "parent.native".to_owned(),
            include_bytes!("../fixtures/parent.native").to_vec(),
        ),
        (
            "native-package/header.native".to_owned(),
            header.as_bytes().to_vec(),
        ),
    ];
    // The legacy native-package vectors, composed over their model.
    for (name, source) in [
        ("minimal", format!("{prefix}{rule}\n")),
        ("controls", format!("{prefix}{rule}\n")),
        ("multiple", format!("{prefix}{rule}\n{second}\n")),
    ] {
        fixtures.push((format!("native-package/{name}.native"), source.into_bytes()));
    }
    for (path, bytes) in &fixtures {
        let path = path.as_str();
        let refusal = emitted(
            SourceIdentity::new("test", path),
            path,
            bytes,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
        )
        .expect_err("original is not an admitted complete-V1 unit");
        assert!(
            !refusal.code().is_incomplete(),
            "{path}: refusal is invalid original input, not an exhausted limit"
        );
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn lifecycle_generated_bodies_keep_format_identity() {
    let fixture = include_str!("../../fsl-replay/src/spine/lifecycle/tests.rs");
    let header = source_literal(fixture, "HEADER");
    let identity = || SourceIdentity::new("agent-ix", "test:lifecycle");
    let compile = |source: &str, limits| {
        crate::support::front_end::emitted_with_authority(
            identity(),
            "unit.native",
            source.as_bytes(),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            limits,
        )
        .unwrap()
    };
    let sum = |terms: usize| {
        let mut source = header.clone();
        source.push_str(&function_literal(fixture, "sum", "function big "));
        let increment = function_literal(fixture, "sum", " + ");
        for _ in 1..terms {
            source.push_str(&increment);
        }
        source.push_str(&function_literal(fixture, "sum", " }"));
        source
    };
    compile(&sum(40), fsl_replay::spine::SpineLimits::default());
    let mut source = format!("{header}function d0 using v(): Integer pure {{ 1 }}\n");
    let line = function_literal(fixture, "doubling", "function d{level}");
    for level in 1..24 {
        source.push_str(&fixture_text(
            line.clone(),
            &[
                ("level", &level.to_string()),
                ("below", &(level - 1).to_string()),
            ],
        ));
        source.push('\n');
    }
    compile(&source, fsl_replay::spine::SpineLimits::default());
    let source = sum(3_000);
    let mut limits = fsl_replay::spine::SpineLimits::default();
    limits.source.source_bytes = source.len();
    limits.source.tokens = usize::MAX / 2;
    limits.source.nodes = usize::MAX / 2;
    limits.checking = filament_semantic_value::checking::CheckingLimits::new(u64::MAX)
        .with_input_bytes(u64::MAX);
    compile(&source, limits);
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn lifecycle_seeded_admitted_units_keep_format_identity() {
    // The owning TC-756 generator: all 600 rounds, including its refused
    // bytes. Only an actual successful original S1–S4 admission reaches the
    // helper's identity oracle; a formatted failure never becomes a skip.
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut below = |bound: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        usize::try_from(state % u64::try_from(bound).unwrap()).unwrap()
    };
    let valid = include_bytes!("../fixtures/spine-compile.native");
    let mut checked = 0;
    let mut refusals = BTreeMap::<String, usize>::new();
    for round in 0..600 {
        let mut bytes = valid.to_vec();
        match round % 3 {
            0 => {
                bytes = (0..below(200))
                    .map(|_| u8::try_from(below(256)).unwrap())
                    .collect()
            }
            1 => {
                for _ in 0..=below(4) {
                    let at = below(bytes.len());
                    bytes[at] = u8::try_from(below(256)).unwrap();
                }
            }
            _ => bytes.truncate(below(bytes.len())),
        }
        match emitted(
            SourceIdentity::new("agent-ix", "test:lifecycle"),
            "unit.native",
            &bytes,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
        ) {
            Ok(_) => checked += 1,
            Err(refusal) => {
                *refusals
                    .entry(format!("{:?}/{:?}", refusal.stage(), refusal.code()))
                    .or_default() += 1;
            }
        }
    }
    assert!(
        checked > 0,
        "the original owning generator has admitted positive controls"
    );
    eprintln!("TC-756: {checked} original admitted units also preserve formatting identity; {} original refusals", 600 - checked);
    eprintln!("TC-756 original refusal stages/codes: {refusals:?}");
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn lifecycle_large_declaration_unit_keeps_format_identity() {
    let fixture = include_str!("../../fsl-replay/src/spine/lifecycle/tests.rs");
    let mut source = source_literal(fixture, "HEADER");
    let line = function_literal(fixture, "declarations", "function f{index}");
    // This is the one measured declaration-volume case bounded for root IT;
    // the other full-size generated cases run in `make test-deep-format`.
    for index in 0..20_000 {
        source.push_str(&fixture_text(
            line.clone(),
            &[("index", &index.to_string())],
        ));
        source.push('\n');
    }
    let mut limits = fsl_replay::spine::SpineLimits::default();
    limits.source.source_bytes = source.len();
    limits.source.tokens = usize::MAX / 2;
    limits.source.nodes = usize::MAX / 2;
    limits.checking = filament_semantic_value::checking::CheckingLimits::new(u64::MAX)
        .with_input_bytes(u64::MAX);
    limits.package = limits.package.with_output_bytes(u64::MAX);
    crate::support::front_end::emitted_with_authority(
        SourceIdentity::new("agent-ix", "test:lifecycle"),
        "unit.native",
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        limits,
    )
    .unwrap();
}

fn deep_source_generator_keeps_format_identity(label: &str) {
    let fixture = include_str!("../../fsl-package-write/src/emit/tests/deep_bodies.rs");
    let header = source_literal(fixture, "HEADER");
    let mut source = fixture_text(
        function_literal(fixture, "deep_source_at", "{HEADER}"),
        &[("HEADER", &header)],
    );
    let end = function_literal(fixture, "deep_source_at", "x }");
    for level in 0..100_000 {
        match label {
            "sum" if level == 0 => {}
            "sum" => source.push_str("x + "),
            "else if" => source.push_str("if a then x else "),
            _ => source.push_str(&format!("let b{level} = x in ")),
        }
    }
    source.push_str(&end);
    let bytes = source.len();
    let mut limits = fsl_replay::spine::SpineLimits::default();
    limits.source.source_bytes = limits.source.source_bytes.max(bytes);
    limits.source.tokens = limits.source.tokens.max(bytes);
    limits.source.nodes = limits.source.nodes.max(bytes.saturating_mul(16));
    limits.checking = filament_semantic_value::checking::CheckingLimits::new(u64::MAX)
        .with_input_bytes(u64::MAX);
    limits.package = limits.package.with_output_bytes(u64::MAX);
    if label == "sum" {
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("a", "u"),
            "unit.native",
            source.as_bytes(),
            limits.source,
        )
        .expect("the 100,000-level formatter control parses");
        assert!(parsed.is_admissible(), "the depth control is admitted");
        let formatted = std::thread::Builder::new()
            .name("deep-formatter-small-stack".to_owned())
            .stack_size(256 * 1024)
            .spawn(move || fsl_cst::format::format(&parsed))
            .expect("the small-stack formatter thread starts")
            .join()
            .expect("the iterative formatter fits on a 256 KiB stack")
            .expect("the 100,000-level source formats");
        assert!(!formatted.is_empty(), "deep formatting emits source");
    }
    crate::support::front_end::emitted_with_authority(
        SourceIdentity::new("a", "u"),
        "unit.native",
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        limits,
    )
    .unwrap_or_else(|refusal| {
        panic!("{label}: actual 100,000-level fixture must check: {refusal}")
    });
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
#[ignore = "runs in make test-deep-format (part of make ci)"]
fn deep_sum_source_generator_keeps_format_identity() {
    deep_source_generator_keeps_format_identity("sum");
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
#[ignore = "runs in make test-deep-format (part of make ci)"]
fn deep_else_if_source_generator_keeps_format_identity() {
    deep_source_generator_keeps_format_identity("else if");
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
#[ignore = "runs in make test-deep-format (part of make ci)"]
fn deep_let_source_generator_keeps_format_identity() {
    deep_source_generator_keeps_format_identity("let");
}

const REPLAY_EXECUTION: &str = concat!(
    include_str!("../support/replay_execution_core.rs"),
    include_str!("../support/replay_execution.rs"),
);

#[trace("TC-885", "FR-003-AC-9")]
#[test]
#[ignore = "runs in make test-deep-format (part of make ci)"]
fn replay_large_source_generator_keeps_format_identity() {
    let fixture = include_str!("../../fsl-replay-engine/src/execute/tests/composite.rs");
    let profile = source_literal(REPLAY_EXECUTION, "PROFILE");
    let sum = vec!["l.head"; 100_000].join(" + ");
    let body = fixture_text(
        function_literal(fixture, "compile", "record List "),
        &[("sum", &sum)],
    );
    let source = format!("language \"ix:native\" edition \"1-draft\";\n{profile}{body}");
    let mut limits = fsl_replay::spine::SpineLimits {
        source: fsl_cst::SyntaxLimits {
            source_bytes: 1 << 28,
            tokens: 1 << 28,
            nodes: 1 << 28,
            work_units: 1 << 20,
            ..fsl_cst::SyntaxLimits::default()
        },
        ..fsl_replay::spine::SpineLimits::default()
    };
    limits.checking = limits
        .checking
        .with_nodes(1 << 40)
        .with_input_bytes(1 << 40);
    limits.package = limits.package.with_output_bytes(1 << 40);
    crate::support::front_end::emitted_with_authority(
        SourceIdentity::new("agent-ix", "test:replay"),
        "test:replay",
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        limits,
    )
    .unwrap();
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn longest_admitted_and_chain_keeps_format_identity() {
    use fsl_semantics::check::PackageDeclarations;
    let fixture = include_str!("../../fsl-package-write/src/emit/tests/deep_bodies.rs");
    let template = function_literal(fixture, "and_chain", "language ");
    let text = |levels: usize| {
        template
            .replacen("{}", &"a and (".repeat(levels), 1)
            .replacen("{}", &")".repeat(levels), 1)
            .replace("{{", "{")
            .replace("}}", "}")
    };
    // Match the owning S1/S2/assembly boundary search, then check its actual
    // maximum through S3/S4, rather than substituting a smaller sample.
    let admits = |levels| {
        let text = text(levels);
        let Ok(parsed) = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("a", "u"),
            "unit.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        ) else {
            return false;
        };
        if !parsed.is_admissible() {
            return false;
        }
        let Ok(forms) = fsl_forms::build_unit(&parsed) else {
            return false;
        };
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_string(),
            forms,
            Vec::new(),
            Vec::new(),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .is_ok()
    };
    let (mut admitted, mut refused) = (1, fsl_cst::SyntaxLimits::default().nodes);
    assert!(admits(admitted) && !admits(refused));
    while refused - admitted > 1 {
        let middle = admitted + (refused - admitted) / 2;
        if admits(middle) {
            admitted = middle;
        } else {
            refused = middle;
        }
    }
    plain_fixture(&text(admitted));
    eprintln!("TC-727: exact owning longest admitted source has {admitted} connectives");
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn replay_execute_generators_keep_format_identity() {
    let fixture = include_str!("../../fsl-replay-engine/src/execute/tests.rs");
    let profile = source_literal(REPLAY_EXECUTION, "PROFILE");
    for (owner, function) in [
        (REPLAY_EXECUTION, "proved"),
        (fixture, "parity_unit"),
        (
            fixture,
            "tc_166_case_variant_function_names_select_distinct_declarations",
        ),
        (
            fixture,
            "tc_913_a_u64_field_model_recompiles_to_its_package",
        ),
    ] {
        let source = fixture_text(
            function_literal(owner, function, "language "),
            &[("PROFILE", &profile)],
        );
        replay_fixture(&source);
        if function == "proved" {
            replay_fixture(&source.replace("x < 5", "x < 6"));
            replay_fixture(&source.replacen('\n', "\n\n", 1));
        }
    }
    for (parameter, body) in [("Int[0, 18446744073709551615]", "x <= 18446744073709551614"),
        ("Int[0, 9223372036854775808]", "x <= 9223372036854775807"),
        ("Int[0, 18446744073709551616]", "x <= 18446744073709551615"),
        ("Int[-170141183460469231731687303715884105728, 170141183460469231731687303715884105727]",
         "x > -170141183460469231731687303715884105728")] {
        replay_fixture(&fixture_text(function_literal(fixture, "wide_source", "language "),
            &[("PROFILE", &profile), ("parameter", parameter), ("body", body)]));
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn replay_composite_and_model_units_keep_format_identity() {
    let fixture = include_str!("../../fsl-replay-engine/src/execute/tests/composite.rs");
    let profile = source_literal(REPLAY_EXECUTION, "PROFILE");
    let header = format!("language \"ix:native\" edition \"1-draft\";\n{profile}");
    for constant in ["NESTED", "LEAVES"] {
        replay_fixture(&format!("{header}{}", source_literal(fixture, constant)));
    }
    for function in [
        "tc_906_a_set_holding_numerically_equal_decimals_refuses",
        "tc_736_a_100000_long_list_replays_under_the_raised_input_bound",
    ] {
        replay_fixture(&format!(
            "{header}{}",
            function_literal(
                fixture,
                function,
                if function.contains("decimals") {
                    "function "
                } else {
                    "record "
                }
            )
        ));
    }
    replay_fixture(&format!(
        "{header}function t using v(b: Boolean): Boolean pure {{ b }}\n"
    ));
    let document = include_bytes!("../fixtures/spine-model.semantic-ir.json");
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let body = function_literal(
        fixture,
        "tc_906_a_reference_replays_by_identity_and_a_dereference_completes_no_value",
        "function ",
    );
    let model_profile = source_literal(REPLAY_EXECUTION, "MODEL_PROFILE");
    let source = fixture_text(
        function_literal(
            include_str!("../support/replay_composite.rs"),
            "model_fixture",
            "language ",
        ),
        &[("MODEL_PROFILE", &model_profile), ("body", &body)],
    );
    emitted(
        SourceIdentity::new("agent-ix", "test:replay"),
        "test:replay",
        source.as_bytes(),
        &packages,
        &DependencyInput::default(),
    )
    .unwrap();
    let source = fixture_text(
        function_literal(
            include_str!("../../fsl-replay-engine/src/execute/tests.rs"),
            "tc_444_a_domain_package_comes_from_the_byte_provision",
            "language ",
        ),
        &[("PROFILE", &profile)],
    );
    emitted(
        SourceIdentity::new("agent-ix", "test:replay"),
        "test:replay",
        source.as_bytes(),
        &packages,
        &DependencyInput::default(),
    )
    .unwrap();
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn dependency_library_and_scalar_variants_keep_format_identity() {
    use fsl_replay::spine::SuppliedLibrary;
    let fixture = include_str!("../../fsl-replay-spine/src/spine/dependency_tests.rs");
    let header = source_literal(fixture, "HEADER");
    let h = source_literal(fixture, "H");
    let compile = |body: &str, caller: &str| {
        let library = SuppliedLibrary {
            identity: "test/geometry".to_owned(),
            source: SourceIdentity::new("a", "geometry"),
            path: "geometry.native".to_owned(),
            bytes: format!("{header}{body}").into_bytes(),
        };
        emitted(
            library.source.clone(),
            &library.path,
            &library.bytes,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
        )
        .expect("original library checks independently");
        let source = format!("{header}import \"test/geometry\" as g;\n{caller}");
        crate::support::front_end::dependency_fixture_identity(
            SourceIdentity::new("a", "u"),
            "u.native",
            &source,
            vec![library],
        );
    };
    let body = source_literal(fixture, "F");
    compile(&body, &h);
    compile(
        &body,
        "function p using v(y: Int[0, 9]): Boolean pure { g::f(y) }\n",
    );
    compile(
        &source_literal(fixture, "F"),
        "function p using v(): Boolean pure { g::f(3) }\n",
    );
    for kind in [
        "Decimal[0, 100; 0, 2; nearest-even]",
        "Rational[0, 1; 1, 5]",
        "Text[1, 100; nfc]",
        "Option<Boolean>",
        "Set<Int[0, 9]>[0, 4]",
    ] {
        let function = "an_imported_call_over_each_independent_scalar_kind_checks_and_reads";
        let library = fixture_text(
            function_literal(fixture, function, "function f "),
            &[("kind", kind)],
        );
        let caller = fixture_text(
            function_literal(fixture, function, "{}function p "),
            &[("", ""), ("kind", kind)],
        );
        compile(&library, &caller);
    }
    for function in [
        "an_imported_call_evaluates_in_the_library_and_returns_to_the_caller",
        "a_halt_inside_an_imported_body_is_located_at_the_callers_call",
    ] {
        let library = function_literal(
            fixture,
            function,
            if function.starts_with("a_halt") {
                "function f "
            } else {
                "function small "
            },
        );
        let caller = fixture_text(
            function_literal(
                fixture,
                function,
                if function.starts_with("a_halt") {
                    "{}function p "
                } else {
                    "{}function local "
                },
            ),
            &[("", "")],
        );
        compile(&library, &caller);
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
#[ignore = "runs in make test-deep-format (part of make ci)"]
fn dependency_chain_and_order_variants_keep_format_identity() {
    use crate::support::front_end::dependency_fixture_identity;
    use fsl_replay::spine::SuppliedLibrary;
    let fixture = include_str!("../../fsl-replay-spine/src/spine/dependency_tests.rs");
    let header = source_literal(fixture, "HEADER");
    let h = source_literal(fixture, "H");
    let library = |identity: &str, name: &str, body: &str| SuppliedLibrary {
        identity: identity.to_owned(),
        source: SourceIdentity::new("a", name),
        path: format!("{name}.native"),
        bytes: format!("{header}{body}").into_bytes(),
    };
    let run = |body: String, libraries| {
        dependency_fixture_identity(
            SourceIdentity::new("a", "u"),
            "u.native",
            &format!("{header}{body}"),
            libraries,
        )
    };
    for imports in [
        "import \"test/b\" as lb;\nimport \"test/a\" as la;\n",
        "import \"test/a\" as la;\nimport \"test/b\" as lb;\n",
    ] {
        run(
            format!("{imports}{h}"),
            vec![library("test/b", "b", &h), library("test/a", "a", &h)],
        );
    }
    let names = ["Z", "a", "a.b", "a/b"];
    let libraries: Vec<_> = names
        .iter()
        .enumerate()
        .map(|(index, identity)| library(identity, &format!("lib-{index}"), &h))
        .collect();
    let imports: String = libraries
        .iter()
        .enumerate()
        .rev()
        .map(|(index, library)| format!("import {:?} as l{index};\n", library.identity))
        .collect();
    run(format!("{imports}{h}"), libraries);
    let geometry_import = "import \"test/geometry\" as g;\n";
    run(
        format!("{geometry_import}import \"test/a\" as la;\n{h}"),
        vec![
            library("test/geometry", "geometry", &source_literal(fixture, "F")),
            library("test/a", "a", &format!("{geometry_import}{h}")),
        ],
    );
    // Preserve both original chain workloads; every reached library is checked.
    for count in [3, 1_000] {
        let libraries = (0..count)
            .map(|index| {
                let body = if index == 0 {
                    h.clone()
                } else {
                    format!("import \"test/c{}\" as l;\n{h}", index - 1)
                };
                library(&format!("test/c{index}"), &format!("c{index}"), &body)
            })
            .collect();
        run(
            format!("import \"test/c{}\" as l;\n{h}", count - 1),
            libraries,
        );
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn replay_importing_and_call_mapping_units_keep_format_identity() {
    use crate::support::front_end::dependency_fixture_identity;
    use fsl_replay::spine::SuppliedLibrary;
    let fixture = include_str!("../../fsl-replay-engine/src/execute/tests.rs");
    let profile = source_literal(REPLAY_EXECUTION, "PROFILE");
    let header = format!("language \"ix:native\" edition \"1-draft\";\n{profile}");
    {
        let constant = "BIG";
        let library = SuppliedLibrary {
            identity: "test/units".to_owned(),
            source: SourceIdentity::new("agent-ix", "test:units"),
            path: "test:units".to_owned(),
            bytes: format!("{header}{}", source_literal(fixture, constant)).into_bytes(),
        };
        dependency_fixture_identity(SourceIdentity::new("agent-ix", "test:replay"), "test:replay",
            &format!("{header}import \"test/units\" as u;\nfunction q using v(x: Int[0, 9]): Boolean pure {{ u::big(x) }}\n"), vec![library]);
    }
    let fixture = include_str!("../../fsl-replay-spine/src/spine/call/tests.rs");
    let source = source_literal(fixture, "FIXTURE_F");
    emitted(
        SourceIdentity::new("agent-ix", "spine-run-fixture"),
        "tc-452-f.native",
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
    )
    .unwrap();
}

/// The graph comparison drops source positions at every depth and nothing
/// else, and reads only `semantic_graph`.
#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn the_graph_comparison_leaves_out_only_source_positions() {
    let graph = |package: &str| semantic_graph_without_regions(package.as_bytes());
    let original = graph(
        r#"{"package":1,"semantic_graph":{"nodes":[{"kind":"a","region":[0,1],"body":{"regions":[2],"span":3,"value":-4}},true,null]}}"#,
    );
    let moved = graph(
        r#"{"package":2,"semantic_graph":{"nodes":[{"kind":"a","region":[5,9],"body":{"regions":[],"span":8,"value":-4}},true,null]}}"#,
    );
    assert_eq!(original, moved);
    assert_eq!(
        String::from_utf8(original.clone()).unwrap(),
        r#"{"nodes":[{"kind":"a","body":{"value":-4,},},true,null,],}"#
    );
    for changed in [
        r#"{"semantic_graph":{"nodes":[{"kind":"b","body":{"value":-4}},true,null]}}"#,
        r#"{"semantic_graph":{"nodes":[{"kind":"a","body":{"value":4}},true,null]}}"#,
        r#"{"semantic_graph":{"nodes":[true,{"kind":"a","body":{"value":-4}},null]}}"#,
        r#"{"semantic_graph":{"nodes":[{"kind":"a","body":{"value":-4}},true]}}"#,
        r#"{"semantic_graph":{"nodes":[{"kind":"a","body":{"value":"-4"}},true,null]}}"#,
    ] {
        assert_ne!(original, graph(changed), "{changed}");
    }
}

// Read actual authored literals without maintaining another source copy.
fn source_literal(test_source: &str, name: &str) -> String {
    fn find(items: &[syn::Item], name: &str) -> Option<String> {
        items.iter().find_map(|item| {
            if let syn::Item::Mod(item) = item {
                return item
                    .content
                    .as_ref()
                    .and_then(|(_, items)| find(items, name));
            }
            let syn::Item::Const(item) = item else {
                return None;
            };
            if item.ident != name {
                return None;
            }
            let syn::Expr::Lit(literal) = item.expr.as_ref() else {
                panic!("{name} must be an authored source literal");
            };
            let syn::Lit::Str(source) = &literal.lit else {
                panic!("{name} must be UTF-8 source");
            };
            Some(source.value())
        })
    }
    find(&syn::parse_file(test_source).unwrap().items, name)
        .unwrap_or_else(|| panic!("fixture literal {name} exists"))
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn checker_family_authored_units_keep_format_identity() {
    let fixture = include_str!("../../fsl-semantics-check/src/check/family.rs");
    plain_fixture(&source_literal(fixture, "UNIT"));
    let terms = vec!["1"; 1_000].join(" + ");
    let source = fixture_text(
        function_literal(fixture, "sum_unit", "language "),
        &[("terms", &terms)],
    );
    let limits = fsl_replay::spine::SpineLimits {
        checking: filament_semantic_value::checking::CheckingLimits::new(5_000),
        ..Default::default()
    };
    crate::support::front_end::emitted_with_authority(
        SourceIdentity::new("a", "u"),
        "unit.native",
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        limits,
    )
    .expect("the owning 5,000-node limit admits the original sum");
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn call_site_authored_units_keep_format_identity() {
    let fixture = include_str!("../../fsl-replay/src/spine/call_site.rs");
    for constant in ["UNIT", "PREDICATE_UNIT"] {
        plain_fixture(&source_literal(fixture, constant));
    }
    plain_fixture(&function_literal(
        fixture,
        "tc_166_call_site_locates_each_case_variant_function",
        "language ",
    ));
    plain_fixture(&source_literal(
        include_str!("../../fsl-replay/tests/it/declared_domain_facade.rs"),
        "UNIT",
    ));
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn compile_facade_authored_units_keep_format_identity() {
    let fixture = include_str!("../../fsl-replay/tests/it/compile_package_facade.rs");
    let header = source_literal(fixture, "HEADER");
    for constant in ["LIST", "TREE"] {
        plain_fixture(&format!("{header}{}", source_literal(fixture, constant)));
    }
    let document = include_bytes!("../fixtures/spine-model.semantic-ir.json");
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let source = fixture_text(
        function_literal(
            fixture,
            "a_domain_package_is_the_i1_input_as_in_the_spine",
            "{HEADER}model ",
        ),
        &[("HEADER", &header)],
    );
    emitted(
        SourceIdentity::new("a", "u"),
        "unit.native",
        source.as_bytes(),
        &packages,
        &DependencyInput::default(),
    )
    .expect("the original facade model unit checks");
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn admission_corpus_authored_units_keep_format_identity() {
    let fixture = include_str!("../../fsl-package-write/src/emit/tests/admission_corpus.rs");
    let header = function_literal(
        include_str!("../../fsl-package-write/src/emit/tests.rs"),
        "package_from_text",
        "language ",
    );
    for constant in ["FORMS_UNIT", "CYCLIC_EQUALITY"] {
        plain_fixture(&fixture_text(
            header.clone(),
            &[("declarations", &source_literal(fixture, constant))],
        ));
    }
    let document = include_bytes!("../fixtures/systems-interface.semantic-ir.json");
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let source = fixture_text(
        format!(
            "{}{}",
            source_literal(fixture, "COMPLETE_V1_HEADER"),
            source_literal(fixture, "SYSTEMS_INTERFACE_UNIT"),
        ),
        &[],
    );
    emitted(
        SourceIdentity::new("agent-ix", "test:spine-model"),
        "program.native",
        source.as_bytes(),
        &packages,
        &DependencyInput::default(),
    )
    .expect("the original systems-interface corpus unit checks");
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn package_dependent_library_keeps_format_identity() {
    let fixture = include_str!("../../fsl-replay-spine/src/spine/dependency_tests.rs");
    let document = include_bytes!("../fixtures/spine-model.semantic-ir.json");
    let body = fixture_text(
        function_literal(
            fixture,
            "an_imported_name_whose_signature_is_package_dependent_refuses",
            "model M =",
        ),
        &[("F", &source_literal(fixture, "F"))],
    );
    let source = format!("{}{body}", source_literal(fixture, "HEADER"));
    emitted(
        SourceIdentity::new("a", "geometry"),
        "geometry.native",
        source.as_bytes(),
        &fsl_model_intake::package_input(
            [document.as_slice()],
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .unwrap(),
        &DependencyInput::default(),
    )
    .expect("the reached library checks under its original selected model");
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn evaluator_source_call_fixture_keeps_checked_identity() {
    let source = source_literal(
        include_str!("../../fsl-eval/tests/it/source_call.rs"),
        "UNIT",
    );
    emitted(
        SourceIdentity::new("a", "u"),
        "unit.native",
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
    )
    .expect("the source-call unit checks before and after formatting");
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn replay_composite_fixture_keeps_checked_identity() {
    use fsl_replay::spine::SpineLimits;
    let profile = source_literal(REPLAY_EXECUTION, "PROFILE");
    let body = source_literal(
        include_str!("../../fsl-replay-engine/src/execute/tests/composite_parity.rs"),
        "UNIT",
    );
    let source = format!("language \"ix:native\" edition \"1-draft\";\n{profile}{body}");
    crate::support::front_end::emitted_with_authority(
        SourceIdentity::new("agent-ix", "test:replay"),
        "test:replay",
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .expect("the recursive-record, sequence, enum and text fixture checks");
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn wide_integer_fixture_units_keep_checked_identity() {
    // The repository-native TC-909 admitted vectors, including its comment
    // between unary minus and the i128::MIN magnitude.
    let header = source_literal(
        include_str!("../../fsl-replay-spine/src/spine/wide_integer_tests.rs"),
        "HEADER",
    );
    for (parameter, body) in [
        ("Int[0, 18446744073709551615]", "x >= 0"),
        ("Int[0, 9223372036854775808]", "x >= 0"),
        ("Int[0, 18446744073709551616]", "x >= 0"),
        ("Int[-170141183460469231731687303715884105728, 170141183460469231731687303715884105727]", "x <= 170141183460469231731687303715884105727"),
        ("Int[-170141183460469231731687303715884105728, 0]", "x >= -170141183460469231731687303715884105728"),
        ("Int[-170141183460469231731687303715884105728, 0]", "x >= - 170141183460469231731687303715884105728"),
        ("Int[-170141183460469231731687303715884105728, 0]", "x >= -// the minimum\n170141183460469231731687303715884105728"),
        ("Int[-170141183460469231731687303715884105728, 0]", "x >= -170141183460469231731687303715884105727"),
    ] {
        let source = format!("{header}function u using v(x: {parameter}): Boolean pure {{ {body} }}\n");
        emitted(
            SourceIdentity::new("a", "u"), "unit.native", source.as_bytes(),
            &fsl_semantics::model::intake::ModelPackageInput::new(), &DependencyInput::default(),
        ).unwrap_or_else(|refusal| panic!("{body}: the admitted wide-integer fixture checks: {refusal}"));
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn checked_file_fixtures_keep_package_identity_and_second_pass_bytes() {
    let spine_model = crate::support::spine_model::unit();
    let document = include_bytes!("../fixtures/spine-model.semantic-ir.json");
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    for (name, bytes) in [
        (
            "spine-compile.native",
            include_bytes!("../fixtures/spine-compile.native").as_slice(),
        ),
        (
            "spine-run.native",
            include_bytes!("../fixtures/spine-run.native").as_slice(),
        ),
        ("spine-model.native", spine_model.as_bytes()),
        (
            "value-format.native",
            include_bytes!("../fixtures/value-format.native").as_slice(),
        ),
    ] {
        emitted(
            SourceIdentity::new("test", name),
            name,
            bytes,
            &packages,
            &DependencyInput::default(),
        )
        .unwrap_or_else(|refusal| panic!("{name}: original must check: {refusal}"));
    }
}

#[trace("TC-885", "FR-003-AC-9")]
#[test]
fn generated_config_version_unit_keeps_checked_identity() {
    let source = crate::support::config_version_spine::spine::unit_text();
    emitted(
        crate::support::config_version_spine::spine::unit_identity(),
        "config-version.native",
        source.as_bytes(),
        &fsl_model_intake::package_input(
            [crate::support::config_version_spine::spine::DOMAIN_PACKAGE.as_bytes()],
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .unwrap(),
        &DependencyInput::default(),
    )
    .expect("ConfigVersion fixture checks before and after formatting");
}

/// FR-249-AC-16: a `mode` switch declaration split across lines formats to
/// its one-line canonical spelling, formatting is idempotent, and the
/// original and the formatted source compile to equal packages.
#[trace("TC-704", "FR-249-AC-16")]
#[test]
fn mode_switch_declarations_format_to_one_line_and_keep_package_identity() {
    use semantic_models::{
        attempt_update_modifies_version_number, config_unit_with_profiles,
        config_version_document_with_operations, empty_frame, operation,
    };
    let document = config_version_document_with_operations(vec![
        attempt_update_modifies_version_number(),
        operation("command", serde_json::json!([]), None, empty_frame()),
    ]);
    let body = "dimension Time;\n\
         unit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         taskset Ctl {\n\
         task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 hi wcet_hi 2 ms;\n\
         }\n\
         release Ctl.a on ConfigVersion::attemptUpdate;\n\
         mode   Ctl hi\n  on ConfigVersion::command ;\n";
    let (text, packages) = config_unit_with_profiles(
        &document,
        "profile t = \"filament.temporal.complete/v1\";\n",
        body,
    );
    let source = SourceIdentity::new("test", "mode-switch-format");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        source.clone(),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let formatted = fsl_cst::format::format(&parsed).unwrap();
    assert!(
        formatted
            .lines()
            .any(|line| line == "mode Ctl hi on ConfigVersion::command;"),
        "{formatted}"
    );
    let reparsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        source.clone(),
        "unit.native",
        formatted.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    assert_eq!(fsl_cst::format::format(&reparsed).unwrap(), formatted);
    // `emitted` compiles the original and its formatted output and asserts
    // that both reach equal packages.
    emitted(
        source,
        "unit.native",
        text.as_bytes(),
        &packages,
        &DependencyInput::default(),
    )
    .unwrap_or_else(|refusal| panic!("mode switch unit must compile: {refusal}"));
}
