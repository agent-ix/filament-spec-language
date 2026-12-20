// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-104: the `ProtocolClause` family's S3 check of a state clause,
//! against TC-458's `ConfigVersion` fixture package
//! (`crate::model_operations`).
//!
//! `versionNumber` is the package-declared bound `VersionNumber` scalar
//! (`Int[0, 1000]`, FR-104-AC-1), declared by the shared `ConfigVersion`
//! fixture ([`crate::model_operations::version_number_value_type`]) and read
//! by FR-056's `value-type/v1` scalar reader. An out-of-bound
//! `versionNumber` in a snapshot therefore refuses at admission (TC-465 rows
//! 20 and 30).

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use filament_checked::model::observation::Observation;
use filament_checked::node::NodeKind;
use filament_exact::ValueType;
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::call::WrongSnapshotCause;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::temporal::StateClauseKind;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{AssemblyCause, AssemblyError, CheckCause, SemanticCheckRefusal};
use fsl_semantics::family::ClaimExtent;
use fsl_semantics::model::key::PopulationKey;
use ix_trace_rs::trace;

use crate::model_operations::{
    admit_and_assemble_with_body, ambiguous_operation_document, archive_population,
    attempt_update_modifies_version_and_parent, attempt_update_modifies_version_number,
    config_unit_with_body, config_version_document, config_version_document_with_operations,
    config_version_document_with_population, empty_frame, frame_test_document, operation,
    probe_operation, subtype_document, subtype_document_with_two_member_population,
    tc464_flag_source, tc464_integer_argument_source, tc464_sub_target_source,
    tc465_creates_subtype_document, tc465_deep_hierarchy_document, tc465_document,
    tc465_document_with, tc465_document_with_archive_population,
    tc465_document_with_archive_population_and_narrow_frame,
    tc465_document_with_frame_modifies_parent_only, tc465_document_with_note_type,
    tc465_document_with_set_field, tc465_document_with_sub_redefining_version_number,
    tc465_document_with_sub_subtype, tc465_document_with_tag_type_sharing_a_field_name,
    version_number_bound, with_unrelated_population, FRAME_CLAUSES, TC465_CLAUSES,
};
use serde_json::json;

/// Assembles and checks `body` (the unit's trailing declarations, e.g.
/// state clauses) against `document`, or every refusal's catalog code --
/// an assembly refusal (FR-104 "Resolution", the `using` alias, context and
/// operation, and the population domain) or a check refusal (typing,
/// observations, definedness), whichever stage caught it: both report the
/// same closed catalog codes (`AssemblyCause`/`CheckCause`'s own
/// `code()`/`cause()`), so a test asserts one shape regardless of stage.
fn check(
    document: &[u8],
    body: &str,
) -> Result<SourceCheckedGraph, Vec<(Code, Option<&'static str>)>> {
    let declarations = match admit_and_assemble_with_body(document, body) {
        Ok(declarations) => declarations,
        Err(refusal) => {
            return Err(refusal
                .errors()
                .iter()
                .map(|error| (error.cause.code(), Some(error.cause.catalog_code().cause())))
                .collect())
        }
    };
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .map_err(|refusals| {
            refusals
                .iter()
                .map(|refusal| (refusal.cause.code(), refusal.cause.cause()))
                .collect()
        })
}

/// Like [`check`], but keeps the raw [`SemanticCheckRefusal`] of a check-stage
/// refusal (never an assembly one -- callers use this only where the
/// refusal it wants is `check`'s own: `CheckCause::UnanchoredResult`'s
/// payload (FR-104-AC-2), or a refusal's own `location.path` (FR-096;
/// empty at the checked declaration's root, non-empty at a subexpression).
fn check_refusals(
    document: &[u8],
    body: &str,
) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    let declarations = admit_and_assemble_with_body(document, body)
        .unwrap_or_else(|refusal| panic!("assembly refused: {refusal:?}"));
    declarations.check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    )
}

/// Like [`check`], but keeps every assembly-stage refusal's raw
/// [`AssemblyError`] (SR-737 FND-002): its typed `AssemblyCause` payload
/// (e.g. `AmbiguousPopulation`'s `context`/`populations`) and its exact
/// `span`, rather than `check`'s packed catalog-code tuple.
fn assembly_refusals(document: &[u8], body: &str) -> Vec<AssemblyError> {
    admit_and_assemble_with_body(document, body)
        .expect_err("assembly refused")
        .into_errors()
        .into_iter()
        .collect()
}

#[trace("FR-104-AC-7", "TC-902")]
#[test]
fn nested_pre_preserves_each_node_and_its_read_anchor() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    for depth in [1, 2, 12] {
        let body = format!(
            "post P using v on Config::ConfigVersion::attemptUpdate {{ {}self.versionNumber{} = 1 }}\n",
            "pre(".repeat(depth),
            ")".repeat(depth),
        );
        let graph = check(&document, &body).expect("nested historical reads check");
        let clause = graph.checked().state_clause("P").expect("P checked");
        assert_eq!(
            descendants(clause.body().root())
                .iter()
                .filter(|node| matches!(node.kind(), NodeKind::Pre(_)))
                .count(),
            depth,
        );
        let reads: Vec<_> = clause.reads().collect();
        assert!(!reads.is_empty());
        assert!(reads
            .iter()
            .all(|(_, observation)| *observation == Observation::Pre));
    }
}

#[trace("FR-104-AC-7", "TC-902")]
#[test]
fn nested_pre_keeps_ineligible_leaf_and_binding_refusal_locations() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    for depth in [1, 2, 12] {
        for (prefix, leaf, path_prefix) in [
            ("", "1", vec![0]),
            ("let s = self in ", "s.versionNumber", vec![1, 0]),
        ] {
            let body = format!(
                "post P using v on Config::ConfigVersion::attemptUpdate {{ {prefix}{}{leaf}{} = 1 }}\n",
                "pre(".repeat(depth),
                ")".repeat(depth),
            );
            let refusals = check_refusals(&document, &body).expect_err("the leaf is ineligible");
            assert_eq!(refusals.len(), 1, "{body}");
            assert!(
                matches!(
                    refusals[0].cause.as_ref(),
                    CheckCause::WrongSnapshot(WrongSnapshotCause::ForbiddenPreRead)
                ),
                "{body}"
            );
            let mut expected = path_prefix;
            expected.extend(std::iter::repeat_n(0, depth - 1));
            assert_eq!(refusals[0].location.path(), expected, "{body}");
        }
    }
    let body = "post P using v on Config::ConfigVersion::attemptUpdate { \
        pre(let s = self in pre(s.versionNumber)) = 1 }\n";
    let refusals = check_refusals(&document, body).expect_err("a let changes the boundary");
    assert_eq!(refusals.len(), 1);
    assert!(matches!(
        refusals[0].cause.as_ref(),
        CheckCause::WrongSnapshot(WrongSnapshotCause::ForbiddenPreRead)
    ));
    assert_eq!(refusals[0].location.path(), vec![0, 0, 1]);
}

/// Every node of `root`'s subtree, root included. `CheckedNode::descendants`
/// is crate-private; `CheckedNode::children` is public, so this walks with
/// it.
fn descendants(root: filament_checked::CheckedNode<'_>) -> Vec<filament_checked::CheckedNode<'_>> {
    let mut all = vec![root];
    let mut stack = root.children();
    while let Some(node) = stack.pop() {
        all.push(node);
        stack.extend(node.children());
    }
    all
}

const PARENT_ORDER: &str = "invariant ParentOrder using v on Config::ConfigVersion at current { \
    present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber }\n";
const NO_CYCLE: &str = "invariant NoCycle using v on Config::ConfigVersion at current { \
    not reaches(self, self, parent) }\n";
const VERSION_UNCHANGED: &str = "post VersionUnchanged using v on \
    Config::ConfigVersion::attemptUpdate { self.versionNumber = pre(self.versionNumber) }\n";

/// TC-459 step 1 / FR-104-AC-1: the ConfigVersion invariants and
/// postcondition each check, typing `self`, `self.versionNumber` and
/// `self.parent`, with `ParentOrder`'s reads all `current` and
/// `VersionUnchanged`'s left read `post` and right `pre`.
#[trace("TC-459", "FR-104-AC-1", "FSpec-V1-EXPR-018", "FSpec-V1-EXPR-020")]
#[test]
fn the_configversion_state_clauses_check() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let body = format!("{PARENT_ORDER}{NO_CYCLE}{VERSION_UNCHANGED}");
    let graph = check(&document, &body).expect("the three clauses check");

    let parent_order = graph
        .checked()
        .state_clause("ParentOrder")
        .expect("ParentOrder checked");
    assert_eq!(parent_order.kind(), StateClauseKind::Invariant);
    let no_cycle = graph
        .checked()
        .state_clause("NoCycle")
        .expect("NoCycle checked");
    assert_eq!(no_cycle.kind(), StateClauseKind::Invariant);
    let version_unchanged = graph
        .checked()
        .state_clause("VersionUnchanged")
        .expect("VersionUnchanged checked");
    assert_eq!(version_unchanged.kind(), StateClauseKind::Postcondition);

    // `self` is `Reference<Config::ConfigVersion>`.
    let (self_name, self_type) = &parent_order.parameters()[0];
    assert_eq!(self_name, "self");
    assert_eq!(
        self_type,
        &ValueType::Reference(parent_order.context().clone())
    );

    // `self.versionNumber` is an `Attribute` node, typed `Int[0, 1000]`
    // (FR-104-AC-1's bound `VersionNumber` scalar, not the native
    // `Integer`). `self.parent` is an `Attribute` node of
    // `Option<Reference<Config::ConfigVersion>>`.
    let attribute_types: Vec<&ValueType> = descendants(parent_order.body().root())
        .into_iter()
        .filter(|node| matches!(node.kind(), NodeKind::Attribute { .. }))
        .map(|node| node.value_type())
        .collect();
    let version_number_type = version_number_bound();
    assert!(
        attribute_types.contains(&&version_number_type),
        "self.versionNumber: Int[0, 1000]: {attribute_types:?}"
    );
    let parent_type =
        crate::kernel::option_type(ValueType::Reference(parent_order.context().clone()));
    assert!(
        attribute_types.contains(&&parent_type),
        "self.parent: Option<Reference<Config::ConfigVersion>>: {attribute_types:?}"
    );

    // `ParentOrder`'s reads are all `current`, and it has a `Reaches` read
    // (`not reaches(self, self, parent)`) -- `NoCycle`'s own body, checked
    // alongside it here since both share this fixture and this assertion.
    let parent_order_reads: Vec<Observation> = parent_order
        .reads()
        .map(|(_, observation)| observation)
        .collect();
    assert!(!parent_order_reads.is_empty());
    assert!(parent_order_reads
        .iter()
        .all(|observation| *observation == Observation::Current));
    assert!(
        descendants(no_cycle.body().root())
            .into_iter()
            .any(|node| matches!(node.kind(), NodeKind::Reaches { .. })),
        "NoCycle's body has a Reaches node"
    );
    let no_cycle_reads: Vec<Observation> = no_cycle
        .reads()
        .map(|(_, observation)| observation)
        .collect();
    assert!(!no_cycle_reads.is_empty());
    assert!(no_cycle_reads
        .iter()
        .all(|observation| *observation == Observation::Current));

    // `pre(self.versionNumber)` (`VersionUnchanged`'s right operand) is a
    // `Pre` node over that same `Attribute`.
    assert!(
        descendants(version_unchanged.body().root())
            .into_iter()
            .any(|node| matches!(
                node.kind(),
                NodeKind::Pre(operand)
                    if matches!(node.at(*operand).kind(), NodeKind::Attribute { .. })
            )),
        "pre(self.versionNumber) is a Pre node over an Attribute node"
    );

    // `VersionUnchanged`'s left read is `post`, its right `pre`.
    let mut version_unchanged_reads: Vec<Observation> = version_unchanged
        .reads()
        .map(|(_, observation)| observation)
        .collect();
    version_unchanged_reads.sort();
    assert_eq!(
        version_unchanged_reads,
        vec![Observation::Pre, Observation::Post]
    );
}

/// TC-044 / FR-015-AC-5 on the checked route: a dereference field resolves
/// through the reference carrier to the target type's declared field, a
/// `pre`/`post` clause resolves the named operation with its declared result,
/// and a missing field, a missing operation, a scalar used as a reference and
/// a field read straight off the reference carrier each refuse with no
/// checked clause.
#[trace("TC-044", "FR-015-AC-5", "FR-363-AC-9", "FR-056-AC-9")]
#[test]
fn dereference_fields_and_operation_roles_resolve_on_the_checked_route() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let guarded = "invariant Parent using v on Config::ConfigVersion at current { \
        present(self.parent) implies deref(value(self.parent)).versionNumber <= self.versionNumber \
        and reaches(self, self, parent) }\n\
        pre Before using v on Config::ConfigVersion::attemptUpdate { self.versionNumber >= 0 }\n\
        post After using v on Config::ConfigVersion::attemptUpdate { result and \
        self.versionNumber = pre(self.versionNumber) }\n";
    let graph = check(&document, guarded).expect("the dereference and operation clauses check");

    // The dereferenced field is the target's `versionNumber`, typed with the
    // package-declared bound, and `self.parent` is the optional reference.
    let parent = graph
        .checked()
        .state_clause("Parent")
        .expect("Parent checked");
    assert!(parent.operation().is_none());
    let attributes: Vec<&ValueType> = descendants(parent.body().root())
        .into_iter()
        .filter(|node| matches!(node.kind(), NodeKind::Attribute { .. }))
        .map(|node| node.value_type())
        .collect();
    let bound = version_number_bound();
    assert_eq!(
        attributes.iter().filter(|ty| ***ty == bound).count(),
        2,
        "the dereferenced and the self versionNumber reads: {attributes:?}"
    );
    assert!(
        attributes.contains(&&crate::kernel::option_type(ValueType::Reference(
            parent.context().clone()
        )))
    );

    // Both operation clauses resolve the one declared operation, declared by
    // the context type itself.
    for (name, kind) in [
        ("Before", StateClauseKind::Precondition),
        ("After", StateClauseKind::Postcondition),
    ] {
        let clause = graph
            .checked()
            .state_clause(name)
            .expect("operation clause checked");
        assert_eq!(clause.kind(), kind);
        let operation = clause.operation().expect("the clause names its operation");
        assert_eq!(operation.declaration().name(), "attemptUpdate");
        assert_eq!(operation.declaring().clone(), clause.context().clone());
    }
    assert!(graph
        .checked()
        .state_clause("After")
        .unwrap()
        .binds_result());

    // Refusals: no partial graph.
    for (body, expected) in [
        (
            "pre B using v on Config::ConfigVersion::missing { true }\n",
            (Code::MissingDeclaration, Some("missing-name")),
        ),
        (
            "invariant M using v on Config::ConfigVersion at current { \
             present(self.parent) implies deref(value(self.parent)).missing <= 1 }\n",
            (Code::MissingDeclaration, Some("missing-name")),
        ),
        (
            "invariant S using v on Config::ConfigVersion at current { \
             deref(self.versionNumber).versionNumber = 1 }\n",
            (Code::IllTyped, Some("type-mismatch")),
        ),
        (
            "invariant C using v on Config::ConfigVersion at current { \
             present(self.parent) implies self.parent.versionNumber = 1 }\n",
            (Code::IllTyped, Some("type-mismatch")),
        ),
    ] {
        let refusals = check(&document, body).expect_err(body);
        assert_eq!(refusals, vec![expected], "{body}");
    }
}

/// TC-044 / FR-015-AC-5: an absent declared field after `deref` is a missing
/// declaration located at the field read, with the owner's field locus kept.
#[trace("TC-044", "FR-015-AC-5", "FR-363-AC-9", "FR-056-AC-9")]
#[test]
fn an_absent_field_after_deref_refuses_missing_name_at_the_field_read() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let body = "invariant M using v on Config::ConfigVersion at current { \
        present(self.parent) implies deref(value(self.parent)).missing <= 1 }\n";
    let refusals = check_refusals(&document, body).expect_err("the absent field refuses");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal, got {refusals:?}");
    };
    assert_eq!(refusal.cause.code(), Code::MissingDeclaration);
    assert_eq!(refusal.cause.cause(), Some("missing-name"));
    assert_eq!(
        refusal.location,
        Location::at(
            Origin::StateClause {
                clause: "M".to_owned(),
                index: 0,
            },
            &[1, 0],
        ),
    );
}

/// TC-044 / FR-015-AC-5: an operation parameter is scoped to its operation.
/// `target` resolves in a clause on `probe`, and refuses in a state invariant
/// and in a clause on another operation.
#[trace("TC-044", "FR-015-AC-5")]
#[test]
fn an_operation_parameter_is_not_visible_outside_its_operation() {
    let document = config_version_document_with_operations(vec![
        probe_operation(),
        attempt_update_modifies_version_number(),
    ]);
    check(
        &document,
        "pre In using v on Config::ConfigVersion::probe { deref(target).versionNumber = 1 }\n",
    )
    .expect("the parameter resolves inside its operation");
    for body in [
        "invariant Out using v on Config::ConfigVersion at current { \
         deref(target).versionNumber = 1 }\n",
        "post Other using v on Config::ConfigVersion::attemptUpdate { \
         deref(target).versionNumber = 1 }\n",
    ] {
        let refusals = check(&document, body).expect_err(body);
        assert_eq!(
            refusals,
            vec![(Code::MissingDeclaration, Some("missing-name"))],
            "{body}"
        );
    }
}

/// V1-TYPE-024: a subtype source and base-type target traverse an inherited
/// edge without erasing either operand's checked reference identity.
#[test]
#[trace("TC-459", "FR-104-AC-9", "FSpec-V1-TYPE-024", "FSpec-FR-043-AC-4")]
fn subtype_reachability_accepts_an_inherited_supertype_edge() {
    let document = subtype_document(probe_operation());
    let body = "pre SubCycle using v on Config::Sub::probe { \
        reaches(self, target, parent) }\n";
    let graph = check(&document, body).expect("Sub conforms to the inherited parent edge owner");
    let clause = graph
        .checked()
        .state_clause("SubCycle")
        .expect("checked state clause");
    let NodeKind::Reaches {
        source,
        target,
        edge,
    } = clause.body().root().kind()
    else {
        panic!("expected a checked reachability node");
    };
    assert_eq!(
        clause.body().root().at(*source).value_type(),
        &ValueType::Reference(clause.context().clone())
    );
    assert_eq!(
        clause.body().root().at(*target).value_type(),
        &ValueType::Reference(edge.owner.clone())
    );
}

/// V1-TYPE-024: the target must conform to the inherited edge owner.
#[test]
#[trace("TC-460", "FR-104-AC-9", "FSpec-V1-TYPE-024", "FSpec-FR-043-AC-4")]
fn subtype_reachability_refuses_an_unrelated_target_type() {
    let mut probe = probe_operation();
    probe["params"][0]["typeRef"] = json!("ix://example/config-version/Other");
    let document = with_unrelated_population(subtype_document(probe));
    let body = "pre SubCycle using v on Config::Sub::probe { \
        reaches(self, target, parent) }\n";
    assert_eq!(
        check(&document, body).expect_err("Other does not conform to ConfigVersion"),
        vec![(Code::IllTyped, Some("operator-ineligible"))]
    );
}

#[trace("FR-091-AC-39", "TC-394", "FSpec-TC-192", "FSpec-FR-147-AC-11")]
#[test]
fn a_complete_function_does_not_enable_integer_operators_in_a_state_only_clause() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let body = "function seed using v(): Boolean pure { true }\n\
        invariant StateOnly using v on Config::ConfigVersion at current { \
        if true then true else 7 mod 3 = 1 }\n";
    let mut declarations =
        admit_and_assemble_with_body(&document, body).expect("assembly succeeds");
    assert_eq!(declarations.functions.len(), 1);
    assert_eq!(declarations.state_clauses.len(), 1);
    declarations.state_clauses[0].selection.selection.identity =
        "filament.state.finite/v1".to_owned();
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the state-only clause refuses");
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_eq!(refusals[0].cause.code(), Code::UnsupportedConstruct);
    assert!(matches!(
        refusals[0].cause.as_ref(),
        CheckCause::ProfileProhibitedOperator(fsl_forms::BinaryOperator::IntegerMod)
    ));
    assert_eq!(refusals[0].location.path(), vec![2, 0]);
}

/// TC-459 step 2 / FR-104-AC-2: `post R using v on
/// Config::ConfigVersion::attemptUpdate { result }` checks with
/// `result: Boolean`.
#[trace("TC-459", "FR-104-AC-2", "FR-104-AC-19", "FSpec-V1-EXPR-020")]
#[test]
fn a_postcondition_reads_result_typed_as_the_operations_result() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let body = "post R using v on Config::ConfigVersion::attemptUpdate { result }\n";
    let graph = check(&document, body).expect("`result` checks in a postcondition");
    let r = graph.checked().state_clause("R").expect("R checked");
    assert_eq!(r.body().root().value_type(), &ValueType::Boolean);
}

/// FR-104-AC-19: a Boolean comparison is accepted as a postcondition root,
/// while an integer field root refuses at the root with the literal cause.
#[trace("TC-459", "FR-104-AC-19")]
#[test]
fn postcondition_comparison_is_boolean_and_integer_root_is_refused() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let comparison = "post Equal using v on Config::ConfigVersion::attemptUpdate { self.versionNumber = self.versionNumber }\n";
    let graph = check(&document, comparison).expect("the Boolean comparison checks");
    assert_eq!(
        graph
            .checked()
            .state_clause("Equal")
            .expect("Equal checked")
            .body()
            .root()
            .value_type(),
        &ValueType::Boolean
    );

    let integer_root =
        "post Number using v on Config::ConfigVersion::attemptUpdate { self.versionNumber }\n";
    let refusals = check(&document, integer_root).expect_err("an integer root refuses");
    assert_eq!(refusals, [(Code::IllTyped, Some("non-boolean-root"))]);
    let located = check_refusals(&document, integer_root).expect_err("an integer root refuses");
    assert_eq!(located[0].location.path(), Vec::<usize>::new());
}

/// TC-459 step 3 / FR-104-AC-2: `result` in an invariant, and in a `pre`
/// clause of `attemptUpdate`, each refuse `wrong_snapshot`/`wrong-anchor`.
#[trace(
    "TC-459",
    "FR-104-AC-2",
    "FSpec-V1-EXPR-018",
    "FSpec-V1-EXPR-020",
    "FSpec-FR-012-AC-3"
)]
#[test]
fn result_outside_a_postcondition_refuses_wrong_anchor() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let cases = [
        (
            "invariant I using v on Config::ConfigVersion at current { result }\n",
            Some(StateClauseKind::Invariant),
            None,
        ),
        (
            "pre Q using v on Config::ConfigVersion::attemptUpdate { result }\n",
            Some(StateClauseKind::Precondition),
            Some("attemptUpdate"),
        ),
    ];
    for (body, expected_kind, expected_operation) in cases {
        let refusals =
            check(&document, body).expect_err("`result` refuses outside a postcondition");
        assert_eq!(refusals.len(), 1);
        assert_eq!(
            refusals[0],
            (
                Code::WrongSnapshot,
                Some(WrongSnapshotCause::WrongAnchor.as_str())
            )
        );

        // FR-104-AC-2: the refusal names the clause kind and the operation,
        // at `result`, the whole body here, so the locus is the root.
        let refusals = check_refusals(&document, body).expect_err("check-stage refusal");
        assert_eq!(refusals.len(), 1);
        assert!(matches!(refusals[0].cause.as_ref(),
            CheckCause::UnanchoredResult { clause, operation }
                if *clause == expected_kind && operation.as_deref() == expected_operation));
        assert_eq!(
            refusals[0].location.path(),
            Vec::<usize>::new(),
            "{:?}",
            refusals[0].location
        );
    }
}

/// TC-459 step 4 / FR-104-AC-7, over a package whose `attemptUpdate` frame
/// also modifies `parent`.
#[trace(
    "TC-459",
    "FR-104-AC-7",
    "FSpec-V1-EXPR-021",
    "FR-006-AC-1",
    "FR-006-AC-2"
)]
#[test]
fn postconditions_of_an_operation_that_modifies_parent() {
    let document = config_version_document(
        attempt_update_modifies_version_and_parent(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    // (a) refuses `unproved-presence` at `value(self.parent)`: a fact about
    // `pre(self.parent)` never discharges `value(self.parent)` at `post`.
    let a = "post A using v on Config::ConfigVersion::attemptUpdate { \
        present(pre(self.parent)) implies deref(value(self.parent)).versionNumber > 0 }\n";
    let refusals = check(&document, a).expect_err("(a) refuses unproved-presence");
    assert_eq!(refusals.len(), 1);
    assert_eq!(
        refusals[0],
        (Code::UndefinedExpression, Some("unproved-presence"))
    );

    // (b) checks: the whole condition is under `pre`, every read `pre`.
    let b = "post B using v on Config::ConfigVersion::attemptUpdate { \
        pre(present(self.parent) implies deref(value(self.parent)).versionNumber > 0) }\n";
    let graph = check(&document, b).expect("(b) checks");
    let clause = graph.checked().state_clause("B").expect("B checked");
    assert!(clause
        .reads()
        .all(|(_, observation)| observation == Observation::Pre));

    // (c), (d) refuse forbidden-pre-read: a bare or let-aliased read has no
    // eligible syntax of its own inside the `pre`.
    for (name, body) in [
        (
            "C",
            "post C using v on Config::ConfigVersion::attemptUpdate { \
                let x = self.versionNumber in pre(x) = 1 }\n",
        ),
        (
            "D",
            "post D using v on Config::ConfigVersion::attemptUpdate { \
                let s = self in pre(s.versionNumber) = 1 }\n",
        ),
    ] {
        let refusals = check(&document, body)
            .err()
            .unwrap_or_else(|| panic!("{name} refuses forbidden-pre-read"));
        assert_eq!(refusals.len(), 1, "{name}");
        assert_eq!(
            refusals[0],
            (
                Code::WrongSnapshot,
                Some(WrongSnapshotCause::ForbiddenPreRead.as_str())
            ),
            "{name}"
        );
    }

    // (e) checks: `let s = pre(self) in s.versionNumber = 1`, its read `pre`.
    let e = "post E using v on Config::ConfigVersion::attemptUpdate { \
        let s = pre(self) in s.versionNumber = 1 }\n";
    let graph = check(&document, e).expect("(e) checks");
    let clause = graph.checked().state_clause("E").expect("E checked");
    assert!(clause
        .reads()
        .all(|(_, observation)| observation == Observation::Pre));
}

/// TC-459 step 5 / FR-104-AC-8, over a package variant that adds
/// `probe(target: ConfigVersion)` with no result and an empty frame.
#[trace("TC-459", "FR-104-AC-8")]
#[test]
fn clauses_of_an_operation_with_a_reference_typed_parameter() {
    let document = config_version_document(probe_operation(), Vec::new(), Vec::new(), json!([]));

    // (a) the postcondition `deref(target).versionNumber = 1` reads `post`.
    let a = "post A using v on Config::ConfigVersion::probe { \
        deref(target).versionNumber = 1 }\n";
    let graph = check(&document, a).expect("(a) checks");
    assert!(graph
        .checked()
        .state_clause("A")
        .expect("A checked")
        .reads()
        .all(|(_, observation)| observation == Observation::Post));

    // (b) the precondition, same body, reads `pre`.
    let b = "pre B using v on Config::ConfigVersion::probe { \
        deref(target).versionNumber = 1 }\n";
    let graph = check(&document, b).expect("(b) checks");
    assert!(graph
        .checked()
        .state_clause("B")
        .expect("B checked")
        .reads()
        .all(|(_, observation)| observation == Observation::Pre));

    // (c) the postcondition `pre(deref(target).versionNumber) = 1` reads
    // `pre`.
    let c = "post C using v on Config::ConfigVersion::probe { \
        pre(deref(target).versionNumber) = 1 }\n";
    let graph = check(&document, c).expect("(c) checks");
    assert!(graph
        .checked()
        .state_clause("C")
        .expect("C checked")
        .reads()
        .all(|(_, observation)| observation == Observation::Pre));

    // (d) the postcondition `pre(target) = target` refuses
    // `forbidden-pre-read`: a bare parameter alone is never eligible.
    let d = "post D using v on Config::ConfigVersion::probe { pre(target) = target }\n";
    let refusals = check(&document, d).expect_err("(d) refuses forbidden-pre-read");
    assert_eq!(refusals.len(), 1);
    assert_eq!(
        refusals[0],
        (
            Code::WrongSnapshot,
            Some(WrongSnapshotCause::ForbiddenPreRead.as_str())
        )
    );
}

/// TC-460 / FR-104-AC-3, AC-4: each ill-formed state clause refuses its own
/// catalog code, and no row yields a checked clause.
#[trace("TC-460", "FR-104-AC-3")]
#[test]
fn missing_and_ambiguous_names_refuse_at_their_locus() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );

    // Row 1: `on Config::Missing` refuses missing-name.
    let row1 = "invariant A using v on Config::Missing at current { true }\n";
    let refusals = check(&document, row1).expect_err("row 1 refuses");
    assert_eq!(refusals.len(), 1);
    assert_eq!(
        refusals[0],
        (Code::MissingDeclaration, Some("missing-name"))
    );

    // Row 4: a second `ParentOrder` refuses ambiguous-name at both -- one
    // refusal per declaration, each at its own locus.
    let row4 = format!("{PARENT_ORDER}{PARENT_ORDER}");
    let refusals = check(&document, &row4).expect_err("row 4 refuses");
    assert!(refusals
        .iter()
        .all(|refusal| *refusal == (Code::AmbiguousDeclaration, Some("ambiguous-name"))));
    assert_eq!(refusals.len(), 2);
    let located = check_refusals(&document, &row4).expect_err("row 4 refuses");
    assert_eq!(located.len(), 2);
    assert_eq!(
        located[0].location,
        Location::root(Origin::StateClause {
            clause: "ParentOrder".to_owned(),
            index: 0,
        }),
        "the first ParentOrder is its own locus"
    );
    assert_eq!(
        located[1].location,
        Location::root(Origin::StateClause {
            clause: "ParentOrder".to_owned(),
            index: 1,
        }),
        "the second ParentOrder is its own locus"
    );

    // Row 9: `function ParentOrder` beside the clause refuses
    // ambiguous-name at both declarations (FR-109's shared namespace),
    // again each at its own locus.
    let row9 = format!("{PARENT_ORDER}function ParentOrder using v(): Boolean pure {{ true }}\n");
    let refusals = check(&document, &row9).expect_err("row 9 refuses");
    assert!(refusals
        .iter()
        .all(|refusal| *refusal == (Code::AmbiguousDeclaration, Some("ambiguous-name"))));
    assert_eq!(refusals.len(), 2);
    let located = check_refusals(&document, &row9).expect_err("row 9 refuses");
    assert_eq!(located.len(), 2);
    assert_eq!(
        located[0].location,
        Location::root(Origin::Body {
            function: "ParentOrder".to_owned(),
            index: 0,
        }),
        "the function's own declaration is its locus"
    );
    assert_eq!(
        located[1].location,
        Location::root(Origin::StateClause {
            clause: "ParentOrder".to_owned(),
            index: 0,
        }),
        "the clause's own declaration is its locus"
    );
}

/// TC-460 rows 2, 3, 5-8, 10 / FR-104-AC-3, AC-4.
#[trace("TC-460", "FR-104-AC-3", "FR-104-AC-4", "FR-006-AC-5")]
#[test]
fn ill_typed_and_operator_ineligible_clauses_refuse() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );

    // Row 2: `on Config::ConfigVersion::missing` refuses missing-name, at
    // the operation name span (SR-737 FND-004 leftover).
    let row2 = "pre B using v on Config::ConfigVersion::missing { true }\n";
    let refusals = check(&document, row2).expect_err("row 2 refuses");
    assert_eq!(refusals.len(), 1);
    assert_eq!(
        refusals[0],
        (Code::MissingDeclaration, Some("missing-name"))
    );
    let (unit, _) = config_unit_with_body(&document, row2);
    let errors = assembly_refusals(&document, row2);
    assert_eq!(errors.len(), 1);
    let AssemblyCause::UnresolvedOperation { context, operation } = &errors[0].cause else {
        panic!("expected UnresolvedOperation, got {:?}", errors[0].cause);
    };
    assert_eq!(context, "Config::ConfigVersion");
    assert_eq!(operation, "missing");
    assert_eq!(
        &unit[errors[0].span.start..errors[0].span.end],
        "missing",
        "the assembler's span is the operation name as written, not the whole `on` clause"
    );

    // Row 3: a non-Boolean invariant body refuses `non-boolean-root`, at
    // the body itself (its whole condition is the ill-typed root, so the
    // refusal's locus is the declaration's root, an empty child-index path).
    let row3 = "invariant C using v on Config::ConfigVersion at current { self.versionNumber }\n";
    let refusals = check(&document, row3).expect_err("row 3 refuses");
    assert_eq!(refusals.len(), 1);
    assert_eq!(refusals[0], (Code::IllTyped, Some("non-boolean-root")));
    let located = check_refusals(&document, row3).expect_err("row 3 refuses");
    assert_eq!(located.len(), 1);
    assert_eq!(
        located[0].location.path(),
        Vec::<usize>::new(),
        "at the body: {:?}",
        located[0].location
    );

    // Row 5: `pre(self.versionNumber)` in an invariant refuses
    // forbidden-pre-read (`pre` is legal only in a postcondition), at the
    // `pre` itself: a proper subexpression of the `= 1` root, a non-empty
    // child-index path.
    let row5 = "invariant D using v on Config::ConfigVersion at current { \
        pre(self.versionNumber) = 1 }\n";
    let refusals = check(&document, row5).expect_err("row 5 refuses");
    assert_eq!(refusals.len(), 1);
    assert_eq!(
        refusals[0],
        (
            Code::WrongSnapshot,
            Some(WrongSnapshotCause::ForbiddenPreRead.as_str())
        )
    );
    let located = check_refusals(&document, row5).expect_err("row 5 refuses");
    assert_eq!(located.len(), 1);
    // `= 1`'s left child (index 0) is the `pre`.
    assert_eq!(
        located[0].location.path(),
        vec![0],
        "{:?}",
        located[0].location
    );

    // Row 6: `pre(result)` in a postcondition refuses forbidden-pre-read.
    // Here the `pre` call is the whole body, so its locus is the root.
    let row6 = "post E using v on Config::ConfigVersion::attemptUpdate { pre(result) }\n";
    let refusals = check(&document, row6).expect_err("row 6 refuses");
    assert_eq!(refusals.len(), 1);
    assert_eq!(
        refusals[0],
        (
            Code::WrongSnapshot,
            Some(WrongSnapshotCause::ForbiddenPreRead.as_str())
        )
    );
    let located = check_refusals(&document, row6).expect_err("row 6 refuses");
    assert_eq!(located.len(), 1);
    assert_eq!(
        located[0].location.path(),
        Vec::<usize>::new(),
        "the pre is the body root here: {:?}",
        located[0].location
    );

    // Row 7: `reaches(self, self, versionNumber)` refuses
    // operator-ineligible: `versionNumber` is not reference-typed. The
    // whole body is the `reaches` call, so the refusal is at the root.
    let row7 = "invariant F using v on Config::ConfigVersion at current { \
        reaches(self, self, versionNumber) }\n";
    let refusals = check(&document, row7).expect_err("row 7 refuses");
    assert_eq!(refusals.len(), 1);
    assert_eq!(refusals[0], (Code::IllTyped, Some("operator-ineligible")));
    let located = check_refusals(&document, row7).expect_err("row 7 refuses");
    assert_eq!(located.len(), 1);
    assert_eq!(
        located[0].location.path(),
        Vec::<usize>::new(),
        "at the reaches, which is the body root here: {:?}",
        located[0].location
    );

    // Row 8: `deref(value(self.parent)).versionNumber < 5` unguarded refuses
    // unproved-presence at `value(self.parent)`, a proper subexpression of
    // the `<` root.
    let row8 = "invariant G using v on Config::ConfigVersion at current { \
        deref(value(self.parent)).versionNumber < 5 }\n";
    let refusals = check(&document, row8).expect_err("row 8 refuses");
    assert_eq!(refusals.len(), 1);
    assert_eq!(
        refusals[0],
        (Code::UndefinedExpression, Some("unproved-presence"))
    );
    let located = check_refusals(&document, row8).expect_err("row 8 refuses");
    assert_eq!(located.len(), 1);
    // `<`'s left child (0) is the `Attribute`, whose reference operand (0)
    // is `deref(value(self.parent))`, whose own operand (0) is
    // `value(self.parent)`.
    assert_eq!(
        located[0].location.path(),
        vec![0, 0, 0],
        "{:?}",
        located[0].location
    );

    // Row 10: `reaches` in a function body refuses operator-ineligible, at
    // the root: the whole body is the `reaches` call (SR-737 FND-004
    // leftover).
    let row10 = "function r using v(x: Config::ConfigVersion, y: Config::ConfigVersion): \
        Boolean pure { reaches(x, y, parent) }\n";
    let refusals = check(&document, row10).expect_err("row 10 refuses");
    assert_eq!(refusals.len(), 1);
    assert_eq!(refusals[0], (Code::IllTyped, Some("operator-ineligible")));
    let located = check_refusals(&document, row10).expect_err("row 10 refuses");
    assert_eq!(located.len(), 1);
    assert_eq!(
        located[0].location,
        Location::root(Origin::Body {
            function: "r".to_owned(),
            index: 0,
        }),
        "the reaches call is the whole function body"
    );
}

/// FSpec FR-012-AC-8: `pre(..)` in an invariant, and in a precondition,
/// each refuse `wrong_snapshot`/`forbidden-pre-read` at the `pre` node when
/// the clause is checked (linking), and none completes a Boolean. The
/// postcondition form of the same body checks, so the refusal is the
/// clause kind's, not the body's.
///
/// Mutation used (derived by reading, not executed): widening the
/// `Expression::Pre` kind test in `state_clause.rs` (the clause kind as the
/// typer reads it) to also accept `Invariant` or `Precondition` makes the
/// matching case check instead of refuse, so this test goes red.
#[trace("FSpec-V1-EXPR-018", "FSpec-V1-EXPR-019", "FSpec-FR-012-AC-8")]
#[test]
fn pre_in_an_invariant_or_a_precondition_refuses_forbidden_pre_read_at_the_pre() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let cases = [
        "invariant I using v on Config::ConfigVersion at current { \
            pre(self.versionNumber) = 1 }\n",
        "pre P using v on Config::ConfigVersion::attemptUpdate { \
            pre(self.versionNumber) = 1 }\n",
    ];
    for body in cases {
        let refusals = check_refusals(&document, body).expect_err("pre refuses outside a post");
        assert_eq!(refusals.len(), 1, "{body}");
        assert!(
            matches!(
                refusals[0].cause.as_ref(),
                CheckCause::WrongSnapshot(WrongSnapshotCause::ForbiddenPreRead)
            ),
            "{body}"
        );
        // `= 1`'s left child (index 0) is the `pre`.
        assert_eq!(refusals[0].location.path(), vec![0], "{body}");
    }
    let post = "post P using v on Config::ConfigVersion::attemptUpdate { \
        pre(self.versionNumber) = 1 }\n";
    check(&document, post).expect("the same body checks as a postcondition");
}

/// TC-461 / FR-104-AC-5, AC-6: one `operation-contract` requirement per
/// clause and per named frame, and stable clause identity.
#[trace("TC-461", "FR-104-AC-5")]
#[test]
fn one_requirement_record_per_clause_and_frame() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let body = format!("{PARENT_ORDER}{NO_CYCLE}{VERSION_UNCHANGED}");

    // Step 1: four records -- one extent, one domain, one `DomainKey`, and
    // one occurrence key apiece (SR-737 FND-002).
    let graph = check(&document, &body).expect("the unit checks");
    assert_eq!(graph.requirements().len(), 4);
    let mut domain_keys: Vec<DomainKey> = Vec::new();
    let mut roles: Vec<(String, u64)> = Vec::new();
    for (key, record) in graph.requirements() {
        assert_eq!(
            record.requirements().kind(),
            filament_checked::model::capability::Capability::OperationContract
        );
        let ClaimExtent::Unbounded(domains) = record.requirements().extent() else {
            panic!("every record names config_history's unbounded population");
        };
        assert_eq!(
            domains.len(),
            1,
            "one population domain, no other unbounded position"
        );
        let (domain_key, kind) = domains.iter().next().expect("one domain");
        assert_eq!(
            kind,
            DomainKind::Population,
            "the one domain is a population"
        );
        assert_eq!(
            kind.finite_kind(),
            Some(fsl_foundation::bound::FiniteBoundKind::Cardinality),
            "a population domain is boundable by Cardinality"
        );
        domain_keys.push(domain_key.clone());
        roles.push((
            key.origin().role().as_str().to_owned(),
            key.origin().ordinal(),
        ));
    }
    for domain_key in &domain_keys[1..] {
        assert_eq!(
            domain_key, &domain_keys[0],
            "one population (config_history), one equal DomainKey across every record"
        );
    }
    roles.sort();
    let claims = roles.iter().filter(|(role, _)| role == "claim").count();
    let generated = roles.iter().filter(|(role, _)| role == "generated").count();
    assert_eq!(
        (claims, generated),
        (3, 1),
        "three clauses' own claim occurrences, and attemptUpdate's one generated frame \
         occurrence: {roles:?}"
    );

    // Step 2: without `VersionUnchanged`, two records, no frame record.
    let without = format!("{PARENT_ORDER}{NO_CYCLE}");
    let graph = check(&document, &without).expect("the unit checks without VersionUnchanged");
    assert_eq!(graph.requirements().len(), 2);
}

/// TC-461 step 3 / FR-104-AC-6: checking the same unit twice, and with its
/// clauses reordered, gives each clause the same node identity and the same
/// requirement record keys.
#[trace("TC-461", "FR-104-AC-6")]
#[test]
fn clause_identity_and_requirement_keys_are_stable() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let forward = format!("{PARENT_ORDER}{NO_CYCLE}{VERSION_UNCHANGED}");
    let reverse = format!("{VERSION_UNCHANGED}{NO_CYCLE}{PARENT_ORDER}");

    let a = check(&document, &forward).expect("forward order checks");
    let b = check(&document, &forward).expect("forward order checks again");
    let c = check(&document, &reverse).expect("reverse order checks");

    for name in ["ParentOrder", "NoCycle", "VersionUnchanged"] {
        let identity_a = a.checked().state_clause(name).expect("checked").identity();
        let identity_b = b.checked().state_clause(name).expect("checked").identity();
        let identity_c = c.checked().state_clause(name).expect("checked").identity();
        assert_eq!(identity_a, identity_b, "{name}");
        assert_eq!(identity_a, identity_c, "{name}");
    }
    let mut keys_a: Vec<_> = a.requirements().keys().collect();
    let mut keys_b: Vec<_> = b.requirements().keys().collect();
    let mut keys_c: Vec<_> = c.requirements().keys().collect();
    keys_a.sort();
    keys_b.sort();
    keys_c.sort();
    assert_eq!(keys_a, keys_b);
    assert_eq!(keys_a, keys_c);
}

/// TC-461 step 4 / FR-104-AC-6: `ParentOrder2` (an added clause with
/// `ParentOrder`'s own body) shares `ParentOrder`'s node identity, and the
/// unit yields five records.
#[trace("TC-461", "FR-104-AC-6")]
#[test]
fn two_clauses_of_equal_kind_anchor_and_body_share_identity() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let parent_order_2 = PARENT_ORDER.replacen("ParentOrder", "ParentOrder2", 1);
    let body = format!("{PARENT_ORDER}{NO_CYCLE}{VERSION_UNCHANGED}{parent_order_2}");
    let graph = check(&document, &body).expect("the unit checks");

    let parent_order = graph
        .checked()
        .state_clause("ParentOrder")
        .expect("checked");
    let parent_order_2 = graph
        .checked()
        .state_clause("ParentOrder2")
        .expect("checked");
    assert_eq!(parent_order.identity(), parent_order_2.identity());
    assert_eq!(graph.requirements().len(), 5);

    // The shared node carries two `claim` occurrences, ordinals 0
    // (`ParentOrder`, first in source order) and 1 (`ParentOrder2`).
    assert_eq!(parent_order.claim().role().as_str(), "claim");
    assert_eq!(parent_order.claim().ordinal(), 0);
    assert_eq!(parent_order_2.claim().role().as_str(), "claim");
    assert_eq!(parent_order_2.claim().ordinal(), 1);
}

/// TC-461 step 5 / FR-104 "Requirements": over a package with a second,
/// unbounded population `archive` over `ConfigVersion`, each clause refuses
/// `ambiguous_declaration`/`ambiguous-name` at its `on`, naming `archive`
/// and `config_history`. A domain package population is always unbounded
/// (`Population(None)`, no domain package population ever declares a
/// maximum -- `fsl-semantics/src/model/domain_package.rs:451-479`, FSpec
/// FR-153), so TC-461 step 5's other, bounded-`archive` half is not a real
/// case: FR-104 and TC-461 were amended to drop it rather than describe an
/// unrepresentable state (SR-737 FND-003).
#[trace("TC-461", "FR-104-AC-5")]
#[test]
fn two_no_maximum_populations_of_one_type_refuse_ambiguous_name() {
    let document = config_version_document_with_population(
        attempt_update_modifies_version_number(),
        archive_population(),
    );
    let body = format!("{PARENT_ORDER}{NO_CYCLE}{VERSION_UNCHANGED}");
    let (unit, _) = config_unit_with_body(&document, &body);
    let errors = assembly_refusals(&document, &body);
    assert_eq!(errors.len(), 3, "one refusal per clause");
    for error in &errors {
        assert_eq!(error.cause.code(), Code::AmbiguousDeclaration);
        let AssemblyCause::AmbiguousPopulation {
            context,
            populations,
        } = &error.cause
        else {
            panic!("expected AmbiguousPopulation, got {:?}", error.cause);
        };
        assert_eq!(context, "Config::ConfigVersion");
        let names: Vec<&str> = populations
            .iter()
            .map(|key| key.node.rsplit('/').next().expect("a node identity"))
            .collect();
        assert_eq!(
            names,
            vec!["archive", "config_history"],
            "the two populations, in ascending DeclarationKey order"
        );
        assert_eq!(
            &unit[error.span.start..error.span.end],
            "Config::ConfigVersion",
            "the span is the clause's `on` context"
        );
    }
}

/// SR-736 FND-001: two operations with equal frame content (both an empty
/// `modifies`/`creates`/`deletes`) still key two distinct `operation-contract`
/// frame records, one per operation, in source order -- never merged into
/// one and never an internal fault, whether their own records happen to
/// differ (probe 1: `Integer` vs `Boolean` results) or coincide (probe 2:
/// both `Boolean`).
#[trace("TC-461", "FR-104-AC-5")]
#[test]
fn two_operations_with_equal_frames_each_keep_their_own_frame_record() {
    let integer_and_boolean = config_version_document_with_operations(vec![
        operation(
            "isStable",
            json!([]),
            Some("ix://filament/native/Boolean"),
            empty_frame(),
        ),
        operation(
            "versionTotal",
            json!([]),
            Some("ix://filament/native/Integer"),
            empty_frame(),
        ),
    ]);
    let body = "post A using v on Config::ConfigVersion::isStable { result }\n\
        post B using v on Config::ConfigVersion::versionTotal { true }\n";
    let graph = check(&integer_and_boolean, body).expect("two equal-frame operations both check");
    assert_eq!(
        graph.requirements().len(),
        4,
        "two clause records and two distinct frame records"
    );

    let two_boolean = config_version_document_with_operations(vec![
        operation(
            "isStable",
            json!([]),
            Some("ix://filament/native/Boolean"),
            empty_frame(),
        ),
        operation(
            "isFresh",
            json!([]),
            Some("ix://filament/native/Boolean"),
            empty_frame(),
        ),
    ]);
    let body = "post A using v on Config::ConfigVersion::isStable { result }\n\
        post B using v on Config::ConfigVersion::isFresh { result }\n";
    let graph = check(&two_boolean, body).expect("two Boolean operations both check");
    assert_eq!(
        graph.requirements().len(),
        4,
        "content-identical frame records still stay separate, one per operation"
    );
}

/// SR-736 FND-008: the frame occurrence ordinal is minted from the
/// operations' own identity (ascending `DeclarationKey`, then operation
/// name as UTF-8 bytes), over every operation the unit's clauses name --
/// never from which clause happens to name an operation first. Checking
/// two operations with equal (empty) frames, then reversing the clauses
/// that name them, gives the very same occurrence key -> record mapping in
/// both orders: not merely the same set of keys (which reordering alone
/// could not disturb), but the same record at each key.
#[trace("TC-461", "FR-104-AC-6")]
#[test]
fn frame_occurrence_ordinal_is_independent_of_clause_order() {
    let document = config_version_document_with_operations(vec![
        operation(
            "isStable",
            json!([]),
            Some("ix://filament/native/Boolean"),
            empty_frame(),
        ),
        operation(
            "versionTotal",
            json!([]),
            Some("ix://filament/native/Integer"),
            empty_frame(),
        ),
    ]);
    let forward = "post A using v on Config::ConfigVersion::isStable { result }\n\
        post B using v on Config::ConfigVersion::versionTotal { true }\n";
    let reverse = "post B using v on Config::ConfigVersion::versionTotal { true }\n\
        post A using v on Config::ConfigVersion::isStable { result }\n";
    let forward_graph = check(&document, forward).expect("forward order checks");
    let reverse_graph = check(&document, reverse).expect("reverse order checks");

    assert_eq!(
        forward_graph.requirements(),
        reverse_graph.requirements(),
        "the same occurrence key names the same record in both clause orders"
    );

    let generated: Vec<u64> = forward_graph
        .requirements()
        .keys()
        .filter(|key| key.origin().role().as_str() == "generated")
        .map(|key| key.origin().ordinal())
        .collect();
    assert_eq!(
        generated.len(),
        2,
        "one frame occurrence per operation, role `generated` (SR-736 FND-009)"
    );
    let mut ordinals = generated;
    ordinals.sort_unstable();
    assert_eq!(
        ordinals,
        vec![0, 1],
        "the two operations' frame ordinals are 0 and 1, whichever clause names them first"
    );
}

/// SR-736 FND-002: a clause over a subtype still names its supertype's
/// unbounded population, by conformance (FR-084's `allInstances<T>`), not
/// exact identity; a clause over a type no population covers gets no
/// population domain at all -- its extent is `Bounded` when nothing else
/// contributes an unbounded domain.
#[trace("TC-461", "FR-104-AC-5")]
#[test]
fn population_coverage_is_by_conformance_and_absent_when_none_covers() {
    let subtype = subtype_document(attempt_update_modifies_version_number());
    let body = "invariant SubInvariant using v on Config::Sub at current { true }\n";
    let graph = check(&subtype, body).expect("Sub's invariant checks");
    let record = graph
        .requirements()
        .values()
        .next()
        .expect("one requirement record");
    assert_eq!(
        record.requirements().extent().to_wire(),
        "unbounded",
        "Sub's clause still names config_history's population, by conformance"
    );

    let uncovered = ambiguous_operation_document();
    let body = "invariant LeftInvariant using v on Config::Left at current { true }\n";
    let graph = check(&uncovered, body).expect("Left's invariant checks");
    let record = graph
        .requirements()
        .values()
        .next()
        .expect("one requirement record");
    assert_eq!(
        record.requirements().extent().to_wire(),
        "bounded",
        "no population covers Left, so the clause names no population domain"
    );
}

/// SR-736 FND-010: a population's `DomainKey` names the object-type node of
/// the population's own declared member type that covers the clause's
/// context, never the clause's own (possibly proper-subtype) context type.
/// `config_history` declares exactly one member, `ConfigVersion`; an
/// invariant over `Sub` (a proper subtype, covered only by conformance) and
/// one over `ConfigVersion` itself therefore key `config_history`'s domain
/// identically.
#[trace("TC-461", "FR-104-AC-5")]
#[test]
fn population_domain_key_is_the_populations_own_member_type() {
    let subtype = subtype_document(attempt_update_modifies_version_number());
    let body = "invariant SubInvariant using v on Config::Sub at current { true }\n\
        invariant ConfigVersionInvariant using v on Config::ConfigVersion at current { true }\n";
    let graph = check(&subtype, body).expect("both invariants check");
    assert_eq!(
        graph.requirements().len(),
        2,
        "one record per clause, neither names an operation"
    );

    let mut domain_keys: Vec<DomainKey> = Vec::new();
    for record in graph.requirements().values() {
        let ClaimExtent::Unbounded(domains) = record.requirements().extent() else {
            panic!("both clauses name config_history's unbounded population");
        };
        assert_eq!(
            domains.len(),
            1,
            "config_history's population is the clause's only unbounded domain"
        );
        let (key, kind) = domains.iter().next().expect("one domain");
        assert_eq!(kind, DomainKind::Population);
        domain_keys.push(key.clone());
    }
    assert_eq!(
        domain_keys[0], domain_keys[1],
        "Sub's and ConfigVersion's clauses key config_history's population identically: \
         the DomainKey names config_history's own declared member type (ConfigVersion), \
         never Sub itself"
    );
}

/// SR-736 FND-011: a population that declares two or more member types
/// still has exactly one `DomainKey` -- its canonical member (the least of
/// its declared member types in ascending `DeclarationKey` order), whatever
/// member type a clause's context conforms to. `config_history` here
/// declares both `Sub` and `ConfigVersion` as its own members (not `Sub` by
/// conformance alone, as [`population_domain_key_is_the_populations_own_member_type`]
/// covers): a clause on each still gives one equal key.
#[trace("TC-461", "FR-104-AC-5")]
#[test]
fn population_with_several_members_has_one_canonical_domain_key() {
    let document =
        subtype_document_with_two_member_population(attempt_update_modifies_version_number());
    let body = "invariant SubInvariant using v on Config::Sub at current { true }\n\
        invariant ConfigVersionInvariant using v on Config::ConfigVersion at current { true }\n";
    let graph = check(&document, body).expect("both invariants check");
    assert_eq!(
        graph.requirements().len(),
        2,
        "one record per clause, neither names an operation"
    );

    let mut domain_keys: Vec<DomainKey> = Vec::new();
    for record in graph.requirements().values() {
        let ClaimExtent::Unbounded(domains) = record.requirements().extent() else {
            panic!("both clauses name config_history's unbounded population");
        };
        assert_eq!(domains.len(), 1, "one population domain per clause");
        let (key, kind) = domains.iter().next().expect("one domain");
        assert_eq!(kind, DomainKind::Population);
        domain_keys.push(key.clone());
    }
    assert_eq!(
        domain_keys[0], domain_keys[1],
        "config_history declares two member types (Sub, ConfigVersion); a clause on \
         either still keys its one domain by the same canonical member"
    );
}

/// SR-723 FND-007 / SR-736 FND-006: an operation a supertype declares is
/// visible on a subtype's effective view, keeping the declaring type
/// (`declaring != context`); two unrelated ancestors that each declare an
/// operation of the same name, neither more derived than the other, are
/// ambiguous.
#[trace("TC-458", "FR-103-AC-1")]
#[test]
fn operation_visibility_on_subtypes_inherits_or_refuses_ambiguous() {
    let subtype = subtype_document(attempt_update_modifies_version_number());
    let body = "post P using v on Config::Sub::attemptUpdate { result }\n";
    let graph = check(&subtype, body).expect("Sub inherits attemptUpdate");
    let clause = graph.checked().state_clause("P").expect("P checked");
    let operation = clause.operation().expect("P names an operation");
    assert_ne!(
        clause.context().clone(),
        operation.declaring().clone(),
        "attemptUpdate's declaring type (ConfigVersion) is not Sub itself"
    );

    let ambiguous = ambiguous_operation_document();
    let body = "post Q using v on Config::Both::dup { result }\n";
    let refusals = check(&ambiguous, body).expect_err("Both::dup is ambiguous");
    assert_eq!(refusals.len(), 1);
    assert_eq!(
        refusals[0],
        (Code::AmbiguousDeclaration, Some("ambiguous-name"))
    );
}

// ---------------------------------------------------------------------------
// FR-106 check 11: the frame and delta check, end to end over a precondition
// and a postcondition on `attemptUpdate` (a gap: check 11 was
// previously exercised only by `frame.rs`'s own unit tests, never through
// `admit_observations`'s `Invocation` path). `attemptUpdate`'s frame is
// `modifies: [versionNumber]` ([`attempt_update_modifies_version_number`]),
// so `parent` is a field outside `modifies` (check 11.3's own fixture).
// ---------------------------------------------------------------------------

fn frame_label(identity: &str) -> fsl_semantics::model::observation::DocumentRef {
    fsl_semantics::model::observation::DocumentRef {
        authority: "test".to_owned(),
        identity: identity.to_owned(),
    }
}

fn frame_model_header() -> serde_json::Value {
    json!({"identity": "example/config-version"})
}

fn frame_identity_json(
    label: &fsl_semantics::model::observation::DocumentRef,
) -> serde_json::Value {
    json!({
    "authority": label.authority,
    "identity": label.identity,
    })
}

/// A `config_history` snapshot: `objects`, each `(key, version_number,
/// parent_key)` (`parent_key` `None` means `parent` is absent).
fn frame_snapshot_bytes(
    label: &fsl_semantics::model::observation::DocumentRef,
    observation: &str,
    objects: &[(&str, i64, Option<&str>)],
) -> Vec<u8> {
    let config_version = "ix://example/config-version/ConfigVersion";
    let population = "ix://example/config-version/config_history";
    let objects: Vec<_> = objects
        .iter()
        .map(|(key, version_number, parent)| {
            let parent_field = match parent {
                Some(parent_key) => {
                    json!({"present": {"reference": {"population": population, "key": parent_key}}})
                }
                None => json!({"absent": {}}),
            };
            json!({
                "key": key,
                "type": config_version,
                "fields": {
                    "versionNumber": {"integer": version_number.to_string()},
                    "parent": parent_field,
                },
            })
        })
        .collect();
    let value = json!({
        "format": "filament.state.snapshot/v1",
        "identity": frame_identity_json(label),
        "observation": observation,
        "model": frame_model_header(),
        "populations": [
            {"population": population, "complete": true, "objects": objects},
        ],
    });
    value.to_string().into_bytes()
}

fn frame_invocation_bytes(
    label: &fsl_semantics::model::observation::DocumentRef,
    pre_ref: &fsl_semantics::model::observation::DocumentRef,
    post_ref: &fsl_semantics::model::observation::DocumentRef,
    input: FrameClauseInput<'_>,
) -> Vec<u8> {
    let population = "ix://example/config-version/config_history";
    let object_ref = |key: &str| json!({"population": population, "key": key});
    let value = json!({
        "format": "filament.state.invocation/v1",
        "identity": frame_identity_json(label),
        "model": frame_model_header(),
        "context": "ix://example/config-version/ConfigVersion",
        "operation": "attemptUpdate",
        "self": {"population": population, "key": input.self_key},
        "pre": {
            "identity": frame_identity_json(pre_ref),
        },
        "post": {
            "identity": frame_identity_json(post_ref),
        },
        "parameters": {},
        "result": {"boolean": true},
        "created": input.created.iter().map(|key| object_ref(key)).collect::<Vec<_>>(),
        "deleted": input.deleted.iter().map(|key| object_ref(key)).collect::<Vec<_>>(),
    });
    value.to_string().into_bytes()
}

#[derive(Clone, Copy)]
struct FrameClauseInput<'a> {
    clause_name: &'a str,
    pre_objects: &'a [(&'a str, i64, Option<&'a str>)],
    post_objects: &'a [(&'a str, i64, Option<&'a str>)],
    self_key: &'a str,
    created: &'a [&'a str],
    deleted: &'a [&'a str],
}

fn frame_clause_input<'a>(
    clause_name: &'a str,
    pre_objects: &'a [(&'a str, i64, Option<&'a str>)],
    post_objects: &'a [(&'a str, i64, Option<&'a str>)],
    self_key: &'a str,
    created: &'a [&'a str],
    deleted: &'a [&'a str],
) -> FrameClauseInput<'a> {
    FrameClauseInput {
        clause_name,
        pre_objects,
        post_objects,
        self_key,
        created,
        deleted,
    }
}

/// Runs `clause_name` (`AttemptUpdatePre`/`AttemptUpdatePost`) over an
/// invocation built from `pre_objects`/`post_objects` ((key, versionNumber,
/// parent) triples), self object `self_key`, declared `created`/`deleted`.
fn run_frame_clause(
    clause_name: &str,
    pre_objects: &[(&str, i64, Option<&str>)],
    post_objects: &[(&str, i64, Option<&str>)],
    self_key: &str,
    created: &[&str],
    deleted: &[&str],
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_frame_clause_editing(
        frame_clause_input(
            clause_name,
            pre_objects,
            post_objects,
            self_key,
            created,
            deleted,
        ),
        |bytes| bytes,
    )
}

/// [`run_frame_clause`], with the invocation's bytes passed through
/// `edit_invocation` before they are digested and provisioned.
fn run_frame_clause_editing(
    input: FrameClauseInput<'_>,
    edit_invocation: impl FnOnce(Vec<u8>) -> Vec<u8>,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_frame_clause_limited(
        input,
        edit_invocation,
        fsl_semantics::model::observation::ObservationLimits::default(),
    )
}

/// [`run_frame_clause_editing`] under the given `limits`.
fn run_frame_clause_limited(
    input: FrameClauseInput<'_>,
    edit_invocation: impl FnOnce(Vec<u8>) -> Vec<u8>,
    limits: fsl_semantics::model::observation::ObservationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_frame_clause_with(input, edit_invocation, |bytes| bytes, |bytes| bytes, limits)
}

/// [`run_frame_clause_limited`], with the pre and post snapshots' bytes
/// passed through `edit_pre` and `edit_post` before they are digested.
fn run_frame_clause_with(
    input: FrameClauseInput<'_>,
    edit_invocation: impl FnOnce(Vec<u8>) -> Vec<u8>,
    edit_pre: impl FnOnce(Vec<u8>) -> Vec<u8>,
    edit_post: impl FnOnce(Vec<u8>) -> Vec<u8>,
    limits: fsl_semantics::model::observation::ObservationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_frame_clause_labeled(
        ("pre-snap", "post-snap"),
        input,
        edit_invocation,
        edit_pre,
        edit_post,
        limits,
    )
}

/// [`run_frame_clause_with`], with the pre and post snapshots admitted under
/// the document references whose identity labels are `labels`.
fn run_frame_clause_labeled(
    labels: (&str, &str),
    input: FrameClauseInput<'_>,
    edit_invocation: impl FnOnce(Vec<u8>) -> Vec<u8>,
    edit_pre: impl FnOnce(Vec<u8>) -> Vec<u8>,
    edit_post: impl FnOnce(Vec<u8>) -> Vec<u8>,
    limits: fsl_semantics::model::observation::ObservationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    let document = frame_test_document();
    let packages = crate::package_input([document.as_slice()]).unwrap();

    let declarations = admit_and_assemble_with_body(&document, FRAME_CLAUSES)
        .unwrap_or_else(|refusal| panic!("assembly refused: {refusal:?}"));
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("check refused: {refusals:?}"));
    let clause = graph
        .checked()
        .state_clause(input.clause_name)
        .expect("clause is declared");

    let pre = frame_label(labels.0);
    let pre_bytes = edit_pre(frame_snapshot_bytes(&pre, "pre", input.pre_objects));
    let pre = fsl_semantics::model::observation::DocumentRef { ..pre };
    let post = frame_label(labels.1);
    let post_bytes = edit_post(frame_snapshot_bytes(&post, "post", input.post_objects));
    let post = fsl_semantics::model::observation::DocumentRef { ..post };
    let invocation = frame_label("invocation");
    let invocation_bytes = edit_invocation(frame_invocation_bytes(&invocation, &pre, &post, input));
    let invocation = fsl_semantics::model::observation::DocumentRef { ..invocation };

    let mut snapshots = BTreeMap::new();
    snapshots.insert(pre.clone(), pre_bytes);
    snapshots.insert(post.clone(), post_bytes);
    let mut invocations = BTreeMap::new();
    invocations.insert(invocation.clone(), invocation_bytes);
    let provisions = fsl_semantics::model::observation::Provisions {
        snapshots: &snapshots,
        invocations: &invocations,
    };
    let selection = fsl_semantics::model::observation::ClauseSelection {
        name: input.clause_name.to_owned(),
        input: fsl_semantics::model::observation::ClauseSelectionInput::Invocation { invocation },
    };
    // The model -> check edge must stay empty (FR-074-AC-3): the caller
    // (here, this test; in production, `fsl-replay/src/spine/clause.rs`)
    // reads the checked clause's own facts into `ClauseFacts`/
    // `OperationFacts`, `admit_observations`'s own model-level input.
    let clause_facts = fsl_semantics::model::observation::ClauseFacts {
        identity: clause.identity().clone(),
        kind: clause.kind(),
        context: clause.context().clone(),
        operation: clause.operation().map(|operation| {
            fsl_semantics::model::observation::OperationFacts {
                declaring: operation.declaring().clone(),
                declaration: crate::operation_copy(operation.declaration()),
            }
        }),
        operations: Default::default(),
        named_populations: fsl_semantics::source::state_clause_named_reads(clause),
    };
    fsl_semantics::model::observation::admit_observations(
        graph.checked().model_selections(),
        graph.scope().types(),
        &clause_facts,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &provisions,
        &selection,
        limits,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
}

fn assert_frame_refused(
    result: Result<
        fsl_semantics::model::observation::AdmittedObservations,
        fsl_semantics::model::observation::AdmissionFailure,
    >,
    expected_code: &str,
    expected_cause: &str,
    expected_object: Option<&str>,
) {
    match result {
        Err(fsl_semantics::model::observation::AdmissionFailure::Refused(record)) => {
            assert_eq!(record.catalog.code(), expected_code);
            assert_eq!(record.catalog.cause(), expected_cause);
            if let Some(expected_object) = expected_object {
                assert_eq!(
                    record.fields.get("object").map(String::as_str),
                    Some(expected_object)
                );
            }
        }
        other => panic!("expected Err(Refused({expected_code}/{expected_cause})), got {other:?}"),
    }
}

/// An invocation whose `pre` and `post` references do not
/// select the pre and post observations of one invocation -- `pre` naming
/// the post-role snapshot, and `post` naming the pre-role snapshot -- is
/// refused `wrong_snapshot`/`wrong-observation` at admission, before any
/// clause value exists. The identity half of FSpec FR-012-AC-1 is
/// [`a_snapshot_naming_another_invocation_refuses_wrong_invocation`].
///
/// Mutation used (derived by reading, not executed): deleting the check-3
/// role comparison in `admit_invocation_documents` admits both swapped
/// invocations, so each `expect_err` below goes red.
#[trace("FSpec-V1-EXPR-020")]
#[test]
fn an_invocation_naming_the_wrong_observation_roles_refuses_wrong_observation() {
    let pre = [("child", 2, None)];
    let post = [("child", 3, None)];
    let swap = |bytes: Vec<u8>| {
        let mut value: serde_json::Value = serde_json::from_slice(&bytes).expect("JSON");
        let object = value.as_object_mut().expect("an invocation object");
        let pre_ref = object.remove("pre").expect("pre");
        let post_ref = object.remove("post").expect("post");
        object.insert("pre".to_owned(), post_ref);
        object.insert("post".to_owned(), pre_ref);
        value.to_string().into_bytes()
    };
    let post_as_pre = |bytes: Vec<u8>| {
        let mut value: serde_json::Value = serde_json::from_slice(&bytes).expect("JSON");
        let object = value.as_object_mut().expect("an invocation object");
        let pre_ref = object.get("pre").cloned().expect("pre");
        object.insert("post".to_owned(), pre_ref);
        value.to_string().into_bytes()
    };
    let swapped = run_frame_clause_editing(
        frame_clause_input("AttemptUpdatePost", &pre, &post, "child", &[], &[]),
        swap,
    );
    assert_frame_refused(swapped, "wrong_snapshot", "wrong-observation", None);
    let doubled = run_frame_clause_editing(
        frame_clause_input("AttemptUpdatePost", &pre, &post, "child", &[], &[]),
        post_as_pre,
    );
    assert_frame_refused(doubled, "wrong_snapshot", "wrong-observation", None);
}

/// Sets a snapshot's `invocation` member to the labels of the invocation
/// whose identity is `identity` (the labels `frame_label` gives it).
fn name_invocation(identity: &str) -> impl FnOnce(Vec<u8>) -> Vec<u8> {
    let named = frame_identity_json(&frame_label(identity));
    move |bytes| {
        let mut value: serde_json::Value = serde_json::from_slice(&bytes).expect("JSON");
        value
            .as_object_mut()
            .expect("a snapshot object")
            .insert("invocation".to_owned(), named);
        value.to_string().into_bytes()
    }
}

fn run_bound_frame_clause(
    clause_name: &str,
    edit_pre: impl FnOnce(Vec<u8>) -> Vec<u8>,
    edit_post: impl FnOnce(Vec<u8>) -> Vec<u8>,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_frame_clause_with(
        frame_clause_input(
            clause_name,
            &[("child", 2, None)],
            &[("child", 3, None)],
            "child",
            &[],
            &[],
        ),
        |bytes| bytes,
        edit_pre,
        edit_post,
        fsl_semantics::model::observation::ObservationLimits::default(),
    )
}

fn assert_wrong_invocation(
    result: Result<
        fsl_semantics::model::observation::AdmittedObservations,
        fsl_semantics::model::observation::AdmissionFailure,
    >,
    snapshot: &str,
    named: &str,
) {
    match result {
        Err(fsl_semantics::model::observation::AdmissionFailure::Refused(record)) => {
            assert_eq!(record.catalog.code(), "wrong_snapshot");
            assert_eq!(record.catalog.cause(), "wrong-invocation");
            let field = |name: &str| record.fields.get(name).map(String::as_str);
            assert_eq!(field("document"), Some(snapshot));
            assert_eq!(field("field"), Some("invocation"));
            assert_eq!(field("required"), Some("invocation"));
            assert_eq!(field("actual"), Some(named));
        }
        other => panic!("expected Err(Refused(wrong_snapshot/wrong-invocation)), got {other:?}"),
    }
}

/// FSpec FR-012-AC-1: a snapshot that names an invocation other than the
/// selected one is refused `wrong_snapshot`/`wrong-invocation`, located at
/// that snapshot, whichever of `pre` and `post` names it, for a
/// postcondition and for a precondition over the same invocation.
#[trace("FR-106-AC-3", "FSpec-FR-012-AC-1", "FSpec-V1-EXPR-020")]
#[test]
fn a_snapshot_naming_another_invocation_refuses_wrong_invocation() {
    let post = run_bound_frame_clause(
        "AttemptUpdatePost",
        |bytes| bytes,
        name_invocation("other-invocation"),
    );
    assert_wrong_invocation(post, "post-snap", "other-invocation");
    let pre = run_bound_frame_clause(
        "AttemptUpdatePost",
        name_invocation("other-invocation"),
        |bytes| bytes,
    );
    assert_wrong_invocation(pre, "pre-snap", "other-invocation");
    let precondition = run_bound_frame_clause(
        "AttemptUpdatePre",
        name_invocation("other-invocation"),
        |bytes| bytes,
    );
    assert_wrong_invocation(precondition, "pre-snap", "other-invocation");
}

/// Snapshots that name the selected invocation, and snapshots that name no
/// invocation, admit.
#[trace("FR-106-AC-3")]
#[test]
fn snapshots_naming_the_selected_invocation_or_none_admit() {
    for clause in ["AttemptUpdatePost", "AttemptUpdatePre"] {
        run_bound_frame_clause(
            clause,
            name_invocation("invocation"),
            name_invocation("invocation"),
        )
        .expect("matching invocation admits");
        run_bound_frame_clause(clause, |bytes| bytes, |bytes| bytes)
            .expect("an unbound snapshot admits");
    }
}

/// TC-464 (precondition over an invocation): `root`'s `versionNumber`
/// changes from 1 to 2; a precondition admits the pre side alone, with no
/// post observation.
#[trace("TC-464", "FR-106-AC-9", "FSpec-V1-EXPR-019")]
#[test]
fn attempt_update_precondition_admits_an_authorized_change() {
    let pre = [("root", 1, None)];
    let post = [("root", 2, None)];
    let observations = run_frame_clause("AttemptUpdatePre", &pre, &post, "root", &[], &[])
        .expect("a precondition over an invocation admits");
    assert!(observations.pre.is_some());
    assert!(observations.post.is_none());
}

/// TC-464 (FR-106 check 11, postcondition): the same authorized change,
/// admitted for `AttemptUpdatePost` over the same pre/post snapshots.
#[trace("TC-465", "FR-106-AC-5", "FSpec-V1-EXPR-020")]
#[test]
fn attempt_update_postcondition_admits_an_authorized_change() {
    let pre = [("root", 1, None)];
    let post = [("root", 2, None)];
    let observations = run_frame_clause("AttemptUpdatePost", &pre, &post, "root", &[], &[])
        .expect("an authorized versionNumber change admits");
    assert!(observations.pre.is_some());
    assert!(observations.post.is_some());
}

/// FR-106 check 11.1: the post snapshot's `child`, absent from pre, is not
/// granted by `attemptUpdate`'s (empty) `creates` -- refuses naming `child`.
#[trace("TC-465", "FR-106-AC-5", "FSpec-V1-EXPR-022")]
#[test]
fn attempt_update_refuses_an_unauthorized_create() {
    let pre = [("root", 1, None)];
    let post = [("root", 1, None), ("child", 1, None)];
    let result = run_frame_clause("AttemptUpdatePost", &pre, &post, "root", &["child"], &[]);
    assert_frame_refused(
        result,
        "frame_violation",
        "unauthorized-change",
        Some("child"),
    );
}

/// FR-106 check 11.2: the pre snapshot's `child`, absent from post, is not
/// granted by `attemptUpdate`'s (empty) `deletes` -- refuses naming `child`.
#[trace("TC-465", "FR-106-AC-5", "FSpec-V1-EXPR-022")]
#[test]
fn attempt_update_refuses_an_unauthorized_delete() {
    let pre = [("root", 1, None), ("child", 1, Some("root"))];
    let post = [("root", 1, None)];
    let result = run_frame_clause("AttemptUpdatePost", &pre, &post, "root", &[], &["child"]);
    assert_frame_refused(
        result,
        "frame_violation",
        "unauthorized-change",
        Some("child"),
    );
}

/// FR-106 check 11.3: `root`'s `parent` changes, a field outside
/// `attemptUpdate`'s `modifies [versionNumber]` -- refuses naming `root`.
#[trace("TC-465", "FR-106-AC-5", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-1")]
#[test]
fn attempt_update_refuses_a_change_outside_modifies() {
    let pre = [("root", 1, None), ("child", 1, None)];
    let post = [("root", 1, Some("child")), ("child", 1, None)];
    let result = run_frame_clause("AttemptUpdatePost", &pre, &post, "root", &[], &[]);
    assert_frame_refused(
        result,
        "frame_violation",
        "unauthorized-change",
        Some("root"),
    );
}

/// FR-106 check 11.4: nothing is actually created between pre and post, but
/// the invocation declares `created: [child]` -- refuses
/// `population_delta_mismatch`/`delta-disagreement`.
#[trace("TC-465", "FR-106-AC-5", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-2")]
#[test]
fn attempt_update_refuses_a_declared_delta_mismatch() {
    let pre = [("root", 1, None)];
    let post = [("root", 1, None)];
    let result = run_frame_clause("AttemptUpdatePost", &pre, &post, "root", &["child"], &[]);
    assert_frame_refused(
        result,
        "population_delta_mismatch",
        "delta-disagreement",
        None,
    );
}

// ---------------------------------------------------------------------------
// TC-464 (FR-106-AC-1, AC-2, AC-6; SR-751 FND-004): positive read and
// admission of FR-106's documents, digest stability, and that admission
// reads nothing ambient. Reuses TC-465's own ConfigVersion package and
// healthy-parent/changed-version fixtures (defined below in this file).
// ---------------------------------------------------------------------------

/// Each admitted object's `versionNumber` as `object=value`, sorted.
fn version_numbers(
    environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
) -> Vec<String> {
    let mut found: Vec<String> = environment
        .objects()
        .iter()
        .filter_map(
            |(reference, attributes)| match attributes.get("versionNumber")? {
                filament_exact::FieldValue::Present(filament_exact::Value::Integer(value)) => {
                    Some(format!(
                        "{}={}",
                        reference.object().as_str(),
                        crate::kernel::integer_text(value)
                    ))
                }
                _ => None,
            },
        )
        .collect();
    found.sort();
    found
}

/// Step 1 (FR-106-AC-1): the healthy-parent snapshot admits one current
/// observation: `config_history` complete, `root.versionNumber` 1,
/// `root.parent` absent, `child.versionNumber` 2, `child.parent` present
/// naming `root`, `self` is `child`, and the snapshot's identity and digest
/// are retained.
#[trace("TC-464", "FR-106-AC-1", "FSpec-V1-EXPR-018")]
#[test]
fn tc464_step1_healthy_parent_admits_one_current_observation() {
    let document = tc465_document();
    let observations =
        run_tc465_current(&document, |_| {}).expect("the healthy-parent snapshot admits");
    let current = observations
        .current
        .expect("an invariant admits a current observation");
    assert_eq!(current.identity.identity, "current-snap");
    assert_eq!(
        current.populations.get(&PopulationKey::decode(
            "ix://example/config-version/config_history".to_owned(),
        )),
        Some(&true),
        "config_history is admitted complete"
    );
    assert_eq!(observations.self_object.object().as_str(), "child");
    assert_eq!(
        version_numbers(&current.environment),
        ["child=2", "root=1"],
        "root's and child's versionNumber are both admitted"
    );
    assert_eq!(
        parents(&current.environment),
        ["child=root", "root=absent"],
        "root.parent is admitted absent and child.parent names root"
    );
}

/// Each admitted object's `parent` as `object=target`, sorted.
fn parents(
    environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
) -> Vec<String> {
    let mut found: Vec<String> = environment
        .objects()
        .iter()
        .filter_map(|(reference, attributes)| {
            let target = match attributes.get("parent")? {
                filament_exact::FieldValue::Absent => "absent".to_owned(),
                filament_exact::FieldValue::Present(filament_exact::Value::Reference(parent)) => {
                    parent.object().as_str().to_owned()
                }
                other => panic!("a parent is a reference or absent: {other:?}"),
            };
            Some(format!("{}={target}", reference.object().as_str()))
        })
        .collect();
    found.sort();
    found
}

/// Equal environments. A field value's `Debug` names only its kind, so the
/// admitted values are compared as values beside the rest of the text.
fn assert_same_environment(
    left: &fsl_semantics::model::object_environment::ObjectEnvironment,
    right: &fsl_semantics::model::object_environment::ObjectEnvironment,
    what: &str,
) {
    assert_eq!(format!("{left:?}"), format!("{right:?}"), "{what}");
    assert!(
        crate::kernel::built(left.objects().same(
            right.objects(),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )),
        "{what}: the admitted values differ"
    );
}

/// Equal admitted observations, values compared as values.
fn assert_same_observations(
    left: &fsl_semantics::model::observation::AdmittedObservations,
    right: &fsl_semantics::model::observation::AdmittedObservations,
    what: &str,
) {
    assert_eq!(format!("{left:?}"), format!("{right:?}"), "{what}");
    for (left, right) in [
        (&left.current, &right.current),
        (&left.pre, &right.pre),
        (&left.post, &right.post),
    ] {
        assert_eq!(left.is_some(), right.is_some(), "{what}");
        if let (Some(left), Some(right)) = (left, right) {
            assert_same_environment(&left.environment, &right.environment, what);
        }
    }
    assert_eq!(left.parameters.len(), right.parameters.len(), "{what}");
    for ((left_name, left), (right_name, right)) in left.parameters.iter().zip(&right.parameters) {
        assert_eq!(left_name, right_name, "{what}");
        assert!(
            crate::kernel::same_value(left, right),
            "{what}: {left_name}"
        );
    }
    match (&left.result, &right.result) {
        (Some(left), Some(right)) => assert!(crate::kernel::same_value(left, right), "{what}"),
        (left, right) => assert_eq!(left.is_some(), right.is_some(), "{what}"),
    }
}

/// Step 2 (FR-106-AC-1): the same snapshot, re-serialized with other
/// whitespace and reversed member order, admits with an equal admitted
/// value.
#[trace("TC-464", "FR-106-AC-1")]
#[test]
fn tc464_step2_a_reserialized_snapshot_gives_an_equal_value() {
    let document = tc465_document();
    let label = frame_label("current-snap");
    let canonical = tc465_healthy_parent(&label);

    // Reversed top-level member order and different (pretty) whitespace --
    // still the same RFC 8785 canonical bytes.
    let object = canonical.as_object().expect("an object");
    let mut reversed = serde_json::Map::new();
    for (key, value) in object.iter().rev() {
        reversed.insert(key.clone(), value.clone());
    }
    let reserialized =
        serde_json::to_string_pretty(&serde_json::Value::Object(reversed)).expect("valid JSON");

    let canonical_bytes = canonical.to_string().into_bytes();
    let reserialized_bytes = reserialized.into_bytes();

    let selected = fsl_semantics::model::observation::DocumentRef { ..label.clone() };
    let mut snapshots_a = BTreeMap::new();
    snapshots_a.insert(selected.clone(), canonical_bytes);
    let mut snapshots_b = BTreeMap::new();
    snapshots_b.insert(selected.clone(), reserialized_bytes);

    let selection = || fsl_semantics::model::observation::ClauseSelectionInput::Current {
        snapshot: selected.clone(),
        anchor: fsl_semantics::model::observation::SelectedAnchor {
            kind: fsl_semantics::model::observation::AnchorKind::Handler,
            name: "validate".to_owned(),
        },
        self_object: Some(fsl_semantics::model::observation::SelectedObject {
            population: PopulationKey::decode(
                "ix://example/config-version/config_history".to_owned(),
            ),
            key: "child".to_owned(),
        }),
    };
    let from_canonical = run_tc465(
        &document,
        "ParentOrder",
        selection(),
        snapshots_a,
        BTreeMap::new(),
    )
    .expect("the canonical bytes admit");
    let from_reserialized = run_tc465(
        &document,
        "ParentOrder",
        selection(),
        snapshots_b,
        BTreeMap::new(),
    )
    .expect("the re-serialized bytes admit");
    // `usage.document_bytes` (SR-751 FND-002 round 2) is deliberately
    // excluded here: it is the raw byte length actually consumed, which
    // legitimately differs between two representations of the same
    // canonical value (reordered members, pretty-printed whitespace) --
    // "an equal admitted value" is about the clause, observations and
    // environment this step's own name and trace describe, not about
    // admission's resource usage.
    let strip_usage =
        |mut observations: fsl_semantics::model::observation::AdmittedObservations| {
            observations.usage = fsl_semantics::model::observation::AdmissionUsage::default();
            observations
        };
    assert_same_observations(
        &strip_usage(from_canonical),
        &strip_usage(from_reserialized),
        "an equal admitted value, whatever whitespace or member order the bytes used",
    );
}

/// Step 3 (FR-106-AC-2): the changed-version invocation admits for
/// `VersionUnchanged`, with distinct pre and post observations, `self`
/// `child` in both, `result` true, no parameters, and empty created and
/// deleted.
#[trace("TC-464", "FR-106-AC-2", "FSpec-V1-EXPR-020")]
#[test]
fn tc464_step3_changed_version_invocation_admits_a_full_observation_set() {
    let document = tc465_document();
    let observations = run_tc465_invocation(&document, |_| {}, |_| {}, |_| {})
        .expect("the changed-version invocation admits");
    let pre = observations
        .pre
        .expect("a postcondition admits a pre observation");
    let post = observations
        .post
        .expect("a postcondition admits a post observation");
    assert!(
        !crate::kernel::built(pre.environment.objects().same(
            post.environment.objects(),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )),
        "pre and post are distinct observations"
    );
    assert_eq!(observations.self_object.object().as_str(), "child");
    assert!(observations.parameters.is_empty(), "no parameters");
    assert!(observations.created.is_empty(), "empty created");
    assert!(observations.deleted.is_empty(), "empty deleted");
    assert!(
        matches!(
            observations.result,
            Some(filament_exact::Value::Boolean(true))
        ),
        "result is true: {:?}",
        observations.result
    );
    assert!(
        version_numbers(&pre.environment).contains(&"child=2".to_owned()),
        "pre's child.versionNumber is 2"
    );
    assert!(
        version_numbers(&post.environment).contains(&"child=3".to_owned()),
        "post's child.versionNumber is 3"
    );
}

/// SR-751 FND-002 round 2: `AdmittedObservations::usage` (FR-109 Outputs'
/// admission-work half of usage) is not left empty for a real,
/// successful admission -- it reports the real byte length, nesting
/// depth and object/value counts this invocation's pre and post
/// snapshots (and the invocation document itself) actually consumed, not
/// a hardcoded zero.
#[trace("TC-464", "FR-106-AC-2")]
#[test]
fn tc464_admission_usage_reports_the_real_documents_consumed() {
    let document = tc465_document();
    let observations = run_tc465_invocation(&document, |_| {}, |_| {}, |_| {})
        .expect("the changed-version invocation admits");
    let usage = observations.usage;
    assert!(
        usage.document_bytes > 0,
        "the sum of every admitted document's byte length is nonzero"
    );
    assert!(
        usage.objects > 0,
        "pre and post each admit at least one object"
    );
    assert!(
        usage.values > 0,
        "pre and post each admit at least one field value"
    );
}

/// Step 4 (FR-106-AC-6): repeating steps 1 and 3 in a process whose
/// working directory is an empty temporary directory gives equal results --
/// admission reads nothing ambient (its provisions are in-memory maps).
/// Serialized against every other test in this binary via a lock, since
/// `std::env::set_current_dir` is process-wide state.
#[trace("TC-464", "FR-106-AC-6")]
#[test]
fn tc464_step4_admission_reads_nothing_ambient() {
    static CWD_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _guard = CWD_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());

    let original_cwd = std::env::current_dir().expect("a current directory exists");
    let document = tc465_document();
    let before_current = run_tc465_current(&document, |_| {})
        .expect("the healthy-parent snapshot admits outside the temp dir");
    let before_invocation = run_tc465_invocation(&document, |_| {}, |_| {}, |_| {})
        .expect("the changed-version invocation admits outside the temp dir");

    let empty_dir = tempfile::tempdir().expect("an empty temporary directory");
    std::env::set_current_dir(empty_dir.path()).expect("chdir into the empty temp dir");
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let after_current = run_tc465_current(&document, |_| {})
            .expect("the healthy-parent snapshot admits inside the empty temp dir");
        let after_invocation = run_tc465_invocation(&document, |_| {}, |_| {}, |_| {})
            .expect("the changed-version invocation admits inside the empty temp dir");
        (after_current, after_invocation)
    }));
    std::env::set_current_dir(&original_cwd).expect("restore the original working directory");
    let (after_current, after_invocation) = result.unwrap_or_else(|payload| {
        std::panic::resume_unwind(payload);
    });

    assert_same_observations(
        &before_current,
        &after_current,
        "an empty working directory admits the same current observation",
    );
    assert_same_observations(
        &before_invocation,
        &after_invocation,
        "an empty working directory admits the same invocation observation",
    );
}

// ---------------------------------------------------------------------------
// TC-464 step 5 (FR-106-AC-8): a `PreCall` selection over the chain
// `a -> b -> c` pre snapshot, for `ReachesTarget` (`probe`'s precondition).
// ---------------------------------------------------------------------------

/// The chain `a -> b -> c` (`c.parent` absent) as a `config_history`
/// snapshot observed `observation`, with `extra_populations` listed after
/// `config_history`.
fn tc464_chain_snapshot(
    label: &fsl_semantics::model::observation::DocumentRef,
    observation: &str,
    complete: bool,
    extra_populations: Vec<serde_json::Value>,
) -> Vec<u8> {
    let population = "ix://example/config-version/config_history";
    let config_version = "ix://example/config-version/ConfigVersion";
    let object = |key: &str, parent: Option<&str>| {
        let parent = match parent {
            Some(parent) => {
                json!({"present": {"reference": {"population": population, "key": parent}}})
            }
            None => json!({"absent": {}}),
        };
        json!({"key": key, "type": config_version,
               "fields": {"versionNumber": {"integer": "1"}, "parent": parent}})
    };
    let mut populations = vec![json!({
        "population": population,
        "complete": complete,
        "objects": [object("a", Some("b")), object("b", Some("c")), object("c", None)],
    })];
    populations.extend(extra_populations);
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": frame_identity_json(label),
        "observation": observation,
        "model": frame_model_header(),
        "populations": populations,
    })
    .to_string()
    .into_bytes()
}

/// `{population, key}` as a snapshot-form reference value.
fn tc464_reference(
    population: &str,
    key: &str,
) -> fsl_semantics::model::observation::SnapshotValue {
    fsl_semantics::model::observation::SnapshotValue::reference(
        fsl_semantics::model::observation::SelectedObject {
            population: PopulationKey::decode(population.to_owned()),
            key: key.to_owned(),
        },
    )
}

/// Admits `clause_name` over `document` with `PreCall { snapshot, self: a,
/// parameters }`, the snapshot being `snapshot_bytes`.
fn run_tc464_pre_call(
    document: &[u8],
    clause_name: &str,
    snapshot_bytes: Vec<u8>,
    parameters: Vec<(&str, fsl_semantics::model::observation::SnapshotValue)>,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    let snapshot = fsl_semantics::model::observation::DocumentRef {
        ..frame_label("pre-call-snap")
    };
    let mut snapshots = BTreeMap::new();
    snapshots.insert(snapshot.clone(), snapshot_bytes);
    run_tc465(
        document,
        clause_name,
        fsl_semantics::model::observation::ClauseSelectionInput::PreCall {
            snapshot,
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(
                    "ix://example/config-version/config_history".to_owned(),
                ),
                key: "a".to_owned(),
            }),
            parameters: parameters
                .into_iter()
                .map(|(name, value)| (crate::kernel::identifier(name).unwrap(), value))
                .collect(),
        },
        snapshots,
        BTreeMap::new(),
    )
}

fn tc464_chain(observation: &str, complete: bool) -> Vec<u8> {
    tc464_chain_snapshot(
        &frame_label("pre-call-snap"),
        observation,
        complete,
        Vec::new(),
    )
}

const TC464_CONFIG_HISTORY: &str = "ix://example/config-version/config_history";

/// Step 5 (FR-106-AC-8): `PreCall { snapshot, self: a, parameters: {target:
/// a} }` for `ReachesTarget` admits one pre observation, `self` `a`, the
/// parameter `target` naming `a`, and no post observation, result or delta
/// (no frame check runs: there is no post state to compare).
#[trace("TC-464", "FR-106-AC-8", "FSpec-V1-EXPR-019")]
#[test]
fn tc464_step5_a_pre_call_admits_one_pre_observation() {
    let document = tc465_document();
    let observations = run_tc464_pre_call(
        &document,
        "ReachesTarget",
        tc464_chain("pre", true),
        vec![("target", tc464_reference(TC464_CONFIG_HISTORY, "a"))],
    )
    .expect("the pre-call observation admits");
    let pre = observations.pre.expect("one pre observation");
    assert_eq!(pre.identity.identity, "pre-call-snap");
    assert!(observations.current.is_none());
    assert!(observations.post.is_none(), "no post observation");
    assert!(observations.result.is_none(), "no result");
    assert!(observations.created.is_empty() && observations.deleted.is_empty());
    assert_eq!(observations.self_object.object().as_str(), "a");
    let [(name, filament_exact::Value::Reference(target))] = &observations.parameters[..] else {
        panic!("one reference parameter: {:?}", observations.parameters);
    };
    assert_eq!(name, "target");
    assert_eq!(target.object().as_str(), "a");
    assert_eq!(target, &observations.self_object);
}

/// Step 5 (FR-106-AC-8): the same selection for `VersionUnchanged`, a
/// postcondition, refuses `wrong_snapshot`/`wrong-observation`.
#[trace("TC-464", "FR-106-AC-8", "FSpec-V1-EXPR-019")]
#[test]
fn tc464_step5_a_pre_call_for_a_postcondition_refuses_wrong_observation() {
    let document = tc465_document();
    let result = run_tc464_pre_call(
        &document,
        "VersionUnchanged",
        tc464_chain("pre", true),
        vec![("target", tc464_reference(TC464_CONFIG_HISTORY, "a"))],
    );
    assert_tc465_refused(result, "wrong_snapshot", "wrong-observation");
}

/// Step 5 (FR-106-AC-8): a pre-call snapshot that says `post` refuses
/// `wrong_snapshot`/`wrong-observation`.
#[trace("TC-464", "FR-106-AC-8", "FSpec-V1-EXPR-019")]
#[test]
fn tc464_step5_a_pre_call_snapshot_saying_post_refuses_wrong_observation() {
    let document = tc465_document();
    let result = run_tc464_pre_call(
        &document,
        "ReachesTarget",
        tc464_chain("post", true),
        vec![("target", tc464_reference(TC464_CONFIG_HISTORY, "a"))],
    );
    assert_tc465_refused(result, "wrong_snapshot", "wrong-observation");
}

/// Step 5 (FR-106-AC-8): no `target` refuses `invalid_runtime_input`/
/// `missing-member`.
#[trace("TC-464", "FR-106-AC-8")]
#[test]
fn tc464_step5_a_pre_call_without_target_refuses_missing_member() {
    let document = tc465_document();
    let result = run_tc464_pre_call(
        &document,
        "ReachesTarget",
        tc464_chain("pre", true),
        Vec::new(),
    );
    let record = assert_tc465_refused(result, "invalid_runtime_input", "missing-member");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("target")
    );
}

/// Step 5 (FR-106-AC-8): `target` naming `ghost`, absent from the complete
/// `config_history`, refuses `dangling_reference`/
/// `absent-target-in-complete-population` naming `ghost` and
/// `config_history`.
#[trace("TC-464", "FR-106-AC-8")]
#[test]
fn tc464_step5_a_pre_call_target_naming_ghost_refuses_dangling_reference() {
    let document = tc465_document();
    let result = run_tc464_pre_call(
        &document,
        "ReachesTarget",
        tc464_chain("pre", true),
        vec![("target", tc464_reference(TC464_CONFIG_HISTORY, "ghost"))],
    );
    let record = assert_tc465_refused(
        result,
        "dangling_reference",
        "absent-target-in-complete-population",
    );
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("ghost")
    );
    assert_eq!(
        record.fields.get("population").map(String::as_str),
        Some(TC464_CONFIG_HISTORY)
    );
}

/// Step 5 (FR-106-AC-8): over the package variant where `Sub` specializes
/// `ConfigVersion` and `archive` has member type `Sub`, `target` naming
/// `a1` in an `archive` listed with no objects and marked `complete:
/// false` -- which no field of `a`, `b` or `c` reaches -- is `Incomplete`
/// with `incomplete_population`/`incomplete-scope` naming `archive`: a
/// declared population a reference parameter names is required.
#[trace("TC-464", "FR-106-AC-8")]
#[test]
fn tc464_step5_a_pre_call_target_in_an_incomplete_archive_is_incomplete() {
    let document = tc465_document_with_archive_population();
    let archive = "ix://example/config-version/archive";
    let snapshot = tc464_chain_snapshot(
        &frame_label("pre-call-snap"),
        "pre",
        true,
        vec![json!({"population": archive, "complete": false, "objects": []})],
    );
    let result = run_tc464_pre_call(
        &document,
        "ReachesTarget",
        snapshot,
        vec![("target", tc464_reference(archive, "a1"))],
    );
    let record = assert_tc465_incomplete(result, "incomplete_population", "incomplete-scope");
    assert_eq!(
        record.fields.get("population").map(String::as_str),
        Some(archive)
    );
}

/// Step 5 (FR-106-AC-8): an undeclared parameter `zextra` naming `a1` in
/// the incomplete `archive` makes no population required: check 10 refuses
/// it `invalid_runtime_input`/`unknown-member`, not check 7 `Incomplete`.
#[trace("TC-464", "FR-106-AC-8")]
#[test]
fn tc464_step5_an_undeclared_parameter_requires_no_population() {
    let document = tc465_document_with_archive_population();
    let archive = "ix://example/config-version/archive";
    let snapshot = tc464_chain_snapshot(
        &frame_label("pre-call-snap"),
        "pre",
        true,
        vec![json!({"population": archive, "complete": false, "objects": []})],
    );
    let result = run_tc464_pre_call(
        &document,
        "ReachesTarget",
        snapshot,
        vec![
            ("target", tc464_reference(TC464_CONFIG_HISTORY, "a")),
            ("zextra", tc464_reference(archive, "a1")),
        ],
    );
    let record = assert_tc465_refused(result, "invalid_runtime_input", "unknown-member");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("zextra")
    );
}

/// Step 5 (FR-106-AC-8): only a reference-valued parameter makes a
/// population required. Over an operation `flag(b: Boolean)` with the
/// precondition `FlagHolds { b }`, a `b` given a reference to `a1` in the
/// incomplete `archive` refuses check 10 `invalid_runtime_input`/
/// `wrong-value-kind`, not check 7 `Incomplete`.
#[trace("TC-464", "FR-106-AC-8")]
#[test]
fn tc464_step5_a_non_reference_parameter_requires_no_population() {
    let (document, clauses) = tc464_flag_source();
    let archive = "ix://example/config-version/archive";
    let snapshot_bytes = tc464_chain_snapshot(
        &frame_label("pre-call-snap"),
        "pre",
        true,
        vec![json!({"population": archive, "complete": false, "objects": []})],
    );
    let snapshot = fsl_semantics::model::observation::DocumentRef {
        ..frame_label("pre-call-snap")
    };
    let result = run_tc465_with_clauses(
        &document,
        &clauses,
        "FlagHolds",
        fsl_semantics::model::observation::ClauseSelectionInput::PreCall {
            snapshot: snapshot.clone(),
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(TC464_CONFIG_HISTORY.to_owned()),
                key: "a".to_owned(),
            }),
            parameters: BTreeMap::from([(
                crate::kernel::identifier("b").unwrap(),
                tc464_reference(archive, "a1"),
            )]),
        },
        BTreeMap::from([(snapshot.clone(), snapshot_bytes)]),
        BTreeMap::new(),
        fsl_semantics::model::observation::ObservationLimits::default(),
    );
    let record = assert_tc465_refused(result, "invalid_runtime_input", "wrong-value-kind");
    assert_eq!(record.fields.get("field").map(String::as_str), Some("b"));
}

// ---------------------------------------------------------------------------
// Check 6.5/10 subtype admission (FSpec FR-151): a `Reference<T>` parameter
// admits an object whose most-specific type conforms to `T` under the
// declared supertypes graph, and refuses `wrong-value-kind` otherwise.
// ---------------------------------------------------------------------------

/// A complete `archive` holding the one `Sub` object `k`.
fn archive_with_sub_object() -> serde_json::Value {
    json!({
        "population": "ix://example/config-version/archive",
        "complete": true,
        "objects": [{
            "key": "k", "type": "ix://example/config-version/Sub",
            "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}},
        }],
    })
}

/// `probe(target: ConfigVersion)` bound to `k`, a `Sub` object of the
/// complete `archive` (`Sub` specializes `ConfigVersion`), admits, and the
/// admitted `target` is `k` typed by its own most-specific type `Sub`.
#[trace("TC-464", "FR-106-AC-8")]
#[test]
fn a_subtype_object_binds_a_supertype_parameter() {
    let document = tc465_document_with_archive_population();
    let snapshot = tc464_chain_snapshot(
        &frame_label("pre-call-snap"),
        "pre",
        true,
        vec![archive_with_sub_object()],
    );
    let observations = run_tc464_pre_call(
        &document,
        "ReachesTarget",
        snapshot,
        vec![(
            "target",
            tc464_reference("ix://example/config-version/archive", "k"),
        )],
    )
    .expect("a Sub object admits for a ConfigVersion parameter");
    let [(name, filament_exact::Value::Reference(target))] = &observations.parameters[..] else {
        panic!("one reference parameter: {:?}", observations.parameters);
    };
    assert_eq!(name, "target");
    assert_eq!(target.object().as_str(), "k");
    let pre = observations.pre.as_ref().expect("one pre observation");
    assert_eq!(
        pre.environment
            .objects()
            .find(target.universe().clone(), "k"),
        Some(target),
        "target is archive's k, typed by k's own type"
    );
    assert_ne!(
        target.object_type(),
        observations.self_object.object_type(),
        "target keeps Sub, not the declared ConfigVersion"
    );
}

/// `probe(target: ConfigVersion)` bound to `o`, an object of `Other`, a type
/// with no declared-supertype chain to `ConfigVersion`, refuses check 10
/// `invalid_runtime_input`/`wrong-value-kind` at `target`.
#[trace("TC-464", "FR-106-AC-8")]
#[test]
fn an_unrelated_type_object_refuses_a_parameter_with_wrong_value_kind() {
    let document = with_unrelated_population(tc465_document());
    let others = "ix://example/config-version/others";
    let snapshot = tc464_chain_snapshot(
        &frame_label("pre-call-snap"),
        "pre",
        true,
        vec![json!({
            "population": others,
            "complete": true,
            "objects": [{"key": "o", "type": "ix://example/config-version/Other", "fields": {}}],
        })],
    );
    let result = run_tc464_pre_call(
        &document,
        "ReachesTarget",
        snapshot,
        vec![("target", tc464_reference(others, "o"))],
    );
    let record = assert_tc465_refused(result, "invalid_runtime_input", "wrong-value-kind");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("target")
    );
}

/// `probeSub(target: Sub)` bound to `a`, a `ConfigVersion` object: the
/// supertype does not conform to its subtype, so check 10 refuses
/// `invalid_runtime_input`/`wrong-value-kind` at `target`.
#[trace("TC-464", "FR-106-AC-8")]
#[test]
fn a_supertype_object_refuses_a_subtype_parameter_with_wrong_value_kind() {
    let (document, clauses) = tc464_sub_target_source();
    let snapshot_bytes = tc464_chain("pre", true);
    let snapshot = fsl_semantics::model::observation::DocumentRef {
        ..frame_label("pre-call-snap")
    };
    let result = run_tc465_with_clauses(
        &document,
        &clauses,
        "SubTargetHolds",
        fsl_semantics::model::observation::ClauseSelectionInput::PreCall {
            snapshot: snapshot.clone(),
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(TC464_CONFIG_HISTORY.to_owned()),
                key: "a".to_owned(),
            }),
            parameters: BTreeMap::from([(
                crate::kernel::identifier("target").unwrap(),
                tc464_reference(TC464_CONFIG_HISTORY, "a"),
            )]),
        },
        BTreeMap::from([(snapshot.clone(), snapshot_bytes)]),
        BTreeMap::new(),
        fsl_semantics::model::observation::ObservationLimits::default(),
    );
    let record = assert_tc465_refused(result, "invalid_runtime_input", "wrong-value-kind");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("target")
    );
}

/// Step 5's archive case over an invocation (FR-106 required populations:
/// "of an invocation or a `PreCall` selection, in the pre snapshot"): the
/// `probe` invocation's `target` naming `a1` in an `archive` its pre
/// snapshot lists with no objects and marks `complete: false` is
/// `Incomplete` with `incomplete_population`/`incomplete-scope` naming
/// `archive`.
#[trace("TC-464", "FR-106-AC-8")]
#[test]
fn tc464_step5_an_invocation_target_in_an_incomplete_archive_is_incomplete() {
    let document = tc465_document_with_archive_population();
    let archive = "ix://example/config-version/archive";
    let result = run_tc465_probe_with(
        &document,
        "ReachesTarget",
        |pre| {
            pre["populations"]
                .as_array_mut()
                .expect("the snapshot lists its populations")
                .push(json!({"population": archive, "complete": false, "objects": []}));
        },
        |invocation| {
            invocation["parameters"]["target"] =
                json!({"reference": {"population": archive, "key": "a1"}});
        },
    );
    let record = assert_tc465_incomplete(result, "incomplete_population", "incomplete-scope");
    assert_eq!(
        record.fields.get("population").map(String::as_str),
        Some(archive)
    );
}

/// Step 5 (FR-106-AC-8): the pre-call snapshot marked `complete: false` is
/// `Incomplete` with `incomplete_population`/`incomplete-scope`.
#[trace("TC-464", "FR-106-AC-8")]
#[test]
fn tc464_step5_an_incomplete_pre_call_snapshot_is_incomplete() {
    let document = tc465_document();
    let result = run_tc464_pre_call(
        &document,
        "ReachesTarget",
        tc464_chain("pre", false),
        vec![("target", tc464_reference(TC464_CONFIG_HISTORY, "a"))],
    );
    let record = assert_tc465_incomplete(result, "incomplete_population", "incomplete-scope");
    assert_eq!(
        record.fields.get("population").map(String::as_str),
        Some(TC464_CONFIG_HISTORY)
    );
}

// ---------------------------------------------------------------------------
// TC-465 (FR-106-AC-3, AC-4, AC-5, AC-7; SR-751 FND-001): admission refuses
// each input defect. Shared package: `ConfigVersion` (`versionNumber`,
// `parent`), `attemptUpdate` (modifies `[versionNumber, parent]` unless a
// row's own package variant says otherwise) and
// `probe(target: ConfigVersion)` (no result, empty frame), one closed
// population `config_history`; `ParentOrder` (invariant) and
// `VersionUnchanged` (`attemptUpdate`'s postcondition) are its two clauses.
// ---------------------------------------------------------------------------

/// SR-750 FND-007 round 2: a grant on `ConfigVersion::versionNumber` (the
/// invocation's own `attemptUpdate` modifies exactly that field) never
/// authorizes a write to `Tag::versionNumber` -- a same-named field of an
/// unrelated type, present as a surviving object across the same
/// invocation's pre and post.
#[trace("TC-465", "FR-106-AC-5", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-5")]
#[test]
fn a_same_named_field_of_an_unrelated_type_is_never_authorized() {
    let document = tc465_document_with_tag_type_sharing_a_field_name();
    let tag = "ix://example/config-version/Tag";
    let population = "ix://example/config-version/config_history";
    let result = run_tc465_invocation(
        &document,
        move |value| {
            value["populations"][0]["objects"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "key": "t1", "type": tag,
                    "fields": {"versionNumber": {"integer": "1"}},
                }));
        },
        move |value| {
            value["populations"][0]["objects"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "key": "t1", "type": tag,
                    "fields": {"versionNumber": {"integer": "2"}},
                }));
        },
        |_| {},
    );
    let record = assert_tc465_refused(result, "frame_violation", "unauthorized-change");
    assert_eq!(
        record.fields.get("population").map(String::as_str),
        Some(population)
    );
    assert_eq!(record.fields.get("object").map(String::as_str), Some("t1"));
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("versionNumber")
    );
}

/// SR-750 FND-007 round 3: check 11 authorizes a creation by conformance
/// to a `creates` grant, as `enforce_frame` does. `attemptUpdate` creates
/// `ConfigVersion`; the post snapshot adds `s1` of type `Sub` (a subtype
/// of `ConfigVersion`, a member of `config_history`), declared in
/// `created`. This admits, with `s1` created as a `Sub`.
#[trace("TC-465", "FR-106-AC-5", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-6")]
#[test]
fn a_creation_of_a_subtype_of_a_creates_grant_admits() {
    let document = tc465_creates_subtype_document();
    let population = "ix://example/config-version/config_history";
    let sub = "ix://example/config-version/Sub";
    let result = run_tc465_invocation(
        &document,
        |_| {},
        move |value| {
            value["populations"][0]["objects"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "key": "s1", "type": sub,
                    "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}},
                }));
        },
        move |value| {
            value["created"] = json!([{"population": population, "key": "s1"}]);
        },
    );
    let admitted = result.unwrap_or_else(|failure| panic!("expected admission, got {failure:?}"));
    assert_eq!(admitted.created.len(), 1);
    assert_eq!(admitted.created[0].object().as_str(), "s1");
    let post = admitted.post.as_ref().expect("post observation");
    assert!(post.environment.objects().contains(&admitted.created[0]));
}

/// SR-750 FND-007 round 3: check 11 authorizes a field write through the
/// field's `redefines` chain, as `enforce_frame` does, never by display
/// name. `Sub` declares `version`, which redefines
/// `ConfigVersion::versionNumber`; `attemptUpdate` modifies only
/// `versionNumber`. A surviving `Sub` object whose `version` changes is
/// covered by that grant, so this admits.
#[trace("TC-465", "FR-106-AC-5", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-5")]
#[test]
fn a_write_to_a_field_that_redefines_a_modifies_grant_admits() {
    let document = tc465_document_with_sub_redefining_version_number();
    let sub = "ix://example/config-version/Sub";
    let sub_object = move |version: &str| {
        json!({
            "key": "s1", "type": sub,
            "fields": {"version": {"integer": version}, "parent": {"absent": {}}},
        })
    };
    let result = run_tc465_invocation(
        &document,
        move |value| {
            value["populations"][0]["objects"]
                .as_array_mut()
                .unwrap()
                .push(sub_object("1"));
        },
        move |value| {
            value["populations"][0]["objects"]
                .as_array_mut()
                .unwrap()
                .push(sub_object("2"));
        },
        |_| {},
    );
    if let Err(failure) = result {
        panic!("expected admission, got {failure:?}");
    }
}

/// The healthy-parent current snapshot (FR-106's own worked example):
/// `root` at 1 with no parent, `child` at 2 naming `root`.
fn tc465_healthy_parent(
    label: &fsl_semantics::model::observation::DocumentRef,
) -> serde_json::Value {
    let population = "ix://example/config-version/config_history";
    let config_version = "ix://example/config-version/ConfigVersion";
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": frame_identity_json(label),
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": frame_model_header(),
        "populations": [{
            "population": population,
            "complete": true,
            "objects": [
                {"key": "root", "type": config_version,
                 "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}},
                {"key": "child", "type": config_version,
                 "fields": {"versionNumber": {"integer": "2"},
                            "parent": {"present": {"reference": {"population": population, "key": "root"}}}}},
            ],
        }],
    })
}

/// The changed-version invocation's pre snapshot: `child` at 2, no parent.
fn tc465_pre_snapshot(label: &fsl_semantics::model::observation::DocumentRef) -> serde_json::Value {
    let population = "ix://example/config-version/config_history";
    let config_version = "ix://example/config-version/ConfigVersion";
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": frame_identity_json(label),
        "observation": "pre",
        "model": frame_model_header(),
        "populations": [{
            "population": population,
            "complete": true,
            "objects": [
                {"key": "child", "type": config_version,
                 "fields": {"versionNumber": {"integer": "2"}, "parent": {"absent": {}}}},
            ],
        }],
    })
}

/// The changed-version invocation's post snapshot: `child` at 3, no parent.
fn tc465_post_snapshot(
    label: &fsl_semantics::model::observation::DocumentRef,
) -> serde_json::Value {
    let population = "ix://example/config-version/config_history";
    let config_version = "ix://example/config-version/ConfigVersion";
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": frame_identity_json(label),
        "observation": "post",
        "model": frame_model_header(),
        "populations": [{
            "population": population,
            "complete": true,
            "objects": [
                {"key": "child", "type": config_version,
                 "fields": {"versionNumber": {"integer": "3"}, "parent": {"absent": {}}}},
            ],
        }],
    })
}

fn tc465_invocation(
    label: &fsl_semantics::model::observation::DocumentRef,
    pre_ref: &fsl_semantics::model::observation::DocumentRef,
    post_ref: &fsl_semantics::model::observation::DocumentRef,
) -> serde_json::Value {
    let population = "ix://example/config-version/config_history";
    json!({
        "format": "filament.state.invocation/v1",
        "identity": frame_identity_json(label),
        "model": frame_model_header(),
        "context": "ix://example/config-version/ConfigVersion",
        "operation": "attemptUpdate",
        "self": {"population": population, "key": "child"},
        "pre": {
            "identity": frame_identity_json(pre_ref),
        },
        "post": {
            "identity": frame_identity_json(post_ref),
        },
        "parameters": {},
        "result": {"boolean": true},
        "created": [],
        "deleted": [],
    })
}

/// Runs `clause_name` over `document`, admitting `selection` under
/// `snapshots`/`invocations` -- TC-465's own harness, `ObservationLimits::
/// default()`.
fn run_tc465(
    document: &[u8],
    clause_name: &str,
    selection: fsl_semantics::model::observation::ClauseSelectionInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    invocations: fsl_semantics::model::observation::DocumentProvision,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_tc465_with_limits(
        document,
        clause_name,
        selection,
        snapshots,
        invocations,
        fsl_semantics::model::observation::ObservationLimits::default(),
    )
}

/// [`run_tc465`], with the `ObservationLimits` given explicitly (SR-750
/// FND-011's `objects_per_document`/`values_per_document` rows).
fn run_tc465_with_limits(
    document: &[u8],
    clause_name: &str,
    selection: fsl_semantics::model::observation::ClauseSelectionInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    invocations: fsl_semantics::model::observation::DocumentProvision,
    limits: fsl_semantics::model::observation::ObservationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_tc465_with_clauses(
        document,
        TC465_CLAUSES,
        clause_name,
        selection,
        snapshots,
        invocations,
        limits,
    )
}

/// [`run_tc465_with_limits`] over the unit declaring `clauses`.
fn run_tc465_with_clauses(
    document: &[u8],
    clauses: &str,
    clause_name: &str,
    selection: fsl_semantics::model::observation::ClauseSelectionInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    invocations: fsl_semantics::model::observation::DocumentProvision,
    limits: fsl_semantics::model::observation::ObservationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_tc465_with_clauses_under(
        Tc465ClauseInput {
            document,
            clauses,
            clause_name,
            selection,
            snapshots,
            invocations,
        },
        limits,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
}

struct Tc465ClauseInput<'a> {
    document: &'a [u8],
    clauses: &'a str,
    clause_name: &'a str,
    selection: fsl_semantics::model::observation::ClauseSelectionInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    invocations: fsl_semantics::model::observation::DocumentProvision,
}

/// [`run_tc465_with_clauses`] under the model normalization limits
/// `model_limits`, which also bound observation admission's conformance
/// walks.
fn run_tc465_with_clauses_under(
    input: Tc465ClauseInput<'_>,
    limits: fsl_semantics::model::observation::ObservationLimits,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    let packages = crate::package_input([input.document]).unwrap();
    let declarations = admit_and_assemble_with_body(input.document, input.clauses)
        .unwrap_or_else(|refusal| panic!("assembly refused: {refusal:?}"));
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("check refused: {refusals:?}"));
    let clause = graph
        .checked()
        .state_clause(input.clause_name)
        .expect("clause is declared");
    let provisions = fsl_semantics::model::observation::Provisions {
        snapshots: &input.snapshots,
        invocations: &input.invocations,
    };
    let clause_facts = fsl_semantics::model::observation::ClauseFacts {
        identity: clause.identity().clone(),
        kind: clause.kind(),
        context: clause.context().clone(),
        operation: clause.operation().map(|operation| {
            fsl_semantics::model::observation::OperationFacts {
                declaring: operation.declaring().clone(),
                declaration: crate::operation_copy(operation.declaration()),
            }
        }),
        operations: Default::default(),
        named_populations: fsl_semantics::source::state_clause_named_reads(clause),
    };
    let selection = fsl_semantics::model::observation::ClauseSelection {
        name: input.clause_name.to_owned(),
        input: input.selection,
    };
    // Admission runs on a 512 KiB stack: reading a document never uses the
    // host stack in proportion to its depth (FR-261).
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn_scoped(scope, || {
                fsl_semantics::model::observation::admit_observations(
                    graph.checked().model_selections(),
                    graph.scope().types(),
                    &clause_facts,
                    &packages,
                    model_limits,
                    &provisions,
                    &selection,
                    limits,
                    &crate::kernel::bounds(),
                    &crate::kernel::storage(),
                )
            })
            .expect("spawn the admission thread")
            .join()
            .expect("admission does not panic")
    })
}

/// Runs `ParentOrder` (invariant, `Current`) over `document`, with the
/// healthy-parent snapshot's JSON `serde_json::Value` mutated by `mutate`
/// before it is serialized.
fn run_tc465_current(
    document: &[u8],
    mutate: impl FnOnce(&mut serde_json::Value),
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_tc465_current_as(document, "current-snap", mutate)
}

/// [`run_tc465_current`] with the snapshot admitted under the document
/// reference whose identity label is `identity`.
fn run_tc465_current_as(
    document: &[u8],
    identity: &str,
    mutate: impl FnOnce(&mut serde_json::Value),
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    let label = frame_label(identity);
    let mut value = tc465_healthy_parent(&label);
    mutate(&mut value);
    let bytes = value.to_string().into_bytes();
    let selected = fsl_semantics::model::observation::DocumentRef { ..label };
    let mut snapshots = BTreeMap::new();
    snapshots.insert(selected.clone(), bytes);
    run_tc465(
        document,
        "ParentOrder",
        fsl_semantics::model::observation::ClauseSelectionInput::Current {
            snapshot: selected,
            anchor: fsl_semantics::model::observation::SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(
                    "ix://example/config-version/config_history".to_owned(),
                ),
                key: "child".to_owned(),
            }),
        },
        snapshots,
        BTreeMap::new(),
    )
}

/// [`run_tc465_current`], with the `ObservationLimits` given explicitly
/// (SR-750 FND-011's `objects_per_document`/`values_per_document` rows).
fn run_tc465_current_with_limits(
    document: &[u8],
    mutate: impl FnOnce(&mut serde_json::Value),
    limits: fsl_semantics::model::observation::ObservationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    let label = frame_label("current-snap");
    let mut value = tc465_healthy_parent(&label);
    mutate(&mut value);
    let bytes = value.to_string().into_bytes();
    let selected = fsl_semantics::model::observation::DocumentRef { ..label };
    let mut snapshots = BTreeMap::new();
    snapshots.insert(selected.clone(), bytes);
    run_tc465_with_limits(
        document,
        "ParentOrder",
        fsl_semantics::model::observation::ClauseSelectionInput::Current {
            snapshot: selected,
            anchor: fsl_semantics::model::observation::SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(
                    "ix://example/config-version/config_history".to_owned(),
                ),
                key: "child".to_owned(),
            }),
        },
        snapshots,
        BTreeMap::new(),
        limits,
    )
}

/// Runs `VersionUnchanged` (postcondition, `Invocation`) over `document`,
/// with the changed-version invocation's own JSON mutated by
/// `mutate_invocation`, and its pre/post snapshots by `mutate_pre`/
/// `mutate_post`.
fn run_tc465_invocation(
    document: &[u8],
    mutate_pre: impl FnOnce(&mut serde_json::Value),
    mutate_post: impl FnOnce(&mut serde_json::Value),
    mutate_invocation: impl FnOnce(&mut serde_json::Value),
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_tc465_invocation_limited(
        document,
        mutate_pre,
        mutate_post,
        mutate_invocation,
        fsl_semantics::model::observation::ObservationLimits::default(),
    )
}

/// The changed-version invocation's selection and the snapshot and
/// invocation provisions holding its three documents.
struct Tc465Documents {
    invocation: fsl_semantics::model::observation::DocumentRef,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    invocations: fsl_semantics::model::observation::DocumentProvision,
}

/// The changed-version invocation's documents, with `mutate_pre`/
/// `mutate_post`/`mutate_invocation` applied to each document's JSON before
/// it is digested.
fn tc465_invocation_documents(
    mutate_pre: impl FnOnce(&mut serde_json::Value),
    mutate_post: impl FnOnce(&mut serde_json::Value),
    mutate_invocation: impl FnOnce(&mut serde_json::Value),
) -> Tc465Documents {
    let pre_label = frame_label("pre-snap");
    let mut pre_value = tc465_pre_snapshot(&pre_label);
    mutate_pre(&mut pre_value);
    let pre_bytes = pre_value.to_string().into_bytes();
    let pre = fsl_semantics::model::observation::DocumentRef { ..pre_label };

    let post_label = frame_label("post-snap");
    let mut post_value = tc465_post_snapshot(&post_label);
    mutate_post(&mut post_value);
    let post_bytes = post_value.to_string().into_bytes();
    let post = fsl_semantics::model::observation::DocumentRef { ..post_label };

    let invocation_label = frame_label("invocation");
    let mut invocation_value = tc465_invocation(&invocation_label, &pre, &post);
    mutate_invocation(&mut invocation_value);
    let invocation_bytes = invocation_value.to_string().into_bytes();
    let invocation = fsl_semantics::model::observation::DocumentRef { ..invocation_label };

    let mut snapshots = BTreeMap::new();
    snapshots.insert(pre.clone(), pre_bytes);
    snapshots.insert(post.clone(), post_bytes);
    let mut invocations = BTreeMap::new();
    invocations.insert(invocation.clone(), invocation_bytes);
    Tc465Documents {
        invocation,
        snapshots,
        invocations,
    }
}

/// [`run_tc465_invocation`] under the given observation limits.
fn run_tc465_invocation_limited(
    document: &[u8],
    mutate_pre: impl FnOnce(&mut serde_json::Value),
    mutate_post: impl FnOnce(&mut serde_json::Value),
    mutate_invocation: impl FnOnce(&mut serde_json::Value),
    limits: fsl_semantics::model::observation::ObservationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_tc465_invocation_under(
        document,
        mutate_pre,
        mutate_post,
        mutate_invocation,
        limits,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
}

/// [`run_tc465_invocation_limited`] under the model limits `model_limits`.
fn run_tc465_invocation_under(
    document: &[u8],
    mutate_pre: impl FnOnce(&mut serde_json::Value),
    mutate_post: impl FnOnce(&mut serde_json::Value),
    mutate_invocation: impl FnOnce(&mut serde_json::Value),
    limits: fsl_semantics::model::observation::ObservationLimits,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    let documents = tc465_invocation_documents(mutate_pre, mutate_post, mutate_invocation);
    run_tc465_with_clauses_under(
        Tc465ClauseInput {
            document,
            clauses: TC465_CLAUSES,
            clause_name: "VersionUnchanged",
            selection: fsl_semantics::model::observation::ClauseSelectionInput::Invocation {
                invocation: documents.invocation,
            },
            snapshots: documents.snapshots,
            invocations: documents.invocations,
        },
        limits,
        model_limits,
    )
}

/// The healthy-parent object population, observed `pre` or `post` (no
/// `anchor`, unlike [`tc465_healthy_parent`]'s `current` shape) -- rows
/// 35 to 38's own pre/post snapshot, since a `probe` invocation's pre and
/// post are checked as `pre`/`post` observations (check 3), never
/// `current`.
fn tc465_healthy_parent_observed(
    label: &fsl_semantics::model::observation::DocumentRef,
    observation: &str,
) -> serde_json::Value {
    let population = "ix://example/config-version/config_history";
    let config_version = "ix://example/config-version/ConfigVersion";
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": frame_identity_json(label),
        "observation": observation,
        "model": frame_model_header(),
        "populations": [{
            "population": population,
            "complete": true,
            "objects": [
                {"key": "root", "type": config_version,
                 "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}},
                {"key": "child", "type": config_version,
                 "fields": {"versionNumber": {"integer": "2"},
                            "parent": {"present": {"reference": {"population": population, "key": "root"}}}}},
            ],
        }],
    })
}

/// TC-465's own `probe` invocation (rows 35-38): `operation` `probe`,
/// `self` `{config_history, child}`, `parameters` naming `root` as
/// `target`, `result` `null`, healthy-parent as both pre and post.
fn tc465_probe_invocation(
    label: &fsl_semantics::model::observation::DocumentRef,
    pre_ref: &fsl_semantics::model::observation::DocumentRef,
    post_ref: &fsl_semantics::model::observation::DocumentRef,
) -> serde_json::Value {
    let population = "ix://example/config-version/config_history";
    json!({
        "format": "filament.state.invocation/v1",
        "identity": frame_identity_json(label),
        "model": frame_model_header(),
        "context": "ix://example/config-version/ConfigVersion",
        "operation": "probe",
        "self": {"population": population, "key": "child"},
        "pre": {
            "identity": frame_identity_json(pre_ref),
        },
        "post": {
            "identity": frame_identity_json(post_ref),
        },
        "parameters": {"target": {"reference": {"population": population, "key": "root"}}},
        "result": null,
        "created": [],
        "deleted": [],
    })
}

/// Runs `ReachesTarget` (precondition) over `document`'s `probe`
/// invocation, healthy-parent as both pre and post, `mutate_invocation`
/// applied before digesting -- TC-465 rows 35 to 38's own harness.
fn run_tc465_probe(
    document: &[u8],
    mutate_invocation: impl FnOnce(&mut serde_json::Value),
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_tc465_probe_with(document, "ReachesTarget", |_| {}, mutate_invocation)
}

/// [`run_tc465_probe`], with the pre snapshot's JSON mutated by
/// `mutate_pre` before it is digested.
fn run_tc465_probe_with(
    document: &[u8],
    clause: &str,
    mutate_pre: impl FnOnce(&mut serde_json::Value),
    mutate_invocation: impl FnOnce(&mut serde_json::Value),
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_tc465_probe_limited(
        document,
        clause,
        mutate_pre,
        mutate_invocation,
        fsl_semantics::model::observation::ObservationLimits::default(),
    )
}

/// [`run_tc465_probe_with`] under the given observation limits.
fn run_tc465_probe_limited(
    document: &[u8],
    clause: &str,
    mutate_pre: impl FnOnce(&mut serde_json::Value),
    mutate_invocation: impl FnOnce(&mut serde_json::Value),
    limits: fsl_semantics::model::observation::ObservationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    let pre_label = frame_label("pre-snap");
    let mut pre_value = tc465_healthy_parent_observed(&pre_label, "pre");
    mutate_pre(&mut pre_value);
    let pre_bytes = pre_value.to_string().into_bytes();
    let pre = fsl_semantics::model::observation::DocumentRef { ..pre_label };

    let post_label = frame_label("post-snap");
    let post_value = tc465_healthy_parent_observed(&post_label, "post");
    let post_bytes = post_value.to_string().into_bytes();
    let post = fsl_semantics::model::observation::DocumentRef { ..post_label };

    let invocation_label = frame_label("invocation");
    let mut invocation_value = tc465_probe_invocation(&invocation_label, &pre, &post);
    mutate_invocation(&mut invocation_value);
    let invocation_bytes = invocation_value.to_string().into_bytes();
    let invocation = fsl_semantics::model::observation::DocumentRef { ..invocation_label };

    let mut snapshots = BTreeMap::new();
    snapshots.insert(pre.clone(), pre_bytes);
    snapshots.insert(post.clone(), post_bytes);
    let mut invocations = BTreeMap::new();
    invocations.insert(invocation.clone(), invocation_bytes);
    run_tc465_with_limits(
        document,
        clause,
        fsl_semantics::model::observation::ClauseSelectionInput::Invocation { invocation },
        snapshots,
        invocations,
        limits,
    )
}

fn assert_tc465_refused(
    result: Result<
        fsl_semantics::model::observation::AdmittedObservations,
        fsl_semantics::model::observation::AdmissionFailure,
    >,
    expected_code: &str,
    expected_cause: &str,
) -> fsl_semantics::model::observation::AdmissionRecord {
    match result {
        Err(fsl_semantics::model::observation::AdmissionFailure::Refused(record)) => {
            assert_eq!(record.catalog.code(), expected_code);
            assert_eq!(record.catalog.cause(), expected_cause);
            *record
        }
        other => panic!("expected Err(Refused({expected_code}/{expected_cause})), got {other:?}"),
    }
}

fn assert_tc465_incomplete(
    result: Result<
        fsl_semantics::model::observation::AdmittedObservations,
        fsl_semantics::model::observation::AdmissionFailure,
    >,
    expected_code: &str,
    expected_cause: &str,
) -> fsl_semantics::model::observation::AdmissionRecord {
    match result {
        Err(fsl_semantics::model::observation::AdmissionFailure::Incomplete(record)) => {
            assert_eq!(record.catalog.code(), expected_code);
            assert_eq!(record.catalog.cause(), expected_cause);
            *record
        }
        other => {
            panic!("expected Err(Incomplete({expected_code}/{expected_cause})), got {other:?}")
        }
    }
}

/// Row 1 (check 1.1): the selected snapshot is missing from the provision.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row1_missing_document_is_incomplete() {
    let document = tc465_document();
    let label = frame_label("current-snap");
    let selected = fsl_semantics::model::observation::DocumentRef { ..label };
    let _ = tc465_healthy_parent(&selected); // unused; provision stays empty
    let result = run_tc465(
        &document,
        "ParentOrder",
        fsl_semantics::model::observation::ClauseSelectionInput::Current {
            snapshot: selected,
            anchor: fsl_semantics::model::observation::SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(
                    "ix://example/config-version/config_history".to_owned(),
                ),
                key: "child".to_owned(),
            }),
        },
        BTreeMap::new(),
        BTreeMap::new(),
    );
    assert_tc465_incomplete(
        result,
        "unavailable_observation",
        "missing-required-artifact",
    );
}

/// Row 2 (check 1.2): a snapshot of 1 MiB + 1 byte.
#[trace("TC-465", "FR-106-AC-3")]
#[trace("TC-720", "FR-255-AC-1")]
#[test]
fn tc465_row2_oversized_document_refuses_input_bytes_exceeded() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["padding"] = json!("x".repeat(1_048_576));
    });
    let record = assert_tc465_refused(result, "stage_limit_exceeded", "input-bytes-exceeded");
    assert_eq!(
        record.fields.get("setting").map(String::as_str),
        Some("observation.input_bytes")
    );
    assert_eq!(
        record.fields.get("bound").map(String::as_str),
        Some("1048576")
    );
}

/// FR-261 B4, FR-255: `objects_per_document` is charged as the reader walks
/// the document: the healthy-parent snapshot's two objects (`root`, `child`)
/// exceed a ceiling of 1 at the second, naming `observation.objects`, the
/// bound and the count reached; the builder raises it.
#[trace("TC-465", "FR-106-AC-3")]
#[trace("TC-720", "FR-255-AC-1")]
#[trace("TC-721", "FR-255-AC-4")]
#[test]
fn objects_per_document_limit_refuses_naming_observation_objects() {
    let document = tc465_document();
    let limits = fsl_semantics::model::observation::ObservationLimits::default()
        .with_objects_per_document(1);
    let result = run_tc465_current_with_limits(&document, |_| {}, limits);
    let record = assert_tc465_refused(result, "stage_limit_exceeded", "node-count-exceeded");
    assert_eq!(
        record.fields.get("setting").map(String::as_str),
        Some("observation.objects")
    );
    assert_eq!(record.fields.get("bound").map(String::as_str), Some("1"));
    assert_eq!(record.fields.get("actual").map(String::as_str), Some("2"));
    let raised = limits.with_objects_per_document(2);
    assert!(run_tc465_current_with_limits(&document, |_| {}, raised).is_ok());
}

/// FR-261 B4, FR-255, FR-106-AC-16: `values_per_document` counts every value
/// form of the document as the reader walks it: a ceiling of 0 refuses at the
/// first, `stage_limit_exceeded` naming `observation.values`.
#[trace("TC-465", "FR-106-AC-3")]
#[trace("TC-720", "FR-255-AC-1")]
#[test]
fn values_per_document_limit_refuses_naming_observation_values() {
    let document = tc465_document();
    let limits =
        fsl_semantics::model::observation::ObservationLimits::default().with_values_per_document(0);
    let result = run_tc465_current_with_limits(&document, |_| {}, limits);
    let record = assert_tc465_refused(result, "stage_limit_exceeded", "node-count-exceeded");
    assert_eq!(
        record.fields.get("setting").map(String::as_str),
        Some("observation.values")
    );
    assert_eq!(record.fields.get("bound").map(String::as_str), Some("0"));
    assert_eq!(
        record.fields.get("kind").map(String::as_str),
        Some("node-count-exceeded")
    );
    assert_eq!(record.fields.get("actual").map(String::as_str), Some("1"));
}

/// A `sequence` value form of `count` integers: `count + 1` value forms.
fn tc465_long_sequence(count: usize) -> serde_json::Value {
    json!({"sequence": vec![json!({"integer": "1"}); count]})
}

/// FR-106-AC-16: the invocation's `parameters` count against
/// `observation.values` too. At a bound of 20, a 30-element sequence at
/// `target` is refused at the 21st form, naming the setting, bound and count.
#[trace("FR-106-AC-16")]
#[test]
fn an_invocation_parameter_past_the_values_bound_refuses_stage_limit_exceeded() {
    let document = tc465_document();
    let limits = fsl_semantics::model::observation::ObservationLimits::default()
        .with_values_per_document(20);
    let result = run_tc465_probe_limited(
        &document,
        "ReachesTarget",
        |_| {},
        |value| value["parameters"]["target"] = tc465_long_sequence(30),
        limits,
    );
    let record = assert_tc465_refused(result, "stage_limit_exceeded", "node-count-exceeded");
    let field = |name: &str| record.fields.get(name).map(String::as_str);
    assert_eq!(field("setting"), Some("observation.values"));
    assert_eq!(field("kind"), Some("node-count-exceeded"));
    assert_eq!(field("bound"), Some("20"));
    assert_eq!(field("actual"), Some("21"));
}

/// FR-106-AC-16: the invocation's `result` counts against
/// `observation.values`: refused at the 21st form under a bound of 20.
#[trace("FR-106-AC-16")]
#[test]
fn an_invocation_result_past_the_values_bound_refuses_stage_limit_exceeded() {
    let document = tc465_document();
    let limits = fsl_semantics::model::observation::ObservationLimits::default()
        .with_values_per_document(20);
    let result = run_tc465_invocation_limited(
        &document,
        |_| {},
        |_| {},
        |value| value["result"] = tc465_long_sequence(30),
        limits,
    );
    let record = assert_tc465_refused(result, "stage_limit_exceeded", "node-count-exceeded");
    let field = |name: &str| record.fields.get(name).map(String::as_str);
    assert_eq!(field("setting"), Some("observation.values"));
    assert_eq!(field("bound"), Some("20"));
    assert_eq!(field("actual"), Some("21"));
}

/// `run_tc465_current_with_limits` over snapshot text built by `build`
/// (which may nest to any depth, as `serde_json::Value` cannot), provisioned
/// under the snapshot's own labels.
fn run_tc465_current_text(
    document: &[u8],
    build: impl FnOnce(&str) -> String,
    limits: fsl_semantics::model::observation::ObservationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    let label = frame_label("current-snap");
    let mut value = tc465_healthy_parent(&label);
    value["populations"][0]["objects"][1]["fields"]["parent"] = json!("DEEP");
    let bytes = build(&value.to_string()).into_bytes();
    let selected = fsl_semantics::model::observation::DocumentRef { ..label };
    let mut snapshots = BTreeMap::new();
    snapshots.insert(selected.clone(), bytes);
    run_tc465_with_limits(
        document,
        "ParentOrder",
        fsl_semantics::model::observation::ClauseSelectionInput::Current {
            snapshot: selected,
            anchor: fsl_semantics::model::observation::SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(
                    "ix://example/config-version/config_history".to_owned(),
                ),
                key: "child".to_owned(),
            }),
        },
        snapshots,
        BTreeMap::new(),
        limits,
    )
}

/// `"DEEP"` replaced by a `present` value nested `depth` levels.
fn nest_present(text: &str, depth: usize) -> String {
    let nested = format!(
        "{}{{\"absent\":{{}}}}{}",
        "{\"present\":".repeat(depth),
        "}".repeat(depth)
    );
    text.replacen("\"DEEP\"", &nested, 1)
}

/// FR-261-AC-2 (TC-733 step 2): on a 512 KiB stack (the harness admits on
/// one), admission over a snapshot holding a field value nested 100,000
/// deep, within `observation.input_bytes`, reads the document and proceeds to
/// FR-106's later checks -- here check 6's kind judgement of the field.
#[trace("TC-733", "FR-261-AC-2")]
#[test]
fn a_snapshot_nested_100_000_deep_is_read_on_content() {
    let document = tc465_document();
    let limits = fsl_semantics::model::observation::ObservationLimits::default()
        .with_document_bytes(4_000_000)
        .with_values_per_document(1_000_000);
    let own = run_tc465_current_text(&document, |text| nest_present(text, 100_000), limits);
    // Admission went on to the field's own content check, which refuses the
    // nested value against the declared type.
    assert_tc465_refused(own, "invalid_runtime_input", "wrong-value-kind");
}

/// FR-261-AC-3 (TC-733 step 3): on a 512 KiB stack (the harness admits on
/// one), a field value nested 100,000 levels deep is read, counted as
/// `observation.values` as it is walked and judged on its content. With the
/// limits raised the field's declared type refuses it as `wrong-value-kind`
/// at that field. With `observation.values` at 50,000, which the nested
/// value alone crosses, it refuses `stage_limit_exceeded` naming
/// `observation.values`, bound 50,000 and the count reached, 50,001.
#[trace("TC-733", "FR-261-AC-3")]
#[test]
fn a_value_nested_100_000_deep_is_counted_as_observation_values() {
    let document = tc465_document();
    let raised = fsl_semantics::model::observation::ObservationLimits::default()
        .with_document_bytes(4_000_000)
        .with_values_per_document(1_000_000);
    let counted =
        |limits| run_tc465_current_text(&document, |text| nest_present(text, 100_000), limits);
    // A bound of 50,000 is crossed by the nested value alone, at count 50,001.
    let refused = counted(raised.with_values_per_document(50_000));
    let record = assert_tc465_refused(refused, "stage_limit_exceeded", "node-count-exceeded");
    assert_eq!(
        record.fields.get("setting").map(String::as_str),
        Some("observation.values")
    );
    assert_eq!(
        record.fields.get("bound").map(String::as_str),
        Some("50000")
    );
    assert_eq!(
        record.fields.get("actual").map(String::as_str),
        Some("50001")
    );
    let judged = assert_tc465_refused(counted(raised), "invalid_runtime_input", "wrong-value-kind");
    assert_eq!(
        judged.fields.get("field").map(String::as_str),
        Some("parent")
    );
}

/// Row 5 (check 1.4): `format` `native-state-input/1`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row5_wrong_format_refuses_unsupported_wire() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["format"] = json!("native-state-input/1")
    });
    assert_tc465_refused(result, "unknown_wire", "unsupported-wire");
}

/// SR-750 FND-015 round 2: a document that parses as JSON but isn't an
/// object holds no `format` member at all -- check 1.4 (format) comes
/// before check 1.5 (member presence) in FR-106's own order, so this
/// refuses `unknown_wire`/`unsupported-wire`, never 1.5's
/// `invalid_runtime_input`/`missing-member`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn a_non_object_document_refuses_unsupported_wire_before_missing_member() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| *value = json!([1, 2, 3]));
    assert_tc465_refused(result, "unknown_wire", "unsupported-wire");
}

/// Row 6 (check 1.5): `populations` removed.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row6_missing_populations_refuses_missing_member() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value.as_object_mut().unwrap().remove("populations");
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "missing-member");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("populations")
    );
}

/// Row 7 (check 1.6): an extra top-level member `note`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row7_unknown_member_refuses_unknown_member() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| value["note"] = json!(true));
    let record = assert_tc465_refused(result, "invalid_runtime_input", "unknown-member");
    assert_eq!(record.fields.get("field").map(String::as_str), Some("note"));
}

/// Row 8 (check 1.7): blank `authority` in document and selection.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row8_blank_authority_refuses_blank_label() {
    let document = tc465_document();
    let label = frame_label("current-snap");
    let mut blank = tc465_healthy_parent(&label);
    blank["identity"]["authority"] = json!("");
    let bytes = blank.to_string().into_bytes();
    let selected = fsl_semantics::model::observation::DocumentRef {
        authority: String::new(),
        ..label
    };
    let mut snapshots = BTreeMap::new();
    snapshots.insert(selected.clone(), bytes);
    let result = run_tc465(
        &document,
        "ParentOrder",
        fsl_semantics::model::observation::ClauseSelectionInput::Current {
            snapshot: selected,
            anchor: fsl_semantics::model::observation::SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(
                    "ix://example/config-version/config_history".to_owned(),
                ),
                key: "child".to_owned(),
            }),
        },
        snapshots,
        BTreeMap::new(),
    );
    let record = assert_tc465_refused(result, "invalid_source_identity", "blank-label");
    assert_eq!(
        record.fields.get("label").map(String::as_str),
        Some("authority")
    );
}

/// Row 10 (check 2): `Current` selecting `VersionUnchanged` (a
/// postcondition).
#[trace("TC-465", "FR-106-AC-3", "FSpec-V1-EXPR-018")]
#[test]
fn tc465_row10_current_selecting_a_postcondition_refuses_wrong_observation() {
    let document = tc465_document();
    let label = frame_label("current-snap");
    let value = tc465_healthy_parent(&label);
    let bytes = value.to_string().into_bytes();
    let selected = label;
    let mut snapshots = BTreeMap::new();
    snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let result = run_tc465(
        &document,
        "VersionUnchanged",
        fsl_semantics::model::observation::ClauseSelectionInput::Current {
            snapshot: selected,
            anchor: fsl_semantics::model::observation::SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(
                    "ix://example/config-version/config_history".to_owned(),
                ),
                key: "child".to_owned(),
            }),
        },
        snapshots,
        BTreeMap::new(),
    );
    assert_tc465_refused(result, "wrong_snapshot", "wrong-observation");
}

/// Row 11 (check 3): the current snapshot's `observation` set to `pre`
/// (with `anchor` removed).
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row11_wrong_observation_role_refuses_wrong_observation() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["observation"] = json!("pre");
        value.as_object_mut().unwrap().remove("anchor");
    });
    assert_tc465_refused(result, "wrong_snapshot", "wrong-observation");
}

/// Row 12 (check 3): the selection's anchor `{handler, other}`.
#[trace("TC-465", "FR-106-AC-3", "FSpec-V1-EXPR-018")]
#[test]
fn tc465_row12_anchor_mismatch_refuses_wrong_anchor() {
    let document = tc465_document();
    let label = frame_label("current-snap");
    let value = tc465_healthy_parent(&label);
    let bytes = value.to_string().into_bytes();
    let selected = label;
    let mut snapshots = BTreeMap::new();
    snapshots.insert(selected.clone(), bytes);
    let result = run_tc465(
        &document,
        "ParentOrder",
        fsl_semantics::model::observation::ClauseSelectionInput::Current {
            snapshot: selected,
            anchor: fsl_semantics::model::observation::SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Handler,
                name: "other".to_owned(),
            },
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(
                    "ix://example/config-version/config_history".to_owned(),
                ),
                key: "child".to_owned(),
            }),
        },
        snapshots,
        BTreeMap::new(),
    );
    assert_tc465_refused(result, "wrong_snapshot", "wrong-anchor");
}

/// Row 13 (check 4): `model.identity` of another package.
#[trace("TC-465", "TC-136", "FR-106-AC-3", "FR-049-AC-11")]
#[test]
fn tc465_row13_wrong_model_identity_refuses_wrong_model_selection() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["model"]["identity"] = json!("test/other-model");
    });
    assert_tc465_refused(result, "invalid_model_binding", "wrong-model-selection");
}

/// SR-750 FND-004 round 2: `"model": "x"` (a string, not an object) refuses
/// `invalid_runtime_input`/`wrong-value-kind` at `model`, never
/// `AdmissionFailure::Fault` -- untrusted input, settled at admission.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn a_model_member_that_is_not_an_object_refuses_wrong_value_kind() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["model"] = json!("x");
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "wrong-value-kind");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("model")
    );
}

/// SR-750 FND-004 round 2: an object keyed `""` refuses
/// `invalid_runtime_input`/`invalid-value` at `key`, never
/// `AdmissionFailure::Fault`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn an_empty_object_key_refuses_invalid_value() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][0]["key"] = json!("");
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "invalid-value");
    assert_eq!(record.fields.get("field").map(String::as_str), Some("key"));
}

/// SR-750 FND-013 round 2: FR-106 line 107 spells the `absent` tag's
/// payload `{}`; a non-empty payload (`5`, not an object at all) is not
/// this shape and refuses `wrong-value-kind` at the field, rather than
/// being accepted the way any payload used to be.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn an_absent_tag_with_a_non_empty_payload_refuses_wrong_value_kind() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][0]["fields"]["parent"] = json!({"absent": 5});
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "wrong-value-kind");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("parent")
    );
}

/// Row 14 (check 5): invocation `operation` `other`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row14_wrong_operation_refuses_wrong_invocation() {
    let document = tc465_document();
    let result = run_tc465_invocation(
        &document,
        |_| {},
        |_| {},
        |value| value["operation"] = json!("other"),
    );
    assert_tc465_refused(result, "wrong_snapshot", "wrong-invocation");
}

/// Row 15 (check 6.1): population `ix://example/config-version/other`.
#[trace("TC-465", "TC-1308", "FR-106-AC-3", "FR-513-AC-14")]
#[test]
fn tc465_row15_unknown_population_refuses_wrong_role_mapping() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["population"] = json!("ix://example/config-version/other");
    });
    assert_tc465_refused(result, "invalid_runtime_input", "wrong-role-mapping");
}

/// Row 16 (check 6.3): a second object keyed `root`.
#[trace("TC-465", "TC-1308", "FR-106-AC-3", "FR-513-AC-14")]
#[test]
fn tc465_row16_duplicate_key_refuses_duplicate_object() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        let objects = value["populations"][0]["objects"]
            .as_array()
            .unwrap()
            .clone();
        let mut objects = objects;
        objects.push(objects[0].clone());
        value["populations"][0]["objects"] = json!(objects);
    });
    assert_tc465_refused(result, "duplicate_object", "duplicate-identity");
}

/// FR-106-AC-3: a repeated population key is a duplicate even when the two
/// valid objects have different member type identities.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn duplicate_key_across_two_valid_member_types_refuses_duplicate_object() {
    let document = tc465_document_with_tag_type_sharing_a_field_name();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"]
            .as_array_mut()
            .unwrap()
            .push(json!({
                "key": "root",
                "type": "ix://example/config-version/Tag",
                "fields": {"versionNumber": {"integer": "9"}},
            }));
    });
    let record = assert_tc465_refused(result, "duplicate_object", "duplicate-identity");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("root")
    );
}

/// FR-106-AC-70 (FR-513-AC-14, TC-1308 row 24): the occurrence identity of an
/// admitted observation is its document reference, the authority and identity
/// labels of FR-001 (FSpec FR-207's authority-qualified observation identity;
/// FSL FR-049's `ObservationIdentity`). One snapshot's content admitted under
/// two distinct references gives two observations that keep their own labels
/// and hold the same populations, completeness and object environment, with
/// the `self` object carrying the same universe, object type and object
/// identifier in both. This case is the `current` observation; the `pre` and
/// `post` observations are
/// `pre_and_post_snapshots_admitted_under_two_reference_pairs_keep_each_identity`.
///
/// Mutation used: in `admit_observations`, replaced `identity: read.identity`
/// with a constant `DocumentRef`; the identity assertions went red as
/// expected, reverted.
#[trace("TC-1308", "FR-513-AC-14", "FR-106-AC-70")]
#[test]
fn one_snapshot_admitted_under_two_references_keeps_each_identity_and_the_full_tuple() {
    let document = tc465_document();
    let first = run_tc465_current_as(&document, "occurrence-a", |_| {})
        .expect("the first occurrence admits");
    let second = run_tc465_current_as(&document, "occurrence-b", |_| {})
        .expect("the second occurrence admits");

    let (one, two) = (
        first.current.as_ref().expect("a current observation"),
        second.current.as_ref().expect("a current observation"),
    );
    assert_eq!(one.identity, frame_label("occurrence-a"));
    assert_eq!(two.identity, frame_label("occurrence-b"));
    assert_ne!(one.identity, two.identity);
    assert_eq!(one.identity.authority, two.identity.authority);

    assert_eq!(one.populations, two.populations);
    assert_eq!(
        one.populations.get(&PopulationKey::decode(
            "ix://example/config-version/config_history".to_owned(),
        )),
        Some(&true)
    );
    assert_same_environment(
        &one.environment,
        &two.environment,
        "the same content gives the same objects under either reference",
    );

    let (a, b) = (&first.self_object, &second.self_object);
    assert_eq!(a.object().as_str(), "child");
    assert_eq!(a.universe(), b.universe());
    assert_eq!(a.object_type(), b.object_type());
    assert_eq!(a.object(), b.object());
}

/// FR-106-AC-70 (FR-513-AC-14, TC-1308 row 24), `pre` and `post`: one
/// invocation's snapshot contents admitted under two pairs of document
/// references give two pairs of observations, each keeping its own labels,
/// with equal populations and environments and the same `self` tuple.
///
/// Mutation used: in `admit_observations`, replaced the `pre` and `post`
/// `identity` with constants; the identity assertions went red as expected,
/// reverted.
#[trace("TC-1308", "FR-513-AC-14", "FR-106-AC-70")]
#[test]
fn pre_and_post_snapshots_admitted_under_two_reference_pairs_keep_each_identity() {
    let pre_objects = [("root", 1, None)];
    let post_objects = [("root", 2, None)];
    let admit = |labels: (&str, &str)| {
        run_frame_clause_labeled(
            labels,
            frame_clause_input(
                "AttemptUpdatePost",
                &pre_objects,
                &post_objects,
                "root",
                &[],
                &[],
            ),
            |bytes| bytes,
            |bytes| bytes,
            |bytes| bytes,
            fsl_semantics::model::observation::ObservationLimits::default(),
        )
        .expect("the invocation admits")
    };
    let first = admit(("pre-a", "post-a"));
    let second = admit(("pre-b", "post-b"));

    let sides = |admitted: &fsl_semantics::model::observation::AdmittedObservations| {
        (
            admitted.pre.clone().expect("a pre observation"),
            admitted.post.clone().expect("a post observation"),
        )
    };
    let ((pre_one, post_one), (pre_two, post_two)) = (sides(&first), sides(&second));
    assert_eq!(pre_one.identity, frame_label("pre-a"));
    assert_eq!(post_one.identity, frame_label("post-a"));
    assert_eq!(pre_two.identity, frame_label("pre-b"));
    assert_eq!(post_two.identity, frame_label("post-b"));
    assert_ne!(pre_one.identity, post_one.identity);
    assert_ne!(pre_one.identity, pre_two.identity);
    assert_ne!(post_one.identity, post_two.identity);

    assert_eq!(pre_one.populations, pre_two.populations);
    assert_eq!(post_one.populations, post_two.populations);
    assert_same_environment(&pre_one.environment, &pre_two.environment, "pre");
    assert_same_environment(&post_one.environment, &post_two.environment, "post");
    assert!(
        !pre_one
            .environment
            .objects()
            .same(
                post_one.environment.objects(),
                &crate::kernel::bounds(),
                &crate::kernel::storage(),
            )
            .expect("the closures compare"),
        "pre and post hold different contents, so the equalities above are not vacuous"
    );
    assert_eq!(first.self_object.universe(), second.self_object.universe());
    assert_eq!(
        first.self_object.object_type(),
        second.self_object.object_type()
    );
    assert_eq!(first.self_object.object(), second.self_object.object());
    assert_eq!(first.self_object.object().as_str(), "root");
}

/// FR-513-AC-14 (TC-1308 row 24), a repeated object key refuses
/// `duplicate_object` regardless of the later object's field content. A
/// member whose type is not admitted by the population still refuses
/// `wrong-role-mapping` first (row 32, check 6.1 before duplicate check 6.3).
#[trace("TC-1308", "FR-513-AC-14", "FR-106-AC-3")]
#[test]
fn a_second_record_under_one_key_and_a_member_of_an_undeclared_type_each_refuse() {
    let document = tc465_document();
    let other = run_tc465_current(&document, |value| {
        let mut object = value["populations"][0]["objects"][0].clone();
        object["fields"]["versionNumber"] = json!({"integer": "9"});
        value["populations"][0]["objects"]
            .as_array_mut()
            .unwrap()
            .push(object);
    });
    let record = assert_tc465_refused(other, "duplicate_object", "duplicate-identity");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("root")
    );

    // Declare a record-valued field so the nested record reaches duplicate
    // comparison as a valid value. Build the two record spellings as text:
    // serde_json::Value canonicalizes member order before serialization.
    use crate::model_operations::{
        config_version_identity, version_number_identity, wire_construct, wire_field, wire_type,
        PACKAGE_IDENTITY,
    };
    use fsl_semantics::model::intake::meaning;

    let pair = format!("ix://{PACKAGE_IDENTITY}/Pair");
    let mut model: serde_json::Value = serde_json::from_slice(&document).unwrap();
    model["constructs"]
        .as_array_mut()
        .unwrap()
        .push(wire_construct(
            "record_value_type",
            meaning::RECORD_VALUE_TYPE,
            json!({}),
        ));
    let pair_type = wire_type(
        &pair,
        "record_value_type",
        json!({
            "fields": [
                wire_field(&format!("{pair}/first"), "first", &version_number_identity(), "required", 1),
                wire_field(&format!("{pair}/second"), "second", &version_number_identity(), "required", 1),
            ]
        }),
    );
    model["types"].as_array_mut().unwrap().push(pair_type);
    let config_version = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion");
    let config_type = model["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == config_version)
        .expect("ConfigVersion is declared");
    config_type["fields"]
        .as_array_mut()
        .unwrap()
        .push(wire_field(
            &config_version_identity("pair"),
            "pair",
            &pair,
            "optional",
            1,
        ));
    let document = serde_json::to_vec(&model).unwrap();

    let pair_value = json!({
        "present": {"record": {
            "type": pair,
            "fields": {"first": {"integer": "1"}, "second": {"integer": "2"}}
        }}
    });
    let root = json!({
        "fields": {
            "pair": pair_value.clone(),
            "parent": {"absent": {}},
            "versionNumber": {"integer": "1"}
        },
        "key": "root",
        "type": config_version
    });
    let root_text = root.to_string();
    let duplicate_text = root_text.replace(
        r#""first":{"integer":"1"},"second":{"integer":"2"}"#,
        r#""second":{"integer":"2"},"first":{"integer":"1"}"#,
    );
    assert_ne!(
        duplicate_text, root_text,
        "nested record fields are reordered"
    );
    let reordered_nested = run_tc465_current_text(
        &document,
        |text| {
            let text = text.replace(r#""parent":"#, r#""pair":{"absent":{}},"parent":"#);
            let text = text.replacen(
                r#""pair":{"absent":{}}"#,
                &format!(r#""pair":{}"#, pair_value),
                1,
            );
            assert!(
                text.contains(&root_text),
                "root object is present in snapshot"
            );
            text.replacen(&root_text, &format!("{root_text},{duplicate_text}"), 1)
        },
        fsl_semantics::model::observation::ObservationLimits::default(),
    );
    assert_tc465_refused(reordered_nested, "duplicate_object", "duplicate-identity");

    let foreign = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][0]["type"] = json!("ix://example/config-version/Absent");
    });
    let record = assert_tc465_refused(foreign, "invalid_runtime_input", "wrong-role-mapping");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("root")
    );
}

/// SR-750 FND-005 round 2 (two defects): an object of an undeclared member
/// type (`Note`, check 6.1) *and* a duplicate key (of the population's
/// existing `root`, check 6.3) -- 6.1 must be named, not 6.3.
#[trace("TC-465", "FR-106-AC-7")]
#[test]
fn wrong_role_mapping_beats_a_duplicate_key_at_the_same_object() {
    let document = tc465_document_with_note_type();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"]
            .as_array_mut()
            .unwrap()
            .push(json!({
                "key": "root", "type": "ix://example/config-version/Note",
                "fields": {},
            }));
    });
    assert_tc465_refused(result, "invalid_runtime_input", "wrong-role-mapping");
}

/// SR-750 FND-005 round 2 (two defects): an undeclared field (`label`,
/// check 6.4) *and* a wrong-kind value on a declared field
/// (`versionNumber`, check 6.5) on the same object -- 6.4 must be named,
/// not 6.5.
#[trace("TC-465", "FR-106-AC-7")]
#[test]
fn unknown_member_beats_a_wrong_value_kind_at_the_same_object() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][0]["fields"]["label"] = json!({"boolean": true});
        value["populations"][0]["objects"][0]["fields"]["versionNumber"] = json!({"boolean": true});
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "unknown-member");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("label")
    );
}

/// SR-750 FND-017: check 6.4 lists a missing declared field before an
/// undeclared one, so an object with both defects (no `versionNumber`, an
/// extra `label`) refuses `missing-member` naming `versionNumber`.
#[trace("TC-465", "FR-106-AC-7")]
#[test]
fn a_missing_field_beats_an_unknown_field_at_the_same_object() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        let fields = value["populations"][0]["objects"][0]["fields"]
            .as_object_mut()
            .unwrap();
        fields.insert("label".to_owned(), json!({"boolean": true}));
        fields.remove("versionNumber");
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "missing-member");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("versionNumber")
    );
}

/// Row 18 (check 6.5): `versionNumber` `{"boolean": true}`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row18_wrong_value_kind_refuses_wrong_value_kind() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][0]["fields"]["versionNumber"] = json!({"boolean": true});
    });
    assert_tc465_refused(result, "invalid_runtime_input", "wrong-value-kind");
}

/// Row 19 (check 6.5): `root.versionNumber` `"01"` (not FR-038 spelling).
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row19_malspelled_integer_refuses_invalid_value() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][0]["fields"]["versionNumber"] = json!({"integer": "01"});
    });
    assert_tc465_refused(result, "invalid_runtime_input", "invalid-value");
}

/// Row 20 (check 6.5), part 1: `root.versionNumber` `"-1"`, below
/// `VersionNumber`'s bound `Int[0, 1000]`, refuses `invalid-value` naming
/// `root` and `versionNumber`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row20_root_version_number_below_bound_refuses_invalid_value() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][0]["fields"]["versionNumber"] = json!({"integer": "-1"});
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "invalid-value");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("root")
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("versionNumber")
    );
}

/// Row 20 (check 6.5), part 2: `child.versionNumber` `"1001"`, above
/// `VersionNumber`'s bound `Int[0, 1000]`, refuses `invalid-value` naming
/// `child` and `versionNumber`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row20_child_version_number_above_bound_refuses_invalid_value() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][1]["fields"]["versionNumber"] =
            json!({"integer": "1001"});
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "invalid-value");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("child")
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("versionNumber")
    );
}

/// Row 30 (check 6.5 walk order): both `root.versionNumber` `"-1"` and
/// `child.versionNumber` `"1001"` out of `VersionNumber`'s bound
/// `Int[0, 1000]` at once -- check 6.5 walks objects in declared order, so
/// only `root`'s violation is reported.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row30_both_out_of_bound_refuses_at_root_first() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][0]["fields"]["versionNumber"] = json!({"integer": "-1"});
        value["populations"][0]["objects"][1]["fields"]["versionNumber"] =
            json!({"integer": "1001"});
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "invalid-value");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("root")
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("versionNumber")
    );
}

/// Row 21 (check 9): `self` `{config_history, ghost}`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row21_unresolved_self_refuses_wrong_role_mapping() {
    let document = tc465_document();
    let label = frame_label("current-snap");
    let value = tc465_healthy_parent(&label);
    let bytes = value.to_string().into_bytes();
    let selected = label;
    let mut snapshots = BTreeMap::new();
    snapshots.insert(selected.clone(), bytes);
    let result = run_tc465(
        &document,
        "ParentOrder",
        fsl_semantics::model::observation::ClauseSelectionInput::Current {
            snapshot: selected,
            anchor: fsl_semantics::model::observation::SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(
                    "ix://example/config-version/config_history".to_owned(),
                ),
                key: "ghost".to_owned(),
            }),
        },
        snapshots,
        BTreeMap::new(),
    );
    assert_tc465_refused(result, "invalid_runtime_input", "wrong-role-mapping");
}

/// Row 22 (check 10): invocation `result` `null` for `attemptUpdate`
/// (which declares a `Boolean` result).
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row22_null_result_for_an_operation_with_a_result_refuses_missing_member() {
    let document = tc465_document();
    let result = run_tc465_invocation(
        &document,
        |_| {},
        |_| {},
        |value| value["result"] = json!(null),
    );
    assert_tc465_refused(result, "invalid_runtime_input", "missing-member");
}

/// Row 23 (check 7; SR-750 FND-001): `complete: false`, `child.parent`
/// naming `missing` -- `Incomplete`, no dangling record.
#[trace("TC-465", "TC-1308", "FR-106-AC-4")]
#[test]
fn tc465_row23_incomplete_population_with_a_dangling_target_is_incomplete_not_refused() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["complete"] = json!(false);
        value["populations"][0]["objects"][1]["fields"]["parent"] = json!({"present": {"reference": {"population": "ix://example/config-version/config_history", "key": "missing"}}});
    });
    assert_tc465_incomplete(result, "incomplete_population", "incomplete-scope");
}

/// Row 24 (check 8; SR-750 FND-001): row 23 with `complete: true` --
/// `dangling_reference`, naming `missing` and `config_history`.
#[trace("TC-465", "TC-1308", "FR-106-AC-4")]
#[test]
fn tc465_row24_dangling_target_in_a_complete_population_refuses_dangling_reference() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][1]["fields"]["parent"] = json!({"present": {"reference": {"population": "ix://example/config-version/config_history", "key": "missing"}}});
    });
    let record = assert_tc465_refused(
        result,
        "dangling_reference",
        "absent-target-in-complete-population",
    );
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("missing")
    );
    assert_eq!(
        record.fields.get("population").map(String::as_str),
        Some("ix://example/config-version/config_history")
    );
}

/// Row 25 (check 7): healthy-parent plus a second population `archive`
/// over `ConfigVersion`, `complete: false`, that no reference names --
/// admits (SR-751 FND-007 round 2: `archive` is `tc465_document_with_
/// archive_population`'s own genuine, declared population, not a bare
/// name pushed onto a package that never declares it; that undeclared
/// name previously made this row wrongly assert a `wrong-role-mapping`
/// refusal, when TC-465 states this row admits).
#[trace("TC-465", "FR-106-AC-4")]
#[test]
fn tc465_row25_an_incomplete_population_no_reference_names_still_admits() {
    let document = tc465_document_with_archive_population();
    let archive = "ix://example/config-version/archive";
    let result = run_tc465_current(&document, |value| {
        value["populations"].as_array_mut().unwrap().push(json!({
            "population": archive,
            "complete": false,
            "objects": [],
        }));
    });
    result.expect("an incomplete population no reference names still admits");
}

/// The healthy-parent current snapshot with `child.parent` naming `{archive,
/// k}`, `k` a `Sub` object of the complete `archive`.
fn tc465_current_with_parent_in_archive(
    document: &[u8],
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_tc465_current(document, |value| {
        value["populations"][0]["objects"][1]["fields"]["parent"] = json!({"present": {
            "reference": {"population": "ix://example/config-version/archive", "key": "k"}
        }});
        value["populations"]
            .as_array_mut()
            .unwrap()
            .push(archive_with_sub_object());
    })
}

/// SR-750 FND-016: a reference resolves against the population the wire
/// names, not only the field's declared type. `child.parent` names
/// `{archive, k}`; `archive` is complete and holds `k` of type `Sub`, and
/// `config_history` holds no `k`. `k` exists, so check 8 does not apply,
/// and `Sub` specializes `ConfigVersion`, so the `Reference<ConfigVersion>`
/// field admits it by conformance (FSpec FR-151, check 6.5): the admitted
/// `child.parent` is `k`, keeping its own type `Sub`.
#[trace("TC-464", "FR-106-AC-1")]
#[test]
fn a_field_reference_to_an_admitted_subtype_object_admits() {
    let document = tc465_document_with_archive_population();
    let observations = tc465_current_with_parent_in_archive(&document)
        .expect("a Sub object admits into a Reference<ConfigVersion> field");
    let graph = admit_and_assemble_with_body(&document, TC465_CLAUSES)
        .expect("the package assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the package checks");
    let types = graph.scope().types();
    let current = observations.current.expect("one current observation");
    let child = &observations.self_object;
    let parent = types
        .attribute(child.object_type().clone(), "parent")
        .expect("ConfigVersion declares parent");
    let field = filament_semantic_value::declaration::FieldRef::new(parent.owner(), "parent");
    let Some(filament_exact::FieldValue::Present(filament_exact::Value::Reference(target))) =
        current
            .environment
            .objects()
            .attribute(types, child, &field)
    else {
        panic!("child.parent is a present reference");
    };
    assert_eq!(target.object().as_str(), "k");
    assert_eq!(
        current
            .environment
            .objects()
            .find(target.universe().clone(), "k"),
        Some(target),
        "child.parent is archive's k, typed by k's own type"
    );
    assert_ne!(
        target.object_type(),
        child.object_type(),
        "k keeps Sub, not the declared ConfigVersion"
    );
}

/// Check 6.5's refusal half for an object field: `child.parent` names `o`,
/// an admitted object of `Other`, a type with no declared-supertype chain to
/// `ConfigVersion`. Admission refuses `invalid_runtime_input`/
/// `wrong-value-kind` at `child`'s `parent`, never an internal fault.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn a_field_reference_to_an_unrelated_type_object_refuses_wrong_value_kind() {
    let document = with_unrelated_population(tc465_document());
    let others = "ix://example/config-version/others";
    let result = run_tc465_current(&document, move |value| {
        value["populations"][0]["objects"][1]["fields"]["parent"] =
            json!({"present": {"reference": {"population": others, "key": "o"}}});
        value["populations"].as_array_mut().unwrap().push(json!({
            "population": others,
            "complete": true,
            "objects": [{"key": "o", "type": "ix://example/config-version/Other", "fields": {}}],
        }));
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "wrong-value-kind");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("child")
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("parent")
    );
}

/// SR-750 FND-019: only a population the snapshot lists as incomplete
/// tolerates a dangling reference. `child.parent` names `{bogus, missing}`,
/// a population the snapshot does not list, so the reference is not
/// tolerated and refuses `dangling_reference`.
#[trace("TC-465", "FR-106-AC-4")]
#[test]
fn a_reference_into_an_unlisted_population_refuses_dangling_reference() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][1]["fields"]["parent"] =
            json!({"present": {"reference": {"population": "bogus", "key": "missing"}}});
    });
    let record = assert_tc465_refused(
        result,
        "dangling_reference",
        "absent-target-in-complete-population",
    );
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("missing")
    );
}

/// FR-106 check 7's own last sentence ("admission SHALL skip the dangling
/// check over an incomplete population",
/// `FR-106-admit-snapshots-and-invocations.md:216`), SR-750 FND-001 round 2:
/// `archive` (a genuine second, declared population, `tc465_document_with_
/// archive_population`) is `complete: false` and holds `a1`, whose `parent`
/// names a key (`missing`) absent from `archive` itself -- nothing else
/// requires `archive`, so this must admit, not refuse `dangling_reference`.
/// `finish_populations` passes exactly this reference to
/// `ObjectClosure::new` as a tolerated dangling target.
#[trace("TC-465", "FR-106-AC-4")]
#[test]
fn a_dangling_reference_into_an_incomplete_population_still_admits() {
    let document = tc465_document_with_archive_population();
    let archive = "ix://example/config-version/archive";
    let sub = "ix://example/config-version/Sub";
    let result = run_tc465_current(&document, move |value| {
        value["populations"].as_array_mut().unwrap().push(json!({
            "population": archive,
            "complete": false,
            "objects": [{
                "key": "a1", "type": sub,
                "fields": {
                    "versionNumber": {"integer": "1"},
                    "parent": {"present": {"reference": {"population": archive, "key": "missing"}}},
                },
            }],
        }));
    });
    result.expect("a dangling reference into an incomplete population admits");
}

/// Row 26 (check 11.3): with `attemptUpdate` modifying `[versionNumber]`
/// only, post sets `child.parent` absent -- refuses naming `child` and
/// `parent`.
#[trace("TC-465", "FR-106-AC-5", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-1")]
#[test]
fn tc465_row26_forbidden_parent_change_refuses_unauthorized_change() {
    let document = tc465_document_with(attempt_update_modifies_version_number());
    let result = run_tc465_invocation(
        &document,
        |value| {
            value["populations"][0]["objects"][0]["fields"]["parent"] = json!({"present": {"reference": {"population": "ix://example/config-version/config_history", "key": "child"}}});
        },
        |value| {
            value["populations"][0]["objects"][0]["fields"]["versionNumber"] =
                json!({"integer": "2"});
        },
        |_| {},
    );
    let record = assert_tc465_refused(result, "frame_violation", "unauthorized-change");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("child")
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("parent")
    );
}

/// Row 27 (check 11.3): `attemptUpdate` modifying `[parent]` only, over
/// the changed-version invocation (post `child.versionNumber` 3) --
/// refuses naming `child` and `versionNumber`.
#[trace("TC-465", "FR-106-AC-5", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-1")]
#[test]
fn tc465_row27_change_outside_a_narrower_modifies_refuses_unauthorized_change() {
    let document = tc465_document_with_frame_modifies_parent_only();
    let result = run_tc465_invocation(&document, |_| {}, |_| {}, |_| {});
    let record = assert_tc465_refused(result, "frame_violation", "unauthorized-change");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("child")
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("versionNumber")
    );
}

/// Row 28 (check 11.4): invocation `created: [{config_history, child}]`
/// with nothing actually created.
#[trace("TC-465", "FR-106-AC-5", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-2")]
#[test]
fn tc465_row28_undeclared_creation_refuses_delta_disagreement() {
    let document = tc465_document();
    let result = run_tc465_invocation(
        &document,
        |_| {},
        |_| {},
        |value| {
            value["created"] = json!([{"population": "ix://example/config-version/config_history", "key": "child"}]);
        },
    );
    assert_tc465_refused(result, "population_delta_mismatch", "delta-disagreement");
}

/// Row 31 (check 11.2 over 11.3): post deletes `root` and sets
/// `child.parent` absent -- the deletion (11.2) is named, not the field
/// change (11.3).
#[trace("TC-465", "FR-106-AC-7")]
#[test]
fn tc465_row31_an_unauthorized_deletion_beats_a_field_change_in_the_same_population() {
    // `attemptUpdate` modifies `[versionNumber]` only, so `child.parent`
    // changing below is a real 11.3 candidate; `deletes` stays empty, so
    // `root`'s deletion is a real 11.2 candidate in the same population.
    let document = tc465_document_with(attempt_update_modifies_version_number());
    let result = run_tc465_invocation(
        &document,
        |value| {
            // Pre gains `root` (absent from the default changed-version
            // pre snapshot): its deletion from post below is only a real
            // deletion, over a real pre-existing object, if pre actually
            // holds it.
            value["populations"][0]["objects"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "key": "root", "type": "ix://example/config-version/ConfigVersion",
                    "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}},
                }));
        },
        |value| {
            // `root` stays deleted (post already omits it); `child.parent`
            // also changes outside `modifies` in the same population, to
            // a target that still exists in post (`child` itself, so this
            // stays a frame check, never a dangling-reference one) --
            // 11.2 (the deletion) must be named, not 11.3.
            value["populations"][0]["objects"][0]["fields"]["parent"] = json!({"present": {
                "reference": {"population": "ix://example/config-version/config_history", "key": "child"}
            }});
        },
        |_| {},
    );
    let record = assert_tc465_refused(result, "frame_violation", "unauthorized-change");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("root")
    );
}

/// Row 32 (check 6.1): a package variant that adds object type `Note`, a
/// member type of no population, and an object `n1` of type `Note` in
/// `config_history`.
#[trace("TC-465", "TC-1308", "FR-106-AC-3", "FR-513-AC-14")]
#[test]
fn tc465_row32_an_object_of_an_undeclared_member_type_refuses_wrong_role_mapping() {
    let document = tc465_document_with_note_type();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"]
            .as_array_mut()
            .unwrap()
            .push(json!({
                "key": "n1",
                "type": "ix://example/config-version/Note",
                "fields": {},
            }));
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "wrong-role-mapping");
    assert_eq!(record.fields.get("object").map(String::as_str), Some("n1"));
}

/// FR-106 check 6.1 and the model views admission re-derives bound their
/// conformance walks by the caller's `ancestor_steps`, with no fixed ceiling
/// of their own. An object whose type sits 70 edges below its population's
/// member type is admitted under the default `model.ancestor_steps` (a fixed
/// 64 refused it as `wrong-role-mapping`), and under `ancestor_steps` 60 the
/// same document stops with `resource_exhausted`/`insufficient-next-charge`
/// (the walk is a one-edge charge past the limit, FSpec FR-150-AC-11) naming
/// `model.ancestor_steps` and its limit, never `wrong-role-mapping`: a
/// `ModelNormalizationLimitsV1` ceiling is a caller budget wherever it is
/// read (ADR-014 section 1), so admission re-emits the compile path's code.
#[trace("TC-465", "FR-106-AC-3")]
#[trace("TC-720", "FR-255-AC-1")]
#[test]
fn a_deep_hierarchy_is_judged_by_the_callers_ancestor_steps_not_a_fixed_ceiling() {
    const DEPTH: usize = 70;
    let type_name = |level: usize| format!("ix://example/config-version/Deep{level}");
    let document = tc465_deep_hierarchy_document(DEPTH);
    let run = |model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits| {
        let label = frame_label("current-snap");
        let mut value = tc465_healthy_parent(&label);
        value["populations"][0]["objects"][1]["type"] = json!(type_name(DEPTH));
        let bytes = value.to_string().into_bytes();
        let selected = fsl_semantics::model::observation::DocumentRef { ..label };
        let mut snapshots = BTreeMap::new();
        snapshots.insert(selected.clone(), bytes);
        run_tc465_with_clauses_under(
            Tc465ClauseInput {
                document: &document,
                clauses: TC465_CLAUSES,
                clause_name: "ParentOrder",
                selection: fsl_semantics::model::observation::ClauseSelectionInput::Current {
                    snapshot: selected,
                    anchor: fsl_semantics::model::observation::SelectedAnchor {
                        kind: fsl_semantics::model::observation::AnchorKind::Handler,
                        name: "validate".to_owned(),
                    },
                    self_object: Some(fsl_semantics::model::observation::SelectedObject {
                        population: PopulationKey::decode(
                            "ix://example/config-version/config_history".to_owned(),
                        ),
                        key: "child".to_owned(),
                    }),
                },
                snapshots,
                invocations: BTreeMap::new(),
            },
            fsl_semantics::model::observation::ObservationLimits::default(),
            model_limits,
        )
    };
    run(fsl_semantics::model::accounting::ModelNormalizationLimits::default())
        .expect("a 70-edge hierarchy is admitted under the default ancestor_steps");
    let tight = fsl_semantics::model::accounting::ModelNormalizationLimits {
        ancestor_steps: 60,
        ..fsl_semantics::model::accounting::ModelNormalizationLimits::default()
    };
    let record = assert_tc465_refused(run(tight), "resource_exhausted", "insufficient-next-charge");
    let field = |name: &str| record.fields.get(name).map(String::as_str);
    assert_eq!(field("setting"), Some("model.ancestor_steps"));
    assert_eq!(field("limit"), Some("60"));
    assert_eq!(field("actual"), Some("61"));
    assert_eq!(field("stage"), Some("model-normalization"));
    assert_eq!(
        field("accounting_contract"),
        Some("ModelNormalizationLimitsV1")
    );
    assert_eq!(field("limit_kind"), Some("ancestor_steps"));
    assert_eq!(field("consumed"), Some("60"));
    assert_eq!(field("next_charge"), Some("1"));
    assert_eq!(field("charge_point"), Some("model.ancestor-edge"));
    assert!(!record.fields.contains_key("kind"));
    assert!(!record.fields.contains_key("bound"));
    // A tight work budget is a denied charge: `insufficient-next-charge`.
    let starved = fsl_semantics::model::accounting::ModelNormalizationLimits {
        work_units: 1,
        ..fsl_semantics::model::accounting::ModelNormalizationLimits::default()
    };
    let record = assert_tc465_refused(
        run(starved),
        "resource_exhausted",
        "insufficient-next-charge",
    );
    assert_eq!(
        record.fields.get("setting").map(String::as_str),
        Some("model.work_units")
    );
    assert_eq!(record.fields.get("limit").map(String::as_str), Some("1"));
    let field = |name: &str| record.fields.get(name).map(String::as_str);
    assert_eq!(field("stage"), Some("model-normalization"));
    assert_eq!(
        field("accounting_contract"),
        Some("ModelNormalizationLimitsV1")
    );
    assert_eq!(field("consumed"), Some("1"));
    assert!(field("next_charge").is_some_and(|charge| charge != "0"));
    assert!(field("charge_point").is_some_and(|point| point.starts_with("normalize.")));
}

/// Row 39 (check 11.1 over 11.2): `Sub` specializes `ConfigVersion` and is
/// a member type of `config_history`; post changes `child`'s type to `Sub`,
/// sets `child.parent` absent (already true of the default post) and
/// deletes `root` (added to pre, already absent from the default post) --
/// the retype (11.1) must be named, not `root`'s deletion (11.2)
/// (`resolve_self`, `document.rs`, now resolves by conformance per
/// QSL-277's membership ruling, so both pre's `child`/`ConfigVersion` and
/// post's `child`/`Sub` resolve at check 9, reaching check 11's own
/// exact-type retype refusal, `frame.rs`'s module doc, 11.1).
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row39_a_retype_beats_an_unauthorized_deletion() {
    let document = tc465_document_with_sub_subtype();
    let result = run_tc465_invocation(
        &document,
        |value| {
            // Pre gains `root`, so its absence from post below is a real
            // deletion, over a real pre-existing object.
            value["populations"][0]["objects"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "key": "root", "type": "ix://example/config-version/ConfigVersion",
                    "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}},
                }));
        },
        |value| {
            // `child` retypes to `Sub`; `root` stays deleted (the default
            // post snapshot already omits it).
            value["populations"][0]["objects"][0]["type"] =
                json!("ix://example/config-version/Sub");
        },
        |_| {},
    );
    let record = assert_tc465_refused(result, "frame_violation", "unauthorized-change");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("child"),
        "the retype (11.1) is named, not root's deletion (11.2)"
    );
}

/// Row 40 (check 11, population order): pre and post list `archive` before
/// `config_history`; post sets `a1.parent` (in `archive`) to a present
/// reference (`config_history`'s `child`; see the substitution note below)
/// and `child.parent` (in `config_history`) absent -- `archive` is checked
/// to completion (11.1 to 11.4) before `config_history` even starts, so
/// `a1`'s unauthorized `parent` change refuses first (`attemptUpdate` here
/// modifies `versionNumber` only, so neither population's `parent` change
/// is ever authorized).
#[trace("TC-465", "FR-106-AC-5")]
#[test]
fn tc465_row40_population_order_checks_archive_before_config_history() {
    let document = tc465_document_with_archive_population_and_narrow_frame();
    let archive = "ix://example/config-version/archive";
    let sub = "ix://example/config-version/Sub";
    let a1_absent = json!({
        "population": archive,
        "complete": true,
        "objects": [{
            "key": "a1", "type": sub,
            "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}},
        }],
    });
    // `a1.parent` targets `config_history`'s `child` (exact type
    // `ConfigVersion`), not `a1` itself: a `Reference<ConfigVersion>`
    // field's target is admitted under the field's own declared type, by
    // design (`document.rs`'s `admit_scalar`, the `Reference` arm --
    // "matching `crate::model::normalize` exactly", not the referenced
    // object's own possibly-subtyped admitted type), so a self-reference
    // from a `Sub`-typed `a1` would never resolve regardless of frame
    // authorization -- this substitutes a real, resolvable cross-population
    // target while still exercising the same unauthorized field change on
    // `a1` in `archive`.
    let a1_present = json!({
        "population": archive,
        "complete": true,
        "objects": [{
            "key": "a1", "type": sub,
            "fields": {
                "versionNumber": {"integer": "1"},
                "parent": {"present": {"reference": {
                    "population": "ix://example/config-version/config_history", "key": "child"
                }}},
            },
        }],
    });
    let result = run_tc465_invocation(
        &document,
        move |value| {
            // `archive` is listed before `config_history`.
            let config_history_entry = value["populations"][0].clone();
            value["populations"] = json!([a1_absent, config_history_entry]);
        },
        move |value| {
            let config_history_entry = value["populations"][0].clone();
            value["populations"] = json!([a1_present, config_history_entry]);
        },
        |_| {},
    );
    let record = assert_tc465_refused(result, "frame_violation", "unauthorized-change");
    assert_eq!(
        record.fields.get("population").map(String::as_str),
        Some(archive)
    );
    assert_eq!(record.fields.get("object").map(String::as_str), Some("a1"));
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("parent")
    );
}

/// Row 41 (check 11, one-sided population): post adds population `archive`
/// (absent from pre), holding object `a1` (`parent` absent), with
/// `created` unchanged (empty) -- `archive`'s pre side admits as empty
/// (SR-750's own population-order rule, `frame.rs`'s `enforce`: "any
/// population only in the post snapshot" is appended to `order` after
/// every pre population), so `a1` is a post-only object no `creates`
/// grant or declared `created` entry authorizes.
#[trace("TC-465", "FR-106-AC-5")]
#[test]
fn tc465_row41_a_population_only_in_post_admits_its_pre_side_as_empty() {
    let document = tc465_document_with_archive_population();
    let archive = "ix://example/config-version/archive";
    let sub = "ix://example/config-version/Sub";
    let result = run_tc465_invocation(
        &document,
        |_| {},
        move |value| {
            value["populations"].as_array_mut().unwrap().push(json!({
                "population": archive,
                "complete": true,
                "objects": [{
                    "key": "a1", "type": sub,
                    "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}},
                }],
            }));
        },
        |_| {},
    );
    let record = assert_tc465_refused(result, "frame_violation", "unauthorized-change");
    assert_eq!(
        record.fields.get("population").map(String::as_str),
        Some(archive)
    );
    assert_eq!(record.fields.get("object").map(String::as_str), Some("a1"));
}

/// Row 17: a package variant whose `ConfigVersion` has field `tags` typed a
/// set of `ConfigVersion` (a set of references, a value with a wire form)
/// reads its value; a snapshot with no `tags` is a missing member naming it.
/// The population-element refusal of check 6.2 is unit-tested in
/// `document.rs`: no model document declares a population-typed field.
#[test]
fn tc465_row17_set_typed_field_missing_from_the_snapshot_refuses_missing_member() {
    let document = tc465_document_with_set_field();
    let result = run_tc465_current(&document, |_| {});
    let record = assert_tc465_refused(result, "invalid_runtime_input", "missing-member");
    assert_eq!(record.fields.get("field").map(String::as_str), Some("tags"));
}

/// A reference to `key` of the `config_history` population.
fn collection_reference(key: &str) -> serde_json::Value {
    json!({"reference": {
        "population": "ix://example/config-version/config_history", "key": key,
    }})
}

/// The healthy parent snapshot with the `tags` value of the package variant
/// whose `ConfigVersion` has `tags: Set<Reference<ConfigVersion>>[0, 5]`
/// given to `root` and to `child`.
fn collection_with_tags(
    root: serde_json::Value,
    child: serde_json::Value,
) -> impl FnOnce(&mut serde_json::Value) {
    move |value| {
        let objects = value["populations"][0]["objects"]
            .as_array_mut()
            .expect("objects");
        objects[0]["fields"]["tags"] = root;
        objects[1]["fields"]["tags"] = child;
    }
}

/// FR-106 set, bag and ordered-set values: a set field of references admits in either array order as
/// one value, over the TC-465 package variant whose `ConfigVersion` has the
/// field `tags`.
#[test]
fn collection_a_set_field_admits_in_either_array_order_as_one_value() {
    let document = tc465_document_with_set_field();
    let both = |order: [&str; 2]| {
        let tags = json!({"set": [collection_reference(order[0]), collection_reference(order[1])]});
        run_tc465_current(&document, collection_with_tags(json!({"set": []}), tags))
            .expect("a set of references admits")
    };
    let forward = both(["root", "child"]);
    let backward = both(["child", "root"]);
    assert_same_environment(
        &forward.current.expect("current").environment,
        &backward.current.expect("current").environment,
        "either array order",
    );
}

/// FR-106 set, bag and ordered-set values: a duplicate in a set field refuses at the later element
/// naming the earlier one, an over-bound set refuses before its elements, and
/// a form of another kind is `wrong-value-kind`, each naming the object and
/// the field.
#[test]
fn collection_a_set_field_refuses_duplicates_bounds_and_other_kinds() {
    let document = tc465_document_with_set_field();
    let refuse = |tags: serde_json::Value, code: &str, cause: &str| {
        let result = run_tc465_current(&document, collection_with_tags(json!({"set": []}), tags));
        let record = assert_tc465_refused(result, code, cause);
        assert_eq!(
            record.fields.get("object").map(String::as_str),
            Some("child")
        );
        assert_eq!(record.fields.get("field").map(String::as_str), Some("tags"));
        record
    };
    let record = refuse(
        json!({"set": [collection_reference("root"), collection_reference("root")]}),
        "invalid_runtime_input",
        "duplicate-member",
    );
    use fsl_semantics::model::observation::PathStep;
    assert_eq!(
        record.path,
        vec![
            PathStep::Field("populations".to_owned()),
            PathStep::Index(0),
            PathStep::Field("objects".to_owned()),
            PathStep::Index(1),
            PathStep::Field("fields".to_owned()),
            PathStep::Field("tags".to_owned()),
            PathStep::Index(1),
        ]
    );
    assert_eq!(
        record.fields.get("earlier-index").map(String::as_str),
        Some("0")
    );
    let six: Vec<serde_json::Value> = ["a", "b", "c", "d", "e", "f"]
        .iter()
        .map(|key| collection_reference(key))
        .collect();
    let record = refuse(
        json!({"set": six}),
        "cardinality_out_of_bound",
        "above-maximum",
    );
    assert_eq!(record.fields.get("count").map(String::as_str), Some("6"));
    refuse(
        json!({"bag": [collection_reference("root")]}),
        "invalid_runtime_input",
        "wrong-value-kind",
    );
    refuse(
        json!({"sequence": [collection_reference("root")]}),
        "invalid_runtime_input",
        "wrong-value-kind",
    );
}

/// FR-106 set, bag and ordered-set values: a reference inside a set field is checked for closure.
#[test]
fn collection_a_dangling_reference_inside_a_set_refuses_dangling_reference() {
    let document = tc465_document_with_set_field();
    let result = run_tc465_current(
        &document,
        collection_with_tags(
            json!({"set": []}),
            json!({"set": [collection_reference("ghost")]}),
        ),
    );
    let record = assert_tc465_refused(
        result,
        "dangling_reference",
        "absent-target-in-complete-population",
    );
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("ghost")
    );
    assert_eq!(
        record.fields.get("population").map(String::as_str),
        Some("ix://example/config-version/config_history")
    );
}

/// Row 35 (check 10): probe invocation with `parameters` `{}` (missing
/// `target`).
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row35_missing_parameter_refuses_missing_member() {
    let document = tc465_document();
    let result = run_tc465_probe(&document, |value| value["parameters"] = json!({}));
    let record = assert_tc465_refused(result, "invalid_runtime_input", "missing-member");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("target")
    );
    assert_eq!(
        record.fields.get("member").map(String::as_str),
        Some("target")
    );
    assert_eq!(
        record.fields.get("path").map(String::as_str),
        Some("/parameters/target")
    );
}

/// Row 36 (check 10): probe invocation with an extra parameter `other`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row36_unknown_parameter_refuses_unknown_member() {
    let document = tc465_document();
    let result = run_tc465_probe(&document, |value| {
        value["parameters"]["other"] = json!({
            "reference": {"population": "ix://example/config-version/config_history", "key": "root"}
        });
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "unknown-member");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("other")
    );
    assert_eq!(
        record.fields.get("member").map(String::as_str),
        Some("other")
    );
    assert_eq!(
        record.fields.get("path").map(String::as_str),
        Some("/parameters/other")
    );
}

/// Row 37 (check 10): probe invocation with `target` `{"integer": "1"}`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row37_wrong_parameter_kind_refuses_wrong_value_kind() {
    let document = tc465_document();
    let result = run_tc465_probe(&document, |value| {
        value["parameters"]["target"] = json!({"integer": "1"});
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "wrong-value-kind");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("target")
    );
    assert_eq!(
        record.fields.get("path").map(String::as_str),
        Some("/parameters/target")
    );
}

/// Row 38 (check 10): probe invocation with `result` `{"boolean": true}`
/// for an operation with no declared result. Check 10's result rule is a
/// postcondition's (a precondition reads no result, FR-106 "Behavior"), so
/// it runs for `probe`'s postcondition `ProbeHolds`.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row38_result_for_a_no_result_operation_refuses_unknown_member() {
    let document = tc465_document();
    let result = run_tc465_probe_with(
        &document,
        "ProbeHolds",
        |_| {},
        |value| value["result"] = json!({"boolean": true}),
    );
    let record = assert_tc465_refused(result, "invalid_runtime_input", "unknown-member");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("result")
    );
    assert_eq!(
        record.fields.get("member").map(String::as_str),
        Some("result")
    );
    assert_eq!(
        record.fields.get("path").map(String::as_str),
        Some("/result")
    );
}

/// Row 43 (check 8 over a check-10 value; SR-771 FND-001): probe
/// invocation with `target` naming `missing`, a key absent from the
/// complete pre `config_history` -- `dangling_reference`, naming `missing`
/// and `config_history`, exactly as row 24 does for an object field. Before
/// the fix this admitted and `ReachesTarget` evaluated `false`.
#[trace("TC-465", "FR-106-AC-4")]
#[test]
fn tc465_row43_dangling_reference_parameter_refuses_dangling_reference() {
    let document = tc465_document();
    let population = "ix://example/config-version/config_history";
    let result = run_tc465_probe(&document, |value| {
        value["parameters"]["target"] =
            json!({"reference": {"population": population, "key": "missing"}});
    });
    let record = assert_tc465_refused(
        result,
        "dangling_reference",
        "absent-target-in-complete-population",
    );
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("missing")
    );
    assert_eq!(
        record.fields.get("population").map(String::as_str),
        Some(population)
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("target")
    );
    assert_eq!(
        record.fields.get("path").map(String::as_str),
        Some("/parameters/target")
    );
}

/// Row 33 (check 6.4): `root` without its `parent` field.
#[trace("TC-465", "FR-106-AC-3")]
#[test]
fn tc465_row33_missing_declared_field_refuses_missing_member() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][0]["fields"]
            .as_object_mut()
            .unwrap()
            .remove("parent");
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "missing-member");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("root")
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("parent")
    );
}

/// Row 34 (check 6.4): `root` with an extra field `label`.
#[trace("TC-465", "TC-1308", "FR-106-AC-3", "FR-513-AC-14")]
#[test]
fn tc465_row34_undeclared_field_refuses_unknown_member() {
    let document = tc465_document();
    let result = run_tc465_current(&document, |value| {
        value["populations"][0]["objects"][0]["fields"]["label"] = json!({"boolean": true});
    });
    let record = assert_tc465_refused(result, "invalid_runtime_input", "unknown-member");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("root")
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("label")
    );
}

/// Row 42 (check 1.7 label order): blank `authority` and blank `identity`
/// -- names `authority`, not `identity`.
#[trace("TC-465", "FR-106-AC-7")]
#[test]
fn tc465_row42_two_blank_labels_names_the_first_in_order() {
    let document = tc465_document();
    let label = frame_label("current-snap");
    let mut blank = tc465_healthy_parent(&label);
    blank["identity"]["authority"] = json!("");
    blank["identity"]["identity"] = json!("");
    let bytes = blank.to_string().into_bytes();
    let selected = fsl_semantics::model::observation::DocumentRef { ..label };
    let mut snapshots = BTreeMap::new();
    snapshots.insert(selected.clone(), bytes);
    let result = run_tc465(
        &document,
        "ParentOrder",
        fsl_semantics::model::observation::ClauseSelectionInput::Current {
            snapshot: selected,
            anchor: fsl_semantics::model::observation::SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: PopulationKey::decode(
                    "ix://example/config-version/config_history".to_owned(),
                ),
                key: "child".to_owned(),
            }),
        },
        snapshots,
        BTreeMap::new(),
    );
    let record = assert_tc465_refused(result, "invalid_source_identity", "blank-label");
    assert_eq!(
        record.fields.get("label").map(String::as_str),
        Some("authority")
    );
}

/// The precondition `AttemptUpdatePre` over the authorized-change
/// invocation, with the invocation's `member` replaced by the JSON text
/// `raw`.
fn run_precondition_with_member(
    member: &str,
    raw: &str,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    let pre = [("root", 1, None)];
    let post = [("root", 2, None)];
    run_frame_clause_editing(
        frame_clause_input("AttemptUpdatePre", &pre, &post, "root", &[], &[]),
        |bytes| {
            let mut value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
            value[member] = json!("@raw@");
            value.to_string().replace("\"@raw@\"", raw).into_bytes()
        },
    )
}

/// FR-106-AC-11: a precondition reads no further than check 1.3 into an
/// invocation's `member`, yet a number there with no exact RFC 8785
/// spelling refuses `noncanonical_wire` with `cause` and `pointer`, before
/// the digest is compared; the same member holding `exact` admits.
fn assert_member_number_refused(member: &str, raw: &str, exact: &str, cause: &str, pointer: &str) {
    match run_precondition_with_member(member, raw) {
        Err(fsl_semantics::model::observation::AdmissionFailure::Refused(record)) => {
            assert_eq!(
                record.catalog.code(),
                Code::NoncanonicalWire.as_str(),
                "{member}"
            );
            assert_eq!(record.catalog.cause(), cause, "{member}");
            assert_eq!(
                record.fields.get("document_pointer").map(String::as_str),
                Some(pointer),
                "{member}"
            );
        }
        other => panic!("{member}: expected Refused(noncanonical_wire/{cause}), got {other:?}"),
    }
    run_precondition_with_member(member, exact)
        .unwrap_or_else(|failure| panic!("{member} holding {exact}: {failure:?}"));
}

#[trace("TC-465", "FR-106-AC-11")]
#[test]
fn an_inexact_number_in_an_unread_post_member_refuses() {
    assert_member_number_refused("post", "9007199254740993", "2", "inexact-integer", "/post");
}

#[trace("TC-465", "FR-106-AC-11")]
#[test]
fn an_inexact_number_in_an_unread_result_member_refuses() {
    assert_member_number_refused(
        "result",
        "0.1000000000000000000001",
        "0.1",
        "inexact-number",
        "/result",
    );
}

#[trace("TC-465", "FR-106-AC-11")]
#[test]
fn an_inexact_number_in_an_unread_created_member_refuses() {
    assert_member_number_refused(
        "created",
        "[0,1e-400]",
        "[0,1e-300]",
        "inexact-number",
        "/created/1",
    );
}

#[trace("TC-465", "FR-106-AC-11")]
#[test]
fn an_inexact_number_in_an_unread_deleted_member_refuses() {
    assert_member_number_refused(
        "deleted",
        r#"[{"a/b":18446744073709551616}]"#,
        r#"[{"a/b":9007199254740992}]"#,
        "inexact-integer",
        "/deleted/0/a~1b",
    );
}

/// SR-750 FND-005: pre has a check-8 (dangling reference) defect and post
/// has a check-6 (wrong-value-kind) defect. FR-106's own numbered order
/// puts check 6 before check 8, and admission now runs check 6 on both
/// snapshots before check 7 on either, and check 7 on both before check 8
/// on either (never fully finishing one snapshot's checks 6-8 before the
/// other's check 6) -- so post's check-6 defect must be the one reported,
/// not pre's check-8 one.
#[trace("TC-465", "FR-106-AC-7")]
#[test]
fn tc465_check_order_reports_the_earlier_numbered_check_across_pre_and_post() {
    let document = tc465_document();
    let result = run_tc465_invocation(
        &document,
        |value| {
            // Check 8 (dangling): `child.parent` names an object absent
            // from the (complete) `config_history` population.
            value["populations"][0]["objects"][0]["fields"]["parent"] = json!({
                "present": {"reference": {
                    "population": "ix://example/config-version/config_history",
                    "key": "missing",
                }}
            });
        },
        |value| {
            // Check 6 (wrong-value-kind): `versionNumber` is a boolean.
            value["populations"][0]["objects"][0]["fields"]["versionNumber"] =
                json!({"boolean": true});
        },
        |_| {},
    );
    assert_tc465_refused(result, "invalid_runtime_input", "wrong-value-kind");
}

/// A precondition does not require `self` in the post snapshot, nor run
/// check 11: `root` (self) is absent from post and declared deleted, which
/// `attemptUpdate`'s frame (modifies `[versionNumber]` only) does not
/// grant, yet the precondition admits the pre side alone.
#[trace("TC-464", "FR-106-AC-9")]
#[test]
fn precondition_does_not_require_self_in_the_post_snapshot() {
    let pre = [("root", 1, None), ("child", 1, None)];
    let post = [("child", 1, None)];
    let observations = run_frame_clause("AttemptUpdatePre", &pre, &post, "root", &[], &["root"])
        .expect("a precondition reads no post side");
    assert!(observations.post.is_none());
    assert!(observations.deleted.is_empty());
}

/// SR-750 FND-007: `created`/`deleted` naming a population neither the pre
/// nor the post snapshot lists at all must still be checked for
/// delta-disagreement -- an invocation cannot escape check 11.4 just by
/// naming a population no snapshot has any objects in.
#[trace("TC-465", "FR-106-AC-5")]
#[test]
fn undeclared_population_in_created_still_refuses_delta_disagreement() {
    let document = tc465_document();
    let result = run_tc465_invocation(
        &document,
        |_| {},
        |_| {},
        |value| {
            value["created"] = json!([{"population": "ix://example/config-version/no-such-population", "key": "ghost"}]);
        },
    );
    assert_tc465_refused(result, "population_delta_mismatch", "delta-disagreement");
}

// ---------------------------------------------------------------------------
// FR-106 check 6.5 (FR-106-AC-12, FR-106-AC-13): inputs are refused, outputs
// are evidence.
// ---------------------------------------------------------------------------

fn witness_limits() -> fsl_semantics::model::observation::ObservationLimits {
    fsl_semantics::model::observation::ObservationLimits {
        post_state: fsl_semantics::model::observation::PostStateRange::Witness,
        ..fsl_semantics::model::observation::ObservationLimits::default()
    }
}

/// The wrapping debit: `child.versionNumber` 0 to -1 under `AttemptUpdatePost`.
fn run_wrapping_debit(
    limits: fsl_semantics::model::observation::ObservationLimits,
) -> Result<
    fsl_semantics::model::observation::AdmittedObservations,
    fsl_semantics::model::observation::AdmissionFailure,
> {
    run_frame_clause_limited(
        frame_clause_input(
            "AttemptUpdatePost",
            &[("root", 1, None), ("child", 0, Some("root"))],
            &[("root", 1, None), ("child", -1, Some("root"))],
            "child",
            &[],
            &[],
        ),
        |bytes| bytes,
        limits,
    )
}

/// FR-106-AC-12: under `Witness` the wrapping debit's post snapshot admits
/// and reports the exact -1 with its object, field and declared range.
#[trace("TC-465", "FR-106-AC-12")]
#[test]
fn a_witnessed_post_state_value_is_admitted_and_reported_exactly() {
    let admitted = run_wrapping_debit(witness_limits()).expect("the post snapshot admits");
    let post = admitted
        .post
        .expect("a postcondition admits a post snapshot");
    let [violation] = &post.out_of_range[..] else {
        panic!("expected one range violation, got {:?}", post.out_of_range);
    };
    assert_eq!(violation.object.object().as_str(), "child");
    assert_eq!(violation.field.name, "versionNumber");
    assert_eq!(violation.index, None);
    assert_eq!(crate::kernel::integer_text(violation.range.lower()), "0");
    assert_eq!(crate::kernel::integer_text(violation.range.upper()), "1000");
    assert_eq!(crate::kernel::integer_text(&violation.observed), "-1");
    let pre = admitted.pre.expect("a postcondition admits a pre snapshot");
    assert!(pre.out_of_range.is_empty());
}

/// FR-106-AC-13: the default limits refuse the same post snapshot.
#[trace("TC-465", "FR-106-AC-13")]
#[test]
fn the_default_limits_refuse_an_out_of_range_post_state_value() {
    let result =
        run_wrapping_debit(fsl_semantics::model::observation::ObservationLimits::default());
    let record = assert_tc465_refused(result, "invalid_runtime_input", "invalid-value");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("child")
    );
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("versionNumber")
    );
}

/// FR-106-AC-12: witnessing never reaches the pre snapshot.
#[trace("TC-465", "FR-106-AC-12")]
#[test]
fn an_out_of_range_pre_state_value_refuses_under_witnessing() {
    let result = run_frame_clause_limited(
        frame_clause_input(
            "AttemptUpdatePost",
            &[("root", 1, None), ("child", 1001, Some("root"))],
            &[("root", 1, None), ("child", 2, Some("root"))],
            "child",
            &[],
            &[],
        ),
        |bytes| bytes,
        witness_limits(),
    );
    let record = assert_tc465_refused(result, "invalid_runtime_input", "invalid-value");
    assert_eq!(
        record.fields.get("object").map(String::as_str),
        Some("child")
    );
}

/// FR-106-AC-12: an out-of-range operation argument refuses
/// `invalid_runtime_input`/`invalid-value` naming the parameter, under the
/// default limits and under `Witness`, while `1000` admits.
#[trace("TC-465", "FR-106-AC-12")]
#[test]
fn an_out_of_range_argument_refuses_whatever_the_limits() {
    let (document, clauses) = tc464_integer_argument_source();
    let snapshot_bytes = tc464_chain("pre", true);
    let snapshot = fsl_semantics::model::observation::DocumentRef {
        ..frame_label("pre-call-snap")
    };
    let run = |amount: &str, limits| {
        run_tc465_with_clauses(
            &document,
            &clauses,
            "AmountHolds",
            fsl_semantics::model::observation::ClauseSelectionInput::PreCall {
                snapshot: snapshot.clone(),
                self_object: Some(fsl_semantics::model::observation::SelectedObject {
                    population: PopulationKey::decode(TC464_CONFIG_HISTORY.to_owned()),
                    key: "a".to_owned(),
                }),
                parameters: BTreeMap::from([(
                    crate::kernel::identifier("amount").unwrap(),
                    fsl_semantics::model::observation::SnapshotValue::integer(amount),
                )]),
            },
            BTreeMap::from([(snapshot.clone(), snapshot_bytes.clone())]),
            BTreeMap::new(),
            limits,
        )
    };
    for limits in [
        fsl_semantics::model::observation::ObservationLimits::default(),
        witness_limits(),
    ] {
        let record =
            assert_tc465_refused(run("-1", limits), "invalid_runtime_input", "invalid-value");
        assert_eq!(
            record.fields.get("field").map(String::as_str),
            Some("amount")
        );
        assert!(run("1000", limits).is_ok());
    }
}

// ---------------------------------------------------------------------------
// FSpec FR-013-AC-7, AC-8 and AC-9 over FR-106 check 11 and the FR-115
// frame check: frame accounting, and receiver- and argument-scoped entries.
// ---------------------------------------------------------------------------

const CONFIG_VERSION_NODE: &str = "ix://example/config-version/ConfigVersion";

/// The field `ConfigVersion::<name>`'s declaration key in the TC-465 package.
fn tc465_field_key(name: &str) -> filament_checked::key::DeclarationKey {
    filament_checked::key::DeclarationKey {
        package: "example/config-version".to_owned(),
        node: format!("{CONFIG_VERSION_NODE}/{name}"),
    }
}

/// The `config_history` object `key` at `version`, no parent.
fn tc465_object(key: &str, version: i64) -> serde_json::Value {
    json!({
        "key": key, "type": CONFIG_VERSION_NODE,
        "fields": {"versionNumber": {"integer": version.to_string()}, "parent": {"absent": {}}},
    })
}

fn tc465_push_objects(objects: Vec<serde_json::Value>) -> impl FnOnce(&mut serde_json::Value) {
    move |value| {
        value["populations"][0]["objects"]
            .as_array_mut()
            .unwrap()
            .extend(objects);
    }
}

/// FR-115's check 11 over the changed-version invocation of `operation`
/// (`attemptUpdate` or `probe`), `effect` the frame it is checked against.
fn tc465_check_frame(
    document: &[u8],
    operation: &str,
    mutate_pre: impl FnOnce(&mut serde_json::Value),
    mutate_post: impl FnOnce(&mut serde_json::Value),
    mutate_invocation: impl FnOnce(&mut serde_json::Value),
    effect: &filament_checked::model::domain_package::OperationEffect,
) -> fsl_semantics::model::observation::FrameVerdict {
    use fsl_semantics::model::observation::{
        admit_frame_invocation, FrameFacts, ObservationLimits, OperationFacts, Provisions,
    };
    let identifier = |text: &str| crate::kernel::identifier(text).expect("an identifier");
    let documents =
        tc465_invocation_documents(mutate_pre, mutate_post, |value: &mut serde_json::Value| {
            value["operation"] = json!(operation);
            mutate_invocation(value);
        });
    let packages = crate::package_input([document]).unwrap();
    let declarations = admit_and_assemble_with_body(document, TC465_CLAUSES)
        .unwrap_or_else(|refusal| panic!("assembly refused: {refusal:?}"));
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("check refused: {refusals:?}"));
    let selection = graph
        .resolve_operation(
            &identifier("Config"),
            &identifier("ConfigVersion"),
            &identifier(operation),
        )
        .expect("the operation resolves");
    let (context, operation_frame) = graph
        .operation_frame(
            &selection,
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("a clause names the operation, so the package holds its frame")
        .expect("a frame");
    let facts = FrameFacts {
        context,
        frame: operation_frame.frame(),
        operation: OperationFacts {
            declaring: operation_frame.operation().declaring().clone(),
            declaration: crate::operation_copy(operation_frame.operation().declaration()),
        },
    };
    let provisions = Provisions {
        snapshots: &documents.snapshots,
        invocations: &documents.invocations,
    };
    let admitted = admit_frame_invocation(
        graph.checked().model_selections(),
        graph.scope().types(),
        &facts,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &provisions,
        &documents.invocation,
        ObservationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .unwrap_or_else(|failure| panic!("expected admission, got {failure:?}"));
    admitted
        .check_frame(effect, &crate::kernel::bounds(), &crate::kernel::storage())
        .expect("check 11 does not fault")
}

fn assert_field_violation(
    verdict: fsl_semantics::model::observation::FrameVerdict,
    object: &str,
    field: &str,
) {
    use fsl_semantics::model::observation::{FrameChange, FrameVerdict};
    let FrameVerdict::Violation(witness) = verdict else {
        panic!("expected a violation of {object}.{field}, got {verdict:?}");
    };
    assert_eq!(witness.code, Code::FrameViolation);
    assert_eq!(witness.cause, "unauthorized-change");
    let FrameChange::FieldWrite {
        object: at,
        field: written,
        ..
    } = &witness.change
    else {
        panic!("expected a field write, got {:?}", witness.change);
    };
    assert_eq!((at.as_str(), written.as_str()), (object, field));
}

/// FSpec FR-013-AC-8 over the FR-115 frame check: with the invocation's
/// `self` the receiver `child`, the receiver-scoped entry `self.versionNumber`
/// permits the write to `child.versionNumber` and `frame_violation`s the same
/// write to `other`, and the every-object entry `versionNumber` permits both.
#[trace("FSpec-V1-EXPR-022", "FSpec-FR-013-AC-8")]
#[test]
fn the_frame_check_scopes_a_receiver_entry_to_the_invocations_self() {
    use filament_checked::model::domain_package::OperationEffect;
    use fsl_semantics::model::observation::FrameVerdict;
    let document = tc465_document();
    let check = |effect: &OperationEffect, other_after: i64| {
        tc465_check_frame(
            &document,
            "attemptUpdate",
            tc465_push_objects(vec![tc465_object("other", 1)]),
            tc465_push_objects(vec![tc465_object("other", other_after)]),
            |_| {},
            effect,
        )
    };
    let receiver_only = OperationEffect {
        receiver_modifies: vec![tc465_field_key("versionNumber")],
        ..Default::default()
    };
    let every_object = OperationEffect {
        modifies: vec![tc465_field_key("versionNumber")],
        ..Default::default()
    };

    // `child` moves 2 -> 3 in every case; `other` stays at 1 or moves to 2.
    assert_eq!(check(&receiver_only, 1), FrameVerdict::Holds);
    assert_field_violation(check(&receiver_only, 2), "other", "versionNumber");
    assert_eq!(check(&every_object, 1), FrameVerdict::Holds);
    assert_eq!(check(&every_object, 2), FrameVerdict::Holds);
}

/// FSpec FR-013-AC-9 over the FR-115 frame check: `deletes self` permits
/// deleting the receiver `child` and `frame_violation`s deleting `other`;
/// `deletes p` for `probe(target)` bound to `other` permits deleting `other`
/// and `frame_violation`s deleting `child`.
#[trace("FSpec-V1-EXPR-022", "FSpec-FR-013-AC-9")]
#[test]
fn the_frame_check_scopes_a_deletion_to_the_receiver_or_the_argument() {
    use filament_checked::model::domain_package::OperationEffect;
    use fsl_semantics::model::observation::{FrameChange, FrameVerdict};
    let document = tc465_document();
    let population = "ix://example/config-version/config_history";
    let without = |gone: &'static str| {
        move |value: &mut serde_json::Value| {
            value["populations"][0]["objects"]
                .as_array_mut()
                .unwrap()
                .retain(|object| object["key"] != gone);
        }
    };
    let pre = || tc465_push_objects(vec![tc465_object("other", 1)]);
    let check = |operation: &str, effect: &OperationEffect, gone: &'static str| {
        let target = json!({"target": {"reference": {"population": population, "key": "other"}}});
        tc465_check_frame(
            &document,
            operation,
            pre(),
            // The post snapshot is the pre one, less the deleted object and
            // with `child` at its pre version so only the deletion differs.
            move |value| {
                tc465_push_objects(vec![tc465_object("other", 1)])(value);
                value["populations"][0]["objects"][0] = tc465_object("child", 2);
                without(gone)(value);
            },
            move |invocation| {
                if operation == "probe" {
                    invocation["parameters"] = target;
                    invocation["result"] = serde_json::Value::Null;
                }
                invocation["deleted"] = json!([{"population": population, "key": gone}]);
            },
            effect,
        )
    };
    let assert_deleted = |verdict: FrameVerdict, object: &str| {
        let FrameVerdict::Violation(witness) = verdict else {
            panic!("expected a violation deleting {object}, got {verdict:?}");
        };
        assert_eq!(witness.code, Code::FrameViolation);
        let FrameChange::Deleted { object: at, .. } = &witness.change else {
            panic!("expected a deletion, got {:?}", witness.change);
        };
        assert_eq!(at, object);
    };

    let receiver = OperationEffect {
        deletes_receiver: true,
        ..Default::default()
    };
    assert_eq!(
        check("attemptUpdate", &receiver, "child"),
        FrameVerdict::Holds
    );
    assert_deleted(check("attemptUpdate", &receiver, "other"), "other");

    let argument = OperationEffect {
        deletes_arguments: vec!["target".to_owned()],
        ..Default::default()
    };
    assert_eq!(check("probe", &argument, "other"), FrameVerdict::Holds);
    assert_deleted(check("probe", &argument, "child"), "child");
}

/// FSpec FR-013-AC-7 over FR-106 check 11: each changed field charges one
/// `frame.write` and one `frame.redefines-link` per `redefines` link, against
/// the model `work_units` limit, and the first denied charge ends the check
/// with the caller-budget record and no frame verdict.
///
/// `child.versionNumber` (granted outright) costs 1; each `Sub` object's
/// `version` (one link to the granted `versionNumber`) costs 2. With
/// `work_units = 60`, `child` and 29 `Sub` objects consume 59 and the 30th
/// `Sub` write takes the 60th unit, so its link is the denied charge; at 59
/// its `frame.write` is.
#[trace("FSpec-V1-EXPR-022", "FSpec-FR-013-AC-7")]
#[test]
fn a_denied_frame_charge_ends_check_eleven_with_the_budget_record() {
    let document = tc465_document_with_sub_redefining_version_number();
    let sub = "ix://example/config-version/Sub";
    let sub_objects = |version: &str| -> Vec<serde_json::Value> {
        (0..40)
            .map(|index| {
                json!({
                    "key": format!("s{index:02}"), "type": sub,
                    "fields": {"version": {"integer": version}, "parent": {"absent": {}}},
                })
            })
            .collect()
    };
    let run = |work_units: u64| {
        run_tc465_invocation_under(
            &document,
            tc465_push_objects(sub_objects("1")),
            tc465_push_objects(sub_objects("2")),
            |_| {},
            fsl_semantics::model::observation::ObservationLimits::default(),
            fsl_semantics::model::accounting::ModelNormalizationLimits::default()
                .with_work_units(work_units),
        )
    };
    for (work_units, charge_point) in [(60, "frame.redefines-link"), (59, "frame.write")] {
        let record = assert_tc465_refused(
            run(work_units),
            "resource_exhausted",
            "insufficient-next-charge",
        );
        let field = |name: &str| record.fields.get(name).map(String::as_str);
        assert_eq!(field("limit_kind"), Some("work_units"), "{work_units}");
        assert_eq!(field("charge_point"), Some(charge_point), "{work_units}");
        assert_eq!(field("limit"), Some(work_units.to_string().as_str()));
        assert_eq!(field("consumed"), Some(work_units.to_string().as_str()));
        assert_eq!(field("next_charge"), Some("1"), "{work_units}");
        assert_eq!(field("stage"), Some("model-normalization"), "{work_units}");
    }
    // Control: the default limit admits the same invocation, so the denial
    // above is the frame's charge and not a defect of the documents.
    let admitted =
        run(fsl_semantics::model::accounting::ModelNormalizationLimits::default().work_units);
    assert!(admitted.is_ok(), "expected admission, got {admitted:?}");
}

/// The function-body `deref(r).f` range fact (QSL-907). No requirement owns
/// this behaviour yet (FR-104 limits stable paths through model reads to state
/// clauses), so this test claims no criterion: a guard on
/// `deref(earlier).versionNumber` is a range fact for the unproved-range
/// check of `deref(earlier).versionNumber + 1` as `self.versionNumber` is in
/// a clause; the unguarded sum is refused `unproved-range`, and a guard on a
/// different reference gives no fact for this one. The fact is a range fact
/// only: presence and `let`-aliased reads keep the state-clause-only
/// rule (next tests).
///
/// Mutation used (derived by reading, not executed): dropping
/// `Definedness::range_path` makes the guarded function refuse.
#[test]
fn a_guard_on_deref_of_a_reference_is_a_range_fact_in_a_function_body() {
    let document = deref_document();
    let guarded = "deref(earlier).versionNumber < 1000 and \
        deref(later).versionNumber = deref(earlier).versionNumber + 1";
    assert!(check(&document, &deref_function(guarded)).is_ok());

    let unguarded = "deref(later).versionNumber = deref(earlier).versionNumber + 1";
    assert_eq!(
        check(&document, &deref_function(unguarded)).expect_err("unguarded refuses"),
        vec![(Code::UndefinedExpression, Some("unproved-range"))]
    );

    let other = "deref(later).versionNumber < 1000 and \
        deref(later).versionNumber = deref(earlier).versionNumber + 1";
    assert_eq!(
        check(&document, &deref_function(other)).expect_err("another reference's guard"),
        vec![(Code::UndefinedExpression, Some("unproved-range"))]
    );
}

fn deref_document() -> Vec<u8> {
    config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    )
}

fn deref_function(body: &str) -> String {
    format!(
        "function f using v(earlier: Config::ConfigVersion, later: Config::ConfigVersion, \
         n: Integer): Boolean pure {{ {body} }}\n"
    )
}

/// The function-body `deref(r).f` fact is a range fact only: it does not
/// discharge a presence obligation, a `let` that aliases the read does not
/// carry the fact, and a guard through a `let`-bound reference is not seen.
/// Each stays as it is without the extension.
#[test]
fn the_function_body_deref_fact_is_a_range_fact_only() {
    let document = deref_document();
    let presence =
        "present(deref(earlier).parent) and deref(value(deref(earlier).parent)).versionNumber < 1000";
    assert_eq!(
        check(&document, &deref_function(presence)).expect_err("presence is not a deref fact"),
        vec![(Code::UndefinedExpression, Some("unproved-presence"))]
    );

    let alias = "let e = deref(earlier).versionNumber in e < 1000 and \
        deref(later).versionNumber = deref(earlier).versionNumber + 1";
    assert_eq!(
        check(&document, &deref_function(alias)).expect_err("a let alias carries no deref fact"),
        vec![(Code::UndefinedExpression, Some("unproved-range"))]
    );
}

/// A preceding range guard on the same model read proves a later addition in
/// an operation precondition, object invariant, and function body. The
/// unguarded sums retain their undefined-expression refusal, and comparison
/// operands must have the same bounded integer type.
#[trace("TC-1084", "FR-104-AC-12")]
#[test]
fn same_read_range_guards_prove_bounded_addition_in_all_clause_contexts() {
    use crate::model_operations::{wire_construct, wire_field, wire_type, PACKAGE_IDENTITY};
    use fsl_semantics::model::intake::meaning;

    let counter = format!("ix://{PACKAGE_IDENTITY}/Counter");
    let pair = format!("ix://{PACKAGE_IDENTITY}/Pair");
    let small = format!("ix://{PACKAGE_IDENTITY}/SmallInt");
    let small_type = wire_type(
        &small,
        "value_type",
        json!({
            "scalar": "integer",
            "constraints": [
                {"identity": format!("{small}/constraints/min"), "keyword": "min", "operands": {"value": "0"}, "appliesTo": "ix://filament/native/Integer", "diagnosticCode": "bound.min", "origin": {"generated": {"generatorIdentity": small, "generatorVersion": "1.0.0", "inputIdentities": [small]}}},
                {"identity": format!("{small}/constraints/max"), "keyword": "max", "operands": {"value": "3"}, "appliesTo": "ix://filament/native/Integer", "diagnosticCode": "bound.max", "origin": {"generated": {"generatorIdentity": small, "generatorVersion": "1.0.0", "inputIdentities": [small]}}}
            ]
        }),
    );
    let mut bump = crate::model_operations::operation(
        "bump",
        json!([]),
        Some("ix://filament/native/Boolean"),
        crate::model_operations::empty_frame(),
    );
    bump["identity"] = json!(format!("{counter}/bump"));
    let counter_type = wire_type(
        &counter,
        "object_type",
        json!({
            "supertypes": [],
            "fields": [
                wire_field(&format!("{counter}/tally"), "tally", &small, "required", 1),
                wire_field(&format!("{counter}/next"), "next", &small, "required", 1)
            ],
            "operations": [bump],
            "relationships": []
        }),
    );
    let pair_construct = wire_construct("record_value_type", meaning::RECORD_VALUE_TYPE, json!({}));
    let pair_type = wire_type(
        &pair,
        "record_value_type",
        json!({
            "fields": [wire_field(&format!("{pair}/tally"), "tally", &small, "required", 1)]
        }),
    );
    let bytes = config_version_document(
        attempt_update_modifies_version_number(),
        vec![pair_construct],
        vec![small_type, counter_type, pair_type],
        json!([]),
    );
    let mut document: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    document["populations"][0]["members"] =
        json!([format!("ix://{PACKAGE_IDENTITY}/ConfigVersion"), counter]);
    let document = serde_json::to_vec(&document).unwrap();

    for body in [
        "pre G using v on Config::Counter::bump { self.tally < 3 and self.next = self.tally + 1 }\n",
        "invariant I using v on Config::Counter at current { self.tally < 3 and self.next = self.tally + 1 }\n",
        "function f using v(earlier: Config::Pair, later: Config::Pair, n: Integer): Boolean pure { earlier.tally < 3 and later.tally = earlier.tally + 1 }\n",
    ] {
        check(&document, body).unwrap_or_else(|refusals| panic!("{body}: {refusals:?}"));
    }
    for body in [
        "pre G using v on Config::Counter::bump { self.next = self.tally + 1 }\n",
        "invariant I using v on Config::Counter at current { self.next = self.tally + 1 }\n",
        "function f using v(earlier: Config::Pair, later: Config::Pair, n: Integer): Boolean pure { later.tally = earlier.tally + 1 }\n",
    ] {
        let located = check_refusals(&document, body).expect_err("unguarded addition refuses");
        assert_eq!(located.len(), 1);
        assert_eq!(located[0].location.path(), vec![1], "the sum is the right-hand side of `and`: {body}");
        assert_eq!(
            check(&document, body).expect_err("unguarded addition is not proved"),
            vec![(Code::UndefinedExpression, Some("unproved-range"))],
            "{body}"
        );
    }
    check(
        &document,
        "function f using v(earlier: Config::Pair, later: Config::Pair, n: Integer): Boolean pure { later.tally = earlier.tally }\n",
    )
    .expect("equal bounded types compare");
    for rhs in ["-earlier.tally", "n"] {
        let body = format!("function f using v(earlier: Config::Pair, later: Config::Pair, n: Integer): Boolean pure {{ later.tally = {rhs} }}\n");
        assert_eq!(
            check(&document, &body).expect_err("mismatched types refuse"),
            vec![(Code::IllTyped, Some("type-mismatch"))],
            "{body}"
        );
        let located = check_refusals(&document, &body).expect_err("mismatched comparison refuses");
        assert_eq!(located.len(), 1);
        assert_eq!(
            located[0].location.path(),
            Vec::<usize>::new(),
            "the comparison is the refusal locus: {body}"
        );
    }
}

/// FR-104-AC-10: process-owned `self.n` reads use the owner reference and
/// the clause's own temporal observation, while a missing operation is
/// rejected at its qualified name.
#[trace("TC-459", "TC-460", "FR-104-AC-10")]
#[test]
fn process_operation_clauses_keep_owner_type_and_temporal_reads() {
    use crate::model_operations::{wire_construct, wire_field, wire_type, PACKAGE_IDENTITY};
    use fsl_semantics::model::intake::meaning;

    let flow = format!("ix://{PACKAGE_IDENTITY}/Flow");
    let flow_n = format!("{flow}/n");
    let mut go = crate::model_operations::operation(
        "go",
        json!([]),
        Some("ix://filament/native/Boolean"),
        json!({"modifies": [flow_n], "creates": [], "deletes": []}),
    );
    go["identity"] = json!(format!("{flow}/go"));
    let flow_construct = wire_construct(
        "process",
        meaning::PROCESS,
        json!({"identityFields": "required", "steps": "required"}),
    );
    let flow_type = wire_type(
        &flow,
        "process",
        json!({
            "identityFields": [format!("{flow}/x")],
            "steps": [{
                "identity": format!("{flow}/start"),
                "name": "start",
                "stepKind": "command",
                "consumes": [],
                "emits": [],
                "origin": {"generated": {
                    "generatorIdentity": format!("{flow}/start"),
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [format!("{flow}/start")]
                }}
            }],
            "supertypes": [],
            "fields": [
                wire_field(&format!("{flow}/x"), "x", "ix://filament/native/UUID", "required", 1),
                wire_field(&flow_n, "n", "ix://filament/native/Integer", "required", 1)
            ],
            "operations": [go],
            "relationships": []
        }),
    );
    let bytes = config_version_document(
        attempt_update_modifies_version_number(),
        vec![flow_construct],
        vec![flow_type],
        json!([]),
    );
    let mut document: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    document["populations"][0]["members"] =
        json!([format!("ix://{PACKAGE_IDENTITY}/ConfigVersion"), flow]);
    let document = serde_json::to_vec(&document).unwrap();
    let body = "pre P using v on Config::Flow::go { self.n < 3 }\n\
        post Q using v on Config::Flow::go { self.n = pre(self.n) + 1 }\n\
        invariant I using v on Config::Flow at current { self.n >= 0 }\n";
    let graph = check(&document, body).expect("all three clauses check");

    for (name, expected_kind, expected_reads) in [
        ("P", StateClauseKind::Precondition, vec![Observation::Pre]),
        (
            "Q",
            StateClauseKind::Postcondition,
            vec![Observation::Post, Observation::Pre],
        ),
        ("I", StateClauseKind::Invariant, vec![Observation::Current]),
    ] {
        let clause = graph
            .checked()
            .state_clause(name)
            .expect("checked state clause");
        assert_eq!(clause.kind(), expected_kind);
        assert_eq!(
            clause.parameters()[0],
            (
                "self".to_owned(),
                ValueType::Reference(clause.context().clone())
            )
        );
        let attributes: Vec<_> = descendants(clause.body().root())
            .into_iter()
            .filter(|node| matches!(node.kind(), NodeKind::Attribute { .. }))
            .collect();
        assert_eq!(
            attributes.len(),
            if name == "Q" { 2 } else { 1 },
            "{name} reads exactly its declared self.n occurrences"
        );
        assert!(attributes
            .iter()
            .all(|attribute| attribute.value_type() == &ValueType::Integer));
        let mut reads: Vec<_> = clause.reads().map(|(_, observation)| observation).collect();
        reads.sort();
        let mut expected_reads = expected_reads;
        expected_reads.sort();
        assert_eq!(reads, expected_reads, "{name} read observations");
    }

    let missing = "pre M using v on Config::Flow::missing { true }\n";
    let refusal = assembly_refusals(&document, missing);
    assert_eq!(refusal.len(), 1);
    assert_eq!(refusal[0].cause.code(), Code::MissingDeclaration);
    let (unit, _) = crate::model_operations::config_unit_with_body(&document, missing);
    assert_eq!(
        &unit[refusal[0].span.start..refusal[0].span.end],
        "missing",
        "unknown operation is reported at its final qualified name"
    );
}

/// A recursion whose argument is a model read of the parameter is not a
/// structural decrease: `walk(deref(h.owner).holder)` is refused
/// `unproved-decrease` (QSL-907 review SR-13338 FND-001).
#[test]
fn recursion_through_a_deref_read_is_not_a_structural_decrease() {
    use crate::model_operations::{
        config_version_identity, version_number_identity, wire_construct, wire_field, wire_type,
        PACKAGE_IDENTITY,
    };
    use fsl_semantics::model::intake::meaning;
    let holder = format!("ix://{PACKAGE_IDENTITY}/Holder");
    let config_version = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion");
    let construct = wire_construct("record_value_type", meaning::RECORD_VALUE_TYPE, json!({}));
    let holder_type = wire_type(
        &holder,
        "record_value_type",
        json!({
            "supertypes": [],
            "operations": [],
            "fields": [
                wire_field(&format!("{holder}/owner"), "owner", &config_version, "required", 1),
                wire_field(&format!("{holder}/n"), "n", &version_number_identity(), "required", 1),
            ],
        }),
    );
    let bytes = config_version_document(
        attempt_update_modifies_version_number(),
        vec![construct],
        vec![holder_type],
        json!([]),
    );
    let mut document: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let owner = document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["identity"] == config_version.as_str())
        .unwrap();
    owner["fields"].as_array_mut().unwrap().push(wire_field(
        &config_version_identity("holder"),
        "holder",
        &holder,
        "required",
        1,
    ));
    let bytes = serde_json::to_vec(&document).unwrap();
    let refusals = check(
        &bytes,
        "function walk using v(h: Config::Holder): Boolean pure decreases(h) \
         { walk(deref(h.owner).holder) }\n",
    )
    .expect_err("a model read is not a sub-term");
    assert_eq!(
        refusals,
        vec![(Code::UndefinedExpression, Some("unproved-decrease"))]
    );
}

// ---- precondition facts for postcondition range obligations -----------------
//
// FR-577 and FSpec FR-146 items 6 and 7: a postcondition of an operation outside
// every redefinition family starts its definedness walk with the facts of its
// operation's own preconditions, and a non-literal integer ordering records a
// difference bound used by a binary `-` of the two paths.

/// `withdraw(amount: VersionNumber)` on `ConfigVersion` (or `owner`), with frame
/// `modifies [ConfigVersion/versionNumber]`, optionally redefining
/// `ConfigVersion/withdraw`.
fn withdraw_operation(owner: &str, redefines: bool) -> serde_json::Value {
    use crate::model_operations::{
        config_version_identity, operation, operation_parameter, version_number_identity,
        PACKAGE_IDENTITY,
    };
    let mut parameter = operation_parameter("withdraw", "amount", &version_number_identity());
    parameter["identity"] = json!(format!("ix://{PACKAGE_IDENTITY}/{owner}/withdraw/amount"));
    let mut value = operation(
        "withdraw",
        json!([parameter]),
        None,
        json!({
            "modifies": [config_version_identity("versionNumber")],
            "creates": [],
            "deletes": [],
        }),
    );
    value["identity"] = json!(format!("ix://{PACKAGE_IDENTITY}/{owner}/withdraw"));
    if redefines {
        value["redefines"] = json!(config_version_identity("withdraw"));
    }
    value
}

fn withdraw_document() -> Vec<u8> {
    crate::model_operations::config_version_document_with_operations(vec![
        attempt_update_modifies_version_number(),
        withdraw_operation("ConfigVersion", false),
    ])
}

/// [`withdraw_document`] with `Sub` (a subtype of `ConfigVersion` in
/// `config_history`) redeclaring `withdraw` with `redefines ConfigVersion/withdraw`.
fn redefined_withdraw_document() -> Vec<u8> {
    let document = crate::model_operations::add_sub_type(
        withdraw_document(),
        &["ix://example/config-version/config_history"],
    );
    let mut envelope: serde_json::Value = serde_json::from_slice(&document).expect("valid JSON");
    let sub = envelope["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://example/config-version/Sub")
        .expect("Sub");
    sub["operations"] = json!([withdraw_operation("Sub", true)]);
    serde_json::to_vec(&envelope).expect("valid JSON")
}

const CAN_AFFORD: &str = "pre CanAfford using v on Config::ConfigVersion::withdraw \
    { amount <= self.versionNumber }\n";
const DEBITED: &str = "post Debited using v on Config::ConfigVersion::withdraw \
    { self.versionNumber = pre(self.versionNumber) - amount }\n";

/// Literal-key membership on an immutable operation parameter survives the
/// precondition-to-postcondition transfer.
#[trace("TC-3063", "FR-680-AC-8")]
#[trace("TC-1416", "FR-577-AC-1")]
#[test]
fn a_literal_map_key_precondition_proves_the_postcondition_lookup() {
    use crate::model_operations::{operation_parameter, wire_type, PACKAGE_IDENTITY};

    let map_identity = format!("ix://{PACKAGE_IDENTITY}/IntegerMap");
    let mut map = wire_type(
        &map_identity,
        "unused",
        json!({
            "keys": "ix://filament/native/Integer",
            "values": "ix://filament/native/Integer",
            "bound": {"lower": 0, "upper": 3},
        }),
    );
    map["kind"] = json!("map");
    let document = config_version_document(
        operation(
            "lookup",
            json!([operation_parameter("lookup", "m", &map_identity)]),
            Some("ix://filament/native/Integer"),
            empty_frame(),
        ),
        vec![],
        vec![map],
        json!([]),
    );
    let pre = "pre HasKey using v on Config::ConfigVersion::lookup { contains(m,1) }\n";
    let post = "post Lookup using v on Config::ConfigVersion::lookup { m[1] = m[1] }\n";
    check(&document, &format!("{pre}{post}"))
        .expect("the operation precondition proves both postcondition lookups present");
    let second_pre = "pre HasOtherKey using v on Config::ConfigVersion::lookup { contains(m,2) }\n";
    let both_post = "post LookupBoth using v on Config::ConfigVersion::lookup { m[1] = m[2] }\n";
    for preconditions in [format!("{pre}{second_pre}"), format!("{second_pre}{pre}")] {
        check(&document, &format!("{preconditions}{both_post}"))
            .expect("conjoining preconditions retains both literal-key membership facts");
    }
    assert_eq!(
        check(&document, post).err(),
        Some(vec![(Code::UndefinedExpression, Some("unproved-presence"))]),
        "the lookup requires the precondition's matching literal-key fact",
    );
    assert_eq!(
        check(&document, &format!("{pre}{}", post.replace("m[1]", "m[2]"))).err(),
        Some(vec![(Code::UndefinedExpression, Some("unproved-presence"))]),
        "the transferred fact proves only its matching literal key",
    );
}

#[trace("TC-1416", "FR-577-AC-1")]
#[trace("TC-1416", "FR-577-AC-2")]
#[trace("FSpec-TC-1360", "FSpec-FR-146-AC-17")]
#[test]
fn a_precondition_fact_discharges_a_postcondition_difference() {
    let document = withdraw_document();
    let before = check(&document, &format!("{CAN_AFFORD}{DEBITED}"));
    assert!(
        before.is_ok(),
        "expected the bank unit to check, got {before:?}"
    );
    let after = check(&document, &format!("{DEBITED}{CAN_AFFORD}"));
    assert!(after.is_ok(), "source order is irrelevant, got {after:?}");
}

#[trace("TC-1416", "FR-577-AC-6")]
#[trace("TC-1416", "FR-577-AC-7")]
#[trace("TC-1416", "FR-577-AC-8")]
#[trace("FSpec-TC-1360", "FSpec-FR-146-AC-18")]
#[test]
fn strict_flipped_and_negated_orderings_record_the_difference_bound() {
    let document = withdraw_document();
    let strict = "pre CanAfford using v on Config::ConfigVersion::withdraw \
        { amount < self.versionNumber }\n\
        post Debited1 using v on Config::ConfigVersion::withdraw \
        { self.versionNumber = (pre(self.versionNumber) - amount) - 1 }\n";
    assert!(check(&document, strict).is_ok());
    for body in [
        "self.versionNumber >= amount",
        "not (amount > self.versionNumber)",
    ] {
        let unit = format!(
            "pre CanAfford using v on Config::ConfigVersion::withdraw {{ {body} }}\n{DEBITED}"
        );
        let checked = check(&document, &unit);
        assert!(checked.is_ok(), "{body}: {checked:?}");
    }
}

#[trace("TC-1416", "FR-577-AC-3")]
#[trace("TC-1416", "FR-577-AC-16")]
#[trace("TC-1416", "FR-577-AC-17")]
#[trace("TC-1416", "FR-577-AC-19")]
#[trace("FSpec-TC-1360", "FSpec-FR-146-AC-17")]
#[trace("FSpec-TC-1360", "FSpec-FR-146-AC-18")]
#[test]
fn a_range_obligation_not_provable_from_the_precondition_still_refuses() {
    let document = withdraw_document();
    let unproved = vec![(Code::UndefinedExpression, Some("unproved-range"))];
    assert_eq!(
        check(&document, DEBITED).expect_err("no precondition"),
        unproved
    );
    for body in [
        "amount = self.versionNumber",
        "amount + 0 <= self.versionNumber",
        "amount <= self.versionNumber or amount <= 5",
        "amount < 0 and amount <= self.versionNumber",
    ] {
        let unit = format!(
            "pre CanAfford using v on Config::ConfigVersion::withdraw {{ {body} }}\n{DEBITED}"
        );
        assert_eq!(check(&document, &unit).expect_err(body), unproved, "{body}");
    }
}

#[trace("TC-1416", "FR-577-AC-26")]
#[trace("FSpec-TC-1360", "FSpec-FR-146-AC-17")]
#[test]
fn a_redefinition_family_transfers_no_precondition_fact() {
    let document = redefined_withdraw_document();
    assert_eq!(
        check(&document, &format!("{CAN_AFFORD}{DEBITED}")).expect_err("family member"),
        vec![(Code::UndefinedExpression, Some("unproved-range"))]
    );
    // Control: the same unit over the family-free document checks.
    assert!(check(&withdraw_document(), &format!("{CAN_AFFORD}{DEBITED}")).is_ok());
}
