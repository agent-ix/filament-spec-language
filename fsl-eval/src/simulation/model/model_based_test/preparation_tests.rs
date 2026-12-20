// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private authorization inspection after real package preparation has stopped.

use super::*;
use filament_contract_model::NativeJoinBudget;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::identity_limits::IdentityLimits;
use ix_trace_rs::trace;

/// Value limits and a builder owner no fixture reaches.
fn kernel() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
    crate::test_support::context()
}

#[trace("FR-752-AC-26")]
#[test]
fn authenticated_late_callable_preparation_never_rebuilds_an_ordinary_graph() {
    let mut declarations = String::new();
    for index in 0..32 {
        declarations.push_str(&format!(
            "function Earlier{index} using v(x: Int[0,2]): Boolean pure {{ x >= 0 }}\n"
        ));
    }
    declarations.push_str("function Target using v(x: Int[0,2]): Boolean pure { x >= 0 }\n");
    let complete = with_callable_source(u64::MAX, &declarations, |input, request, budget| {
        let selected = select(&input, &request, &kernel().0, &kernel().1).unwrap();
        fsl_package_read::internal::read::reset_wire_graph_build_count();
        input
            .prepare_selected_model_based_target(&request, &selected, &kernel().0, &kernel().1)
            .unwrap();
        assert_eq!(
            fsl_package_read::internal::read::wire_graph_build_count(),
            0,
            "cold preparation must reuse the validated owner and callable metadata"
        );
        assert_eq!(
            input.model_test_preparation.lock().unwrap().entries.len(),
            1
        );
        let paid = budget.lock().unwrap().visits();
        paid
    });
    with_callable_source(complete - 1, &declarations, |input, request, budget| {
        let selected = select(&input, &request, &kernel().0, &kernel().1).unwrap();
        fsl_package_read::internal::read::reset_wire_graph_build_count();
        native_denial(
            input
                .prepare_selected_model_based_target(&request, &selected, &kernel().0, &kernel().1)
                .unwrap_err(),
        );
        assert_eq!(
            fsl_package_read::internal::read::wire_graph_build_count(),
            0
        );
        assert!(input
            .model_test_preparation
            .lock()
            .unwrap()
            .entries
            .is_empty());
        assert!(budget.lock().unwrap().visit_denial().is_some());
    });
}

fn imported_late_callable() -> (fsl_package_base::CheckedPackage, NodeKey) {
    use fsl_semantics::library::{ImportView, LibraryName, LibraryPackage};
    let checked = |name: &str, body: &str, imports| {
        let source = format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{body}");
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("test", name),
            "library.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        fsl_semantics::check::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            name.to_owned(),
            fsl_forms::build_unit(&parsed).unwrap(),
            Vec::new(),
            imports,
            &kernel().0,
            &kernel().1,
        )
        .unwrap()
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .unwrap()
    };
    let mut body = String::new();
    for index in 0..32 {
        body.push_str(&format!(
            "function Earlier{index} using v(x: Int[0,2]): Boolean pure {{ x >= 0 }}\n"
        ));
    }
    body.push_str("function Target using v(x: Int[0,2]): Boolean pure { x >= 0 }\n");
    let graph = checked("lib", &body, Vec::new());
    let selected = graph.function_identity("Target").unwrap();
    let library = LibraryName::new("lib").unwrap();
    let view = LibraryPackage {
        library: library.clone(),
        imports: Vec::new(),
        exports: vec![("Target".to_owned(), selected.clone())],
        model_correspondence: Vec::new(),
    };
    let dependency = std::sync::Arc::new(fsl_package_base::CheckedPackage::link(graph));
    let imported = fsl_semantics::check::AdmittedImport {
        identity: library.clone(),
        view: ImportView::of(&view, &kernel().0, &kernel().1).unwrap(),
        graph: dependency.shared_graph(),
    };
    let root = checked("fixture", "import \"lib\" as l;\nfunction Wrapper using v(x: Int[0,2]): Boolean pure { l::Target(x) }\n", vec![imported]);
    let package = fsl_package::link_with(
        root,
        vec![fsl_package::Import {
            identity: library,
            package: dependency,
        }],
        fsl_package::EmitLimits::fixture(),
    )
    .unwrap();
    (package, selected)
}

#[trace("FR-752-AC-26")]
#[test]
fn imported_late_callable_reuses_authenticated_owner_after_validation() {
    let (package, identity) = imported_late_callable();
    let complete = with_package_callable(
        u64::MAX,
        &package,
        identity.clone(),
        |input, request, budget| {
            let selected = select(&input, &request, &kernel().0, &kernel().1).unwrap();
            assert!(matches!(&selected, Selection::Value { owner, .. } if *owner > 0));
            let Selection::Value {
                owner, function, ..
            } = &selected
            else {
                unreachable!()
            };
            let declaring = std::iter::once(input.package())
                .chain(input.package().dependency_views())
                .nth(*owner)
                .unwrap();
            assert_eq!(declaring.package().name(), "lib");
            let row = declaring
                .package()
                .resolved_graph()
                .nodes
                .iter()
                .position(|candidate| candidate.node_id == function.node)
                .unwrap();
            assert!(
                row > 32,
                "the fixture must actually select a late imported row, got {row}"
            );
            fsl_package_read::internal::read::reset_wire_graph_build_count();
            input
                .prepare_selected_model_based_target(&request, &selected, &kernel().0, &kernel().1)
                .unwrap();
            assert_eq!(
                fsl_package_read::internal::read::wire_graph_build_count(),
                0
            );
            assert_eq!(
                input.model_test_preparation.lock().unwrap().entries.len(),
                1
            );
            let paid = budget.lock().unwrap().visits();
            paid
        },
    );
    with_package_callable(
        complete - 1,
        &package,
        identity.clone(),
        |input, request, budget| {
            let selected = select(&input, &request, &kernel().0, &kernel().1).unwrap();
            fsl_package_read::internal::read::reset_wire_graph_build_count();
            native_denial(
                input
                    .prepare_selected_model_based_target(
                        &request,
                        &selected,
                        &kernel().0,
                        &kernel().1,
                    )
                    .unwrap_err(),
            );
            assert_eq!(
                fsl_package_read::internal::read::wire_graph_build_count(),
                0
            );
            assert!(input
                .model_test_preparation
                .lock()
                .unwrap()
                .entries
                .is_empty());
            assert!(budget.lock().unwrap().visit_denial().is_some());
        },
    );
    with_package_callable(u64::MAX, &package, identity, |input, request, budget| {
        let selected = select(&input, &request, &kernel().0, &kernel().1).unwrap();
        let paid = budget.lock().unwrap().visits();
        fsl_package_read::internal::read::reset_wire_graph_build_count();
        budget
            .lock()
            .unwrap()
            .bounds()
            .cancel()
            .cancel(filament_exact::CancelCause::Deadline);
        let ModelBasedTestError::PackageValueInput { failure, .. } = input
            .prepare_selected_model_based_target(&request, &selected, &kernel().0, &kernel().1)
            .unwrap_err()
        else {
            panic!("the late original cancellation retains its preparation owner");
        };
        let super::super::super::PendingPackageForm::Preparation(original) = failure.as_ref()
        else {
            panic!("cancellation must not become an authorization miss");
        };
        assert_eq!(
            original.stop(),
            Some(&filament_exact::Stop::Cancelled {
                cause: filament_exact::CancelCause::Deadline
            })
        );
        assert_eq!(
            fsl_package_read::internal::read::wire_graph_build_count(),
            0
        );
        assert!(input
            .model_test_preparation
            .lock()
            .unwrap()
            .entries
            .is_empty());
        assert_eq!(budget.lock().unwrap().visits(), paid);
    });
}

fn with_callable<T>(
    visits: u64,
    run: impl FnOnce(
        super::super::super::PackageModelInput<'_>,
        ModelBasedTestRequest<'_>,
        std::sync::Arc<std::sync::Mutex<NativeJoinBudget>>,
    ) -> T,
) -> T {
    with_callable_source(
        visits,
        "function Target using v(x: Int[0,2]): Boolean pure { x >= 0 }\n",
        run,
    )
}

fn with_callable_source<T>(
    visits: u64,
    declarations: &str,
    run: impl FnOnce(
        super::super::super::PackageModelInput<'_>,
        ModelBasedTestRequest<'_>,
        std::sync::Arc<std::sync::Mutex<NativeJoinBudget>>,
    ) -> T,
) -> T {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{declarations}"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "prepared-authority"),
        "prepared.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    let declarations = fsl_semantics::check::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        fsl_forms::build_unit(&parsed).unwrap(),
        Vec::new(),
        Vec::new(),
        &kernel().0,
        &kernel().1,
    )
    .unwrap();
    let package = fsl_package_base::CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    let identity = package
        .checker_record()
        .function_identity("Target")
        .unwrap();
    with_package_callable(visits, &package, identity, run)
}

fn with_package_callable<T>(
    visits: u64,
    package: &fsl_package_base::CheckedPackage,
    identity: NodeKey,
    run: impl FnOnce(
        super::super::super::PackageModelInput<'_>,
        ModelBasedTestRequest<'_>,
        std::sync::Arc<std::sync::Mutex<NativeJoinBudget>>,
    ) -> T,
) -> T {
    let emit = fsl_package_base::EmitLimits::fixture();
    let emission = fsl_package::emit(&package, &fsl_package::EmitRequest::original(emit)).unwrap();
    let domains =
        fsl_model_intake::package_input(std::iter::empty::<&[u8]>(), &kernel().0, &kernel().1)
            .unwrap();
    let read = fsl_package::read_evaluation_emission(
        &package,
        &emission,
        fsl_semantics::library::LibraryName::new("fixture").unwrap(),
        &domains,
        fsl_package::V2ReadLimits::fixture(),
        emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .unwrap();
    let mut budget = NativeJoinBudget::new(visits, u64::MAX);
    let supply = fsl_package::source_supply(&read, &mut budget).unwrap();
    let bare = supply.bare(&read, &mut budget).unwrap();
    let input = super::super::super::PackageModelInput::of_item_inputs_cancellable(
        &bare,
        None,
        &[],
        &domains,
        Default::default(),
        &mut budget,
    )
    .unwrap();
    let budget = std::sync::Arc::new(std::sync::Mutex::new(budget));
    let input =
        input.with_reference_budget(std::sync::Arc::clone(&budget), IdentityLimits::default());
    let request = ModelBasedTestRequest {
        clause: Some(identity),
        profile: filament_semantic_value::selection::DefinitionRef::new(
            "agent-ix",
            "filament.simulation.sampler/v1",
        )
        .unwrap(),
        seed: 7,
        max_cases: 1,
        max_trace_length: None,
        max_steps: u64::MAX,
        max_value_bits: None,
        subject: None,
        expansion: super::super::super::ExpansionLimits {
            max_candidates: 100,
        },
        normalization: Default::default(),
        observation: Default::default(),
        emit,
        exploration: Default::default(),
        position_limit: 100,
    };
    run(input, request, budget)
}

#[trace("FR-752-AC-26", "FR-753-AC-11")]
#[test]
fn stopped_literal_helper_preparation_publishes_no_private_authorization() {
    for declarations in [
        "function Piece using v(x: Int[0,1]): Text[0,8; nfc] pure { if x = 0 then Text(\"é\") else Text(\"b\") }\nfunction Consume using v(t: Text[0,8; nfc], x: Int[0,1]): Boolean pure { x = 0 }\nfunction Target using v(x: Int[0,1]): Boolean pure { Consume(Piece(x), x) }\n",
        "function Piece using v(x: Int[0,1]): JsonObject pure { if x = 0 then JsonObject(\"1.5\") else JsonObject(\"1e+30\") }\nfunction Consume using v(t: JsonObject, x: Int[0,1]): Boolean pure { x = 0 }\nfunction Target using v(x: Int[0,1]): Boolean pure { Consume(Piece(x), x) }\n",
    ] {
        let complete = with_callable_source(u64::MAX, declarations, |input, request, budget| {
            input.prepare_model_based_target(&request, &kernel().0, &kernel().1).unwrap();
            assert_eq!(input.model_test_preparation.lock().unwrap().entries.len(), 1);
            let paid = budget.lock().unwrap().visits();
            paid
        });
        with_callable_source(complete - 1, declarations, |input, request, budget| {
            native_denial(input.prepare_model_based_target(&request, &kernel().0, &kernel().1).unwrap_err());
            assert!(
                input.model_test_preparation.lock().unwrap().entries.is_empty(),
                "an actual failed literal preparation must not publish its tuple"
            );
            assert!(budget.lock().unwrap().visit_denial().is_some());
        });
    }
}

fn native_denial(error: ModelBasedTestError) {
    let ModelBasedTestError::PackageValueInput { failure, .. } = error else {
        panic!("a stopped preparation is not a completed authority miss: {error:?}");
    };
    let super::super::super::PendingPackageForm::Preparation(failure) = *failure else {
        panic!("the actual native preparation owner survives: {failure:?}");
    };
    assert!(
        failure.stop().is_some(),
        "the visit bound is the original native stop: {failure:?}"
    );
}

#[trace("FR-752-AC-25", "FR-752-AC-26")]
#[test]
fn stopped_preparation_and_consuming_lookup_leave_no_private_authorization() {
    let complete = with_callable(u64::MAX, |input, request, budget| {
        input
            .prepare_model_based_target(&request, &kernel().0, &kernel().1)
            .unwrap();
        assert_eq!(
            input.model_test_preparation.lock().unwrap().entries.len(),
            1
        );
        let paid = budget.lock().unwrap().visits();
        paid
    });
    with_callable(complete - 1, |input, request, _| {
        native_denial(
            input
                .prepare_model_based_target(&request, &kernel().0, &kernel().1)
                .unwrap_err(),
        );
        assert!(
            input
                .model_test_preparation
                .lock()
                .unwrap()
                .entries
                .is_empty(),
            "a failed cold preparation publishes no tuple"
        );
    });
    for consume in [false, true] {
        with_callable(complete, |input, request, budget| {
            input
                .prepare_model_based_target(&request, &kernel().0, &kernel().1)
                .unwrap();
            assert_eq!(budget.lock().unwrap().visits(), complete);
            let selected = select(&input, &request, &kernel().0, &kernel().1).unwrap();
            let error = if consume {
                input
                    .prepared_model_based_target(&request, &selected, &kernel().0, &kernel().1)
                    .err()
                    .unwrap()
            } else {
                input
                    .prepare_model_based_target(&request, &kernel().0, &kernel().1)
                    .unwrap_err()
            };
            native_denial(error);
            assert!(
                input
                    .model_test_preparation
                    .lock()
                    .unwrap()
                    .entries
                    .is_empty(),
                "a stopped lookup cannot leave an older successful tuple authorized"
            );
        });
    }
}
