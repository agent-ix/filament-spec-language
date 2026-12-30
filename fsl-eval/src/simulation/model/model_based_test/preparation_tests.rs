// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private authorization inspection after real package preparation has stopped.

use super::*;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::identity_limits::IdentityLimits;
use ix_trace_rs::trace;

/// Value limits and a builder owner no fixture reaches.
fn kernel() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
    crate::test_support::context()
}

/// A preparation kernel whose handle is already cancelled: the refusal
/// outcome of a stopped preparation.
fn cancelled() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
    let (bounds, storage) = crate::test_support::context();
    bounds
        .cancel()
        .cancel(filament_exact::CancelCause::Deadline);
    (bounds, storage)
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
    with_callable_source(&declarations, |input, request| {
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
    });
    with_callable_source(&declarations, |input, request| {
        let selected = select(&input, &request, &kernel().0, &kernel().1).unwrap();
        fsl_package_read::internal::read::reset_wire_graph_build_count();
        native_denial(
            input
                .prepare_selected_model_based_target(
                    &request,
                    &selected,
                    &cancelled().0,
                    &cancelled().1,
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
    with_package_callable(&package, identity.clone(), |input, request| {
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
    });
    with_package_callable(&package, identity.clone(), |input, request| {
        let selected = select(&input, &request, &kernel().0, &kernel().1).unwrap();
        fsl_package_read::internal::read::reset_wire_graph_build_count();
        native_denial(
            input
                .prepare_selected_model_based_target(
                    &request,
                    &selected,
                    &cancelled().0,
                    &cancelled().1,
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
    });
    with_package_callable(&package, identity, |input, request| {
        let selected = select(&input, &request, &kernel().0, &kernel().1).unwrap();
        fsl_package_read::internal::read::reset_wire_graph_build_count();
        native_denial(
            input
                .prepare_selected_model_based_target(
                    &request,
                    &selected,
                    &cancelled().0,
                    &cancelled().1,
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
    });
}

fn with_callable<T>(
    run: impl FnOnce(
        super::super::super::PackageModelInput<'_>,
        ModelBasedTestRequest<'_>,
    ) -> T,
) -> T {
    with_callable_source(
        "function Target using v(x: Int[0,2]): Boolean pure { x >= 0 }\n",
        run,
    )
}

fn with_callable_source<T>(
    declarations: &str,
    run: impl FnOnce(
        super::super::super::PackageModelInput<'_>,
        ModelBasedTestRequest<'_>,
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
    with_package_callable(&package, identity, run)
}

fn with_package_callable<T>(
    package: &fsl_package_base::CheckedPackage,
    identity: NodeKey,
    run: impl FnOnce(
        super::super::super::PackageModelInput<'_>,
        ModelBasedTestRequest<'_>,
    ) -> T,
) -> T {
    let emit = fsl_package_base::EmitLimits::fixture();
    let emission = fsl_package::emit(package, &fsl_package::EmitRequest::original(emit)).unwrap();
    let domains =
        fsl_model_intake::package_input(std::iter::empty::<&[u8]>(), &kernel().0, &kernel().1)
            .unwrap();
    let read = fsl_package::read_evaluation_emission(
        package,
        &emission,
        fsl_semantics::library::LibraryName::new("fixture").unwrap(),
        &domains,
        fsl_package::V2ReadLimits::fixture(),
        emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .unwrap();
    let (bounds, storage) = kernel();
    let supply = fsl_package::source_supply(&read, &bounds, &storage).unwrap();
    let bare = supply.bare(&read, &bounds, &storage).unwrap();
    let input = super::super::super::PackageModelInput::of_item_inputs_cancellable(
        &bare,
        None,
        &[],
        &domains,
        Default::default(),
        &bounds,
        &storage,
    )
    .unwrap();
    let input = input.with_reference_budget(
        std::sync::Arc::new(crate::simulation::model::ReferenceExecution::new(&bounds, &storage)),
        IdentityLimits::default(),
    );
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
    run(input, request)
}

#[trace("FR-1074-AC-6")]
#[test]
fn guided_package_input_requires_its_original_reference_budget() {
    with_callable(|input, _request| {
        let original = input.input();
        assert!(original.package_owner().is_some());
        assert!(super::super::concrete_coverage::has_original_package_budget(&original));

        let (bounds, storage) = kernel();
        let replacement = std::sync::Arc::new(crate::simulation::model::ReferenceExecution::new(
            &bounds, &storage,
        ));
        let replaced = original
            .clone()
            .with_reference_budget(replacement, IdentityLimits::default());

        assert!(
            replaced.package_owner().is_some(),
            "the package tables still belong to the validated owner"
        );
        assert!(
            !super::super::concrete_coverage::has_original_package_budget(&replaced),
            "a substituted reference budget must not qualify the package route"
        );
    });
}

#[trace("FR-752-AC-26", "FR-753-AC-11")]
#[test]
fn stopped_literal_helper_preparation_publishes_no_private_authorization() {
    for declarations in [
        "function Piece using v(x: Int[0,1]): Text[0,8; nfc] pure { if x = 0 then Text(\"é\") else Text(\"b\") }\nfunction Consume using v(t: Text[0,8; nfc], x: Int[0,1]): Boolean pure { x = 0 }\nfunction Target using v(x: Int[0,1]): Boolean pure { Consume(Piece(x), x) }\n",
        "function Piece using v(x: Int[0,1]): JsonObject pure { if x = 0 then JsonObject(\"1.5\") else JsonObject(\"1e+30\") }\nfunction Consume using v(t: JsonObject, x: Int[0,1]): Boolean pure { x = 0 }\nfunction Target using v(x: Int[0,1]): Boolean pure { Consume(Piece(x), x) }\n",
    ] {
        with_callable_source(declarations, |input, request| {
            input.prepare_model_based_target(&request, &kernel().0, &kernel().1).unwrap();
            assert_eq!(input.model_test_preparation.lock().unwrap().entries.len(), 1);
        });
        with_callable_source(declarations, |input, request| {
            native_denial(
                input
                    .prepare_model_based_target(&request, &cancelled().0, &cancelled().1)
                    .unwrap_err(),
            );
            assert!(
                input.model_test_preparation.lock().unwrap().entries.is_empty(),
                "an actual failed literal preparation must not publish its tuple"
            );
        });
    }
}

/// A stopped preparation ends with the cancelled kernel's own stop, carried
/// by the call or by the original native preparation owner, and never as a
/// completed authority miss.
fn native_denial(error: ModelBasedTestError) {
    let stop = match error {
        ModelBasedTestError::Stopped(stop) => *stop,
        ModelBasedTestError::PackageValueInput { failure, .. } => {
            let super::super::super::PendingPackageForm::Preparation(failure) = *failure else {
                panic!("the actual native preparation owner survives: {failure:?}");
            };
            failure
                .stop()
                .cloned()
                .expect("the preparation carries its original stop")
        }
        other => panic!("a stopped preparation is not a completed authority miss: {other:?}"),
    };
    assert_eq!(
        stop,
        filament_exact::Stop::Cancelled {
            cause: filament_exact::CancelCause::Deadline
        }
    );
}

#[trace("FR-752-AC-25", "FR-752-AC-26")]
#[test]
fn stopped_preparation_and_consuming_lookup_leave_no_private_authorization() {
    with_callable(|input, request| {
        input
            .prepare_model_based_target(&request, &kernel().0, &kernel().1)
            .unwrap();
        assert_eq!(
            input.model_test_preparation.lock().unwrap().entries.len(),
            1
        );
    });
    with_callable(|input, request| {
        native_denial(
            input
                .prepare_model_based_target(&request, &cancelled().0, &cancelled().1)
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
        with_callable(|input, request| {
            input
                .prepare_model_based_target(&request, &kernel().0, &kernel().1)
                .unwrap();
            let selected = select(&input, &request, &kernel().0, &kernel().1).unwrap();
            let error = if consume {
                input
                    .prepared_model_based_target(
                        &request,
                        &selected,
                        &cancelled().0,
                        &cancelled().1,
                    )
                    .err()
                    .unwrap()
            } else {
                // The whole preparation under a stopped handle: wherever it
                // stops, selection or cached lookup, no tuple stays.
                input
                    .prepare_model_based_target(&request, &cancelled().0, &cancelled().1)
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

/// A root admission that counts its callbacks: a fault before root
/// admission reaches none.
#[derive(Default)]
struct CountAdmission(std::cell::Cell<u64>);

impl RootAdmission for CountAdmission {
    fn parameter(
        &self,
        value_type: &ValueType,
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        self.0.set(self.0.get() + 1);
        NativeAdmission.parameter(value_type, value, bounds, storage)
    }

    fn value(
        &self,
        value_type: &ValueType,
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        self.0.set(self.0.get() + 1);
        NativeAdmission.value(value_type, value, bounds, storage)
    }
}

/// FR-752-AC-25: after a genuine target is warmed, a panic while the
/// preparation cache is held poisons it; the sole-entry call then returns
/// the typed `Fault` naming the lock and the poison cause, before any root
/// admission, and never a request refusal or a panic.
#[trace("FR-752-AC-25", "FR-752-AC-26")]
#[test]
fn a_poisoned_preparation_cache_is_a_fault_before_root_admission() {
    use filament_semantic_value::catalog::{CatalogCode, Category};
    use std::panic::{catch_unwind, AssertUnwindSafe};
    with_callable(|input, request| {
        input
            .prepare_model_based_target(&request, &kernel().0, &kernel().1)
            .unwrap();
        let unwind = catch_unwind(AssertUnwindSafe(|| {
            let _held = input.model_test_preparation.lock().unwrap();
            panic!("test-induced panic while the preparation cache is held");
        }));
        assert!(unwind.is_err());
        let poison_cause = match input.model_test_preparation.lock() {
            Ok(_) => panic!("the preparation cache must be poisoned by the unwind"),
            Err(poisoned) => poisoned.to_string(),
        };
        let admission = CountAdmission::default();
        let (bounds, _) = kernel();
        let mut ctx = crate::context::EvalContext::route_root(
            &bounds,
            filament_eval::StorageLimits {
                pending_bytes: 1 << 30,
                builder_bytes: 1 << 30,
            },
            crate::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let result = catch_unwind(AssertUnwindSafe(|| {
            run_model_based_test(
                ModelBasedTestInput::Package(&input),
                &request,
                &admission,
                &mut ctx,
            )
        }))
        .expect("the sole entry returns the typed cache fault without another panic");
        let ModelBasedTestError::Fault(fault) = result.expect_err("no record is published") else {
            panic!("a poisoned preparation cache is not a request refusal");
        };
        assert_eq!(fault.stage(), "model-input");
        assert_eq!(fault.invariant(), "original-input-lock-is-available");
        assert_eq!(
            fault.catalog_code(),
            CatalogCode::new("runtime_invariant", "established-invariant-broken")
        );
        assert_eq!(fault.category(), Category::InternalFailure);
        assert!(fault
            .named()
            .iter()
            .any(|(name, value)| *name == "lock" && value == "model-based-targets"));
        assert!(fault
            .named()
            .iter()
            .any(|(name, value)| *name == "source" && value == &poison_cause));
        assert_eq!(admission.0.get(), 0, "no root admission runs");
    });
}
