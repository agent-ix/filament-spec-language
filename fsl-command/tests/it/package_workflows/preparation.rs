// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct users of the single tester must retain selected preparation authority.

use super::*;
#[path = "preparation/declaring_indices.rs"]
mod declaring_indices;
use fsl_eval::simulation::model::{ModelBasedTestInput, ModelBasedTestRequest, PackageModelInput};
use fsl_replay_base::test_support::{fixture_origin, FixtureContext};

pub(super) fn with_input<T>(
    root: &Path,
    run: impl FnOnce(&PackageModelInput<'_>, &fsl_analyze::analyze::AnalyzeLimits) -> T,
) -> T {
    let compiled = fsl_command::checked_handoff::compile(&root.join("handoff")).unwrap();
    let package = compiled.checked();
    let emit = compiled.emit_limits();
    let graph = package.checker_record();
    let clocks: Vec<_> = graph
        .temporal_clause_facts()
        .iter()
        .map(|clause| {
            fsl_package::temporal_clock_selection(
                graph.source().clone(),
                clause.span(),
                filament_contract_model::ClockConfiguration::EventPosition {
                    sequence_authority: "model-steps".into(),
                },
            )
        })
        .collect();
    let emission = fsl_package::emit(
        package,
        &fsl_package::EmitRequest {
            temporal_selections: (!clocks.is_empty()).then_some(clocks.as_slice()),
            ..fsl_package::EmitRequest::original(emit)
        },
    )
    .unwrap();
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let read = fsl_package::read_evaluation_emission(
        package,
        &emission,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).unwrap(),
        compiled.packages(),
        limits,
        emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .unwrap();
    let context = FixtureContext::new();
    let supply = fsl_package::source_supply(&read, context.bounds(), context.storage())
        .expect("the source witness supply admits");
    let bare = supply
        .bare(&read, context.bounds(), context.storage())
        .unwrap();
    let analyze = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let owner = PackageModelInput::of_item_inputs_cancellable(
        &bare,
        None,
        &[],
        compiled.packages(),
        analyze.subject.normalization,
        context.bounds(),
        context.storage(),
    )
    .unwrap()
    .with_reference_budget(
        std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
            context.bounds(),
            context.storage(),
        )),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    run(&owner, &analyze)
}

fn request(
    identity: filament_exact::NodeKey,
    limits: &fsl_analyze::analyze::AnalyzeLimits,
) -> ModelBasedTestRequest<'static> {
    ModelBasedTestRequest {
        clause: Some(identity),
        profile: filament_semantic_value::selection::DefinitionRef::new(
            "agent-ix",
            "filament.simulation.sampler/v1",
        )
        .unwrap(),
        seed: 7,
        max_cases: 20,
        max_trace_length: None,
        max_steps: limits.simulation.max_steps,
        max_value_bits: None,
        subject: None,
        expansion: limits.subject.expansion,
        normalization: limits.subject.normalization,
        observation: limits.subject.observation,
        emit: limits.subject.emit,
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        position_limit: limits.position_limit,
    }
}

#[trace("FR-752-AC-25")]
#[test]
fn direct_package_library_calls_require_the_exact_complete_preparation() {
    let directory = super::controls::library_fixture();
    let root = directory.path();
    let document: Value = serde_json::from_slice(
        &std::fs::read(root.join("handoff/verification-plans/0.json")).unwrap(),
    )
    .unwrap();
    let identity: filament_contract_model::CheckedNodeId =
        serde_json::from_value(document["nodes"][0]["claim"]["node"].clone()).unwrap();
    let context = FixtureContext::new();
    let identity =
        fsl_package::wire_id::structural_key(&identity, context.bounds(), context.storage())
            .expect("the plan claim has a structural key");
    with_input(root, |owner, limits| {
        let request = request(identity, limits);
        let mut ctx = fsl_replay_spine::route::route_ctx(
            context.bounds(),
            filament_eval::StorageLimits::default(),
        );
        let run = |request, ctx: &mut fsl_eval::context::EvalContext<'_>| {
            fsl_eval::simulation::model::run_model_based_test(
                ModelBasedTestInput::Package(owner),
                request,
                &fsl_eval::simulation::model::NativeAdmission,
                ctx,
            )
        };
        let missing = run(&request, &mut ctx).unwrap_err();
        let fsl_eval::simulation::model::ModelBasedTestError::RequestRefused(missing) = missing
        else {
            panic!("bypassing preparation is the typed package request refusal");
        };
        assert_eq!(
            (missing.member, missing.code, missing.cause),
            ("package", "invalid_model_binding", "malformed-declaration")
        );
        owner
            .prepare_model_based_target(&request, ctx.bounds(), ctx.builder())
            .expect("the exact model target prepares");
        let tested = run(&request, &mut ctx).unwrap();
        assert_eq!(tested.counts.generated, 20);
        assert_eq!(tested.clause_node, request.clause);
        use fsl_package::AnalysisView;
        let library = owner
            .package()
            .dependency_views()
            .iter()
            .find(|view| view.package().name() == "lib")
            .unwrap();
        let function = library.value_function("Other").unwrap();
        let mut other = request.clone();
        other.clause = library
            .node_key(&function.node, ctx.bounds(), ctx.builder())
            .expect("the imported function key read completes");
        let mismatched = run(&other, &mut ctx).unwrap_err();
        let fsl_eval::simulation::model::ModelBasedTestError::RequestRefused(mismatched) =
            mismatched
        else {
            panic!("preparing another target is the typed package request refusal");
        };
        assert_eq!(
            (mismatched.member, mismatched.code, mismatched.cause),
            ("package", "invalid_model_binding", "malformed-declaration")
        );
    });
}

#[trace("FR-753-AC-8", "FR-752-AC-26")]
#[test]
fn imported_callable_facts_keep_the_declaring_document_and_exact_occurrence() {
    use fsl_package::AnalysisView;
    let directory = super::controls::library_fixture();
    with_input(directory.path(), |owner, _| {
        let context = FixtureContext::new();
        let (bounds, storage) = (context.bounds(), context.storage());
        let app = owner.package();
        let library = app
            .dependency_views()
            .iter()
            .find(|view| view.package().name() == "lib")
            .unwrap();
        let function = library.value_function("Nonneg").unwrap();
        let expected = library
            .node_key(&function.node, bounds, storage)
            .expect("the function key read completes")
            .expect("the imported function has a key");
        assert_eq!(
            owner
                .prepare_node_key(library, &function.node, bounds, storage)
                .expect("the imported function key prepares"),
            expected
        );
        let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
            expected,
            fixture_origin(
                function.declaration.role.as_wire(),
                function.declaration.ordinal,
            ),
        );
        let parameters = owner
            .value_parameters_for(library, &function, &occurrence, bounds, storage)
            .expect("the declaration parameter read completes")
            .expect("the declared parameters are available");
        assert_eq!(parameters.len(), 1);
        assert_eq!(parameters[0].name, "q");
        let other = library.value_function("Other").unwrap();
        let other_occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
            owner
                .prepare_node_key(library, &other.node, bounds, storage)
                .expect("the other declaration key prepares"),
            fixture_origin(other.declaration.role.as_wire(), other.declaration.ordinal),
        );
        assert!(matches!(
            owner.value_parameters_for(library, &function, &other_occurrence, bounds, storage),
            Err(fsl_eval::simulation::model::PendingPackageForm::InvalidBinding)
        ));
        let mut forged = library.value_function("Nonneg").unwrap();
        forged.declaration.ordinal += 1;
        let forged_occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
            occurrence.node().clone(),
            fixture_origin(
                forged.declaration.role.as_wire(),
                forged.declaration.ordinal,
            ),
        );
        assert!(
            matches!(
                owner.value_parameters_for(library, &forged, &forged_occurrence, bounds, storage),
                Err(fsl_eval::simulation::model::PendingPackageForm::InvalidBinding)
            ),
            "matching public fields cannot invent an admitted declaration occurrence"
        );
    });
}
