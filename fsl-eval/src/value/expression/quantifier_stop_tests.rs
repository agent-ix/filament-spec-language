// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-3019 (FR-1039-AC-14, FR-265): a `forall` that stops reports the same
//! stop, its quantifier, element, index and value path, from the admitted
//! package as from the checked source.

use filament_checked::node::NodeKind;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_package::{BarePackage, BareSupply, CheckedPackage, EmitLimits, V2ReadLimits};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{ClauseFacts, ModelSelections};
use ix_trace_rs::trace;

use super::native_allocation_tests::{observations, observations_from, test_bounds, test_context};
use super::{CheckedPackageEvaluation, QualifiedName};
use crate::simulation::model::PackageModelInput;

/// Asserts the source route's and the admitted package's stop reports equal
/// at each quantifier of the invariant `clause` of the model's clock fixture,
/// and returns whether any quantifier stopped.
fn source_and_package_stops(clause: &str, body: &str) -> bool {
    let checked = crate::test_native_clock::checked_with(&format!(
        "invariant {clause} using m on C::Call at current {{ {body} }}
         invariant {clause}Twin using m on C::Call at current {{ {body} }}"
    ));
    let package = CheckedPackage::link(checked.graph);
    let snapshots = crate::test_native_clock::snapshots();
    let bounds = test_bounds();
    let mut source_context = test_context(&bounds);
    let name =
        QualifiedName::unqualified(clause, source_context.bounds(), source_context.builder())
            .expect("declared clause name");

    let source_observations = observations(
        clause,
        &package,
        package.checked().scope().types(),
        &checked.packages,
        &snapshots,
    );
    let from_source = package
        .evaluate_clause(&name, &source_observations, &mut source_context)
        .expect("the source evaluates the clause");
    assert_eq!(from_source.completed_boolean(), Some(false), "{body}");

    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name())
            .expect("actual library name"),
        &checked.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("the package reads");
    let identities = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("identity rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
        )
        .expect("the package supplies its identities")
        .with_call_model(
            &checked.packages,
            ModelNormalizationLimits::default(),
            source_context.bounds(),
            source_context.builder(),
        )
        .expect("the call model prepares");
    let prepared = PackageModelInput::of_timed_trace(
        &bare,
        &checked.packages,
        ModelNormalizationLimits::default(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("the package's model input prepares");
    let input = prepared.input();
    let declaration = prepared
        .state_clauses()
        .iter()
        .find(|declaration| declaration.name == clause)
        .expect("the admitted declaration");
    let selected_model = bare
        .selection_of_object(&declaration.context)
        .expect("the declared context has one package owner")
        .expect("the context belongs to a selected model");
    let selected_model = input
        .model_selections
        .iter()
        .find(|selection| selection.identity == selected_model)
        .expect("the owner is a retained selection");
    let clock_declarations = bare
        .clock_declaration_table(source_context.bounds(), source_context.builder())
        .expect("the package authenticates its Clock declarations");
    let facts = ClauseFacts {
        identity: declaration.identity.clone(),
        kind: StateClauseKind::Invariant,
        context: declaration.context.clone(),
        operation: None,
        operations: crate::test_support::built(
            input
                .operations
                .checked_copy(source_context.bounds(), source_context.builder()),
        ),
        named_populations: fsl_semantics::source::state_clause_named_reads(
            package
                .checked()
                .state_clause(clause)
                .expect("checked clause"),
        ),
    };
    let package_observations = observations_from(
        clause,
        ModelSelections::new(std::slice::from_ref(selected_model), &[])
            .with_clock_declaration_table(&clock_declarations),
        input.types,
        &facts,
        &checked.packages,
        &snapshots,
    );
    let mut package_context = test_context(&bounds);
    let from_package = bare
        .evaluate_clause(&name, &package_observations, &mut package_context)
        .expect("the package evaluates the clause");
    assert_eq!(
        from_package.completed_boolean(),
        Some(false),
        "{body}: {:?}",
        from_package.evaluation.outcome
    );

    let mut pending = vec![package
        .checked()
        .state_clause(clause)
        .expect("checked clause")
        .body()
        .root()];
    let mut stopped = false;
    while let Some(node) = pending.pop() {
        if matches!(node.kind(), NodeKind::Query { .. }) {
            let source = from_source.stop(node.location());
            let admitted = from_package.stop(node.location());
            match (source, admitted) {
                (Some(source), Some(admitted)) => {
                    assert_eq!(admitted.quantifier, source.quantifier, "{body}");
                    assert_eq!(admitted.index, source.index, "{body}");
                    // The path holds no kernel value; it has no `PartialEq`.
                    assert_eq!(
                        format!("{:?}", admitted.value_path),
                        format!("{:?}", source.value_path),
                        "{body}"
                    );
                    // A value's `Debug` names only its kind.
                    let storage = filament_exact::StorageBudget::new(
                        filament_exact::StorageClass::Builder,
                        1 << 30,
                    );
                    assert!(
                        matches!(
                            filament_exact::member_equal(
                                &admitted.element,
                                &source.element,
                                &bounds,
                                &storage,
                            ),
                            filament_exact::Outcome::Completed(true)
                        ),
                        "{body}: the two routes stop at different elements"
                    );
                    stopped = true;
                }
                (None, None) => {}
                (source, admitted) => panic!("{body}: {source:?} against {admitted:?}"),
            }
        }
        pending.extend(node.children().into_iter().rev());
    }
    stopped
}

/// FR-1039-AC-14: a `forall` over a collection built in the claim stops at the
/// same element, with the same report, from the package as from the source.
#[trace("TC-3019", "FR-1039-AC-14")]
#[test]
fn a_forall_over_a_built_domain_stops_the_same_from_the_package() {
    assert!(
        source_and_package_stops(
            "Built",
            "let q: Sequence<Integer>[2, 2] = sequence[0, 5] in forall(n in q: n < 2)",
        ),
        "the source route stops at its counterexample"
    );
}

/// FR-1039-AC-14: a `forall` over a named population stops at the same
/// element, with the same report, from the package as from the source.
#[trace("TC-3019", "FR-1039-AC-14")]
#[test]
fn a_forall_over_a_population_stops_the_same_from_the_package() {
    assert!(
        source_and_package_stops("Populated", "forall(c in C::calls: c.n > 1)"),
        "the source route stops at its counterexample"
    );
}
