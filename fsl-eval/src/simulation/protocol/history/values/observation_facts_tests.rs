// SPDX-License-Identifier: AGPL-3.0-or-later
//! Same original O/facts ownership and actual borrowed-root GC controls.
//! Original first-state generation is fixture setup, not funded by this test.

use super::super::admission::ProjectionStop;
use super::super::origins::LogicalOriginRetention;
use super::{BaselineRoots, NativeValues};
use filament_exact::Cancel;
use fsl_foundation::budget::DiagnosticBudget;
use ix_trace_rs::trace;

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_and_paid_first_observations_keep_their_actual_facts_roots_through_gc() {
    for ordinary in [false, true] {
        super::super::over_domain_tests::fixture("Boolean", |source, bare| {
            for mut system in [source, bare] {
                let bounds = crate::simulation::test_route::bounds();
                let mut ctx = crate::simulation::test_route::root(&bounds);
                let first = system
                    .model
                    .precheck_observation(&ctx)
                    .expect("original first-state generation succeeds")
                    .expect("actual first state");
                if ordinary {
                    system
                        .model
                        .observation_of(first, &mut ctx)
                        .expect("ordinary original walker initializes its same native O cache");
                } else {
                    assert!(system.model.prepared_precheck_context().is_none());
                    assert!(system.model.prepared_precheck_observation_facts().is_none());
                }
                let ordinary_facts = system
                    .model
                    .prepared_precheck_observation_facts()
                    .map(|facts| facts.expect("actual ordinary facts owner") as *const _);
                let owner = DiagnosticBudget::new(
                    100_000_000,
                    super::super::source_tests::LIMITS,
                    &Cancel::new(),
                );
                let mut native = NativeValues::new(&owner);
                let mut origins = LogicalOriginRetention::new(&owner);
                system.model.try_for_each_prepared_field_product(
                    &mut |units| super::super::driver::work(&owner),
                    &mut |fields| native.retain_state_fields(fields),
                    &mut |original| ProjectionStop::ObservationPreparation(fsl_semantics::model::observation::ObservationPreparationError::Native(original)),
                ).expect("actual declared and upper field backings");
                let first = system
                    .model
                    .prepared_precheck_state()
                    .expect("already generated")
                    .expect("actual first state");
                native
                    .retained
                    .retain_state_inputs(first.state())
                    .expect("original shared state parents/children");
                if let Some((indices, writes)) = first.origin_custody() {
                    origins
                        .register_indices_with_retainer(indices, writes, &mut native.retained)
                        .expect("actual original custody roots");
                }
                let mut prepared = None;
                let result = native.construct_value_with_origins(
                    &mut origins,
                    &mut |_, _, admission| {
                        prepared = Some(
                            system
                                .model
                                .prepare_native_precheck_observation_with_budget(admission),
                        );
                        Ok(None)
                    },
                    super::super::source_tests::SESSION,
                );
                assert!(
                    matches!(result, Ok(None)),
                    "real request-origin metadata constructor"
                );
                prepared
                    .expect("actual upper initializer invoked")
                    .expect("original O/facts move");
                let (state, observation) = system
                    .model
                    .prepared_precheck_context()
                    .expect("prepared")
                    .expect("native O")
                    .expect("actual state/O");
                let observation_address = observation as *const _;
                let facts = system
                    .model
                    .prepared_precheck_observation_facts()
                    .expect("O retains its exact facts owner")
                    .expect("native facts");
                if let Some(original) = ordinary_facts {
                    assert_eq!(
                        facts as *const _, original,
                        "ordinary O borrows the SAME original lower facts"
                    );
                } else {
                    assert!(
                        system
                            .model
                            .reference_model()
                            .prepared_observation_facts()
                            .is_none(),
                        "paid pair does not populate or replace the ordinary global cache"
                    );
                }
                let facts_address = facts as *const _;
                let mut nodes = Vec::new();
                facts
                    .try_for_each_node_with_work(
                        &mut |_| Ok::<_, core::convert::Infallible>(()),
                        &mut |node| {
                            nodes.push(node);
                            Ok(())
                        },
                    )
                    .expect("test borrows ORIGINAL facts roots without clones");
                assert!(!nodes.is_empty());
                for node in &nodes {
                    native
                        .retained
                        .borrowed_node(node)
                        .expect("normal same-ledger borrowed input admission");
                }
                let addresses: Vec<_> = nodes.iter().map(|node| node.package().as_ptr()).collect();
                let baseline = BaselineRoots {
                    contracts: &[],
                    references: &[],
                    enum_members: &[],
                    states: &[state.state()],
                    origin_environments: &[&observation.environment],
                    origin_indices: &[],
                    origin_writes: &[],
                    fields: &[],
                    values: &[],
                    types: &[],
                    nodes: &nodes,
                    origins: &[],
                };
                native
                    .collect(&[], &[], &baseline, &mut origins)
                    .expect("actual original two-ledger GC");
                for (node, address) in nodes.iter().zip(addresses) {
                    assert_eq!(
                        node.package().as_ptr(),
                        address,
                        "same native backing remains borrowed"
                    );
                    native
                        .retained
                        .require_origin_node(node)
                        .expect("actual facts node pin remains known after mark");
                }
                let empty = BaselineRoots {
                    contracts: &[],
                    references: &[],
                    enum_members: &[],
                    states: &[],
                    origin_environments: &[],
                    origin_indices: &[],
                    origin_writes: &[],
                    fields: &[],
                    values: &[],
                    types: &[],
                    nodes: &[],
                    origins: &[],
                };
                native
                    .collect(&[], &[], &empty, &mut origins)
                    .expect("actual original sweep without any baseline");
                for node in nodes {
                    assert!(matches!(native.retained.require_origin_node(node), Err(ProjectionStop::Fault(_))), "dead request ledger pin is released; original facts owner itself still lives");
                }
                let mut again = None;
                let result = native.construct_value_with_origins(
                    &mut origins,
                    &mut |_, _, admission| {
                        again = Some(
                            system
                                .model
                                .prepare_native_precheck_observation_with_budget(admission),
                        );
                        Ok(None)
                    },
                    super::super::source_tests::SESSION,
                );
                assert!(matches!(result, Ok(None)));
                again
                    .expect("same actual upper initializer")
                    .expect("already retained O");
                let (_, observation) = system
                    .model
                    .prepared_precheck_context()
                    .expect("prepared")
                    .expect("native O")
                    .expect("state/O");
                assert_eq!(observation as *const _, observation_address);
                assert_eq!(
                    system
                        .model
                        .prepared_precheck_observation_facts()
                        .expect("facts")
                        .expect("native facts") as *const _,
                    facts_address
                );
            }
        });
    }
}
