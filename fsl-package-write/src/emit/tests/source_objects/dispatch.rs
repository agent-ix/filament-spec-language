// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reading fixture S's dispatch table from its wire.

use super::*;

/// The candidates of the one dispatch table whose context is `Order`'s node.
pub(super) fn order_candidates(wire: &Value) -> Vec<Value> {
    let order = nodes(wire)[source_object_node(wire, "Order")]["node_id"].clone();
    let tables = wire["checked_term_data"]["dispatch_tables"]
        .as_array()
        .expect("the package carries dispatch tables");
    let [table] = &tables
        .iter()
        .filter(|table| table["context"] == order)
        .collect::<Vec<_>>()[..]
    else {
        panic!("one dispatch table over `Order`: {tables:?}");
    };
    table["candidates"].as_array().expect("candidates").clone()
}

fn dispatch_clauses() -> CheckedPackage {
    let (bounds, storage) = crate::emit::tests::execution();
    let source = format!(
        "{HEADER}{}",
        r#"
object Order identity (total) {
  total: Int[0, 9];
  population orders;
  operation measure(): Boolean;
  operation guarded(): Boolean;
  operation tally(): Boolean;
}
body Measure using P on Order::measure() { self.total = 1 }
body Guarded using P on Order::guarded() { true }
pre Guard using P on Order::guarded { self.total = 2 }
body Tally using P on Order::tally() { true }
invariant ViaBody using P on Order at current { self.tally() and self.measure() }
invariant ViaGuard using P on Order at current { self.tally() and self.guarded() }
invariant Unrelated using P on Order at current { self.tally() }
"#
    );
    let packages = crate::emit::tests::model_input(std::iter::empty::<&[u8]>()).unwrap();
    let mut declarations =
        assemble_with_models_in(source.as_bytes(), &packages, "test:dispatch", "dispatch").unwrap();
    let pending = declarations
        .link_dispatch(Default::default(), &bounds, &storage)
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|errors| panic!("{:?}", pending.report(errors)));
    CheckedPackage::link(graph)
}

#[test]
#[trace("FR-390-AC-67", "FR-226-AC-13")]
fn dispatch_equality_precheck_precedes_a_missing_sibling_table() {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_contract_model::CheckedTerm;
    use fsl_package_read::equality_file::{EqualityWitnessRefusal as Refusal, ReadEqualityRows};
    use fsl_package_read::reader_protocol_projection::{BareWalker, UnsupportedReason};
    use fsl_package_read::{BarePackage, BareSelectionFailure, BareSupply};

    let checked = dispatch_clauses();
    let emission = emit_checked(&checked).unwrap();
    let mut document: Value = serde_json::from_slice(emission.package().bytes()).unwrap();
    let tables = document["checked_term_data"]["dispatch_tables"]
        .as_array_mut()
        .unwrap();
    tables.retain(|table| table["operation"]["operation"] != "tally");
    let limits = fsl_package_base::V2ReadLimits::fixture();
    let CheckedPackageV2ReadResult::Admitted(package) = CheckedPackageV2::read(
        &serde_json::to_vec(&document).unwrap(),
        limits.for_ir(),
        emission.evidence(),
    ) else {
        panic!("missing dispatch table is a view refusal")
    };
    let foreign_emission = emit_checked(&fixture_s_package()).unwrap();
    let CheckedPackageV2ReadResult::Admitted(other) = CheckedPackageV2::read(
        foreign_emission.package().bytes(),
        limits.for_ir(),
        foreign_emission.evidence(),
    ) else {
        panic!("source fixture S admits")
    };
    let foreign = ReadEqualityRows::of_rows(&other, vec![], vec![], vec![]);
    let empty = ReadEqualityRows::of_rows(&package, vec![], vec![], vec![]);
    let graph = fsl_package_read::internal::read::wire_graph(&package, &bounds, &storage).unwrap();
    let mut budget = limits.native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let identities = fsl_package_read::source_read::identity_rows::identity_rows(
        &emission,
        &package,
        &mut budget,
    )
    .unwrap();

    for (equality, refusal) in [
        (None, Refusal::Missing),
        (Some(&foreign), Refusal::Foreign),
        (Some(&empty), Refusal::Unknown),
    ] {
        let bare = BarePackage::new(&package)
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality,
                },
                &mut limits.native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
            )
            .unwrap();
        let (_, rows) = bare.witness_for_test().unwrap();
        let walker = BareWalker::new(
            &package,
            rows,
            bare.equality_decisions(),
            bare.exact_type_projections(),
            bare.dependency_views(),
            &bounds,
            &storage,
        )
        .unwrap();
        for name in ["ViaBody", "ViaGuard", "Unrelated"] {
            let key = checked.checked().state_clause(name).unwrap().identity();
            let failure = bare
                .project_state_clause(key, name, &bounds, &storage)
                .err()
                .expect("missing sibling");
            let expected = (name != "Unrelated").then_some(refusal);
            match expected {
                Some(cause) => assert!(
                    matches!(&failure, BareSelectionFailure::Equality(actual) if *actual == cause),
                    "{name}: {failure:?}"
                ),
                None => assert!(
                    matches!(&failure, BareSelectionFailure::Unsupported(view)
                    if matches!(view.reason(), UnsupportedReason::MissingOperationProjection { operation }
                        if operation == "filament.op.model.dispatch_call")),
                    "{name}: {failure:?}"
                ),
            }
            let clause = package
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| graph.key(&node.node_id, &bounds, &storage).unwrap() == *key)
                .unwrap();
            let CheckedTerm::Application { arguments, .. } = &clause.body else {
                panic!("clause")
            };
            let CheckedTerm::Reference { target } = &arguments[2] else {
                panic!("clause body")
            };
            assert_eq!(walker.index.equality_refusal(target), expected);
        }
    }
}
