// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::BTreeMap;

use ix_trace_rs::trace;
use serde_json::Value;

/// ADR-030: gathering a 100,000-long dependency closure runs on a 128 KiB
/// stack and holds every package of it once. A recursive walk would use one
/// frame per link.
#[trace("FR-099-AC-7", "TC-446")]
#[test]
fn a_dependency_closure_of_any_length_is_held_on_a_small_stack() {
    const LINKS: usize = 100_000;
    let chain = fsl_package_base::internal::checked_package::dependency_chain_for_test(LINKS)
        .expect("the dependency-chain fixture builds");
    let held = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn_scoped(scope, || {
                let mut held = BTreeMap::new();
                super::hold_closure(&chain, &mut held);
                held.len()
            })
            .expect("spawn a 128 KiB thread")
            .join()
            .expect("holding the closure must not overflow a 128 KiB stack")
    });
    assert_eq!(held, LINKS);
}

/// FSpec FR-447-AC-13: the facade's admitted `positive-all-families.json`
/// reads `Tank`'s bare-variable rate and reset through its hybrid reader.
#[trace("TC-1187", "FR-447-AC-13")]
#[test]
fn conformance_tank_reads_back_with_a_bare_variable_rate_and_reset() {
    use fsl_semantics::check::{
        CheckedHybridModel, CheckedMode, CheckedTransition, CompareOp, ContinuousVariable,
        HybridTerm, InitialEntry, ModeIndex, ResetConstraint, VariableClass, VariableIndex,
    };

    let envelope =
        published_json("proposals/checked-package-v2/fixtures/positive-all-families.json");
    let package = super::tests::admitted_fixture("fixtures/positive-all-families.json", &envelope)
        .expect("the positive all-families fixture is admitted");
    let (bounds, storage) = crate::term_scan::deep::limits();
    let read = super::read_hybrids(&package, 10_000, &bounds, &storage)
        .expect("the fixture reads back");
    let name = |text: &str| {
        crate::exact::identifier(text, &bounds, &storage)
            .expect("an identifier is within bounds")
            .expect("an identifier")
    };
    let [tank] = read.models.as_slice() else {
        panic!("one model: {:?}", read.models);
    };
    assert_eq!(
        tank.model,
        CheckedHybridModel {
            name: name("Tank"),
            variables: vec![
                ContinuousVariable {
                    name: name("x"),
                    class: VariableClass::Hybrid,
                },
                ContinuousVariable {
                    name: name("y"),
                    class: VariableClass::Hybrid,
                },
            ],
            initial: vec![InitialEntry {
                mode: ModeIndex::new(0),
                condition: HybridTerm::Boolean(true),
            }],
            modes: vec![CheckedMode {
                name: name("Filling"),
                invariant: HybridTerm::Boolean(true),
                rates: vec![
                    HybridTerm::Variable(VariableIndex::new(1)),
                    HybridTerm::Constant(
                        crate::exact::of_integer(&1_i64.into(), &bounds, &storage)
                            .expect("one within bounds"),
                    ),
                ],
                transitions: vec![CheckedTransition {
                    target: ModeIndex::new(0),
                    guard: HybridTerm::Boolean(true),
                    resets: vec![ResetConstraint {
                        variable: VariableIndex::new(0),
                        relation: CompareOp::Eq,
                        value: HybridTerm::Variable(VariableIndex::new(1)),
                    }],
                }],
            }],
        }
    );
    assert!(read.claims.is_empty());
}

fn published_json(path: &str) -> Value {
    let bytes = filament_specification::published_files("proposals/")
        .find_map(|(published_path, bytes)| (published_path == path).then_some(bytes))
        .unwrap_or_else(|| panic!("published FSpec file {path} exists"));
    serde_json::from_slice(bytes).unwrap_or_else(|error| panic!("{path} is JSON: {error}"))
}
