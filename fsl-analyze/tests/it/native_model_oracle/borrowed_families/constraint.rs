// SPDX-License-Identifier: AGPL-3.0-or-later
//! A requested constraint selects one current-state clause, independently of
//! the safety property and the complete ordered findings for a child.

use crate::route::TestRoot;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{ConstraintValue, TransitionSystem};
use ix_trace_rs::trace;
use std::collections::{BTreeSet, VecDeque};

fn holds(value: ConstraintValue) -> bool {
    match value {
        ConstraintValue::Holds => true,
        ConstraintValue::Boundary => false,
        other => panic!("total comparison produced {other:?}"),
    }
}

#[test]
#[trace("FR-158-AC-1", "FR-1097-AC-10", "FR-120-AC-5")]
fn named_constraints_quantify_live_receivers_independently_of_the_selected_invariant() {
    let mut source = fsl_bench::mc::ring(2, 2, false, "");
    source.objects.reverse();
    source.body = concat!(
        "constraint Zero using v on M::Cell at current { self.v = 0 }\n",
        "post Move using v on M::Cell::step { self.v = 1 }\n",
        "invariant Safe using v on M::Cell at current { self.v <= 1 }\n",
        "constraint One using v on M::Cell at current { self.v = 1 }\n",
    )
    .into();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();

    // Both receiver choices remain enabled. Each receiver violates exactly one
    // constraint per state. Compare every ordered step finding to the source.
    super::compare(world.simulation(), "Safe", (4, 8, 8));

    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let relation = system
        .borrowed_relation(initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::from([initial.clone()]);
    let mut readings = Vec::new();
    while let Some(state) = queue.pop_front() {
        let packed = system.pack_state(&state, &ctx).unwrap().unwrap();
        if !seen.insert(packed.with_row_bytes(<[u8]>::to_vec).unwrap()) {
            continue;
        }
        let expected = ["Zero", "One"]
            .map(|name| holds(system.constraint_value(&state, name, &mut ctx).unwrap()));
        packed
            .with_row_view(|row| {
                assert!(relation.holds(row).unwrap());
                let actual = ["Zero", "One"]
                    .map(|name| holds(relation.constraint_value(row, name).unwrap()));
                assert_eq!(actual, expected);
                readings.push(actual);
                for name in ["Safe", "Move", "Missing"] {
                    assert!(system.constraint_node(name).is_none());
                    assert!(relation.constraint_value(row, name).is_err(), "{name}");
                }
            })
            .unwrap();
        let expansion = system.successors(&state, &mut ctx).unwrap();
        queue.extend(expansion.successors.into_iter().map(|(_, child)| child));
    }
    // At either mixed state both universal constraints are false.
    readings.sort_unstable();
    assert_eq!(
        readings,
        [[false, false], [false, false], [false, true], [true, false]]
    );
}
