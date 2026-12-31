// SPDX-License-Identifier: AGPL-3.0-or-later
//! A pure function's return type can impose a runtime check even when its
//! entire body is a parameter read.

use crate::graph_world::counter_kernel_world;
use crate::route::TestRoot;
use fsl_eval::simulation::model::{guard_stop, GuardStop, ModelSystem};
use fsl_eval::simulation::runtime_contract::{ActionKernel, ExpansionScratch};
use fsl_eval::simulation::{NativeParentOrdinal, TransitionSystem};
use ix_trace_rs::trace;

#[test]
#[trace("FR-1097-AC-9", "FR-187-AC-8")]
fn narrowing_a_pure_result_must_not_turn_a_refused_guard_into_a_successor() {
    // This is the UE-6 counter. Kernel checking leaves narrow(n): Int[0, 2]
    // with the runtime obligation to validate n at the call boundary.
    let world = counter_kernel_world(
        "",
        "pre Guard2 using v on C::Counter::inc { narrow(self.value + 1) >= 0 }\n\
         invariant Safe using v on C::Counter at current { self.value <= 2 }\n",
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(world.subject(&["c"]).simulation, &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let mut state = initial.clone();
    for expected in [1, 2] {
        let expansion = system.successors(&state, &mut ctx).unwrap();
        assert!(guard_stop(&expansion.findings).is_none());
        let [(_, next)] = expansion.successors.as_slice() else {
            panic!("one enabled increment before the narrowing refusal")
        };
        assert_eq!(world.value(next, "c", "value"), expected);
        state = next.clone();
    }
    let refused = system.successors(&state, &mut ctx).unwrap();
    assert!(matches!(
        guard_stop(&refused.findings),
        Some(GuardStop::Refused)
    ));
    assert!(refused.successors.is_empty());

    // The frame can be prepared independently of the partial guard. Both
    // C3 routes must keep the refusal and emit no successor at this parent.
    let interpreted = system
        .interpreted_borrowed_relation(initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    let prepared = system
        .borrowed_relation(initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    let packed = system.pack_state(&state, &ctx).unwrap().unwrap();
    let parent = NativeParentOrdinal(2);
    for relation in [&interpreted, &prepared] {
        let mut captured = super::Capture {
            relation,
            parent,
            edges: Vec::new(),
            parent_findings: Vec::new(),
        };
        let summary = packed
            .with_row_view(|row| {
                let context = relation.context(parent, row).unwrap();
                relation.expand(
                    row,
                    &context,
                    &mut ctx,
                    &mut ExpansionScratch::new(&mut []),
                    &mut captured,
                )
            })
            .unwrap()
            .unwrap();
        assert!(summary.finding);
        assert!(!summary.enabled);
        assert!(captured.edges.is_empty());
        assert!(matches!(
            guard_stop(&captured.parent_findings),
            Some(GuardStop::Refused)
        ));
    }
}
