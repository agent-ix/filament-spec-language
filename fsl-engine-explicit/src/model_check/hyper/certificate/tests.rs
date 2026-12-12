// SPDX-License-Identifier: AGPL-3.0-or-later
//! `components_of` over a refinement nested 100,000 deep on a 512 KiB stack
//! (ADR-030 D-1.2, FR-356-AC-5, TC-902).

use std::collections::BTreeSet;

use filament_walk::drop_children;
use fsl_eval::fairness::{Graph, Identity, Vertex};
use ix_trace_rs::trace;

use super::{components_of, ProductStateKey, Refined, Shape};
use fsl_replay_base::proof_result::proof_certificate::ComponentWitness;

/// An analysis of one state whose refinement is another analysis.
struct Level {
    vertices: Vec<Vertex>,
    removed: BTreeSet<Identity>,
    constraints: Vec<usize>,
    sub: Vec<Level>,
}

impl Drop for Level {
    fn drop(&mut self) {
        drop_children(self, |level, out| out.append(&mut level.sub));
    }
}

impl Refined for Level {
    fn vertices(&self) -> &[Vertex] {
        &self.vertices
    }

    fn removed(&self) -> &BTreeSet<Identity> {
        &self.removed
    }

    fn outcome(&self) -> Shape<'_, Self> {
        if self.sub.is_empty() {
            Shape::Trivial
        } else {
            Shape::Strong(&self.constraints, &self.sub)
        }
    }
}

#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn components_of_a_deep_refinement_on_a_small_stack() {
    const DEPTH: usize = 100_000;
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let mut graph = Graph::new();
            let vertex = graph.add_vertex(std::iter::empty::<Identity>());
            let keys = [ProductStateKey(
                fsl_eval::simulation::StateKey::from_canonical_bytes(b"[]".to_vec()),
            )];
            let level = |sub: Vec<Level>| Level {
                vertices: vec![vertex],
                removed: BTreeSet::new(),
                constraints: vec![0],
                sub,
            };
            let mut root = level(Vec::new());
            for _ in 0..DEPTH {
                root = level(vec![root]);
            }
            let components = components_of(&graph, std::slice::from_ref(&root), &keys)
                .expect("the components list");
            let mut depth = 0;
            let mut at = &components;
            while let [only] = at.as_slice() {
                depth += 1;
                match &only.witness {
                    ComponentWitness::UnfairStrong { sub, .. } => at = sub,
                    _ => break,
                }
            }
            assert_eq!(depth, DEPTH + 1);
        })
        .expect("the thread starts")
        .join()
        .expect("the walk does not overflow the stack");
}
