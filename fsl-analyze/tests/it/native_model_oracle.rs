// SPDX-License-Identifier: AGPL-3.0-or-later
//! A checked finite model must give the same EN-1 result through the JIT route.

use filament_checked::model::temporal::FormulaNodeId;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::{model::ModelSimState, ExplorationLimits};
use fsl_eval::temporal::AtomReading;
use fsl_replay::{ModelCheckItem, ModelCheckLimits};
use fsl_route::reductions::Reductions;
use ix_trace_rs::trace;

use crate::graph_world::{Field, Model, Object, Operation, World};
use crate::route::TestRoot;

struct CounterZeroLetters<'a> {
    world: &'a crate::graph_world::World,
}

impl ModelLetters for CounterZeroLetters<'_> {
    crate::letters::unguarded!();

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(if self.world.value(state, &instance.key, "f0") == 0 {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::letters::Reads {
        crate::letters::unread()
    }
}

fn outcome(
    world: &World,
    compiled: bool,
    workers: usize,
    limits: ModelCheckLimits,
) -> fsl_replay::ModelCheckOutcome {
    let mut subject = world.subject(&["x"]);
    if compiled {
        subject.simulation.input = subject
            .simulation
            .input
            .clone()
            .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    }
    let letters = CounterZeroLetters { world };
    check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject,
            workers,
            temporal_clock_selections: &[],
            item: ModelCheckItem::Clause {
                clause: world.package.checked().temporal_clauses()[0].clause(),
                letters: &letters,
            },
            max_depth: None,
            limits,
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the checked finite model produces a model-check result")
}

#[test]
#[trace("FR-1070-AC-1")]
fn compiled_small_counter_grid_matches_reference_across_workers_and_budget_stop() {
    let model = Model {
        package: "test/native-compiled-toggle",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
        "temporal NativeOracle using t over (c: M::Cell) on origin { always holds(c.f0 = 0) }\n",
    );
    let profile = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
    let cell: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let world = World::with_profiles(model, profile, body, &[&cell]);
    let scenarios = [
        ("complete", ModelCheckLimits::default()),
        (
            "transition budget stop",
            ModelCheckLimits {
                limits: ExplorationLimits::default().with_max_transitions(0),
                ..ModelCheckLimits::default()
            },
        ),
    ];
    for (scenario, limits) in scenarios {
        let reference = outcome(&world, false, 1, limits);
        for workers in [1, 2, 4] {
            let compiled = outcome(&world, true, workers, limits);
            assert_eq!(
                format!("{compiled:?}"),
                format!("{reference:?}"),
                "compiled result, counterexample, and stops match EN-1 reference for {scenario} with {workers} worker(s)"
            );
        }
    }
}

#[trace("FR-1070-AC-4")]
#[test]
fn liveness_request_outside_native_capability_routes_to_the_reference_explorer() {
    let model = Model {
        package: "test/native-liveness-fallback",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { true }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
        "temporal NativeOracle using t over (c: M::Cell) on origin { eventually holds(c.f0 = 1) }\n",
    );
    let profile = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
    let cell: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let world = World::with_profiles(model, profile, body, &[&cell]);
    let reference = outcome(&world, false, 1, ModelCheckLimits::default());
    let compiled = outcome(&world, true, 1, ModelCheckLimits::default());
    assert_eq!(
        format!("{compiled:?}"),
        format!("{reference:?}"),
        "a liveness request outside the native capability uses exact EN-1 reference behavior"
    );
}
