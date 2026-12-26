// SPDX-License-Identifier: AGPL-3.0-or-later
//! UE-6, exact probabilistic route: `inc`'s precondition has no value at the
//! reachable state `v = 1`. ADR-018 UE-6: no claim over the subject is
//! proved or accepted, even one decided before that state.

use filament_exact::Cancel;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::RequestIndex;
use fsl_replay::{
    CertificationPolicy, InconclusiveCause, ModelCheckLimits, TerminalValue, UndefinedLocus,
};
use ix_trace_rs::trace;

use crate::prob_world::{self, World};

fn world(claim: &str) -> World {
    let mut model = prob_world::undetermined(claim);
    model.body = format!(
        "function undefined_remainder using vc(x: Integer): Integer pure {{ 6 mod x }}\n\
         pre CanInc using vc on M::Cell::inc {{ undefined_remainder(1 - self.v) >= 0 }}\n\
         post Inc using vc on M::Cell::inc {{ self.v - pre(self.v) = 1 }}\n\
         workload Even on M {{ weight Cell::inc = 1; }}\n{claim}"
    );
    World::new_with_mode(&model, CheckMode::Kernel)
}

fn record(world: &World, name: &str) -> fsl_analyze::analyze::AnalyzeRecord {
    let engines = Engines::fsl().expect("engines");
    let analysis_request = world.request(name, ModelCheckLimits::default());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item =
        exact_probabilistic_item(RequestIndex::new(0), analysis_request, output_limits.value);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = crate::route::TestRoot::new();
    analyze_items(
        &engines,
        vec![item],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .into_iter()
    .next()
    .expect("a record")
}

/// The claim refutes with the contract conjunction `CanInc` that has no
/// value at the reachable state (ADR-018 UE-6): never proved or witnessed.
fn refutes_at(world: &World, name: &str, locus: impl Fn(&UndefinedLocus) -> bool) {
    let record = record(world, name);
    let value = record.terminal().map(|terminal| terminal.value());
    assert!(
        matches!(value, Some(TerminalValue::Refuted)),
        "UE-6: refuted"
    );
    let spelled = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap_or_else(|| panic!("a counterexample: {:?}", record.settlement));
    let undefined = spelled
        .found
        .undefined()
        .expect("the reproduced witness is an undefined path");
    assert!(
        locus(&undefined.evaluation.site.locus),
        "UE-6: the evaluation names the clause: {:?}",
        undefined.evaluation.site.locus
    );
}

fn refutes(world: &World, name: &str) {
    refutes_at(
        world,
        name,
        |locus| matches!(locus, UndefinedLocus::Contract(clause) if clause == "CanInc"),
    );
}

#[trace("FR-196-AC-21")]
#[test]
fn ue6_exact_scheduler_reach_at_start() {
    refutes(
        &world(
            "probabilistic P using inf on M over (c: M::Cell) under every scheduler on origin \
             { probability >= 0.99 [ eventually holds(c.v = 0) ] }\n",
        ),
        "P",
    );
}

#[trace("FR-196-AC-21")]
#[test]
fn ue6_exact_workload_reach_at_start() {
    refutes(
        &world(
            "probabilistic P using inf on M over (c: M::Cell) under Even on origin \
             { probability >= 0.99 [ eventually holds(c.v = 0) ] }\n",
        ),
        "P",
    );
}

#[trace("FR-196-AC-21")]
#[test]
fn ue6_exact_workload_reach_at_the_state() {
    refutes(
        &world(
            "probabilistic P using inf on M over (c: M::Cell) under Even on origin \
             { probability >= 0.99 [ eventually holds(c.v = 1) ] }\n",
        ),
        "P",
    );
}

/// The atom `undefined_remainder(c.v) >= 0` has no value at position 0 (`v = 0`),
/// which `always[0,0]` reads.
#[trace("FR-196-AC-21")]
#[test]
fn ue6_exact_atom_undefined_at_position_zero() {
    refutes_at(
        &world(
            "probabilistic P using ev on M over (c: M::Cell) under Even on origin \
             { probability >= 0.99 [ always[0,0] holds(undefined_remainder(c.v) >= 0) ] }\n",
        ),
        "P",
        |locus| matches!(locus, UndefinedLocus::Atom(_)),
    );
}

/// A claim whose form reads only position 0 never reads the guard that is
/// undefined at position 1 (ADR-018 UE-1, ADR-028 XV-8): it stays proved.
#[trace("FR-196-AC-21")]
#[test]
fn ue6_exact_form_reading_only_position_zero_stays_proved() {
    let record = record(
        &world(
            "probabilistic P using ev on M over (c: M::Cell) under Even on origin \
             { probability >= 0.99 [ always[0,0] holds(c.v >= 0) ] }\n",
        ),
        "P",
    );
    let value = record.terminal().map(|terminal| terminal.value());
    assert!(
        matches!(value, Some(TerminalValue::Proved { .. })),
        "{value:?}"
    );
}

/// A bounded event that decides at position 0 still reads the guard of
/// position 1 when its horizon reaches it (ADR-028 XV-8): `eventually[0,2]`
/// refutes.
#[trace("FR-196-AC-21")]
#[test]
fn ue6_exact_bounded_event_reads_to_its_horizon() {
    refutes(
        &world(
            "probabilistic P using ev on M over (c: M::Cell) under Even on origin \
             { probability >= 0.99 [ eventually[0,2] holds(c.v = 0) ] }\n",
        ),
        "P",
    );
}

/// The horizon boundary: `eventually[0,1]` reads positions 0 and 1 but not
/// the guard that expands position 1, so it stays proved.
#[trace("FR-196-AC-21")]
#[test]
fn ue6_exact_bounded_event_stops_at_its_horizon() {
    let record = record(
        &world(
            "probabilistic P using ev on M over (c: M::Cell) under Even on origin \
             { probability >= 0.99 [ eventually[0,1] holds(c.v = 0) ] }\n",
        ),
        "P",
    );
    let value = record.terminal().map(|terminal| terminal.value());
    assert!(
        matches!(value, Some(TerminalValue::Proved { .. })),
        "{value:?}"
    );
}

/// The Cell model whose `inc` precondition is refused, not undefined, at the
/// reachable state `v = 1`: the kernel refuses `convert<Int[0,9]>(10)`.
fn refused_world(claim: &str) -> World {
    let mut model = prob_world::undetermined(claim);
    model.body = format!(
        "function refused_pick using vc(x: Integer): Int[0,9] pure {{ convert<Int[0,9]>(x) }}\n\
         pre CanInc using vc on M::Cell::inc {{ refused_pick(9 + self.v) >= 0 }}\n\
         post Inc using vc on M::Cell::inc {{ self.v - pre(self.v) = 1 }}\n\
         workload Even on M {{ weight Cell::inc = 1; }}\n{claim}"
    );
    World::new_with_mode(&model, CheckMode::Kernel)
}

fn settles_undecided_successor(claim: &str) {
    let record = record(&refused_world(claim), "P");
    let value = record.terminal().map(|terminal| terminal.value());
    assert!(
        matches!(
            value,
            Some(TerminalValue::Inconclusive(
                InconclusiveCause::UndecidedSuccessor
            ))
        ),
        "a refused conjunction is not undefined: {value:?}"
    );
}

/// FR-196-AC-21, refused clause, under a workload: the claim is decided at
/// the start, the refused guard at `v = 1` is read, and the item settles
/// `UndecidedSuccessor`, not refuted.
#[trace("FR-196-AC-21")]
#[test]
fn ue6_exact_refused_guard_workload_reach_at_start() {
    settles_undecided_successor(
        "probabilistic P using inf on M over (c: M::Cell) under Even on origin \
         { probability >= 0.99 [ eventually holds(c.v = 0) ] }\n",
    );
}

/// FR-196-AC-21, refused clause, under a workload, claim decided at the
/// refused state itself.
#[trace("FR-196-AC-21")]
#[test]
fn ue6_exact_refused_guard_workload_reach_at_the_state() {
    settles_undecided_successor(
        "probabilistic P using inf on M over (c: M::Cell) under Even on origin \
         { probability >= 0.99 [ eventually holds(c.v = 1) ] }\n",
    );
}

/// FR-196-AC-21, refused clause, under every scheduler: the claim is decided
/// at the start, the sweep reads only undefined conjunctions, so the refused
/// guard leaves the item Proved.
#[trace("FR-196-AC-21")]
#[test]
fn ue6_exact_refused_guard_every_scheduler_stays_proved() {
    let record = record(
        &refused_world(
            "probabilistic P using inf on M over (c: M::Cell) under every scheduler on origin \
             { probability >= 0.99 [ eventually holds(c.v = 0) ] }\n",
        ),
        "P",
    );
    let value = record.terminal().map(|terminal| terminal.value());
    assert!(
        matches!(value, Some(TerminalValue::Proved { .. })),
        "{value:?}"
    );
}

/// FR-196-AC-21: each form that reads past decided control expands the state
/// at position 1 and retains the undefined precondition as its path.
#[trace("FR-196-AC-21")]
#[test]
fn the_sweep_past_decided_control_keeps_its_undefined_path() {
    use fsl_analyze::exact_probabilistic::build_product;
    use fsl_analyze::exact_probabilistic::{ProbBuild, UndefinedRead};
    let claims = [
        "probabilistic P using inf on M over (c: M::Cell) under every scheduler on origin \
         { probability >= 0.99 [ eventually holds(c.v = 0) ] }\n",
        "probabilistic P using inf on M over (c: M::Cell) under Even on origin \
         { probability >= 0.99 [ eventually holds(c.v = 1) ] }\n",
        "probabilistic P using ev on M over (c: M::Cell) under Even on origin \
         { probability >= 0.99 [ eventually[0,2] holds(c.v = 0) ] }\n",
    ];
    for claim in claims {
        let world = world(claim);
        let build = build_product(
            world.request("P", ModelCheckLimits::default()),
            &crate::prob_world::item_exec(
                &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            ),
            &Cancel::new(),
            crate::prob_world::native_operations::NativeProbabilityOperations,
        )
        .unwrap_or_else(|refusal| panic!("{refusal:?}"));
        let ProbBuild::Undefined(path) = build else {
            panic!("an undefined precondition ends the build: {build:?}");
        };
        assert_eq!(path.position, 1, "the contract is read at v = 1");
        let UndefinedRead::Contract(contract) = path.read else {
            panic!("the undefined read is the model contract: {:?}", path.read);
        };
        assert_eq!(contract.clause, "CanInc");
        assert!(
            contract.guard_of.is_some(),
            "the clause guards a transition"
        );
        assert_eq!(path.steps.len(), 1);
        let unit = fsl_replay_base::test_support::fixture_rational(1, 1);
        assert_eq!(path.probability.as_ref(), &unit);
        assert_eq!(path.steps[0].probability.as_ref(), &unit);
        assert_eq!(
            path.cause,
            UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
        );
    }
}
