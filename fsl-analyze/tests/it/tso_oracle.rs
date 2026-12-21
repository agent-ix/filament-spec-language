// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-221-AC-5: compare production TSO with a separate operational model.

use std::borrow::Cow;
use std::collections::{BTreeSet, VecDeque};
use std::num::NonZeroUsize;

use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::protocol::AccessOrdering;
use fsl_eval::simulation::model::ModelSimState;
use fsl_eval::simulation::protocol::{
    Access, AccessRecord, CarriedKey, CarriedView, Chosen, FootprintStep, GatedStep, MemoryBranch,
    MemoryModel, MemoryStep, ProtocolFairness, ProtocolSystem, ReadChoice, SharedCell, ThreadPath,
    Tso, TsoComponent,
};
use fsl_eval::simulation::{Footprint, Location, SubjectSystem, TransitionSystem};
use ix_trace_rs::trace;

use crate::fill::reachable_with_workers;
use crate::litmus::sb_unit;
use crate::tso_support::{self as oracle, Op};
use crate::weak_memory::{litmus_run, register};
use crate::weak_memory_support::{counts, select, steps, Case};

const X: usize = 0;
const Y: usize = 1;

fn render(op: Op, node: &str) -> String {
    match op {
        Op::Fence => format!("fence {node} ordering seq_cst;"),
        Op::Store(location, value) | Op::LockedStore(location, value) => {
            let cell = ["X", "Y"][location];
            let value =
                ["Zero", "One", "Two", "Three"][usize::try_from(value).expect("small value")];
            let ordering = if matches!(op, Op::LockedStore(..)) {
                "seq_cst"
            } else {
                "relaxed"
            };
            format!("attempt {node} by w on M::Cell::set ordering {ordering} contracts [Is{cell}, Store{value}] as (b{node}: Boolean) {{ true }};")
        }
        Op::Load(location, register) => {
            let cell = ["X", "Y"][location];
            let n = register + 1;
            format!("attempt {node} by c on M::Core::read{n} ordering relaxed contracts [Reads{cell}{n}, Read{n}] as (b{node}: Boolean) {{ true }};")
        }
    }
}

fn case_of(program: &[Vec<Op>]) -> Case {
    let branches: Vec<_> = program
        .iter()
        .zip(["a", "b", "c", "d"])
        .map(|(ops, label)| {
            let instructions: Vec<_> = ops
                .iter()
                .enumerate()
                .map(|(index, op)| render(*op, &format!("{label}{index}")))
                .collect();
            (label, steps(&label.to_uppercase(), &instructions))
        })
        .collect();
    Case::with_three_cells(&sb_unit(&litmus_run(&branches, "")))
}

fn registers(model: &ModelSimState) -> Vec<i64> {
    ["r1", "r2", "r3", "r4"]
        .iter()
        .map(|name| register(model, "core", name))
        .collect()
}

fn compare(name: &str, program: &[Vec<Op>], expected: BTreeSet<Vec<i64>>) {
    let independent = oracle::explore(program, 2);
    assert_eq!(
        independent.outcomes, expected,
        "{name}: independent model versus hand-pinned outcomes"
    );
    let case = case_of(program);
    let selection = [select("SB::Main::Both", MemoryModelName::Tso)];
    let system = case
        .system(&selection, Tso::default())
        .expect("TSO system builds");
    let reached = reachable_with_workers(&system, NonZeroUsize::new(4).expect("four workers")).0;
    let actual = reached
        .iter()
        .filter(|state| state.steps.is_empty())
        .map(|state| registers(state.state.model()))
        .collect::<BTreeSet<_>>();
    assert_eq!(
        actual, independent.outcomes,
        "{name}: production TSO versus independent model"
    );
    let (inside, joined) = counts(&system, &reached);
    assert_eq!(
        inside, independent.states,
        "{name}: instruction/buffer states inside the parallel"
    );
    assert_eq!(
        joined,
        independent.outcomes.len(),
        "{name}: one joined state per final outcome"
    );
    if name == "SB" {
        // The model has 34 instruction/buffer states, including its four
        // terminal states. ADR-025 §10 counts those while still inside Both,
        // then counts four additional states after joining. It omits the
        // pre-fork and post-finish protocol states. Thus 34 + 4 = 38.
        assert_eq!((independent.states, inside + joined), (34, 38));
    }
}

fn pairs(values: &[[i64; 2]]) -> BTreeSet<Vec<i64>> {
    values.iter().map(|[a, b]| vec![*a, *b, 3, 3]).collect()
}

/// CACM 2010 §3.2: Examples 8-3 (SB), 8-1 (MP), 8-2 (LB),
/// 8-7 (IRIW), 8-9 (locked SB), and amd5 (MFENCE SB).
/// https://www.cl.cam.ac.uk/~pes20/weakmemory/cacm.pdf
/// The paper identifies the characteristic allowed/forbidden outcome; the
/// remaining Boolean outcomes below are pinned by elementary interleavings,
/// independently of both enumerators. IRIW forbids (1,0,1,0), where each
/// reader sees its first write but not the other reader's first write.
#[trace("TC-666", "FR-221-AC-1", "FR-221-AC-2", "FR-221-AC-4", "FR-221-AC-5")]
#[test]
fn tso_litmus_outcomes_equal_the_independent_model() {
    use Op::{Fence, Load, LockedStore, Store};
    let strong = pairs(&[[0, 1], [1, 0], [1, 1]]);
    compare(
        "SB",
        &[vec![Store(X, 1), Load(Y, 0)], vec![Store(Y, 1), Load(X, 1)]],
        pairs(&[[0, 0], [0, 1], [1, 0], [1, 1]]),
    );
    compare(
        "MP",
        &[vec![Store(X, 1), Store(Y, 1)], vec![Load(Y, 0), Load(X, 1)]],
        pairs(&[[0, 0], [0, 1], [1, 1]]),
    );
    compare(
        "LB",
        &[vec![Load(X, 0), Store(Y, 1)], vec![Load(Y, 1), Store(X, 1)]],
        pairs(&[[0, 0], [0, 1], [1, 0]]),
    );
    let iriw: BTreeSet<_> = (0..16)
        .map(|bits| (0..4).map(|n| (bits >> n) & 1).collect::<Vec<i64>>())
        .filter(|outcome| outcome != &[1, 0, 1, 0])
        .collect();
    compare(
        "IRIW",
        &[
            vec![Store(X, 1)],
            vec![Store(Y, 1)],
            vec![Load(X, 0), Load(Y, 1)],
            vec![Load(Y, 2), Load(X, 3)],
        ],
        iriw,
    );
    compare(
        "fenced SB",
        &[
            vec![Store(X, 1), Fence, Load(Y, 0)],
            vec![Store(Y, 1), Fence, Load(X, 1)],
        ],
        strong.clone(),
    );
    compare(
        "locked SB",
        &[
            vec![LockedStore(X, 1), Load(Y, 0)],
            vec![LockedStore(Y, 1), Load(X, 1)],
        ],
        strong,
    );
}

/// Exercise the actual protocol engine with only its observation seam changed.
/// The forwarding litmus is Example 8-4, extended to two writes so that the
/// youngest matching entry must win. The second thread supplies shared-location
/// classification and distinguishes the three propagation stages.
#[trace("TC-666", "FR-221-AC-3", "FR-221-AC-5")]
#[test]
fn removing_engine_buffer_forwarding_fails_the_oracle_comparison() {
    let program = [
        vec![Op::Store(X, 1), Op::Store(X, 2), Op::Load(X, 0)],
        vec![Op::Load(X, 1)],
    ];
    let independent = oracle::explore(&program, 2).outcomes;
    assert_eq!(independent, pairs(&[[2, 0], [2, 1], [2, 2]]));
    compare("forwarding", &program, independent.clone());
    let case = case_of(&program);
    let selection = [select("SB::Main::Both", MemoryModelName::Tso)];
    let system = case
        .system(&selection, NoForwarding(Tso::default()))
        .expect("mutant system builds");
    let actual = mutant_outcomes(&system);
    assert!(
        independent.is_subset(&actual),
        "valid outcomes remain reachable"
    );
    assert!(
        actual.contains(&vec![0, 0, 3, 3]),
        "load without forwarding reads stale memory"
    );
    assert!(
        actual.contains(&vec![1, 0, 3, 3]),
        "partial propagation exposes an older value"
    );
    assert_ne!(
        actual, independent,
        "the same outcome comparison detects the engine mutation"
    );
}

// The production explorer's monomorphized reachable() is exposed for its three
// built-in memory models. This small bounded traversal uses the public system
// API for the mutant; all transitions and observations still come from that API.
fn mutant_outcomes(system: &ProtocolSystem<'_, NoForwarding>) -> BTreeSet<Vec<i64>> {
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let mut pending = VecDeque::from(system.try_initial(&mut exec).expect("initial states"));
    let mut seen = BTreeSet::new();
    let mut outcomes = BTreeSet::new();
    while let Some(state) = pending.pop_front() {
        let key = system
            .canonical_state_key(&state, &exec)
            .expect("canonical state key");
        if !seen.insert(key.as_bytes().to_vec()) {
            continue;
        }
        assert!(seen.len() < 1_000, "finite forwarding fixture stays small");
        let next = system
            .successors(&state, &mut exec)
            .expect("mutant expands")
            .successors;
        if next.is_empty() {
            outcomes.insert(registers(state.model()));
        }
        pending.extend(next.into_iter().map(|(_, state)| state));
    }
    outcomes
}

struct NoForwarding(Tso);

impl MemoryModel for NoForwarding {
    type Component = TsoComponent;

    fn retained_component_bytes(
        &self,
        component: &Self::Component,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<usize, filament_exact::Stop> {
        self.0.retained_component_bytes(component, bounds, storage)
    }

    fn write_component_into<S: filament_canonical::Sink + ?Sized>(
        &self,
        component: &Self::Component,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        self.0.write_component_into(component, identity, writer)
    }

    fn models(&self) -> &'static [MemoryModelName] {
        self.0.models()
    }
    fn initial(&self) -> Self::Component {
        self.0.initial()
    }
    fn observe<'s>(
        &self,
        _: &Self::Component,
        _: &ThreadPath,
        model: &'s ModelSimState,
    ) -> Cow<'s, ModelSimState> {
        Cow::Borrowed(model)
    }
    fn write(
        &self,
        component: &Self::Component,
        thread: &ThreadPath,
        access: &Access<'_>,
        read: Option<ReadChoice>,
        pre: &ModelSimState,
        post: ModelSimState,
    ) -> Vec<Chosen<Self::Component>> {
        self.0.write(component, thread, access, read, pre, post)
    }
    fn fence(
        &self,
        component: &Self::Component,
        thread: &ThreadPath,
        ordering: AccessOrdering,
    ) -> Option<Self::Component> {
        self.0.fence(component, thread, ordering)
    }
    fn send(&self, component: &Self::Component, thread: &ThreadPath) -> Option<CarriedView> {
        self.0.send(component, thread)
    }
    fn receive(
        &self,
        component: &Self::Component,
        thread: &ThreadPath,
        carried: &CarriedView,
    ) -> Self::Component {
        self.0.receive(component, thread, carried)
    }
    fn carried_after(&self, carried: &mut CarriedView, access: &AccessRecord) {
        self.0.carried_after(carried, access);
    }
    fn carried_choice_key(
        &self,
        component: &Self::Component,
        carried: &CarriedView,
    ) -> Option<CarriedKey> {
        self.0.carried_choice_key(component, carried)
    }
    fn carried_member(&self) -> &'static str {
        self.0.carried_member()
    }
    fn carried_key(&self, component: &Self::Component, carried: &CarriedView) -> CarriedKey {
        self.0.carried_key(component, carried)
    }
    fn internal_steps(
        &self,
        component: &Self::Component,
        model: &ModelSimState,
    ) -> Vec<MemoryStep<Self::Component>> {
        self.0.internal_steps(component, model)
    }
    fn gate(&self, component: &Self::Component, thread: &ThreadPath, step: GatedStep) -> bool {
        self.0.gate(component, thread, step)
    }
    fn split(
        &self,
        component: &Self::Component,
        parent: &ThreadPath,
        branches: &[ThreadPath],
        model: MemoryModelName,
        shared: &[SharedCell<'_>],
        state: &ModelSimState,
    ) -> Self::Component {
        self.0
            .split(component, parent, branches, model, shared, state)
    }
    fn merge(
        &self,
        component: &Self::Component,
        parent: &ThreadPath,
        branches: &[ThreadPath],
    ) -> Self::Component {
        self.0.merge(component, parent, branches)
    }
    fn atom_values<'s>(
        &self,
        component: &Self::Component,
        model: &'s ModelSimState,
    ) -> Cow<'s, ModelSimState> {
        self.0.atom_values(component, model)
    }
    fn fairness(&self, branches: &[MemoryBranch]) -> Vec<ProtocolFairness> {
        self.0.fairness(branches)
    }
    fn footprint(
        &self,
        component: &Self::Component,
        thread: &ThreadPath,
        step: FootprintStep<'_>,
        shared: &BTreeSet<Location>,
        footprint: &mut Footprint,
    ) -> bool {
        self.0.footprint(component, thread, step, shared, footprint)
    }
}
