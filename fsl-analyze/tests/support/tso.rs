// SPDX-License-Identifier: AGPL-3.0-or-later
//! A finite instruction-boundary x86-TSO model, independent of engine code.
//!
//! Sewell et al., CACM 2010, §3.1 rules 1–7:
//! https://www.cl.cam.ac.uk/~pes20/weakmemory/cacm.pdf
//! Stores enqueue; reads forward the youngest matching local write; each
//! processor can propagate its oldest write; MFENCE waits for an empty buffer.
//! A complete locked store is contracted to one atomic memory update after
//! draining the local buffer. Its internal lock/read/write/unlock states are
//! omitted; no other processor can observe an intermediate locked update.
//! Programs contain only constant stores, loads, MFENCE and locked stores.

use std::collections::{BTreeSet, VecDeque};

/// One instruction. Locations and registers are zero-based.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Op {
    Store(usize, i64),
    Load(usize, usize),
    Fence,
    LockedStore(usize, i64),
}

/// State at an instruction boundary, including pending propagation steps.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct State {
    pc: Vec<usize>,
    memory: Vec<i64>,
    buffers: Vec<VecDeque<(usize, i64)>>,
    registers: Vec<i64>,
}

/// Complete finite exploration; terminal states have drained every buffer.
#[derive(Debug)]
pub(crate) struct Exploration {
    pub(crate) states: usize,
    pub(crate) outcomes: BTreeSet<Vec<i64>>,
}

/// Enumerate all executions of a small litmus program, starting from zero
/// memory. Unwritten registers hold 3, the fixture's distinguished initial value.
pub(crate) fn explore(program: &[Vec<Op>], locations: usize) -> Exploration {
    let initial = State {
        pc: vec![0; program.len()],
        memory: vec![0; locations],
        buffers: vec![VecDeque::new(); program.len()],
        registers: vec![3; 4],
    };
    let mut seen = BTreeSet::from([initial.clone()]);
    let mut frontier = VecDeque::from([initial]);
    let mut outcomes = BTreeSet::new();
    while let Some(state) = frontier.pop_front() {
        if program
            .iter()
            .enumerate()
            .all(|(t, ops)| state.pc[t] == ops.len())
            && state.buffers.iter().all(VecDeque::is_empty)
        {
            outcomes.insert(state.registers.clone());
        }
        let mut successors = Vec::new();
        for (thread, instructions) in program.iter().enumerate() {
            if let Some(op) = instructions.get(state.pc[thread]) {
                let mut next = state.clone();
                let enabled = match *op {
                    Op::Store(location, value) => {
                        next.buffers[thread].push_back((location, value));
                        true
                    }
                    Op::Load(location, register) => {
                        next.registers[register] = state.buffers[thread]
                            .iter()
                            .rev()
                            .find(|(stored, _)| *stored == location)
                            .map_or(state.memory[location], |(_, value)| *value);
                        true
                    }
                    Op::Fence => state.buffers[thread].is_empty(),
                    Op::LockedStore(location, value) => {
                        next.memory[location] = value;
                        state.buffers[thread].is_empty()
                    }
                };
                if enabled {
                    next.pc[thread] += 1;
                    successors.push(next);
                }
            }
            if let Some(&(location, value)) = state.buffers[thread].front() {
                let mut next = state.clone();
                next.buffers[thread].pop_front();
                next.memory[location] = value;
                successors.push(next);
            }
        }
        for next in successors {
            if seen.insert(next.clone()) {
                frontier.push_back(next);
            }
        }
    }
    Exploration {
        states: seen.len(),
        outcomes,
    }
}
