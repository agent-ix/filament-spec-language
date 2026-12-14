// SPDX-License-Identifier: AGPL-3.0-or-later
//! A dedicated release-backed RPC task and an independent closed-form sibling.

pub(super) fn unit(work: u32, deadline: u32) -> String {
    crate::analyze_family_support::rpc_unit(3, &tasks(work, deadline))
}

pub(super) fn body(work: u32, deadline: u32) -> String {
    crate::analyze_family_support::rpc_body_with(3, ">= 1", ">=", &tasks(work, deadline))
}

fn tasks(work: u32, deadline: u32) -> String {
    format!(
            "taskset Tasks {{ task command periodic 4 ms deadline {deadline} ms bcet {work} ms wcet {work} ms priority 1 lo; }}\n\
             release Tasks.command on M::Call::send;\n\
             schedulable TaskClaim on Tasks under fixed_priority;\n\
             taskset Independent {{ task control periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo; }}\n\
             schedulable IndependentClaim on Independent under fixed_priority;\n"
    )
}
