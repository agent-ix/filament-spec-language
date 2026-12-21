// SPDX-License-Identifier: AGPL-3.0-or-later
//! The initial fork supplies both thread observations for the real over instance.
use super::{
    acquire_application_cases, selection, with_strict_package_input, writer_case, Case, Ra,
};
use crate::weak_memory_support::{branch, named};
use filament_checked::model::protocol::AccessClass;
use filament_exact::Value;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{
    InstanceAccess, ProtocolSystem, Ra as RaMemory, ResolvedMemory, RestKind,
};
use fsl_eval::simulation::TransitionSystem;
use ix_trace_rs::trace;
use std::collections::BTreeSet;

fn both_routes(case: &Case, shared_keys: &[&str], required: &[(&str, &str)], absent: &[&str]) {
    let selected = selection(Ra);
    let source = case.subject(&selected);
    assert_eq!(source.over, crate::litmus::core());
    let check = |system: ProtocolSystem<'_, RaMemory>| {
        let mut exec = crate::route::TestRoot::new().exec();
        let states = system
            .try_initial(&mut exec)
            .expect("initial protocol state");
        let [state] = states.as_slice() else {
            panic!("one over instance")
        };
        let Value::Reference(over) = state.over() else {
            panic!("bound Core reference")
        };
        assert_eq!(Some(over), system.selected_over_reference().as_ref());
        assert_eq!(
            crate::litmus::field(state.model(), "cores", &source.over.key, "r2"),
            3
        );
        let threads = system.threads(state).expect("root thread");
        let [root] = threads.as_slice() else {
            panic!("one initial thread")
        };
        assert_eq!(root.rest_point.kind, RestKind::Fork);
        assert_eq!(root.rest_point.node.as_deref(), Some("Both"));

        let (shared, rows) =
            fsl_eval::simulation::protocol::ProtocolSystem::enabled_accesses_at(
                &system, state, &mut exec,
            )
            .expect("enabled applications at Both");
        let contracted = system.weak_accesses();
        let expected: BTreeSet<_> = shared_keys
            .iter()
            .map(|key| ((*key).to_owned(), "v".to_owned()))
            .collect();
        assert_eq!(shared.len(), expected.len());
        assert_eq!(
            shared
                .iter()
                .map(|location| named(contracted, location))
                .collect::<BTreeSet<_>>(),
            expected
        );
        assert_eq!(rows.len(), required.len());
        for &(label, node) in required {
            let (_, _, enabled) = rows
                .iter()
                .find(|(instance, path, row)| {
                    *instance == 0 && *path == branch(label) && row.node == node
                })
                .unwrap_or_else(|| panic!("missing original attempt {node}"));
            let [application] = enabled.instances.as_slice() else {
                panic!("one enabled instance of {node}")
            };
            let [candidate] = contracted.attempt(node).unwrap().instances.as_slice() else {
                panic!("one contracted instance of {node}")
            };
            assert_eq!(application.transition, candidate.transition);
            if node == "Both/t/T/F" {
                assert!(matches!(&application.access, InstanceAccess::Access {
                    class: AccessClass::Rmw, location: Some(location),
                } if named(contracted, location) == ("z".to_owned(), "v".to_owned())));
            }
        }
        for node in absent {
            assert_eq!(contracted.attempt(node).unwrap().instances.len(), 1);
            assert!(!rows.iter().any(|(_, _, row)| row.node == *node));
        }
    };
    check(
        case.concrete_system(&selected, RaMemory::default())
            .expect("source protocol"),
    );
    with_strict_package_input(case, |input| {
        let mut subject = case.subject(&selected);
        subject.model.simulation.input = input.input();
        assert!(subject.model.simulation.source_package().is_none());
        assert_eq!(subject.over, source.over);
        let definition = subject
            .model
            .simulation
            .input
            .protocol_definition("SB")
            .expect("strict SB");
        subject.memory =
            ResolvedMemory::resolve_definition(&definition, &selected).expect("package RA");
        let mut exec = crate::route::TestRoot::new().exec();
        let model = ModelSystem::new(
            subject.model.simulation.clone(),
            &mut exec,
        )
        .expect("strict model");
        check(
            ProtocolSystem::new_package(model, &subject, RaMemory::default(), &mut exec)
                .expect("strict protocol"),
        );
    });
}

#[trace("FR-220-AC-11")]
#[test]
fn writer_constraints_decide_initial_sharing_on_both_routes() {
    let t = [("t", "Both/t/T/Lx"), ("t", "Both/t/T/Sy")];
    let x = "Both/s/S/OtherSx";
    let y = "Both/s/S/OtherSy";
    both_routes(
        &writer_case(true),
        &["x", "y"],
        &[t[0], t[1], ("s", x), ("s", y)],
        &[],
    );
    both_routes(&writer_case(false), &[], &t, &[x, y]);
}

#[trace("FR-220-AC-11")]
#[test]
fn acquire_constraint_reads_the_original_over_on_both_routes() {
    acquire_application_cases(|admitted, case, _| {
        let mut required = vec![
            ("t", "Both/t/T/Lx"),
            ("t", "Both/t/T/Sy"),
            ("s", "Both/s/S/BackingSx"),
            ("s", "Both/s/S/BackingSy"),
            ("s", "Both/s/S/BackingSz"),
        ];
        let acquire = "Both/t/T/F";
        if admitted {
            required.push(("t", acquire));
            both_routes(case, &["x", "y", "z"], &required, &[]);
        } else {
            both_routes(case, &["x", "y"], &required, &[acquire]);
        }
    });
}
