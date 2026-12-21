// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::planner::{
    read_supplied_transfer_premise, request::read_premise_parts, Cause, Fault, RequestRefusal,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn with_exec<T>(read: impl FnOnce(&fsl_foundation::exec::Exec<'_>) -> T) -> T {
    let bounds = filament_exact::Bounds::new(
        fsl_replay_spine::route::test_limits(),
        filament_exact::Cancel::new(),
    );
    let storage = fsl_foundation::exec::StorageOwner::new(
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 10_000_000),
        "storage.builder_bytes",
    );
    let exec = fsl_foundation::exec::Exec::route_root(&bounds, storage);
    read(&exec)
}

fn pair() -> Value {
    let seed = "0123456789abcdef".repeat(4);
    json!({
        "request":{
            "request_index":0, "kind":"global-conformance",
            "claim":{"node":{"ordinal":0,"package":"example","path":["Example","Review"]},
                "occurrence":{"role":"claim","ordinal":0}},
            "extent":{"classification":"unbounded","domains":[{"domain":{"type":"node",
                "node":{"ordinal":0,"package":"example","path":["Example","Review"]},"path":[]},
                "kind":"infinite-trace"}],"finite_bound_available":false},
            "candidates":{"type":"set","backends":["fsl-protocol"]},
            "temporal":{"item_kind":"formula","subject":{
                "initial_states":[{"authority":"example","identity":"initial-states-1"}],
                "universes":[],"proof_bounds":[],
                "protocol":{"protocol":"Review","over":null,"roles":{},"capacities":{}}
            },"fairness":[]},
            "fingerprint":{"bits":128,"seed":seed},"spill_memory_ceiling_bytes":1024
        },
        "result":{"request_index":0,"backend":"fsl-protocol","kind":"global-conformance",
            "result":"inconclusive","cause":{"type":"fingerprint-collision-bound",
            "bits":128,"seed":seed,"key_inputs":"14"}}
    })
}

fn accepted(pair: &Value) {
    let supplied =
        with_exec(|exec| read_supplied_transfer_premise(pair, exec)).expect("transfer reader");
    let (premise, _, _) =
        with_exec(|exec| read_premise_parts(pair, "/slots/2", exec)).expect("planner reader");
    assert_eq!(supplied.key(), &premise.key);
    assert!(premise.key.temporal.is_some());
}

fn refused(pair: &Value, member: &str, cause: Cause) {
    for (prefix, result) in [
        (
            "",
            with_exec(|exec| read_supplied_transfer_premise(pair, exec)).map(|_| ()),
        ),
        (
            "/slots/2",
            with_exec(|exec| read_premise_parts(pair, "/slots/2", exec)).map(|_| ()),
        ),
    ] {
        let Err(RequestRefusal::Invalid(fault)) = result else {
            panic!("unexpected {result:?}")
        };
        assert_eq!(
            fault,
            Fault {
                cause,
                pointer: format!("{prefix}/request/temporal/subject/{member}")
            }
        );
    }
}

#[test]
#[trace("FR-529-AC-13", "FSpec-FR-331-AC-75", "FSpec-FR-331-AC-76")]
fn both_pair_readers_check_the_closed_global_search_subject() {
    let mut pair = pair();
    accepted(&pair);
    pair["request"]["temporal"]["subject"]["protocol"] = json!({"protocol":"Review"});
    accepted(&pair);
    let mut missing = pair.clone();
    missing["request"]["temporal"]["subject"]
        .as_object_mut()
        .unwrap()
        .remove("proof_bounds");
    refused(&missing, "proof_bounds", Cause::MissingMember);
    let mut malformed = pair.clone();
    malformed["request"]["temporal"]["subject"]["protocol"]["over"] = json!(false);
    refused(&malformed, "protocol/over", Cause::WrongValueKind);
    pair["request"]["temporal"]["subject"]["protocol"] = json!({
        "protocol":"Review","over":{"reference":{"population":"ix://example/reviews","key":"review-1"}},
        "roles":{"Reviewer":{"type":"model-binding","selection":"example"}},
        "capacities":{"inbox":"1"}
    });
    accepted(&pair);
    for (path, value, cause) in [
        ("initial_states/0/identity", json!(""), Cause::InvalidValue),
        ("universes", json!(false), Cause::WrongValueKind),
        ("proof_bounds", json!([{}]), Cause::MissingMember),
        (
            "protocol/over/reference/key",
            json!(""),
            Cause::InvalidValue,
        ),
        (
            "protocol/roles/Reviewer/type",
            json!("unresolved"),
            Cause::InvalidValue,
        ),
        (
            "protocol/roles/Reviewer/selection",
            json!(false),
            Cause::WrongValueKind,
        ),
        (
            "protocol/capacities/inbox",
            json!("01"),
            Cause::InvalidValue,
        ),
        (
            "protocol/capacities/inbox",
            json!("18446744073709551616"),
            Cause::InvalidValue,
        ),
    ] {
        let mut changed = pair.clone();
        *changed
            .pointer_mut(&format!("/request/temporal/subject/{path}"))
            .unwrap() = value;
        refused(
            &changed,
            if path == "proof_bounds" {
                "proof_bounds/0/bound"
            } else {
                path
            },
            cause,
        );
    }
    for path in [
        "",
        "/protocol",
        "/protocol/over",
        "/protocol/over/reference",
        "/protocol/roles/Reviewer",
    ] {
        let mut changed = pair.clone();
        changed
            .pointer_mut(&format!("/request/temporal/subject{path}"))
            .unwrap()["extra"] = json!(true);
        refused(
            &changed,
            &format!("{path}/extra")[1..],
            Cause::UnknownMember,
        );
    }
}
