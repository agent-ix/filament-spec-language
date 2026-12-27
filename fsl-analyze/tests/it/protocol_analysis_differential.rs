// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-636 (TC-1596): the protocol deadlock verdict `fsl analyze` gives agrees
//! with local projection and realizability of the same protocol.

use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{analyze, label, litmus_request, order_protocol, Workspace};

#[test]
#[trace("FR-205-AC-1")]
fn realizability_declines_an_over_object_outside_the_universe() {
    let ws = Workspace::new("realizability-unknown-over-object");
    let binding = json!({"type": "model-binding", "selection": "test/litmus"});
    let item = |key: &str| {
        json!({
            "claim": "Flow", "kind": "realizability", "assessed_root": root(),
            "options": {"role_knowledge": "[]", "environment": "[]"},
            "temporal": {
                "profile": "bounded", "max_depth": 16, "max_history": 16,
                "subject": {"protocol": {
                    "protocol": "Flow",
                    "over": {"reference": {"population": "ix://test/litmus/cores", "key": key}},
                    "roles": {"Buyer": binding, "Seller": binding}
                }}
            }
        })
    };
    let run = analyze(&litmus_request(
        &ws,
        &order_protocol(true),
        json!({"items": [item("missing"), item("core")]}),
    ));
    assert_eq!(run.exit, 20, "{}", run.document());
    let refused = run.item(0);
    assert_eq!(label(&refused), "declined", "{refused}");
    assert_eq!(
        refused["record"]["cause"]["kind"], "invalid-input",
        "{refused}"
    );
    assert_eq!(
        refused["record"]["cause"]["code"], "invalid_runtime_input",
        "{refused}"
    );
    assert_eq!(
        refused["record"]["diagnostic"]["cause"], "invalid-value",
        "{refused}"
    );
    assert_eq!(
        refused["record"]["diagnostic"]["detail"]["member"], "temporal.subject.protocol.over",
        "{refused}"
    );
    assert_eq!(label(&run.item(1)), "proved", "{}", run.document());
}

/// FR-636-AC-2: global deadlock freedom agrees with projection.
#[trace("TC-1596", "FR-636-AC-2")]
#[test]
fn protocol_deadlock_agrees_with_projection() {
    let root = root();
    for receive in [true, false] {
        let ws = Workspace::new(&format!("protocol-differential-{receive}"));
        let binding = json!({"type": "model-binding", "selection": "test/litmus"});
        let subject = json!({"protocol": {"protocol": "Flow",
            "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
            "roles": {"Buyer": binding, "Seller": binding}}});
        let run = analyze(&litmus_request(
            &ws,
            &order_protocol(receive),
            json!({"items": [
                {"claim": "Flow", "kind": "global-conformance",
                 "temporal": {"item_kind": "deadlock-freedom", "subject": subject}},
                {"claim": "Flow", "kind": "local-projection", "assessed_root": root,
                 "options": {"role": "Seller"},
                 "temporal": {"profile": "bounded-static", "max_depth": 16, "subject": subject}},
                {"claim": "Flow", "kind": "realizability", "assessed_root": root,
                 "options": {"role_knowledge": "[]", "environment": "[]"},
                 "temporal": {"profile": "bounded-static", "max_depth": 16, "max_history": 16, "subject": subject}},
            ]}),
        ));
        let global = label(&run.item(0)) == "proved";
        let projection_realizable =
            label(&run.item(1)) == "proved" && label(&run.item(2)) == "proved";
        assert_eq!(global, projection_realizable, "{}", run.document());
    }
}

/// FR-636-AC-2 (TC-1596): the bounded-static analyses share refutations,
/// including the role whose local projection cannot complete.
#[trace("TC-1596", "FR-636-AC-2")]
#[test]
fn refuted_realizability_agrees_with_projection_and_deadlock() {
    let mut protocols = Vec::new();
    let complete = order_protocol(true).replace(
        "role Seller on M::Cell;",
        "role Seller on M::Cell;\nrole Warehouse on M::Cell;",
    );
    let blocked = order_protocol(true)
        .replace(
            "role Seller on M::Cell;",
            "role Seller on M::Cell;\nrole Warehouse on M::Cell;",
        )
        .replace(
            "run sequence Main {",
            "channel Pick from Seller to Warehouse carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\nrun sequence Main {",
        )
        .replace(
            "sequence Ship { }",
            "sequence Ship { send PickIt via Pick as (pick: Ack) { true }; receive PickedUp via Pick of PickIt as (picked: Ack) { false }; }",
        );
    for (name, protocol, realizable) in [("complete", complete, true), ("blocked", blocked, false)]
    {
        for capacity in [1, 2, 4, 8] {
            protocols.push((
                format!("{name}-capacity-{capacity}"),
                protocol.replace("capacity 4", &format!("capacity {capacity}")),
                realizable,
            ));
        }
    }

    for (name, protocol, realizable) in protocols {
        let ws = Workspace::new(&format!("protocol-differential-{name}"));
        let binding = json!({"type": "model-binding", "selection": "test/litmus"});
        let subject = json!({"protocol": {"protocol": "Flow",
            "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
            "roles": {"Buyer": binding, "Seller": binding, "Warehouse": binding}}});
        let projection = |role: &str| {
            json!({"claim": "Flow", "kind": "local-projection",
            "assessed_root": root(), "options": {"role": role},
            "temporal": {"profile": "bounded-static", "max_depth": 16, "subject": subject}})
        };
        let run = analyze(&litmus_request(
            &ws,
            &protocol,
            json!({"items": [
                {"claim": "Flow", "kind": "global-conformance",
                 "temporal": {"item_kind": "deadlock-freedom", "subject": subject}},
                projection("Buyer"),
                projection("Seller"),
                projection("Warehouse"),
                {"claim": "Flow", "kind": "realizability", "assessed_root": root(),
                 "options": {"role_knowledge": "[]", "environment": "[]"},
                 "temporal": {"profile": "bounded-static", "max_depth": 16,
                              "max_history": 16, "subject": subject}},
            ]}),
        ));
        let deadlock_item = run.item(0);
        let buyer_item = run.item(1);
        let seller_item = run.item(2);
        let warehouse_item = run.item(3);
        let realization_item = run.item(4);
        let deadlock = label(&deadlock_item).to_owned();
        let buyer = label(&buyer_item).to_owned();
        let seller = label(&seller_item).to_owned();
        let warehouse = label(&warehouse_item).to_owned();
        let realization = label(&realization_item).to_owned();
        if realizable {
            assert_eq!(
                realization,
                "proved",
                "protocol {name}; realizability and projection(Seller): {}",
                run.document()
            );
            assert_eq!(
                buyer,
                "proved",
                "protocol {name}; projection(Buyer) and realizability: {}",
                run.document()
            );
            assert_eq!(
                seller,
                "proved",
                "protocol {name}; projection(Seller) and realizability: {}",
                run.document()
            );
            assert_eq!(
                deadlock,
                "proved",
                "protocol {name}; global deadlock and realizability: {}",
                run.document()
            );
            assert_eq!(
                warehouse,
                "proved",
                "protocol {name}; projection(Warehouse) and realizability: {}",
                run.document()
            );
        } else {
            assert_eq!(
                realization,
                "refuted",
                "protocol {name}; realizability and projection(Warehouse): {}",
                run.document()
            );
            assert_eq!(
                warehouse,
                "refuted",
                "protocol {name}; projection(Warehouse) and realizability: {}",
                run.document()
            );
            assert_eq!(
                deadlock,
                "refuted",
                "protocol {name}; global deadlock and realizability: {}",
                run.document()
            );
        }
    }
}

/// FR-636-AC-2 (TC-1596): realized protocols have no unexplained deadlock,
/// and profile-external activation remains a typed unsupported result.
#[trace("TC-1596", "FR-636-AC-2")]
#[test]
fn realizable_protocols_have_no_unexplained_deadlock() {
    let binding = json!({"type": "model-binding", "selection": "test/litmus"});
    for (name, protocol) in [
        ("order", order_protocol(true)),
        (
            "placed-renamed",
            order_protocol(true)
                .replace("Placed", "PlacedAgain")
                .replace("Got", "GotAgain"),
        ),
        (
            "ship-renamed",
            order_protocol(true)
                .replace("Ship", "ShipOrder")
                .replace("Cancel", "CancelOrder"),
        ),
        (
            "channel-renamed",
            order_protocol(true).replace("Order", "Orders"),
        ),
    ] {
        let ws = Workspace::new(&format!("protocol-realizable-{name}"));
        let subject = json!({"protocol": {"protocol": "Flow",
            "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
            "roles": {"Buyer": binding, "Seller": binding}}});
        let run = analyze(&litmus_request(
            &ws,
            &protocol,
            json!({"items": [
                {"claim": "Flow", "kind": "global-conformance",
                 "temporal": {"item_kind": "deadlock-freedom", "subject": subject}},
                {"claim": "Flow", "kind": "local-projection", "assessed_root": root(),
                 "options": {"role": "Seller"},
                 "temporal": {"profile": "bounded-static", "max_depth": 16, "subject": subject}},
                {"claim": "Flow", "kind": "realizability", "assessed_root": root(),
                 "options": {"role_knowledge": "[]", "environment": "[]"},
                 "temporal": {"profile": "bounded-static", "max_depth": 16,
                              "max_history": 16, "subject": subject}},
            ]}),
        ));
        assert_eq!(
            label(&run.item(0)),
            "proved",
            "protocol {name}; global deadlock and realizability: {}",
            run.document()
        );
        assert_eq!(
            label(&run.item(1)),
            "proved",
            "protocol {name}; projection(Seller) and realizability: {}",
            run.document()
        );
        assert_eq!(
            label(&run.item(2)),
            "proved",
            "protocol {name}; realizability and global deadlock: {}",
            run.document()
        );
    }

    let ws = Workspace::new("protocol-outside-bounded-static");
    let subject = json!({"protocol": {"protocol": "Flow",
        "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
        "roles": {"Buyer": binding, "Seller": binding}}});
    let unsupported = order_protocol(true).replace("on origin", "on each (t: M::Cell)");
    let run = analyze(&litmus_request(
        &ws,
        &unsupported,
        json!({"items": [
            {"claim": "Flow", "kind": "local-projection", "assessed_root": root(),
             "options": {"role": "Seller"},
             "temporal": {"profile": "bounded-static", "max_depth": 16, "subject": subject}},
            {"claim": "Flow", "kind": "realizability", "assessed_root": root(),
             "options": {"role_knowledge": "[]", "environment": "[]"},
             "temporal": {"profile": "bounded-static", "max_depth": 16,
                          "max_history": 16, "subject": subject}},
        ]}),
    ));
    for item in [run.item(0), run.item(1)] {
        assert_eq!(
            label(&item),
            "unsupported",
            "protocol on-each; realizability and projection: {item}"
        );
        assert_eq!(
            item["record"]["cause"]["code"], "unsupported_projection",
            "protocol on-each; typed realizability and projection result: {item}"
        );
    }
}

fn root() -> serde_json::Value {
    let universe = crate::fixture_ids::universe_id("u");
    let effective = crate::fixture_ids::effective_id("e");
    let route = crate::route::TestRoot::new();
    let exec = route.exec();
    let universe = fsl_foundation::node_wire::node_key_to_text(
        &universe.root_type(),
        exec.bounds(),
        exec.builder(),
    )
        .expect("universe identity encodes");
    let effective = serde_json::Value::Array(
        effective
            .owner_chain()
            .iter()
            .map(|original| json!({"package": original.package(), "node": original.node()}))
            .collect(),
    );
    json!({"observation": {"authority": "test", "identity": "protocol-claim"},
        "subject": {"tag": "object", "universe": universe.as_str(), "type": effective.to_string(), "object_identity": "flow-1"}})
}

/// FR-891-AC-2 (TC-2523): a symbolic capacity takes its value from the
/// subject's FSpec FR-785 `capacities` binding. Unbound, realizability is
/// `inconclusive`, `premise-not-stated`, whose FR-331 wire spelling carries
/// no payload; bound to 1 it settles as the literal capacity 1 does.
#[trace("TC-2523", "FR-891-AC-2", "FSpec-FR-785-AC-6")]
#[test]
fn a_symbolic_capacity_settles_from_the_capacities_binding() {
    let binding = json!({"type": "model-binding", "selection": "test/litmus"});
    let run = |name: &str, unit: &str, capacities: Option<serde_json::Value>| {
        let ws = Workspace::new(name);
        let mut subject = json!({"protocol": {"protocol": "Flow",
            "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
            "roles": {"Buyer": binding, "Seller": binding}}});
        if let Some(capacities) = capacities {
            subject["protocol"]["capacities"] = capacities;
        }
        let item = json!({"claim": "Flow", "kind": "realizability", "assessed_root": root(),
            "options": {"role_knowledge": "[]", "environment": "[]"},
            "temporal": {"profile": "bounded", "max_depth": 16, "max_history": 16,
                         "subject": subject}});
        analyze(&litmus_request(&ws, unit, json!({"items": [item]}))).item(0)
    };
    let symbolic = order_protocol(true).replace("capacity 4", "capacity symbolic(Bound)");
    let unbound = run("capacity-unbound", &symbolic, None);
    assert_eq!(label(&unbound), "inconclusive", "{unbound}");
    let text = unbound.to_string();
    assert!(text.contains("premise-not-stated"), "{text}");
    assert!(!text.contains("requires-bound"), "{text}");
    let bound = run("capacity-bound", &symbolic, Some(json!({"Bound": "1"})));
    let literal = run(
        "capacity-literal",
        &order_protocol(true).replace("capacity 4", "capacity 1"),
        None,
    );
    assert_eq!(label(&bound), label(&literal), "{bound} {literal}");
}
