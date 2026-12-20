// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-9/AC-11 (TC-902): fixtures for the
//! post-condition bodies behind E13/E14 (`navigated`, `located`: `pre`
//! layers above a field read or a reference navigation) and E16
//! (`post_targets`, `always_defined`: `not` layers above a comparison),
//! built through `TimedSystem::steps`.
//!
//! The shallow cases pin the successor counts before the deep tests. A body
//! must constrain every field its operation's frame grants, or
//! `steps` enumerates the whole domain of the free one (a `Sequence<Timer>`
//! of up to three records: 680 successors from one state instead of 8), so
//! each body below writes or pins every granted field it leaves free. The
//! pin comes first: FR-851's defined prefix ends at the first conjunct that
//! is neither a target nor `always_defined`, and a pin after it is enumerated
//! and filtered, not used as a target.

use super::*;

/// `inner` under `layers` applications of `wrap` (`pre(..)` or `not(..)`).
fn layered(wrap: &str, layers: usize, inner: &str) -> String {
    format!(
        "{}{inner}{}",
        format!("{wrap}(").repeat(layers),
        ")".repeat(layers)
    )
}

/// The successors of the initial state of a world whose only enabled
/// operation, `reply`, has the postcondition `body`.
fn reply_successors(document: Vec<u8>, objects: Json, keys: &[&str], body: &str) -> usize {
    let world = world_of(
        document,
        "",
        &only(
            &["reply"],
            &format!("post Reply using v on M::Call::reply {{ {body} }}\n"),
        ),
        objects,
    );
    let held = system_over(&world, keys);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the initial state enumerates")[..]
    else {
        panic!("one initial state");
    };
    timed
        .steps(initial, &mut crate::ctx())
        .expect("the state steps")
        .len()
}

fn timer(n: &str) -> Json {
    json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}})
}

/// FR-356-AC-9 (E13, E14; TC-902): `self.late = (pre^N(self.t.n) = 0)` over
/// a record field, and the same over a sequence of records whose `ts` the
/// body pins, step at depths 0 to 2 to the same 8 successors (the 4 values
/// of the granted `phase` and the 2 of `inflight`; `late` is written).
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_navigated_located_fixture() {
    let objects = |fields: Json| json!([{"key": "c", "type": ident("Call"), "fields": initial_fields(fields)}]);
    for depth in 0..=2 {
        let read = layered("pre", depth, "self.t.n");
        let steps = reply_successors(
            timer_document(),
            objects(json!({"t": timer("0")})),
            &["c"],
            &format!("self.late = ({read} = 0)"),
        );
        assert_eq!(steps, 8, "record field, depth {depth}");

        let steps = reply_successors(
            timer_sequence_written_by_reply(),
            objects(json!({"t": timer("0"), "ts": {"sequence": [timer("1"), timer("2")]}})),
            &["c"],
            &format!("self.ts = pre(self.ts) and self.late = ({read} = 0)"),
        );
        assert_eq!(steps, 8, "sequence holder, depth {depth}");
    }
}

/// FR-356-AC-9 (E13, E14; TC-902): `self.phase = pre^N(self.peer).phase`
/// over a reference field, on two objects that refer to each other, steps at
/// depths 0 to 2 to the same successors.
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_reference_navigation_fixture() {
    let mut document: Json = serde_json::from_slice(&timer_document()).expect("JSON");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(wire_field("peer", &ident("Call")));
    let document = serde_json::to_vec(&document).expect("JSON");
    let peer = |key: &str| json!({"reference": {"population": ident("calls"), "key": key}});
    let object = |key: &str, other: &str| {
        json!({"key": key, "type": ident("Call"),
            "fields": initial_fields(json!({"t": timer("0"), "peer": peer(other)}))})
    };
    let mut counts = Vec::new();
    for depth in 0..=2 {
        let steps = reply_successors(
            document.clone(),
            json!([object("c1", "c2"), object("c2", "c1")]),
            &["c1", "c2"],
            &format!("self.phase = {}.phase", layered("pre", depth, "self.peer")),
        );
        counts.push(steps);
    }
    assert!(counts[0] > 0, "{counts:?}");
    assert!(counts.iter().all(|count| *count == counts[0]), "{counts:?}");
}

/// FR-356-AC-9 (E16; TC-902): `self.phase = 1 and not^N(self.phase = 1) and
/// self.inflight` steps at depths 0 to 2: an even number of `not` layers
/// leaves the two successors of the granted `late`, an odd number
/// contradicts `self.phase = 1` and leaves none.
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_post_targets_fixture() {
    for (depth, expected) in [(0, 2), (1, 0), (2, 2)] {
        let steps = reply_successors(
            rpc_document(true),
            json!([{"key": "c", "type": ident("Call"), "fields": initial_fields(json!({}))}]),
            &["c"],
            &format!(
                "self.phase = 1 and {} and self.inflight",
                layered("not", depth, "self.phase = 1")
            ),
        );
        assert_eq!(steps, expected, "depth {depth}");
    }
}

/// Compare complete successor records, including refusals and read provenance,
/// over generated pre and not chains; each named recursive body must be reached.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_post_routes_match_recursive() {
    use fsl_eval::value::chain_oracle;
    let mut reached = BTreeMap::<&str, usize>::new();
    for depth in 0..12 {
        for body in [
            format!("self.late = ({}.n = 0)", layered("pre", depth, "self.t")),
            format!("self.phase = {}.phase", layered("pre", depth, "self.peer")),
            format!(
                "self.phase = 1 and {} and self.inflight",
                layered("not", depth, "self.phase = 1")
            ),
        ] {
            let world = world_of(
                peer_document(),
                "",
                &only(
                    &["reply"],
                    &format!("post Reply using v on M::Call::reply {{ {body} }}\n"),
                ),
                peer_objects(),
            );
            let held = system(&world);
            let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("timed subject");
            let [initial] = &timed
                .initial(&crate::ctx())
                .expect("the initial state enumerates")[..]
            else {
                panic!("one initial state")
            };
            let run = || format!("{:?}", timed.steps(initial, &mut crate::ctx()));
            let walk = run();
            let (recursive, sites) = chain_oracle::reached(run);
            assert_eq!(walk, recursive, "{body}");
            for (site, calls) in sites {
                *reached.entry(site).or_default() += calls;
            }
        }
    }
    for site in ["navigated", "located", "always_defined"] {
        assert!(
            reached.get(site).is_some_and(|calls| *calls > 0),
            "{site}: {reached:?}"
        );
    }
}

fn peer_document() -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&timer_document()).expect("JSON");
    // `pre` of a record containing clocks is a clock read outside a constraint.
    // Keep this navigation fixture's record entirely in the discrete domain.
    let timer = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Timer"))
        .expect("Timer");
    timer["fields"]
        .as_array_mut()
        .expect("Timer fields")
        .retain(|field| field["name"] == "n");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(wire_field("peer", &ident("Call")));
    serde_json::to_vec(&document).expect("JSON")
}

fn peer_objects() -> Json {
    json!([{"key": "c", "type": ident("Call"), "fields": initial_fields(json!({
        "t": timer("0"), "peer": {"reference": {"population": ident("calls"), "key": "c"}}
    }))}])
}

fn deep_reply(body: String, depth: usize, expected: usize, site: &'static str) {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || {
            let world = super::stack_safe_collection_write::deep_world(
                peer_document(),
                &only(
                    &["reply"],
                    &format!("post Reply using v on M::Call::reply {{ {body} }}\n"),
                ),
                peer_objects(),
                depth,
            );
            let held = system(&world);
            let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("timed subject");
            let [initial] = &timed
                .initial(&crate::ctx())
                .expect("the initial state enumerates")[..]
            else {
                panic!("one initial state")
            };
            let (steps, visited) =
                fsl_eval::value::chain_oracle::observed(|| timed.steps(initial, &mut crate::ctx()));
            assert_eq!(steps.expect("decided steps").len(), expected);
            assert!(
                visited.get(site).is_some_and(|count| *count >= depth),
                "{site}: {visited:?}"
            );
        })
        .expect("small stack thread")
        .join()
        .expect("deep route completes");
}

#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_post_reads_deep() {
    let depth = 100_000;
    deep_reply(
        format!("self.late = ({}.n = 0)", layered("pre", depth, "self.t")),
        depth,
        8,
        "located",
    );
}

#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_post_reference_reads_deep() {
    let depth = 100_000;
    deep_reply(
        format!("self.phase = {}.phase", layered("pre", depth, "self.peer")),
        depth,
        4,
        "navigated",
    );
}

#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_post_targets_deep() {
    let depth = 100_000;
    deep_reply(
        format!(
            "self.phase = 1 and {} and self.inflight",
            layered("not", depth, "self.phase = 1")
        ),
        depth,
        2,
        "always_defined",
    );
}
