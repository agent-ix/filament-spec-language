// SPDX-License-Identifier: AGPL-3.0-or-later
//! Planner-local mutation sweep over source-bound settlement references.
//!
//! Each fixture settles `proved`. Mutations are limited to the fields that
//! bind a supplied premise to the checked declaration: subject and claim,
//! premise/assumption lists, environment and fairness evidence, item kind,
//! extent, and request identity. Request-admission options and result payloads
//! are outside that key and are covered by their own reader tests.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::admitted_fixture::AdmittedCompositionFixture;
use super::composition_tests::{
    authorized_assumptions, cycle_candidate, declaration as composition, positive_pool,
    request as composition_request, selected_cycle, selected_cycle_request, with_assumptions,
};
use super::tests::{declaration as guarantee, request_for as guarantee_request, settled};
use super::*;

/// Values of the closed enumerations a request names by string. Result values
/// and certifications are result payloads, outside the source-bound key, so
/// they are not listed; the test asserts every row here produces a mutant.
const ENUMS: &[&[&str]] = &[
    &["guarantee", "composition"],
    &[
        "model-claim",
        "initialization",
        "transition-simulation",
        "frame",
        "environment",
        "no-divergence",
        "fairness-correspondence",
        "component-guarantee",
        "rely",
        "liveness-dependency",
        "fairness",
    ],
    &[
        "value-validity",
        "operation-contract",
        "finite-replay",
        "temporal-satisfaction",
        "global-conformance",
        "monitorability",
        "local-projection",
        "refinement",
        "realizability",
        "composition",
        "probabilistic-satisfaction",
        "schedulability",
    ],
    &[
        "formula",
        "deadlock-freedom",
        "time-lock-freedom",
        "race-freedom",
        "refinement",
    ],
    &["weak", "strong"],
    &["whole", "each"],
    &["bounded", "unbounded"],
];

/// One single-field change to a request.
struct Mutant {
    /// The RFC 6901 pointer of the member or row changed.
    pointer: String,
    /// The change, such as `drop` or `enum:refuted`.
    change: String,
    request: Value,
}

fn escape(segment: &str) -> String {
    segment.replace('~', "~0").replace('/', "~1")
}

/// Every single-field mutant of `document`.
fn mutants(document: &Value) -> Vec<Mutant> {
    let mut out = Vec::new();
    walk(document, document, "", &mut out);
    out
}

fn source_bound(pointer: &str) -> bool {
    let segments: Vec<_> = pointer.split('/').collect();
    let pool_request = segments.iter().position(|segment| *segment == "guarantees");
    // The environment record at `/slots/N/record` (name, supplier, supplies)
    // must equal the environment member it accompanies, so every member of it
    // is source-bound. Any other `record` segment belongs to a result payload.
    if segments.len() > 3 && segments[1] == "slots" && segments[3] == "record" {
        return true;
    }
    if segments.iter().any(|segment| *segment == "record")
        || segments.windows(2).any(|pair| pair == ["result", "result"])
    {
        return false;
    }
    let Some(request) = segments.iter().position(|segment| *segment == "request") else {
        if pool_request.is_some() {
            return false;
        }
        return segments.iter().any(|segment| RELEVANT.contains(segment));
    };
    segments.iter().enumerate().any(|(index, segment)| {
        if !RELEVANT.contains(segment) {
            return false;
        }
        // Pool entries have caller-chosen request indices and result payloads;
        // only their premise identity can match a source-derived slot.
        if let Some(pool_index) = pool_request {
            if index >= pool_index && index < request {
                return false;
            }
            if index > request && *segment == "request_index" {
                return false;
            }
        }
        true
    })
}

/// Member names that bind a supplied premise to the checked declaration.
const RELEVANT: &[&str] = &[
    "claim",
    "subject",
    "kind",
    "abstraction",
    "relation",
    "item_kind",
    "fairness",
    "stutter_closure",
    "correspondence",
    "premises",
    "assumptions",
    "extent",
    "request_index",
    "environment",
    "identity",
    "role",
];

struct AllowedGeneralization {
    fixture: &'static str,
    pointer: &'static str,
    change: &'static str,
    reason: &'static str,
}

// These are the only source-key mutations that may still prove. Each is a
// valid generalization under the exact FR-489/FR-380 discharge rules, not an
// arbitrary survivor allowance.
const ALLOWED_GENERALIZATIONS: &[AllowedGeneralization] = &[
    AllowedGeneralization {
        fixture: "composition",
        pointer: "/guarantees/*/request/extent/classification",
        change: "enum:bounded",
        reason: "FR-489 implication does not compare extent; the discharge record retains the supplied result extent and bounds.",
    },
    AllowedGeneralization {
        fixture: "composition",
        pointer: "/guarantees/*/request/temporal/fairness/0",
        change: "drop-row",
        reason: "Removing a supplied fairness assumption makes its proved guarantee more general; FR-489 checks every remaining constraint.",
    },
    AllowedGeneralization {
        fixture: "composition",
        pointer: "/guarantees/*/request/temporal/fairness/0",
        change: "duplicate-row",
        reason: "A repeated identical fairness constraint does not strengthen the premise; FR-489 checks each against the same supplied constraint.",
    },
    AllowedGeneralization {
        fixture: "composition",
        pointer: "/guarantees/*/request/temporal/fairness/0/granularity",
        change: "enum:whole",
        reason: "FR-380 explicitly permits a supplied Each constraint to imply the Whole form.",
    },
];

fn pointer_matches(pattern: &str, pointer: &str) -> bool {
    let pattern: Vec<_> = pattern.split('/').collect();
    let pointer: Vec<_> = pointer.split('/').collect();
    pattern.len() == pointer.len()
        && pattern
            .iter()
            .zip(pointer)
            .all(|(expected, actual)| *expected == "*" || *expected == actual)
}

fn push(out: &mut Vec<Mutant>, root: &Value, pointer: &str, change: &str, edit: Edit) {
    if !source_bound(pointer) {
        return;
    }
    let mut request = root.clone();
    match edit {
        Edit::Replace(value) => *request.pointer_mut(pointer).expect("a member") = value,
        Edit::Drop => {
            let (parent, last) = pointer.rsplit_once('/').expect("a member pointer");
            let parent = request.pointer_mut(parent).expect("a parent");
            match parent {
                Value::Object(members) => {
                    let name = last.replace("~1", "/").replace("~0", "~");
                    members.remove(&name);
                }
                Value::Array(rows) => {
                    rows.remove(last.parse::<usize>().expect("an index"));
                }
                _ => unreachable!("a member has a container parent"),
            }
        }
        Edit::Duplicate => {
            let (parent, last) = pointer.rsplit_once('/').expect("a row pointer");
            let rows = request
                .pointer_mut(parent)
                .and_then(Value::as_array_mut)
                .expect("an array");
            let at = last.parse::<usize>().expect("an index");
            let row = rows[at].clone();
            rows.insert(at, row);
        }
        Edit::SwapNext => {
            let (parent, last) = pointer.rsplit_once('/').expect("a row pointer");
            let rows = request
                .pointer_mut(parent)
                .and_then(Value::as_array_mut)
                .expect("an array");
            let at = last.parse::<usize>().expect("an index");
            rows.swap(at, at + 1);
        }
    }
    if request != *root {
        out.push(Mutant {
            pointer: pointer.to_owned(),
            change: change.to_owned(),
            request,
        });
    }
}

enum Edit {
    Replace(Value),
    Drop,
    Duplicate,
    SwapNext,
}

fn walk(root: &Value, value: &Value, pointer: &str, out: &mut Vec<Mutant>) {
    match value {
        Value::Object(members) => {
            for (name, member) in members {
                let at = format!("{pointer}/{}", escape(name));
                push(out, root, &at, "drop", Edit::Drop);
                walk(root, member, &at, out);
            }
        }
        Value::Array(rows) => {
            for (index, row) in rows.iter().enumerate() {
                let at = format!("{pointer}/{index}");
                push(out, root, &at, "drop-row", Edit::Drop);
                push(out, root, &at, "duplicate-row", Edit::Duplicate);
                if index + 1 < rows.len() {
                    push(out, root, &at, "swap-rows", Edit::SwapNext);
                }
                walk(root, row, &at, out);
            }
        }
        Value::String(text) => {
            push(
                out,
                root,
                pointer,
                "string",
                Edit::Replace(json!(format!("{text}~"))),
            );
            for set in ENUMS.iter().filter(|set| set.contains(&text.as_str())) {
                for other in set.iter().filter(|other| **other != text) {
                    push(
                        out,
                        root,
                        pointer,
                        &format!("enum:{other}"),
                        Edit::Replace(json!(other)),
                    );
                }
            }
        }
        Value::Number(number) => {
            let moved = number.as_u64().map_or(0, |n| n + 1);
            push(out, root, pointer, "number", Edit::Replace(json!(moved)));
        }
        Value::Bool(flag) => push(out, root, pointer, "bool", Edit::Replace(json!(!flag))),
        Value::Null => {}
    }
}

fn cycle_fixture() -> (AdmittedCompositionFixture, PlannerDeclaration, Value) {
    let (fixture, declaration) = selected_cycle();
    let components: Vec<&DerivedSlot> = declaration
        .slots
        .iter()
        .filter(|slot| slot.role == SlotRole::ComponentGuarantee)
        .collect();
    let mut guarantees = Vec::new();
    for assumed in [false, true] {
        for slot in &components {
            let SlotKey::Item(base) = &slot.key else {
                panic!("component guarantee has an item key");
            };
            let assumptions = if assumed {
                authorized_assumptions(base)
            } else {
                Vec::new()
            };
            guarantees.push(cycle_candidate(
                &with_assumptions(base, &assumptions),
                guarantees.len(),
                "proved",
            ));
        }
    }
    let request = selected_cycle_request(&declaration, guarantees);
    (fixture, declaration, request)
}

fn fixtures() -> Vec<(
    &'static str,
    PlannerDeclaration,
    Value,
    Option<AdmittedCompositionFixture>,
)> {
    let guarantee = guarantee();
    let guarantee_request = guarantee_request(&guarantee);
    let composition = composition();
    let composition_request = composition_request(&composition, &positive_pool());
    let (fixture, cycle, cycle_request) = cycle_fixture();
    vec![
        (
            "implementation-guarantee",
            guarantee,
            guarantee_request,
            None,
        ),
        ("composition", composition, composition_request, None),
        ("selected-cycle", cycle, cycle_request, Some(fixture)),
    ]
}

#[trace(
    "FR-529-AC-6",
    "FR-529-AC-12",
    "FR-530-AC-2",
    "FR-530-AC-8",
    "FR-530-AC-10"
)]
#[test]
fn a_single_mutation_of_a_source_bound_reference_cannot_prove_the_item() {
    let mut used = vec![false; ALLOWED_GENERALIZATIONS.len()];
    let mut failures = Vec::new();
    let mut occurrence_checked = 0_usize;
    let mut record_mutants = 0_usize;
    let mut enum_rows = vec![false; ENUMS.len()];
    for (name, declaration, request, _fixture) in fixtures() {
        let baseline = settled(&declaration, &request);
        assert_eq!(baseline.value, PlannerValue::Proved, "{name} baseline");
        let all = mutants(&request);
        assert!(all.len() > 50, "{name}: {} mutants", all.len());
        let relevant = all
            .iter()
            .filter(|mutant| source_bound(&mutant.pointer))
            .count();
        assert!(
            relevant > 10,
            "{name}: only {relevant} source-bound mutations"
        );
        for mutant in all.iter().filter(|mutant| source_bound(&mutant.pointer)) {
            if mutant.pointer.contains("/record/") && mutant.pointer.starts_with("/slots/") {
                record_mutants += 1;
            }
            if let Some(value) = mutant.change.strip_prefix("enum:") {
                for (row, set) in ENUMS.iter().enumerate() {
                    enum_rows[row] |= set.contains(&value);
                }
            }
            match read_declared(
                &declaration,
                &serde_json::to_vec(&mutant.request).expect("bytes"),
                &ReadLimits::default(),
            ) {
                Err(refusal) => assert!(
                    refusal.pointer().starts_with('/'),
                    "{} {} refused without a pointer: {}",
                    mutant.pointer,
                    mutant.change,
                    refusal
                ),
                Ok(admitted) => {
                    let result = settle_declared(&declaration, &admitted, Budget::default())
                        .expect("an admitted mutation settles");
                    if name == "composition"
                        && mutant.pointer.starts_with("/guarantees/")
                        && mutant.pointer.contains("/request/claim/occurrence/")
                    {
                        occurrence_checked += 1;
                        assert_eq!(
                            result.value,
                            PlannerValue::Inconclusive,
                            "{} {} changes the premise occurrence",
                            mutant.pointer,
                            mutant.change
                        );
                        assert!(
                            super::tests::premise(&result).is_some(),
                            "{} {} must retain the typed unproved-premise cause",
                            mutant.pointer,
                            mutant.change
                        );
                    }
                    if result.value == PlannerValue::Proved {
                        match ALLOWED_GENERALIZATIONS.iter().position(|allowed| {
                            allowed.fixture == name
                                && pointer_matches(allowed.pointer, &mutant.pointer)
                                && allowed.change == mutant.change
                        }) {
                            Some(index) => {
                                assert!(!ALLOWED_GENERALIZATIONS[index].reason.is_empty());
                                used[index] = true;
                            }
                            None => failures.push(format!(
                                "{name}: {} {} is admitted and proves",
                                mutant.pointer, mutant.change
                            )),
                        }
                    }
                }
            }
        }
    }
    assert!(
        occurrence_checked > 0,
        "no admitted mutant exercised the FR-530-AC-2 premise-occurrence check"
    );
    assert!(
        record_mutants > 0,
        "the environment record at /slots/N/record was never swept"
    );
    for (row, produced) in enum_rows.iter().enumerate() {
        if !produced {
            failures.push(format!(
                "ENUMS row never produced a mutant: {:?}",
                ENUMS[row]
            ));
        }
    }
    for (index, allowed) in ALLOWED_GENERALIZATIONS.iter().enumerate() {
        if !used[index] {
            failures.push(format!(
                "stale allowed mutation {} {} {}",
                allowed.fixture, allowed.pointer, allowed.change
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[trace("FR-529-AC-7", "FR-529-AC-13")]
#[test]
fn request_bytes_cannot_supply_certificate_or_cross_check_references() {
    let declaration = guarantee();
    let key = super::tests::key_of(&declaration, super::tests::INITIALIZATION);
    for member in ["certificate", "cross_check", "evidence", "verdict"] {
        let mut request = guarantee_request(&declaration);
        request["slots"][super::tests::INITIALIZATION]["result"]["result"][member] =
            json!({"reference": "caller-selected"});
        let refusal = read_declared(
            &declaration,
            &serde_json::to_vec(&request).expect("bytes"),
            &ReadLimits::default(),
        )
        .expect_err("untrusted request bytes cannot provide a certificate reference");
        assert!(
            refusal.pointer().ends_with(member),
            "{member} rejected at {} ({}): {key:?}",
            refusal.pointer(),
            refusal
        );
    }
}
