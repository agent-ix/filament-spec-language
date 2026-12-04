// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single-field mutation sweep over the planner's settlement requests.
//!
//! Each fixture is a request that settles `proved`. Every member of it is
//! changed alone, one mutant at a time: a string takes another value, an enum
//! member takes each other value of its enum, a number moves, a member is
//! dropped, and an array row is dropped, duplicated or swapped with its
//! neighbour. A mutant must be refused by the reader with a non-empty RFC 6901
//! pointer. A mutant the reader admits is a survivor and needs an entry in the
//! exception table naming why it is not evidence forgery; the sweep fails on
//! an unlisted survivor and on an exception no survivor matches, as the
//! certificate mutation harness does.

use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use ix_trace_rs::trace;
use serde_json::{json, Map, Value};

use super::admitted_fixture::{AdmittedCompositionFixture, CompositionCase};
use super::composition_tests::{
    authorized_assumptions, cycle_candidate, positive_pool, request as composition_request,
    selected_cycle, selected_cycle_request, with_assumptions, declaration as composition,
};
use super::tests::{
    constraint, declaration as guarantee, invalid, item_json, key_of, model_claim_key,
    proved_entry, read, record_json, refusal, request_for as guarantee_request, settled,
    FAIRNESS, MODEL_CLAIM,
};
use super::*;

/// Values of the closed enumerations a request names by string.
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
    &[
        "proved",
        "refuted",
        "unsupported",
        "incomplete",
        "inconclusive",
    ],
    &["certified", "uncertified", "trusted"],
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

fn push(out: &mut Vec<Mutant>, root: &Value, pointer: &str, change: &str, edit: Edit) {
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

/// A survivor the reader admits, with the written reason it is not forgery.
struct Exception {
    fixture: &'static str,
    /// The pointer pattern: `*` matches one segment.
    pointer: &'static str,
    /// The change, or `*` for any change.
    change: &'static str,
    reason: &'static str,
}

fn matches(pattern: &str, pointer: &str) -> bool {
    let (mut want, mut have) = (pattern.split('/'), pointer.split('/'));
    loop {
        match (want.next(), have.next()) {
            (None, None) => return true,
            (Some(want), Some(have)) if want == "*" || want == have => {}
            _ => return false,
        }
    }
}

const EXCEPTIONS: &[Exception] = &[];

/// The mutants of `request` the reader admits.
fn survivors<'a>(
    declaration: &PlannerDeclaration,
    mutants: &'a [Mutant],
) -> Vec<&'a Mutant> {
    mutants
        .iter()
        .filter(|mutant| {
            match read_declared(
                declaration,
                &serde_json::to_vec(&mutant.request).expect("bytes"),
                &ReadLimits::default(),
            ) {
                Ok(_) => true,
                Err(refusal) => {
                    assert!(
                        refusal.pointer().starts_with('/'),
                        "{} {} refused without a pointer: {}",
                        mutant.pointer,
                        mutant.change,
                        refusal
                    );
                    false
                }
            }
        })
        .collect()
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

fn fixtures() -> Vec<(&'static str, PlannerDeclaration, Value, Option<AdmittedCompositionFixture>)>
{
    let guarantee = guarantee();
    let guarantee_request = guarantee_request(&guarantee);
    let composition = composition();
    let composition_request = composition_request(&composition, &positive_pool());
    let (fixture, cycle, cycle_request) = cycle_fixture();
    vec![
        ("implementation-guarantee", guarantee, guarantee_request, None),
        ("composition", composition, composition_request, None),
        ("selected-cycle", cycle, cycle_request, Some(fixture)),
    ]
}

#[trace("FR-529-AC-6", "FR-529-AC-12", "FR-530-AC-8")]
#[test]
fn every_single_field_mutant_of_a_settlement_request_is_refused_or_justified() {
    let mut used = vec![false; EXCEPTIONS.len()];
    let mut failures = Vec::new();
    for (name, declaration, request, _fixture) in fixtures() {
        let baseline = settled(&declaration, &request);
        assert_eq!(baseline.value, PlannerValue::Proved, "{name} baseline");
        let all = mutants(&request);
        assert!(all.len() > 50, "{name}: {} mutants", all.len());
        for survivor in survivors(&declaration, &all) {
            let position = EXCEPTIONS.iter().position(|exception| {
                exception.fixture == name
                    && matches(exception.pointer, &survivor.pointer)
                    && (exception.change == "*" || exception.change == survivor.change)
            });
            match position {
                Some(at) => {
                    assert!(!EXCEPTIONS[at].reason.is_empty());
                    used[at] = true;
                }
                None => failures.push(format!(
                    "{name}: {} {} survives",
                    survivor.pointer, survivor.change
                )),
            }
        }
    }
    for (at, exception) in EXCEPTIONS.iter().enumerate() {
        if !used[at] {
            failures.push(format!(
                "stale exception {} {} {}",
                exception.fixture, exception.pointer, exception.change
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
