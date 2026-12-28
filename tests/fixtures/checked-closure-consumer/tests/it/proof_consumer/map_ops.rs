// SPDX-License-Identifier: AGPL-3.0-or-later
//! Map operations retain the original checked key, value and cardinality domains.

use super::*;
use filament_exact::{admit_text, MapType, Outcome, TextPayload, TextProfile};
use fsl_proof_ir::law::{Law, OperationId};

fn text(
    source: &str,
    domain: &ValueType,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> Value {
    let ValueType::Text(domain) = domain else {
        panic!("the original parameter must retain its bounded Text type");
    };
    let payload = TextPayload::construct(source, None, bounds, storage).unwrap();
    let Outcome::Completed(text) = admit_text(&payload, domain, bounds, storage) else {
        panic!("the fixture text must fit its original domain");
    };
    Value::Text(text)
}

fn map(
    entries: &[(&str, &str)],
    domain: &MapType,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> Value {
    let entries = entries
        .iter()
        .map(|(key, value)| {
            (
                text(key, domain.key(), bounds, storage),
                text(value, domain.values(), bounds, storage),
            )
        })
        .collect();
    from_admitted_map(
        domain.checked_copy(bounds, storage).unwrap(),
        entries,
        bounds,
        storage,
    )
    .expect("the original Map admits the fixture entries")
}

#[test]
#[trace("FSpec-FR-322-AC-688", "FSpec-FR-144-AC-33", "FSpec-FR-840-AC-6")]
fn generated_map_contains_uses_the_original_bounded_key_profile() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function hasKey using v(m: Map<Text[0, 8; nfc], Text[0, 12; nfd]>[0, 2], k: Text[0, 8; nfc]): Boolean pure {
    contains(m, k)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let law = goal
            .program()
            .laws()
            .iter()
            .find_map(|law| match law {
                Law::Catalog(law) if law.operation() == OperationId::CollectionContains => {
                    Some(law)
                }
                _ => None,
            })
            .expect("the original contains application has one checked law");
        let [leaf] = law.checked().read().unwrap().leaves else {
            panic!("the key contributes one leaf");
        };
        assert!(leaf.path.is_empty());
        assert_eq!(&*leaf.mode.as_ref().unwrap().value, "nfc");

        for (probe, present) in [("e\u{301}", true), ("payload", false)] {
            let result = goal
                .evaluate(|_, site| {
                    let value = match site.read().domain() {
                        ValueType::Map(domain) => {
                            let ValueType::Text(value) = domain.values() else {
                                panic!("the map must retain its separate value type");
                            };
                            assert_eq!(value.profile(), TextProfile::Nfd);
                            map(&[("é", "payload")], domain, &bounds, &storage)
                        }
                        domain @ ValueType::Text(probe_domain) => {
                            assert_eq!(probe_domain.profile(), TextProfile::Nfc);
                            text(probe, domain, &bounds, &storage)
                        }
                        _ => panic!("contains reads the original map and key"),
                    };
                    Eval::Val(value, ())
                })
                .unwrap();
            assert!(
                matches!(result, Eval::Val(GoalValue::Defined(Value::Boolean(found)), ()) if found == present)
            );
        }
    });
}

#[test]
#[trace("FSpec-FR-322-AC-688", "FSpec-FR-144-AC-33", "FSpec-FR-840-AC-6")]
fn generated_map_size_counts_entries_with_the_original_bound() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function entries using v(m: Map<Text[0, 8; nfc], Text[0, 12; nfd]>[0, 2]): Integer pure {
    size(m)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let law = goal
            .program()
            .laws()
            .iter()
            .find_map(|law| match law {
                Law::Catalog(law) if law.operation() == OperationId::CollectionSize => Some(law),
                _ => None,
            })
            .expect("the original size application has one checked law");
        let operation = law.checked().read().unwrap();
        assert!(operation.member.is_some());
        assert!(operation.leaves.is_empty());
        let entries = [("first", "same"), ("second", "same")];
        for count in 0..=entries.len() {
            let result = goal
                .evaluate(|_, site| {
                    let ValueType::Map(domain) = site.read().domain() else {
                        panic!("size must read the original map argument");
                    };
                    assert_eq!(domain.bound().unwrap().maximum(), 2);
                    Eval::Val(map(&entries[..count], domain, &bounds, &storage), ())
                })
                .unwrap();
            assert!(
                matches!(result, Eval::Val(GoalValue::Defined(Value::Integer(size)), ()) if size == Integer::from(count))
            );
        }
    });
}
