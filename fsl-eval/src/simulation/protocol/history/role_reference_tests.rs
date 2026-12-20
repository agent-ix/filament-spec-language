// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original Source/Bare reference products through the SAME request constructor.
//! Oracle/setup and the assertion collector are outside measured production.
//! Outer role Vec/sort/dedup, whole H and infallible Box recovery are not covered.

use super::producer::Producers;
use super::source_tests::{LIMITS, SESSION};
use super::values::ValueConstructionStop;
use crate::model_subject::ModelInstance;
use crate::simulation::model::{DiagnosticValueBuild, ExpansionLimits, UniverseError};
use crate::simulation::protocol::{ProtocolSystem, Sc};
use crate::simulation::ExpansionStop;
use filament_checked::key::DeclarationKey;
use filament_exact::{Cancel, CancelCause, ObjectReference, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticStop, DiagnosticUsage};
use ix_trace_rs::trace;
use std::cell::RefCell;
use std::collections::BTreeMap;

const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: Boolean) on origin {
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#;

fn key(name: &str) -> DeclarationKey {
    DeclarationKey {
        package: "example/config-version".to_owned(),
        node: format!("ix://example/config-version/{name}"),
    }
}

/// The real model document extends the ORIGINAL declaration vocabulary as in
/// semantics/model_operations::add_sub_type; native admission builds all IDs.
fn fixture(run: impl FnOnce(ProtocolSystem<'_, Sc>, ProtocolSystem<'_, Sc>)) {
    let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("original model IR document");
    let sub = "ix://example/config-version/Sub";
    document["types"]
        .as_array_mut()
        .unwrap()
        .push(serde_json::json!({
            "identity": sub, "displayName": sub,
            "kind": {"module": "example/config-version", "name": "object_type"},
            "roles": [], "origin": {"generated": {
                "generatorIdentity": sub, "generatorVersion": "1.0.0", "inputIdentities": [sub]
            }},
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "supertypes": ["ix://example/config-version/ConfigVersion"],
            "fields": [], "operations": []
        }));
    let population = document["populations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|population| population["identity"] == "ix://example/config-version/config_history")
        .expect("the original declared population");
    population["members"]
        .as_array_mut()
        .unwrap()
        .push(serde_json::json!(sub));
    let mut second = population.clone();
    let second_identity = "ix://example/config-version/config_history_again";
    second["identity"] = serde_json::json!(second_identity);
    second["displayName"] = serde_json::json!(second_identity);
    second["origin"] = serde_json::json!({"generated": {
        "generatorIdentity": second_identity, "generatorVersion": "1.0.0",
        "inputIdentities": [second_identity]
    }});
    document["populations"].as_array_mut().unwrap().push(second);
    let bytes = serde_json::to_vec(&document).expect("authored native model document");
    let models = fsl_model_intake::package_input([bytes.as_slice()])
        .expect("native IR admission of the actual subtype");
    let snapshot = serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "stored-over-state"},
        "observation": "current", "model": {"identity": "example/config-version"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://example/config-version/config_history",
            "complete": true, "objects": [{"key": "c1", "type": sub,
                "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}}]},
            {"population": second_identity, "complete": true,
             "objects": [{"key": "c1", "type": sub,
                "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}}]}]
    }))
    .expect("the actual typed initial snapshot");
    let universes = ["config_history", "config_history_again"]
        .into_iter()
        .map(|population| crate::simulation::model::PopulationUniverse {
            population: key(population),
            keys: vec!["c1".to_owned()],
        })
        .collect();
    super::over_domain_tests::fixture_source_with_models_snapshot_and_universes(
        SOURCE, &models, &snapshot, universes, run,
    );
}

#[derive(Debug)]
enum Failure {
    Expansion(ExpansionStop),
    Universe(UniverseError),
    Reference(InternalFault),
}
struct Attempt {
    result: Result<(), Failure>,
    first: Option<ValueConstructionStop>,
    native: Option<DiagnosticStop>,
    instances: Vec<ModelInstance>,
    references: Vec<(ObjectReference, ObjectReference)>,
    expected: Vec<(ObjectReference, ObjectReference)>,
    usage: DiagnosticUsage,
}
fn unwind() -> ExpansionStop {
    crate::simulation::ExpansionStop {
        cause: crate::simulation::model::EXHAUSTED,
        limit: None,
        allocation_requested: None,
        kernel: None,
    }
}
fn attempt(system: ProtocolSystem<'_, Sc>, retained: u64, work: u64, cancelled: bool) -> Attempt {
    // All authentic original inputs and independent ordinary oracles are
    // obtained before creating the measured request owner.
    let parameter = system
        .model
        .type_identity(&key("ConfigVersion"))
        .expect("declared type");
    let admitted = system
        .model
        .type_identity(&key("Sub"))
        .expect("actual admitted subtype");
    assert_ne!(parameter, admitted);
    let expected_instances = system
        .model
        .instances(&ValueType::Reference(parameter.clone()))
        .expect("the ordinary native instance query");
    assert_eq!(
        expected_instances.len(),
        1,
        "same actual key across overlapping populations is one instance"
    );
    assert_eq!(
        expected_instances[0].population,
        key("config_history"),
        "first canonical population remains authority"
    );
    let expected: Vec<_> = expected_instances
        .iter()
        .map(|instance| {
            let bound = system
                .model
                .bound_reference(parameter.clone(), instance)
                .unwrap();
            let written = system
                .model
                .written_reference(parameter.clone(), instance)
                .unwrap();
            assert_eq!(bound.object_type(), &parameter);
            assert_eq!(written.object_type(), &admitted);
            assert_ne!(bound.object_type(), written.object_type());
            (bound, written)
        })
        .collect();
    let request = Cancel::new();
    let _polls = request.count_charges();
    let owner = DiagnosticBudget::new(
        retained,
        filament_exact::ScalarLimits {
            work_units: work,
            ..LIMITS
        },
        &request,
    );
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let model = system.model.for_diagnostics(
        &owner,
        ExpansionLimits {
            max_candidates: 1000,
        },
    );
    let producers = RefCell::new(Producers::new(&owner));
    let first = RefCell::new(None);
    let construct = |build: &mut DiagnosticValueBuild<'_>| match producers
        .borrow_mut()
        .construct_value(build, SESSION)
    {
        Ok(value) => Ok(value),
        Err(original) => {
            if first.borrow().is_none() {
                *first.borrow_mut() = Some(original);
            }
            Err(unwind())
        }
    };
    let mut instances = Vec::new();
    let mut references = Vec::new();
    let result = (|| {
        instances = model
            .reference_instances_with_constructor(&parameter, IdentityLimits::default(), &construct)
            .map_err(Failure::Expansion)?
            .map_err(Failure::Universe)?;
        assert_eq!(instances, expected_instances);
        for instance in &instances {
            let bound = model
                .bound_reference_with_constructor(&parameter, instance, &construct)
                .map_err(Failure::Expansion)?
                .map_err(Failure::Reference)?;
            let written = model
                .written_reference_with_constructor(&parameter, instance, &construct)
                .map_err(Failure::Expansion)?
                .map_err(Failure::Reference)?;
            references.push((bound, written));
        }
        Ok(())
    })();
    let native = model.take_diagnostic_stop();
    assert_eq!(request.charges(), 0, "ordinary verdict token is untouched");
    assert_eq!(request.tripped(), None);
    Attempt {
        result,
        first: first.into_inner(),
        native,
        instances,
        references,
        expected,
        usage: owner.usage(),
    }
}
fn assert_expansion_failure(attempt: &Attempt) {
    match &attempt.result {
        Err(Failure::Expansion(original)) => assert!(
            owned_stop(attempt),
            "generic unwind {original:?} lost its original owner stop: {:?}",
            attempt.first,
        ),
        Err(Failure::Universe(original)) => {
            panic!("owner stop was replaced by native universe error: {original:?}")
        }
        Err(Failure::Reference(original)) => {
            panic!("owner stop was replaced by native reference error: {original:?}")
        }
        Ok(()) => panic!("denied original request published success"),
    }
}
fn owned_stop(attempt: &Attempt) -> bool {
    matches!(
        &attempt.first,
        Some(ValueConstructionStop::Projection(
            super::admission::ProjectionStop::Owned(
                BudgetStop::Limit(_) | BudgetStop::Accounting(_) | BudgetStop::Cancelled(_)
            )
        ))
    )
}

#[trace("FR-125-AC-9", "FR-125-AC-19", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn source_and_bare_paid_reference_builder_preserves_declared_and_admitted_types() {
    fixture(|source, bare| {
        let source = attempt(source, 100_000_000, 100_000_000, false);
        let bare = attempt(bare, 100_000_000, 100_000_000, false);
        for actual in [&source, &bare] {
            assert!(actual.result.is_ok(), "{:?}", actual.result);
            assert!(actual.first.is_none(), "{:?}", actual.first);
            assert!(actual.native.is_none(), "{:?}", actual.native);
            assert_eq!(actual.references, actual.expected);
            assert_eq!(actual.instances.len(), 1);
            let (declared, admitted) = &actual.references[0];
            assert_eq!(declared.universe(), admitted.universe());
            assert_eq!(declared.object(), admitted.object());
            assert_ne!(declared.object_type(), admitted.object_type());
        }
        assert_eq!(source.references, bare.references);
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_role_reference_request_zero_exact_and_neighbors_keep_typed_prefix() {
    let mut costs = BTreeMap::new();
    fixture(|source, bare| {
        for (route, system) in [("source", source), ("bare", bare)] {
            let actual = attempt(system, 100_000_000, 100_000_000, false);
            assert!(actual.result.is_ok());
            assert_eq!(actual.references, actual.expected);
            assert!(actual.usage.retained_bytes > 0 && actual.usage.work_units > 0);
            costs.insert(route, actual.usage);
        }
    });
    for extra in [0, 1] {
        fixture(|source, bare| {
            for (route, system) in [("source", source), ("bare", bare)] {
                let cost = costs[route];
                let actual = attempt(
                    system,
                    cost.retained_bytes + extra,
                    cost.work_units + extra,
                    false,
                );
                assert!(actual.result.is_ok(), "{:?}", actual.result);
                assert_eq!(actual.references, actual.expected);
                assert_eq!(actual.usage, cost);
                assert!(actual.first.is_none());
            }
        });
    }
    for deny_work in [false, true] {
        for zero in [false, true] {
            fixture(|source, bare| {
                for (route, system) in [("source", source), ("bare", bare)] {
                    let cost = costs[route];
                    let retained = if deny_work {
                        cost.retained_bytes
                    } else if zero {
                        0
                    } else {
                        cost.retained_bytes - 1
                    };
                    let work = if !deny_work {
                        cost.work_units
                    } else if zero {
                        0
                    } else {
                        cost.work_units - 1
                    };
                    let actual = attempt(system, retained, work, false);
                    assert_expansion_failure(&actual);
                    assert!(actual.usage.retained_bytes <= retained);
                    assert!(actual.usage.work_units <= work);
                    assert!(actual.references.len() <= actual.expected.len());
                    assert_eq!(
                        actual.references.as_slice(),
                        &actual.expected[..actual.references.len()]
                    );
                }
            });
        }
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_role_reference_cancellation_precedes_any_query_or_constructor_copy() {
    fixture(|source, bare| {
        for system in [source, bare] {
            let actual = attempt(system, 100_000_000, 100_000_000, true);
            assert_expansion_failure(&actual);
            assert!(actual.references.is_empty());
            assert!(actual.instances.is_empty());
            assert_eq!(actual.usage.retained_bytes, 0);
            assert_eq!(actual.usage.work_units, 0);
        }
    });
}
