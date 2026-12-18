// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine checked Clock stages and original reference custody through FIRST/O.
//! Setup/oracles are not a complete H admission or native allocation proof.

use super::*;
use crate::simulation::protocol::history::admission::ProjectionStop;
use crate::simulation::protocol::history::native::{self, Stop};
use crate::simulation::protocol::history::values::BaselineRoots;
use crate::simulation::protocol::LoadBufferingDiagnostics;
use filament_checked::key::DeclarationKey;
use filament_exact::Value;
use filament_semantic_value::admission::PathStep;
use fsl_semantics::model::observation::{AdmissionFailure, Observation};

mod fixture;

struct ClockAttempt {
    result: Result<(), Stop>,
    native: Option<DiagnosticStop>,
    usage: DiagnosticUsage,
    exhausted: bool,
}

fn parent_origins<'o>(
    model: &ModelSystem<'_>,
    state: &ModelSimState,
    observation: &'o Observation,
) -> &'o fsl_semantics::model::object_environment::ReferenceOrigins {
    let population = &model.populations().first().expect("native population").key;
    let object = &state.state().populations[population]["c1"];
    let fields = model
        .reference_model()
        .fields_shared(&object.type_identity)
        .expect("original declaring fields")
        .expect("native type");
    let parent = fields
        .iter()
        .find(|field| field.name == "parent")
        .expect("actual reference field");
    let identity = model
        .reference_model()
        .field_identity(parent)
        .expect("original declaring identity");
    let (indices, _) = state
        .origin_custody()
        .expect("actual initial reader custody");
    let p = indices
        .population_node_with_work(population, &mut |_| Ok::<_, core::convert::Infallible>(()))
        .expect("original declaration/P lookup")
        .expect("authentic paired P");
    let origins = observation
        .environment
        .field_reference_origins(p, "c1", &identity)
        .expect("original raw parent occurrence survives");
    assert!(
        origins.population().is_none(),
        "the optional wrapper itself has no reference population"
    );
    assert_eq!(
        origins.population_at_path(&[PathStep::OptionValue]),
        Some(p),
        "P comes from original input evidence/catalog, not value equality"
    );
    origins
}

fn attempt(
    model: ModelSystem<'_>,
    retained: u64,
    work: u64,
    cancelled: bool,
    gc: bool,
) -> ClockAttempt {
    assert_eq!(
        model.clock_bits.len(),
        1,
        "the checker produced exactly one real Clock-bit declaration"
    );
    let clock = model.clock_bits[0].1.key.clone();
    let mut ordinary = model.generated_initial();
    let expected = ordinary
        .next()
        .expect("original staged FIRST")
        .expect("staged state generation succeeds");
    let second = ordinary
        .next()
        .expect("actual multi-member Clock-bit range")
        .expect("second state generation succeeds");
    drop(ordinary);
    let population = model.populations()[0].key.clone();
    assert!(matches!(
        expected.state().populations[&population]["c2"].fields[&clock],
        Value::Boolean(false)
    ));
    assert!(
        matches!(
            second.state().populations[&population]["c2"].fields[&clock],
            Value::Boolean(true)
        ),
        "last native holder varies fastest"
    );
    assert!(
        model.prepared_precheck_state().is_none(),
        "ordinary oracle did not warm the FIRST cache"
    );
    let cancel = Cancel::new();
    let _polls = cancel.count_charges();
    let owner = DiagnosticBudget::new(
        retained,
        filament_exact::ScalarLimits {
            work_units: work,
            ..LIMITS
        },
        &cancel,
    );
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let mut model = model.for_diagnostics(
        &owner,
        ExpansionLimits {
            max_candidates: 10_000,
        },
    );
    let mut producers = Producers::new(&owner);
    #[cfg(feature = "test-support")]
    let before = model.generated_initial_count();
    let result = native::prepare_precheck_observation(&mut model, &mut producers, SESSION);
    if result.is_ok() {
        #[cfg(feature = "test-support")]
        assert_eq!(
            model.generated_initial_count() - before,
            1,
            "only actual staged FIRST was pulled"
        );
        let (state, observation) = model
            .prepared_precheck_context()
            .expect("same original prepared context")
            .expect("native observer success")
            .expect("actual retained FIRST/O");
        same_state(state, &expected);
        let state_pointer = state as *const ModelSimState;
        let observation_pointer = observation as *const Observation;
        let (indices, writes) = state
            .origin_custody()
            .expect("original indices survive staged writes");
        let writes = writes.expect("real native staged writer produced its mask");
        assert_eq!(writes.len(), 2);
        for key in ["c1", "c2"] {
            assert!(
                writes.contains(&(population.clone(), key.to_owned(), clock.clone())),
                "only the actual Clock field was written"
            );
            assert!(matches!(
                state.state().populations[&population][key].fields[&clock],
                Value::Boolean(false)
            ));
        }
        let origins = parent_origins(&model, state, observation);
        let fields = model
            .reference_model()
            .fields_shared(&state.state().populations[&population]["c1"].type_identity)
            .expect("declared native data")
            .expect("native fields");
        if let Some(field) = fields.iter().find(|field| field.key == clock) {
            let identity = model
                .reference_model()
                .field_identity(field)
                .expect("actual exposed field identity");
            let p = indices
                .population_node_with_work(&population, &mut |_| {
                    Ok::<_, core::convert::Infallible>(())
                })
                .expect("native lookup")
                .expect("actual holder");
            assert!(observation
                .environment
                .field_reference_origins(p, "c1", &identity)
                .expect("written exposed data field has an explicit shadow")
                .is_empty());
        }
        // A bare Clock is normally omitted from native data fields. No FieldRef
        // is fabricated and no claim that this Clock previously carried P.
        if gc {
            let before = owner.usage();
            let copy = producers
                .copy_origins(origins)
                .expect("same-ledger original origin copy");
            assert_eq!(
                copy.population_at_path(&[PathStep::OptionValue]),
                origins.population_at_path(&[PathStep::OptionValue])
            );
            drop(copy);
            let first = owner.usage();
            let delta = (
                first.retained_bytes - before.retained_bytes,
                first.work_units - before.work_units,
            );
            let facts = model
                .prepared_precheck_observation_facts()
                .expect("paired native facts")
                .expect("actual facts product");
            let mut nodes = Vec::new();
            facts
                .try_for_each_node_with_work(
                    &mut |_| Ok::<_, core::convert::Infallible>(()),
                    &mut |node| {
                        nodes.push(node);
                        Ok(())
                    },
                )
                .expect("borrow only original facts roots for test liveness");
            let baseline = BaselineRoots {
                references: &[],
                contracts: &[],
                enum_members: &[],
                states: &[state.state()],
                origin_environments: &[&observation.environment],
                origin_indices: &[indices],
                origin_writes: &[writes],
                fields: &[],
                values: &[],
                types: &[],
                nodes: &nodes,
                origins: &[],
            };
            producers.collect(&[], &baseline).unwrap_or_else(|_| {
                panic!("actual same-ledger mark/sweep of state/custody/O/facts")
            });
            let before = owner.usage();
            let copy = producers
                .copy_origins(origins)
                .expect("actual GC retained the authentic backing/locus");
            assert_eq!(
                copy.population_at_path(&[PathStep::OptionValue]),
                origins.population_at_path(&[PathStep::OptionValue])
            );
            let after = owner.usage();
            assert_eq!(
                (
                    after.retained_bytes - before.retained_bytes,
                    after.work_units - before.work_units
                ),
                delta,
                "copy after GC must not repay authentic payload that should still be pinned"
            );
        }
        let (again, paired) = model
            .prepared_precheck_context()
            .expect("same cache")
            .expect("native O")
            .expect("FIRST");
        assert_eq!(again as *const _, state_pointer);
        assert_eq!(paired as *const _, observation_pointer);
        parent_origins(&model, again, paired);
    }
    let exhausted = matches!(model.prepared_precheck_state(), Some(None));
    let native = model.take_diagnostic_stop();
    assert_eq!(cancel.charges(), 0);
    assert_eq!(cancel.tripped(), None);
    ClockAttempt {
        result,
        native,
        usage: owner.usage(),
        exhausted,
    }
}

fn assert_owner_stop(actual: &ClockAttempt) {
    assert!(actual.result.is_err());
    assert!(!actual.exhausted, "denial is not native exhaustion");
    assert!(
        matches!(
            &actual.result,
            Err(Stop::Projection(ProjectionStop::Owned(
                BudgetStop::Limit(_) | BudgetStop::Accounting(_) | BudgetStop::Cancelled(_)
            )))
        ) || matches!(
            &actual.native,
            Some(DiagnosticStop::Budget(
                BudgetStop::Limit(_) | BudgetStop::Accounting(_) | BudgetStop::Cancelled(_)
            ))
        ),
        "original native owner stop must survive: {:?}",
        actual.native
    );
}

#[trace(
    "FR-230-AC-41",
    "FR-230-AC-42",
    "FR-126-AC-26",
    "FR-226-AC-9",
    "FR-226-AC-13"
)]
#[test]
fn checked_source_and_strict_bare_clock_first_keeps_actual_write_mask_and_reference_custody_through_gc(
) {
    fixture::with_models(|route, model| {
        let actual = attempt(model, 100_000_000, 10_000_000, false, true);
        assert!(actual.result.is_ok(), "{route}: {:?}", actual.native);
        assert!(actual.native.is_none());
        assert!(!actual.exhausted);
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FR-126-AC-26")]
#[test]
fn authenticated_clock_first_and_o_bounds_preserve_native_denial_and_cancellation() {
    let mut costs = BTreeMap::new();
    fixture::with_models(|route, model| {
        let actual = attempt(model, 100_000_000, 10_000_000, false, false);
        assert!(actual.result.is_ok(), "{:?}", actual.native);
        costs.insert(route.to_owned(), actual.usage);
    });
    for extra in [0, 1] {
        fixture::with_models(|route, model| {
            let n = costs[route];
            let actual = attempt(
                model,
                n.retained_bytes + extra,
                n.work_units + extra,
                false,
                false,
            );
            assert!(actual.result.is_ok(), "{route}: {:?}", actual.native);
            assert_eq!(actual.usage, n);
        });
    }
    for dimension in [false, true] {
        fixture::with_models(|route, model| {
            let n = costs[route];
            let actual = attempt(
                model,
                n.retained_bytes - u64::from(!dimension),
                n.work_units - u64::from(dimension),
                false,
                false,
            );
            assert_owner_stop(&actual);
        });
    }
    for (retained, work) in [(0, 10_000_000), (100_000_000, 0)] {
        fixture::with_models(|_, model| {
            let actual = attempt(model, retained, work, false, false);
            assert_owner_stop(&actual);
            assert!(actual.usage.retained_bytes <= retained);
            assert!(actual.usage.work_units <= work);
        });
    }
    fixture::with_models(|_, model| {
        let actual = attempt(model, 0, 0, true, false);
        assert_owner_stop(&actual);
        assert_eq!(actual.usage.retained_bytes, 0);
        assert_eq!(actual.usage.work_units, 0);
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn genuine_cached_observer_error_precedes_first_state_and_origin_preparation_fees() {
    for cancelled in [false, true] {
        super::with_models(Input::Snapshot, |route, model| {
            let original = model
                .generated_initial()
                .next()
                .expect("original reader state")
                .expect("fixture native state generation succeeds");
            let anchor = original.anchor().expect("original admitted anchor").clone();
            let mut raw = original.state().clone();
            let population = model.populations()[0].key.clone();
            let objects = std::sync::Arc::make_mut(
                raw.populations
                    .get_mut(&population)
                    .expect("actual population"),
            );
            let object = std::sync::Arc::make_mut(objects.get_mut("c1").expect("actual object"));
            let fields = model
                .reference_model()
                .fields_shared(&object.type_identity)
                .expect("native fields")
                .expect("type");
            let field = fields
                .iter()
                .find(|field| field.name == "versionNumber")
                .expect("actual required Integer field");
            object
                .fields
                .insert(field.key.clone(), Value::Boolean(true));
            // Original public refinement-image route; explicitly unauthenticated.
            // The ORIGINAL observer must detect the genuine wrong-typed field.
            let model = model
                .with_initial_states([(raw, anchor)])
                .expect("native image owner accepts state types");
            let state = model
                .precheck_observation()
                .expect("original first-state generation succeeds")
                .expect("original retained image state");
            assert!(state.origin_custody().is_none());
            assert!(
                model.observation_of(state).is_err(),
                "actual native observer rejects invalid field data"
            );
            let expected = model
                .prepared_precheck_context()
                .expect("real native O was attempted")
                .expect_err("native error is cached, not an empty O")
                .clone();
            let cancel = Cancel::new();
            let _polls = cancel.count_charges();
            let grant = fsl_foundation::budget::DiagnosticGrant {
                retained_bytes: 0,
                scalar_limits: filament_exact::ScalarLimits {
                    work_units: 0,
                    ..LIMITS
                },
                max_candidates: 10_000,
            };
            let owner = grant.budget(&cancel);
            if cancelled {
                owner.cancel(CancelCause::Requested);
            }
            let diagnostic = model.for_diagnostics(
                &owner,
                ExpansionLimits {
                    max_candidates: 10_000,
                },
            );
            let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
            let stream: crate::simulation::protocol::OwnedDiagnosticStream<()> = diagnostics
                .produce_unprepared_model_context(
                    diagnostic,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    SESSION,
                );
            let projected = stream.try_into_projected().unwrap_or_else(|_| {
                panic!("{route}: the production codec preserves the cached native O failure")
            });
            let fsl_foundation::budget::DiagnosticWarningStream::Incomplete {
                warnings,
                cause,
                usage,
            } = projected
            else {
                panic!("{route}: cached native O failure remains incomplete")
            };
            assert!(warnings.is_empty());
            assert_eq!(usage.retained_bytes, 0);
            assert_eq!(usage.work_units, 0);
            match (&expected, cause.native_stop()) {
                (
                    AdmissionFailure::Refused(expected),
                    Some(DiagnosticStop::AdmissionRefused(actual)),
                ) => assert_eq!(actual, expected),
                (
                    AdmissionFailure::Incomplete(expected),
                    Some(DiagnosticStop::AdmissionIncomplete(actual)),
                ) => assert_eq!(actual, expected),
                (AdmissionFailure::Fault(expected), Some(DiagnosticStop::Fault(actual))) => {
                    assert_eq!(actual, expected)
                }
                (expected, actual) => {
                    panic!("{route}: cached typed O cause preserved: {expected:?} -> {actual:?}")
                }
            }
            assert_eq!(owner.usage().retained_bytes, 0);
            assert_eq!(owner.usage().work_units, 0);
            assert_eq!(cancel.charges(), 0);
            assert_eq!(cancel.tripped(), None);
        });
    }
}
