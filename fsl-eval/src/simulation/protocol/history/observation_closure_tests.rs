// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native observer/closure constructor controls, not an H oracle.

use filament_exact::{Cancel, CancelCause};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
use fsl_semantics::model::observation::{
    DocumentRef, ModelFacts, Observation, ObservationPreparationError,
};
use ix_trace_rs::trace;

use super::admission::ProjectionStop;
use super::values::{NativeValues, ValueConstructionStop};
use crate::simulation::protocol::{ProtocolSystem, Sc};

type NativeObservation = Result<(Observation, ModelFacts), ObservationPreparationError>;

fn prepare(
    system: &ProtocolSystem<'_, Sc>,
    bytes: u64,
    cancel: bool,
) -> (
    Result<NativeObservation, ValueConstructionStop>,
    DiagnosticUsage,
) {
    // Original first-state generation is fixture setup, outside this measured
    // observer component. The full paid generator/factory has separate tests.
    let state = system
        .model
        .precheck_observation(&crate::simulation::test_route::root(
            &crate::simulation::test_route::bounds(),
        ))
        .expect("original first-state generation succeeds")
        .expect("original first state");
    let owner = DiagnosticBudget::new(bytes, super::source_tests::LIMITS, &Cancel::new());
    if cancel {
        owner.cancel(CancelCause::Requested);
    }
    let mut values = NativeValues::new(&owner);
    let fields = system.model.try_for_each_prepared_field_product(
        &mut |_| super::driver::work(&owner),
        &mut |fields| values.retain_state_fields(fields),
        &mut |original| {
            ProjectionStop::ObservationPreparation(ObservationPreparationError::Native(original))
        },
    );
    if let Err(original) = fields {
        return (
            Err(ValueConstructionStop::Projection(original)),
            owner.usage(),
        );
    }
    let mut identity = Some(DocumentRef {
        authority: "test".to_owned(),
        identity: "closure-component".to_owned(),
    });
    let mut produced = None;
    let construction = values.construct_value(
        &mut |_, _, admission| {
            produced = Some(
                system
                    .model
                    .reference_model()
                    .prepared_observation_with_budget(
                        state.state(),
                        identity.take().expect("original document moves once"),
                        admission.bounds(),
                        admission.storage(),
                    ),
            );
            Ok(None)
        },
        super::source_tests::SESSION,
    );
    let result = match construction {
        Err(original) => Err(original),
        Ok(None) => Ok(produced.expect("actual metadata constructor invoked once")),
        Ok(Some(_)) => panic!("the observer returns metadata, not a Value"),
    };
    (result, owner.usage())
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FR-120-AC-29")]
#[test]
fn source_and_strict_bare_observer_reuse_native_policy_with_exact_first_denials() {
    super::over_domain_tests::fixture("Boolean", |source, bare| {
        for system in [&source, &bare] {
            let state = system
                .model
                .precheck_observation(&crate::simulation::test_route::root(
                    &crate::simulation::test_route::bounds(),
                ))
                .expect("original first-state generation succeeds")
                .expect("native first state");
            let kit = super::test_kit::kit();
            let oracle = system
                .model
                .reference_model()
                .observation(
                    state.state(),
                    DocumentRef {
                        authority: "test".to_owned(),
                        identity: "closure-component".to_owned(),
                    },
                    &kit.0,
                    &kit.1,
                )
                .expect("original ordinary observation outside diagnostic grant");
            assert!(
                system.model.prepared_precheck_context().is_none(),
                "no native O was installed by this component fixture"
            );
            let (result, exact) = prepare(system, 100_000_000, false);
            let Ok(Ok((observation, facts))) = result else {
                panic!("actual paid native observer")
            };
            // Native semantic equality is only this assertion's ordinary
            // oracle; it is not a production comparator or funding claim.
            // A closure's `Debug` names only the kind of each attribute value.
            assert_eq!(
                observation.environment.objects().same(
                    oracle.environment.objects(),
                    &filament_exact::Bounds::new(
                        filament_exact::ValueLimits {
                            integer_bits: 1 << 20,
                            decimal_digits: 1 << 20,
                            scale_expansion: 1 << 20,
                            text_input_bytes: 1 << 20,
                            text_scalars: 1 << 20,
                            normalized_scalars: 1 << 20,
                            unit_edges: 1 << 20,
                            value_occurrences: 1 << 20,
                        },
                        filament_exact::Cancel::new(),
                    ),
                    &filament_exact::StorageBudget::new(
                        filament_exact::StorageClass::Builder,
                        1 << 30
                    ),
                ),
                Ok(true)
            );
            let mut roots = 0usize;
            facts
                .try_for_each_node_with_work(
                    &mut |_| Ok::<_, core::convert::Infallible>(()),
                    &mut |_| {
                        roots += 1;
                        Ok(())
                    },
                )
                .unwrap();
            assert!(
                roots > 0,
                "retain the actual facts product, not a guessed root list"
            );
            assert!(exact.retained_bytes > 0);
            // The least retained grant the observer completes under.
            let (mut low, mut high) = (0, 100_000_000);
            while low < high {
                let middle = low + (high - low) / 2;
                if matches!(prepare(system, middle, false).0, Ok(Ok(_))) {
                    high = middle;
                } else {
                    low = middle + 1;
                }
            }
            assert!(low >= exact.retained_bytes);
            let (result, usage) = prepare(system, low - 1, false);
            assert!(
                !matches!(result, Ok(Ok(_))),
                "one byte below the least grant refuses"
            );
            assert!(usage.retained_bytes < low);
            assert!(matches!(prepare(system, low, false).0, Ok(Ok(_))));
            let (result, usage) = prepare(system, low, true);
            assert!(matches!(
                result,
                Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                    BudgetStop::Cancelled(CancelCause::Requested)
                )))
            ));
            assert_eq!(usage, DiagnosticUsage { retained_bytes: 0 });
        }
    });
}
