// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual native input-root preparation controls, not a history oracle.

use filament_exact::{Cancel, CancelCause, Value};
use filament_exact::{Charge, ChargePoint, Integer};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
use ix_trace_rs::trace;

use super::super::admission::ProjectionStop;
use super::super::native::Stop;
use super::super::producer::Producers;
use super::PreparedDataRoots;

fn with_body(run: impl FnOnce(&filament_checked::CheckedBody)) {
    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original model input");
    super::super::source_tests::with_source(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
model M = "example/config-version";
function literal_root using v(): String pure { "héllo🌱" }
"#,
        &models,
        |source, _| {
            let function = source
                .checked()
                .functions()
                .function_state(0)
                .expect("actual checked native function");
            run(function.body().body());
        },
    );
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn setup_registers_actual_evaluator_view_inputs_and_only_one_repeated_root() {
    with_body(|body| {
        let filament_checked::NodeKind::Literal(source) = body.root().kind() else {
            panic!("actual source literal")
        };
        let native_node = body.root();
        let filament_checked::NodeKind::Literal(native) = native_node.kind() else {
            panic!("actual native literal")
        };
        let (Value::String(source_text), Value::String(native_text)) = (&source.0, &native.0)
        else {
            panic!("native String literal")
        };
        assert_eq!(source_text, native_text);
        assert_eq!(
            source_text.as_ptr(),
            native_text.as_ptr(),
            "FR-400: the source view and the evaluator view are one buffer, no second arena"
        );
        let owner = DiagnosticBudget::new(
            1_000_000,
            super::super::source_tests::LIMITS,
            &Cancel::new(),
        );
        let mut producers = Producers::new(&owner);
        let mut roots = PreparedDataRoots::new(&owner, &producers)
            .unwrap_or_else(|_| panic!("same original request owner"));
        roots
            .source_body(body, &mut producers)
            .unwrap_or_else(|_| panic!("real native input visitor and original retainer"));
        assert_eq!(roots.values.len(), 1);
        assert_eq!(roots.types.len(), 1);
        assert!(std::ptr::eq(roots.values[0], &native.0));
        assert!(std::ptr::eq(roots.values[0], &source.0));
        let before = owner.usage();
        roots
            .source_body(body, &mut producers)
            .unwrap_or_else(|_| panic!("same input roots"));
        assert_eq!(roots.values.len(), 1);
        assert_eq!(roots.types.len(), 1);
        assert_eq!(
            owner.usage().retained_bytes,
            before.retained_bytes,
            "repeated original root scan creates no owned input or root slot"
        );
        assert!(owner.usage().work_units > before.work_units);
    });
}

fn inspect(
    body: &filament_checked::CheckedBody,
    bytes: u64,
    work: u64,
    prefix: u64,
) -> (Result<(), Stop>, DiagnosticUsage) {
    let mut limits = super::super::source_tests::LIMITS;
    limits.work_units = work;
    let owner = DiagnosticBudget::new(bytes, limits, &Cancel::new());
    owner
        .retain(prefix)
        .expect("explicit preconsumed setup grant");
    let mut producers = Producers::new(&owner);
    let result = PreparedDataRoots::new(&owner, &producers)
        .and_then(|mut roots| roots.source_body(body, &mut producers));
    (result, owner.usage())
}

#[trace("FR-226-AC-13")]
#[test]
fn native_input_preparation_preserves_zero_exact_preconsumed_work_storage_and_owner() {
    with_body(|body| {
        let (result, exact) = inspect(body, 1_000_000, 1_000_000, 0);
        assert!(result.is_ok());
        assert!(exact.retained_bytes > 0 && exact.work_units > 0);
        for bytes in [
            0,
            exact.retained_bytes - 1,
            exact.retained_bytes,
            exact.retained_bytes + 1,
        ] {
            let (result, usage) = inspect(body, bytes, exact.work_units + 1, 0);
            assert_eq!(result.is_ok(), bytes >= exact.retained_bytes);
            if bytes < exact.retained_bytes {
                assert!(matches!(
                    result,
                    Err(Stop::Projection(ProjectionStop::Owned(BudgetStop::Limit(
                        _
                    ))))
                ));
                assert!(usage.retained_bytes <= bytes);
            }
        }
        let prefix = 17;
        let (result, usage) = inspect(
            body,
            exact.retained_bytes + prefix,
            exact.work_units + 1,
            prefix,
        );
        assert!(result.is_ok());
        assert_eq!(usage.retained_bytes, exact.retained_bytes + prefix);
        for work in [
            0,
            exact.work_units - 1,
            exact.work_units,
            exact.work_units + 1,
        ] {
            let (result, usage) = inspect(body, exact.retained_bytes, work, 0);
            assert_eq!(result.is_ok(), work >= exact.work_units);
            if work < exact.work_units {
                assert!(matches!(
                    result,
                    Err(Stop::Projection(ProjectionStop::Owned(
                        BudgetStop::Accounting(_)
                    )))
                ));
                assert!(usage.work_units <= work);
            }
        }
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(
            exact.retained_bytes,
            super::super::source_tests::LIMITS,
            &request,
        );
        owner.cancel(CancelCause::Requested);
        let mut producers = Producers::new(&owner);
        let result = PreparedDataRoots::new(&owner, &producers)
            .and_then(|mut roots| roots.source_body(body, &mut producers));
        assert!(matches!(
            result,
            Err(Stop::Projection(ProjectionStop::Owned(
                BudgetStop::Cancelled(CancelCause::Requested)
            )))
        ));
        assert_eq!(request.tripped(), None);
        let other = DiagnosticBudget::new(
            exact.retained_bytes,
            super::super::source_tests::LIMITS,
            &request,
        );
        assert!(matches!(
            PreparedDataRoots::new(&other, &producers),
            Err(Stop::Frame(
                fsl_foundation::diagnostic::DiagnosticFrameError::Fault(_)
            ))
        ));
        assert_eq!(
            other.usage(),
            DiagnosticUsage {
                work_units: 0,
                retained_bytes: 0
            }
        );
    });
}

/// This is the REAL Source factory's independent no-endpoint proof, using the
/// original successful Source constructor and retained stored OVER product.
/// It deliberately has no prepared first O and no diagnostic grant to spend.
#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_source_and_bare_factories_prove_empty_endpoints_without_missing_o_or_owner_work() {
    super::super::over_domain_tests::fixture("Boolean", |source, package| {
        for system in [source, package] {
            assert!(!super::super::entry::has_endpoints(&system.program));
            assert!(system.model.prepared_precheck_state().is_none());
            assert!(system.model.prepared_precheck_context().is_none());
            assert!(system.over_values.len() > 0);
            let mut limits = super::super::source_tests::LIMITS;
            limits.work_units = 0;
            let grant = fsl_foundation::budget::DiagnosticGrant {
                retained_bytes: 0,
                scalar_limits: limits,
                max_candidates: 0,
            };
            let request = Cancel::new();
            let owner = grant.budget(&request);
            owner.cancel(CancelCause::Requested);
            let diagnostics = super::LoadBufferingDiagnostics::new(&owner, &grant);
            let identity = filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: filament_semantic_value::identity_limits::DEFAULT_IDENTITY_INPUT_BYTES,
            };
            let produced = if system.protocol.is_some() {
                diagnostics.run_system::<(), _>(
                    system,
                    identity,
                    super::super::source_tests::SESSION,
                    &mut |_, _, _| panic!("proven empty endpoints prepare no report point"),
                )
            } else {
                diagnostics.run_system::<(), _>(
                    system,
                    identity,
                    super::super::source_tests::SESSION,
                    &mut |_, _, _| panic!("proven empty endpoints prepare no report point"),
                )
            };
            let Ok((completion, at)) = produced else {
                panic!("the original endpoint owner proves a real empty relation")
            };
            assert!(completion.warnings.is_empty());
            assert!(completion.stop.is_none());
            assert!(at.is_none());
            assert_eq!(
                owner.usage(),
                DiagnosticUsage {
                    retained_bytes: 0,
                    work_units: 0
                }
            );
            assert_eq!(
                request.tripped(),
                None,
                "diagnostic cancellation never trips verdict owner"
            );
        }
    });
}

/// Both paths use the same existing retainer walk; only the second path
/// actually makes an outgoing native NodeKey clone. A borrowed facts/root
/// collector must not charge that separate native handle a second time.
#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn prepared_native_node_registration_excludes_an_unmade_outgoing_copy() {
    super::super::source_tests::with_fixture(|_source, _value, origins| {
        let node = origins
            .population()
            .expect("actual Source population authority");
        let run = |copy: bool| {
            let owner = DiagnosticBudget::new(
                10_000_000,
                super::super::source_tests::LIMITS,
                &Cancel::new(),
            );
            let mut producers = Producers::new(&owner);
            producers
                .retain_prepared_node(node)
                .unwrap_or_else(|_| panic!("original root pin"));
            let before = owner.usage();
            let outgoing = if copy {
                producers
                    .retain_node(node)
                    .unwrap_or_else(|_| panic!("actual outgoing node"));
                super::super::driver::work(&owner, 1)
                    .unwrap_or_else(|_| panic!("actual shallow clone work"));
                Some(node.clone())
            } else {
                producers
                    .retain_prepared_node(node)
                    .unwrap_or_else(|_| panic!("same borrowed root"));
                None
            };
            let after = owner.usage();
            if let Some(outgoing) = outgoing.as_ref() {
                assert_eq!(outgoing.package().as_ptr(), node.package().as_ptr());
            }
            (
                after.retained_bytes - before.retained_bytes,
                after.work_units - before.work_units,
            )
        };
        let (borrowed_bytes, borrowed_work) = run(false);
        let (copied_bytes, copied_work) = run(true);
        assert_eq!(
            copied_bytes,
            borrowed_bytes + 8,
            "only the actual native outgoing handle differs"
        );
        assert_eq!(
            copied_work,
            borrowed_work + 1,
            "both retainers use the same walk; the caller funds its actual clone"
        );
        assert!(borrowed_work > 0);
    });
}

/// Exercise the actual generic point-column consumer with real checked source
/// rows. A fallible child must run before admission of its enclosing new slot;
/// this is not a wire-codec, native history or Complete oracle.
#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn point_column_preserves_late_child_denial_before_its_parent_slot() {
    super::super::source_tests::with_fixture(|source, _value, _origins| {
        let (prepared_bytes, first, child_bytes) = {
            let owner = DiagnosticBudget::new(
                10_000_000,
                super::super::source_tests::LIMITS,
                &Cancel::new(),
            );
            let mut producers = Producers::new(&owner);
            let points = super::prepare_source_points(
                source.checked(),
                &[],
                &owner,
                &mut producers,
                super::super::source_tests::SESSION,
            )
            .unwrap_or_else(|_| panic!("actual native point preparation"));
            let prepared_bytes = owner.usage().retained_bytes;
            let mut first = None;
            points
                .try_for_each_occurrence(&owner, &mut |index, occurrence| {
                    if first.is_none() {
                        if let Some((_, origin)) = occurrence {
                            first = Some((index, origin.role().as_str().len()));
                        }
                    }
                    Ok::<_, core::convert::Infallible>(())
                })
                .expect("original point owner")
                .expect("infallible borrowed observation");
            let (first, length) = first.expect("fixture has actual source occurrence");
            assert!(length > 0);
            (
                prepared_bytes,
                first,
                u64::try_from(length).expect("fixture length"),
            )
        };
        let slot_bytes = u64::try_from(
            std::mem::size_of::<Option<String>>()
                + std::mem::size_of::<Option<filament_exact::NodeKey>>(),
        )
        .expect("actual target slots");
        let prefix = prepared_bytes + u64::try_from(first).expect("actual row index") * slot_bytes;
        for remaining in [0, child_bytes - 1, child_bytes] {
            let owner = DiagnosticBudget::new(
                prefix + remaining,
                super::super::source_tests::LIMITS,
                &Cancel::new(),
            );
            let mut producers = Producers::new(&owner);
            let points = super::prepare_source_points(
                source.checked(),
                &[],
                &owner,
                &mut producers,
                super::super::source_tests::SESSION,
            )
            .unwrap_or_else(|_| panic!("same actual point setup fits measured prefix"));
            assert_eq!(owner.usage().retained_bytes, prepared_bytes);
            let mut called = 0;
            let result = super::prepare_wire_points(&points, &owner, &mut |_, origin, owner| {
                called += 1;
                let source = origin.role().as_str();
                let bytes = u64::try_from(source.len()).expect("actual role length");
                owner.charge(
                    filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                        .work(filament_exact::Integer::from(bytes)),
                )?;
                owner.retain(bytes)?;
                let mut copied = String::new();
                copied.try_reserve_exact(source.len()).map_err(|_| {
                    fsl_foundation::budget::DiagnosticProjectionError::Allocation {
                        requested: bytes,
                    }
                })?;
                copied.push_str(source);
                Ok(copied)
            });
            assert_eq!(called, 1, "child is attempted before its parent slot grant");
            if remaining < child_bytes {
                assert!(matches!(
                    result,
                    Err(super::SetupStop::Point(
                        fsl_foundation::budget::DiagnosticProjectionError::Budget(
                            BudgetStop::Limit(_)
                        )
                    ))
                ));
                assert_eq!(owner.usage().retained_bytes, prefix);
            } else {
                assert!(matches!(
                    result,
                    Err(super::SetupStop::Native(native))
                        if matches!(native.as_ref(), Stop::Projection(ProjectionStop::Owned(BudgetStop::Limit(_))))
                ));
                assert_eq!(owner.usage().retained_bytes, prefix + child_bytes);
            }
        }
    });
}

/// Observe the REAL original holder allocations after fixture admission.
/// This checks setup prefixes, not physical recovery of infallible Arc::new.
#[trace("FR-226-AC-13")]
#[test]
fn diagnostic_context_holders_are_admitted_at_each_actual_construction_step() {
    fn inspect(
        model: crate::simulation::model::ModelSystem<'_>,
        bytes: u64,
        work: u64,
        allocations: u64,
    ) {
        let verdict = Cancel::new();
        let owner = DiagnosticBudget::new(
            bytes,
            filament_exact::ScalarLimits {
                work_units: work,
                ..super::super::source_tests::LIMITS
            },
            &verdict,
        );
        let mut outcome = None;
        let observed = crate::test_support::count_allocations(|| {
            outcome = Some(model.for_diagnostics_with_budget(
                &owner,
                crate::simulation::model::ExpansionLimits { max_candidates: 1 },
            ));
        });
        // Each budget charge creates the caller's short lived invocation
        // meter. Measure those same admitted and denied charge attempts on a
        // paired owner so this assertion isolates the constructor's retained
        // holder allocations from its accounting-call machinery.
        let charge_attempts: u64 = if work == 0 {
            1
        } else if work == 1 || bytes < 264 {
            2
        } else {
            3
        };
        let baseline_owner = DiagnosticBudget::new(
            0,
            filament_exact::ScalarLimits {
                work_units: work,
                ..super::super::source_tests::LIMITS
            },
            &Cancel::new(),
        );
        let charge_baseline = crate::test_support::count_allocations(|| {
            for attempt in 0..charge_attempts {
                let charged = baseline_owner
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(1_u64)));
                assert_eq!(charged.is_ok(), attempt < work);
            }
        });
        assert_eq!(
            observed - charge_baseline,
            allocations,
            "the next holder is not allocated ahead of its retained-byte admission"
        );
        let outcome = outcome.expect("actual original constructor ran once");
        if work < 3 {
            assert!(matches!(outcome, Err(BudgetStop::Accounting(_))));
            assert!(owner.usage().work_units <= work);
        } else if bytes < 528 {
            assert!(matches!(outcome, Err(BudgetStop::Limit(_))));
            assert_eq!(
                owner.usage().retained_bytes,
                if bytes >= 264 { 264 } else { 0 }
            );
        } else {
            assert!(outcome.is_ok());
            assert_eq!(owner.usage().retained_bytes, 528);
            assert_eq!(owner.usage().work_units, 3);
        }
        assert_eq!(verdict.tripped(), None);
    }
    // Warm only the existing observer; native fixture construction remains
    // outside every measured diagnostic constructor invocation.
    let _ = crate::test_support::count_allocations(|| {});
    for (bytes, work, allocations) in [
        (0, 10, 0),
        (264, 10, 1),
        (527, 10, 1),
        (528, 10, 2),
        (529, 10, 2),
        (1000, 0, 0),
        (1000, 1, 0),
        (1000, 2, 1),
        (1000, 3, 2),
        (1000, 4, 2),
    ] {
        super::super::over_domain_tests::fixture("Boolean", |source, package| {
            inspect(source.model, bytes, work, allocations);
            inspect(package.model, bytes, work, allocations);
        });
    }
}
