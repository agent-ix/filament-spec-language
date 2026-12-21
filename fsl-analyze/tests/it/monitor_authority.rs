// SPDX-License-Identifier: AGPL-3.0-or-later

// The tested boundary retains original owner refusals inline after budget denial.
#![allow(clippy::result_large_err)]
//! FR-251 same-emission authority through genuine observation-owner admission.

mod agreement;
pub(crate) mod observation;

use filament_checked::model::temporal::TimeSourceKind;
use filament_exact::{Origin, Role, StorageBudget, StorageClass};
use filament_observation::authority::{self, progress, SubjectSelection};
use fsl_analyze::monitor_root::{
    AdmittedPlanAuthority, PlanAuthorityRefusal, PlanAuthorityRefusalCode, PlanAuthoritySelection,
    PlanAuthorityValidationCaps, PlanRoot, ProgressSelectionRefusalCode,
};

use ix_trace_rs::trace;

use crate::monitor_root::{authored, root_of, target, LIMITS};

fn bounded_model_step_order(
    root: &PlanRoot,
    limits: filament_canonical::Limits,
) -> Result<
    fsl_analyze::monitor_root::ModelStepOrder,
    fsl_analyze::monitor_root::ModelStepOrderRefusal,
> {
    let route = crate::route::TestRoot::new();
    let mut storage = StorageBudget::new(StorageClass::Builder, crate::route::STORAGE_BYTES);
    root.model_step_order(limits, route.bounds(), &mut storage)
}

/// The shared native budget for one handoff of `root`. Its read-storage limit
/// is the measured read storage of the strict read of `root`'s own emission,
/// so the fixture tracks the package the writer emits rather than a fixed
/// allowance that a larger package outgrows. No requirement these tests
/// trace sets a read-storage figure (FR-251-AC-46 and AC-48 bound the owner
/// admission and the canonical order); the exact and one-short read-storage
/// bounds are `complete_handoffs_measure_work_logical_storage_and_read_storage_on_one_budget`.
fn native_budget(root: &PlanRoot) -> filament_contract_model::NativeJoinBudget {
    filament_contract_model::NativeJoinBudget::new(100_000_000, 100_000_000)
        .with_read_storage_limit(strict_read_storage(root))
}

/// The read storage the strict read of `root`'s emission requests under an
/// unlimited read-storage allowance.
fn strict_read_storage(root: &PlanRoot) -> u64 {
    let mut budget = filament_contract_model::NativeJoinBudget::new(u64::MAX, u64::MAX)
        .with_read_storage_limit(u64::MAX);
    match filament_contract_model::read_checked_package_with_budget(
        root.emission().package().bytes(),
        LIMITS,
        root.emission().evidence(),
        &mut budget,
    ) {
        filament_contract_model::CheckedPackageBudgetedDispatchResult::AdmittedV2(_) => {
            budget.read_storage_consumed()
        }
        other => panic!("the fixture's own emission reads strictly: {other:?}"),
    }
}

fn native_locus() -> filament_contract_model::NativeJoinLocus {
    filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::ReachedRow(37),
        form: "fsl_authority_selection",
    }
}

fn tick_root() -> PlanRoot {
    let text = authored("always (holds(c.versionNumber = 2) implies eventually[0 ms, 3 ms] holds(c.versionNumber = 3))")
        .replace("time M dense unit ms;", "time M tick M::ConfigVersion::attemptUpdate period 2 ms unit ms;");
    root_of(&text, "C", &target()).unwrap()
}

fn limits() -> PlanAuthorityValidationCaps {
    PlanAuthorityValidationCaps {
        read: LIMITS,
        order: filament_canonical::Limits::new(1 << 20),
    }
}

fn node(key: filament_exact::NodeKey) -> progress::NodeIdentity {
    progress::NodeIdentity::from_key(key, authority::Limits::owner_max()).unwrap()
}

pub(crate) fn row(root: &PlanRoot) -> progress::AssociationRow {
    let source = &root
        .checked_unit()
        .package()
        .checker_record()
        .time_sources()[0];
    let claim = root.plan().subject();
    progress::AssociationRow {
        model: source.model.clone(),
        model_node: node(source.model_node.clone()),
        claim: progress::ClaimOccurrence::new(
            node(claim.clause_node().clone()),
            claim.occurrence().origin(),
        ),
        source: match &source.source {
            TimeSourceKind::Dense => progress::TimeSource::Dense,
            TimeSourceKind::Tick { operation, period } => progress::TimeSource::Tick {
                operation: operation.clone(),
                operation_node: node(source.tick_operation_anchor.as_ref().unwrap().clone()),
                period_numerator: period.numerator().to_string(),
                period_denominator: period.denominator().to_string(),
            },
        },
        unit: source.unit.clone(),
        unit_node: node(source.unit_node.clone()),
        time_dimension: node(source.time_dimension.clone()),
        observation_source: observation::source().as_str().to_owned(),
        observation_clock: "clock:monitor-events".to_owned(),
        observation_revision: "1".to_owned(),
    }
}

fn admit(
    root: PlanRoot,
    progress: Option<progress::View>,
    subject: &SubjectSelection,
    limits: PlanAuthorityValidationCaps,
) -> Result<AdmittedPlanAuthority, PlanAuthorityRefusal> {
    let source = root.checked_unit().source().identity().clone();
    let claim = root.plan().subject().clone();
    let mut budget = native_budget(&root);
    root.admit_authority(
        PlanAuthoritySelection {
            source: &source,
            claim: &claim,
            observation_subject: subject,
            observation_clock: &observation::clock(),
            observation_source: &observation::source(),
        },
        progress,
        limits,
        &mut budget,
        native_locus(),
    )
}

#[trace(
    "TC-1081",
    "FR-251-AC-45",
    "FR-251-AC-47",
    "FR-251-AC-48",
    "FR-251-AC-50"
)]
#[test]
fn genuine_tick_authority_retains_complete_original_values_and_same_emission() {
    let root = tick_root();
    let original_row = row(&root);
    let (progress, subject) = observation::admitted(Some(vec![original_row.clone()]));
    let owner_progress_pointer = progress.association_canonical_bytes().unwrap().as_ptr();
    let expected_progress = progress.association_canonical_bytes().unwrap().to_vec();
    let expected_order = bounded_model_step_order(&root, limits().order).unwrap();
    let original_package_bytes = root.emission().package().bytes().to_vec();
    let original_plan = root.plan().clone();
    let original_obligations = root.obligations().clone();
    let original_source = root.checked_unit().source().identity().clone();
    let complete_association = serde_json::to_value(progress.association().unwrap()).unwrap();
    let context = admit(root, Some(progress), &subject, limits()).unwrap();
    drop(subject);
    assert!(context
        .root()
        .checked_unit()
        .package()
        .checker_record()
        .time_sources()
        .iter()
        .any(|source| std::ptr::eq(source, context.checked_time_source())));
    assert!(matches!(
        context.checked_time_source().source,
        TimeSourceKind::Tick { .. }
    ));
    let exact: &filament_contract_model::CheckedRational = context.checked_tick_period().unwrap();
    assert_eq!(exact.numerator.as_ref(), "2");
    assert_eq!(exact.denominator.as_ref(), "1");
    assert_eq!(context.admitted_order(), expected_order.bytes());
    assert_eq!(context.progress_context(), expected_progress);
    assert_eq!(context.progress_context().as_ptr(), owner_progress_pointer);
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(context.progress_context()).unwrap(),
        complete_association
    );
    assert_ne!(context.progress_context(), context.progress().bytes());
    assert_eq!(
        context.progress().association().unwrap().rows(),
        &[original_row]
    );
    assert_eq!(context.root().plan(), &original_plan);
    assert_eq!(context.root().obligations(), &original_obligations);
    assert_eq!(
        context.root().checked_unit().source().identity(),
        &original_source
    );
    assert_eq!(
        context.root().emission().package().bytes(),
        original_package_bytes
    );
    let selection = context.root().plan().subject();
    let declaration = context
        .root()
        .emission()
        .temporal_binding_rows()
        .declaration(
            selection.clause_node(),
            selection.occurrence().origin().ordinal(),
        )
        .unwrap();
    assert_eq!(
        context
            .admitted_package()
            .monitor_plans()
            .next()
            .unwrap()
            .clause(),
        declaration
    );
    let binding = context.admission_binding();
    assert!(context.admitted_package().clone().retains(&binding));
    let independent = match filament_contract_model::read_checked_package(
        context.root().emission().package().bytes(),
        LIMITS,
        context.root().emission().evidence(),
    ) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("retained evidence strict read: {other:?}"),
    };
    assert!(
        !independent.retains(&binding),
        "equal-byte independent reads cannot replace the retained admission"
    );
}

/// FR-531-AC-32 / TC-1331: the admitted plan authority is the context used by
/// the final emission's real native identity join and selected type closure.
#[trace("TC-1331", "FR-531-AC-32")]
#[trace("FSpec-FR-322-AC-490")]
#[test]
fn retained_tick_plan_context_drives_native_join_and_type_closure() {
    use filament_contract_model::{SelectedMonitorClosureRows, SelectedMonitorTimeSource};

    let root = tick_root();
    let (view, subject) = observation::admitted(Some(vec![row(&root)]));
    let source = root.checked_unit().source().identity().clone();
    let claim = root.plan().subject().clone();
    let expected_plan = root.plan().clone();
    let expected_obligations = root.obligations().clone();
    let mut budget = native_budget(&root);
    let context = root
        .admit_authority(
            PlanAuthoritySelection {
                source: &source,
                claim: &claim,
                observation_subject: &subject,
                observation_clock: &observation::clock(),
                observation_source: &observation::source(),
            },
            Some(view),
            limits(),
            &mut budget,
            native_locus(),
        )
        .expect("the same-emission plan, order, and owner association admit");
    assert_eq!(context.root().plan(), &expected_plan);
    assert_eq!(context.root().obligations(), &expected_obligations);
    let before_borrows = budget.consumed();
    assert!(!context.admitted_order().is_empty());
    assert!(!context.progress_context().is_empty());
    assert_eq!(
        budget.consumed(),
        before_borrows,
        "borrowing admitted context does not charge native storage"
    );
    assert_eq!(
        context.progress_context().as_ptr(),
        context
            .progress()
            .association_canonical_bytes()
            .unwrap()
            .as_ptr()
    );

    let emission = context.root().emission();
    let package = context.admitted_package();
    let identity_rows = fsl_package::identity_rows(&emission, package, &mut budget)
        .expect("the final emission supplies its original identity rows");
    assert_eq!(
        identity_rows.declarations(),
        emission.selected_exact_declaration_rows()
    );
    assert_eq!(identity_rows.fields(), emission.selected_exact_field_rows());
    assert_eq!(
        identity_rows.source_records().len(),
        emission.selected_source_record_rows().len()
    );
    assert_eq!(
        identity_rows.source_unions(),
        emission.selected_source_union_rows()
    );
    let joined = identity_rows
        .selected(package, &mut budget)
        .expect("the native identity join accepts the same final emission");
    assert_eq!(
        joined.declaration_rows().count(),
        identity_rows.declarations().len()
    );
    assert_eq!(joined.field_rows(), identity_rows.fields());
    for row in identity_rows.source_records() {
        let projection = package
            .project_exact_type(&row.structural_node, &joined, &mut budget)
            .expect("the same-emission source record projects through IR");
        assert_eq!(projection.source_record_view(), Some(row));
        assert_eq!(
            projection.value_type(),
            &filament_exact::ValueType::Composite(row.record_key.clone())
        );
    }

    let mut type_budget = budget;
    let equality = fsl_package::equality_witness(&emission, package, &mut type_budget)
        .expect("the same emission supplies its equality rows");
    let source_enums =
        fsl_package::test_support::selected_source_enum_rows(&emission, &mut type_budget)
            .expect("the same emission supplies source enum rows");
    let model_shapes =
        fsl_package::test_support::selected_ir_model_enum_shape_rows(&emission, &mut type_budget)
            .expect("the same emission supplies model enum shapes");
    let collections = emission
        .selected_source_collection_rows()
        .iter()
        .enumerate()
        .map(|(index, row)| {
            fsl_package::test_support::selected_source_collection_row_to_ir(
                row,
                &mut type_budget,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::AdapterRow(index),
                    form: "monitor_source_collection_row",
                },
            )
            .expect("the same emission's collection rows convert")
        })
        .collect::<Vec<_>>();
    let plan = package
        .monitor_plans()
        .next()
        .expect("the admitted plan root");
    let checked_time_source = context.checked_time_source();
    let time_source = match checked_time_source.source {
        TimeSourceKind::Dense => SelectedMonitorTimeSource::Dense,
        TimeSourceKind::Tick { .. } => SelectedMonitorTimeSource::Tick {
            period: context
                .checked_tick_period()
                .expect("tick plan has its checked period")
                .clone(),
        },
    };
    let authority = filament_contract_model::SelectedMonitorAuthorityRow::try_new(
        context.admission_binding(),
        plan.clause().clone(),
        filament_contract_model::CheckedOccurrence {
            role: filament_contract_model::CheckedOccurrenceRole::Claim,
            ordinal: expected_plan.subject().occurrence().origin().ordinal(),
        },
        time_source,
        context.admitted_order(),
        context.progress_context(),
    )
    .expect("the retained order and owner association authorize this plan");
    let closure = plan
        .project_selected_type_closure(
            SelectedMonitorClosureRows {
                declarations: identity_rows.declarations(),
                fields: identity_rows.fields(),
                model_tuples: emission.selected_tuple_declaration_rows(),
                model_unions: emission.selected_model_union_rows(),
                source_units: emission.selected_source_unit_rows(),
                model_enum_declarations: emission.selected_model_enum_declaration_rows(),
                model_enum_members: emission.selected_model_enum_member_rows(),
                model_enum_shapes: &model_shapes,
                source_records: identity_rows.source_records(),
                source_tuples: emission.selected_source_tuple_rows(),
                source_unions: identity_rows.source_unions(),
                source_enums: &source_enums,
                source_collections: &collections,
                equality_applications: equality.applications(),
                equality_facts: equality.facts(),
                authority: &authority,
            },
            &mut type_budget,
        )
        .expect("the native selected closure accepts the retained context and rows");
    // The closure keeps only the declarations and fields the monitor's seeds
    // reach; the emission's full rows are a superset (here the tick event's
    // object type is not reached by the formula).
    let reached_declarations = closure.identities().declaration_rows().count();
    assert!(reached_declarations <= identity_rows.declarations().len());
    for row in closure.identities().declaration_rows() {
        assert!(
            identity_rows.declarations().contains(row),
            "a reached declaration is one of the emission's declaration rows"
        );
    }
    for row in closure.identities().field_rows() {
        assert!(
            identity_rows.fields().contains(row),
            "a reached field is one of the emission's field rows"
        );
    }
    for row in closure.identities().source_record_rows() {
        assert!(
            identity_rows.source_records().contains(row),
            "a reached source record is one of the emission's source record rows"
        );
        let projected = package
            .project_exact_type(&row.structural_node, closure.identities(), &mut type_budget)
            .expect("the selected closure retains the projected Exact record type");
        assert_eq!(projected.source_record_view(), Some(row));
    }

    let foreign = root_of(
        &authored("eventually[0 ms, 5 ms] holds(c.versionNumber = 3)"),
        "C",
        &target(),
    )
    .expect("a second genuine emission with the same authored clause name");
    let (foreign_progress, foreign_subject) = observation::admitted(Some(vec![row(&foreign)]));
    let mut foreign_budget = native_budget(&foreign);
    let refusal = foreign
        .admit_authority(
            PlanAuthoritySelection {
                source: &source,
                claim: &claim,
                observation_subject: &foreign_subject,
                observation_clock: &observation::clock(),
                observation_source: &observation::source(),
            },
            Some(foreign_progress),
            limits(),
            &mut foreign_budget,
            native_locus(),
        )
        .expect_err("another emission cannot borrow the original context");
    assert!(matches!(
        refusal,
        PlanAuthorityRefusal::Claim | PlanAuthorityRefusal::Selection(_)
    ));
    let missing_progress_root = tick_root();
    let missing_source = missing_progress_root
        .checked_unit()
        .source()
        .identity()
        .clone();
    let missing_claim = missing_progress_root.plan().subject().clone();
    let mut missing_budget = native_budget(&missing_progress_root);
    assert!(matches!(
        missing_progress_root.admit_authority(
            PlanAuthoritySelection {
                source: &missing_source,
                claim: &missing_claim,
                observation_subject: &subject,
                observation_clock: &observation::clock(),
                observation_source: &observation::source(),
            },
            None,
            limits(),
            &mut missing_budget,
            native_locus(),
        ),
        Err(PlanAuthorityRefusal::MissingProgress)
    ));

    let missing_order_root = tick_root();
    let (order_progress, order_subject) =
        observation::admitted(Some(vec![row(&missing_order_root)]));
    let order_source = missing_order_root
        .checked_unit()
        .source()
        .identity()
        .clone();
    let order_claim = missing_order_root.plan().subject().clone();
    let mut no_order = limits();
    no_order.order = filament_canonical::Limits::new(0);
    let mut order_budget = native_budget(&missing_order_root);
    assert!(matches!(
        missing_order_root.admit_authority(
            PlanAuthoritySelection {
                source: &order_source,
                claim: &order_claim,
                observation_subject: &order_subject,
                observation_clock: &observation::clock(),
                observation_source: &observation::source(),
            },
            Some(order_progress),
            no_order,
            &mut order_budget,
            native_locus(),
        ),
        Err(PlanAuthorityRefusal::Order(_))
    ));
}

#[trace("TC-1081", "FR-251-AC-49")]
#[test]
fn complete_handoffs_measure_work_logical_storage_and_read_storage_on_one_budget() {
    use filament_contract_model::{NativeJoinBudget, NativeJoinChargeKind, PackageReadResource};
    for tick in [false, true] {
        let handoff = |budget: &mut NativeJoinBudget| {
            let root = if tick {
                tick_root()
            } else {
                root_of(
                    &authored("eventually[0 ms, 3 ms] holds(c.versionNumber = 3)"),
                    "C",
                    &target(),
                )
                .unwrap()
            };
            let (progress, subject) = observation::admitted(Some(vec![row(&root)]));
            let source = root.checked_unit().source().identity().clone();
            let claim = root.plan().subject().clone();
            root.admit_authority(
                PlanAuthoritySelection {
                    source: &source,
                    claim: &claim,
                    observation_subject: &subject,
                    observation_clock: &observation::clock(),
                    observation_source: &observation::source(),
                },
                Some(progress),
                limits(),
                budget,
                native_locus(),
            )
        };
        // Measured under an unlimited read-storage allowance; the exact and
        // one-short read-storage bounds below come from this measurement.
        let mut measured = filament_contract_model::NativeJoinBudget::new(100_000_000, 100_000_000)
            .with_read_storage_limit(u64::MAX);
        let original = handoff(&mut measured).unwrap();
        let need = measured.consumed();
        let read_need = measured.read_storage_consumed();
        assert!(need.work > 0 && need.storage > 0 && read_need > 0);
        let mut exact =
            NativeJoinBudget::new(need.work, need.storage).with_read_storage_limit(read_need);
        let admitted = handoff(&mut exact).unwrap();
        assert_eq!(admitted.admitted_order(), original.admitted_order());
        assert_eq!(admitted.progress_context(), original.progress_context());
        assert_eq!(exact.consumed(), need);
        assert_eq!(exact.read_storage_consumed(), read_need);
        for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
            let mut short = NativeJoinBudget::new(
                need.work - u64::from(kind == NativeJoinChargeKind::Work),
                need.storage - u64::from(kind == NativeJoinChargeKind::Storage),
            )
            .with_read_storage_limit(read_need);
            let error = handoff(&mut short).unwrap_err();
            let PlanAuthorityRefusal::Budget {
                denied,
                locus,
                configured_bound,
                consumed,
            } = error
            else {
                panic!("the final materialization retains its native denial: {error:?}");
            };
            assert_eq!(denied.kind, kind);
            assert_eq!(short.first_unpaid(), Some(denied));
            assert_eq!(locus, short.first_unpaid_locus());
            assert_eq!(consumed, short.consumed());
            assert_eq!(
                configured_bound,
                match kind {
                    NativeJoinChargeKind::Work => need.work - 1,
                    NativeJoinChargeKind::Storage => need.storage - 1,
                }
            );
        }
        let read_denial = |error: PlanAuthorityRefusal, budget: &NativeJoinBudget, bound| {
            let (denied, configured) = match error {
                PlanAuthorityRefusal::ReadExhausted(error) => {
                    assert_eq!(Some(error.locus), budget.first_unpaid_locus());
                    (error.denied, error.configured_bound)
                }
                PlanAuthorityRefusal::ReadBudgetIncomplete(error) => (error.denied, error.limit),
                other => panic!("the strict reader preserves its original resource: {other:?}"),
            };
            assert_eq!(denied.resource, PackageReadResource::ReadStorage);
            assert_eq!(Some(denied.amount), budget.first_unpaid_read_storage());
            assert_eq!(configured, bound);
            assert!(matches!(
                budget.first_unpaid_locus().unwrap().source,
                filament_contract_model::NativeJoinLocusSource::PackageRead(_, _)
            ));
            assert!(budget.read_storage_consumed() <= bound);
        };
        for read_bound in [0, read_need - 1] {
            let mut short =
                NativeJoinBudget::new(need.work, need.storage).with_read_storage_limit(read_bound);
            read_denial(handoff(&mut short).unwrap_err(), &short, read_bound);
            assert!(short.consumed().work > 0);
            assert!(short.consumed().storage > 0);
        }
        let read_bound = read_need * 2 - 1;
        let mut reused = NativeJoinBudget::new(need.work * 2, need.storage * 2)
            .with_read_storage_limit(read_bound);
        handoff(&mut reused).unwrap();
        assert_eq!(reused.consumed(), need);
        assert_eq!(reused.read_storage_consumed(), read_need);
        read_denial(handoff(&mut reused).unwrap_err(), &reused, read_bound);
        assert!(reused.consumed().work > need.work);
        assert!(reused.consumed().storage > need.storage);
        assert!(reused.read_storage_consumed() >= read_need);
        for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
            let work_bound = need.work * 2 - u64::from(kind == NativeJoinChargeKind::Work);
            let storage_bound = need.storage * 2 - u64::from(kind == NativeJoinChargeKind::Storage);
            let mut reused = NativeJoinBudget::new(work_bound, storage_bound)
                .with_read_storage_limit(read_need * 2);
            handoff(&mut reused).unwrap();
            assert_eq!(reused.consumed(), need);
            let error = handoff(&mut reused).unwrap_err();
            let PlanAuthorityRefusal::Budget {
                denied,
                locus,
                configured_bound,
                consumed,
            } = error
            else {
                panic!("the second complete handoff retains its original native denial: {error:?}");
            };
            assert_eq!(denied.kind, kind);
            assert_eq!(Some(denied), reused.first_unpaid());
            assert_eq!(locus, reused.first_unpaid_locus());
            assert_eq!(consumed, reused.consumed());
            assert!(consumed.work >= need.work && consumed.storage >= need.storage);
            assert_eq!(
                configured_bound,
                if kind == NativeJoinChargeKind::Work {
                    work_bound
                } else {
                    storage_bound
                }
            );
        }
        let mut prefixed = NativeJoinBudget::new(need.work + 3, need.storage + 5)
            .with_read_storage_limit(read_need);
        prefixed
            .accounted_charge(NativeJoinChargeKind::Work, 3, native_locus())
            .unwrap();
        prefixed
            .accounted_charge(NativeJoinChargeKind::Storage, 5, native_locus())
            .unwrap();
        handoff(&mut prefixed).unwrap();
        assert_eq!(prefixed.consumed().work, need.work + 3);
        assert_eq!(prefixed.consumed().storage, need.storage + 5);
        assert_eq!(prefixed.read_storage_consumed(), read_need);
    }
}

#[trace("TC-1081", "FR-251-AC-46")]
#[test]
fn absent_progress_and_owner_absent_association_keep_original_typed_refusals() {
    let root = tick_root();
    let (_, subject) = observation::admitted(None);
    assert_eq!(
        admit(root, None, &subject, limits()).unwrap_err().code(),
        PlanAuthorityRefusalCode::MissingProgress
    );
    let root = tick_root();
    let (view, subject) = observation::admitted(None);
    match admit(root, Some(view), &subject, limits()).unwrap_err() {
        PlanAuthorityRefusal::Progress(error) => {
            assert_eq!(error.code(), authority::ErrorCode::MissingPremise)
        }
        other => panic!("wrong refusal {other:?}"),
    }
}

#[trace("TC-1081", "FR-251-AC-46")]
#[test]
fn independently_admitted_wrong_claims_and_time_facts_refuse_without_context() {
    for control in 0..13 {
        let root = tick_root();
        let mut selected = row(&root);
        let expected = match control {
            0 => {
                selected.model.push_str("_other");
                ProgressSelectionRefusalCode::Model
            }
            1 => {
                selected.unit = "s".to_owned();
                ProgressSelectionRefusalCode::Unit
            }
            2 => {
                selected.model_node = selected.unit_node.clone();
                ProgressSelectionRefusalCode::Node
            }
            3 => {
                selected.unit_node = selected.model_node.clone();
                ProgressSelectionRefusalCode::Node
            }
            4 => {
                selected.time_dimension = selected.unit_node.clone();
                ProgressSelectionRefusalCode::Node
            }
            5 => {
                selected.claim = progress::ClaimOccurrence::new(
                    selected.model_node.clone(),
                    selected.claim.occurrence(),
                );
                ProgressSelectionRefusalCode::Claim
            }
            6 => {
                selected.claim = progress::ClaimOccurrence::new(
                    selected.claim.clause_node().clone(),
                    &Origin::new(Role::new("other"), selected.claim.ordinal()),
                );
                ProgressSelectionRefusalCode::Claim
            }
            7 => {
                selected.claim = progress::ClaimOccurrence::new(
                    selected.claim.clause_node().clone(),
                    &Origin::new(
                        Role::new(selected.claim.role()),
                        selected.claim.ordinal() + 1,
                    ),
                );
                ProgressSelectionRefusalCode::Claim
            }
            8 => {
                selected.source = progress::TimeSource::Dense;
                ProgressSelectionRefusalCode::TimeSource
            }
            _ => {
                match &mut selected.source {
                    progress::TimeSource::Tick {
                        operation,
                        operation_node,
                        period_numerator,
                        period_denominator,
                    } => match control {
                        9 => {
                            operation.push_str("_other");
                        }
                        10 => {
                            *operation_node = selected.model_node.clone();
                        }
                        11 => *period_numerator = "3".to_owned(),
                        _ => *period_denominator = "2".to_owned(),
                    },
                    progress::TimeSource::Dense => panic!("genuine tick source"),
                }
                if control == 10 {
                    ProgressSelectionRefusalCode::Node
                } else {
                    ProgressSelectionRefusalCode::TimeSource
                }
            }
        };
        let (view, subject) = observation::admitted(Some(vec![selected]));
        match admit(root, Some(view), &subject, limits()).unwrap_err() {
            PlanAuthorityRefusal::Selection(code) => {
                assert_eq!(code, expected, "control {control}")
            }
            other => panic!("control {control}: {other:?}"),
        }
    }
}

#[trace("TC-1081", "FR-251-AC-46")]
#[test]
fn independent_source_subject_clock_and_foreign_emission_selections_refuse() {
    for control in 0..7 {
        let root = tick_root();
        let (view, subject) = observation::admitted(Some(vec![row(&root)]));
        let mut source = root.checked_unit().source().identity().clone();
        let mut expected_subject = subject.clone();
        let mut clock = observation::clock();
        let mut observation_source = observation::source();
        let claim = root.plan().subject().clone();
        let expected = match control {
            0 => {
                source.authority.push_str("_other");
                PlanAuthorityRefusalCode::Source
            }
            1 => {
                source.identity.push_str("_other");
                PlanAuthorityRefusalCode::Source
            }
            2 => {
                expected_subject.scope_identity = observation::id("window:other");
                PlanAuthorityRefusalCode::Selection
            }
            3 => {
                expected_subject.population_identity = observation::id("population:other");
                PlanAuthorityRefusalCode::Selection
            }
            4 => {
                clock = authority::clock::Selection::new(
                    observation::id("clock:other"),
                    observation::id("1"),
                );
                PlanAuthorityRefusalCode::Selection
            }
            5 => {
                clock = authority::clock::Selection::new(
                    observation::id("clock:monitor-events"),
                    observation::id("2"),
                );
                PlanAuthorityRefusalCode::Selection
            }
            _ => {
                observation_source = observation::id("source:other");
                PlanAuthorityRefusalCode::Selection
            }
        };
        let mut budget = native_budget(&root);
        let result = root.admit_authority(
            PlanAuthoritySelection {
                source: &source,
                claim: &claim,
                observation_subject: &expected_subject,
                observation_clock: &clock,
                observation_source: &observation_source,
            },
            Some(view),
            limits(),
            &mut budget,
            native_locus(),
        );
        let error = result.unwrap_err();
        assert_eq!(error.code(), expected, "control {control}");
        if control == 6 {
            assert!(matches!(
                error,
                PlanAuthorityRefusal::Selection(ProgressSelectionRefusalCode::Source)
            ));
        }
    }
    let original = tick_root();
    let (view, subject) = observation::admitted(Some(vec![row(&original)]));
    let foreign = root_of(
        &authored("eventually[0 ms, 5 ms] holds(c.versionNumber = 3)"),
        "C",
        &target(),
    )
    .unwrap();
    let source = original.checked_unit().source().identity().clone();
    let claim = original.plan().subject().clone();
    let mut budget = native_budget(&foreign);
    let error = foreign
        .admit_authority(
            PlanAuthoritySelection {
                source: &source,
                claim: &claim,
                observation_subject: &subject,
                observation_clock: &observation::clock(),
                observation_source: &observation::source(),
            },
            Some(view),
            limits(),
            &mut budget,
            native_locus(),
        )
        .unwrap_err();
    assert!(matches!(
        error,
        PlanAuthorityRefusal::Claim | PlanAuthorityRefusal::Selection(_)
    ));
}

#[trace("TC-1081", "FR-251-AC-46", "FR-251-AC-48")]
#[test]
fn exact_canonical_bounds_succeed_and_one_short_preserves_owner_failures() {
    let root = tick_root();
    let (view, subject) = observation::admitted(Some(vec![row(&root)]));
    let order_size = bounded_model_step_order(&root, limits().order)
        .unwrap()
        .bytes()
        .len() as u64;
    let mut exact = limits();
    exact.order = filament_canonical::Limits::new(order_size);
    let context = admit(root, Some(view), &subject, exact).unwrap();
    assert_eq!(context.admitted_order().len() as u64, order_size);
    assert_eq!(
        context.progress_context().as_ptr(),
        context
            .progress()
            .association_canonical_bytes()
            .unwrap()
            .as_ptr()
    );
    let root = tick_root();
    let (view, subject) = observation::admitted(Some(vec![row(&root)]));
    let mut short = exact;
    short.order = filament_canonical::Limits::new(order_size - 1);
    assert!(matches!(
        admit(root, Some(view), &subject, short),
        Err(PlanAuthorityRefusal::Order(_))
    ));
}

#[trace("TC-1081", "FR-251-AC-46")]
#[test]
fn progress_owner_admission_keeps_its_exact_and_one_short_resource_limits() {
    let root = tick_root();
    let mut limits = authority::Limits::owner_max();
    let mut fixed_point = None;
    // The owner document records its effective ceiling, so changing that
    // ceiling can change the serialized size. Measure through derive and read
    // with the same limits until the successful output fills its allowance.
    for _ in 0..16 {
        let (view, _) = observation::admitted_with_progress_limits(Some(vec![row(&root)]), limits)
            .expect("calibration admits through the real owner boundary");
        let measured = view.bytes().len();
        assert!(measured <= limits.max_output_bytes);
        if measured == limits.max_output_bytes {
            fixed_point = Some(view);
            break;
        }
        limits.max_output_bytes = measured;
    }
    let exact = fixed_point.expect("owner output-ceiling calibration converges within 16 reads");
    assert_eq!(exact.bytes().len(), limits.max_output_bytes);
    limits.max_output_bytes -= 1;
    let error =
        observation::admitted_with_progress_limits(Some(vec![row(&root)]), limits).unwrap_err();
    assert_eq!(error.code(), authority::ErrorCode::ResourceIncomplete);
}

#[trace("TC-1081", "FR-251-AC-45", "FR-251-AC-47")]
#[test]
fn final_emission_retains_actual_read_evidence_without_fixture_reinjection() {
    let roots = [
        tick_root(),
        root_of(
            &authored("eventually[0 ms, 3 ms] holds(c.versionNumber = 3)"),
            "C",
            &target(),
        )
        .unwrap(),
    ];
    for root in roots {
        match filament_contract_model::read_checked_package(
            root.emission().package().bytes(),
            LIMITS,
            root.emission().evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => {
                assert_eq!(package.monitor_plans().len(), 1)
            }
            other => {
                panic!("actual retained final evidence must admit without reinjection: {other:?}")
            }
        }
    }
}

#[trace("TC-1081", "FR-251-AC-46")]
#[test]
fn changing_only_the_independent_checked_claim_node_role_or_ordinal_refuses_claim() {
    for control in 0..3 {
        let root = tick_root();
        let (view, subject) = observation::admitted(Some(vec![row(&root)]));
        let source = root.checked_unit().source().identity().clone();
        let original = root.plan().subject();
        let selected_node = if control == 0 {
            root.checked_unit()
                .package()
                .checker_record()
                .time_sources()[0]
                .model_node
                .clone()
        } else {
            original.clause_node().clone()
        };
        let original_occurrence = original.occurrence().origin();
        let occurrence = Origin::new(
            if control == 1 {
                Role::new("other")
            } else {
                original_occurrence.role().clone()
            },
            original_occurrence.ordinal() + u64::from(control == 2),
        );
        let claim = fsl_replay::MonitorSubject::new(
            original.package().clone(),
            selected_node.clone(),
            filament_semantic_value::provenance::OccurrenceKey::new(selected_node, occurrence),
            original.clause_name(),
        );
        let mut budget = native_budget(&root);
        let error = root
            .admit_authority(
                PlanAuthoritySelection {
                    source: &source,
                    claim: &claim,
                    observation_subject: &subject,
                    observation_clock: &observation::clock(),
                    observation_source: &observation::source(),
                },
                Some(view),
                limits(),
                &mut budget,
                native_locus(),
            )
            .unwrap_err();
        assert!(
            matches!(error, PlanAuthorityRefusal::Claim),
            "control {control}: {error:?}"
        );
    }
}

/// Selection-prefix evidence only; complete materialization accounting also
/// requires the owner canonical preflight and retained association interfaces.
#[trace("TC-1081", "FR-251-AC-49")]
#[test]
fn selection_prefix_pays_source_comparison_before_inspection_and_keeps_prior_charges() {
    use filament_contract_model::{NativeJoinBudget, NativeJoinChargeKind};
    for one_short in [false, true] {
        let root = tick_root();
        let (view, subject) = observation::admitted(Some(vec![row(&root)]));
        let mut source = root.checked_unit().source().identity().clone();
        source.authority = "other".to_owned();
        let claim = root.plan().subject().clone();
        // Eleven units belong to an earlier preparation phase; three cover
        // this call's entry check and the first unequal byte pair.
        let mut budget = NativeJoinBudget::new(if one_short { 13 } else { 14 }, 100);
        let locus = native_locus();
        budget
            .accounted_charge(NativeJoinChargeKind::Work, 11, locus)
            .unwrap();
        let error = root
            .admit_authority(
                PlanAuthoritySelection {
                    source: &source,
                    claim: &claim,
                    observation_subject: &subject,
                    observation_clock: &observation::clock(),
                    observation_source: &observation::source(),
                },
                Some(view),
                limits(),
                &mut budget,
                locus,
            )
            .unwrap_err();
        if one_short {
            match error {
                PlanAuthorityRefusal::Budget {
                    denied,
                    locus: first,
                    configured_bound,
                    consumed,
                } => {
                    assert_eq!(denied.kind, NativeJoinChargeKind::Work);
                    assert_eq!(denied.amount, 2);
                    assert_eq!(configured_bound, 13);
                    assert_eq!(first, Some(locus));
                    assert_eq!(consumed.work, 12);
                    assert_eq!(budget.consumed(), consumed);
                    assert_eq!(budget.first_unpaid(), Some(denied));
                }
                other => panic!("wrong shared-budget refusal: {other:?}"),
            }
        } else {
            assert!(matches!(error, PlanAuthorityRefusal::Source));
            assert_eq!(budget.consumed().work, 14);
            assert_eq!(budget.first_unpaid(), None);
        }
        assert_eq!(budget.consumed().storage, 0);
    }
}

#[trace("TC-1081", "FR-251-AC-49")]
#[test]
fn selection_prefix_denies_zero_remaining_storage_before_owning_a_walk_stack() {
    use filament_contract_model::{NativeJoinBudget, NativeJoinChargeKind};
    for prior_storage in [0, 3] {
        let root = tick_root();
        let (view, subject) = observation::admitted(Some(vec![row(&root)]));
        let source = root.checked_unit().source().identity().clone();
        let claim = root.plan().subject().clone();
        let mut budget = NativeJoinBudget::new(10_000, prior_storage);
        let locus = native_locus();
        budget
            .accounted_charge(NativeJoinChargeKind::Storage, prior_storage.into(), locus)
            .unwrap();
        let error = root
            .admit_authority(
                PlanAuthoritySelection {
                    source: &source,
                    claim: &claim,
                    observation_subject: &subject,
                    observation_clock: &observation::clock(),
                    observation_source: &observation::source(),
                },
                Some(view),
                limits(),
                &mut budget,
                locus,
            )
            .unwrap_err();
        match error {
            PlanAuthorityRefusal::Budget {
                denied,
                locus: first,
                configured_bound,
                consumed,
            } => {
                assert_eq!(denied.kind, NativeJoinChargeKind::Storage);
                assert_eq!(denied.amount, 1);
                assert_eq!(first, Some(locus));
                assert_eq!(configured_bound, prior_storage);
                assert_eq!(consumed.storage, prior_storage);
                assert_eq!(budget.consumed(), consumed);
                assert_eq!(budget.first_unpaid(), Some(denied));
            }
            other => panic!("walk storage was not precharged: {other:?}"),
        }
    }
}

#[trace("TC-1081", "FR-251-AC-49")]
#[test]
fn selection_prefix_composes_two_attempts_without_restoring_spent_work() {
    use filament_contract_model::{NativeJoinBudget, NativeJoinChargeKind};
    let locus = native_locus();
    let mut budget = NativeJoinBudget::new(5, 100);
    for attempt in 0..2 {
        let root = tick_root();
        let (view, subject) = observation::admitted(Some(vec![row(&root)]));
        let mut source = root.checked_unit().source().identity().clone();
        source.authority = "other".to_owned();
        let claim = root.plan().subject().clone();
        let error = root
            .admit_authority(
                PlanAuthoritySelection {
                    source: &source,
                    claim: &claim,
                    observation_subject: &subject,
                    observation_clock: &observation::clock(),
                    observation_source: &observation::source(),
                },
                Some(view),
                limits(),
                &mut budget,
                locus,
            )
            .unwrap_err();
        if attempt == 0 {
            assert!(matches!(error, PlanAuthorityRefusal::Source));
            assert_eq!(budget.consumed().work, 3);
        } else {
            match error {
                PlanAuthorityRefusal::Budget {
                    denied,
                    configured_bound,
                    consumed,
                    locus: first,
                } => {
                    assert_eq!(denied.kind, NativeJoinChargeKind::Work);
                    assert_eq!(denied.amount, 2);
                    assert_eq!(configured_bound, 5);
                    assert_eq!(consumed.work, 4);
                    assert_eq!(first, Some(locus));
                }
                other => panic!("second attempt restored an allowance: {other:?}"),
            }
        }
    }
}

#[trace("TC-1081", "FR-251-AC-50")]
#[test]
fn dense_authority_borrows_original_time_source_without_tick_period() {
    let root = root_of(
        &authored("eventually[0 ms, 3 ms] holds(c.versionNumber = 3)"),
        "C",
        &target(),
    )
    .unwrap();
    let (view, subject) = observation::admitted(Some(vec![row(&root)]));
    let context = admit(root, Some(view), &subject, limits()).unwrap();
    assert!(context
        .root()
        .checked_unit()
        .package()
        .checker_record()
        .time_sources()
        .iter()
        .any(|source| std::ptr::eq(source, context.checked_time_source())));
    assert!(matches!(
        context.checked_time_source().source,
        TimeSourceKind::Dense
    ));
    assert!(context.checked_tick_period().is_none());
}

#[trace("TC-1081", "FR-251-AC-46", "FR-251-AC-50")]
#[test]
fn changed_period_components_are_checked_at_the_same_emission_claim_clock() {
    for numerator_changed in [true, false] {
        let root = tick_root();
        let mut changed = row(&root);
        let progress::TimeSource::Tick {
            period_numerator,
            period_denominator,
            ..
        } = &mut changed.source
        else {
            panic!("genuine checked tick association");
        };
        if numerator_changed {
            *period_numerator = "3".to_owned();
        } else {
            *period_denominator = "2".to_owned();
        }
        let (view, subject) = observation::admitted(Some(vec![changed.clone()]));
        let mut read_denied = limits();
        read_denied.read.nodes = 0;
        assert!(
            matches!(
                admit(root, Some(view), &subject, read_denied),
                Err(PlanAuthorityRefusal::ReadIncomplete(_))
            ),
            "the changed period is not rejected by an uncharged pre-read formatter"
        );
        let root = tick_root();
        let (view, subject) = observation::admitted(Some(vec![changed]));
        assert!(
            matches!(
                admit(root, Some(view), &subject, limits()),
                Err(PlanAuthorityRefusal::Selection(
                    ProgressSelectionRefusalCode::TimeSource
                ))
            ),
            "the genuine bound clock must reject the changed period component"
        );
    }
}
