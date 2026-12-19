// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual native delta factory +actual original canonical adapter +same ledgers.
//! These storage/constructor controls do not prove source-history authentication.

use super::super::admission::ProjectionStop;
use super::super::origins::LogicalOriginRetention;
use super::super::source_tests::LIMITS;
use super::{BaselineRoots, ConstructionAdmission, NativeValues};
use filament_checked::key::DeclarationKey;
use filament_exact::{
    Cancel, CancelCause, CollectionKind, EffectiveId, NodeKey, OriginalDeclarationKey,
};
use filament_semantic_value::admission::PathStep;
use filament_semantic_value::declaration::FieldRef;
use fsl_foundation::budget::{
    BudgetStop, DiagnosticBudget, DiagnosticPreparationBudget, DiagnosticUsage,
};
use fsl_semantics::model::object_environment::{
    ContextOriginIndex, FieldOriginIndex, ObjectEnvironment, ReferenceOccurrence,
    ReferenceOriginBuilder, ReferenceOriginIndexStorageSink, ReferenceOriginIndices,
    ReferenceOriginLocus, ReferenceOriginStorageSink, ReferenceOriginWrites, ReferenceOrigins,
    UnavailableReferenceOrigin,
};
use ix_trace_rs::trace;
use std::sync::{Arc, Weak};

type Row = (NodeKey, String, FieldRef, ReferenceOrigins);

// This exercises the actual request-origin loan on NativeValues' construction
// boundary. The older leaf controls below deliberately call the original
// native factory and adopter separately to inspect each operation's costs.
fn request_delta(
    grant: u64,
    work: u64,
    late_cancel: bool,
) -> (Result<(), ProjectionStop>, DiagnosticUsage) {
    let (population, field_owner, origins) = input(false);
    let mut limits = LIMITS;
    limits.work_units = work;
    let owner = DiagnosticBudget::new(grant, limits, &Cancel::new());
    let mut native = NativeValues::new(&owner);
    let mut ledger = LogicalOriginRetention::new(&owner);
    let original = ObjectEnvironment::default().into_reference_origin_indices();
    let result = (|| {
        ledger.register_indices_with_retainer(&original, None, &mut native.retained)?;
        ledger.retain(&origins, &mut native)?;
        let mut rows = Some(rows(
            &owner,
            &mut native,
            &population,
            field_owner,
            &origins,
            "a",
        )?);
        let mut output = None;
        let result = native.construct_value_with_origins(
            &mut ledger,
            &mut |_, _, admission| match admission.construct_origin_delta(
                &original,
                rows.take().expect("one original factory invocation"),
            ) {
                Ok(indices) => {
                    output = Some(indices);
                    Ok(None)
                }
                Err(_) => {
                    if late_cancel {
                        owner.cancel(CancelCause::Requested);
                    }
                    Err(crate::simulation::model::crate::simulation::protocol::history::admission::unwound().into())
                }
            },
            super::super::source_tests::SESSION,
        );
        match result {
            Ok(None) => {}
            Ok(Some(_)) => panic!("metadata constructor does not produce a Value"),
            Err(super::ValueConstructionStop::Projection(original)) => return Err(original),
            Err(super::ValueConstructionStop::Expansion(original)) => {
                panic!("unexpected expansion stop: {original:?}")
            }
        }
        let output = output.expect("the actual controlled native output");
        let mut probe = Probe::default();
        output
            .visit_delta_storage(&mut probe)
            .expect("original borrowed visitor");
        native.collect(&[], &[], &baseline(&[&output]), &mut ledger)?;
        drop(output);
        assert!(probe
            .delta
            .as_ref()
            .expect("actual delta")
            .upgrade()
            .is_some());
        assert!(probe
            .locus
            .as_ref()
            .expect("actual locus")
            .upgrade()
            .is_some());
        native.collect(&[], &[], &baseline(&[]), &mut ledger)?;
        assert!(probe
            .delta
            .as_ref()
            .expect("actual delta")
            .upgrade()
            .is_none());
        assert!(probe
            .locus
            .as_ref()
            .expect("actual locus")
            .upgrade()
            .is_none());
        Ok(())
    })();
    (result, owner.usage())
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn request_origin_loan_constructs_and_marks_only_its_actual_delta_output() {
    request_delta(100_000_000, 1_000_000, false)
        .0
        .expect("actual request construction and original GC");
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn request_origin_loan_refuses_missing_and_foreign_owners_before_origin_build() {
    let owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
    let foreign = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
    let original = ObjectEnvironment::default().into_reference_origin_indices();
    let mut native = NativeValues::new(&owner);
    let mut reached = false;
    let missing = native.construct_value(
        &mut |_, _, admission| {
            let result = admission.construct_origin_delta(&original, Vec::new());
            assert!(result.is_err());
            owner.cancel(CancelCause::Requested);
            Err(
                crate::simulation::model::crate::simulation::protocol::history::admission::unwound(
                )
                .into(),
            )
        },
        super::super::source_tests::SESSION,
    );
    assert!(
        matches!(
            missing,
            Err(super::ValueConstructionStop::Projection(
                ProjectionStop::Fault(_)
            ))
        ),
        "the original missing-ledger invariant survives later cancellation"
    );
    let mut ledger = LogicalOriginRetention::new(&foreign);
    let before = (owner.usage(), foreign.usage());
    let result = native.construct_value_with_origins(
        &mut ledger,
        &mut |_, _, _| {
            reached = true;
            Ok(None)
        },
        super::super::source_tests::SESSION,
    );
    assert!(matches!(
        result,
        Err(super::ValueConstructionStop::Projection(
            ProjectionStop::Fault(_)
        ))
    ));
    assert!(!reached);
    assert_eq!((owner.usage(), foreign.usage()), before);
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn request_origin_loan_preserves_real_bound_and_work_prefixes() {
    let (result, measured) = request_delta(100_000_000, 1_000_000, false);
    result.expect("actual request owner measured outside boundary cases");
    for grant in [
        0,
        measured.retained_bytes - 1,
        measured.retained_bytes,
        measured.retained_bytes + 1,
    ] {
        let (result, used) = request_delta(grant, 1_000_000, true);
        if grant >= measured.retained_bytes {
            result.expect("same complete native sequence fits");
            assert_eq!(used, measured);
        } else {
            assert!(matches!(
                result,
                Err(ProjectionStop::Owned(BudgetStop::Limit(_)))
            ));
            assert!(used.retained_bytes <= grant);
        }
    }
    for work in [
        0,
        measured.work_units - 1,
        measured.work_units,
        measured.work_units + 1,
    ] {
        let (result, used) = request_delta(100_000_000, work, true);
        if work >= measured.work_units {
            result.expect("same native work fits");
            assert_eq!(used, measured);
        } else {
            assert!(matches!(
                result,
                Err(ProjectionStop::Owned(BudgetStop::Accounting(_)))
            ));
            assert!(used.work_units <= work);
        }
    }
}

fn input(blocked: bool) -> (NodeKey, EffectiveId, ReferenceOrigins) {
    let population = fsl_semantics::model::key::population_node_key(&DeclarationKey {
        package: "fixture/origin-delta".into(),
        node: "ix://fixture/origin-delta/cells".into(),
    })
    .expect("actual original native P recipe");
    let owner = EffectiveId::new(
        None,
        OriginalDeclarationKey::new("fixture/origin-delta", "Cell"),
    );
    let origins = if blocked {
        ReferenceOrigins::from_parts(
            Vec::new(),
            vec![UnavailableReferenceOrigin {
                path: Vec::new(),
                collection: CollectionKind::Set,
            }],
        )
    } else {
        ReferenceOrigins::from_occurrences(vec![ReferenceOccurrence {
            path: vec![PathStep::Field("value".into()), PathStep::OptionValue],
            population: population.clone(),
        }])
        .select(&PathStep::Field("value".into()))
        .select(&PathStep::OptionValue)
    }
    .with_locus(ReferenceOriginLocus::Parameter("actual-input-view".into()));
    (population, owner, origins)
}

// Ordinary fixture input is admitted BEFORE any native factory copy/move.
// This uses actual production ConstructionAdmission, never a test fee table.
fn rows_named<'owner>(
    owner: &'owner DiagnosticBudget,
    native: &mut NativeValues<'owner>,
    population: &NodeKey,
    field_owner: EffectiveId,
    origins: &ReferenceOrigins,
    key: &str,
    name: &str,
) -> Result<Vec<Row>, ProjectionStop> {
    native.retained.retain_origin_effective(&field_owner)?;
    let mut admission = ConstructionAdmission {
        owner,
        retained: &mut native.retained,
        origins: super::OriginAdmission::ValueOnly,
        stopped: None,
    };
    let result = (|| {
        use fsl_semantics::model::observation::ObservationPreparationError as Error;
        admission
            .retain_node_input(population)
            .map_err(|_| Error::Denied)?;
        filament_exact::IntegerDecimalBudget::work(&mut admission, 1).map_err(|_| Error::Denied)?;
        filament_exact::Reservation::reserve(&mut admission, 8).map_err(|_| Error::Denied)?;
        let population = population.clone();
        let key = fsl_semantics::model::observation::copy_preparation_text(key, &mut admission)?;
        let name = fsl_semantics::model::observation::copy_preparation_text(name, &mut admission)?;
        let origins = origins
            .try_clone_with_budget(&mut admission)
            .map_err(|_| Error::Denied)?;
        let requested = std::mem::size_of::<Row>();
        filament_exact::Reservation::reserve(&mut admission, requested)
            .map_err(|_| Error::Denied)?;
        admission
            .permit_allocation(requested)
            .map_err(|_| Error::Denied)?;
        let mut rows = Vec::new();
        rows.try_reserve_exact(1)
            .map_err(|_| Error::Allocation { requested })?;
        rows.push((population, key, FieldRef::new(field_owner, name), origins));
        Ok::<_, Error>(rows)
    })();
    if let Some(original) = admission.stopped {
        return Err(original);
    }
    result.map_err(ProjectionStop::ObservationPreparation)
}

fn rows<'owner>(
    owner: &'owner DiagnosticBudget,
    native: &mut NativeValues<'owner>,
    population: &NodeKey,
    field_owner: EffectiveId,
    origins: &ReferenceOrigins,
    key: &str,
) -> Result<Vec<Row>, ProjectionStop> {
    rows_named(owner, native, population, field_owner, origins, key, "next")
}

fn construct<'owner>(
    owner: &'owner DiagnosticBudget,
    native: &mut NativeValues<'owner>,
    ledger: &mut LogicalOriginRetention<'owner>,
    original: &ReferenceOriginIndices,
    rows: Vec<Row>,
) -> Result<ReferenceOriginIndices, ProjectionStop> {
    ledger.validate_delta_inputs(original, &rows, &mut native.retained)?;
    let output = {
        let mut admission = ConstructionAdmission {
            owner,
            retained: &mut native.retained,
            origins: super::OriginAdmission::ValueOnly,
            stopped: None,
        };
        let result = original.with_delta_with_budget(rows, &mut admission);
        if let Some(original) = admission.stopped {
            return Err(original);
        }
        result.map_err(ProjectionStop::ObservationPreparation)?
    };
    ledger.adopt_constructed_delta(original, &output, &mut native.retained)?;
    Ok(output)
}

fn baseline<'a>(indices: &'a [&'a ReferenceOriginIndices]) -> BaselineRoots<'a> {
    BaselineRoots {
        contracts: &[],
        references: &[],
        enum_members: &[],
        origin_indices: indices,
        states: &[],
        origin_environments: &[],
        origin_writes: &[],
        fields: &[],
        values: &[],
        types: &[],
        nodes: &[],
        origins: &[],
    }
}

#[derive(Default)]
struct Probe {
    delta: Option<Weak<FieldOriginIndex>>,
    locus: Option<Weak<ReferenceOriginLocus>>,
    expected: Option<NodeKey>,
    selected_matches: Option<bool>,
    blocked: Option<CollectionKind>,
}
impl ReferenceOriginStorageSink for Probe {
    type Error = std::convert::Infallible;
    fn enter_backing(&mut self, _: &Arc<ReferenceOriginBuilder>) -> Result<bool, Self::Error> {
        Ok(false)
    }
    fn enter_locus(&mut self, value: &Arc<ReferenceOriginLocus>) -> Result<bool, Self::Error> {
        self.locus = Some(Arc::downgrade(value));
        Ok(false)
    }
    fn entries(&mut self, _: usize, _: usize) -> Result<(), Self::Error> {
        Ok(())
    }
    fn text(&mut self, _: &str) -> Result<(), Self::Error> {
        Ok(())
    }
    fn node(&mut self, _: &NodeKey) -> Result<(), Self::Error> {
        Ok(())
    }
    fn effective(&mut self, _: &EffectiveId) -> Result<(), Self::Error> {
        Ok(())
    }
    fn visit(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
}
impl ReferenceOriginIndexStorageSink for Probe {
    fn enter_field_index(&mut self, value: &Arc<FieldOriginIndex>) -> Result<bool, Self::Error> {
        self.delta = Some(Arc::downgrade(value));
        Ok(true)
    }
    fn enter_context_index(&mut self, _: &Arc<ContextOriginIndex>) -> Result<bool, Self::Error> {
        Ok(false)
    }
    fn enter_population_catalog(
        &mut self,
        _: &Arc<
            std::collections::BTreeMap<
                filament_exact::NodeKey,
                fsl_semantics::model::object_environment::PopulationProvenance,
            >,
        >,
    ) -> Result<bool, Self::Error> {
        Ok(false)
    }
    fn enter_write_mask(&mut self, _: &Arc<ReferenceOriginWrites>) -> Result<bool, Self::Error> {
        Ok(false)
    }
    fn field_origins(&mut self, origins: &ReferenceOrigins) -> Result<(), Self::Error> {
        self.selected_matches = Some(origins.population() == self.expected.as_ref());
        self.blocked = origins.unavailable_selection();
        origins.visit_retained_storage(self)
    }
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn native_constructed_delta_adopts_only_new_pins_not_paid_payload() {
    let mut costs = Vec::new();
    for width in [1, 512] {
        let key = "actual-holder".repeat(width);
        let name = "next".repeat(width);
        let (population, _, origins) = input(false);
        let field_owner = EffectiveId::new(
            None,
            OriginalDeclarationKey::new("fixture/origin-delta", "Cell".repeat(width)),
        );
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(100_000_000, LIMITS, &request);
        let mut native = NativeValues::new(&owner);
        let mut ledger = LogicalOriginRetention::new(&owner);
        let original = ObjectEnvironment::default().into_reference_origin_indices();
        ledger
            .retain_indices(&original, None, &mut native)
            .expect("original actual roots");
        ledger
            .retain(&origins, &mut native)
            .expect("actual original view/backing/locus");
        let rows = rows_named(
            &owner,
            &mut native,
            &population,
            field_owner,
            &origins,
            &key,
            &name,
        )
        .expect("actual funded input row");
        ledger
            .validate_delta_inputs(&original, &rows, &mut native.retained)
            .expect("all real inputs known BEFORE factory");
        let output = {
            let mut admission = ConstructionAdmission {
                owner: &owner,
                retained: &mut native.retained,
                origins: super::OriginAdmission::ValueOnly,
                stopped: None,
            };
            let output = original
                .with_delta_with_budget(rows, &mut admission)
                .expect("SAME native delta constructor");
            assert!(admission.stopped.is_none());
            output
        };
        let before = owner.usage();
        ledger
            .adopt_constructed_delta(&original, &output, &mut native.retained)
            .expect("immediate actual constructed result");
        costs.push(owner.usage().retained_bytes - before.retained_bytes);
        let mut probe = Probe::default();
        output
            .visit_delta_storage(&mut probe)
            .expect("original borrowed owner visitor");
        assert!(probe
            .delta
            .as_ref()
            .expect("actual delta")
            .upgrade()
            .is_some());
        assert!(probe
            .locus
            .as_ref()
            .expect("native-created ObjectField locus")
            .upgrade()
            .is_some());
        let once = owner.usage().retained_bytes;
        ledger
            .adopt_constructed_delta(&original, &output, &mut native.retained)
            .expect("same actual shared output");
        assert_eq!(
            owner.usage().retained_bytes,
            once,
            "already adopted root adds no new outgoing clone/payload"
        );
        assert!(costs.last().copied().expect("actual pin/temp cost") > 0);
    }
    assert_eq!(
        costs[0], costs[1],
        "constructor-paid key/name/effective UTF8 is not billed again during adoption"
    );
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn unknown_backing_empty_locus_node_and_foreign_owner_stop_before_native_factory() {
    for blocked in [false, true] {
        let (population, field_owner, origins) = input(blocked);
        let owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
        let mut native = NativeValues::new(&owner);
        let mut ledger = LogicalOriginRetention::new(&owner);
        let original = ObjectEnvironment::default().into_reference_origin_indices();
        ledger
            .retain_indices(&original, None, &mut native)
            .expect("original roots");
        native
            .retained
            .retain_origin_node(&population)
            .expect("known node");
        let unregistered = vec![(
            population.clone(),
            "a".to_owned(),
            FieldRef::new(field_owner.clone(), "next"),
            origins.clone(),
        )];
        assert!(
            matches!(
                ledger.validate_delta_inputs(&original, &unregistered, &mut native.retained),
                Err(ProjectionStop::Fault(_))
            ),
            "unknown normal/blocked backing is never free"
        );
        ledger
            .retain(&origins, &mut native)
            .expect("actual incoming backing/locus");
        let (_, _, normal) = input(false);
        ledger
            .retain(&normal, &mut native)
            .expect("known backing before adding an UNKNOWN empty-view locus");
        let old_empty = normal
            .with_locus(ReferenceOriginLocus::Result)
            .select(&PathStep::Field("missing".into()));
        assert!(old_empty.is_empty());
        let row = vec![(
            population.clone(),
            "a".to_owned(),
            FieldRef::new(field_owner.clone(), "next"),
            old_empty,
        )];
        assert!(
            matches!(
                ledger.validate_delta_inputs(&original, &row, &mut native.retained),
                Err(ProjectionStop::Fault(_))
            ),
            "unknown old locus is checked even when view empty"
        );
        let foreign_owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
        let mut foreign = super::super::retained::LogicalValueRetention::new(&foreign_owner);
        assert!(
            matches!(
                ledger.validate_delta_inputs(&original, &[], &mut foreign),
                Err(ProjectionStop::Fault(_))
            ),
            "node equality cannot confer another budget owner's authority"
        );
        let unknown = fsl_semantics::model::key::population_node_key(&DeclarationKey {
            package: "fixture/origin-delta".into(),
            node: "ix://fixture/origin-delta/unknown".into(),
        })
        .expect("actual native different node");
        let row = vec![(
            unknown,
            "a".to_owned(),
            FieldRef::new(field_owner, "next"),
            origins,
        )];
        assert!(
            matches!(
                ledger.validate_delta_inputs(&original, &row, &mut native.retained),
                Err(ProjectionStop::Fault(_))
            ),
            "native child registration precedes any copying"
        );
        let retained_before_cancel = owner.usage().retained_bytes;
        owner.cancel(CancelCause::Requested);
        assert!(matches!(
            ledger.validate_delta_inputs(&original, &[], &mut native.retained),
            Err(ProjectionStop::Owned(BudgetStop::Cancelled(
                CancelCause::Requested
            )))
        ));
        assert_eq!(owner.usage().retained_bytes, retained_before_cancel);
    }
}

fn run(grant: u64, work: u64) -> (Result<(), ProjectionStop>, DiagnosticUsage) {
    let (population, field_owner, origins) = input(false);
    let mut limits = LIMITS;
    limits.work_units = work;
    let owner = DiagnosticBudget::new(grant, limits, &Cancel::new());
    let mut native = NativeValues::new(&owner);
    let mut ledger = LogicalOriginRetention::new(&owner);
    let original = ObjectEnvironment::default().into_reference_origin_indices();
    let result = (|| {
        ledger.retain_indices(&original, None, &mut native)?;
        ledger.retain(&origins, &mut native)?;
        let rows = rows(&owner, &mut native, &population, field_owner, &origins, "a")?;
        let output = construct(&owner, &mut native, &mut ledger, &original, rows)?;
        drop(output);
        Ok(())
    })();
    owner.cancel(CancelCause::Requested);
    // Actual canonical first-error slot preserves the earlier original helper
    // failure before a later owner cancellation, without cloning that cause.
    let result = if let Err(original) = result {
        let mut admission = ConstructionAdmission {
            owner: &owner,
            retained: &mut native.retained,
            origins: super::OriginAdmission::ValueOnly,
            stopped: None,
        };
        admission.remember(original);
        let _ = filament_exact::IntegerDecimalBudget::work(&mut admission, 1);
        Err(admission.stopped.expect("actual first original cause"))
    } else {
        Ok(())
    };
    (result, owner.usage())
}

#[trace("FR-226-AC-13")]
#[test]
fn actual_delta_constructor_and_adoption_keep_zero_exact_denial_prefixes() {
    let (success, measured) = run(100_000_000, 1_000_000);
    success.expect("actual original pipeline");
    for retained in [
        0,
        measured.retained_bytes - 1,
        measured.retained_bytes,
        measured.retained_bytes + 1,
    ] {
        let (result, usage) = run(retained, 1_000_000);
        if retained >= measured.retained_bytes {
            result.expect("exact real ownership fits");
            assert_eq!(usage.retained_bytes, measured.retained_bytes);
        } else {
            assert!(matches!(
                result,
                Err(ProjectionStop::Owned(BudgetStop::Limit(_)))
            ));
            assert!(usage.retained_bytes <= retained);
        }
    }
    for work in [
        0,
        measured.work_units - 1,
        measured.work_units,
        measured.work_units + 1,
    ] {
        let (result, usage) = run(100_000_000, work);
        if work >= measured.work_units {
            result.expect("exact real work fits");
            assert_eq!(usage.work_units, measured.work_units);
        } else {
            assert!(matches!(
                result,
                Err(ProjectionStop::Owned(BudgetStop::Accounting(_)))
            ));
            assert!(usage.work_units <= work);
        }
    }
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn constructed_delta_and_locus_survive_actual_baseline_then_release_on_gc() {
    let (population, field_owner, origins) = input(false);
    let owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
    let mut native = NativeValues::new(&owner);
    let mut ledger = LogicalOriginRetention::new(&owner);
    let original = ObjectEnvironment::default().into_reference_origin_indices();
    ledger
        .retain_indices(&original, None, &mut native)
        .expect("original roots");
    ledger.retain(&origins, &mut native).expect("input view");
    let rows = rows(&owner, &mut native, &population, field_owner, &origins, "a")
        .expect("known actual inputs");
    let output = construct(&owner, &mut native, &mut ledger, &original, rows)
        .expect("real native constructor+same-owner adoption");
    let mut probe = Probe::default();
    output
        .visit_delta_storage(&mut probe)
        .expect("actual root/locus probes");
    native
        .collect(&[], &[], &baseline(&[&output]), &mut ledger)
        .expect("SAME original two-ledger atomic GC");
    drop(output);
    assert!(probe.delta.as_ref().expect("delta").upgrade().is_some());
    assert!(probe.locus.as_ref().expect("locus").upgrade().is_some());
    native
        .collect(&[], &[], &baseline(&[]), &mut ledger)
        .expect("original GC without those baseline roots");
    assert!(
        probe.delta.as_ref().expect("delta").upgrade().is_none(),
        "actual native delta storage released"
    );
    assert!(
        probe.locus.as_ref().expect("locus").upgrade().is_none(),
        "actual native new locus released"
    );
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn actual_factory_keeps_known_selected_blocked_and_empty_views_distinct() {
    for mode in 0..3 {
        let (population, field_owner, origins) = input(mode == 1);
        let owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
        let mut native = NativeValues::new(&owner);
        let mut ledger = LogicalOriginRetention::new(&owner);
        let original = ObjectEnvironment::default().into_reference_origin_indices();
        ledger
            .retain_indices(&original, None, &mut native)
            .expect("original native roots");
        ledger
            .retain(&origins, &mut native)
            .expect("actual original backing/locus");
        let view = if mode == 2 {
            origins.select(&PathStep::Field("missing".into()))
        } else {
            origins.clone()
        };
        let rows = rows(&owner, &mut native, &population, field_owner, &view, "a")
            .expect("same original row owner");
        let output = construct(&owner, &mut native, &mut ledger, &original, rows)
            .expect("actual original factory/controlled continuation");
        let mut probe = Probe {
            expected: Some(population),
            ..Probe::default()
        };
        output
            .visit_delta_storage(&mut probe)
            .expect("same actual output visitor");
        assert_eq!(probe.selected_matches, Some(mode == 0));
        assert_eq!(
            probe.blocked,
            if mode == 1 {
                Some(CollectionKind::Set)
            } else {
                None
            }
        );
        let locus = probe
            .locus
            .expect("actual original output locus")
            .upgrade()
            .expect("still owned by actual delta");
        if mode == 2 {
            assert!(
                matches!(locus.as_ref(),ReferenceOriginLocus::Parameter(name) if name=="actual-input-view"),
                "empty view preserves ONLY its genuine known old locus"
            );
        } else {
            assert!(
                matches!(locus.as_ref(),ReferenceOriginLocus::ObjectField{owner,..} if owner=="a"),
                "only actual nonempty native delta entry constructs a new ObjectField locus"
            );
        }
    }
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn existing_environment_metadata_uses_normal_registration_before_known_copy() {
    // Existing ordinary metadata is an input, not claimed to be an output
    // of a paid diagnostic constructor. Normal retention must fund it.
    let (population, field_owner, origins) = input(false);
    let original = ObjectEnvironment::default().into_reference_origin_indices();
    let indices = original.with_delta(vec![(
        population,
        "ordinary-input".repeat(23),
        FieldRef::new(field_owner, "next"),
        origins,
    )]);
    let environment = indices.install(ObjectEnvironment::default());
    let owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
    let mut native = NativeValues::new(&owner);
    let mut ledger = LogicalOriginRetention::new(&owner);
    assert!(
        matches!(
            ledger.validate_environment_inputs(&environment, &mut native.retained),
            Err(ProjectionStop::Fault(_))
        ),
        "unregistered existing input cannot be adopted free"
    );
    ledger
        .retain_environment(&environment, &mut native)
        .expect("normal original metadata registration");
    let first = owner.usage().retained_bytes;
    assert!(
        first > 512,
        "actual original map/locus/text/node payload, not just two handles"
    );
    ledger
        .retain_environment(&environment, &mut native)
        .expect("actual shared roots");
    assert_eq!(
        owner.usage().retained_bytes - first,
        16,
        "two actual outgoing root references, payload once"
    );
    ledger
        .validate_environment_inputs(&environment, &mut native.retained)
        .expect("known before copying, no extracted index product");
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn denied_constructed_delta_registration_rolls_back_all_new_parent_and_locus_pins() {
    let (ok, measured) = run(100_000_000, 1_000_000);
    ok.expect("real complete pipeline cost");
    let (population, field_owner, origins) = input(false);
    let owner = DiagnosticBudget::new(measured.retained_bytes - 1, LIMITS, &Cancel::new());
    let mut native = NativeValues::new(&owner);
    let mut ledger = LogicalOriginRetention::new(&owner);
    let original = ObjectEnvironment::default().into_reference_origin_indices();
    ledger
        .retain_indices(&original, None, &mut native)
        .expect("original roots fit before later denial");
    ledger
        .retain(&origins, &mut native)
        .expect("actual input view");
    let rows =
        rows(&owner, &mut native, &population, field_owner, &origins, "a").expect("input row fits");
    ledger
        .validate_delta_inputs(&original, &rows, &mut native.retained)
        .expect("inputs already registered");
    let output = {
        let mut admission = ConstructionAdmission {
            owner: &owner,
            retained: &mut native.retained,
            origins: super::OriginAdmission::ValueOnly,
            stopped: None,
        };
        let output = original
            .with_delta_with_budget(rows, &mut admission)
            .expect("native payload creation fits before ledger denial");
        assert!(admission.stopped.is_none());
        output
    };
    let mut probe = Probe::default();
    output
        .visit_delta_storage(&mut probe)
        .expect("actual parent/locus weak probes");
    let failed = ledger.adopt_constructed_delta(&original, &output, &mut native.retained);
    assert!(matches!(
        failed,
        Err(ProjectionStop::Owned(BudgetStop::Limit(_)))
    ));
    let spent = owner.usage().retained_bytes;
    drop(output);
    assert!(
        probe.delta.expect("native delta").upgrade().is_none(),
        "unfinished parent pin is not classified funded"
    );
    assert!(
        probe.locus.expect("native new locus").upgrade().is_none(),
        "unfinished child/locus pins roll back with parent"
    );
    assert_eq!(
        owner.usage().retained_bytes,
        spent,
        "drop never refunds admitted logical ownership"
    );
    ledger
        .validate_delta_inputs(&original, &[], &mut native.retained)
        .expect("original completed input roots remain known");
}
