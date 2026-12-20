// SPDX-License-Identifier: AGPL-3.0-or-later
//! Static footprint component controls through the real NativeValues owner.
//! These are not H producer/frontier or full route acceptance evidence.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_eval::SessionLimits;
use filament_exact::{Cancel, LimitKind, Value, ValueType};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
use fsl_foundation::Setting;
use ix_trace_rs::trace;

use super::admission::ProjectionStop;
use super::values::{NativeValues, ValueConstructionStop};
use crate::simulation::model::{
    DiagnosticFootprintError, DiagnosticValueBuild, ExpansionLimits, OperationRef,
};
use crate::simulation::sampled::world::{self, World};
use crate::simulation::{ExpansionStop, Footprint, Location};

const SESSION: SessionLimits = SessionLimits {
    live_occurrences: 4096,
    held: 0,
};
const IDENTITY: IdentityLimits = IdentityLimits {
    input_bytes: 1_000_000,
};

fn exercise(
    retained: u64,
    work: u64,
) -> (
    Result<Footprint, DiagnosticFootprintError>,
    DiagnosticUsage,
    Option<ProjectionStop>,
    Footprint,
) {
    let model = world::gate("self.up", "self.up = x", "");
    let world = World::new(&model);
    let system = world.system();
    let pre = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Ready")
        .expect("real authored precondition");
    let anchored = pre.operation().expect("real native operation anchor");
    let operation = OperationRef {
        declaring: anchored.declaring().clone(),
        name: anchored.declaration().name(),
        receiver: pre.context().clone(),
    };
    let instances = system
        .instances(&ValueType::Reference(pre.context().clone()))
        .unwrap();
    let instance = instances.first().expect("actual admitted initial instance");
    let receiver = system
        .bound_reference(pre.context().clone(), instance)
        .unwrap();
    let selected = Arc::new(
        world
            .package
            .checked()
            .state_clauses()
            .iter()
            .map(|clause| clause.identity().clone())
            .collect(),
    );
    let field = DeclarationKey {
        package: model.package.to_owned(),
        node: model.ident("Gate/up"),
    };
    let read = Location::Field {
        object: receiver.clone(),
        field: field.clone(),
    };
    let membership = Location::Membership {
        population: instance.population.clone(),
        object: receiver.clone(),
    };
    let reads = BTreeSet::from([read, membership]);
    // The original fixture's plain modifies field is an any-object frame.
    let expected = Footprint {
        reads: reads.clone(),
        enabling: reads,
        writes: BTreeSet::from([Location::AnyField { field }]),
    };
    let request = Cancel::new();
    let _counting = request.count_charges();
    let mut limits = system.meter_limits();
    limits.work_units = work;
    let owner = DiagnosticBudget::new(retained, limits, &request);
    let system = system.for_diagnostics(
        &owner,
        ExpansionLimits {
            max_candidates: 1_000_000,
        },
    );
    let values = RefCell::new(NativeValues::new(&owner));
    let first = RefCell::new(None);
    let result = {
        // Same actual private construction handoff as production. The
        // expansion marker is only unwinding; the moved original Projection
        // stop remains in first and is the assertion's authoritative cause.
        let construct = |build: &mut DiagnosticValueBuild<'_>| match values
            .borrow_mut()
            .construct_value(build, SESSION)
        {
            Ok(value) => Ok(value),
            Err(ValueConstructionStop::Expansion(original)) => Err(original),
            Err(ValueConstructionStop::Projection(original)) => {
                if first.borrow().is_none() {
                    *first.borrow_mut() = Some(original);
                }
                Err(ExpansionStop {
                    cause: crate::simulation::model::EXHAUSTED,
                    limit: None,
                    allocation_requested: None,
                    kernel: None,
                })
            }
        };
        system.diagnostic_operation_footprint(
            &operation,
            &receiver,
            &[("x".to_owned(), Value::Boolean(true))],
            &selected,
            IDENTITY,
            &construct,
        )
    };
    assert_eq!(
        request.charges(),
        0,
        "static diagnostics never poll/charge the verdict token"
    );
    let usage = owner.usage();
    let stopped = first.into_inner();
    (result, usage, stopped, expected)
}

#[trace("FR-226-AC-13", "FR-155-AC-2", "FR-155-AC-4")]
#[test]
fn original_static_operation_footprints_keep_native_fields_and_membership_at_exact_retained_bound()
{
    let (result, usage, stopped, expected) = exercise(1_000_000, 10_000_000);
    let footprint = result.unwrap_or_else(|error| {
        panic!(
            "preliminary retained-cost measurement stopped: {error:?}; usage={usage:?}; cause={stopped:?}"
        )
    });
    assert_eq!(footprint, expected);
    assert!(stopped.is_none());
    assert!(usage.retained_bytes > 0);
    for bound in [
        0,
        usage.retained_bytes - 1,
        usage.retained_bytes,
        usage.retained_bytes + 1,
    ] {
        let (result, used, stopped, expected) = exercise(bound, 10_000_000);
        if bound < usage.retained_bytes {
            assert!(result.is_err());
            let Some(ProjectionStop::Owned(BudgetStop::Limit(original))) = stopped else {
                panic!("original diagnostic retained-byte denial");
            };
            assert_eq!(original.setting(), Setting::AnalysisRetainedBytes);
            assert_eq!(original.configured_bound(), bound);
            assert!(used.retained_bytes <= bound);
        } else {
            assert_eq!(result.unwrap(), expected);
            assert!(stopped.is_none());
            assert_eq!(used, usage);
        }
    }
}

#[trace("FR-226-AC-13", "FR-155-AC-2", "FR-155-AC-4")]
#[test]
fn original_static_operation_footprints_keep_first_native_work_denial_and_exact_completion() {
    let (result, usage, stopped, expected) = exercise(1_000_000, 10_000_000);
    let footprint = result.unwrap_or_else(|error| {
        panic!(
            "preliminary work-cost measurement stopped: {error:?}; usage={usage:?}; cause={stopped:?}"
        )
    });
    assert_eq!(footprint, expected);
    assert!(stopped.is_none());
    assert!(usage.work_units > 0);
    for bound in [
        0,
        usage.work_units - 1,
        usage.work_units,
        usage.work_units + 1,
    ] {
        let (result, used, stopped, expected) = exercise(1_000_000, bound);
        if bound < usage.work_units {
            assert!(result.is_err());
            let Some(ProjectionStop::Owned(BudgetStop::Accounting(original))) = stopped else {
                panic!("original native work denial");
            };
            assert_eq!(original.limit_kind, LimitKind::WorkUnits);
            assert_eq!(original.limit, bound);
            assert!(used.work_units <= bound);
        } else {
            assert_eq!(result.unwrap(), expected);
            assert!(stopped.is_none());
            assert_eq!(used, usage);
        }
    }
}

#[derive(Clone, Copy)]
enum ClauseSelectionCase {
    Dispatch,
    All,
    ExplicitAll,
    Ready,
    Moved,
    Empty,
}

struct SelectionRun {
    footprint: Footprint,
    usage: DiagnosticUsage,
    expected_all: Footprint,
    expected_empty: Footprint,
}

fn selection_run(
    model: &world::Model,
    world: &World,
    system: crate::simulation::model::ModelSystem<'_>,
    package: Option<(
        &crate::simulation::model::PackageModelInput<'_>,
        &fsl_package::BarePackage<'_>,
    )>,
    selection: ClauseSelectionCase,
    legacy_wrapper: bool,
) -> SelectionRun {
    use filament_exact::{EffectiveId, NodeKey, ObjectReference};

    if matches!(selection, ClauseSelectionCase::Dispatch) {
        assert_dispatches_before_posts(&system, world, model);
    }

    let request = Cancel::new();
    let _counting = request.count_charges();
    // A sufficient grant (FR-226-AC-13 "all other grants sufficient"); no
    // figure is asserted against it. Each strict-package clause projection
    // builds a caller-funded WireGraph whose map inserts prepay every entry as
    // a collision at S * (S + T) work. This fixture's largest single prepay is
    // 382 * (382 + 1134) * 20 = 11_582_240 work units, above a 10M grant.
    let mut limits = system.meter_limits();
    limits.work_units = 1_000_000_000;
    let owner = DiagnosticBudget::new(10_000_000, limits, &request);
    let system = system.for_diagnostics(
        &owner,
        ExpansionLimits {
            max_candidates: 1_000_000,
        },
    );
    let values = RefCell::new(NativeValues::new(&owner));
    let first = RefCell::new(None);
    let construct = |build: &mut DiagnosticValueBuild<'_>| match values
        .borrow_mut()
        .construct_value(build, SESSION)
    {
        Ok(value) => Ok(value),
        Err(ValueConstructionStop::Expansion(original)) => Err(original),
        Err(ValueConstructionStop::Projection(original)) => {
            if first.borrow().is_none() {
                *first.borrow_mut() = Some(original);
            }
            Err(ExpansionStop {
                cause: crate::simulation::model::EXHAUSTED,
                limit: None,
                allocation_requested: None,
                kernel: None,
            })
        }
    };

    // Prepared package bodies use the REAL package owner's ORIGINAL world and
    // the SAME actual constructor Meter/admission, never bare.world() or an
    // uncharged runtime projection. Authenticated declaration rows are moved.
    let mut prepared = Vec::<crate::value::ProjectedClause>::new();
    if let Some((input, bare)) = package {
        assert!(
            system.source_package().is_none(),
            "strict package never falls back to source"
        );
        let mut declarations = bare
            .state_clause_declarations()
            .expect("actual admitted clause declarations");
        construct(&mut |meter, _session, budget| {
            for declaration in declarations.drain(..) {
                budget.work(1).expect("fixture preparation work fits");
                let clause = bare
                    .project_state_clause_with(
                        &declaration.identity,
                        &declaration.name,
                        input.refinement_world(),
                        meter,
                        budget,
                    )
                    .unwrap_or_else(|error| {
                        panic!(
                            "actual owner-funded admitted projection failed: {error:?}; usage={:?}; original projection stop={:?}",
                            owner.usage(),
                            first.borrow()
                        )
                    });
                let bytes = std::mem::size_of::<crate::value::ProjectedClause>();
                budget.reserve(bytes).expect("actual prepared row fits");
                let requested = (prepared.len() + 1)
                    .checked_mul(bytes)
                    .expect("finite fixture");
                budget
                    .permit_allocation(requested)
                    .expect("actual preparation permission");
                prepared
                    .try_reserve_exact(1)
                    .expect("native prepared row allocation");
                prepared.push(crate::value::ProjectedClause {
                    declaration,
                    clause,
                });
            }
            Ok(None)
        })
        .expect("actual package preparation completes");
    } else {
        assert!(system.source_package().is_some());
    }

    let (receiver_type, declaring, operation_name, ready, moved, identities): (
        EffectiveId,
        EffectiveId,
        &str,
        NodeKey,
        NodeKey,
        Vec<NodeKey>,
    ) = if package.is_some() {
        let ready = prepared
            .iter()
            .find(|clause| clause.declaration.name == "Ready")
            .expect("actual admitted precondition");
        let moved = prepared
            .iter()
            .find(|clause| clause.declaration.name == "Moved")
            .expect("actual admitted postcondition");
        let operation = ready
            .declaration
            .operation
            .as_ref()
            .expect("actual operation anchor");
        (
            ready.declaration.context.clone(),
            operation.declaring.clone(),
            operation.operation.as_str(),
            ready.declaration.identity.clone(),
            moved.declaration.identity.clone(),
            prepared
                .iter()
                .map(|clause| clause.declaration.identity.clone())
                .collect(),
        )
    } else {
        let ready = world
            .package
            .checked()
            .state_clauses()
            .iter()
            .find(|clause| clause.name() == "Ready")
            .expect("actual authored precondition");
        let moved = world
            .package
            .checked()
            .state_clauses()
            .iter()
            .find(|clause| clause.name() == "Moved")
            .expect("actual authored postcondition");
        let operation = ready.operation().expect("actual source operation anchor");
        (
            ready.context().clone(),
            operation.declaring().clone(),
            operation.declaration().name(),
            ready.identity().clone(),
            moved.identity().clone(),
            world
                .package
                .checked()
                .state_clauses()
                .iter()
                .map(|clause| clause.identity().clone())
                .collect(),
        )
    };
    let instances = system
        .instances(&ValueType::Reference(receiver_type.clone()))
        .expect("actual receiver population");
    assert_eq!(instances.len(), 1);
    let instance = instances.first().expect("actual sole admitted receiver");
    let receiver: ObjectReference = system
        .bound_reference(receiver_type.clone(), instance)
        .expect("native receiver identity");
    let operation = OperationRef {
        declaring,
        name: operation_name,
        receiver: receiver_type,
    };
    let selected: Option<Arc<BTreeSet<NodeKey>>> = match selection {
        ClauseSelectionCase::Dispatch | ClauseSelectionCase::All => None,
        ClauseSelectionCase::ExplicitAll => Some(Arc::new(identities.into_iter().collect())),
        ClauseSelectionCase::Ready => Some(Arc::new(BTreeSet::from([ready]))),
        ClauseSelectionCase::Moved => Some(Arc::new(BTreeSet::from([moved]))),
        ClauseSelectionCase::Empty => Some(Arc::new(BTreeSet::new())),
    };
    let arguments = [("x".to_owned(), Value::Boolean(true))];
    let derive = |selected: Option<&Arc<BTreeSet<NodeKey>>>| match (package, legacy_wrapper) {
        (None, false) => system.diagnostic_operation_footprint_selecting(
            &operation,
            &receiver,
            &arguments,
            selected.map(Arc::as_ref),
            IDENTITY,
            &construct,
        ),
        (None, true) => system.diagnostic_operation_footprint(
            &operation,
            &receiver,
            &arguments,
            selected
                .as_ref()
                .expect("legacy wrapper has explicit selection"),
            IDENTITY,
            &construct,
        ),
        (Some((input, _)), false) => system.diagnostic_package_operation_footprint_selecting(
            &operation,
            &receiver,
            &arguments,
            selected.map(Arc::as_ref),
            input.refinement_world(),
            &prepared,
            IDENTITY,
            &construct,
        ),
        (Some((input, _)), true) => system.diagnostic_package_operation_footprint(
            &operation,
            &receiver,
            &arguments,
            selected
                .as_ref()
                .expect("legacy wrapper has explicit selection"),
            input.refinement_world(),
            &prepared,
            IDENTITY,
            &construct,
        ),
    };
    let footprint = if matches!(selection, ClauseSelectionCase::Dispatch) {
        let full = derive(None).expect("application footprint");
        let post_only = Location::Field {
            object: receiver.clone(),
            field: DeclarationKey {
                package: model.package.to_owned(),
                node: model.ident("Gate/checked"),
            },
        };
        assert!(full.reads.contains(&post_only));
        assert!(!full.writes.is_empty());
        system.dispatch_footprint(|pre| derive(Some(pre)))
    } else {
        derive(selected.as_ref())
    }
    .expect("the original native static footprint derives");
    assert!(first.borrow().is_none());
    assert_eq!(
        request.charges(),
        0,
        "paid static selection never polls the verdict request"
    );
    let field = DeclarationKey {
        package: model.package.to_owned(),
        node: model.ident("Gate/up"),
    };
    let membership = Location::Membership {
        population: instance.population.clone(),
        object: receiver.clone(),
    };
    let empty_reads = BTreeSet::from([membership.clone()]);
    let all_reads = BTreeSet::from([
        membership,
        Location::Field {
            object: receiver,
            field: field.clone(),
        },
    ]);
    let writes = BTreeSet::from([Location::AnyField { field }]);
    let expected_empty = Footprint {
        reads: empty_reads.clone(),
        enabling: empty_reads,
        writes: writes.clone(),
    };
    let expected_all = Footprint {
        reads: all_reads.clone(),
        enabling: all_reads,
        writes,
    };
    SelectionRun {
        footprint,
        usage: owner.usage(),
        expected_all,
        expected_empty,
    }
}

fn exercise_selection(
    package_route: bool,
    selection: ClauseSelectionCase,
    legacy_wrapper: bool,
) -> SelectionRun {
    let model = if matches!(selection, ClauseSelectionCase::Dispatch) {
        let mut model = world::gate("not self.up", "pre(self.checked) and self.up = x", "");
        model.fields.push(("checked", world::BOOLEAN.to_owned()));
        model.initial["checked"] = serde_json::json!({"boolean": false});
        model
    } else {
        world::gate("self.up", "self.up = x", "")
    };
    let world = World::new(&model);
    if !package_route {
        return selection_run(
            &model,
            &world,
            world.system(),
            None,
            selection,
            legacy_wrapper,
        );
    }
    let read = fsl_package::read_evaluation_package(
        &world.package,
        fsl_semantics::library::LibraryName::new(world.package.checked().package_name())
            .expect("native library name"),
        world.packages(),
        fsl_package::V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("actual checked source emits and strict bytes admit");
    let admitted = read.admitted();
    let mut rows_budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let rows = fsl_package::identity_rows(read.emission(), admitted, &mut rows_budget)
        .expect("genuine emitted identity join");
    let mut equality_budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let equality = fsl_package::equality_witness(read.emission(), admitted, &mut equality_budget)
        .expect("genuine emitted equality join");
    let mut join_budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let bare = fsl_package::BarePackage::new(admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &mut join_budget,
        )
        .expect("strict bare supply admits actual native witnesses");
    let input = crate::simulation::model::PackageModelInput::of(
        &bare,
        world.packages(),
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("actual package model authority admits");
    let system = world
        .admit_input(input.input(), 1_000_000)
        .expect("original model request admits");
    selection_run(
        &model,
        &world,
        system,
        Some((&input, &bare)),
        selection,
        legacy_wrapper,
    )
}

fn assert_dispatches_before_posts(
    system: &crate::simulation::model::ModelSystem<'_>,
    world: &World,
    model: &world::Model,
) {
    let ready = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Ready")
        .expect("precondition");
    let anchor = ready.operation().expect("operation");
    let operation = OperationRef {
        declaring: anchor.declaring().clone(),
        name: anchor.declaration().name(),
        receiver: ready.context().clone(),
    };
    let initial = world::initial(system);
    let (dispatched, applied) = system
        .apply_compensation(&initial, &operation, &mut system.budget())
        .expect("dispatch walk");
    assert!(dispatched);
    assert!(applied.successors.is_empty());
    let calls = system
        .compensation_dispatches(&initial, &operation)
        .expect("dispatches");
    assert_eq!(
        calls.len(),
        2,
        "both Boolean arguments pass the precondition"
    );
    for call in calls {
        let dispatch = system
            .dispatch_footprint(|pre| system.footprint_selecting(&call, Some(pre)))
            .expect("dispatch dependencies");
        let full = system.footprint(&call).expect("application dependencies");
        let reads = |footprint: &Footprint, name: &str| {
            let node = model.ident(name);
            footprint.reads.iter().any(
                |location| matches!(location, Location::Field { field, .. } if field.node == node),
            )
        };
        assert!(reads(&dispatch, "Gate/up"));
        assert!(!reads(&dispatch, "Gate/checked"));
        assert!(reads(&full, "Gate/checked"));
        assert_eq!(dispatch.reads, dispatch.enabling);
        assert!(dispatch.writes.is_empty());
    }
}

#[trace("FR-893-AC-6")]
#[test]
fn compensation_dispatch_excludes_post_only_reads_in_source_and_package() {
    for package in [false, true] {
        let run = exercise_selection(package, ClauseSelectionCase::Dispatch, false);
        assert_eq!(run.footprint.reads, run.expected_all.reads);
        assert_eq!(run.footprint.enabling, run.expected_all.enabling);
        assert!(run.footprint.writes.is_empty());
    }
}

fn assert_selection_routes(package_route: bool) {
    let all = exercise_selection(package_route, ClauseSelectionCase::All, false);
    assert_eq!(all.footprint, all.expected_all);
    let explicit = exercise_selection(package_route, ClauseSelectionCase::ExplicitAll, false);
    assert_eq!(
        all.footprint, explicit.footprint,
        "None retains the original all-clause footprint"
    );
    let empty = exercise_selection(package_route, ClauseSelectionCase::Empty, false);
    assert_eq!(empty.footprint, empty.expected_empty);
    assert_ne!(
        all.footprint.reads, empty.footprint.reads,
        "Some(empty) cannot mean all"
    );
    assert_eq!(
        all.footprint.writes, empty.footprint.writes,
        "selection never drops the native operation frame"
    );
    for selection in [
        ClauseSelectionCase::ExplicitAll,
        ClauseSelectionCase::Ready,
        ClauseSelectionCase::Moved,
        ClauseSelectionCase::Empty,
    ] {
        let old = exercise_selection(package_route, selection, true);
        let new = exercise_selection(package_route, selection, false);
        assert_eq!(old.footprint, new.footprint);
        assert_eq!(
            old.usage, new.usage,
            "the original Some wrapper changes no native budget schedule"
        );
    }
    let pre = exercise_selection(package_route, ClauseSelectionCase::Ready, false);
    let post = exercise_selection(package_route, ClauseSelectionCase::Moved, false);
    assert_eq!(pre.footprint, pre.expected_all);
    assert_eq!(
        post.footprint, post.expected_empty,
        "only the precondition contributes this extra field read"
    );
}

#[trace("FR-226-AC-13", "FR-155-AC-2", "FR-155-AC-4")]
#[test]
fn paid_source_optional_selection_preserves_all_empty_and_original_selected_costs() {
    assert_selection_routes(false);
}

#[trace("FR-226-AC-13", "FR-155-AC-2", "FR-155-AC-4")]
#[test]
fn paid_strict_package_optional_selection_preserves_all_empty_and_original_selected_costs() {
    assert_selection_routes(true);
}
