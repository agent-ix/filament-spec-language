// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native caller operations retain their original accounting and codec owners.

use super::{NativeProbabilityAdmission, NativeProbabilityOperations};
use crate::exact_probabilistic::route::{
    FundedProbability, ProbabilityFunding, ProbabilityOperations,
};
use filament_exact::{
    Cancel, CancelCause, Charge, ChargePoint, Integer, IntegerDecimalBudget, LimitKind, WorkScope,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::ModelKeyError;
use fsl_replay::{
    GeneralLongRunControl, NativeGeneralLongRunControl, ProbabilityDocumentError,
    ProbabilityDocumentLimit, ProbabilityDocumentLimits, Schedule,
};
use ix_trace_rs::trace;

fn world(laws: &str) -> crate::timed_world::World {
    crate::timed_world::world(
        &crate::timed_world::document(
            &["x"],
            &[("pulse", &["x"]), ("other", &["x"])],
        ),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &format!(
            "{}\
            pre Pulse using v on M::Call::pulse {{ self.x >= 1 ms }}\n\
            post Pulsed using v on M::Call::pulse {{ self.x = 0 ms }}\n\
            pre Other using v on M::Call::other {{ self.x >= 1 ms }}\n\
            post Othered using v on M::Call::other {{ self.x = 0 ms }}\n\
            {laws}\n\
            probabilistic Q using ev on M over (c: M::Call) under every scheduler on origin {{ \
            quantile rational(1,2) of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) >= 1 ms }}",
            crate::timed_world::DENSE,
        ),
    )
}

const PULSE: &str = "delay M::Call::pulse ~ discrete { 1 ms: 1 };";
const BOTH: &str = "delay M::Call::pulse ~ discrete { 1 ms: 1 };\n\
    delay M::Call::other ~ discrete { 2 ms: 1 };";

#[trace("FR-204-AC-45")]
#[test]
fn native_operation_copies_preserve_the_existing_owner() {
    for laws in ["", PULSE, BOTH] {
        let world = world(laws);
        let system = world.system();
        let work = WorkScope::new(system.meter_limits());
        let mut meter = work.meter();
        let mut storage = 13;
        let cancel = Cancel::new();
        let mut admission =
            NativeProbabilityOperations.admission(&mut meter, &mut storage, 1 << 20, &cancel);
        let canonical = system
            .operations_with_budget(IdentityLimits::default(), &mut admission, &cancel)
            .unwrap();
        assert_eq!(canonical, system.operations());
        for (declaring, name, expected_text) in canonical {
            assert_eq!(
                system
                    .operation_text_with_budget(
                        &declaring,
                        name,
                        IdentityLimits::default(),
                        &mut admission,
                        &cancel,
                    )
                    .unwrap(),
                Some(expected_text),
            );
        }
        drop(admission);
        assert!(storage > 13);
        assert!(work.consumed_work() > 0);
    }
}

#[trace("FR-204-AC-45")]
#[test]
fn native_admission_keeps_spent_work_storage_and_deadline() {
    for case in 0..3 {
        let world = world(BOTH);
        let system = world.system();
        let mut scalar = system.meter_limits();
        if case == 0 {
            scalar.work_units = 5;
        }
        let work = WorkScope::new(scalar);
        if case == 0 {
            work.meter()
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(5_u64)))
                .unwrap();
        }
        let cancel = Cancel::new();
        if case == 2 {
            cancel.cancel(CancelCause::Deadline);
        }
        let mut meter = work.meter();
        let mut storage = 19;
        let bound = if case == 1 { 19 } else { 1 << 20 };
        let mut admission = NativeProbabilityAdmission::new(
            fsl_replay::ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel),
        );
        assert!(std::ptr::eq(admission.cancel(), &cancel));
        let error = system
            .operations_with_budget(IdentityLimits::default(), &mut admission, &cancel)
            .unwrap_err();
        match (case, admission.refusal(error)) {
            (0, ProbabilityDocumentError::Accounting(error)) => {
                assert_eq!(error.limit_kind, LimitKind::WorkUnits);
            }
            (
                1,
                ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    bound: 19,
                    ..
                },
            ) => {}
            (2, ProbabilityDocumentError::Cancelled(CancelCause::Deadline)) => {}
            _ => panic!("native copying retains the original interrupted phase"),
        }
        drop(admission);
        assert_eq!(storage, 19);
        if case == 0 {
            assert_eq!(work.consumed_work(), 5);
        }
    }
}

#[trace("FR-204-AC-45")]
#[test]
fn native_admission_retains_the_first_denial_until_consumed() {
    let cancel = Cancel::new();
    let work = WorkScope::new(fsl_replay::AccountingLimits::default().0);
    let mut meter = work.meter();
    let mut storage = 19;
    let mut admission =
        NativeProbabilityOperations.admission(&mut meter, &mut storage, 19, &cancel);
    assert!(admission.reserve_storage(1).is_err());
    cancel.cancel(CancelCause::Deadline);
    assert!(admission.work(1).is_err());
    assert!(matches!(
        admission.refusal(ModelKeyError::Denied),
        ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            bound: 19,
            actual: 20,
        }
    ));
    assert!(matches!(
        admission.refusal(ModelKeyError::Denied),
        ProbabilityDocumentError::KeyDenied
    ));
    drop(admission);
    assert_eq!(storage, 19);
}

fn native_controls() -> Vec<GeneralLongRunControl> {
    use crate::exact_probabilistic::elapsed_region::long_run as kernel;
    use fsl_eval::simulation::model::{ModelSystem, TimedSystem};

    let world = crate::timed_world::general_original_share_world(
        false,
        ">= rational(1, 10)",
        "<= rational(1, 4)",
    );
    let cancel = Cancel::new();
    let work = WorkScope::new(crate::timed_world::METER);
    let system =
        ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel).unwrap();
    let timed = TimedSystem::new(&system, "M").unwrap();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Upper");
    let reference = world.reference("c");
    let instance = system
        .claim_bindings(&claim.over().unwrap().1)
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let limits = ProbabilityDocumentLimits::for_exact(
        &crate::exact_probabilistic::ExactProbLimits::default(),
        system.meter_limits(),
    );
    let mut meter = work.meter();
    let mut storage = 23;
    let mut admission = NativeProbabilityOperations.admission(
        &mut meter,
        &mut storage,
        limits.storage_bytes,
        &cancel,
    );
    let grid = kernel::derive_grid(
        &timed,
        claim,
        &crate::exact_probabilistic::ExactProbLimits::default(),
        &cancel,
        &mut admission,
    )
    .unwrap();
    let source = kernel::every_free_native(
        kernel::SourceSubject {
            timed: &timed,
            claim,
            instance: Some(instance),
            binding: Some(&reference),
            activation: None,
            grid: &grid,
        },
        limits,
        &cancel,
        admission,
    )
    .expect("the original complete Given and tied source");
    source
        .product
        .states
        .iter()
        .map(|state| {
            GeneralLongRunControl::from_key(
                state
                    .certificate_state
                    .as_ref()
                    .expect("a genuine native source key"),
                limits,
            )
            .expect("the original typed control in the public source key")
        })
        .collect()
}

#[trace("FR-196-AC-31", "FR-204-AC-45")]
#[test]
fn genuine_native_fire_copy_stops_at_late_tie_without_refunding_given_prefix() {
    let controls = native_controls();
    let fire = controls
        .iter()
        .find(|control| {
            matches!(control, GeneralLongRunControl::Fire { given, tie, .. }
                if given.len() == 3 && tie.len() == 3)
        })
        .expect("a genuine complete Fire control");
    let GeneralLongRunControl::Fire {
        ready, given, tie, ..
    } = fire
    else {
        unreachable!()
    };
    let fire_before = fire.to_json().unwrap();
    let original_given = controls
        .iter()
        .find(|control| {
            matches!(control, GeneralLongRunControl::Given { ready: old, given: rows, .. }
                if old == ready && rows == given)
        })
        .expect("a genuine Given counterpart with the same complete prefix");
    let work = WorkScope::new(crate::timed_world::METER);
    let cancel = Cancel::new();
    let mut meter = work.meter();
    let mut storage = 31;
    {
        let mut admission =
            NativeProbabilityOperations.admission(&mut meter, &mut storage, 1 << 30, &cancel);
        let copied = admission
            .clone_general_control(original_given, IdentityLimits::default())
            .map_err(|error| admission.refusal(error))
            .unwrap();
        assert_eq!(copied.to_json().unwrap(), original_given.to_json().unwrap());
    }
    let given_spent = storage;
    let mut storage = 31;
    let mut admission =
        NativeProbabilityOperations.admission(&mut meter, &mut storage, given_spent, &cancel);
    let result = admission
        .clone_general_control(fire, IdentityLimits::default())
        .map_err(|error| admission.refusal(error));
    assert!(matches!(result, Err(ProbabilityDocumentError::Limit {
        limit: ProbabilityDocumentLimit::StorageBytes, bound, actual,
    }) if bound == given_spent && actual == given_spent
        + u64::try_from(tie.len() * std::mem::size_of::<Schedule>()).unwrap()));
    drop(admission);
    assert_eq!(
        storage, given_spent,
        "all genuine Given fields were copied before the denied tie allocation"
    );
    assert_eq!(fire.to_json().unwrap(), fire_before);
}

fn source_constructor_world() -> crate::timed_world::World {
    crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("pulse", &["x"])]),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &format!("{}\n\
                pre Pulse using v on M::Call::pulse {{ self.x >= 1 ms }}\n\
                post Pulsed using v on M::Call::pulse {{ self.x = 0 ms }}\n\
                time invariant Bounded when {{ true }} {{ self.x <= 1 ms }}\n\n\
                probabilistic Q using ev on M over (c: M::Call) under every scheduler on origin {{\
                quantile rational(1,2) of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) >= 1 ms }}\n",
                crate::timed_world::DENSE),
    )
}

#[cfg(target_pointer_width = "64")]
#[trace("FR-204-AC-45", "FR-877-AC-10")]
#[test]
fn native_source_constructor_preserves_original_first_reservation_and_prefix() {
    use crate::exact_probabilistic::{
        elapsed_region::SourceGraph, product_construction_counts,
        reset_product_construction_counts, ProductConstructionCounts, ProductRefusal, ProductStop,
    };

    let world = source_constructor_world();
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let mut limits = crate::exact_probabilistic::ExactProbLimits::default();
    limits.document.storage_bytes = 1 << 26;

    assert_eq!(std::mem::size_of::<NativeProbabilityOperations>(), 0);
    assert_eq!(std::mem::align_of::<NativeProbabilityOperations>(), 1);
    assert_eq!(std::mem::size_of::<SourceGraph>(), 208);
    assert_eq!(std::mem::align_of::<SourceGraph>(), 8);
    assert_eq!(
        std::mem::size_of::<std::cell::RefCell<NativeProbabilityAdmission<'_>>>(),
        128
    );
    assert_eq!(
        std::mem::align_of::<std::cell::RefCell<NativeProbabilityAdmission<'_>>>(),
        16
    );
    assert_eq!(
        std::mem::size_of::<std::cell::RefCell<fsl_replay::ProbabilityKeyAdmission<'_>>>(),
        128
    );
    assert_eq!(
        std::mem::align_of::<std::cell::RefCell<fsl_replay::ProbabilityKeyAdmission<'_>>>(),
        16
    );

    // Scoped clock selectors add eight inline bytes to TimedSystem. The
    // digital builder's 16-byte alignment increases the reservation by 16.
    for (bound, retained, spent) in [(1857, 1857, 8), (1856, 17, 4)] {
        let work = WorkScope::new(system.meter_limits());
        work.meter()
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(3_u64)))
            .expect("the original earlier phase spent three work units");
        let cancel = Cancel::new();
        let mut storage = 17;
        reset_product_construction_counts();
        super::native_reservation_observer::begin();
        let result = SourceGraph::build_admitted(
            &system,
            claim,
            &limits,
            &work,
            &mut storage,
            bound,
            &cancel,
            NativeProbabilityOperations,
        );
        let request = super::native_reservation_observer::take()
            .expect("the genuine native view received the constructor reservation");
        eprintln!(
            "native first reservation={request}, bound={bound}, retained={storage}, work={}",
            work.consumed_work()
        );
        assert_eq!(
            request, 1840,
            "the complete first allocation includes the scoped clock selectors"
        );
        assert_eq!(storage, retained);
        assert_eq!(work.consumed_work(), spent);
        let refusal = result
            .err()
            .expect("the next unpaid phase retains its refusal");
        assert!(
            matches!(refusal, ProductRefusal::Stopped(ProductStop::Limit {
            limit: fsl_replay::ModelCheckLimit::CertificateMaxWorkingBytes, value,
        }) if value == bound)
        );
        assert_eq!(
            product_construction_counts(),
            ProductConstructionCounts::default()
        );
    }
}
