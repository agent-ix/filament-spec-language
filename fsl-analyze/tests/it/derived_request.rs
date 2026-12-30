// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-124, FR-232 and FR-243 with FSpec FR-368 end to end: the request
//! writer's derived items. A request built by `SubjectContext` and finished
//! by `ModelRequest::derived` carries the caller's items first and then the
//! subject's derived items; each derived item is anchored at its subject's
//! `model_root`, routed by its dense mark, and settles through `analyze` on
//! the engine it is routed to: a dense subject's deadlock-freedom and
//! time-lock-freedom items on EN-6, an untimed subject's deadlock-freedom
//! item on EN-1.

use crate::derived_request_support::{
    counter_body, derived_model_item, model_obligation, settled, settled_owned, subject_context,
    written,
};
use crate::route::TestRoot;
use filament_checked::model::capability::Capability;
use filament_checked::model::terminal::TerminalMismatch;
use filament_exact::Cancel;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{
    analyze_items, derived_zone_item, AnalyzeItem, AnalyzeRecord, DerivedItemMismatch, Engines,
    TimedItem,
};
use fsl_analyze::model_check::manifest as en1;
use fsl_analyze::zone_check::manifest as en6;
use fsl_analyze::zone_check::{ZoneCheckItem, ZoneCheckLimits, ZoneCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{PopulationUniverse, TimedSystem, DEFAULT_MAX_CLOCKS};
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::node_occurrence;
use fsl_replay::SubjectIdentity;
use fsl_replay::{
    CertificateCheckLimits, CertifiedItem, IncompleteCause, InconclusiveCause, ModelCheckLimit,
    ModelTraceObservation, TerminalValue, ZoneCertificateRequest,
};
use fsl_route::deadlock::{ModelTemporalItem, NoAnchor, ProtocolTemporalItem};
use fsl_route::model_request::{ModelRequest, WrittenRequest};
use fsl_route::reductions::Reductions;
use fsl_route::request::items_from_requirements;
use fsl_route::request::{DerivedLimits, ExtentClassification, ItemKind, RequestItem};
use fsl_semantics::family::{ClaimExtent, Requirements};
use ix_trace_rs::trace;
use std::collections::BTreeSet;
use std::num::NonZeroU64;

use crate::dense_route_support::{ids, registry};
use crate::model_settle_support::case;
use crate::timed_world::{World, DENSE, PACKAGE};
use crate::zone_search::{rpc, rpc_claim_without_protocol_profile, INFINITE};

/// The claim FSpec FR-368 gives a derived item over a subject reading the
/// selection `identity` of `package`: its `model_root` node's `generated`
/// occurrence at ordinal 0.
fn root_claim(package: &CheckedPackage, identity: &str) -> OccurrenceKey {
    let (_, key) = package
        .checker_record()
        .model_roots()
        .find(|(selection, _)| selection.identity == identity)
        .unwrap_or_else(|| panic!("a model_root for {identity}"));
    OccurrenceKey::generated(
        key,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("bounded derived claim origin")
}

/// The kinds of `written`'s items, in index order.
fn kinds(written: &WrittenRequest<'_, SubjectIdentity>) -> Vec<Option<ItemKind>> {
    written.items().iter().map(RequestItem::item_kind).collect()
}

/// FSpec FR-368-AC-17 and AC-18 with FR-243, and the producer half of
/// AC-14 (the model subject's `model_root` anchor; the protocol anchor is
/// `race_freedom`'s) and of AC-16 (`unbounded`, no finite bound, no
/// `extent.bounds`; FSL writes no extent domain list): over the dense
/// `Rpc`, the request holds the authored clause at index 0, then the
/// deadlock-freedom and then the time-lock-freedom item. Both derived
/// items are `temporal-satisfaction`, unbounded with no finite bound, carry
/// no `hybrid-dynamics` requirement, name the same `model_root` claim, and
/// route to EN-6 alone.
#[trace("TC-698", "FR-243-AC-1")]
#[trace("TC-687", "FR-232-AC-1")]
#[trace("FSpec-TC-431")]
#[trace("FSpec-TC-302", "FSpec-FR-368-AC-17")]
#[trace("FSpec-TC-302", "FSpec-FR-368-AC-18")]
#[test]
fn a_dense_subjects_request_carries_its_derived_items_after_the_callers() {
    let world = rpc(4);
    let subject = ModelSubject {
        simulation: world.request(),
        proof_bounds: Vec::new(),
    };
    let written_context = subject_context(&subject);
    let written = written(&subject, &written_context, &DerivedLimits::default());
    assert_eq!(
        kinds(&written),
        [
            Some(ItemKind::Formula),
            Some(ItemKind::DeadlockFreedom),
            Some(ItemKind::TimeLockFreedom)
        ]
    );
    let claim = root_claim(&world.package, PACKAGE);
    for (position, item) in written.items().iter().enumerate().skip(1) {
        assert_eq!(item.index().get(), position);
        assert_eq!(item.occurrence(), &claim);
        assert_eq!(item.kind(), Capability::TemporalSatisfaction);
        assert_eq!(
            item.extent(),
            ExtentClassification::Unbounded {
                finite_bound_available: false
            }
        );
        assert!(item.requirements().is_empty());
        assert!(item.domains().is_empty());
        assert!(item.abstract_subject().is_none());
        assert_eq!(item.derived_limits(), Some(&DerivedLimits::default()));
        assert_eq!(
            ids(item.candidates().expect("a derived item's candidates")),
            [en6::BACKEND_ID]
        );
    }
    let authored = &written.items()[0];
    assert_eq!(authored.candidates(), None);
    assert_ne!(authored.occurrence(), &claim);
    assert!(written.unanchored().is_empty());
}

/// The EN-6 run of `written`'s derived item at `at` over `timed`, deciding
/// `item` and checked as `certified` under the clock bound `max_clocks`,
/// through `derived_zone_item`.
#[allow(clippy::too_many_arguments)] // one run's subject, check and item
fn zone_run<'w>(
    world: &'w World,
    provision: &'w fsl_package::PackageProvision,
    written: &WrittenRequest<'_, SubjectIdentity>,
    timed: &'w TimedSystem<'w, 'w>,
    reductions: &'w Reductions,
    max_clocks: NonZeroU64,
    at: usize,
    item: ZoneCheckItem<'w>,
    certified: CertifiedItem<'w>,
    output_owner: &mut OutputAdmission,
) -> Result<AnalyzeItem<'w>, DerivedItemMismatch> {
    let derived = &written.items()[at];
    let native = written.obligation(derived.index()).expect("its obligation");
    let obligation = fsl_route::deadlock::ItemObligation {
        subject: native
            .subject
            .to_settlement_scope(
                output_owner,
                TestRoot::new().bounds(),
                TestRoot::new().exec().builder(),
            )
            .expect("the original request owner funds its scope metadata"),
        kind: native.kind.clone(),
        reductions: native.reductions.clone(),
    };
    let timed_item = TimedItem {
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        request: ZoneCheckRequest {
            subject: timed,
            item,
            obligation,
            limits: ZoneCheckLimits::default(),
            reductions,
        },
        evidence: Some(fsl_analyze::analyze::TimedEvidence {
            certificate: ZoneCertificateRequest {
                identity: timed.system().identity_limits(),
                subject: fsl_replay::checked_subject(&(world.request()), Vec::new())
                    .expect("the zone subject names its package"),
                package_provision: Ok(Some(provision)),
                model: "M",
                max_clocks,
                item: certified,
            },
            certificate_limits: CertificateCheckLimits::default(),
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        }),
        value: crate::route::value_limits(),
    };
    derived_zone_item(derived, timed_item)
}

/// The records `analyze` settles for `items`.
fn output_owner() -> OutputAdmission {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    crate::analyze_cli_support::output_admission_for_limits(&output_limits)
}

fn analyzed(
    items: Vec<AnalyzeItem<'_>>,
    output_admission: &mut OutputAdmission,
) -> Vec<AnalyzeRecord> {
    let root = crate::route::TestRoot::new();
    analyze_items(
        &Engines::fsl().expect("the layer-A manifests register"),
        items,
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        output_admission,
    )
    .expect("the declared analysis output allowance admits this request")
}

/// FR-243-AC-1 and FR-232 end to end: the dense `Rpc`'s derived
/// deadlock-freedom and time-lock-freedom items, run through `analyze` by
/// `derived_zone_item` at their own request indices, settle on EN-6 with
/// FR-245's certificate check; an adapter given a run of another item
/// builds nothing.
#[trace("TC-698", "FR-243-AC-1")]
#[trace("TC-687", "FR-232-AC-1")]
#[test]
fn a_dense_subjects_derived_items_settle_on_en6() {
    let mut output_owner = output_owner();
    let world = rpc(4);
    let subject = ModelSubject {
        simulation: world.request(),
        proof_bounds: Vec::new(),
    };
    let written_context = subject_context(&subject);
    let written = written(&subject, &written_context, &DerivedLimits::default());
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let reductions = Reductions::default();
    let provision =
        crate::timed_world::package_provision(&world.package, world.request().limits.emit);
    let run = |at, item, certified, owner: &mut OutputAdmission| {
        zone_run(
            &world,
            &provision,
            &written,
            &timed,
            &reductions,
            DEFAULT_MAX_CLOCKS,
            at,
            item,
            certified,
            owner,
        )
    };
    let mismatch = run(
        1,
        ZoneCheckItem::TimeLockFreedom,
        CertifiedItem::TimeLockFreedom,
        &mut output_owner,
    )
    .err()
    .expect("a time-lock run is not the deadlock-freedom item's");
    assert_eq!(
        mismatch,
        DerivedItemMismatch::OtherItem {
            index: written.items()[1].index(),
            kind: ItemKind::DeadlockFreedom
        }
    );
    let records = analyzed(
        vec![
            run(
                1,
                ZoneCheckItem::DeadlockFreedom,
                CertifiedItem::DeadlockFreedom,
                &mut output_owner,
            )
            .expect("the deadlock-freedom run"),
            run(
                2,
                ZoneCheckItem::TimeLockFreedom,
                CertifiedItem::TimeLockFreedom,
                &mut output_owner,
            )
            .expect("the time-lock-freedom run"),
        ],
        &mut output_owner,
    );
    assert_eq!(
        records
            .iter()
            .map(|record| record.request_index.get())
            .collect::<Vec<_>>(),
        [1, 2]
    );
    for record in &records {
        let (backend, value) = settled(record);
        assert_eq!(backend, en6::BACKEND_ID);
        assert!(
            matches!(value, TerminalValue::Proved { .. }),
            "{:?}: {value:?}",
            record.request_index
        );
    }
}

/// FR-243 over a `time tick` subject (SR-1786001 FND-001): a timed subject
/// whose source is a tick, not `time dense`, routes its authored clause's
/// record and both derived items to EN-6 alone, never to EN-1, which has no
/// time-lock-freedom item; its deadlock-freedom item settles proved on
/// EN-6.
#[trace("TC-698", "FR-243-AC-1")]
#[trace("TC-687", "FR-232-AC-1")]
#[test]
fn a_tick_subjects_derived_items_route_to_en6_alone() {
    let world = crate::timed_world::world(
        &crate::timed_world::document(&[], &[("go", &["phase"]), ("tick", &["phase"])]),
        INFINITE,
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         time M tick M::Call::tick period 5 ms unit ms;\n\
         pre Go using v on M::Call::go { self.phase = 0 }\n\
         post Gone using v on M::Call::go { self.phase = 1 }\n\
         pre Tick using v on M::Call::tick { self.phase = 1 }\n\
         post Ticked using v on M::Call::tick { self.phase = 0 }\n\
         temporal Quiet using inf over (c: M::Call) clock \"model-steps\" on origin \
         { always holds(not c.retried) }\n",
    );
    let subject = ModelSubject {
        simulation: world.request(),
        proof_bounds: Vec::new(),
    };
    // FR-243: the authored clause over the tick subject is a timed item,
    // so its record routes to EN-6 alone too.
    let graph = world.package.checker_record();
    let occurrence = node_occurrence(&graph.checked().temporal_clauses()[0]);
    assert!(graph
        .requirements()
        .get(&occurrence)
        .expect("the clause's record")
        .requirements()
        .timed());
    let records = items_from_requirements(graph.requirements(), &registry(), None);
    let clause = records
        .iter()
        .find(|item| *item.occurrence() == occurrence)
        .expect("the clause's item");
    assert_eq!(ids(clause.candidates()), [en6::BACKEND_ID]);

    let written_context = subject_context(&subject);
    let written = written(&subject, &written_context, &DerivedLimits::default());
    assert_eq!(
        kinds(&written),
        [
            Some(ItemKind::Formula),
            Some(ItemKind::DeadlockFreedom),
            Some(ItemKind::TimeLockFreedom)
        ]
    );
    for item in &written.items()[1..] {
        assert_eq!(
            ids(item.candidates().expect("its candidates")),
            [en6::BACKEND_ID],
            "{:?}",
            item.item_kind()
        );
    }
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let reductions = Reductions::default();
    let mut output_owner = output_owner();
    let provision =
        crate::timed_world::package_provision(&world.package, world.request().limits.emit);
    let records = analyzed(
        vec![zone_run(
            &world,
            &provision,
            &written,
            &timed,
            &reductions,
            DEFAULT_MAX_CLOCKS,
            1,
            ZoneCheckItem::DeadlockFreedom,
            CertifiedItem::DeadlockFreedom,
            &mut output_owner,
        )
        .expect("the deadlock-freedom run")],
        &mut output_owner,
    );
    let (backend, value) = settled(&records[0]);
    assert_eq!(backend, en6::BACKEND_ID);
    assert!(matches!(value, TerminalValue::Proved { .. }), "{value:?}");
}

/// FSpec FR-368 "Negotiation" (SR-1786001 FND-002, SR-1786002 FND-003):
/// the caller's limits reach EN-6. With `max_states` 1 the dense `Rpc`'s
/// deadlock-freedom item stops `incomplete`; with `max_clocks` 2 a run over
/// a subject built under EN-6's default clock bound is refused, naming
/// both bounds, and one built and checked under 2 settles proved.
#[trace("TC-698", "FR-243-AC-1")]
#[test]
fn a_derived_items_caller_limits_reach_en6() {
    let world = rpc(4);
    let subject = ModelSubject {
        simulation: world.request(),
        proof_bounds: Vec::new(),
    };
    let system = world.system();
    let reductions = Reductions::default();
    let provision =
        crate::timed_world::package_provision(&world.package, world.request().limits.emit);
    let deadlock = |written: &WrittenRequest<'_, SubjectIdentity>, max_clocks: NonZeroU64| {
        let mut output_owner = output_owner();
        let timed = TimedSystem::with_max_clocks(&system, "M", max_clocks, &TestRoot::new().exec())
            .expect("a timed subject");
        let run = zone_run(
            &world,
            &provision,
            written,
            &timed,
            &reductions,
            max_clocks,
            1,
            ZoneCheckItem::DeadlockFreedom,
            CertifiedItem::DeadlockFreedom,
            &mut output_owner,
        );
        run.map(|item| settled_owned(analyzed(vec![item], &mut output_owner).remove(0)).1)
    };

    let context = subject_context(&subject);
    let one_state = written(
        &subject,
        &context,
        &DerivedLimits::from_settings([("max_states", 1)]).expect("a member"),
    );
    let stopped = deadlock(&one_state, DEFAULT_MAX_CLOCKS).expect("the run");
    assert!(
        matches!(stopped, TerminalValue::Incomplete(_)),
        "{stopped:?}"
    );

    let two_clocks = written(
        &subject,
        &context,
        &DerivedLimits::from_settings([("max_clocks", 2)]).expect("a member"),
    );
    assert_eq!(
        deadlock(&two_clocks, DEFAULT_MAX_CLOCKS).err(),
        Some(DerivedItemMismatch::ClockBound {
            index: two_clocks.items()[1].index(),
            expected: 2,
            run: DEFAULT_MAX_CLOCKS.get(),
        })
    );
    let two = NonZeroU64::new(2).expect("nonzero");
    let proved = deadlock(&two_clocks, two).expect("the run");
    assert!(matches!(proved, TerminalValue::Proved { .. }), "{proved:?}");
}

const DONE: &str = "terminal Done using v on M when { self.value = 3 };\n";

/// FR-124-AC-2, FSpec FR-368-AC-17 and the producer half of AC-20 (no
/// `max_depth`, provider defaults for unset limits; the reader's refusal
/// of a `max_depth` is not FSL's) end to end: the untimed
/// Counter's request holds the clause, then one deadlock-freedom item and
/// no time-lock-freedom item, routed to both engines; run on EN-1 by
/// `derived_model_item`, it settles on EN-1 under EN-1's default limits,
/// and `limit-reached` at `max_states` when the caller sets
/// `max_states` 1. With `terminal any` there is no derived item, and the
/// clause keeps its index.
#[trace("TC-519", "FR-124-AC-2")]
#[trace("FSpec-TC-302", "FSpec-FR-368-AC-17")]
#[trace("FSpec-TC-431")]
#[test]
fn an_untimed_subjects_deadlock_item_settles_on_en1() {
    let settle = |limits: &DerivedLimits| {
        let case = case(&counter_body(DONE), &[0]);
        let item = case.model_item();
        let written_context = subject_context(&item.request.subject);
        let written = written(&item.request.subject, &written_context, limits);
        assert_eq!(
            kinds(&written),
            [Some(ItemKind::Formula), Some(ItemKind::DeadlockFreedom)]
        );
        let derived = written.items()[1]
            .checked_copy(
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        let obligation = model_obligation(
            written.obligation(derived.index()).expect("its obligation"),
            &item.request.subject,
        );
        assert_eq!(
            derived.occurrence(),
            &root_claim(
                item.request
                    .subject
                    .simulation
                    .source_package()
                    .expect("a source-route subject"),
                "test/counter"
            )
        );
        assert_eq!(
            ids(derived.candidates().expect("its candidates")),
            [en1::BACKEND_ID, en6::BACKEND_ID]
        );
        let mut records = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let root = crate::route::TestRoot::new();
            analyze_items(
                &Engines::fsl().expect("the layer-A manifests register"),
                vec![derived_model_item(&derived, &obligation, item)
                    .expect("the deadlock-freedom run")],
                root.bounds().cancel(),
                &root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        };
        let record = records.remove(0);
        assert_eq!(record.request_index.get(), 1);
        settled_owned(record)
    };
    let (backend, value) = settle(&DerivedLimits::default());
    assert_eq!(backend, en1::BACKEND_ID);
    assert!(matches!(value, TerminalValue::Proved { .. }), "{value:?}");
    let one = DerivedLimits::from_settings([("max_states", 1)]).expect("a member");
    assert!(matches!(
        settle(&one),
        (
            backend,
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
        ) if backend == en1::BACKEND_ID
            && stop.setting == Some(ModelCheckLimit::MaxStates.setting())
            && stop.bound == Some(1)
    ));

    let opted_out = case(&counter_body("terminal Halt using v on M any;\n"), &[0]);
    let item = opted_out.model_item();
    let written_context = subject_context(&item.request.subject);
    let written = written(
        &item.request.subject,
        &written_context,
        &DerivedLimits::default(),
    );
    assert_eq!(kinds(&written), [Some(ItemKind::Formula)]);
    let formula = written.items()[0]
        .checked_copy(
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let obligation = model_obligation(
        written.obligation(formula.index()).expect("its obligation"),
        &item.request.subject,
    );
    assert_eq!(
        derived_model_item(&formula, &obligation, item).err(),
        Some(DerivedItemMismatch::NotDerived {
            index: formula.index()
        })
    );
}

/// SR-1826001 FND-001 for a model subject: the derived deadlock-freedom
/// item is over its written subject, so a run or certificate check over
/// another subject, here the Counter from another initial state, is refused
/// as another item's run.
#[trace("FSpec-TC-302", "FSpec-FR-368-AC-17")]
#[test]
fn a_derived_model_item_refuses_a_run_over_another_subject() {
    let written_case = case(&counter_body(DONE), &[0]);
    let other_case = case(&counter_body(DONE), &[1]);
    let item = written_case.model_item();
    let written_context = subject_context(&item.request.subject);
    let written = written(
        &item.request.subject,
        &written_context,
        &DerivedLimits::default(),
    );
    let derived = &written.items()[1];
    let obligation = model_obligation(
        written.obligation(derived.index()).expect("its obligation"),
        &item.request.subject,
    );
    let obligation = &obligation;
    let mismatch = Some(DerivedItemMismatch::OtherItem {
        index: derived.index(),
        kind: ItemKind::DeadlockFreedom,
    });
    assert_eq!(
        derived_model_item(derived, obligation, other_case.model_item()).err(),
        mismatch
    );
    let mut mixed = written_case.model_item();
    mixed.certificate = Some(other_case.request());
    assert_eq!(
        derived_model_item(derived, obligation, mixed).err(),
        mismatch
    );
    assert!(derived_model_item(derived, obligation, written_case.model_item()).is_ok());
}

/// The terminal node key `package` holds for its one model, with that
/// model's alias; `None` for a model with no declaration.
fn terminal_key(package: &CheckedPackage) -> (String, Option<filament_exact::NodeKey>) {
    let [terminal] = package.checked().terminals() else {
        panic!("one selected model");
    };
    (
        terminal.package().to_owned(),
        terminal
            .occurrence()
            .map(|occurrence| occurrence.node().clone()),
    )
}

/// FR-411-AC-5: the deadlock-freedom item over the Counter has one
/// obligation identity with and without a `terminal` declaration, so
/// FSL settlement joins its verdict on the declaration itself. A run and
/// certificate check over the no-declaration package, for an item written
/// over the `when` package, are refused `stale_dependency`/`content-mismatch`
/// naming the alias and both node keys, and so is the reverse; over the
/// `when` package the item settles. A refutation found over the
/// no-declaration package whose replay recompiles a package with another
/// `when` declaration, under which it reproduces, settles `inconclusive`
/// with the replay's `stale_dependency` refusal, never `refuted`.
#[trace("TC-1142", "FR-411-AC-5")]
#[test]
fn a_deadlock_verdict_is_joined_on_the_terminal_declaration() {
    let when = case(&counter_body(DONE), &[0]);
    let none = case(&counter_body(""), &[0]);
    let at_two = case(
        &counter_body("terminal Done using v on M when { self.value = 2 };\n"),
        &[0],
    );
    let when_subject_item = when.model_item();
    let when_context = subject_context(&when_subject_item.request.subject);
    let written_when = written(
        &when_subject_item.request.subject,
        &when_context,
        &DerivedLimits::default(),
    );
    let none_subject_item = none.model_item();
    let none_context = subject_context(&none_subject_item.request.subject);
    let written_none = written(
        &none_subject_item.request.subject,
        &none_context,
        &DerivedLimits::default(),
    );
    let (when_item, none_item) = (&written_when.items()[1], &written_none.items()[1]);
    let when_obligation = written_when
        .obligation(when_item.index())
        .expect("its obligation");
    let none_obligation = written_none
        .obligation(none_item.index())
        .expect("its obligation");
    assert_eq!(when_obligation, none_obligation, "one obligation identity");
    let when_obligation = model_obligation(when_obligation, &when_subject_item.request.subject);
    let none_obligation = model_obligation(none_obligation, &none_subject_item.request.subject);
    let (when_obligation, none_obligation) = (&when_obligation, &none_obligation);

    let (model, when_key) = terminal_key(
        when.model_item()
            .request
            .subject
            .simulation
            .source_package()
            .expect("a source-route subject"),
    );
    assert!(when_key.is_some(), "the `when` package declares a terminal");
    let (_, at_two_key) = terminal_key(
        at_two
            .model_item()
            .request
            .subject
            .simulation
            .source_package()
            .expect("a source-route subject"),
    );
    assert!(
        at_two_key.is_some(),
        "the other `when` package declares one"
    );
    assert_ne!(at_two_key, when_key, "two `when` predicates, two keys");
    assert_eq!(
        terminal_key(
            none.model_item()
                .request
                .subject
                .simulation
                .source_package()
                .expect("a source-route subject")
        ),
        (model.clone(), None)
    );
    let refused = |requested: &Option<_>, recompiled: &Option<_>| {
        Some(DerivedItemMismatch::TerminalDeclaration {
            index: when_item.index(),
            mismatch: TerminalMismatch {
                model: model.clone(),
                requested: requested.clone(),
                recompiled: recompiled.clone(),
            },
        })
    };
    assert_eq!(
        derived_model_item(when_item, when_obligation, none.model_item()).err(),
        refused(&when_key, &None)
    );
    let mut mixed = when.model_item();
    mixed.certificate = Some(none.request());
    assert_eq!(
        derived_model_item(when_item, when_obligation, mixed).err(),
        refused(&when_key, &None),
        "the certificate's package alone differs"
    );
    let mut run_only = none.model_item();
    run_only.certificate = Some(when.request());
    assert_eq!(
        derived_model_item(when_item, when_obligation, run_only).err(),
        refused(&when_key, &None),
        "the run's package alone differs"
    );
    assert_eq!(
        derived_model_item(when_item, when_obligation, at_two.model_item()).err(),
        refused(&when_key, &at_two_key),
        "another `when` predicate"
    );
    assert_eq!(
        derived_model_item(none_item, none_obligation, when.model_item()).err(),
        refused(&None, &when_key)
    );

    let engines = Engines::fsl().expect("the layer-A manifests register");
    let run = |item| {
        let mut records = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let root = crate::route::TestRoot::new();
            analyze_items(
                &engines,
                vec![item],
                root.bounds().cancel(),
                &root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        };
        settled_owned(records.remove(0)).1
    };
    let value =
        run(derived_model_item(when_item, when_obligation, when.model_item()).expect("the run"));
    assert!(matches!(value, TerminalValue::Proved { .. }), "{value:?}");
    let value =
        run(derived_model_item(none_item, none_obligation, none.model_item()).expect("the run"));
    assert!(matches!(value, TerminalValue::Refuted), "{value:?}");

    let mut stale = none.model_item();
    stale.replay = Some(Ok(at_two.replay_data()));
    let reproduced = crate::model_settle_support::replay(
        &at_two,
        crate::model_settle_support::counterexample(&none),
        &Cancel::new(),
    )
    .expect("replays");
    assert!(
        matches!(
            reproduced.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "the refutation reproduces under the other declaration: {:?}",
        reproduced.settlement()
    );
    assert!(matches!(
        (run(derived_model_item(none_item, none_obligation, stale).expect("the run")))
            .native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency))
    ));
}

/// FR-411-AC-6: the public `model_item` and `zone_item` refuse a derived
/// item's run, so a deadlock-freedom verdict settles only through the
/// derived adapters that join it; and `derived_model_item` refuses a run
/// whose package holds no `model_root` at the request item's anchor, the
/// node of its obligation identity, here the dense `Rpc`'s item handed the
/// Counter's obligation and run.
#[trace("TC-1142", "FR-411-AC-6")]
#[test]
fn a_derived_run_settles_only_through_its_joined_adapter() {
    let mut output_owner = output_owner();
    let counter = case(&counter_body(""), &[0]);
    let index = RequestIndex::new(1);
    assert_eq!(
        fsl_analyze::analyze::model_item(index, counter.model_item()).err(),
        Some(DerivedItemMismatch::DerivedRun { index })
    );
    let timers = crate::zone_dense::latching_timers("");
    let subject = ModelSubject {
        simulation: timers.request(),
        proof_bounds: Vec::new(),
    };
    let written_timers_context = subject_context(&subject);
    let written_timers = written(&subject, &written_timers_context, &DerivedLimits::default());
    let system = timers.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let reductions = Reductions::default();
    let derived = &written_timers.items()[1];
    let native = written_timers
        .obligation(derived.index())
        .expect("its obligation");
    let provision =
        crate::timed_world::package_provision(&timers.package, timers.request().limits.emit);
    let zone = TimedItem {
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        request: ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::DeadlockFreedom,
            obligation: fsl_route::deadlock::ItemObligation {
                subject: native
                    .subject
                    .to_settlement_scope(
                        &mut output_owner,
                        TestRoot::new().bounds(),
                        TestRoot::new().exec().builder(),
                    )
                    .expect("the original owner funds its scope"),
                kind: native.kind.clone(),
                reductions: native.reductions.clone(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &reductions,
        },
        evidence: Some(fsl_analyze::analyze::TimedEvidence {
            certificate: ZoneCertificateRequest {
                identity: system.identity_limits(),
                subject: fsl_replay::checked_subject(&(timers.request()), Vec::new())
                    .expect("the zone subject names its package"),
                package_provision: Ok(Some(&provision)),
                model: "M",
                max_clocks: DEFAULT_MAX_CLOCKS,
                item: CertifiedItem::DeadlockFreedom,
            },
            certificate_limits: CertificateCheckLimits::default(),
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new("test", "refused-before-run"),
            )),
        }),
        value: crate::route::value_limits(),
    };
    assert_eq!(
        fsl_analyze::analyze::zone_item(index, zone).err(),
        Some(DerivedItemMismatch::DerivedRun { index })
    );

    let item = counter.model_item();
    let written_counter_context = subject_context(&item.request.subject);
    let written_counter = written(
        &item.request.subject,
        &written_counter_context,
        &DerivedLimits::default(),
    );
    let obligation = model_obligation(
        written_counter
            .obligation(written_counter.items()[1].index())
            .expect("its obligation"),
        &item.request.subject,
    );
    let rpc_world = rpc(4);
    let rpc_subject = ModelSubject {
        simulation: rpc_world.request(),
        proof_bounds: Vec::new(),
    };
    let rpc_context = subject_context(&rpc_subject);
    let rpc_written = written(&rpc_subject, &rpc_context, &DerivedLimits::default());
    let rpc_derived = &rpc_written.items()[1];
    assert_eq!(rpc_derived.item_kind(), Some(ItemKind::DeadlockFreedom));
    assert_eq!(
        derived_model_item(rpc_derived, &obligation, item).err(),
        Some(DerivedItemMismatch::OtherAnchor {
            index: rpc_derived.index(),
            occurrence: rpc_derived.occurrence().clone(),
        })
    );
}

/// FR-411-AC-6 over EN-6: the latching timers' timed deadlock-freedom item,
/// written over the package with no declaration (which deadlocks), is
/// refused when its symmetry-reduced run, which settles
/// `Proved{Reduced, Uncertified}` with no certificate check, is over a
/// package declaring `terminal Done using v on M when { true };`, though
/// the certificate request matches; and when only the certificate request
/// is over that package. Written over the `when` package, the same reduced
/// run settles `Proved{Reduced}`. The timers' item, run and checked over
/// a package of another model, refuses `OtherAnchor`.
#[trace("TC-1142", "FR-411-AC-6")]
#[test]
fn a_timed_deadlock_verdict_is_joined_on_the_run_and_check_packages() {
    let none = crate::zone_dense::latching_timers("");
    let when = crate::zone_dense::latching_timers("terminal Done using v on M when { true };\n");
    let none_subject = ModelSubject {
        simulation: none.request(),
        proof_bounds: Vec::new(),
    };
    let when_subject = ModelSubject {
        simulation: when.request(),
        proof_bounds: Vec::new(),
    };
    let none_context = subject_context(&none_subject);
    let when_context = subject_context(&when_subject);
    let written_none = written(&none_subject, &none_context, &DerivedLimits::default());
    let written_when = written(&when_subject, &when_context, &DerivedLimits::default());
    let none_system = none.system();
    let when_system = when.system();
    let none_timed = TimedSystem::new(&none_system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let when_timed = TimedSystem::new(&when_system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let swap = crate::zone_dense::swap();
    let plain = Reductions::default();
    let (alias, when_key) = terminal_key(&when.package);
    let refused = Some(DerivedItemMismatch::TerminalDeclaration {
        index: written_none.items()[1].index(),
        mismatch: TerminalMismatch {
            model: alias,
            requested: None,
            recompiled: when_key,
        },
    });
    let mut output_owner = output_owner();
    let none_provision =
        crate::timed_world::package_provision(&none.package, none.request().limits.emit);
    let when_provision =
        crate::timed_world::package_provision(&when.package, when.request().limits.emit);
    let deadlock = |written, check, provision, timed, reductions, owner: &mut OutputAdmission| {
        zone_run(
            check,
            provision,
            written,
            timed,
            reductions,
            DEFAULT_MAX_CLOCKS,
            1,
            ZoneCheckItem::DeadlockFreedom,
            CertifiedItem::DeadlockFreedom,
            owner,
        )
    };
    assert_eq!(
        deadlock(
            &written_none,
            &none,
            &none_provision,
            &when_timed,
            &swap,
            &mut output_owner
        )
        .err(),
        refused,
        "the reduced run's package alone differs"
    );
    assert_eq!(
        deadlock(
            &written_none,
            &when,
            &when_provision,
            &none_timed,
            &plain,
            &mut output_owner
        )
        .err(),
        refused,
        "the certificate's package alone differs"
    );
    let elsewhere = crate::timed_world::world_built_in(
        "test/elsewhere",
        &crate::timed_world::renamed_package(
            &crate::timed_world::document(&[], &[("go", &["phase"])]),
            "test/elsewhere",
        ),
        INFINITE,
        &format!(
            "{DENSE}pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
             post Gone using v on M::Call::go {{ self.phase = 1 }}\n"
        ),
        &["c"],
        &[],
        &serde_json::json!({}),
    );
    let elsewhere_system = elsewhere.system();
    let elsewhere_provision =
        crate::timed_world::package_provision(&elsewhere.package, elsewhere.request().limits.emit);
    let elsewhere_timed = TimedSystem::new(
        &elsewhere_system,
        "M",
        &crate::route::TestRoot::new().exec(),
    )
    .expect("a timed subject");
    assert_eq!(
        deadlock(
            &written_none,
            &elsewhere,
            &elsewhere_provision,
            &elsewhere_timed,
            &plain,
            &mut output_owner
        )
        .err(),
        Some(DerivedItemMismatch::OtherAnchor {
            index: written_none.items()[1].index(),
            occurrence: written_none.items()[1].occurrence().clone(),
        }),
        "a package of another model holds no `model_root` at the timers item's anchor"
    );
    let records = analyzed(
        vec![deadlock(
            &written_when,
            &when,
            &when_provision,
            &when_timed,
            &swap,
            &mut output_owner,
        )
        .expect("the reduced run")],
        &mut output_owner,
    );
    let (backend, value) = settled(&records[0]);
    assert_eq!(backend, en6::BACKEND_ID);
    assert!(
        matches!(
            value,
            TerminalValue::Proved {
                basis: fsl_replay::ProofBasis::Reduced { .. },
                ..
            }
        ),
        "{value:?}"
    );
}

/// FSpec FR-368-AC-22: a subject that reads the one selection `M` of a
/// package selecting `A` and `M` is anchored at `M`'s `model_root`; the
/// same subject reading both selections has no anchor, so its derived
/// items are settled `unsupported`, `unsupported_projection`/
/// `unsupported-requested-capability`, and no request item is written for
/// them.
#[trace("FSpec-TC-431", "FSpec-FR-368-AC-22")]
#[test]
fn a_subject_reading_several_model_selections_has_no_derived_request_item() {
    use crate::timed_refinement::{refinement, req, treq, CONTRACTS};
    use crate::timed_world::{refining, DENSE};
    let clause = "temporal DenseClause using inf over (c: M::Call) clock \"model-steps\" on \
         origin { always holds(not c.late) }\n";
    let world = refining(
        &req(),
        &treq(),
        &format!("{DENSE}{CONTRACTS}{}{clause}", refinement("self.inflight")),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    assert_eq!(world.package.checked().model_selections().len(), 2);
    let one = ModelSubject {
        simulation: world.concrete_request(),
        proof_bounds: Vec::new(),
    };
    let anchored_context = subject_context(&one);
    let anchored = written(&one, &anchored_context, &DerivedLimits::default());
    assert_eq!(
        kinds(&anchored),
        [
            Some(ItemKind::Formula),
            Some(ItemKind::DeadlockFreedom),
            Some(ItemKind::TimeLockFreedom)
        ]
    );
    assert_eq!(
        anchored.items()[1].occurrence(),
        &root_claim(&world.package, PACKAGE)
    );

    let abstract_identity = serde_json::from_slice::<serde_json::Value>(&req()).expect("JSON")
        ["package"]["identity"]
        .as_str()
        .expect("an identity")
        .to_owned();
    let mut both = world.concrete_request();
    let mut abstract_universe: PopulationUniverse = both.universes[0].clone();
    abstract_universe.population.package = abstract_identity;
    both.universes.push(abstract_universe);
    let both = ModelSubject {
        simulation: both,
        proof_bounds: Vec::new(),
    };
    let unanchored_context = subject_context(&both);
    let unanchored = written(&both, &unanchored_context, &DerivedLimits::default());
    assert_eq!(kinds(&unanchored), [Some(ItemKind::Formula)]);
    let settled: Vec<_> = unanchored
        .unanchored()
        .iter()
        .map(|item| (item.kind, item.cause, item.catalog_code()))
        .collect();
    let code = CatalogCode::new("unsupported_projection", "unsupported-requested-capability");
    let several = NoAnchor::SeveralSelections { rows: 2 };
    assert_eq!(
        settled,
        [
            (ItemKind::DeadlockFreedom, several, code),
            (ItemKind::TimeLockFreedom, several, code)
        ]
    );
    assert!(unanchored.unanchored()[0]
        .detail()
        .contains("deadlock-freedom"));
}

/// FSpec FR-361-AC-17 (STD-560) and FR-368-AC-22's "or none" (TC-290 step
/// 10): a subject with no universe reads no `model_selections` row, so it
/// has no anchor. Its deadlock-freedom item is settled `unsupported`,
/// `unsupported_projection`/`unsupported-requested-capability`, with no
/// request item, and the authored clause over it is written as before.
#[trace("FSpec-TC-290", "FSpec-FR-361-AC-17")]
#[trace("FSpec-TC-290", "FSpec-FR-368-AC-22")]
#[test]
fn a_subject_reading_no_model_selection_has_no_derived_request_item() {
    let world = rpc(4);
    let mut simulation = world.request();
    simulation.universes.clear();
    let subject = ModelSubject {
        simulation,
        proof_bounds: Vec::new(),
    };
    let written_context = subject_context(&subject);
    let written = written(&subject, &written_context, &DerivedLimits::default());
    assert_eq!(kinds(&written), [Some(ItemKind::Formula)]);
    let [unanchored] = written.unanchored() else {
        panic!("one unanchored item: {:?}", written.unanchored());
    };
    assert_eq!(unanchored.kind, ItemKind::DeadlockFreedom);
    assert_eq!(unanchored.cause, NoAnchor::NoSelection);
    assert_eq!(
        unanchored.catalog_code(),
        CatalogCode::new("unsupported_projection", "unsupported-requested-capability")
    );
    assert!(unanchored.detail().contains("reads no model selection"));
}

/// FSpec FR-368-AC-25 over a timed model: in the dense `Rpc` unit, which
/// selects no protocol profile, the protocol `P` over `M::Call` is a protocol
/// subject whose checked clause has no node. A request with an item over the
/// model subject and one over `P` gives the model subject its
/// deadlock-freedom and time-lock-freedom items, and `P` only its
/// deadlock-freedom item, settled `unsupported` with no anchor
/// (FR-368-AC-24): `P` has no time-lock-freedom item, written or settled.
#[trace("FSpec-TC-431", "FSpec-FR-368-AC-25")]
#[test]
fn a_protocol_subject_over_a_timed_model_gains_no_time_lock_freedom_item() {
    let world = rpc_claim_without_protocol_profile(
        4,
        INFINITE,
        "temporal NoLateReply using inf over (c: M::Call) clock \"model-steps\" on origin \
         { always holds(not c.late) }\n\
         protocol P using pp over (c: M::Call) on origin {\n\
         role w on M::Call;\n\
         run sequence Main { }\n\
         finish Done as (d: Boolean) { true };\n\
         }\n",
    );
    let graph = world.package.checker_record();
    let protocol = graph.checked().protocol("P").expect("P");
    assert_eq!(protocol.node(), None);
    let clause = node_occurrence(&graph.checked().temporal_clauses()[0]);
    let record = Requirements::new(Capability::TemporalSatisfaction, ClaimExtent::Bounded);
    let selections: BTreeSet<&str> = [PACKAGE].into_iter().collect();
    let mut request = ModelRequest::new();
    request.authored(
        &ModelTemporalItem {
            occurrence: &clause,
            subject: &"Rpc",
            package: graph,
        },
        &record,
        &selections,
    );
    request.protocol(
        &ProtocolTemporalItem {
            occurrence: &clause,
            subject: &"P",
            protocol,
            facts: crate::claims::protocol_facts(graph, protocol),
            models: &[],
            non_atomic_access: false,
        },
        &record,
    );
    let written = request
        .derived(
            &registry(),
            None,
            &DerivedLimits::default(),
            (
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            ),
        )
        .expect("bounded request derivation");
    let items: Vec<_> = written
        .items()
        .iter()
        .map(|item| {
            let obligation = written.obligation(item.index()).expect("its obligation");
            (*obligation.subject, item.item_kind())
        })
        .collect();
    assert_eq!(
        items,
        [
            ("Rpc", Some(ItemKind::Formula)),
            ("P", Some(ItemKind::Formula)),
            ("Rpc", Some(ItemKind::DeadlockFreedom)),
            ("Rpc", Some(ItemKind::TimeLockFreedom)),
        ]
    );
    let unanchored: Vec<_> = written
        .unanchored()
        .iter()
        .map(|item| (*item.subject, item.kind, item.cause))
        .collect();
    assert_eq!(
        unanchored,
        [("P", ItemKind::DeadlockFreedom, NoAnchor::NoProtocolProfile)]
    );
}
