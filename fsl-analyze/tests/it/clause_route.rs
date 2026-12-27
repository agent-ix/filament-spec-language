// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-281-AC-2 and AC-11 through the real byte-driven entries (QSL-1819 PR B):
//! an authored-clause item carries the clause's occurrence and budgets, and
//! its operation owns the complete source provision, so
//! `analyze` / `provider::run` build the EN-1 item over their own package and
//! binding. Packages, units and snapshots are bytes; no closure, letters or
//! verdict is supplied.

use filament_checked::model::capability::Capability;
use filament_exact::Cancel;
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::{CatalogCode, Category};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{
    analyze, AnalyzeLimits, AnalyzeRequest, ClaimItem, ClauseExplorationLimits, Counterexample,
    DeadlineSupply, Engines, ItemCounterexample, ItemForm, ItemOptions, NegotiatedItem,
    SubjectBinding, TemporalItem,
};
use fsl_analyze::provider;
use fsl_eval::simulation::ExplorationLimits;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, ProofBound};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::{
    DeclineCode, IncompleteCause, ModelCheckLimit, ProofRefusalCause, TerminalRecord,
    TerminalValue, UnavailabilityCause,
};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_integer_value, fixture_origin, fixture_storage, FixtureCheckedCopy,
};
use fsl_route::{request::ExtentClassification, routing::RouteDisposition, Candidate};
use ix_trace_rs::trace;
use serde_json::json;

use crate::counter::CONTRACT;
use crate::model_world::{self, Clause, Domain, World, INFINITE};

fn world(domain: Domain) -> World {
    World::new(
        domain,
        CONTRACT,
        INFINITE,
        &[Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(c.value <= 1)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    )
}

fn work(world: &World, backend: &str, run: ClauseExplorationLimits) -> NegotiatedItem {
    let node = &world.package.checked().temporal_clauses()[0];
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let identity = fsl_foundation::node_wire::node_key_from_view(
        node.identity().view(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("fixture clause identity copies within bounds");
    let role = filament_exact::Role::construct(
        node.claim().role().as_str().to_owned(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("fixture claim role copies within bounds");
    let origin = filament_exact::Origin::construct(
        role,
        node.claim().ordinal(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("fixture claim origin copies within bounds");
    let candidate = Candidate::new(BackendId::new(backend));
    NegotiatedItem {
        item: ClaimItem {
            request_index: RequestIndex::new(0),
            claim: OccurrenceKey::new(identity, origin),
            kind: Capability::TemporalSatisfaction,
            extent: ExtentClassification::Bounded,
            backend: Some(BackendId::new(backend)),
            candidates: vec![candidate.clone()],
            options: ItemOptions {
                required: true,
                ..ItemOptions::default()
            },
            form: Some(ItemForm::Temporal(TemporalItem {
                limits: fsl_replay::ModelCheckLimits {
                    limits: run.limits,
                    ..fsl_replay::ModelCheckLimits::default()
                },
                max_depth: run.max_depth,
                max_candidates: run.max_candidates,
                ..TemporalItem::default()
            })),
        },
        disposition: RouteDisposition::Supported(candidate),
        diagnostic: None,
    }
}

fn through_analyze(world: &World, item: NegotiatedItem) -> TerminalRecord {
    through_analyze_with_counterexamples(world, item).0
}

fn through_analyze_with_counterexamples(
    world: &World,
    item: NegotiatedItem,
) -> (TerminalRecord, Vec<ItemCounterexample>) {
    let binding: SubjectBinding<'_> = world.binding(&["c"]);
    let outcome = analyze(
        &world.package,
        &AnalyzeRequest {
            binding,
            provision: world.extra.provision.clone(),
            items: vec![item],
            certification: Default::default(),
            invocation: None,
        },
        &Engines::fsl().expect("the layer-A manifests register"),
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("the binding is admitted")
    .into_value();
    assert_eq!(outcome.records.len(), 1);
    let record = outcome.records.into_iter().next().expect("one record");
    (record, outcome.counterexamples)
}

fn through_run(world: &World, item: NegotiatedItem) -> TerminalRecord {
    through_run_with_counterexamples(world, item).0
}

fn through_run_with_counterexamples(
    world: &World,
    item: NegotiatedItem,
) -> (TerminalRecord, Vec<ItemCounterexample>) {
    let results = provider::run(
        &world.package,
        &world.binding(&["c"]),
        &world.extra.provision,
        &[item],
        &Engines::fsl().expect("the layer-A manifests register"),
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
        Default::default(),
    );
    let mut records = results.records;
    assert_eq!(records.len(), 1);
    (records.remove(0), results.counterexamples)
}

/// FR-281-AC-2 through `analyze` and `provider::run`: the invariant a
/// transition breaks settles `refuted` on EN-1. FR-281-AC-2 is split: the
/// record settles `Refuted` here, through the real entries, while the
/// assertion that replaying the counterexample reproduces it lives in
/// `clause_item.rs` (the item settles `refuted` only after the production
/// replay reproduced it); the one `ItemCounterexample` is asserted here.
#[trace("TC-762", "FR-281-AC-2")]
#[test]
fn analyze_routes_an_authored_clause_to_en1_and_settles_refuted_with_replay() {
    let world = world(model_world::counter());
    for (record, counterexamples) in [
        through_analyze_with_counterexamples(
            &world,
            work(&world, "en-1", ClauseExplorationLimits::default()),
        ),
        through_run_with_counterexamples(
            &world,
            work(&world, "en-1", ClauseExplorationLimits::default()),
        ),
    ] {
        assert!(matches!(
            record.value().native_value(),
            TerminalValue::Refuted
        ));
        assert_eq!(record.value().category(), Category::Violation);
        assert_eq!(record.backend().map(BackendId::as_str), Some("en-1"));
        // FR-281: exactly one ItemCounterexample per refuted record, the
        // reproduced EN-1 formula counterexample.
        let [found] = counterexamples.as_slice() else {
            panic!("one counterexample: {counterexamples:?}");
        };
        assert_eq!(found.request_index, record.request_index());
        assert_eq!(found.backend.as_str(), "en-1");
        assert!(
            matches!(
                &found.counterexample,
                Counterexample::Temporal { counterexample: temporal, .. }
                    if matches!(temporal.kind, fsl_replay::CounterexampleKind::Formula)
            ),
            "{found:?}"
        );
    }
}

/// Supplementary EN-1 case (not AC-6, which is the EN-5 item's): the same
/// clause under `max_states` 1 settles `incomplete` naming the state budget.
#[test]
fn analyze_settles_an_authored_clause_under_one_state_incomplete() {
    let world = world(model_world::counter());
    let run = ClauseExplorationLimits {
        limits: ExplorationLimits {
            max_states: 1,
            ..ExplorationLimits::default()
        },
        ..ClauseExplorationLimits::default()
    };
    let record = through_analyze(&world, work(&world, "en-1", run));
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
                && stop.bound == Some(1)
    ));
}

/// FR-281-AC-11 / TC-1393 step 1 (the EN-1 `RequiresBound` item): over a
/// model whose operation modifies an unbounded `Integer`, the EN-1 clause
/// item on `Engines::fsl()` settles `unsupported` with
/// `unsupported_projection`/`unbounded-extent`. The record-level payload
/// (`temporal-satisfaction`, EN-1's `BackendId`, `bounded`) is covered by the
/// unit test `engine_refusals_settle_by_the_refusal_table` in
/// `src/analyze.rs`, because `terminal_records` drops it.
#[trace("TC-1393", "FR-281-AC-11")]
#[test]
fn an_unbounded_extent_clause_settles_unsupported_through_the_provider_entry() {
    let world = world(Domain {
        document: crate::counter::document(true),
        ..model_world::counter()
    });
    for record in [
        through_run(
            &world,
            work(&world, "en-1", ClauseExplorationLimits::default()),
        ),
        through_analyze(
            &world,
            work(&world, "en-1", ClauseExplorationLimits::default()),
        ),
    ] {
        assert!(matches!(
            record.value().native_value(),
            TerminalValue::Unsupported(UnavailabilityCause::Disposition)
        ));
        assert_eq!(
            record.diagnostic(),
            Some(CatalogCode::new(
                "unsupported_projection",
                "unbounded-extent"
            ))
        );
    }
}

/// FR-281-AC-22 (TC-763 step 10): EN-1 uses an integer-range proof bound for
/// the unbounded field root without changing the item's unbounded extent; the
/// same item without that bound is declined before any state is explored.
#[trace("TC-763", "FR-281-AC-22")]
#[test]
fn an_unbounded_integer_field_uses_its_proof_bound_only_when_supplied() {
    use fsl_eval::simulation::model::ModelSystem;

    let mut domain = model_world::counter();
    let mut document: serde_json::Value =
        serde_json::from_slice(&domain.document).expect("the model package is JSON");
    let object = document["types"]
        .as_array_mut()
        .expect("the package has types")
        .iter_mut()
        .find(|item| item["identity"] == "ix://test/counter/Counter")
        .expect("the Counter declaration is present");
    object["fields"][0]["typeRef"] = json!("ix://filament/native/Integer");
    domain.document = document.to_string().into_bytes();
    let world = World::new(
        domain,
        CONTRACT,
        INFINITE,
        &[Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(c.value <= 3)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );

    let subject = world.subject(&["c"]);
    let system = ModelSystem::new(
        subject.simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the model subject admits");
    let (node, path, _) = system
        .rooted_domains(&crate::route::TestRoot::new().exec())
        .expect("the root domains classify")
        .into_iter()
        .find(|(_, _, value_type)| matches!(value_type, filament_exact::ValueType::Integer))
        .expect("the modified field is an unbounded integer root");
    let proof_bound = ProofBound::new(
        DomainKey::Node { node, path },
        Some(DomainKind::Integer),
        FiniteBound::integer_range(
            fixture_integer_value(i128::from(0_i64)),
            fixture_integer_value(i128::from(3_i64)),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the proof range is nonempty"),
    )
    .expect("integer fields take integer-range proof bounds");

    let configured = |bounded: bool| {
        let mut item = work(&world, "en-1", ClauseExplorationLimits::default());
        item.item.extent = fsl_route::request::ExtentClassification::Unbounded {
            finite_bound_available: true,
        };
        if bounded {
            let Some(ItemForm::Temporal(temporal)) = item.item.form.as_mut() else {
                panic!("the clause has a temporal item form");
            };
            temporal.proof_bounds.push(proof_bound.fixture_copy());
        }
        item
    };

    let mut direct_subject = world.subject(&["c"]);
    direct_subject.proof_bounds = vec![proof_bound.fixture_copy()];
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let direct_system = ModelSystem::new(direct_subject.simulation.clone(), &mut exec)
        .expect("the bounded model subject admits")
        .with_proof_bounds(&direct_subject.proof_bounds, exec.bounds(), exec.builder())
        .expect("bounded proof-bound substitution");
    let direct_clause = &world.package.checked().temporal_clauses()[0];
    let direct_letters = direct_system
        .clause_letters(direct_clause, &exec)
        .expect("the bounded subject reads the clause");
    let direct = fsl_analyze::model_check::check_model(
        fsl_analyze::model_check::ModelCheckRequest {
            native_prepare_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject: direct_subject,
            workers: 1,
            temporal_clock_selections: &[],
            item: fsl_replay::ModelCheckItem::Clause {
                clause: direct_clause.clause(),
                letters: &direct_letters,
            },
            max_depth: None,
            limits: fsl_replay::ModelCheckLimits::default(),
            reductions: Default::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut exec,
    );
    assert!(
        matches!(direct, Ok(fsl_replay::ModelCheckOutcome::Holds { .. })),
        "the bounded EN-1 model check should hold: {direct:?}"
    );
    let proved = through_analyze(&world, configured(true));
    assert!(
        matches!(proved.value().native_value(), TerminalValue::Proved { .. }),
        "the bounded analyze EN-1 search must settle a verdict: {:?}, diagnostic: {:?}",
        proved.value(),
        proved.diagnostic()
    );
    assert_eq!(proved.backend().map(BackendId::as_str), Some("en-1"));
    let provider_result = through_run(&world, configured(true));
    assert!(
        matches!(
            provider_result.value().native_value(),
            TerminalValue::Proved { .. }
        ),
        "the bounded provider EN-1 search must settle a verdict: {:?}",
        provider_result.value()
    );

    let unsupported = through_analyze(&world, configured(false));
    assert!(matches!(
        unsupported.value().native_value(),
        TerminalValue::Unsupported(UnavailabilityCause::Disposition)
    ));
    assert_eq!(
        unsupported.diagnostic(),
        Some(CatalogCode::new(
            "unsupported_projection",
            "unbounded-extent"
        ))
    );
    let unbounded_subject = world.subject(&["c"]);
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let unbounded_system = ModelSystem::new(unbounded_subject.simulation.clone(), &mut exec)
        .expect("the unbounded model subject admits");
    let unbounded_letters = unbounded_system
        .clause_letters(direct_clause, &exec)
        .expect("the unbounded subject reads the clause");
    let refusal = fsl_analyze::model_check::check_model(
        fsl_analyze::model_check::ModelCheckRequest {
            native_prepare_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject: unbounded_subject,
            workers: 1,
            temporal_clock_selections: &[],
            item: fsl_replay::ModelCheckItem::Clause {
                clause: direct_clause.clause(),
                letters: &unbounded_letters,
            },
            max_depth: None,
            limits: fsl_replay::ModelCheckLimits::default(),
            reductions: Default::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut exec,
    );
    assert!(
        matches!(
            refusal,
            Err(fsl_analyze::model_check::ModelCheckRefusal::RequiresBound(
                _
            ))
        ),
        "the unbounded EN-1 subject must be refused before search: {refusal:?}"
    );

    let unsupported_provider = through_run(&world, configured(false));
    assert!(matches!(
        unsupported_provider.value().native_value(),
        TerminalValue::Unsupported(UnavailabilityCause::Disposition)
    ));
    assert_eq!(
        unsupported_provider.diagnostic(),
        Some(CatalogCode::new(
            "unsupported_projection",
            "unbounded-extent"
        ))
    );
}

/// A clause negotiated to EN-4 is not run: EN-4 does not advertise its
/// temporal kind/mode, so the ordered consistency check refuses it before
/// engine work. A clause the package does not hold settles
/// `invalid-request` without an engine run.
#[test]
fn a_clause_routed_off_en1_or_absent_from_the_package_is_not_run() {
    let world = world(model_world::counter());
    let off = through_analyze(
        &world,
        work(&world, "en-4", ClauseExplorationLimits::default()),
    );
    assert!(
        matches!(
            off.value().native_value(),
            TerminalValue::Declined {
                cause: ProofRefusalCause::InvalidInput,
                code: DeclineCode::Fsl(Code::InvalidRequest)
            }
        ),
        "{off:?}"
    );
    assert_eq!(
        off.diagnostic(),
        Some(CatalogCode::new(
            "invalid_capability",
            "inconsistent-candidates"
        ))
    );
    assert!(off.backend().is_none());

    let mut absent = work(&world, "en-1", ClauseExplorationLimits::default());
    absent.item.claim = OccurrenceKey::new(
        world.package.checked().temporal_clauses()[0]
            .identity()
            .clone(),
        fixture_origin("claim", 99),
    );
    let record = through_analyze(&world, absent);
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Declined {
            cause: ProofRefusalCause::InvalidInput,
            code: DeclineCode::Fsl(Code::InvalidRequest),
        }
    ));
    assert_eq!(
        record.diagnostic(),
        Some(CatalogCode::new("invalid_capability", "inapplicable-kind"))
    );
}

/// EN-6 advertises bounded temporal satisfaction, so its supported route
/// passes the manifest-pair check. It still cannot run the EN-1 authored
/// clause adapter: analyze's form/backend gate refuses the item, which settles
/// `unsupported` by a disposition. The record names EN-6, the engine
/// negotiation chose and that refused (FR-621 "The record's `backend` member",
/// FR-281 "Engine refusals").
#[test]
fn a_non_en1_backend_advertising_the_temporal_pair_never_runs_the_clause_adapter() {
    let world = World::new(
        model_world::counter(),
        CONTRACT,
        model_world::BOUNDED,
        &[Clause {
            activation: "on each (q: M::Counter)",
            formula: "always[0,1] holds(c.value <= 1)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let record = through_analyze(
        &world,
        work(&world, "en-6", ClauseExplorationLimits::default()),
    );
    assert!(
        matches!(
            record.value().native_value(),
            TerminalValue::Unsupported(UnavailabilityCause::Disposition)
        ),
        "{record:?}"
    );
    assert_eq!(
        record.diagnostic(),
        Some(CatalogCode::new(
            "unsupported_projection",
            "unsupported-requested-capability"
        ))
    );
    assert_eq!(record.backend().map(BackendId::as_str), Some("en-6"));
}
