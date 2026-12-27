// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-128 for an authored clause's counterexample: a lasso or a finite
//! prefix that EN-1 found over the `Counter` subject (`crate::counter`)
//! replays through `replay_model_trace`, which recompiles the unit, resolves
//! the clause by its `clause_node` and `occurrence_key`, re-executes the
//! steps, closes the loop, checks it against the fairness set and evaluates
//! the formula over it (ADR-018 CX-3, SM-8).
//!
//! Not covered: FR-128-AC-1's `ConfigVersion` and `Branch` subjects and
//! FR-128-AC-4's `upd(a)` lasso, which need subjects this crate's fixtures
//! do not have; and the `interval` and `trace: "observed"` refusals of AC-3,
//! since the payload carries neither member yet.

use crate::counter::CounterStarts as _;
use crate::shared_world::ModelDocuments;
use std::borrow::Borrow;

use crate::lasso_support::bounded_fixture;
use filament_exact::{Cancel, NodeKey};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use crate::route::TestRoot;
use fsl_eval::model_subject::ModelLetters;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSystem};
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::diagnostic::Code;
use fsl_replay::{
    settle_model_check, DisagreementCause, InconclusiveCause, ModelCheckItem, ModelCheckLimits,
    ModelCheckOutcome, ModelTraceObservation, ModelTraceRefusal, ModelTraceReplayResult,
    ModelTraceSubject, ModelTraceValue, ReplayLimits, ReplayRefusal, ResultLabel,
    TemporalCounterexample, TerminalValue, UndefinedEvaluation, UndefinedLocus,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;

use crate::counter::{
    document, document_with_ranged_parameter, package_from_text, subject, unit_text, universe,
    Letters, CONTRACT,
};
use crate::liveness_support::{counter, fixture_in_mode, is_zero, Fixture};
use crate::model_settle_support::{envelope_at, request};

mod false_claim;

const FORMULA: &str = "always eventually holds(c.value = 3)";

fn is_three(value: i64) -> Option<bool> {
    Some(value == 3)
}

fn below_two(value: i64) -> Option<bool> {
    Some(value < 2)
}

fn copy_origin(
    origin: &filament_exact::Origin,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> filament_exact::Origin {
    let role = filament_exact::Role::construct(origin.role().as_str().to_owned(), bounds, storage)
        .expect("fixture claim role copies within bounds");
    filament_exact::Origin::construct(role, origin.ordinal(), bounds, storage)
        .expect("fixture claim origin copies within bounds")
}

/// The identities of the fixture's one clause, as an envelope carries them.
pub(crate) fn clause_identity(fixture: &Fixture) -> (NodeKey, OccurrenceKey) {
    let node = &fixture.package.checked().temporal_clauses()[0];
    let context = FixtureContext::new();
    let id = fsl_foundation::node_wire::node_key_from_view(
        node.identity().view(),
        context.bounds(),
        context.storage(),
    )
        .expect("fixture clause identity copies within bounds");
    let occurrence = OccurrenceKey::new(
        fsl_foundation::node_wire::node_key_from_view(
            node.identity().view(),
            context.bounds(),
            context.storage(),
        )
            .expect("fixture occurrence identity copies within bounds"),
        copy_origin(node.claim(), context.bounds(), context.storage()),
    );
    (id, occurrence)
}

pub(crate) fn subject_of(fixture: &Fixture) -> ModelTraceSubject {
    ModelTraceSubject {
        timed: None,
        initial: fixture.initial.clone(),
        universes: universe(&fixture.keys),
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        stutter_closure: false,
    }
}

/// Replay `payload` with the fixture's checked clause as the reading authority.
pub(crate) fn replay_with<P>(
    fixture: &Fixture,
    payload: P,
) -> Result<ModelTraceReplayResult, ReplayRefusal>
where
    P: fsl_replay::FamilyPayload + Borrow<TemporalCounterexample>,
{
    let (node, occurrence) = clause_identity(fixture);
    crate::model_intake_support::replay_model_trace_with_temporal_selections(
        request(
            &fixture.package,
            &fixture.temporal_clock_selections,
            &fixture.documents.document,
            fixture.documents.snapshot_bytes(),
            &fixture.unit,
        ),
        &subject_of(fixture),
        &envelope_at(payload, node, occurrence),
        None,
        &fixture.temporal_clock_selections,
        ReplayLimits::default(),
        &filament_exact::Cancel::new(),
    )
}

fn package_handoff(fixture: &Fixture) -> (fsl_replay::ReplayRequestWire, Vec<u8>, Vec<u8>) {
    let emission = fsl_package::emit(
        &fixture.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the package emits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &fixture.documents.packages,
        fsl_package::V2ReadLimits::fixture(),
    )
    .expect("the strict reader admits the bytes");
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        fixture_bounds(),
        fixture_storage(),
    )
        .expect("identity rows")
        .to_bytes(&admitted, fixture_bounds(), fixture_storage())
        .expect("identities.json");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        fixture_bounds(),
        fixture_storage(),
    )
        .expect("equality rows")
        .to_bytes(&admitted, fixture_bounds(), fixture_storage())
        .expect("equality.json");
    let mut wire = request(
        &fixture.package,
        &fixture.temporal_clock_selections,
        &fixture.documents.document,
        fixture.documents.snapshot_bytes(),
        &fixture.unit,
    );
    wire.byte_provision.clear();
    (wire, identities, equality)
}

#[trace("FR-255-AC-66", "FR-255-AC-58")]
#[test]
fn native_join_limits_bound_model_trace_replay_from_package() {
    let fixture = counter(document_with_ranged_parameter(), "", FORMULA);
    let payload = found(&fixture, is_three);
    let (wire, identities, equality) = package_handoff(&fixture);
    let supply = fsl_replay::HandoffSupply {
        dependencies: &[],
        identities: &identities,
        equality: Some(&equality),
        definition_catalog: &Default::default(),
    };
    let (node, occurrence) = clause_identity(&fixture);
    let envelope = envelope_at(&payload, node, occurrence);
    crate::model_intake_support::assert_native_join_limits(&wire, supply, |request, ctx| {
        // Keep subsequent clause-reference lookups funded separately, as
        // for a package run retaining its original reference ledger.
        let references_bounds = fsl_replay_base::test_support::fixture_bounds();
        let (_, references_storage) = fsl_package::V2ReadLimits::fixture().execution_resources(references_bounds.cancel());
        let result = crate::model_intake_support::replay_model_trace_from_package_with_context(
            request,
            supply,
            &subject_of(&fixture),
            &envelope,
            Some((
                std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(references_bounds, &references_storage)),
                Default::default(),
            )),
            ReplayLimits::default(),
            ctx,
        )?;
        assert_eq!(reproduced(Ok(result)), Some(0));
        Ok(())
    });
}

fn replay_package_with<P>(
    fixture: &Fixture,
    payload: P,
) -> Result<ModelTraceReplayResult, ReplayRefusal>
where
    P: fsl_replay::FamilyPayload + Borrow<TemporalCounterexample>,
{
    let cancel = filament_exact::Cancel::new();
    let (wire, identities, equality) = package_handoff(fixture);
    let (node, occurrence) = clause_identity(fixture);
    crate::model_intake_support::replay_model_trace_from_package(
        wire,
        fsl_replay::HandoffSupply {
            dependencies: &[],
            identities: &identities,
            equality: Some(&equality),
            definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        },
        &subject_of(fixture),
        &envelope_at(payload, node, occurrence),
        None,
        ReplayLimits::default(),
        &cancel,
    )
}

/// The counterexample EN-1 finds for the fixture's clause.
pub(crate) fn found(fixture: &Fixture, atom: fn(i64) -> Option<bool>) -> TemporalCounterexample {
    match fixture.decide(atom).expect("checked") {
        ModelCheckOutcome::Violated { counterexample, .. } => *counterexample,
        other => panic!("expected a violation, got {other:?}"),
    }
}

/// An engine witness whose atoms are read from the actual checked clause.
pub(crate) fn found_from_checked(fixture: &Fixture) -> TemporalCounterexample {
    let model = || {
        subject(
            &fixture.package,
            &fixture.documents,
            fixture.initial.clone(),
            &fixture.keys,
        )
    };
    let system = ModelSystem::new(model().simulation, &mut crate::route::TestRoot::new().exec()).expect("the subject admits");
    let node = &fixture.package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("the checked clause has letters");
    let outcome = check_model(
        ModelCheckRequest {
            native_prepare_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &fixture.temporal_clock_selections,
            subject: model(),
            item: ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the engine reads the checked clause");
    match outcome {
        ModelCheckOutcome::Violated { counterexample, .. } => *counterexample,
        other => panic!("expected a real clause violation, got {other:?}"),
    }
}

fn reproduced(result: Result<ModelTraceReplayResult, ReplayRefusal>) -> Option<u64> {
    match result.expect("replays").into_observations().0 {
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position,
        } => trace_position,
        other => panic!("expected a reproduction, got {other:?}"),
    }
}

/// The strong-fairness hints of the replay of `payload` (FR-133).
pub(crate) fn hints_of(
    fixture: &Fixture,
    payload: &TemporalCounterexample,
) -> Vec<fsl_replay::StrongFairnessHint> {
    replay_with(fixture, payload)
        .expect("replays")
        .into_observations()
        .1
}

pub(crate) fn refusal(
    result: Result<ModelTraceReplayResult, ReplayRefusal>,
) -> (ModelTraceRefusal, Code, &'static str) {
    match result {
        Err(ReplayRefusal::ModelTrace(refusal)) => {
            let code = refusal.code();
            let cause = refusal.cause();
            (*refusal, code, cause)
        }
        other => panic!("expected a model-trace refusal, got {other:?}"),
    }
}

/// Verifies part of FR-128-AC-1: the lasso whose loop is the terminal
/// stutter step at value 3 (FR-126-AC-3's last sentence) reproduces with
/// `trace_position` 0, and so does the lasso a weak `inc` constraint forces
/// through `inc` and back by `setTo(0)`. Replaying one envelope twice gives
/// equal results (FR-128-AC-4's last sentence).
#[trace("TC-523")]
#[test]
fn a_lasso_reproduces_with_its_formula_false_on_the_unrolled_trace() {
    let stutter = counter(document(false), "", "always eventually holds(c.value = 0)");
    let payload = found(&stutter, is_zero);
    assert_eq!(reproduced(replay_with(&stutter, &payload)), Some(0));
    let first = replay_with(&stutter, &payload).expect("replays");
    let second = replay_with(&stutter, payload).expect("replays");
    let (
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(first_value),
            trace_position: first_position,
        },
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(second_value),
            trace_position: second_position,
        },
    ) = (first.settlement(), second.settlement())
    else {
        panic!("both replay requests must reproduce the same false formula");
    };
    assert_eq!(
        (first_value, first_position),
        (second_value, second_position)
    );
    assert_eq!(first.hints(), second.hints());
    assert_eq!(first.terminals(), second.terminals());

    let fair = counter(
        document_with_ranged_parameter(),
        "fair weak M::Counter::inc;",
        FORMULA,
    );
    let payload = found(&fair, is_three);
    assert_eq!(payload.fairness.len(), 1);
    assert_eq!(reproduced(replay_with(&fair, payload)), Some(0));
}

/// FR-125-AC-18: the compiled on-each guard drives the infinite-trace run,
/// and its finite counterexample prefix reproduces through production letters.
#[trace("TC-520", "FR-125-AC-18")]
#[test]
fn a_guarded_on_each_prefix_replays_through_production_letters() {
    use fsl_semantics::model::footprint::FootprintObject;

    let document = document(false);
    let clause = "temporal Reaches using t0 over (c: M::Counter) clock \"model-steps\" \
                  on each (q: M::Counter) when (c.value >= 3) \
                  { always holds(c.value <= 1) }\n";
    let body = format!("{CONTRACT}{clause}");
    let unit = unit_text(&body).into_bytes();
    let package = std::sync::Arc::new(package_from_text(
        &document,
        std::str::from_utf8(&unit).expect("UTF-8 source"),
    ));
    let clauses = crate::counter::ClauseView::from_package(&package);
    let mut documents = ModelDocuments::new(document.clone());
    let initial = vec![documents.start("s0", &[("c", 0)])];
    let temporal_clock_selections = crate::fill::tcb_01_event_position_selection(&package);
    let claims = crate::liveness_support::claims_of(&package);
    let fixture = Fixture {
        package,
        temporal_clock_selections,
        clauses,
        claims,
        documents,
        initial,
        keys: vec!["c"],
        unit,
    };

    let model_subject = subject(
        &fixture.package,
        &fixture.documents,
        fixture.initial.clone(),
        &fixture.keys,
    );
    let system = ModelSystem::new(model_subject.simulation, &mut crate::route::TestRoot::new().exec()).expect("the subject admits");
    let node = &fixture.package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &crate::route::TestRoot::new().exec())
        .expect("the production letters build");
    assert!(letters
        .activation_reads(&crate::route::TestRoot::new().exec())
        .expect("the guard footprint is derived")
        .iter()
        .any(|read| matches!(
            read,
            fsl_semantics::model::footprint::SymbolicLocation::Field {
                object: FootprintObject::Receiver,
                ..
            }
        )));
    let outcome = check_model(
        ModelCheckRequest {
            native_prepare_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &fixture.temporal_clock_selections,
            subject: subject(
                &fixture.package,
                &fixture.documents,
                fixture.initial.clone(),
                &fixture.keys,
            ),
            item: ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the liveness run completes");
    let payload = match outcome {
        ModelCheckOutcome::Violated { counterexample, .. } => *counterexample,
        other => panic!("the activation guard refutes the clause: {other:?}"),
    };
    assert_eq!(payload.prefix.len(), 3);
    let (node_id, occurrence) = clause_identity(&fixture);
    let wire = request(
        &fixture.package,
        &fixture.temporal_clock_selections,
        &fixture.documents.document,
        fixture.documents.snapshot_bytes(),
        &fixture.unit,
    );
    let envelope = envelope_at(payload, node_id, occurrence);
    let result = crate::model_intake_support::replay_model_trace_with_temporal_selections(
        wire,
        &subject_of(&fixture),
        &envelope,
        None,
        &fixture.temporal_clock_selections,
        ReplayLimits::default(),
        &filament_exact::Cancel::new(),
    )
    .expect("the lasso replays");
    assert!(matches!(
        result.settlement(),
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: Some(3),
        }
    ));
}

/// Verifies part of FR-128-AC-1: a finite prefix of a safety clause
/// (`always holds(c.value < 2)`, violated by `0 -inc-> 1 -inc-> 2`)
/// reproduces with `trace_position` 2, the prefix's last position.
#[trace("TC-523")]
#[test]
fn a_bad_prefix_reproduces_at_its_last_position() {
    let safety = counter(document(false), "", "always holds(c.value < 2)");
    let payload = found(&safety, below_two);
    assert_eq!(payload.lasso, None);
    assert_eq!(payload.prefix.len(), 2);
    assert_eq!(reproduced(replay_with(&safety, payload)), Some(2));
}

/// Verifies part of FR-128-AC-4: a lasso on which the claim is true when
/// the replay reads the checked clause settles
/// `inconclusive`, `ReplayParity` by `Verdicts`, not a reproduction.
#[trace("TC-523", "FR-1051-AC-16")]
#[test]
fn a_lasso_on_which_the_claim_holds_disagrees() {
    let fixture = counter(
        document_with_ranged_parameter(),
        "",
        "always eventually holds(c.value >= 0)",
    );
    // Deliberately wrong producer readings find a lasso for a true clause.
    // The envelope still names that clause and its steps genuinely execute.
    let payload = found(&fixture, |_| Some(false));
    let ModelTraceObservation::Inconclusive(cause) = replay_with(&fixture, payload)
        .expect("replays")
        .into_observations()
        .0
    else {
        panic!("a true claim disagrees with the refutation");
    };
    assert!(
        matches!(cause, DisagreementCause::Verdicts { .. }),
        "{cause:?}"
    );
}

/// FR-329-AC-3: the empty lasso loop and a model-step lasso whose last loop
/// post-state differs from its entry both refuse `invalid_runtime_input`/
/// `invalid-value`. This runs the `Lasso::Model` case through FR-120's
/// `ModelSystem` and production replay; a terminal stutter at a nonterminal
/// state is also refused.
///
#[trace("TC-523", "TC-839", "FR-329-AC-3", "FR-499-AC-3")]
#[test]
fn a_lasso_that_does_not_close_or_does_not_stutter_at_a_terminal_state_refuses() {
    let fixture = counter(document_with_ranged_parameter(), "", FORMULA);
    let payload = found(&fixture, is_three);
    assert_eq!(payload.prefix.len(), 1, "the free loop is `setTo(0)` alone");

    let mut open = payload.fixture_copy();
    open.prefix.pop();
    let (cause, code, tag) = refusal(replay_with(&fixture, open));
    assert_eq!(cause, ModelTraceRefusal::LoopOpen { entry: 0, steps: 0 });
    assert_eq!((code, tag), (Code::InvalidRuntimeInput, "invalid-value"));

    // A loop of model steps that ends where it did not begin.
    let stutter_fixture = counter(document(false), "", "always eventually holds(c.value = 0)");
    let mut ends = found(&stutter_fixture, is_zero);
    ends.lasso = Some(fsl_replay::Lasso {
        entry: 0,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    let (cause, code, tag) = refusal(replay_with(&stutter_fixture, ends));
    assert_eq!(cause, ModelTraceRefusal::LoopOpen { entry: 0, steps: 3 });
    assert_eq!((code, tag), (Code::InvalidRuntimeInput, "invalid-value"));

    let mut stutter = payload.fixture_copy();
    stutter.prefix.clear();
    stutter.lasso = Some(fsl_replay::Lasso {
        entry: 0,
        terminal_stutter: true,
        terminal_stutter_delay: None,
    });
    let (cause, code, _) = refusal(replay_with(&fixture, stutter));
    assert_eq!(cause, ModelTraceRefusal::StutterNotTerminal { position: 0 });
    assert_eq!(code, Code::InvalidRuntimeInput);
}

/// Verifies part of FR-128-AC-3: the lasso EN-1 finds with no constraint
/// (loop `setTo(0)` alone), in an envelope for the clause with the weak
/// `inc` constraint, carrying that clause's identities and fairness set, is
/// unfair, and refuses `UnfairLasso` naming that constraint, whose code is
/// `invalid_runtime_input`/`invalid-value`. The same payload with its
/// fairness set left empty names another set than the clause's and refuses
/// `stale_dependency`/`content-mismatch`.
#[trace("TC-523")]
#[test]
fn an_unfair_lasso_refuses_naming_the_constraint() {
    let free = counter(document_with_ranged_parameter(), "", FORMULA);
    let fair = counter(
        document_with_ranged_parameter(),
        "fair weak M::Counter::inc;",
        FORMULA,
    );
    let mut payload = found(&free, is_three);
    assert!(payload.fairness.is_empty());

    let (cause, code, tag) = refusal(replay_with(&fair, &payload));
    assert!(
        matches!(&cause, ModelTraceRefusal::FairnessSet { payload, recompiled }
            if payload.is_empty() && recompiled.len() == 1),
        "{cause:?}"
    );
    assert_eq!((code, tag), (Code::StaleDependency, "content-mismatch"));

    let clause = fair.clauses[0].fairness().to_vec();
    payload.fairness.clone_from(&clause);
    let refused = replay_with(&fair, payload);
    let Err(error @ ReplayRefusal::UnfairLasso { .. }) = refused else {
        panic!("expected an unfair lasso, got {refused:?}");
    };
    let ReplayRefusal::UnfairLasso { constraint } = &error else {
        unreachable!("matched above");
    };
    assert_eq!(constraint, &clause[0]);
    assert_eq!(error.code(), Code::InvalidRuntimeInput);
    assert_eq!(error.cause(), Some("invalid-value"));
}

/// Both routes accept the hand-false lasso under its declared empty fairness
/// set and reject that same payload under a declared weak constraint.
#[trace("TC-523", "FR-1051-AC-20", "FR-1051-AC-21")]
#[test]
fn fairness_admission_is_shared_by_source_and_package_replay() {
    let free = counter(document_with_ranged_parameter(), "", FORMULA);
    let fair = counter(
        document_with_ranged_parameter(),
        "fair weak M::Counter::inc;",
        FORMULA,
    );
    let payload = found(&free, is_three);
    assert!(payload.fairness.is_empty());
    for result in [
        replay_with(&free, &payload),
        replay_package_with(&free, &payload),
    ] {
        assert_eq!(reproduced(result), Some(0));
    }
    for result in [
        replay_with(&fair, &payload),
        replay_package_with(&fair, &payload),
    ] {
        let (cause, code, tag) = refusal(result);
        assert!(matches!(
            cause,
            ModelTraceRefusal::FairnessSet { payload, recompiled }
                if payload.is_empty() && recompiled.len() == 1
        ));
        assert_eq!((code, tag), (Code::StaleDependency, "content-mismatch"));
    }
}

/// Verifies part of FR-128-AC-4: a `clause_node` that names no clause of the
/// recompiled package refuses `stale_dependency`/`content-mismatch`, and so
/// does the clause's own node under another occurrence.
#[trace("TC-523")]
#[test]
fn a_counterexample_names_its_clause_by_node_and_occurrence() {
    let fixture = counter(document_with_ranged_parameter(), "", FORMULA);
    let payload = found(&fixture, is_three);
    let (node, occurrence) = clause_identity(&fixture);
    let context = FixtureContext::new();
    let replay_at = |node, occurrence| {
        crate::model_intake_support::replay_model_trace_with_temporal_selections(
            request(
                &fixture.package,
                &fixture.temporal_clock_selections,
                &fixture.documents.document,
                fixture.documents.snapshot_bytes(),
                &fixture.unit,
            ),
            &subject_of(&fixture),
            &envelope_at(&payload, node, occurrence),
            None,
            &fixture.temporal_clock_selections,
            ReplayLimits::default(),
            &filament_exact::Cancel::new(),
        )
    };
    let original_node = fsl_foundation::node_wire::node_key_from_view(
        node.view(),
        context.bounds(),
        context.storage(),
    )
        .expect("fixture clause identity copies within bounds");
    let original_occurrence = OccurrenceKey::new(
        fsl_foundation::node_wire::node_key_from_view(
            occurrence.node().view(),
            context.bounds(),
            context.storage(),
        )
            .expect("fixture occurrence identity copies within bounds"),
        copy_origin(occurrence.origin(), context.bounds(), context.storage()),
    );
    assert!(replay_at(original_node, original_occurrence).is_ok());

    let other = crate::fixture_ids::node_key([7]);
    let other_key = OccurrenceKey::new(
        fsl_foundation::node_wire::node_key_from_view(
            other.view(),
            context.bounds(),
            context.storage(),
        )
            .expect("fixture foreign identity copies within bounds"),
        copy_origin(occurrence.origin(), context.bounds(), context.storage()),
    );
    let replay_other = fsl_foundation::node_wire::node_key_from_view(
        other.view(),
        context.bounds(),
        context.storage(),
    )
        .expect("fixture foreign identity copies within bounds");
    let expected_other = fsl_foundation::node_wire::node_key_from_view(
        other.view(),
        context.bounds(),
        context.storage(),
    )
        .expect("fixture foreign identity copies within bounds");
    let (cause, code, tag) = refusal(replay_at(replay_other, other_key));
    assert_eq!(
        cause,
        ModelTraceRefusal::UnknownTemporalClause {
            clause_node: expected_other,
        }
    );
    assert_eq!((code, tag), (Code::StaleDependency, "content-mismatch"));

    let moved = OccurrenceKey::new(
        fsl_foundation::node_wire::node_key_from_view(
            node.view(),
            context.bounds(),
            context.storage(),
        )
            .expect("fixture clause identity copies within bounds"),
        fsl_replay_base::test_support::fixture_origin("claim", 9),
    );
    let (cause, ..) = refusal(replay_at(node, moved));
    assert!(
        matches!(cause, ModelTraceRefusal::ItemIdentity { .. }),
        "{cause:?}"
    );
}

/// FR-127 V-4 for a TP-4 outcome: the lasso EN-1 returns settles `refuted`
/// only through `replay_model_trace` (ADR-018 SM-7), as it settled `failed`
/// while a formula counterexample could not be replayed.
#[trace("TC-523", "FSpec-FR-331-AC-87")]
#[test]
fn a_liveness_violation_settles_refuted_through_replay() {
    let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);

    let fixture = counter(document_with_ranged_parameter(), "", FORMULA);
    let outcome = fixture.decide(is_three).expect("checked");
    let (original_witness, original_stats) = match &outcome {
        ModelCheckOutcome::Violated {
            counterexample,
            stats,
        } => (std::ptr::from_ref(counterexample.as_ref()), *stats),
        other => panic!("the worked liveness clause has its real engine counterexample: {other:?}"),
    };
    let (node, occurrence) = clause_identity(&fixture);
    let letters = Letters { atom: is_three };
    let root = TestRoot::new();
    let settled = fsl_replay::settle_model_check_with_source(
        outcome,
        fsl_replay::ModelSettlementRequest {
            limits: &ModelCheckLimits::default(),
            certificate: &fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
                |subject| fsl_analyze::analyze::checked_model_subject(
                    subject, &TestRoot::new().exec(),
                ).expect("the proof bounds fit"),
                &subject(
                    &fixture.package,
                    &fixture.documents,
                    fixture.initial.clone(),
                    &fixture.keys,
                ),
                &fixture.temporal_clock_selections,
                &ModelCheckItem::Clause {
                    clause: &fixture.clauses[0],
                    letters: &letters,
                },
                Some(&fsl_replay::node_occurrence(
                    &fixture.package.checked().temporal_clauses()[0],
                )),
                fsl_replay::SmtEncodingLimits::default(),
            )
            .expect("the certificate request names the subject's package and clause"),
            clocks: fsl_replay::SettlementClockSelection::Configured(
                fixture.temporal_clock_selections.clone(),
            ),
            reading: None,
            replay: Ok(crate::model_settle_support::source_trace_data(
                &fixture.package,
                &fixture.unit,
                node.clone(),
                occurrence.clone(),
                &fixture.temporal_clock_selections,
            )),
        },
        &mut output_owner,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    let record = settled.record();
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(record.label(), ResultLabel::Refuted);
    assert!(record.counterexample().is_some());
    assert_eq!(
        std::ptr::from_ref(
            record
                .counterexample()
                .expect("the record owns the reproduced witness")
        ),
        original_witness,
    );
    assert!(settled.original_view().is_some());
    let outcome = settled
        .into_source()
        .expect("the original violated source is restored by move");
    let ModelCheckOutcome::Violated {
        counterexample,
        stats,
    } = &outcome
    else {
        panic!("source restoration must preserve the original violated outcome");
    };
    assert_eq!(
        std::ptr::from_ref(counterexample.as_ref()),
        original_witness
    );
    assert_eq!(*stats, original_stats);
    let mut outcome = outcome;
    let ModelCheckOutcome::Violated { counterexample, .. } = &mut outcome else {
        panic!("the restored source retains its native counterexample");
    };
    counterexample.prefix.pop();
    let stale = settle_model_check(
        outcome,
        fsl_replay::ModelSettlementRequest {
            limits: &ModelCheckLimits::default(),
            certificate: &fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
                |subject| fsl_analyze::analyze::checked_model_subject(
                    subject, &TestRoot::new().exec(),
                ).expect("the proof bounds fit"),
                &subject(
                    &fixture.package,
                    &fixture.documents,
                    fixture.initial.clone(),
                    &fixture.keys,
                ),
                &fixture.temporal_clock_selections,
                &ModelCheckItem::Clause {
                    clause: &fixture.clauses[0],
                    letters: &letters,
                },
                Some(&fsl_replay::node_occurrence(
                    &fixture.package.checked().temporal_clauses()[0],
                )),
                fsl_replay::SmtEncodingLimits::default(),
            )
            .expect("the certificate request names the subject's package and clause"),
            clocks: fsl_replay::SettlementClockSelection::Configured(
                fixture.temporal_clock_selections.clone(),
            ),
            reading: None,
            replay: Ok(crate::model_settle_support::source_trace_data(
                &fixture.package,
                &fixture.unit,
                node.clone(),
                occurrence.clone(),
                &fixture.temporal_clock_selections,
            )),
        },
        &mut output_owner,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(
        matches!(
            stale.value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(
                Code::InvalidRuntimeInput
            ))
        ),
        "{:?}",
        stale.value()
    );
}

/// A bad prefix refutes a safety clause whatever its fairness set says of
/// the continuation: `fair weak inc; always holds(c.value < 2)` is refuted by
/// `0 -inc-> 1 -inc-> 2`, which reproduces at position 2.
#[trace("TC-523")]
#[test]
fn a_bad_prefix_of_a_fair_safety_clause_reproduces() {
    let safety = counter(
        document(false),
        "fair weak M::Counter::inc;",
        "always holds(c.value < 2)",
    );
    let payload = found(&safety, below_two);
    assert_eq!(payload.lasso, None);
    assert_eq!(payload.fairness.len(), 1);
    assert_eq!(reproduced(replay_with(&safety, payload)), Some(2));
}

/// FR-128-AC-5: an authored clause's undefined-evaluation counterexample
/// replays to `reproduced-with-evaluated-witness` with the undefined value,
/// at the position and locus it names with its cause; with `where` moved, a
/// prefix truncated before it, another locus or another cause, it settles
/// `inconclusive` by a disagreement.
#[trace("TC-539", "FR-128-AC-5")]
#[test]
fn an_authored_clauses_undefined_evaluation_replays() {
    let fixture = fixture_in_mode(
        document(false),
        &format!("{CONTRACT}function remainder using v(x: Integer): Integer pure {{ 6 mod x }}\n"),
        "",
        "always holds(remainder(2 - c.value) >= 0)",
        &[("c", 0)],
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let payload = found_from_checked(&fixture);
    let fsl_replay::CounterexampleKind::UndefinedEvaluation(claimed) = payload
        .kind
        .copy_within(fixture_bounds(), fixture_storage())
        .expect("fixture kind copies within limits")
    else {
        panic!("expected an undefined evaluation: {payload:?}");
    };
    assert_eq!(claimed.site.position, 2);
    let result = replay_with(&fixture, &payload).expect("replays");
    let ModelTraceObservation::Reproduced {
        value: ModelTraceValue::Undefined(actual),
        trace_position,
    } = result.into_observations().0
    else {
        panic!("replay must reproduce the original undefined evaluation");
    };
    assert_eq!(actual, claimed);
    assert_eq!(trace_position, payload.trace_position());

    let parity = |payload: TemporalCounterexample| match replay_with(&fixture, payload)
        .expect("replays")
        .into_observations()
        .0
    {
        ModelTraceObservation::Inconclusive(cause) => {
            assert!(
                matches!(cause, DisagreementCause::Verdicts { .. }),
                "{cause:?}"
            );
        }
        other => panic!("expected an inconclusive disagreement, got {other:?}"),
    };
    let moved = |edit: &dyn Fn(&mut UndefinedEvaluation)| {
        let mut payload = payload.fixture_copy();
        let fsl_replay::CounterexampleKind::UndefinedEvaluation(evaluation) = &mut payload.kind
        else {
            panic!("an undefined evaluation");
        };
        edit(evaluation);
        payload
    };
    parity(moved(&|evaluation| evaluation.site.position = 1));
    parity(moved(&|evaluation| {
        evaluation.site.locus = UndefinedLocus::Activation
    }));
    parity(moved(&|evaluation| {
        evaluation.cause = UndefinedCause::Kernel(filament_exact::Undefined::IeeeNotFinite)
    }));
    let mut truncated = payload.fixture_copy();
    truncated.prefix.truncate(1);
    parity(truncated);
}

/// FR-128-AC-6's authored half, and the order of one position's reads: over
/// the `Counter` subject with `pre CanInc { 6 mod (2 - self.value) >= 0 }`
/// from value 2, the empty-prefix counterexample of the authored clause
/// `always holds(...)` located at the `CanInc` guard replays to
/// `reproduced-with-evaluated-witness` at position 0 when the letter is
/// defined, and located at the clause's atom settles `inconclusive`,
/// `ReplayParity`. Where the atom is also undefined at position 0, the
/// letter is read first: the payload at the atom reproduces, and the payload
/// at the guard is a disagreement. Not asserted whole: the AC's deadlock-freedom
/// halves are TC-539's other tests, and FR-128-AC-7 and AC-8 have no authored
/// fixture here.
#[trace("TC-539", "FR-128-AC-6")]
#[test]
fn an_authored_clauses_letter_is_read_before_its_contract_conjunctions() {
    let guarded = "function undefined_remainder using v(x: Integer): Integer pure { 6 mod x }\n\
        pre CanInc using v on M::Counter::inc { undefined_remainder(2 - self.value) >= 0 }\n";
    let fixture = fixture_in_mode(
        document(false),
        guarded,
        "",
        "always holds(c.value >= 0)",
        &[("c", 2)],
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let at_guard = found_from_checked(&fixture);
    let fsl_replay::CounterexampleKind::UndefinedEvaluation(guard) = at_guard
        .kind
        .copy_within(fixture_bounds(), fixture_storage())
        .expect("fixture kind copies within limits")
    else {
        panic!("expected an undefined guard: {at_guard:?}");
    };
    assert_eq!(guard.site.position, 0);
    assert!(matches!(guard.site.locus, UndefinedLocus::Contract(_)));
    let partial = fixture_in_mode(
        document(false),
        guarded,
        "",
        "always holds(undefined_remainder(2 - c.value) >= 0)",
        &[("c", 2)],
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let at_atom = found_from_checked(&partial);
    let fsl_replay::CounterexampleKind::UndefinedEvaluation(atom) = at_atom
        .kind
        .copy_within(fixture_bounds(), fixture_storage())
        .expect("fixture kind copies within limits")
    else {
        panic!("expected an undefined atom: {at_atom:?}");
    };
    assert_eq!(atom.site.position, 0);
    assert!(matches!(atom.site.locus, UndefinedLocus::Atom(_)));

    let settle = |fixture: &Fixture, payload: &TemporalCounterexample| {
        replay_with(fixture, payload)
            .expect("replays")
            .into_observations()
            .0
    };
    let reproduces =
        |fixture: &Fixture, payload: &TemporalCounterexample, evaluation: &UndefinedEvaluation| {
            let ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Undefined(actual),
                trace_position,
            } = settle(fixture, payload)
            else {
                panic!("replay must reproduce the original undefined evaluation");
            };
            assert_eq!(&actual, evaluation);
            assert_eq!(trace_position, Some(0));
        };
    let disagrees = |fixture: &Fixture, payload: &TemporalCounterexample| {
        assert!(matches!(
            settle(fixture, payload),
            ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts { .. })
        ));
    };
    let with = |payload: &TemporalCounterexample, evaluation: &UndefinedEvaluation| {
        let mut payload = payload.fixture_copy();
        payload.kind = fsl_replay::CounterexampleKind::UndefinedEvaluation(
            evaluation
                .copy_within(fixture_bounds(), fixture_storage())
                .expect("fixture evaluation copies within limits"),
        );
        payload
    };
    // A defined letter: the guard is the position's undefined evaluation.
    reproduces(&fixture, &at_guard, &guard);
    disagrees(&fixture, &with(&at_guard, &atom));
    // An undefined letter is read first: the guard is never reached.
    reproduces(&partial, &at_atom, &atom);
    disagrees(&partial, &with(&at_atom, &guard));
}

/// Under a bounded profile a finite prefix reads as a closed trace, so a
/// prefix that neither ends at a terminal state nor covers the horizon from
/// the activation it refutes shows nothing (ADR-018 CX-1). `always[0,2]
/// holds(c.value >= 0)` holds over `Counter`, yet an empty prefix at the
/// non-terminal initial state reads false past its end: it refuses, and
/// `always[0,2] holds(c.value < 2)`'s own two-step prefix, which covers the
/// horizon, reproduces while its one-step truncation refuses.
#[trace("TC-523")]
#[test]
fn a_bounded_prefix_that_is_cut_short_refuses_and_a_covering_one_reproduces() {
    let holds = bounded_fixture("always[0,2] holds(c.value >= 0)");
    assert!(matches!(
        holds.decide(|value| Some(value >= 0)).expect("checked"),
        ModelCheckOutcome::Holds { .. }
    ));
    let binding = found(
        &counter(document(false), "", "always holds(c.value < 2)"),
        below_two,
    )
    .over_binding;
    let empty = TemporalCounterexample {
        initial_state: 0,
        prefix: Vec::new(),
        over_binding: binding,
        fairness: Vec::new(),
        kind: fsl_replay::CounterexampleKind::Formula,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let (cause, code, tag) = refusal(replay_with(&holds, empty));
    assert!(
        matches!(
            cause,
            ModelTraceRefusal::PrefixShort {
                horizon: 2,
                positions: 1
            }
        ),
        "{cause:?}"
    );
    assert_eq!((code, tag), (Code::InvalidRuntimeInput, "invalid-value"));

    let violated = bounded_fixture("always[0,2] holds(c.value < 2)");
    let payload = found(&violated, below_two);
    assert_eq!(payload.prefix.len(), 2);
    assert_eq!(reproduced(replay_with(&violated, &payload)), Some(2));
    let mut cut = payload;
    cut.prefix.pop();
    let (cause, ..) = refusal(replay_with(&violated, cut));
    assert!(
        matches!(cause, ModelTraceRefusal::PrefixShort { .. }),
        "{cause:?}"
    );

    // EN-1 stops at the first position where the formula is already decided
    // false, often before its horizon: such a prefix is a refutation for
    // every continuation and reproduces. `always[0,1] eventually[0,2]
    // holds(c.value = 3)` (horizon 3) is decided by `0 -inc-> 1 -inc-> 2`,
    // and `holds(c.value = 1) until[0,3] holds(c.value = 2)` by the empty
    // prefix.
    let is_three: fn(i64) -> Option<bool> = |value| Some(value == 3);
    let one_or_two: fn(i64) -> Option<bool> = |value| Some(value == 1 || value == 2);
    for (formula, atom, steps) in [
        (
            "always[0,1] eventually[0,2] holds(c.value = 3)",
            is_three,
            2,
        ),
        (
            "holds(c.value = 1) until[0,3] holds(c.value = 2)",
            one_or_two,
            0,
        ),
    ] {
        let decided = bounded_fixture(formula);
        let payload = found(&decided, atom);
        assert_eq!(payload.prefix.len(), steps, "{formula}");
        assert_eq!(payload.lasso, None);
        assert!(
            reproduced(replay_with(&decided, payload)).is_some(),
            "{formula}"
        );
    }
}

/// A safety clause violated on the terminal stutter step: `always
/// (holds(c.value = 3) implies eventually[1,1] not holds(c.value = 3))` is
/// false at the stutter position after value 3, whose state is value 3 again.
/// The counterexample lists the model steps `0 -inc-> 1 -inc-> 2 -inc-> 3`
/// and sets the terminal stutter marker on its loop at position 3, so its
/// length is 4 and it replays to a reproduction.
#[trace("TC-521", "FR-126-AC-17")]
#[test]
fn a_violation_on_the_stutter_step_carries_the_stutter_marker() {
    let fixture = counter(
        document(false),
        "",
        "always (holds(c.value = 3) implies eventually[1,1] not holds(c.value = 3))",
    );
    let payload = found(&fixture, is_three);
    assert_eq!(payload.prefix.len(), 3);
    assert_eq!(
        payload.lasso,
        Some(fsl_replay::Lasso {
            entry: 3,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        })
    );
    assert_eq!(payload.len(), 4);
    assert_eq!(reproduced(replay_with(&fixture, payload)), Some(0));
}

/// FR-337-AC-13: a counterexample of a clause with a capture replays through
/// the production letters, which fix the capture at the origin on the
/// replayed trace, to `reproduced-with-evaluated-witness`.
#[trace("TC-1267", "FR-337-AC-13")]
#[test]
fn a_clause_with_a_capture_replays_through_the_production_letters() {
    use fsl_eval::simulation::model::ModelSystem;

    let fixture = counter(
        document(false),
        "",
        "capture n: Int[0, 3] = c.value; always holds(c.value < 2)",
    );
    let system = ModelSystem::new(
        subject(
            &fixture.package,
            &fixture.documents,
            fixture.initial.clone(),
            &fixture.keys,
        )
        .simulation,
        &mut TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &fixture.package.checked().temporal_clauses()[0];
    let letters = system.clause_letters(node, &crate::route::TestRoot::new().exec()).expect("the clause has letters");
    let outcome = fsl_analyze::model_check::check_model(
        fsl_analyze::model_check::ModelCheckRequest {
            native_prepare_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &fixture.temporal_clock_selections,
            subject: subject(
                &fixture.package,
                &fixture.documents,
                fixture.initial.clone(),
                &fixture.keys,
            ),
            item: ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("checked");
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    let (clause_node, occurrence) = clause_identity(&fixture);
    let result = crate::model_intake_support::replay_model_trace_with_temporal_selections(
        request(
            &fixture.package,
            &fixture.temporal_clock_selections,
            &fixture.documents.document,
            fixture.documents.snapshot_bytes(),
            &fixture.unit,
        ),
        &subject_of(&fixture),
        &envelope_at(counterexample.as_ref(), clause_node, occurrence),
        None,
        &fixture.temporal_clock_selections,
        ReplayLimits::default(),
        &filament_exact::Cancel::new(),
    )
    .expect("replays");
    assert!(
        matches!(
            result.settlement(),
            ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Truth(false),
                trace_position: Some(2),
            }
        ),
        "{:?}",
        result.settlement()
    );
}

/// Part of FR-236-AC-4 (TC-691): a counterexample over the untimed
/// `Counter` subject carries `delay: None` on every step and
/// `final_delay: None`, reproduces as FR-126's does, and measures no bytes
/// for the absent delays. The same payload with a delay on a step, or with a
/// final delay, refuses rather than replaying with the delay unchecked. Not
/// covered: byte equality with FR-126's counterexample, which has no byte
/// encoding to compare.
#[trace("TC-691")]
#[test]
fn an_untimed_counterexample_carries_no_delay() {
    let safety = counter(document(false), "", "always holds(c.value < 2)");
    let payload = found(&safety, below_two);
    assert_eq!(payload.prefix.len(), 2);
    assert!(payload.prefix.iter().all(|step| step.delay.is_none()));
    assert_eq!(payload.final_delay, None);
    assert_eq!(reproduced(replay_with(&safety, &payload)), Some(2));

    let zero = fixture_rational(0, 1);
    let mut delayed = payload.fixture_copy();
    delayed.prefix[1].delay = Some(zero.fixture_copy());
    {
        use fsl_replay::FamilyPayload;
        let delay = std::mem::size_of::<Option<filament_exact::Rational>>();
        assert_eq!(
            delayed.measured_bytes(),
            payload.measured_bytes() + delay,
            "only a present delay is measured"
        );
    }
    let (cause, code, tag) = refusal(replay_with(&safety, delayed));
    assert_eq!(cause, ModelTraceRefusal::UntimedDelay { step: Some(1) });
    assert_eq!((code, tag), (Code::InvalidRuntimeInput, "invalid-value"));
    let mut final_delay = payload;
    final_delay.final_delay = Some(zero);
    let (cause, ..) = refusal(replay_with(&safety, final_delay));
    assert_eq!(cause, ModelTraceRefusal::UntimedDelay { step: None });
}
