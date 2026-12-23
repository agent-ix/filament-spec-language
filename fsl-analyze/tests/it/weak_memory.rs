// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-219, FR-220, FR-221, FR-225, FR-227 and FR-229 (TC-664, TC-665,
//! TC-666, TC-670, TC-672, TC-674): request memory selection, EN-1's
//! access classification and pre-check, and `ProtocolSystem<Tso>` over
//! ADR-025 §10's store buffering (`crate::litmus`).
//!
//! State counts follow ADR-025 §10's convention: states inside the
//! `parallel` (some branch thread live) and joined states (the root at
//! `finish`). The protocol system also has the state before the fork and
//! the states after `finish`, which §10's table does not count.

use crate::weak_memory_support::{
    branch, classes, counts, load, load_ordered, local, name, named, nested_unit, select, steps,
    store, Case, NoBothZero,
};
use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;

use fsl_analyze::model_check::{check_protocol, ProtocolCheckRequest, SubjectContext};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{ModelFinding, ModelSimState};
use ix_trace_rs::trace;

use crate::route::TestRoot;
use filament_checked::model::protocol::AccessClass;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::Cancel;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::protocol::{
    visible, CarriedComponent, ClaimReads, InstanceAccess, MemoryModel, MemorySelection,
    MemorySelectionRefusal, PositionAnchor, ProtocolLocation, ProtocolRefusal, ProtocolState,
    ProtocolSystem, ProtocolTransition, Ra, ReachRefusal, Sc, StepKind, ThreadPath, Tso, WaitCause,
};
use fsl_eval::simulation::{
    independent, ExpansionLimit, Location, SubjectSystem, TransitionSystem,
};
use fsl_eval::temporal::AtomReading;
use fsl_replay::{
    IncompleteCause, InconclusiveCause, MemoryBound, MemoryBoundMember, MemoryCause,
    ModelCheckItem, ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome, ModelTraceObservation,
    ModelTraceRefusal, ModelTraceReplayResult, ReplayLimits, ReplayRefusal, ResultLabel,
    StatedMemoryBound, SubjectIdentity, TemporalCounterexample, TerminalValue, UndecidedCause,
};
use fsl_replay_base::test_support::prelude::{FixtureCheckedCopy, FixtureNumberExt};
use fsl_route::deadlock::{ItemObligation, ProtocolTemporalItem};
use fsl_route::model_request::ModelRequest;
use serde_json::{json, Value as Json};

use crate::fill::{reachable, Explored, Reached};
use crate::litmus::{
    attempt, contracts, document, field, protocol, protocol_with, sb_run, sb_unit, unit_text_with,
    NO_BOTH_ZERO,
};
use crate::model_settle_support::{envelope_at, request};

mod replay_boundary_cases;

/// The checked protocol `name` of `graph` with the facts the checker keeps
/// beside it.
fn protocol_of<'g>(
    graph: &'g fsl_semantics::check::SourceCheckedGraph,
    name: &str,
) -> (
    &'g filament_checked::model::protocol::CheckedProtocol,
    &'g fsl_semantics::source::ProtocolFacts,
) {
    graph
        .checked()
        .protocols()
        .iter()
        .zip(graph.protocol_facts())
        .find(|(protocol, _)| protocol.name() == name)
        .unwrap_or_else(|| panic!("the graph has a protocol named {name}"))
}

/// FR-219-AC-2 (TC-664 step 2): over `SB` with source default `sc`, no
/// `memory` member resolves `SB::Both` to `sc` and a `tso` entry resolves it,
/// and its nested `parallel`, to `tso`. An entry naming the nested
/// `parallel`, or a control that is not a `parallel` (the attempt `Sx`),
/// refuses `invalid_runtime_input`/`invalid-value` naming the entry; two
/// entries naming `SB::Both` refuse naming both.
#[trace("TC-664", "FR-219-AC-2")]
#[test]
fn the_request_selects_the_model_of_an_outermost_parallel() {
    let case = Case::new(&nested_unit(""));
    let (protocol, _protocol_facts) = protocol_of(case.checked.checker_record(), "SB");
    let models = |selection: &[MemorySelection]| {
        let resolved = case.subject(selection).memory;
        let governing = resolved.governing(protocol).expect("governs");
        let mut by_name: Vec<(String, MemoryModelName)> = protocol
            .controls()
            .controls()
            .iter()
            .filter_map(|control| {
                governing
                    .get(&control.node())
                    .map(|model| (control.name().to_owned(), *model))
            })
            .collect();
        by_name.sort();
        (resolved.model_of("SB::Both"), by_name)
    };
    let both = |model| vec![("Both".to_owned(), model), ("Inner".to_owned(), model)];
    assert_eq!(
        models(&[]),
        (Some(MemoryModelName::Sc), both(MemoryModelName::Sc))
    );
    assert_eq!(
        models(&[select("SB::Both", MemoryModelName::Tso)]),
        (Some(MemoryModelName::Tso), both(MemoryModelName::Tso))
    );

    let refused = |selection: &[MemorySelection]| {
        fsl_eval::simulation::protocol::ResolvedMemory::resolve(protocol, selection)
            .expect_err("the selection refuses")
    };
    let nested = refused(&[select("SB::Both::left::L::Inner", MemoryModelName::Tso)]);
    assert_eq!(
        nested,
        MemorySelectionRefusal::Nested {
            entry: 0,
            parallel: "SB::Both::left::L::Inner".to_owned()
        }
    );
    let attempt = refused(&[select("SB::Both::left::L::Sx", MemoryModelName::Tso)]);
    assert_eq!(
        attempt,
        MemorySelectionRefusal::NotAParallel {
            entry: 0,
            parallel: "SB::Both::left::L::Sx".to_owned()
        }
    );
    for second in [MemoryModelName::Ra, MemoryModelName::Tso] {
        assert_eq!(
            refused(&[
                select("SB::Both", MemoryModelName::Tso),
                select("SB::Both", second)
            ]),
            MemorySelectionRefusal::Duplicate {
                first: 0,
                second: 1,
                parallel: "SB::Both".to_owned()
            }
        );
    }
    for refusal in [nested, attempt] {
        assert_eq!(
            (refusal.code().as_str(), refusal.cause()),
            ("invalid_runtime_input", "invalid-value")
        );
    }
}

fn sb_protocol_obligation(
    case: &Case,
    selection: &[MemorySelection],
) -> ItemObligation<SubjectIdentity> {
    let [clause] = case.checked().checked().temporal_clauses() else {
        panic!("SB has one temporal claim");
    };
    let subject = case.subject(selection);
    let context = SubjectContext::new(&subject.model, &TestRoot::new().exec())
        .expect("the subject has an identity");
    let occurrence = fsl_replay::node_occurrence(clause);
    let models: Vec<_> = subject
        .memory
        .parallels()
        .iter()
        .map(|resolved| (resolved.parallel.clone(), resolved.model))
        .collect();
    let obligation = ProtocolTemporalItem {
        occurrence: &occurrence,
        subject: context.identity(),
        protocol: protocol_of(case.checked().checker_record(), "SB").0,
        facts: protocol_of(case.checked().checker_record(), "SB").1,
        models: &models,
        non_atomic_access: !case.accesses(selection).non_atomic().is_empty(),
    }
    .obligation();
    crate::derived_request_support::model_obligation(&obligation, &subject.model)
}

/// TC-664 step 3: the full protocol obligations retain each effective
/// memory model; the same SB claim holds under SC and is violated under
/// TSO and RA. Source TSO and selected TSO identify the same obligation.
#[trace("TC-664", "FR-219-AC-3")]
#[test]
fn the_resolved_model_is_the_identity_and_not_the_source_clause() {
    let sc = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = Case::new(&sb_unit(&sb_run("memory tso", "release", "acquire")));
    let selected_tso = [select("SB::Both", MemoryModelName::Tso)];
    let selected_ra = [select("SB::Both", MemoryModelName::Ra)];
    let sc_identity = sb_protocol_obligation(&sc, &[]);
    let tso_identity = sb_protocol_obligation(&sc, &selected_tso);
    let ra_identity = sb_protocol_obligation(&sc, &selected_ra);
    assert_ne!(sc_identity, tso_identity);
    assert_ne!(sc_identity, ra_identity);
    assert_ne!(tso_identity, ra_identity);
    assert_eq!(sb_protocol_obligation(&tso, &[]), tso_identity);
    let claim = |selection: &[MemorySelection]| {
        let mut subject = sc.subject(selection);
        // The default 1M I2 budget refused this fixture at 1,000,005 units.
        // Keep that admission issue separate from the memory-model oracle.
        subject.model.simulation.limits.emit =
            subject
                .model
                .simulation
                .limits
                .emit
                .with_read(fsl_package::V2ReadLimits {
                    work: 2_000_000,
                    ..subject.model.simulation.limits.emit.read_limits()
                });
        check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: sc.temporal_clock_selections(),
                subject,
                item: ModelCheckItem::Clause {
                    clause: sc.checked().checked().temporal_clauses()[0].clause(),
                    letters: sc.letters,
                },
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the SB claim admits within its explicit I2 bounds")
    };
    assert!(matches!(claim(&[]), ModelCheckOutcome::Holds { .. }));
    assert!(matches!(
        claim(&selected_tso),
        ModelCheckOutcome::Violated { .. }
    ));
    assert!(matches!(
        claim(&selected_ra),
        ModelCheckOutcome::Violated { .. }
    ));
}

/// TC-664 step 5: default SC is explicit in the resolved request. Changing
/// source memory or an attempt name changes the checked package value,
/// while the native package name and complete lock stay the same.
#[trace("TC-664", "FR-219-AC-5")]
#[test]
fn source_memory_and_attempt_names_change_the_checked_package_value() {
    let body = sb_unit(&sb_run("", "release", "acquire"));
    let sc = Case::new(&body);
    let tso = Case::new(&sb_unit(&sb_run("memory tso", "release", "acquire")));
    let renamed_body = body.replace("attempt Sx by", "attempt Sz by");
    assert_ne!(renamed_body, body);
    assert_eq!(renamed_body.len(), body.len());
    let renamed = Case::new(&renamed_body);
    let selected_sc = [select("SB::Both", MemoryModelName::Sc)];
    let selected_tso = [select("SB::Both", MemoryModelName::Tso)];
    for selection in [&[][..], &selected_sc[..]] {
        assert_eq!(
            sc.subject(selection).memory.model_of("SB::Both"),
            Some(MemoryModelName::Sc)
        );
    }
    assert_eq!(
        sb_protocol_obligation(&sc, &[]),
        sb_protocol_obligation(&sc, &selected_sc)
    );
    assert_eq!(
        sb_protocol_obligation(&sc, &selected_tso),
        sb_protocol_obligation(&tso, &[])
    );
    let checked_value = |case: &Case| {
        let emitted = fsl_package::emit(
            case.checked(),
            &fsl_package::EmitRequest {
                temporal_selections: Some(case.temporal_clock_selections()),
                ..fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            }
            .through_original_operation(),
        )
        .expect("the checked SB package emits");
        let value: Json =
            serde_json::from_slice(emitted.package().bytes()).expect("the checked package is JSON");
        let subject = case.subject(&[]);
        let read = fsl_package::admit_checked_package(
            emitted.package().bytes(),
            subject.model.simulation.packages,
            fsl_package::V2ReadLimits {
                work: 2_000_000,
                ..fsl_package::V2ReadLimits::fixture()
            },
        )
        .expect("the emitted SB package strictly reads");
        assert_eq!(read.name(), emitted.package().identity().name.as_ref());
        assert_eq!(read.lock(), &emitted.package().identity().lock);
        (emitted.package().identity().clone(), value)
    };
    let (identity, sc_value) = checked_value(&sc);
    let (tso_identity, tso_value) = checked_value(&tso);
    let (renamed_identity, renamed_value) = checked_value(&renamed);
    assert_eq!(
        identity.name.as_ref(),
        sc.checked().checked().package_name()
    );
    assert_eq!(identity, tso_identity);
    assert_eq!(identity, renamed_identity);
    assert_ne!(sc_value, tso_value);
    assert_ne!(sc_value, renamed_value);
    let attempt_names = |value: &Json| -> BTreeSet<String> {
        value["semantic_graph"]["nodes"]
            .as_array()
            .expect("the emitted semantic graph has nodes")
            .iter()
            .filter(|node| {
                node["semantic_form"] == "control"
                    && node["body"]["operation"]["member"]["operator"] == "attempt"
            })
            .map(|node| {
                node["declaration"]["qualified_name"]
                    .as_array()
                    .and_then(|path| path.last())
                    .and_then(Json::as_str)
                    .expect("an attempt has its declared name")
                    .to_owned()
            })
            .collect()
    };
    assert_eq!(
        attempt_names(&sc_value),
        BTreeSet::from(["Sx", "Ly", "Sy", "Lx"].map(str::to_owned))
    );
    assert_eq!(
        attempt_names(&renamed_value),
        BTreeSet::from(["Sz", "Ly", "Sy", "Lx"].map(str::to_owned))
    );
}

/// FR-225-AC-1 (TC-670 step 1): `SB`'s `sc`, `tso` and `ra` requests, with
/// both bounds unset, state `max_store_buffer` 4 and `max_messages` 4, not
/// reached, for `tso` and `ra`, and no memory bound for `sc`. Two `tso`
/// requests that differ only in `max_store_buffer` write one obligation.
#[trace("TC-670", "FR-225-AC-1")]
#[test]
fn unset_bounds_default_to_four_and_stay_out_of_the_obligation() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let mut stated = |model| {
        let selection = [select("SB::Both", model)];
        let outcome = case.claim(&selection, None);
        case.settle(&selection, outcome, false, None, &mut output_owner)
            .memory_bound()
    };
    let default = |member| {
        Some(StatedMemoryBound {
            bound: MemoryBound { member, value: 4 },
            reached: false,
        })
    };
    assert_eq!(stated(MemoryModelName::Sc), None);
    assert_eq!(
        stated(MemoryModelName::Tso),
        default(MemoryBoundMember::MaxStoreBuffer)
    );
    assert_eq!(
        stated(MemoryModelName::Ra),
        default(MemoryBoundMember::MaxMessages)
    );

    // The bound is a member of the request, beside the subject; the obligation
    // is written from the subject and the clause alone.
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let obligation = |case: &Case, max_store_buffer| {
        let [clause] = case.checked.checked().temporal_clauses() else {
            panic!("one declared clause");
        };
        let temporal_clock_selections =
            crate::fill::tcb_01_event_position_selection(case.checked());
        let request = ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &temporal_clock_selections,
            subject: case.subject(&tso),
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        };
        let context = SubjectContext::new(&request.subject.model, &TestRoot::new().exec())
            .expect("the package emits");
        let mut written = ModelRequest::new();
        let index = context
            .author_clause(&mut written, clause)
            .expect("the clause has a record");
        crate::derived_request_support::model_obligation(
            written.obligation(index).expect("an obligation"),
            &request.subject.model,
        )
    };
    let default = obligation(&case, None);
    assert_eq!(obligation(&case, Some(1)), default);
    assert_eq!(obligation(&case, Some(2)), default);
    // The comparison can fail: another checked package is another obligation.
    let other = Case::new(
        &sb_unit(&sb_run("", "release", "acquire"))
            .replace("k.r1 = 0 and k.r2 = 0", "k.r1 = 1 and k.r2 = 1"),
    );
    assert_ne!(obligation(&other, None), default);
}

/// A protocol whose `parallel` has no `memory` clause and joins `any`,
/// cancelling the other branch.
fn any_join_unit() -> String {
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} }} branch right sequence R {{ {} }} }} \
         join any [left, right] outstanding cancel;",
        attempt("Sx", "w", "Cell::set", "", "IsX, StoreOne"),
        attempt("Sy", "w", "Cell::set", "", "IsY, StoreOne"),
    );
    contracts() + &protocol("SB", &run)
}

/// Whether `case` under `model` explores to a verdict instead of settling a
/// `weak-access-shape` cause (FR-902: every access shape has a meaning).
fn explores(case: &Case, model: MemoryModelName) -> bool {
    let selection = [select("SB::Both", model)];
    matches!(
        case.check(&selection, ModelCheckItem::DeadlockFreedom, None),
        ModelCheckOutcome::Holds { .. }
    )
}

/// FR-219-AC-4 (TC-664 step 4) and FR-220-AC-5 (TC-665 step 5): a `tso`
/// selection for a `parallel` with no `memory` clause that joins `any`
/// explores by FR-902's join rule, and an attempt writing two fields of its
/// receiver, both shared, explores as program-order single-location
/// accesses. Both check under `sc` as before.
#[trace("TC-664", "FR-219-AC-4")]
#[trace("TC-665", "FR-220-AC-5")]
#[test]
fn a_weak_selection_explores_an_any_join_and_a_multi_location_attempt() {
    let any = Case::new(&any_join_unit());
    assert!(explores(&any, MemoryModelName::Tso));
    assert!(
        matches!(
            any.check(&[], ModelCheckItem::DeadlockFreedom, None),
            ModelCheckOutcome::Holds { .. }
        ),
        "the any join checks under sc"
    );
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        attempt("Bx", "w", "Cell::both", "", "BothX, BothOne"),
        attempt("Lx", "c", "Core::read2", "", "ReadsX2, Read2"),
        attempt("Lw", "c", "Core::read3", "", "ReadsX3, ReadW"),
    );
    let two = Case::new(&(contracts() + &protocol("SB", &run)));
    assert!(explores(&two, MemoryModelName::Tso));
    assert!(matches!(
        two.check(&[], ModelCheckItem::DeadlockFreedom, None),
        ModelCheckOutcome::Holds { .. }
    ));
}

/// FR-220-AC-5: nested `join any` controls under a weak selection explore
/// past the outer fork; no reachable state carries a weak-access finding.
#[trace("TC-665", "FR-220-AC-5")]
#[test]
fn nested_any_joins_explore_under_a_weak_selection() {
    let run = "parallel Both { \
        branch left sequence L { \
            parallel InnerL { \
                branch a sequence La { event Ea by w as (ea: Boolean) { true }; } \
                branch b sequence Lb { event Eb by w as (eb: Boolean) { true }; } \
            } join any [a, b] outstanding cancel; \
        } \
        branch right sequence R { \
            parallel InnerR { \
                branch a sequence Ra { event Ec by w as (ec: Boolean) { true }; } \
                branch b sequence Rb { event Ed by w as (ed: Boolean) { true }; } \
            } join any [a, b] outstanding cancel; \
        } \
    } join all [left, right];";
    let case = Case::new(&(contracts() + &protocol("SB", run)));
    let selection = [select("SB::Both", MemoryModelName::Tso)];
    let system = case.system(&selection, Tso::default()).expect("builds");
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle")
        .into_iter()
        .next()
        .expect("initial");
    let setup = system
        .successors(&initial, &mut crate::route::TestRoot::new().exec())
        .expect("expands initial state");
    let forked = setup
        .successors
        .iter()
        .find(|(transition, _)| transition.node() == Some("Both"))
        .map(|(_, state)| state.clone())
        .expect("outer fork");
    let after = system
        .successors(&forked, &mut crate::route::TestRoot::new().exec())
        .expect("expands the forked state");
    assert!(!after.successors.is_empty());
    assert!(!after
        .findings
        .iter()
        .any(|finding| matches!(finding, ModelFinding::WeakAccessShape(_))));
    assert!(explores(&case, MemoryModelName::Tso));
}

/// FR-220-AC-14 (TC-665 step 13): under `tso` and under `ra`, each ordering
/// the instantiated kind does not take is restricted to the kind (a load
/// with `release` or `acq_rel`, a store with `acquire` or `acq_rel`, an RMW
/// with no ordering, a local access with `release`) and the item explores;
/// each is admitted under `sc`, and a well-ordered RMW explores as before.
#[trace("TC-665", "FR-220-AC-14")]
#[test]
fn each_mismatched_ordering_is_restricted_under_tso_and_ra() {
    let one_branch = |first: String, other: &str| {
        let run = format!(
            "parallel Both {{ branch left sequence L {{ {first} }} branch right sequence R {{ {} }} }} \
             join all [left, right];",
            attempt("Lx", "c", "Core::read2", other, "ReadsX2, Read2"),
        );
        Case::new(&(contracts() + &protocol("SB", &run)))
    };
    let cases = [
        Case::new(&sb_unit(&sb_run("", "relaxed", "release"))),
        Case::new(&sb_unit(&sb_run("", "relaxed", "acq_rel"))),
        Case::new(&sb_unit(&sb_run("", "acquire", "relaxed"))),
        Case::new(&sb_unit(&sb_run("", "acq_rel", "relaxed"))),
        Case::new(&sb_unit(&sb_run("", "acquire", "release"))),
        one_branch(
            attempt("Ad", "w", "Cell::add", "", "AddX, AddOne"),
            "relaxed",
        ),
        one_branch(attempt("Cp", "c", "Core::copy", "release", "CopyR"), ""),
    ];
    for case in &cases {
        for model in [MemoryModelName::Tso, MemoryModelName::Ra] {
            assert!(explores(case, model), "{model:?}");
        }
        assert!(
            matches!(
                case.check(&[], ModelCheckItem::DeadlockFreedom, None),
                ModelCheckOutcome::Holds { .. }
            ),
            "admitted under sc"
        );
    }
    let ordered = one_branch(
        attempt("Ad", "w", "Cell::add", "acq_rel", "AddX, AddOne"),
        "relaxed",
    );
    for model in [MemoryModelName::Tso, MemoryModelName::Ra] {
        assert!(explores(&ordered, model), "{model:?}");
    }
}

/// FR-220-AC-14: an `acquire` attempt writing two shared fields explores as
/// a multi-location access whose sub-accesses take the restricted ordering,
/// beside a `release` load restricted to `relaxed`; the item explores.
#[trace("TC-665", "FR-220-AC-14")]
#[test]
fn a_multi_location_attempt_beside_a_mismatched_load_explores() {
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        attempt("Bx", "w", "Cell::both", "acquire", "BothX, BothOne"),
        attempt("Lx", "c", "Core::read2", "release", "ReadsX2, Read2"),
        attempt("Lw", "c", "Core::read3", "relaxed", "ReadsX3, ReadW"),
    );
    let case = Case::new(&(contracts() + &protocol("SB", &run)));
    for model in [MemoryModelName::Tso, MemoryModelName::Ra] {
        assert!(explores(&case, model), "{model:?}");
    }
}

/// FR-220-AC-11 (TC-665 step 10): EN-1 classifies `SB` under `tso` and
/// under `ra` with `Sx` and `Sy` as stores, `Ly` and `Lx` as loads, the
/// cells' `v` shared and the core's `r1` and `r2` branch-local.
#[trace("TC-665", "FR-220-AC-11")]
#[test]
fn en1_classifies_store_buffering_into_stores_loads_and_registers() {
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    for model in [MemoryModelName::Tso, MemoryModelName::Ra] {
        let accesses = case.accesses(&[select("SB::Both", model)]);
        let shared: BTreeSet<(String, String)> = accesses
            .shared()
            .iter()
            .map(|location| named(&accesses, location))
            .collect();
        assert_eq!(shared, BTreeSet::from([name("x", "v"), name("y", "v")]));
        for (node, class) in [
            ("Both/left/L/Sx", AccessClass::Store),
            ("Both/left/L/Ly", AccessClass::Load),
            ("Both/right/R/Sy", AccessClass::Store),
            ("Both/right/R/Lx", AccessClass::Load),
        ] {
            let found = classes(&accesses, node);
            assert!(
                found.iter().all(|(found, _)| *found == class),
                "{node}: {found:?}"
            );
        }
        assert!(local(&accesses, "Both/left/L/Ly").contains(&name("core", "r1")));
        assert!(local(&accesses, "Both/right/R/Lx").contains(&name("core", "r2")));
        let ordering = |node| accesses.attempt(node).expect("weak").ordering;
        assert_eq!(
            ordering("Both/left/L/Sx"),
            Some(filament_semantic_value::protocol::AccessOrdering::Release)
        );
    }
    // Under `sc` no attempt is classified.
    assert_eq!(case.accesses(&[]).attempts().count(), 0);
}

/// FR-220-AC-12 (TC-665 step 11): two branches each storing `relaxed` to
/// `x`, with no reader, are two stores to one shared location.
#[trace("TC-665", "FR-220-AC-12")]
#[test]
fn en1_classifies_two_relaxed_stores_to_one_shared_location() {
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} }} branch right sequence R {{ {} }} }} \
         join all [left, right];",
        attempt("S1", "w", "Cell::set", "relaxed", "IsX, StoreOne"),
        attempt("S2", "w", "Cell::set", "relaxed", "IsX, StoreOne"),
    );
    let case = Case::new(&(contracts() + &protocol("SB", &run)));
    for model in [MemoryModelName::Tso, MemoryModelName::Ra] {
        let accesses = case.accesses(&[select("SB::Both", model)]);
        for node in ["Both/left/L/S1", "Both/right/R/S2"] {
            assert!(classes(&accesses, node).contains(&(AccessClass::Store, name("x", "v"))));
        }
        assert!(accesses
            .shared()
            .iter()
            .any(|location| named(&accesses, location) == name("x", "v")));
    }
}

/// FR-220-AC-13 (TC-665 step 12): a branch that writes the core's `r1` and
/// then reads it again has `r1` branch-local, and its reread is local.
#[trace("TC-665", "FR-220-AC-13")]
#[test]
fn en1_keeps_a_register_read_again_by_its_own_branch_local() {
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} {} }} branch right sequence R {{ {} {} }} }} \
         join all [left, right];",
        attempt("Ly", "c", "Core::read1", "acquire", "ReadsY1, Read1"),
        attempt("Cp", "c", "Core::copy", "", "CopyR"),
        attempt("Sy", "w", "Cell::set", "release", "IsY, StoreOne"),
        attempt("Lx", "c", "Core::read2", "acquire", "ReadsX2, Read2"),
    );
    let case = Case::new(&(contracts() + &protocol("SB", &run)));
    let accesses = case.accesses(&[select("SB::Both", MemoryModelName::Tso)]);
    let shared: BTreeSet<(String, String)> = accesses
        .shared()
        .iter()
        .map(|location| named(&accesses, location))
        .collect();
    assert!(!shared.contains(&name("core", "r1")));
    assert!(!shared.contains(&name("core", "r3")));
    let copy = accesses.attempt("Both/left/L/Cp").expect("weak");
    assert!(copy.instances.iter().all(|instance| instance.access
        == InstanceAccess::Access {
            class: AccessClass::Local,
            location: None
        }));
    assert!(local(&accesses, "Both/left/L/Cp").contains(&name("core", "r1")));
}

/// `SB`'s protocol over an object of `object_type`, the `over` input `k`,
/// with `run` and the `finish` constraint `finish`.
fn object_unit(object_type: &str, run: &str, finish: &str) -> String {
    contracts()
        + &protocol("SB", run)
            .replace("over (k: M::Core)", &format!("over (k: M::{object_type})"))
            .replace("{ d }", finish)
}

/// `SB`'s `parallel` with `event` ahead of the right branch's attempts.
fn sb_with_event(event: &str) -> String {
    format!(
        "parallel Both {{ branch left sequence L {{ {} {} }} \
         branch right sequence R {{ {event} {} {} }} }} join all [left, right];",
        attempt("Sx", "w", "Cell::set", "", "IsX, StoreOne"),
        attempt("Ly", "c", "Core::read1", "", "ReadsY1, Read1"),
        attempt("Sy", "w", "Cell::set", "", "IsY, StoreOne"),
        attempt("Lx", "c", "Core::read2", "", "ReadsX2, Read2"),
    )
}

/// FR-220-AC-15 (TC-665 step 14): an `event` in a branch of `SB`'s weak
/// `parallel`, whose constraint reads `x.v`, beside the branch whose attempt
/// stores `x.v`, explores under `tso` and `ra`, its read a `relaxed` load
/// in the event's step (FR-902); under `sc` it is admitted. The same `event` reading the unaccessed
/// `z.v` is admitted under `tso`, and so is a `finish` that reads `x.v`
/// after the `join`.
///
/// The `Cell` `z` has an immutable `id` no selected attempt precondition
/// admits, so its field is not part of any enabled attempt footprint.
#[trace("TC-665", "FR-220-AC-15")]
#[test]
fn a_constraint_reading_a_shared_location_loads_it_relaxed() {
    const SEEN: &str = "event Seen by c as (s: Boolean) { s and k.v >= 0 };";
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let read_x = Case::over_object(
        &object_unit("Cell", &sb_with_event(SEEN), "{ d }"),
        "cells",
        "x",
        false,
    );

    for model in [MemoryModelName::Tso, MemoryModelName::Ra] {
        let selection = [select("SB::Both", model)];
        assert!(explores(&read_x, model), "{model:?}");
        let accesses = read_x.accesses(&selection);
        let reads: Vec<(String, String)> = accesses
            .node_reads("Both/right/R/Seen")
            .iter()
            .map(|location| named(&accesses, location))
            .collect();
        assert_eq!(reads, vec![name("x", "v")]);
    }
    assert!(matches!(
        read_x.check(&[], ModelCheckItem::DeadlockFreedom, None),
        ModelCheckOutcome::Holds { .. }
    ));

    // The event alone beside a store makes the location shared.
    let alone = format!(
        "parallel Both {{ branch left sequence L {{ {} }} \
         branch right sequence R {{ {SEEN} }} }} join all [left, right];",
        attempt("Sx", "w", "Cell::set", "", "IsX, StoreOne"),
    );
    let alone = Case::over_object(&object_unit("Cell", &alone, "{ d }"), "cells", "x", false);
    let accesses = alone.accesses(&tso);
    let shared: BTreeSet<(String, String)> = accesses
        .shared()
        .iter()
        .map(|location| named(&accesses, location))
        .collect();
    assert_eq!(shared, BTreeSet::from([name("x", "v")]));

    // The actual `Cell` z that no selected attempt accesses is not shared
    // with the reader.
    let read_z = Case::over_cells(&object_unit("Cell", &sb_with_event(SEEN), "{ d }"), "z");
    assert!(read_z
        .accesses(&tso)
        .node_reads("Both/right/R/Seen")
        .is_empty());
    assert!(matches!(
        read_z.check(&tso, ModelCheckItem::DeadlockFreedom, None),
        ModelCheckOutcome::Holds { .. }
    ));

    // A `finish` is no reader: it reads `x.v` after the `join`.
    let finish = Case::over_object(
        &object_unit("Cell", &sb_run("", "", ""), "{ d and k.v >= 0 }"),
        "cells",
        "x",
        false,
    );
    let selection = [select("SB::Both", MemoryModelName::Tso)];
    assert!(matches!(
        finish.check(&selection, ModelCheckItem::DeadlockFreedom, None),
        ModelCheckOutcome::Holds { .. }
    ));
}

/// EN-1 derives sharing again after every transition. The first guarded
/// store is shared while enabled; after its write makes the guard false, a
/// still-enabled reader of that field becomes local in both memory models.
#[trace("TC-665", "FR-220-AC-11")]
#[test]
fn enabled_sharing_is_recomputed_after_a_guarded_store() {
    fn check<M: MemoryModel>(case: &Case, memory: M, model: MemoryModelName) {
        let selection = [select("SB::Both", model)];
        let system = case.system(&selection, memory).expect("builds");
        let step = |state: &ProtocolState<M>, node: &str| {
            let expansion = system
                .successors(state, &mut crate::route::TestRoot::new().exec())
                .expect("expands");
            expansion
                .successors
                .into_iter()
                .find(|(transition, _)| transition.node() == Some(node))
                .unwrap_or_else(|| panic!("no step at {node}; findings={:?}", expansion.findings))
        };
        let (_, forked) = step(
            &system
                .try_initial(&mut crate::route::TestRoot::new().exec())
                .expect("initial states settle")[0],
            "Both",
        );
        let (left_transition, after_left) = step(&forked, "Both/left/L/Sx");
        let left_footprint = system
            .footprint(
                &forked,
                &left_transition,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("footprint");
        let static_accesses = case.accesses(&selection);
        let x = static_accesses
            .shared()
            .iter()
            .find(|location| {
                static_accesses
                    .cell(location)
                    .is_some_and(|cell| cell.key == "x" && cell.name == "v")
            })
            .expect("x.v is potentially shared");
        match model {
            MemoryModelName::Tso => {
                let left_buffer = Location::Protocol(ProtocolLocation::Buffer(branch("left")));
                assert!(left_footprint.writes.contains(&left_buffer));
                assert_eq!(field(after_left.model(), "cells", "x", "v"), 0);
            }
            MemoryModelName::Ra => {
                assert!(left_footprint.writes.contains(&Location::Protocol(
                    ProtocolLocation::Messages(Box::new(x.clone(),))
                )));
            }
            MemoryModelName::Sc => unreachable!(),
        }
        let (right_transition, after_right) = step(&after_left, "Both/right/R/RightLx");
        let right_footprint = system
            .footprint(
                &after_left,
                &right_transition,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("footprint");
        match model {
            MemoryModelName::Tso => {
                let right_buffer = Location::Protocol(ProtocolLocation::Buffer(branch("right")));
                assert!(!right_footprint.writes.contains(&right_buffer));
            }
            MemoryModelName::Ra => {
                assert!(!right_footprint.writes.contains(&Location::Protocol(
                    ProtocolLocation::Messages(Box::new(x.clone(),))
                )));
            }
            MemoryModelName::Sc => unreachable!(),
        }
        assert_eq!(field(after_right.model(), "cores", "core", "r2"), 0);
    }

    let first = attempt("Sx", "w", "Cell::both", "", "XWZeroBoth, BothOne");
    let second = attempt("RightLx", "c", "Core::read2", "", "ReadsX2, Read2");
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {first} }} \
         branch right sequence R {{ {second} }} }} join all [left, right];"
    );
    let case = Case::with_letters(&sb_unit(&run), &NoBothZero);
    check(&case, Tso::default(), MemoryModelName::Tso);
    check(&case, Ra::default(), MemoryModelName::Ra);
}

/// The locations the node `site` of `case` reads under `tso`, by name, after
/// checking that the item explores (FR-902: a reader loads `relaxed`).
fn tso_reads(case: &Case, site: &str) -> Vec<(String, String)> {
    let selection = [select("SB::Both", MemoryModelName::Tso)];
    let system = case
        .system(&selection, Tso::default())
        .expect("builds under tso");
    assert!(
        reachable(&system).iter().any(|state| state
            .steps
            .iter()
            .any(|(step, _)| step.node() == Some(site))),
        "{site} steps under tso"
    );
    let accesses = system.weak_accesses();
    accesses
        .node_reads(site)
        .iter()
        .map(|location| named(accesses, location))
        .collect()
}

/// FR-220 "Sharing and classification" (ADR-025 MA-1): an `effect`,
/// `commit`, `send` or `receive` node in a branch of a weak `parallel` is a
/// reader of the location its constraint reads, as an `event` is, beside a
/// branch whose attempt stores it.
#[trace("TC-665")]
#[test]
fn an_effect_commit_send_or_receive_constraint_reads_toward_sharing() {
    let store = attempt("Sx", "w", "Cell::set", "", "IsX, StoreOne");
    let channel = "channel ch from w to w carries Boolean ordering unordered \
                   delivery exactly-once-premise capacity 2 overflow block;";
    let cases = [
        (
            "Both/left/L/Eff",
            "",
            format!(
                "branch left sequence L {{ {} effect Eff of L::A as (e: Boolean) \
                 {{ e and k.v >= 0 }}; }} branch right sequence R {{ {store} }}",
                attempt("A", "c", "Core::read1", "", "ReadsY1, Read1"),
            ),
        ),
        (
            "Both/left/L/Ok",
            "",
            format!(
                "branch left sequence L {{ commit Ok by w as (ok: Boolean) {{ k.v >= 0 }}; }} \
                 branch right sequence R {{ {store} }}"
            ),
        ),
        (
            "Both/left/L/Tx",
            channel,
            format!(
                "branch left sequence L {{ send Tx via ch as (tx: Boolean) \
                 {{ tx and k.v >= 0 }}; }} branch right sequence R {{ {store} }}"
            ),
        ),
        (
            "Both/r/Rx",
            channel,
            format!(
                "branch s sequence Sender {{ send Tx via ch as (tx: Boolean) {{ tx }}; {store} }} \
                 branch r receive Rx via ch of s::Sender::Tx as (rx: Boolean) \
                 {{ rx and k.v >= 0 }};"
            ),
        ),
    ];
    for (site, members, branches) in cases {
        let run = format!("parallel Both {{ {branches} }} join all [{}];", {
            if site == "Both/r/Rx" {
                "s, r"
            } else {
                "left, right"
            }
        });
        let unit = contracts() + &protocol_with("SB", members, &run);
        let unit = unit.replace("over (k: M::Core)", "over (k: M::Cell)");
        let case = Case::over_object(&unit, "cells", "x", false);
        assert_eq!(tso_reads(&case, site), vec![name("x", "v")], "{site}");
    }
}

/// FR-902: a multi-location attempt beside a reader, and a reader alone,
/// each explore under `tso`; the reader reads `x.v`.
#[test]
fn a_multi_location_attempt_and_a_reader_explore_under_tso() {
    const SEEN: &str = "event Seen by c as (s: Boolean) { s and k.v >= 0 };";
    let both = format!(
        "parallel Both {{ branch left sequence L {{ {} }} \
         branch right sequence R {{ {SEEN} {} {} }} }} join all [left, right];",
        attempt("Bx", "w", "Cell::both", "", "BothX, BothOne"),
        attempt("Lx", "c", "Core::read2", "", "ReadsX2, Read2"),
        attempt("Lw", "c", "Core::read3", "", "ReadsX3, ReadW"),
    );
    let case = Case::over_object(&object_unit("Cell", &both, "{ d }"), "cells", "x", false);
    assert!(explores(&case, MemoryModelName::Tso));

    let reader = Case::over_object(
        &object_unit("Cell", &sb_with_event(SEEN), "{ d }"),
        "cells",
        "x",
        false,
    );
    assert_eq!(
        tso_reads(&reader, "Both/right/R/Seen"),
        vec![name("x", "v")]
    );
}

/// A reader constraint that calls a local pure function whose body reads no
/// model state adds no read of its own (FSpec FR-383 gives a local call a
/// footprint rule), so the weak `parallel` builds under `tso` as it does
/// under `sc`.
#[trace("TC-665")]
#[test]
fn a_reader_constraint_that_calls_a_local_function_builds_under_tso() {
    let event = "event Seen by c as (s: Boolean) { s and inc(k.v) >= 0 };";
    let unit = "function inc using v(x: Int[0, 9]): Int[0, 10] pure { x + 1 }\n".to_owned()
        + &object_unit("Cell", &sb_with_event(event), "{ d }");
    let case = Case::over_object(&unit, "cells", "x", false);
    let tso = case.system(&[select("SB::Both", MemoryModelName::Tso)], Tso::default());
    assert!(tso.is_ok(), "{:?}", tso.err());
    assert!(case.system(&[], Sc).is_ok());
}

/// A reader constraint that calls an imported library function has no
/// footprint rule (FSpec FR-383 gives the imported call none), so the weak
/// `parallel` is refused with the clause's own reason, and the same protocol
/// builds under `sc`.
#[trace("TC-665")]
#[test]
fn a_reader_constraint_with_no_footprint_rule_refuses_with_its_reason() {
    let event = "event Seen by c as (s: Boolean) { s and g::helper(k.v) >= 0 };";
    let unit = object_unit("Cell", &sb_with_event(event), "{ d }");
    let case = Case::over_checked(
        &unit,
        crate::litmus::package_importing_helper(&unit),
        "cells",
        "x",
    );
    let refusal = case
        .system(&[select("SB::Both", MemoryModelName::Tso)], Tso::default())
        .err()
        .expect("refused");
    let ProtocolRefusal::NodeFootprint { node, refusal } = &refusal else {
        panic!("{refusal:?}");
    };
    assert_eq!(node, "Both/right/R/Seen");
    assert!(refusal.to_string().contains("function call"), "{refusal}");
    assert!(case.system(&[], Sc).is_ok());
}

/// FR-882-AC-5 (TC-2506): a pure scalar helper can make an attempt contract
/// body opaque to ordinary footprint derivation; the attempt still uses its
/// declared frame and the model read in the call argument.
#[trace("TC-2506", "FR-882-AC-5")]
#[test]
fn an_access_footprint_is_stepped() {
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} }} \
         branch right sequence R {{ {} }} }} join all [left, right];",
        attempt("Sx", "c", "Core::look", "", "LooksY, Looked"),
        attempt("Sy", "c", "Core::look", "", "LooksY, Looked"),
    );
    let direct_contracts = contracts().replace(
        "pre LooksY using v on M::Core::look { c.id = 1 }",
        "pre LooksY using v on M::Core::look { c.id = 0 }",
    );
    let direct = Case::new(&(direct_contracts.clone() + &protocol("SB", &run)));
    let called_contracts = direct_contracts.replace(
        "pre LooksY using v on M::Core::look { c.id = 0 }",
        "pre LooksY using v on M::Core::look { is_zero(c.id) }",
    );
    let called = Case::new(&format!(
        "function is_zero using v(x: Int[0, 3]): Boolean pure {{ x = 0 }}\n{}{}",
        called_contracts,
        protocol("SB", &run),
    ));
    let selection = [select("SB::Both", MemoryModelName::Tso)];
    assert!(explores(&called, MemoryModelName::Tso));
    let direct_accesses = direct.accesses(&selection);
    let expected = direct_accesses
        .attempt("Both/left/L/Sx")
        .expect("direct attempt classified");
    let called_accesses = called.accesses(&selection);
    let actual = called_accesses
        .attempt("Both/left/L/Sx")
        .expect("fallback attempt classified");
    assert_eq!(actual.instances, expected.instances);
}

/// FR-882-AC-3/5: a scalar `over` value is legal for a weak parallel whose
/// event constraints read no model state; only model reads need a reference
/// over value for footprint instantiation.
#[trace("TC-2506", "FR-882-AC-3", "FR-882-AC-5")]
#[test]
fn scalar_over_with_model_read_free_weak_constraints_builds() {
    let run = "parallel Both { branch left sequence L { \
                event Left by w as (left: Boolean) { true }; } \
                branch right sequence R { \
                event Right by w as (right: Boolean) { true }; } } \
                join all [left, right];";
    let unit =
        (contracts() + &protocol("SB", run)).replace("over (k: M::Core)", "over (k: Int[0, 1])");
    let case = Case::new(&unit);
    let selection = [select("SB::Both", MemoryModelName::Tso)];
    assert!(case.system(&selection, Tso::default()).is_ok());
}

/// FR-220-AC-4 (TC-665 step 4): `SB` under `sc` with every ordering
/// `relaxed`, and with every ordering `seq_cst`, reaches the same states,
/// 13 inside the `parallel` and 3 joined, and settles `proved` both times.
#[trace("TC-665", "FR-220-AC-4")]
#[test]
fn orderings_change_nothing_under_sc() {
    let mut keys = Vec::new();
    for ordering in ["relaxed", "seq_cst"] {
        let case = Case::new(&sb_unit(&sb_run("", ordering, ordering)));
        let system = case.system(&[], Sc).expect("builds");
        let reached = reachable(&system);
        assert_eq!(counts(&system, &reached), (13, 3));
        let mut states: Vec<Vec<u8>> = reached
            .iter()
            .map(|state| {
                system
                    .state_key(&state.state, &crate::route::TestRoot::new().exec())
                    .expect("key")
                    .0
            })
            .collect();
        states.sort();
        keys.push(states);
        assert!(matches!(
            case.claim(&[], None),
            ModelCheckOutcome::Holds { .. }
        ));
    }
    assert_eq!(keys[0], keys[1]);
}

/// The memory member of `state`'s key.
pub(crate) fn memory_member<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    state: &ProtocolState<M>,
) -> Json {
    let (key, _) = system
        .state_key(state, &crate::route::TestRoot::new().exec())
        .expect("a key");
    serde_json::from_slice::<Json>(&key).expect("JSON")["memory"].clone()
}

/// Each buffer of `state`, by branch label, as `(object key, value)` pairs.
fn buffers(state: &ProtocolState<Tso>) -> BTreeMap<String, Vec<(String, i64)>> {
    state
        .memory()
        .threads()
        .map(|thread| {
            let label = thread
                .steps
                .last()
                .and_then(|step| step.branch())
                .unwrap_or_default()
                .to_owned();
            let entries = state
                .memory()
                .buffer(thread)
                .unwrap_or_default()
                .iter()
                .map(|entry| {
                    let value = match entry.value.as_deref() {
                        Some(filament_exact::Value::Integer(value)) => {
                            value.fixture_to_string().parse().expect("small")
                        }
                        other => panic!("{other:?}"),
                    };
                    (entry.cell.key.clone(), value)
                })
                .collect();
            (label, entries)
        })
        .collect()
}

/// TC-666 step 1 (FR-221-AC-1 but the step order): `SB` under `tso`
/// reaches 34 states inside the `parallel` and 4 joined states, and the
/// claim settles `refuted` with a counterexample of the fork and the four
/// attempts: at its last position memory holds `x = y = 0`, `left`'s buffer
/// `[x := 1]`, `right`'s `[y := 1]`, and both registers 0. FR-181's
/// canonical order puts `Sy` (no argument) before `Ly`, so the first
/// violation is `Sx`, `Sy`, `Lx`, `Ly`, not §10's `Sx`, `Ly`, `Sy`, `Lx`.
#[trace("TC-666")]
#[test]
fn store_buffering_under_tso_reaches_38_states_and_is_refuted() {
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let system = case.system(&tso, Tso::default()).expect("builds");
    let reached = reachable(&system);
    assert_eq!(counts(&system, &reached), (34, 4));

    let outcome = case.claim(&tso, None);
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("{outcome:?}");
    };
    // The first step forks; the other four are the four attempts, each
    // once, in FR-181's canonical transition order.
    let steps: Vec<(StepKind, String)> = counterexample
        .prefix
        .iter()
        .map(|step| {
            (
                step.transition.kind(),
                step.transition.node().unwrap_or_default().to_owned(),
            )
        })
        .collect();
    assert_eq!(steps.first(), Some(&(StepKind::Fork, "Both".to_owned())));
    let attempts: BTreeSet<&(StepKind, String)> = steps.iter().skip(1).collect();
    let attempt = |node: &str| (StepKind::Attempt, node.to_owned());
    let expected = [
        attempt("Both/left/L/Sx"),
        attempt("Both/left/L/Ly"),
        attempt("Both/right/R/Sy"),
        attempt("Both/right/R/Lx"),
    ];
    assert_eq!(steps.len(), 5);
    assert_eq!(attempts, expected.iter().collect());
    // Walk the counterexample's steps through the system to its last state.
    let mut state = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle")
        .remove(0);
    for step in &counterexample.prefix {
        state = system
            .successors(&state, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| *transition == step.transition)
            .map(|(_, next)| next)
            .expect("the step is enabled");
    }
    let model = state.model();
    assert_eq!(
        (
            field(model, "cells", "x", "v"),
            field(model, "cells", "y", "v")
        ),
        (0, 0)
    );
    assert_eq!(
        (
            field(model, "cores", "core", "r1"),
            field(model, "cores", "core", "r2")
        ),
        (0, 0)
    );
    assert_eq!(
        buffers(&state),
        BTreeMap::from([
            ("left".to_owned(), vec![("x".to_owned(), 1)]),
            ("right".to_owned(), vec![("y".to_owned(), 1)]),
        ])
    );
}

/// `SB` with a `fence` of `left` and of `right` between each store and its
/// load.
pub(crate) fn fenced_sb(left: &str, right: &str) -> String {
    format!(
        "parallel Both {{ \
         branch left sequence L {{ {} fence Fl ordering {left}; {} }} \
         branch right sequence R {{ {} fence Fr ordering {right}; {} }} }} join all [left, right];",
        attempt("Sx", "w", "Cell::set", "release", "IsX, StoreOne"),
        attempt("Ly", "c", "Core::read1", "acquire", "ReadsY1, Read1"),
        attempt("Sy", "w", "Cell::set", "release", "IsY, StoreOne"),
        attempt("Lx", "c", "Core::read2", "acquire", "ReadsX2, Read2"),
    )
}

/// FR-221-AC-2 (TC-666): `SB` with `fence F ordering seq_cst;` between each
/// store and load settles `proved` under `tso`, and so does `SB` with every
/// store and load `seq_cst` and no fence.
#[trace("TC-666", "FR-221-AC-2")]
#[test]
fn seq_cst_fences_or_accesses_forbid_store_buffering_under_tso() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    for run in [
        fenced_sb("seq_cst", "seq_cst"),
        sb_run("", "seq_cst", "seq_cst"),
    ] {
        let case = Case::new(&sb_unit(&run));
        let outcome = case.claim(&tso, None);
        assert!(
            matches!(outcome, ModelCheckOutcome::Holds { .. }),
            "{run}: {outcome:?}"
        );
        let record = case.settle(&tso, outcome, false, None, &mut output_owner);
        assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");
    }
}

/// ADR-025 TSO-6 and MR-1 (ADR-027 SE-5): under `tso` a `seq_cst` fence is
/// enabled only once its thread's buffer is empty, so after `left`'s store
/// its fence waits, with cause `Gate`, until `flush(left)`; an `acquire`
/// fence is enabled with a store buffered. The `seq_cst` fence's footprint
/// reads and is enabled by `buf(left)`; the `acquire` fence's names no
/// buffer. This is FR-206-AC-8's `tso` half.
#[trace("TC-666", "TC-651", "FR-206-AC-8")]
#[test]
fn a_seq_cst_fence_waits_for_its_store_buffer_under_tso() {
    let case = Case::new(&sb_unit(&fenced_sb("seq_cst", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let system = case.system(&tso, Tso::default()).expect("builds");
    let reached = reachable(&system);
    let at_fence = |state: &Reached<Tso>, label: &str, node: &str| {
        system
            .threads(&state.state)
            .expect("threads")
            .into_iter()
            .find(|thread| {
                thread
                    .path
                    .steps
                    .first()
                    .is_some_and(|step| step.branch() == Some(label))
                    && thread
                        .rest_point
                        .node
                        .as_deref()
                        .is_some_and(|at| at.ends_with(node))
            })
            .map(|thread| thread.path)
    };
    let fence_step = |state: &Reached<Tso>, path: &ThreadPath| -> Option<ProtocolTransition> {
        state
            .steps
            .iter()
            .find(|(transition, _)| {
                transition.kind() == StepKind::Fence && transition.thread() == Some(path)
            })
            .map(|(transition, _)| transition.clone())
    };
    let (mut waited, mut passed, mut buffered_acquire) = (0, 0, 0);
    for state in &reached {
        if let Some(left) = at_fence(state, "left", "/Fl") {
            let buffered = !state
                .state
                .memory()
                .buffer(&left)
                .unwrap_or_default()
                .is_empty();
            match fence_step(state, &left) {
                Some(fence) => {
                    assert!(!buffered, "a seq_cst fence waits for its buffer");
                    let footprint = system
                        .footprint(
                            &state.state,
                            &fence,
                            &mut crate::route::TestRoot::new().exec(),
                        )
                        .expect("a footprint");
                    let own = Location::Protocol(ProtocolLocation::Buffer(left.clone()));
                    assert!(footprint.reads.contains(&own) && footprint.enabling.contains(&own));
                    passed += 1;
                }
                None => {
                    assert!(buffered, "an unbuffered seq_cst fence is enabled");
                    let blocked = system
                        .blocked(&state.state, &[], &mut TestRoot::new().exec())
                        .expect("blocked");
                    assert!(blocked
                        .iter()
                        .filter(|thread| thread.path == left)
                        .all(|thread| thread.cause == WaitCause::Gate));
                    // `flush(left)` drains the one store, and the fence is
                    // then enabled.
                    let (_, flushed) = state
                        .steps
                        .iter()
                        .find(|(transition, _)| {
                            transition
                                .memory_step()
                                .is_some_and(|step| step.thread == left)
                        })
                        .expect("a flush of left's buffer");
                    let after = &reached[*flushed];
                    assert!(after
                        .state
                        .memory()
                        .buffer(&left)
                        .unwrap_or_default()
                        .is_empty());
                    assert!(fence_step(after, &left).is_some());
                    waited += 1;
                }
            }
        }
        if let Some(right) = at_fence(state, "right", "/Fr") {
            let fence = fence_step(state, &right).expect("an acquire fence passes");
            let footprint = system
                .footprint(
                    &state.state,
                    &fence,
                    &mut crate::route::TestRoot::new().exec(),
                )
                .expect("a footprint");
            assert!(!footprint.reads.iter().any(|location| matches!(
                location,
                Location::Protocol(ProtocolLocation::Buffer(_))
            )));
            if !state
                .state
                .memory()
                .buffer(&right)
                .unwrap_or_default()
                .is_empty()
            {
                buffered_acquire += 1;
            }
        }
    }
    assert!(waited > 0 && passed > 0 && buffered_acquire > 0);
}

/// FR-221-AC-3 (TC-666): a branch storing `x := 1` then `y := 1`, beside a
/// branch that loads `x` and then `y`: after both stores the storing
/// thread's buffer is `[x := 1, y := 1]` and the first `flush` writes `x`
/// only; that thread's load of `x` before any flush reads 1 and the other
/// thread's reads 0; its `fetch_add` is not enabled until both flushes.
#[trace("TC-666", "FR-221-AC-3")]
#[test]
fn a_store_buffer_is_fifo_and_a_locked_access_waits_for_it() {
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} {} {} {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        attempt("S1", "w", "Cell::set", "relaxed", "IsX, StoreOne"),
        attempt("S2", "w", "Cell::set", "relaxed", "IsY, StoreOne"),
        attempt("L3", "c", "Core::read3", "relaxed", "ReadsX3, Read3"),
        attempt("Ad", "w", "Cell::add", "acq_rel", "AddX, AddOne"),
        attempt("Lx", "c", "Core::read2", "relaxed", "ReadsX2, Read2"),
        attempt("Ly", "c", "Core::read1", "relaxed", "ReadsY1, Read1"),
    );
    let case = Case::new(&(contracts() + &protocol("SB", &run)));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let accesses = case.accesses(&tso);
    assert!(classes(&accesses, "Both/left/L/Ad").contains(&(AccessClass::Rmw, name("x", "v"))));
    let system = case.system(&tso, Tso::default()).expect("builds");
    let next = |state: &ProtocolState<Tso>, node: &str| {
        system
            .successors(state, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| transition.node() == Some(node))
            .map(|(_, next)| next)
    };
    let flush = |state: &ProtocolState<Tso>| {
        system
            .successors(state, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| transition.memory_step().is_some())
            .map(|(_, next)| next)
            .expect("a flush")
    };
    let forked = next(
        &system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .expect("initial states settle")[0],
        "Both",
    )
    .expect("fork");
    let stored = next(
        &next(&forked, "Both/left/L/S1").expect("S1"),
        "Both/left/L/S2",
    )
    .expect("S2");
    assert_eq!(
        buffers(&stored)["left"],
        vec![("x".to_owned(), 1), ("y".to_owned(), 1)]
    );
    let flushed = flush(&stored);
    assert_eq!(
        (
            field(flushed.model(), "cells", "x", "v"),
            field(flushed.model(), "cells", "y", "v")
        ),
        (1, 0)
    );
    let own = next(&stored, "Both/left/L/L3").expect("L3");
    assert_eq!(field(own.model(), "cores", "core", "r3"), 1);
    let other = next(&stored, "Both/right/R/Lx").expect("Lx");
    assert_eq!(field(other.model(), "cores", "core", "r2"), 0);
    // At `Ad` with the buffer full, the locked access waits for both flushes.
    assert!(next(&own, "Both/left/L/Ad").is_none());
    let once = flush(&own);
    assert!(next(&once, "Both/left/L/Ad").is_none());
    let twice = flush(&once);
    assert!(next(&twice, "Both/left/L/Ad").is_some());
}

/// TC-666 step 4 (FR-221-AC-4's buffer half): in `SB` under `tso`, `join`
/// is not enabled while a branch buffer is non-empty, and every joined
/// state has no buffer.
#[trace("TC-666")]
#[test]
fn the_join_waits_for_empty_buffers() {
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let system = case
        .system(&[select("SB::Both", MemoryModelName::Tso)], Tso::default())
        .expect("builds");
    let reached = reachable(&system);
    for state in &reached {
        let joins = state
            .steps
            .iter()
            .any(|(transition, _)| transition.kind() == StepKind::Join);
        let buffered = state.state.memory().threads().any(|thread| {
            !state
                .state
                .memory()
                .buffer(thread)
                .unwrap_or_default()
                .is_empty()
        });
        assert!(!(joins && buffered));
        let threads = system.threads(&state.state).expect("threads");
        if threads.iter().all(|thread| thread.path.steps.is_empty()) {
            assert_eq!(state.state.memory().threads().count(), 0);
        }
    }
}

/// FR-225 (TC-670 steps 2 and 3): `SB` under `tso` with `max_store_buffer`
/// 1 still settles `refuted`; two stores in one branch beside their loads,
/// with the deadlock-freedom item, settle V-6 `MemoryBoundReached` under
/// `max_store_buffer` 1, naming the member and its value, and `proved`
/// under the default 4 with the bound not reached.
#[trace("TC-670")]
#[test]
fn a_store_buffer_bound_cuts_stores_and_settles_memory_bound_reached() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let sb = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    assert!(matches!(
        sb.claim(&tso, Some(1)),
        ModelCheckOutcome::Violated { .. }
    ));

    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        attempt("S1", "w", "Cell::set", "relaxed", "IsX, StoreOne"),
        attempt("S2", "w", "Cell::set", "relaxed", "IsY, StoreOne"),
        attempt("Lx", "c", "Core::read2", "relaxed", "ReadsX2, Read2"),
        attempt("Ly", "c", "Core::read1", "relaxed", "ReadsY1, Read1"),
    );
    let two = Case::new(&(contracts() + &protocol("SB", &run) + NO_BOTH_ZERO));
    let bounded = two.check(&tso, ModelCheckItem::DeadlockFreedom, Some(1));
    let ModelCheckOutcome::Memory {
        cause: MemoryCause::BoundReached { bound, states },
        ..
    } = &bounded
    else {
        panic!("{bounded:?}");
    };
    assert_eq!(
        *bound,
        MemoryBound {
            member: MemoryBoundMember::MaxStoreBuffer,
            value: 1
        }
    );
    assert!(*states >= 1);
    let (bound, states) = (*bound, *states);
    let record = two.settle(&tso, bounded, true, Some(1), &mut output_owner);
    assert!(matches!(record.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::MemoryBoundReached {
            bound: actual_bound, states: actual_states,
        }) if *actual_bound == bound && *actual_states == states
    ));
    assert!(matches!(
        two.check(&tso, ModelCheckItem::DeadlockFreedom, None),
        ModelCheckOutcome::Holds { .. }
    ));
}

/// FR-229-AC-5 (TC-674 step 5): every terminal state of `SB` under `tso`
/// has empty buffers, and its deadlock-freedom item settles `proved`.
#[trace("TC-674", "FR-229-AC-5")]
#[test]
fn every_terminal_state_under_tso_has_empty_buffers() {
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let system = case.system(&tso, Tso::default()).expect("builds");
    let reached = reachable(&system);
    let terminal: Vec<&Reached<Tso>> = reached
        .iter()
        .filter(|state| state.steps.is_empty())
        .collect();
    assert!(!terminal.is_empty());
    for state in terminal {
        assert!(state.state.memory().threads().all(|thread| {
            state
                .state
                .memory()
                .buffer(thread)
                .unwrap_or_default()
                .is_empty()
        }));
    }
    assert!(matches!(
        case.check(&tso, ModelCheckItem::DeadlockFreedom, None),
        ModelCheckOutcome::Holds { .. }
    ));
}

/// TC-674 steps 1 and 2 (FR-229-AC-1 and AC-2, `sc` and `tso`): under
/// `tso` the memory member after `Sx` maps `left`'s store buffer to
/// `[x := 1]` and `right`'s to the empty sequence, and is empty in every
/// joined state; under `sc` it is empty at every state. After `Sx` alone
/// memory still holds `x = 0`, and `flush(left)` writes it.
#[trace("TC-674")]
#[test]
fn the_memory_member_holds_the_buffers_while_the_parallel_is_active() {
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let system = case.system(&tso, Tso::default()).expect("builds");
    let next = |state: &ProtocolState<Tso>, pick: &dyn Fn(&ProtocolTransition) -> bool| {
        system
            .successors(state, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| pick(transition))
            .map(|(_, next)| next)
            .expect("enabled")
    };
    let forked = next(
        &system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .expect("initial states settle")[0],
        &|transition| transition.kind() == StepKind::Fork,
    );
    let stored = next(&forked, &|transition| {
        transition.node() == Some("Both/left/L/Sx")
    });
    let member = memory_member(&system, &stored);
    assert_eq!(member["type"], json!("map"));
    let entries = member["entries"].as_array().expect("entries");
    assert_eq!(entries.len(), 2);
    let mut lengths = BTreeMap::new();
    for entry in entries {
        let key = &entry["key"];
        assert_eq!(key["type"], json!("store-buffer"));
        let label = key["thread"]["steps"][0]["branch"]
            .as_str()
            .expect("a branch")
            .to_owned();
        let elements = entry["value"]["elements"].as_array().expect("a sequence");
        lengths.insert(label, elements.len());
    }
    assert_eq!(
        lengths,
        BTreeMap::from([("left".to_owned(), 1), ("right".to_owned(), 0)])
    );
    assert_eq!(field(stored.model(), "cells", "x", "v"), 0);
    let flushed = next(&stored, &|transition| {
        transition
            .memory_step()
            .is_some_and(|step| step.thread == branch("left") && step.step == "flush")
    });
    assert_eq!(field(flushed.model(), "cells", "x", "v"), 1);
    for state in reachable(&system) {
        let threads = system.threads(&state.state).expect("threads");
        if threads.iter().all(|thread| thread.path.steps.is_empty()) {
            assert_eq!(
                memory_member(&system, &state.state),
                json!({"entries": [], "type": "map"})
            );
        }
    }
    let sc = case.system(&[], Sc).expect("builds");
    for state in reachable(&sc) {
        assert_eq!(
            memory_member(&sc, &state.state),
            json!({"entries": [], "type": "map"})
        );
    }
}

/// `always holds(not (c.v = 1))` over every cell.
const NEVER_ONE: &str = "temporal NeverOne using t0 over (c: M::Cell) clock \"model-steps\" \
     on origin { always holds(not (c.v = 1)) }\n";

/// [`NEVER_ONE`]'s atom, read from the bound cell at the state the engine
/// and replay hand the letters: the atom values (ADR-025 MS-2).
struct NeverOne;

impl ModelLetters for NeverOne {
    crate::units::unguarded!();

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(if field(state, "cells", &instance.key, "v") == 1 {
            AtomReading::False
        } else {
            AtomReading::True
        })
    }
}

/// `always holds(not (k.r1 = 0))`: `left`'s register never reads 0.
const R1_NEVER_ZERO: &str = "temporal R1NeverZero using t0 over (k: M::Core) clock \
     \"model-steps\" on origin { always holds(not (k.r1 = 0)) }\n";

/// [`R1_NEVER_ZERO`]'s atom, read from the bound core's register.
struct R1NeverZero;

impl ModelLetters for R1NeverZero {
    crate::units::unguarded!();

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(if field(state, "cores", &instance.key, "r1") == 0 {
            AtomReading::False
        } else {
            AtomReading::True
        })
    }
}

/// FR-229-AC-2 (TC-674 step 2): under `tso`, the claims' `holds` atoms
/// are evaluated by EN-1 and replay at every position. `holds(x.v = 1)`
/// is false after a store alone and true only after its flush: the
/// shortest counterexample to `always holds(not (c.v = 1))` is a fork, a
/// store and the flush, whose position carries the `memory` anchor naming
/// the step, and it replays. `holds(c1.r = 0)` reads `left`'s register:
/// `always holds(not (k.r1 = 0))` is refuted right after `Ly`. A store's
/// position carries its operation's anchor and the fork's the `protocol`
/// anchor naming its node. A load of `x` by `left` whose precondition
/// requires `x.v = 1` is enabled after `Sx`, since `left` sees its own
/// buffered store; the same load by `right` is not, until `flush(left)`.
#[trace("TC-674", "FR-229-AC-2")]
#[test]
fn a_flush_is_a_position_with_a_memory_anchor_and_atoms_read_memory() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let system = case.system(&tso, Tso::default()).expect("builds");
    let step = |state: &ProtocolState<Tso>, pick: &dyn Fn(&ProtocolTransition) -> bool| {
        system
            .successors(state, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| pick(transition))
    };
    let (fork, forked) = step(
        &system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .expect("initial states settle")[0],
        &|transition| transition.kind() == StepKind::Fork,
    )
    .expect("the fork");
    assert_eq!(
        fork.anchor(),
        PositionAnchor::Protocol {
            step: StepKind::Fork,
            node: Some("Both"),
            channel: None,
        }
    );
    let (sx, _) = step(&forked, &|transition| {
        transition.node() == Some("Both/left/L/Sx")
    })
    .expect("Sx");
    assert!(
        matches!(sx.anchor(), PositionAnchor::Operation(operation)
            if operation.contains("\"ix://test/litmus/Cell/set\"")),
        "{:?}",
        sx.anchor()
    );
    // The claims' `holds` atoms, evaluated by EN-1 and replayed by FR-217
    // at every position of `SB` under `tso`: `holds(c.v = 1)` first holds
    // after `flush(left)` or `flush(right)`, never right after a store, so
    // the shortest counterexample to `always holds(not (c.v = 1))` ends
    // with the flush, whose position carries the `memory` anchor.
    let run = sb_run("", "release", "acquire");
    let never_one = Case::with_letters(
        &(contracts() + &protocol("SB", &run) + NEVER_ONE),
        &NeverOne,
    );
    let outcome = never_one.claim(&tso, None);
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("a flush makes c.v = 1: {outcome:?}");
    };
    let kinds: Vec<StepKind> = counterexample
        .prefix
        .iter()
        .map(|step| step.transition.kind())
        .collect();
    assert_eq!(
        kinds,
        [StepKind::Fork, StepKind::Attempt, StepKind::Memory],
        "{counterexample:?}"
    );
    let flush = &counterexample.prefix[2].transition;
    let stored = &counterexample.prefix[1].transition;
    let PositionAnchor::Memory(anchor) = flush.anchor() else {
        panic!("{:?}", flush.anchor());
    };
    let thread = stored.thread().expect("a store's thread").clone();
    assert_eq!(
        (anchor.model, anchor.step, &anchor.thread),
        (MemoryModelName::Tso, "flush", &thread)
    );
    let record = never_one.settle(&tso, outcome, false, None, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted, "{record:?}");
    // `holds(c1.r = 0)` reads `left`'s register: `always holds(not
    // (k.r1 = 0))` is refuted right after `left`'s `Ly` (after its `Sx`),
    // which loads `y`'s 0 into the register that starts at 3.
    let register = Case::with_letters(
        &(contracts() + &protocol("SB", &run) + R1_NEVER_ZERO),
        &R1NeverZero,
    );
    let outcome = register.claim(&tso, None);
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("Ly reads 0: {outcome:?}");
    };
    let nodes: Vec<Option<&str>> = counterexample
        .prefix
        .iter()
        .map(|step| step.transition.node())
        .collect();
    assert_eq!(
        nodes,
        [Some("Both"), Some("Both/left/L/Sx"), Some("Both/left/L/Ly")]
    );
    let record = register.settle(&tso, outcome, false, None, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted, "{record:?}");

    let sees = contracts()
        + "pre SeesX3 using v on M::Core::read3 { c.v = 1 }\n\
           pre SeesX4 using v on M::Core::read4 { c.v = 1 }\n";
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        store("Sx", "x", "StoreOne"),
        attempt(
            "L3",
            "c",
            "Core::read3",
            "relaxed",
            "ReadsX3, SeesX3, Read3"
        ),
        attempt(
            "L4",
            "c",
            "Core::read4",
            "relaxed",
            "ReadsX4, SeesX4, Read4"
        ),
        attempt("L0", "c", "Core::read2", "relaxed", "ReadsX2, Read2"),
    );
    let gated = Case::new(&(sees + &protocol("SB", &run)));
    let system = gated.system(&tso, Tso::default()).expect("builds");
    let step = |state: &ProtocolState<Tso>, pick: &dyn Fn(&ProtocolTransition) -> bool| {
        system
            .successors(state, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| pick(transition))
    };
    let node =
        |name: &'static str| move |transition: &ProtocolTransition| transition.node() == Some(name);
    let (_, forked) = step(
        &system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .expect("initial states settle")[0],
        &|transition| transition.kind() == StepKind::Fork,
    )
    .expect("the fork");
    assert!(step(&forked, &node("Both/right/R/L4")).is_none());
    let (_, stored) = step(&forked, &node("Both/left/L/Sx")).expect("Sx");
    assert!(step(&stored, &node("Both/left/L/L3")).is_some());
    assert!(step(&stored, &node("Both/right/R/L4")).is_none());
    let (_, flushed) =
        step(&stored, &|transition| transition.memory_step().is_some()).expect("flush(left)");
    assert!(step(&flushed, &node("Both/right/R/L4")).is_some());
}

/// TC-672 step 1 (FR-227-AC-1 but §10's step order, SR-12240 FND-008):
/// `SB`'s `tso` counterexample's subject names `SB::Both` resolved to
/// `tso`, and every step carries its post-state's memory component, both
/// buffers, equal to the component of the state the step reaches: empty
/// buffers after the fork and `left: [x := 1]`, `right: [y := 1]` at the
/// last position. It replays to `reproduced-with-evaluated-witness`; a
/// carried component that differs from the recomputed one refuses
/// `stale_dependency`/`content-mismatch` naming its step, and so do the
/// steps replayed under `sc`, at the fork, the first step whose post-state
/// differs. Over `sc` no step carries a component.
#[trace("TC-672")]
#[test]
fn a_tso_counterexample_replays_only_under_tso() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    assert_eq!(
        case.trace_subject(&tso).memory.model_of("SB::Both"),
        Some(MemoryModelName::Tso)
    );
    let outcome = case.claim(&tso, None);
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("{outcome:?}");
    };
    // Each carried component is the memory member of the state its step
    // reaches.
    let system = case.system(&tso, Tso::default()).expect("builds");
    let mut state = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle")
        .remove(0);
    let mut carried = Vec::new();
    for step in &counterexample.prefix {
        state = system
            .successors(&state, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| *transition == step.transition)
            .map(|(_, next)| next)
            .expect("the step is enabled");
        let component = step
            .transition
            .memory_component()
            .expect("a step over a weak parallel carries its memory component");
        let text: Json = serde_json::from_str(component.as_str()).expect("JSON");
        assert_eq!(text, memory_member(&system, &state));

        carried.push(buffers(&state));
    }
    let empty = BTreeMap::from([("left".to_owned(), vec![]), ("right".to_owned(), vec![])]);
    assert_eq!(carried.first(), Some(&empty));
    assert_eq!(
        carried.last(),
        Some(&BTreeMap::from([
            ("left".to_owned(), vec![("x".to_owned(), 1)]),
            ("right".to_owned(), vec![("y".to_owned(), 1)]),
        ]))
    );
    // A carried component that is not the recomputed one is refused.
    let mut forged = counterexample.as_ref().fixture_copy();
    let first = forged.prefix[0].transition.memory_component().cloned();
    forged.prefix[2].transition = forged.prefix[2].transition.clone().carrying_memory(first);
    let Err(ReplayRefusal::ModelTrace(refusal)) = case.replay(&tso, forged) else {
        panic!("a forged memory component refuses");
    };
    assert!(
        matches!(*refusal, ModelTraceRefusal::MemoryComponent { step: 2, .. }),
        "{refusal:?}"
    );
    assert_eq!(
        (refusal.code().as_str(), refusal.cause()),
        ("stale_dependency", "content-mismatch")
    );
    let mut missing = counterexample.as_ref().fixture_copy();
    missing.prefix[1].transition = missing.prefix[1].transition.clone().carrying_memory(None);
    let Err(ReplayRefusal::ModelTrace(refusal)) = case.replay(&tso, missing) else {
        panic!("a missing memory component refuses");
    };
    assert!(
        matches!(*refusal, ModelTraceRefusal::MemoryComponent { step: 1, .. }),
        "{refusal:?}"
    );
    // Over `sc` no step carries a memory component.
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        store("S1", "x", "StoreOne"),
        load("Lx", "x", 2),
        load("Ly", "y", 1),
    );
    let sc = Case::new(&(contracts() + &protocol("SB", &run) + NO_BOTH_ZERO));
    let ModelCheckOutcome::Violated {
        counterexample: under_sc,
        ..
    } = sc.claim(&[], None)
    else {
        panic!("both loads read 0 under sc");
    };
    assert!(under_sc
        .prefix
        .iter()
        .all(|step| step.transition.memory_component().is_none()));
    // An `sc` step that carries a component, its post-state key right,
    // is refused on the component alone.
    let mut forged_sc = under_sc.as_ref().fixture_copy();
    forged_sc.prefix[1].transition =
        forged_sc.prefix[1]
            .transition
            .clone()
            .carrying_memory(Some(CarriedComponent::from_text(
                r#"{"entries":[],"type":"map"}"#,
            )));
    let Err(ReplayRefusal::ModelTrace(refusal)) = sc.replay(&[], forged_sc) else {
        panic!("a component on an sc step refuses");
    };
    assert!(
        matches!(
            &*refusal,
            ModelTraceRefusal::MemoryComponent {
                step: 1,
                recorded: Some(_),
                replayed: None,
            }
        ),
        "{refusal:?}"
    );
    assert!(sc.replay(&[], under_sc.as_ref().fixture_copy()).is_ok());
    let record = case.settle(
        &tso,
        ModelCheckOutcome::Violated {
            counterexample: Box::new(counterexample.as_ref().fixture_copy()),
            stats: Default::default(),
        },
        false,
        None,
        &mut output_owner,
    );
    assert_eq!(record.label(), ResultLabel::Refuted, "{record:?}");
    let replayed = case
        .replay(&tso, counterexample.as_ref().fixture_copy())
        .expect("replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
    let Err(ReplayRefusal::ModelTrace(refusal)) =
        case.replay(&[], counterexample.as_ref().fixture_copy())
    else {
        panic!("replaying under sc refuses");
    };
    assert!(
        matches!(*refusal, ModelTraceRefusal::PostState { step: 0, .. }),
        "{refusal:?}"
    );
    assert_eq!(
        (refusal.code().as_str(), refusal.cause()),
        ("stale_dependency", "content-mismatch"),
        "{refusal:?}"
    );
}

/// SR-12240 FND-010 (FR-225, ADR-025 MB-4; TC-670): a run that cut a store
/// and found a counterexample settles `refuted` and states its bound as
/// reached; under the default bound, which cuts nothing, the same claim's
/// record states it not reached.
#[trace("TC-670")]
#[test]
fn a_refuted_run_that_cut_a_store_states_its_bound_reached() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        store("S1", "x", "StoreOne"),
        store("S2", "y", "StoreOne"),
        load("Lx", "x", 2),
        load("Ly", "y", 1),
    );
    let two = Case::new(&(contracts() + &protocol("SB", &run) + NO_BOTH_ZERO));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let bound = |value| MemoryBound {
        member: MemoryBoundMember::MaxStoreBuffer,
        value,
    };
    for (max_store_buffer, value, reached) in [(Some(1), 1, true), (None, 4, false)] {
        let outcome = two.claim(&tso, max_store_buffer);
        let ModelCheckOutcome::Violated { stats, .. } = &outcome else {
            panic!("both loads read 0: {outcome:?}");
        };
        assert_eq!(stats.bound_limited > 0, reached, "{stats:?}");
        let record = two.settle(&tso, outcome, false, max_store_buffer, &mut output_owner);
        assert_eq!(record.label(), ResultLabel::Refuted, "{record:?}");
        assert_eq!(
            record.memory_bound(),
            Some(StatedMemoryBound {
                bound: bound(value),
                reached,
            })
        );
    }
}

/// The claim `always holds(x.v <= 1)` over stores of 1: no state breaks it.
static NEVER_BROKEN: Forbid = Forbid(|_, _| false);

/// The authored claim [`NEVER_BROKEN`] stands for: no register leaves its range.
const NEVER_BROKEN_CLAIM: &str = "temporal NeverBroken using t0 over (k: M::Core) clock \
     \"model-steps\" on origin { always holds(k.r1 <= 3) }\n";

/// FR-225-AC-2 (TC-670 step 2): a branch that stores to `x`, `y` and `z` in
/// sequence with no fence, beside a branch that loads all three, under
/// `tso` with a claim no state breaks. With `max_store_buffer` 2 the run
/// settles V-6 `MemoryBoundReached` naming `max_store_buffer` 2, with at
/// least one bound-limited state; with 3 it settles V-1 and states the bound
/// as not reached. `x` is `x.v`, `y` is `x.w` and `z` is `y.v`.
#[trace("TC-670", "FR-225-AC-2")]
#[test]
fn three_unfenced_stores_are_cut_at_bound_two_and_whole_at_bound_three() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} {} {} }} \
         branch right sequence R {{ {} {} {} }} }} join all [left, right];",
        attempt("Sx", "w", "Cell::set", "relaxed", "IsX, StoreOne"),
        attempt("Sy", "w", "Cell::setw", "relaxed", "IsXw, FlagOne"),
        attempt("Sz", "w", "Cell::set", "relaxed", "IsY, StoreOne"),
        attempt("Lx", "c", "Core::read1", "relaxed", "ReadsX1, Read1"),
        attempt("Ly", "c", "Core::read2", "relaxed", "ReadsX2, ReadFlag2"),
        attempt("Lz", "c", "Core::read3", "relaxed", "ReadsY3, Read3"),
    );
    let case = Case::with_letters(
        &(contracts() + &protocol("SB", &run) + NEVER_BROKEN_CLAIM),
        &NEVER_BROKEN,
    );
    let tso = [select("SB::Both", MemoryModelName::Tso)];

    let cut = case.claim(&tso, Some(2));
    let ModelCheckOutcome::Memory {
        cause: MemoryCause::BoundReached { bound, states },
        ..
    } = &cut
    else {
        panic!("{cut:?}");
    };
    assert_eq!(
        *bound,
        MemoryBound {
            member: MemoryBoundMember::MaxStoreBuffer,
            value: 2
        }
    );
    assert!(*states >= 1, "{states}");

    let whole = case.claim(&tso, Some(3));
    assert!(
        matches!(whole, ModelCheckOutcome::Holds { .. }),
        "{whole:?}"
    );
    let record = case.settle(&tso, whole, false, Some(3), &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");
    assert_eq!(
        record.memory_bound(),
        Some(StatedMemoryBound {
            bound: MemoryBound {
                member: MemoryBoundMember::MaxStoreBuffer,
                value: 3
            },
            reached: false,
        })
    );
}

/// FR-225-AC-4: with `Zero` and a TSO store buffer of two, a state whose only
/// enabled step is the third store is a constraint boundary, not a deadlock;
/// it contributes no stutter successor.
#[trace("TC-670", "FR-225-AC-4")]
#[test]
fn third_store_at_the_tso_bound_is_not_a_deadlock_or_stutter() {
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} {} {} }} \
         branch right sequence R {{ {} {} {} }} }} join all [left, right];",
        attempt("Sx", "w", "Cell::set", "release", "IsX, StoreOne"),
        attempt("Sy", "w", "Cell::setw", "release", "IsXw, FlagOne"),
        attempt("Sz", "w", "Cell::set", "release", "IsY, StoreOne"),
        attempt("Lx", "c", "Core::read1", "acquire", "ReadsX1, Read1"),
        attempt("Ly", "c", "Core::read2", "acquire", "ReadsX2, ReadFlag2"),
        attempt("Lz", "c", "Core::read3", "acquire", "ReadsY3, Read3"),
    );
    let body = format!(
        "{}constraint Zero using v on M::Cell at current {{ self.v <= 0 }}\n",
        sb_unit(&run)
    );
    let case = Case::with_three_cells(&body);
    let selection = [select("SB::Both", MemoryModelName::Tso)];
    let request = ProtocolCheckRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        workers: 1,
        temporal_clock_selections: case.temporal_clock_selections(),
        subject: case.subject(&selection),
        item: ModelCheckItem::DeadlockFreedom,
        constraint: Some("Zero"),
        max_depth: None,
        max_store_buffer: Some(2),
        max_messages: None,
        max_live_instances: None,
        limits: ModelCheckLimits::default(),
        ignore_memory_constraints: false,
    };
    let outcome =
        check_protocol(request, &mut TestRoot::new().exec()).expect("the protocol admits");
    let ModelCheckOutcome::Reduction {
        cause: fsl_replay::ReductionCause::ConstraintReached { boundary_states },
        stats,
    } = outcome
    else {
        panic!("the third-store boundary is not a deadlock: {outcome:?}");
    };
    assert_eq!(boundary_states, 8);
    assert!(stats.bound_limited > 0, "{stats:?}");
    assert_eq!(stats.stutter_edges, 0, "{stats:?}");
}

/// A protocol system under `Sc` refuses a subject that resolves a
/// `parallel` to `tso`, and one under `Tso` refuses `ra`:
/// `unsupported_construct`/`not-yet-implemented`.
#[trace("TC-666")]
#[test]
fn a_memory_model_refuses_a_resolved_model_it_does_not_implement() {
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    for (selection, refused) in [
        (
            MemoryModelName::Tso,
            case.system(&[select("SB::Both", MemoryModelName::Tso)], Sc)
                .err(),
        ),
        (
            MemoryModelName::Ra,
            case.system(&[select("SB::Both", MemoryModelName::Ra)], Tso::default())
                .err(),
        ),
    ] {
        let refusal = refused.unwrap_or_else(|| panic!("{selection:?} refuses"));
        assert_eq!(
            (refusal.code().as_str(), refusal.cause()),
            ("unsupported_construct", "not-yet-implemented")
        );
    }
}

/// Asserts that `refusal` is construction's stop on `max_candidates`, with
/// FR-120's resource stop code, and that the item over the same subject
/// settles FR-126's `Stopped{ResourceExhausted, {MaxCandidates, bound}}`, an
/// incomplete record naming `expansion.max_candidates`, not a refusal and
/// not a broken invariant.
fn assert_candidate_stop(
    case: &Case,
    selection: &[MemorySelection],
    refusal: Option<ProtocolRefusal>,
    bound: u64,
    absent: usize,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    let refusal = refusal.expect("the bound stops construction");
    let ProtocolRefusal::Stopped(stop) = &refusal else {
        panic!("{refusal:?}");
    };
    assert_eq!(stop.setting, Some(ModelCheckLimit::MaxCandidates.setting()));
    assert_eq!(
        (refusal.code().as_str(), refusal.cause()),
        ("resource_exhausted", "insufficient-next-charge")
    );
    let record = case.deadlock_within(selection, bound, absent, output_owner, |outcome| {
        let ModelCheckOutcome::Stopped { stop, stats } = outcome else {
            panic!("{outcome:?}");
        };
        assert_eq!(stop.setting, Some(ModelCheckLimit::MaxCandidates.setting()));
        assert_eq!(stop.bound, Some(bound));
        assert_eq!(stats.product_states, 0);
    });
    assert!(matches!(record.value().native_value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxCandidates.setting())
                && stop.bound == Some(bound)
    ));
    assert_eq!(
        ModelCheckLimit::MaxCandidates.setting(),
        "expansion.max_candidates"
    );
}

/// EN-1's enabled classification of `SB`'s attempts over the initial state
/// expands their applications under the subject's `max_candidates`: a bound
/// it reaches stops construction with FR-120's resource stop, and the item
/// settles FR-126's `Stopped` naming `MaxCandidates` and the bound, under
/// `tso` and `ra`; the default bound builds.
#[trace("TC-665", "FR-220-AC-16")]
#[test]
fn a_candidate_bound_reached_while_classifying_is_a_resource_stop() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let ra = [select("SB::Both", MemoryModelName::Ra)];
    assert_candidate_stop(
        &case,
        &tso,
        case.system_within(&tso, Tso::default(), 0, 0).err(),
        0,
        0,
        &mut output_owner,
    );
    assert_candidate_stop(
        &case,
        &ra,
        case.system_within(&ra, Ra::default(), 0, 0).err(),
        0,
        0,
        &mut output_owner,
    );
    assert!(case.system(&tso, Tso::default()).is_ok());
    assert!(case.system(&ra, Ra::default()).is_ok());
}

/// EN-1's potential classification lists every attempt identity, of held
/// and of absent universe receivers, under the same bound. With ten `Cell`
/// keys the initial state does not hold, a bound of 6 fits the enabled
/// applications (the same subject without them builds) but not the twelve
/// potential identities of `Cell::set`: construction stops on the bound and
/// the item settles FR-126's `Stopped{ResourceExhausted, {MaxCandidates,
/// 6}}`, under `tso` and `ra`; a bound of 12 builds.
#[trace("TC-665", "FR-220-AC-16")]
#[test]
fn a_candidate_bound_reached_listing_potential_identities_is_a_resource_stop() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    const ABSENT: usize = 10;
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let ra = [select("SB::Both", MemoryModelName::Ra)];
    assert!(case.system_within(&tso, Tso::default(), 6, 0).is_ok());
    assert!(case.system_within(&ra, Ra::default(), 6, 0).is_ok());
    assert_candidate_stop(
        &case,
        &tso,
        case.system_within(&tso, Tso::default(), 6, ABSENT).err(),
        6,
        ABSENT,
        &mut output_owner,
    );
    assert_candidate_stop(
        &case,
        &ra,
        case.system_within(&ra, Ra::default(), 6, ABSENT).err(),
        6,
        ABSENT,
        &mut output_owner,
    );
    assert!(case.system_within(&tso, Tso::default(), 12, ABSENT).is_ok());
    assert!(case.system_within(&ra, Ra::default(), 12, ABSENT).is_ok());
}

/// A claim's one atom over the bound core's registers: the weak outcome
/// `0` of a litmus test does not hold.
pub(crate) struct Forbid(pub(crate) fn(&ModelSimState, &str) -> bool);

impl ModelLetters for Forbid {
    crate::units::unguarded!();

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(if (self.0)(state, &instance.key) {
            AtomReading::False
        } else {
            AtomReading::True
        })
    }
}

/// Register `name` of the core `key`.
pub(crate) fn register(state: &ModelSimState, key: &str, name: &str) -> i64 {
    field(state, "cores", key, name)
}

/// MP: `r1 = 1` (saw `y := 1`) and `r2 = 0` (missed the earlier `x := 1`).
fn message_passing(state: &ModelSimState, key: &str) -> bool {
    register(state, key, "r1") == 1 && register(state, key, "r2") == 0
}

/// LB: each load saw the other thread's later store.
fn load_buffering(state: &ModelSimState, key: &str) -> bool {
    register(state, key, "r1") == 1 && register(state, key, "r2") == 1
}

/// IRIW: the two readers saw the two independent stores in opposite orders.
fn independent_reads(state: &ModelSimState, key: &str) -> bool {
    register(state, key, "r1") == 1
        && register(state, key, "r2") == 0
        && register(state, key, "r3") == 1
        && register(state, key, "r4") == 0
}

/// 2+2W: after the join, memory holds each location's first store.
fn two_plus_two_writes(state: &ModelSimState, key: &str) -> bool {
    register(state, key, "r1") == 1 && register(state, key, "r2") == 1
}

/// CoRR: a later load of `x` read an older value than an earlier one.
fn coherent_reads(state: &ModelSimState, key: &str) -> bool {
    register(state, key, "r1") == 1 && register(state, key, "r2") == 0
}

/// The authored claim whose only violation is `weak`. The checker reads the
/// package's own clause (FR-338-AC-1), not the letters a test hands the
/// search, so a claim checked with a hand-written [`Forbid`] must say the
/// same thing as its letters.
pub(crate) fn claim_never(weak: &str) -> String {
    format!(
        "temporal NeverWeak using t0 over (k: M::Core) clock \"model-steps\" \
         on origin {{ always holds(not ({weak})) }}\n"
    )
}

/// The weak outcome of the litmus test `name` of [`forbidden_litmus`], as the
/// condition its [`Forbid`] letters read.
pub(crate) fn weak_outcome(name: &str) -> &'static str {
    match name {
        "MP" | "CoRR" => "k.r1 = 1 and k.r2 = 0",
        "LB" | "2+2W" => "k.r1 = 1 and k.r2 = 1",
        "IRIW" => "k.r1 = 1 and k.r2 = 0 and k.r3 = 1 and k.r4 = 0",
        other => panic!("no weak outcome for {other}"),
    }
}

pub(crate) static MP: Forbid = Forbid(message_passing);
pub(crate) static LB: Forbid = Forbid(load_buffering);
pub(crate) static IRIW: Forbid = Forbid(independent_reads);
pub(crate) static TWO_PLUS_TWO_W: Forbid = Forbid(two_plus_two_writes);
pub(crate) static CORR: Forbid = Forbid(coherent_reads);

/// A litmus `parallel Both` with `branches` (label, control), inside
/// `sequence Main` and followed by `after`.
pub(crate) fn litmus_run(branches: &[(&str, String)], after: &str) -> String {
    let labels: Vec<&str> = branches.iter().map(|(label, _)| *label).collect();
    let bodies: String = branches
        .iter()
        .map(|(label, body)| format!("branch {label} {body} "))
        .collect();
    format!(
        "sequence Main {{ parallel Both {{ {bodies}}} join all [{}]; {after} }}",
        labels.join(", ")
    )
}

/// ADR-025 §3.3's litmus tests whose weak outcome `tso` forbids, each with
/// its claim's letters.
fn forbidden_litmus() -> Vec<(&'static str, String, &'static Forbid)> {
    vec![
        (
            "MP",
            litmus_run(
                &[
                    (
                        "a",
                        steps(
                            "A",
                            &[store("Sx", "x", "StoreOne"), store("Sy", "y", "StoreOne")],
                        ),
                    ),
                    ("b", steps("B", &[load("Ly", "y", 1), load("Lx", "x", 2)])),
                ],
                "",
            ),
            &MP,
        ),
        (
            "LB",
            litmus_run(
                &[
                    (
                        "a",
                        steps("A", &[load("Lx", "x", 1), store("Sy", "y", "StoreOne")]),
                    ),
                    (
                        "b",
                        steps("B", &[load("Ly", "y", 2), store("Sx", "x", "StoreOne")]),
                    ),
                ],
                "",
            ),
            &LB,
        ),
        (
            "IRIW",
            litmus_run(
                &[
                    ("a", store("Sx", "x", "StoreOne")),
                    ("b", store("Sy", "y", "StoreOne")),
                    ("c", steps("C", &[load("L1", "x", 1), load("L2", "y", 2)])),
                    ("d", steps("D", &[load("L3", "y", 3), load("L4", "x", 4)])),
                ],
                "",
            ),
            &IRIW,
        ),
        (
            "2+2W",
            litmus_run(
                &[
                    (
                        "a",
                        steps(
                            "A",
                            &[store("Sx1", "x", "StoreOne"), store("Sy2", "y", "StoreTwo")],
                        ),
                    ),
                    (
                        "b",
                        steps(
                            "B",
                            &[store("Sy1", "y", "StoreOne"), store("Sx2", "x", "StoreTwo")],
                        ),
                    ),
                ],
                &(load_ordered("Fx", "x", 1, "") + &load_ordered("Fy", "y", 2, "")),
            ),
            &TWO_PLUS_TWO_W,
        ),
        (
            "CoRR",
            litmus_run(
                &[
                    ("a", store("Sx", "x", "StoreOne")),
                    ("b", steps("B", &[load("L1", "x", 1), load("L2", "x", 2)])),
                ],
                "",
            ),
            &CORR,
        ),
    ]
}

/// The core's registers at every terminal state of `system`.
pub(crate) fn outcomes<M: Explored>(system: &ProtocolSystem<'_, M>) -> BTreeSet<Vec<i64>> {
    reachable(system)
        .iter()
        .filter(|state| state.steps.is_empty())
        .map(|state| {
            ["r1", "r2", "r3", "r4"]
                .iter()
                .map(|name| register(state.state.model(), "core", name))
                .collect()
        })
        .collect()
}

/// FR-221-AC-4's litmus half (TC-666): under `tso`, the message-passing,
/// load-buffering, IRIW, 2+2W and CoRR tests each settle `proved`: the
/// weak outcome is unreachable, and the terminal outcomes are exactly the
/// `sc` ones. Each `tso` record states `max_store_buffer` 4, not reached;
/// the `sc` record states no memory bound.
#[trace("TC-666", "FR-221-AC-4")]
#[test]
fn tso_forbids_the_weak_outcomes_of_mp_lb_iriw_2_2w_and_corr() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let tso = [select("SB::Main::Both", MemoryModelName::Tso)];
    for (name, run, letters) in forbidden_litmus() {
        let case = Case::with_letters(
            &(contracts() + &protocol("SB", &run) + &claim_never(weak_outcome(name))),
            letters,
        );
        let under_tso = outcomes(&case.system(&tso, Tso::default()).expect("builds"));
        let under_sc = outcomes(&case.system(&[], Sc).expect("builds"));
        assert!(under_sc.len() > 1, "{name}: {under_sc:?}");
        assert_eq!(under_tso, under_sc, "{name}");
        let outcome = case.claim(&tso, None);
        assert!(
            matches!(outcome, ModelCheckOutcome::Holds { .. }),
            "{name}: {outcome:?}"
        );
        let record = case.settle(&tso, outcome, false, None, &mut output_owner);
        assert_eq!(record.label(), ResultLabel::Proved, "{name}: {record:?}");
        assert_eq!(
            record.memory_bound(),
            Some(StatedMemoryBound {
                bound: MemoryBound {
                    member: MemoryBoundMember::MaxStoreBuffer,
                    value: 4,
                },
                reached: false,
            }),
            "{name}"
        );
        let sc = case.settle(&[], case.claim(&[], None), false, None, &mut output_owner);
        assert_eq!(sc.label(), ResultLabel::Proved, "{name}: {sc:?}");
        assert_eq!(sc.memory_bound(), None, "{name}");
    }
}

/// A `send` after a store, beside a branch that receives it and then
/// loads the stored location, with a third branch independent of the queue.
/// Each delivery premise bounds the number of fresh delivery identities.
fn send_unit(delivery: &str) -> String {
    let run = format!(
        "parallel Both {{ branch s sequence Sender {{ {} send Tx via ch as (tx: Boolean) {{ tx }}; }} \
         branch r sequence Recv {{ receive Rx via ch of s::Sender::Tx as (rx: Boolean) {{ true }}; {} }} \
         branch marker event Mark by c as (marked: Boolean) {{ marked }}; }} \
         join all [s, r, marker];",
        store("Sx", "x", "StoreOne"),
        load("Lx", "x", 2),
    );
    let channel = format!(
        "channel ch from w to w carries Boolean \
         ordering unordered delivery {delivery} capacity 2 overflow block;"
    );
    contracts() + &protocol_with("SB", &channel, &run) + NO_BOTH_ZERO
}

/// FR-221-AC-4's `send` half (TC-666): a `send` by a thread whose buffer
/// is not empty is not enabled; once its store is flushed, it is.
#[trace("TC-666", "FR-221-AC-4")]
#[test]
fn a_send_waits_for_its_threads_buffer() {
    let case = Case::new(&send_unit("at-least-once"));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let system = case.system(&tso, Tso::default()).expect("builds");
    let reached = reachable(&system);
    let sender = ThreadPath::root(0).child("Both", "s", 0);
    let mut waited = 0;
    for state in &reached {
        let buffered = !state
            .state
            .memory()
            .buffer(&sender)
            .unwrap_or_default()
            .is_empty();
        let sends = state
            .steps
            .iter()
            .any(|(transition, _)| transition.kind() == StepKind::Send);
        assert!(!(buffered && sends));
        let rests_at_send = system
            .threads(&state.state)
            .expect("threads")
            .iter()
            .any(|thread| {
                thread.path == sender
                    && thread.rest_point.node.as_deref() == Some("Both/s/Sender/Tx")
            });
        if buffered && rests_at_send {
            waited += 1;
            let flushed = state
                .steps
                .iter()
                .find(|(transition, _)| transition.memory_step().is_some())
                .map(|(_, next)| *next)
                .expect("a flush");
            let after = &reached[flushed];
            assert!(after
                .steps
                .iter()
                .any(|(transition, _)| transition.kind() == StepKind::Send));
        }
    }
    assert!(waited > 0);
}

/// ADR-025 MR-1 and MR-2 under `tso`: from `SB` after `Sx`, the plain store
/// `Sx` writes `left`'s buffer and not `x`'s memory value, so it is
/// invisible to an atom that reads `x`; `flush(left)` reads and writes the
/// buffer and writes `x`, so it is visible; `Ly` reads `left`'s buffer and
/// `y`, and is independent of `Sy`; `flush(left)` and `Lx` are dependent
/// through `mem(x)` (FR-229-AC-4's `tso` half); `join` is enabled by both
/// buffers.
#[trace("TC-666")]
#[trace("FR-259-AC-6", "FR-259-AC-7")]
#[test]
fn tso_steps_carry_store_buffer_footprints() {
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let system = case.system(&tso, Tso::default()).expect("builds");
    let shared = |key: &str| {
        system
            .weak_accesses()
            .shared()
            .iter()
            .find(|location| {
                system
                    .weak_accesses()
                    .cell(location)
                    .is_some_and(|cell| cell.key == key)
            })
            .cloned()
            .expect("a shared location")
    };
    let (x, y) = (shared("x"), shared("y"));
    let buffer = |label: &str| Location::Protocol(ProtocolLocation::Buffer(branch(label)));
    let step_from = |state: &ProtocolState<Tso>, pick: &dyn Fn(&ProtocolTransition) -> bool| {
        system
            .successors(state, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| pick(transition))
            .expect("enabled")
    };
    let (_, forked) = step_from(
        &system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .expect("initial states settle")[0],
        &|transition| transition.kind() == StepKind::Fork,
    );
    let (sx, stored) = step_from(&forked, &|transition| {
        transition.node() == Some("Both/left/L/Sx")
    });
    let reported = system
        .reported_with_identity(
            sx.clone(),
            &stored,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .expect("stored weak step reports");
    let component = reported
        .memory_component()
        .expect("weak step carries actual memory");
    let text: Json = serde_json::from_str(component.as_str()).expect("component JSON");
    assert_eq!(text, memory_member(&system, &stored));
    use filament_semantic_value::identity_limits::IdentityLimits;
    let exact = u64::try_from(component.as_str().len()).expect("complete carried memory length");
    for bound in [exact, IdentityLimits::default().input_bytes, u64::MAX] {
        let reported = system
            .reported_with_identity(sx.clone(), &stored, IdentityLimits { input_bytes: bound })
            .expect("complete carried memory fits");
        assert_eq!(reported.memory_component(), Some(component));
    }
    for bound in [0, exact - 1] {
        let denied = system.reported_with_identity(
            sx.clone(),
            &stored,
            IdentityLimits { input_bytes: bound },
        );
        let Err(fsl_eval::simulation::model::ModelKeyExpansionError::Key(
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(limit),
            ),
        )) = denied
        else {
            panic!("reported weak memory retains the selected identity byte refusal");
        };
        assert_eq!(limit.setting(), fsl_foundation::Setting::IdentityInputBytes);
        assert_eq!(limit.configured_bound(), bound);
        assert!(limit.actual() > u128::from(bound));
        if bound == exact - 1 {
            assert_eq!(limit.actual(), u128::from(exact));
        }
    }
    let store = system
        .footprint(&forked, &sx, &mut crate::route::TestRoot::new().exec())
        .expect("a footprint");
    assert!(store.writes.contains(&buffer("left")), "{store:?}");
    assert!(!store.writes.contains(&x), "{store:?}");
    assert!(store.enabling.contains(&buffer("left")), "{store:?}");
    let (flush, _) = step_from(&stored, &|transition| transition.memory_step().is_some());
    let flushed = system
        .footprint(&stored, &flush, &mut crate::route::TestRoot::new().exec())
        .expect("a footprint");
    assert!(flushed.reads.contains(&buffer("left")), "{flushed:?}");
    assert!(flushed.writes.contains(&buffer("left")), "{flushed:?}");
    assert!(flushed.writes.contains(&x), "{flushed:?}");
    let (ly, _) = step_from(&stored, &|transition| {
        transition.node() == Some("Both/left/L/Ly")
    });
    let loaded = system
        .footprint(&stored, &ly, &mut crate::route::TestRoot::new().exec())
        .expect("a footprint");
    assert!(loaded.reads.contains(&buffer("left")) && loaded.reads.contains(&y));
    // FR-229-AC-4's `tso` half: `Ly` and `Sy` are independent; `flush(left)`
    // and `Lx` are dependent through `mem(x)`.
    let footprint_of = |state: &ProtocolState<Tso>, node: &str| {
        let (step, _) = step_from(state, &|transition| transition.node() == Some(node));
        system
            .footprint(state, &step, &mut crate::route::TestRoot::new().exec())
            .expect("a footprint")
    };
    assert!(independent(
        &loaded,
        &footprint_of(&stored, "Both/right/R/Sy")
    ));
    let (_, both) = step_from(&stored, &|transition| {
        transition.node() == Some("Both/right/R/Sy")
    });
    let (flush_left, _) = step_from(&both, &|transition| {
        transition
            .memory_step()
            .is_some_and(|step| step.thread == branch("left"))
    });
    let flush_left = system
        .footprint(
            &both,
            &flush_left,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("a footprint");
    assert!(!independent(
        &flush_left,
        &footprint_of(&both, "Both/right/R/Lx")
    ));
    let claim = ClaimReads {
        locations: BTreeSet::from([x]),
        anchors: BTreeSet::new(),
    };
    assert!(!visible(&sx, &store, &claim));
    assert!(visible(&flush, &flushed, &claim));
    // The join's footprint names every branch buffer it waits for.
    let joinable = reachable(&system)
        .into_iter()
        .find_map(|state| {
            state
                .steps
                .iter()
                .find(|(transition, _)| transition.kind() == StepKind::Join)
                .map(|(transition, _)| (state.state.clone(), transition.clone()))
        })
        .expect("a join");
    let join = system
        .footprint(
            &joinable.0,
            &joinable.1,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("a footprint");
    assert!(join.enabling.contains(&buffer("left")) && join.enabling.contains(&buffer("right")));
}

/// ADR-027 FT-4 over `ProtocolSystem<Tso>` (ADR-025 MR-1): over `SB`, the
/// FIFO fixture, message passing and the `send` fixture under `tso`, every
/// pair of steps the footprints report independent commutes, and some
/// independent pairs hold a `flush`.
#[trace("TC-661", "TC-666")]
#[test]
fn every_independent_pair_of_tso_steps_commutes() {
    let fifo = format!(
        "parallel Both {{ branch left sequence L {{ {} {} {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        store("S1", "x", "StoreOne"),
        store("S2", "y", "StoreOne"),
        load("L3", "x", 3),
        load("Lx", "x", 2),
        load("Ly", "y", 1),
    );
    let (_, mp, _) = forbidden_litmus().remove(0);
    let units = [
        (sb_unit(&sb_run("", "release", "acquire")), "SB::Both"),
        (contracts() + &protocol("SB", &fifo), "SB::Both"),
        (contracts() + &protocol("SB", &mp), "SB::Main::Both"),
        (send_unit("at-most-once"), "SB::Both"),
        (send_unit("at-least-once"), "SB::Both"),
        (sb_unit(&fenced_sb("seq_cst", "acquire")), "SB::Both"),
        // A replicated role's event, `spawn` and `finish` beside the
        // `parallel`'s stores and flushes (ADR-027 RR-2, FT-1).
        (
            contracts()
                + &protocol_with(
                    "SB",
                    "role r each M::Core from cores max 1 lifetime workflow;",
                    &format!(
                        "sequence Main {{ event E by r as (e: Boolean) {{ e }}; {} }}",
                        sb_run("", "release", "acquire")
                    ),
                )
                + NO_BOTH_ZERO,
            "SB::Main::Both",
        ),
    ];
    let mut paired_kinds = BTreeSet::new();
    for (body, parallel) in &units {
        let case = Case::new(body);
        let system = case
            .system(&[select(parallel, MemoryModelName::Tso)], Tso::default())
            .expect("builds");
        let reached = reachable(&system);
        let pairs = crate::protocol_footprint_support::commuting_pairs(&system, &reached);
        assert!(!pairs.is_empty(), "{body}");
        for (first, second) in pairs {
            if first != second {
                paired_kinds.extend([first, second]);
            }
        }
    }
    for kind in [StepKind::Memory, StepKind::Lose, StepKind::Duplicate] {
        assert!(
            paired_kinds.contains(&kind),
            "no independent pair with {kind:?}"
        );
    }
}

/// SR-12239 FND-001 (FR-225, ADR-025 MB-4; TC-670): the closure checker
/// re-expands under the request's bound. A `Holds` certificate from a run
/// under the default bound, checked under `max_store_buffer` 1, which cuts
/// stores, settles V-6 `MemoryBoundReached` with as many bound-limited
/// states as the engine's own run under 1 reports, never `proved`; checked
/// under the default it settles `proved`, the bound not reached.
#[trace("TC-670")]
#[test]
fn a_closure_certificate_closed_only_under_a_cutting_bound_is_not_proved() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        store("S1", "x", "StoreOne"),
        store("S2", "y", "StoreOne"),
        load("Lx", "x", 2),
        load("Ly", "y", 1),
    );
    let two = Case::new(&(contracts() + &protocol("SB", &run) + NO_BOTH_ZERO));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let holds = two.check(&tso, ModelCheckItem::DeadlockFreedom, None);
    assert!(
        matches!(holds, ModelCheckOutcome::Holds { .. }),
        "{holds:?}"
    );
    let source_stats = match &holds {
        ModelCheckOutcome::Holds { stats, .. } => *stats,
        other => panic!("expected original Holds source: {other:?}"),
    };
    let ModelCheckOutcome::Memory {
        cause: MemoryCause::BoundReached { states, .. },
        ..
    } = two.check(&tso, ModelCheckItem::DeadlockFreedom, Some(1))
    else {
        panic!("the engine cuts under 1");
    };
    let bound = |value| MemoryBound {
        member: MemoryBoundMember::MaxStoreBuffer,
        value,
    };
    let cancel = Cancel::new();
    let bounded = two.settle_holding_source(&tso, holds, Some(1), &mut output_owner, &cancel);
    let Some(fsl_replay::ModelCheckOutcomeView::Holds { certificate, stats }) =
        bounded.original_view()
    else {
        panic!("bounded settlement retains the original Holds source");
    };
    assert!(matches!(
        certificate,
        fsl_replay::ProofCertificate::Closure(_) | fsl_replay::ProofCertificate::Component(_)
    ));
    assert_eq!(*stats, source_stats);
    let cut = bounded.record();
    assert!(
        matches!(cut.value().native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::MemoryBoundReached {
                bound: actual_bound, states: actual_states,
            }) if *actual_bound == bound(1) && *actual_states == states
        ),
        "{cut:?}"
    );
    assert_eq!(
        cut.memory_bound(),
        Some(StatedMemoryBound {
            bound: bound(1),
            reached: true,
        })
    );
    let original = bounded
        .into_source()
        .expect("the original Holds certificate and statistics return from custody");
    let ModelCheckOutcome::Holds { certificate, stats } = &original else {
        panic!("source holder restores the same Holds variant: {original:?}");
    };
    assert!(matches!(
        certificate,
        fsl_replay::ProofCertificate::Closure(_) | fsl_replay::ProofCertificate::Component(_)
    ));
    assert_eq!(*stats, source_stats);
    let unbounded = two.settle_holding_source(&tso, original, None, &mut output_owner, &cancel);
    let proved = unbounded.record();
    assert_eq!(proved.label(), ResultLabel::Proved, "{proved:?}");
    assert_eq!(
        proved.memory_bound(),
        Some(StatedMemoryBound {
            bound: bound(4),
            reached: false,
        })
    );
}

/// FR-209-AC-4 (TC-654, ADR-025 MB-4): a run over an `on each`
/// protocol under `tso` where both the store buffer bound and the instance
/// bound limited a state, with no counterexample, settles
/// `MemoryBoundReached`; with the store buffer bound out of reach, the
/// same run settles `InstanceBoundReached`, including at a completed depth
/// horizon. A shallower horizon reached before either bound is ordinary
/// `BoundReached`.
#[trace("TC-654", "FR-209-AC-4")]
#[test]
fn the_memory_bound_settles_before_the_instance_bound() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        attempt("S1", "w", "Cell::set", "relaxed", "IsX, StoreOne"),
        attempt("S2", "w", "Cell::set", "relaxed", "IsY, StoreOne"),
        attempt("Lx", "c", "Core::read2", "relaxed", "ReadsX2, Read2"),
        attempt("Ly", "c", "Core::read1", "relaxed", "ReadsY1, Read1"),
    );
    let origin = contracts() + &protocol("SB", &run) + NO_BOTH_ZERO;
    let each = origin.replacen(
        " on origin {\n",
        " on each (x: M::Level) when (true) {\n",
        1,
    );
    assert_ne!(each, origin);
    let two = Case::new(&each);
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let both = two.check_bounded(
        &tso,
        ModelCheckItem::DeadlockFreedom,
        Some(1),
        None,
        Some(1),
    );
    let ModelCheckOutcome::Memory {
        cause: MemoryCause::BoundReached { bound, states },
        stats,
    } = &both
    else {
        panic!("{both:?}");
    };
    assert_eq!(bound.member, MemoryBoundMember::MaxStoreBuffer);
    assert_eq!(bound.value, 1);
    assert!(*states > 0);
    assert_eq!(*states, stats.bound_limited);
    assert!(stats.instance_limited > 0);
    let instances = two.check_bounded(&tso, ModelCheckItem::DeadlockFreedom, None, None, Some(1));
    let ModelCheckOutcome::Undecided {
        cause: UndecidedCause::InstanceBoundReached { bound, states },
        stats,
    } = &instances
    else {
        panic!("{instances:?}");
    };
    assert_eq!(bound.value, 1);
    assert!(*states > 0);
    assert_eq!(*states, stats.instance_limited);
    assert_eq!(stats.bound_limited, 0);

    let at_depth = |max_depth, max_live_instances| {
        check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: two.temporal_clock_selections(),
                subject: two.subject(&tso),
                item: ModelCheckItem::DeadlockFreedom,
                constraint: None,
                max_depth: Some(max_depth),
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: Some(max_live_instances),
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the depth-bounded protocol checks")
    };
    let horizon_only = at_depth(2, 4);
    assert!(
        matches!(
            horizon_only,
            ModelCheckOutcome::BoundReached { depth: 2, .. }
        ),
        "{horizon_only:?}"
    );
    assert_eq!(horizon_only.stats().depth, 2);
    assert_eq!(horizon_only.stats().instance_limited, 0);
    assert_eq!(horizon_only.stats().bound_limited, 0);

    let instance_and_horizon = at_depth(2, 1);
    let ModelCheckOutcome::Undecided {
        cause: UndecidedCause::InstanceBoundReached { bound, states },
        stats,
    } = &instance_and_horizon
    else {
        panic!("{instance_and_horizon:?}");
    };
    assert_eq!(bound.value, 1);
    assert!(*states > 0);
    assert_eq!(*states, stats.instance_limited);
    assert_eq!(stats.depth, 2);
    assert_eq!(stats.bound_limited, 0);

    let shallow = at_depth(0, 1);
    assert!(
        matches!(shallow, ModelCheckOutcome::BoundReached { depth: 0, .. }),
        "{shallow:?}"
    );
    assert_eq!(shallow.stats().depth, 0);
    assert_eq!(shallow.stats().instance_limited, 0);
    assert_eq!(shallow.stats().bound_limited, 0);

    let memory_record = two.settle(&tso, both, true, Some(1), &mut output_owner);
    assert!(
        matches!(
            memory_record.value().native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::MemoryBoundReached { .. })
        ),
        "{memory_record:?}"
    );
    assert!(memory_record.counterexample().is_none());
    for outcome in [instances, instance_and_horizon] {
        let record = two.settle(&tso, outcome, true, None, &mut output_owner);
        assert!(
            matches!(
                record.value().native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::InstanceBoundReached { .. })
            ),
            "{record:?}"
        );
        assert!(record.counterexample().is_none());
    }
    for outcome in [horizon_only, shallow] {
        let record = two.settle(&tso, outcome, true, None, &mut output_owner);
        assert!(
            matches!(
                record.value().native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::BoundReached { .. })
            ),
            "{record:?}"
        );
        assert!(record.counterexample().is_none());
    }
}

/// FR-225-AC-3 (TC-670 step 3): the SB counterexample remains visible under
/// `tso` at `max_store_buffer` 1, while `ra` at `max_messages` 1 settles
/// `MemoryBoundReached` because a second live message is cut.
#[trace("TC-670", "FR-225-AC-3")]
#[test]
fn ra_message_bound_is_a_request_member_and_settles_memory_bound_reached() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let sb = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    assert!(matches!(
        sb.claim(&tso, Some(1)),
        ModelCheckOutcome::Violated { .. }
    ));

    let ra = [select("SB::Both", MemoryModelName::Ra)];
    let outcome = sb.check_bounded(
        &ra,
        ModelCheckItem::Clause {
            clause: sb.checked.checked().temporal_clauses()[0].clause(),
            letters: sb.letters,
        },
        None,
        Some(1),
        None,
    );
    let ModelCheckOutcome::Memory {
        cause: MemoryCause::BoundReached { bound, states },
        ..
    } = &outcome
    else {
        panic!("{outcome:?}");
    };
    assert_eq!(
        *bound,
        MemoryBound {
            member: MemoryBoundMember::MaxMessages,
            value: 1,
        }
    );
    assert!(*states >= 1);
    let (bound, states) = (*bound, *states);
    let record = sb.settle_with_messages(&ra, outcome, false, None, Some(1), &mut output_owner);
    assert!(matches!(record.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::MemoryBoundReached {
            bound: actual_bound, states: actual_states,
        }) if *actual_bound == bound && *actual_states == states
    ));
    assert_eq!(
        record.memory_bound(),
        Some(StatedMemoryBound {
            bound,
            reached: true,
        })
    );
}

/// A candidate bound of 6 builds `SB`'s system (the initial classification
/// fits it) but stops a later expansion: `reachable` returns that
/// expansion's stop, FR-120's `resource_exhausted`/`insufficient-next-charge`
/// on `MaxCandidates`, the same refusal on one worker and on four, under
/// `tso` and `ra`.
#[trace("TC-668")]
#[test]
fn reachable_refuses_with_the_expansion_stop_on_any_worker_count() {
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let ra = [select("SB::Both", MemoryModelName::Ra)];
    let one = NonZeroUsize::new(1).expect("one is nonzero");
    let four = NonZeroUsize::new(4).expect("four is nonzero");
    let tso_system = case
        .system_within(&tso, Tso::default(), 6, 0)
        .expect("the bound fits construction");
    let ra_system = case
        .system_within(&ra, Ra::default(), 6, 0)
        .expect("the bound fits construction");
    let max_states = fsl_eval::simulation::ExplorationLimits::default().max_states;
    let root = TestRoot::new();
    let route = || root.exec();
    let refusals = [
        tso_system.reachable(one, max_states, &route).err(),
        tso_system.reachable(four, max_states, &route).err(),
        ra_system.reachable(one, max_states, &route).err(),
        ra_system.reachable(four, max_states, &route).err(),
    ];
    for refusal in refusals {
        let Some(ReachRefusal::Expansion(stop)) = refusal else {
            panic!("{refusal:?}");
        };
        assert_eq!(stop.limit(), Some(ExpansionLimit::MaxCandidates));
        assert_eq!(
            stop.catalog_code(),
            CatalogCode::new("resource_exhausted", "insufficient-next-charge")
        );
    }
    assert!(case
        .system(&tso, Tso::default())
        .expect("builds")
        .reachable(four, max_states, &route)
        .is_ok());
}

/// FR-902-AC-1, FR-902-AC-5 (TC-2542, TC-2544): under a `tso` selection, an
/// attempt writing two shared fields of its receiver is stepped as
/// program-order single-location accesses, and a `parallel` that joins `any`
/// merges its completed branches. Neither settles `WeakAccessShape`.
#[trace("TC-2542", "FR-902-AC-1", "FSpec-FR-741-AC-1")]
#[trace("TC-2544", "FR-902-AC-5", "FSpec-FR-741-AC-4")]
#[test]
fn multi_location_accesses_and_any_joins_are_stepped_under_tso() {
    let tso = [select("SB::Both", MemoryModelName::Tso)];
    let any = Case::new(&any_join_unit());
    let outcome = any.check(&tso, ModelCheckItem::DeadlockFreedom, None);
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        attempt("Bx", "w", "Cell::both", "", "BothX, BothOne"),
        attempt("Lx", "c", "Core::read2", "", "ReadsX2, Read2"),
        attempt("Lw", "c", "Core::read3", "", "ReadsX3, ReadW"),
    );
    let two = Case::new(&(contracts() + &protocol("SB", &run)));
    for model in [MemoryModelName::Tso, MemoryModelName::Ra] {
        let outcome = two.check(
            &[select("SB::Both", model)],
            ModelCheckItem::DeadlockFreedom,
            None,
        );
        assert!(
            matches!(outcome, ModelCheckOutcome::Holds { .. }),
            "{model:?}: {outcome:?}"
        );
    }
}

/// FR-902-AC-2: a two-location operation that reads and writes shared
/// fields is admitted as a locked transaction by both weak models.
#[trace("TC-2542", "FR-902-AC-2")]
#[test]
fn multi_location_read_modify_write_is_locked_under_tso_and_ra() {
    struct FieldsEqual;
    impl ModelLetters for FieldsEqual {
        crate::units::unguarded!();

        fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::units::Reads {
            crate::units::unread()
        }

        fn atom(
            &self,
            _atom: FormulaNodeId,
            instance: &ModelInstance,
            state: &ModelSimState,
            _exec: &mut EvalContext<'_>,
        ) -> Result<AtomReading, AtomStop> {
            Ok(
                if field(state, "cells", &instance.key, "v")
                    == field(state, "cells", &instance.key, "w")
                {
                    AtomReading::True
                } else {
                    AtomReading::False
                },
            )
        }
    }

    static FIELDS_EQUAL: FieldsEqual = FieldsEqual;
    let run = format!(
        "parallel Both {{ branch left sequence L {{ {} }} \
         branch right sequence R {{ {} {} }} }} join all [left, right];",
        attempt("Bx", "w", "Cell::both", "", "BothX, XWZeroBoth, BothOne"),
        attempt("Lx", "c", "Core::read2", "", "ReadsX2, Read2"),
        attempt("Lw", "c", "Core::read3", "", "ReadsX3, ReadW"),
    );
    let body = contracts()
        + &protocol("SB", &run)
        + "temporal FieldsEqual using t0 over (c: M::Cell) clock \"model-steps\" \
           on origin { always holds(c.v = c.w) }\n";
    let case = Case::with_letters(&body, &FIELDS_EQUAL);
    for model in [MemoryModelName::Tso, MemoryModelName::Ra] {
        let outcome = case.claim(&[select("SB::Both", model)], None);
        assert!(
            matches!(outcome, ModelCheckOutcome::Holds { .. }),
            "{model:?}: {outcome:?}"
        );
    }
}

/// FR-902-AC-3 (TC-2543): an `event` reader of a shared location under a
/// `tso` selection reads it as a relaxed load in its own step, so the item
/// explores instead of settling `WeakAccessShape`.
#[trace("TC-2543", "FR-902-AC-3", "FSpec-FR-741-AC-3")]
#[test]
fn a_reader_of_a_shared_location_loads_relaxed_under_tso() {
    const SEEN: &str = "event Seen by c as (s: Boolean) { s and k.v >= 0 };";
    let read_x = Case::over_object(
        &object_unit("Cell", &sb_with_event(SEEN), "{ d }"),
        "cells",
        "x",
        false,
    );
    let outcome = read_x.check(
        &[select("SB::Both", MemoryModelName::Tso)],
        ModelCheckItem::DeadlockFreedom,
        None,
    );
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
}
