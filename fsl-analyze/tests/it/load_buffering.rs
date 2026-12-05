// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-226-AC-1 (TC-671 step 1): EN-1's pre-check warns of the
//! load-buffering shapes of a `parallel` resolved to `ra` in the item's
//! terminal record, and of nothing else.

use filament_semantic_value::memory::MemoryModelName::{self, Ra, Sc, Tso};
use fsl_eval::simulation::protocol::MemorySelection;
use fsl_replay::{
    Execution, InconclusiveCause, MemoryCause, ModelCheckItem, ModelCheckOutcome, ModelCheckRecord,
    RecordWarning, ResultLabel, SettlementBasis, TerminalValue, Truth,
};
use ix_trace_rs::trace;

use crate::litmus::{attempt, contracts, protocol, NO_BOTH_ZERO, NO_BOTH_ZERO_BOUNDED};
use crate::weak_memory_support::{select, Case};

/// The unit whose branch `t` is `t_body` and whose branch `s` stores `y`
/// then `x`.
fn unit(t_body: &str) -> String {
    let run = format!(
        "parallel Both {{ branch t sequence T {{ {t_body} }} \
         branch s sequence S {{ {} {} }} }} join all [t, s];",
        attempt("Sy2", "w", "Cell::set", "relaxed", "IsY, StoreTwo"),
        attempt("Sx2", "w", "Cell::set", "relaxed", "IsX, StoreOne"),
    );
    let temporal = if t_body.contains("await ") {
        NO_BOTH_ZERO_BOUNDED
    } else {
        NO_BOTH_ZERO
    };
    contracts() + &protocol("SB", &run) + temporal
}

fn load(node: &str, cell: &str, ordering: &str) -> String {
    attempt(
        node,
        "c",
        "Core::read1",
        ordering,
        &format!("Reads{cell}1, Read1"),
    )
}

fn store(node: &str, cell: &str) -> String {
    attempt(
        node,
        "w",
        "Cell::set",
        "relaxed",
        &format!("Is{cell}, StoreOne"),
    )
}

fn selection(model: MemoryModelName) -> [MemorySelection; 1] {
    [select("SB::Both", model)]
}

fn record(
    case: &Case,
    model: MemoryModelName,
) -> ModelCheckRecord<fsl_eval::simulation::protocol::ProtocolTransition> {
    let selection = selection(model);
    let outcome = case.claim(&selection, None);
    case.settle(&selection, &outcome, false, None)
}

fn warnings(body: &str, model: MemoryModelName) -> Vec<RecordWarning> {
    record(&Case::with_three_cells(&unit(body)), model).warnings
}

/// FR-226-AC-1: under `ra`, `t`'s relaxed load of `x` followed by its
/// relaxed store to `y`, both touched by `s`, puts one
/// `memory.load-buffering-shape` warning naming the two `t` attempts in the
/// record, whose other members equal those of the request settled without
/// it; an `acquire` load, an `acquire` fence between, a same-location
/// store, a load of a location only `t` accesses and a store to one report
/// none; neither does the same package under `sc` or `tso`.
#[trace("TC-671", "FR-226-AC-1")]
#[test]
fn a_relaxed_load_then_a_store_to_another_shared_location_warns_under_ra() {
    let shape = format!("{} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
    let case = Case::with_three_cells(&unit(&shape));
    let accesses = case.accesses(&selection(Ra));
    let transition = |node: &str| {
        let attempt = accesses.attempt(node).expect("a weak attempt");
        assert_eq!(attempt.instances.len(), 1, "{node}");
        attempt.instances[0].transition.clone()
    };
    let warned = record(&case, Ra);
    assert_eq!(
        warned.warnings,
        [RecordWarning::LoadBufferingShape {
            load: transition("Both/t/T/Lx"),
            store: transition("Both/t/T/Sy"),
        }]
    );
    assert_eq!(warned.warnings[0].code(), "memory.load-buffering-shape");

    // The warning is no member of the record's value: the item settles as
    // the engine's outcome says, a closed-scope proof, and
    // as the same shape with the load made `acquire` (no warning) does.
    let selection = selection(Ra);
    let outcome = case.claim(&selection, None);
    let settled = case.settle(&selection, &outcome, false, None);
    assert_eq!(settled.warnings, warned.warnings);
    assert!(
        matches!(outcome, fsl_replay::ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
    assert_eq!(settled.label, ResultLabel::Proved);
    assert_eq!(settled.basis, SettlementBasis::ClosedScope);
    assert!(
        matches!(settled.value, TerminalValue::Proved { .. }),
        "{:?}",
        settled.value
    );
    assert_eq!(settled.counterexample, None);
    assert!(settled.hints.is_empty());
    let obligation = case.obligation(&selection);

    let quiet_case = Case::with_three_cells(&unit(&format!(
        "{} {}",
        load("Lx", "X", "acquire"),
        store("Sy", "Y")
    )));
    let quiet = record(&quiet_case, Ra);
    assert!(quiet.warnings.is_empty(), "{:?}", quiet.warnings);
    assert_eq!(warned.value, quiet.value);
    assert_eq!(warned.label, quiet.label);
    assert_eq!(warned.basis, quiet.basis);
    assert_eq!(warned.execution, quiet.execution);
    assert_eq!(warned.truth, quiet.truth);
    assert_eq!(warned.depth, quiet.depth);
    assert_eq!(warned.limits, quiet.limits);
    assert_eq!(warned.counterexample, quiet.counterexample);
    assert_eq!(warned.hints, quiet.hints);
    assert_eq!(obligation, quiet_case.obligation(&selection));

    let fence = |ordering: &str| {
        format!(
            "{} fence F ordering {ordering}; {}",
            load("Lx", "X", "relaxed"),
            store("Sy", "Y")
        )
    };
    let none = [
        ("acquire fence", fence("acquire")),
        (
            "same location",
            format!("{} {}", load("Lx", "X", "relaxed"), store("Sx", "X")),
        ),
        (
            "load only t accesses",
            format!("{} {}", load("Lz", "Z", "relaxed"), store("Sy", "Y")),
        ),
        (
            "store only t accesses",
            format!("{} {}", load("Lx", "X", "relaxed"), store("Sz", "Z")),
        ),
    ];
    for (name, body) in none {
        assert!(warnings(&body, Ra).is_empty(), "{name}");
    }
    // A release fence is no acquire: the shape stays.
    assert_eq!(warnings(&fence("release"), Ra).len(), 1);

    for model in [Sc, Tso] {
        assert!(warnings(&shape, model).is_empty(), "{model:?}");
    }
}

/// The shapes along every path through a branch, not only a straight line
/// (FR-226 Behavior): a store or local access between does not stop a
/// pending load, an acquire fence in every case of a `choice` does, a
/// `repeat` that may run zero times does not, and a non-atomic load pends
/// like a relaxed one.
#[trace("TC-671")]
#[test]
fn the_shapes_follow_every_path_through_a_branch() {
    let lx = load("Lx", "X", "relaxed");
    let sy = store("Sy", "Y");
    let acquire_fences = "choice Pick by w visible () { \
        case yes when { true } fence F1 ordering acquire; \
        case no when { false } fence F2 ordering acquire; }";
    let one_fence = "choice Pick by w visible () { \
        case yes when { true } fence F1 ordering acquire; \
        case no when { false } sequence N { } }";
    let seq_cst_store = attempt("Sz", "w", "Cell::set", "seq_cst", "IsZ, StoreOne");
    let acquire_in_repeat = format!(
        "repeat L by w visible () max 2 while {{ false }} {} exhausted sequence O {{ }}",
        load("Lq", "Y", "acquire")
    );
    let awaiting = |after: &str, then: &str, timeout: &str| {
        format!(
            "await Wait after {after} using t0 clock \"model-steps\" within [0,1] \
             match event Seen by w as (seen: Boolean) {{ true }}; \
             then sequence T2 {{ {then} }} timeout sequence T3 {{ {timeout} }}"
        )
    };
    let acquire_y = load("Lq2", "Y", "acquire");
    let cases = [
        (
            "await then and timeout are alternatives",
            format!(
                "{} {}",
                load("Lw", "Z", "relaxed"),
                awaiting("Lw", &lx, &sy)
            ),
            0,
        ),
        (
            "await timeout keeps the load its then path clears",
            format!("{lx} {}", awaiting("Lx", &acquire_y, &sy)),
            1,
        ),
        (
            "every choice case fences",
            format!("{lx} {acquire_fences} {sy}"),
            0,
        ),
        (
            "one choice case fences",
            format!("{lx} {one_fence} {sy}"),
            1,
        ),
        (
            "a seq_cst store is no acquire",
            format!("{lx} {seq_cst_store} {sy}"),
            1,
        ),
        (
            "a repeat may run zero times",
            format!("{lx} {acquire_in_repeat} {sy}"),
            1,
        ),
        (
            "a non-atomic load",
            format!("{} {sy}", load("Lx", "X", "")),
            1,
        ),
    ];
    for (name, body, expected) in cases {
        assert_eq!(warnings(&body, Ra).len(), expected, "{name}");
    }
}

/// A pre-check that cannot classify a subject the run explored is an
/// internal fault: the item settles `failed`, with no value of the run
/// kept, instead of settling without the warnings it owes.
#[trace("TC-671")]
#[test]
fn a_pre_check_that_cannot_classify_the_subject_fails_the_item() {
    let shape = format!("{} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
    let case = Case::with_three_cells(&unit(&shape));
    let tso = selection(Tso);
    let outcome = case.check(&tso, ModelCheckItem::DeadlockFreedom, Some(1));
    assert!(
        matches!(
            outcome,
            ModelCheckOutcome::Memory {
                cause: MemoryCause::BoundReached { .. },
                ..
            }
        ),
        "{outcome:?}"
    );
    let settled = case.settle(&tso, &outcome, true, Some(1));
    assert!(matches!(
        settled.value,
        TerminalValue::Inconclusive(InconclusiveCause::MemoryBoundReached { .. })
    ));
    let failed = case.settle_naming(&tso, &outcome, Some(1), "NoSuchProtocol");
    assert_eq!(failed.value, TerminalValue::Failed);
    assert_eq!(failed.label, ResultLabel::Failed);
    assert_eq!(failed.execution, Execution::Failed);
    assert_eq!(failed.truth, Truth::Unavailable);
}

/// A `repeat` body runs at most `max` times: with `max 1` the load of the
/// only iteration cannot meet the store of another.
#[trace("TC-671")]
#[test]
fn a_repeat_body_runs_at_most_its_maximum() {
    let body = format!("{} {}", store("Sy", "Y"), load("Lx", "X", "relaxed"));
    let repeated = |max: u32| {
        format!(
            "repeat L by w visible () max {max} while {{ true }} sequence B {{ {body} }} exhausted sequence O {{ }}"
        )
    };
    assert!(warnings(&repeated(1), Ra).is_empty());
    assert_eq!(warnings(&repeated(2), Ra).len(), 1);
}

/// The terminal record and JSON preserve the producer's exact warning
/// identities; the shared reader enforces the closed warning shape.
#[trace(
    "FR-226-AC-6",
    "FSpec-FR-331-AC-31",
    "FSpec-FR-439-AC-9",
    "FR-621-AC-37"
)]
#[test]
fn load_buffering_warnings_survive_terminal_conversion_and_the_shared_reader() {
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay::shared_wire::TransitionIdentity;
    use fsl_replay::{OutcomeItem, RecordedWarning};

    let shape = format!("{} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
    let case = Case::with_three_cells(&unit(&shape));
    for model in [Ra, Sc, Tso] {
        let settled = record(&case, model);
        let expected = settled
            .warnings
            .iter()
            .map(|warning| match warning {
                RecordWarning::LoadBufferingShape { load, store } => serde_json::json!({
                    "code": "memory.load-buffering-shape",
                    "load": TransitionIdentity::borrowed(load),
                    "store": TransitionIdentity::borrowed(store)
                }),
            })
            .collect::<Vec<_>>();
        assert_eq!(expected.len(), usize::from(model == Ra), "{model:?}");
        let terminal = settled
            .to_terminal(RequestIndex::new(0), BackendId::new("en-1"))
            .expect("a complete model settlement");
        assert_eq!(terminal.value(), &settled.value);
        let wire = serde_json::to_value(OutcomeItem::from_terminal(&terminal))
            .expect("the terminal outcome writes");
        if model != Ra {
            assert!(
                wire["accounting"].get("warnings").is_none(),
                "{model:?}: {wire}"
            );
            continue;
        }
        assert_eq!(wire["accounting"]["warnings"], serde_json::json!(expected));
        let read: Vec<RecordedWarning> =
            serde_json::from_value(wire["accounting"]["warnings"].clone())
                .expect("shared warning reader");
        assert_eq!(read.len(), 1);
        assert_eq!(
            serde_json::to_value(&read).unwrap(),
            wire["accounting"]["warnings"]
        );

        let with_cross_check = terminal
            .with_cross_check(fsl_replay::CrossCheckRun::Absent {
                tool: "z3".to_owned(),
            })
            .expect("an absent cross-check retains the settlement");
        assert_eq!(with_cross_check.value(), &settled.value);
        let combined = serde_json::to_value(OutcomeItem::from_terminal(&with_cross_check))
            .expect("combined warnings write");
        assert_eq!(
            combined["accounting"]["warnings"],
            serde_json::json!([
                expected[0], {"code": "cross-check-absent", "tool": "z3"}
            ])
        );

        let good = expected[0].clone();
        let mut missing = good.clone();
        missing.as_object_mut().unwrap().remove("store");
        let mut extra = good.clone();
        extra["site"] = serde_json::json!("Lx");
        let mut malformed = good;
        malformed["load"] = serde_json::json!("Core::read1");
        for (name, bad) in [
            ("missing store", missing),
            ("unknown member", extra),
            ("malformed load", malformed),
        ] {
            assert!(
                serde_json::from_value::<RecordedWarning>(bad).is_err(),
                "{name} is refused"
            );
        }
    }
}

fn thread_case(body: &str) -> Case {
    let run = format!(
        "parallel Both {{ branch t sequence T {{ {body} }} \
         branch s sequence S {{ {} {} }} }} join all [t, s];",
        attempt("BackingSx", "w", "Cell::set", "relaxed", "StoreOne"),
        attempt("BackingSy", "w", "Cell::setw", "relaxed", "FlagOne"),
    );
    let mut case = Case::new(&(contracts() + &protocol("SB", &run) + NO_BOTH_ZERO));
    case.documents = crate::litmus::Documents::with_cells(&["x"]);
    case
}

fn assert_source_and_package_shapes(
    case: &Case,
    model_name: MemoryModelName,
    expected: &[(&str, &str)],
) {
    use filament_exact::{Value, ValueType};
    use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
    use fsl_eval::simulation::protocol::{
        classify_package_accesses, load_buffering_shapes, package_load_buffering_shapes,
        Capacities, LoadBufferingShape, PackageProtocolProgram,
    };
    use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let selected = selection(model_name);
    let subject = case.subject(&selected);
    let model = ModelSystem::new(subject.model.simulation.clone()).expect("source model");
    let protocol = case.checked().graph().protocol("SB").expect("SB");
    let source = load_buffering_shapes(
        &model,
        protocol,
        &subject.memory,
        &subject.over,
        &subject.capacities,
    )
    .expect("source warning pre-check");
    let accesses = case.accesses(&selected);
    let transition = |node: &str| {
        let attempt = accesses
            .attempt(&format!("Both/t/T/{node}"))
            .expect("named branch attempt");
        let [instance] = attempt.instances.as_slice() else {
            panic!("one receiver and argument vector for {node}");
        };
        instance.transition.clone()
    };
    let expected = expected
        .iter()
        .map(|(load, store)| LoadBufferingShape {
            load: transition(load),
            store: transition(store),
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(
        source
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>(),
        expected
    );

    let emission = fsl_package::emit_checked_for_fixture(case.checked(), EmitLimits::fixture())
        .expect("fixture package emits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &case.documents.packages,
        V2ReadLimits::fixture(),
    )
    .expect("strict package admission");
    let mut budget = V2ReadLimits::fixture().native_join_budget();
    let identities = emission
        .identity_rows(&admitted, &mut budget)
        .expect("identity supply");
    let equality = emission
        .equality_witness(&admitted, &mut budget)
        .expect("equality supply");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .expect("bare package supply");
    let input = PackageModelInput::of(
        &bare,
        &case.documents.packages,
        ModelNormalizationLimits::default(),
    )
    .expect("package model input");
    let mut package_subject = case.subject(&selected);
    package_subject.model.simulation.input = input.input();
    assert!(package_subject.model.simulation.source_package().is_none());
    let package_input = input.input();
    let program = PackageProtocolProgram::new(&package_input, "SB", &selected)
        .expect("package protocol program");
    let model = ModelSystem::new(package_subject.model.simulation.clone()).expect("package model");
    let ValueType::Reference(object_type) = &program.over_type else {
        panic!("the fixture has a reference over input");
    };
    let over = Value::Reference(
        model
            .written_reference(object_type.clone(), &subject.over)
            .expect("over reference"),
    );
    let capacities = Capacities::admit_input(&package_input, "SB", &subject.capacities)
        .expect("package capacities");
    let package_accesses = classify_package_accesses(&model, &program, &over, false, &capacities)
        .expect("package enabled classification");
    assert_eq!(package_accesses.shared(), accesses.shared());
    let package = package_load_buffering_shapes(&model, &program, Some(&over), &capacities)
        .expect("package warning pre-check");
    assert_eq!(
        package
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>(),
        expected
    );
}

/// Nested branch threads start their own pending-load paths, while the
/// parent preserves its own pending load until its later store. The one
/// cell's distinct v/w fields need no receiver-selecting preconditions.
#[trace("FR-226-AC-5", "FSpec-FR-439-AC-13")]
#[test]
fn load_buffering_keeps_parent_and_sibling_thread_paths_separate() {
    let lx = |node| attempt(node, "c", "Core::read1", "relaxed", "Read1");
    let sy = |node| attempt(node, "w", "Cell::setw", "relaxed", "FlagOne");
    let nested = format!(
        "parallel Inner {{ branch a {} branch b {} }} join all [a, b];",
        sy("ChildSy"),
        lx("ChildLx"),
    );
    let body = format!("{} {nested} {}", lx("Lx"), sy("Sy"));
    let case = thread_case(&body);
    assert_source_and_package_shapes(&case, Ra, &[("Lx", "Sy")]);
    let parent_without_later_store = format!("{} {nested}", lx("Lx"));
    let case = thread_case(&parent_without_later_store);
    assert_source_and_package_shapes(&case, Ra, &[]);
    let case = thread_case(&nested);
    assert_source_and_package_shapes(&case, Ra, &[]);
}

/// Subject warnings survive disagreement while the primary evidence is
/// re-settled by the existing cross-check table.
#[trace("FR-226-AC-6", "FR-290-AC-16", "FR-621-AC-37")]
#[test]
fn load_buffering_warnings_survive_cross_check_disagreement() {
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay::{CrossCheck, CrossCheckRun, CrossCheckVerdict, OutcomeItem};

    let run = format!(
        "parallel Both {{ branch t sequence T {{ {} {} }} \
         branch s sequence S {{ {} {} }} }} join all [t, s];",
        load("Lx", "X", "relaxed"),
        store("Sy", "Y"),
        attempt("OtherLy", "c", "Core::read2", "relaxed", "ReadsY2, Read2"),
        store("OtherSx", "X"),
    );
    let source = contracts() + &protocol("SB", &run) + NO_BOTH_ZERO;
    let case = Case::with_three_cells(&source);
    let selected = selection(Ra);
    let refuted = record(&case, Ra);
    assert_eq!(refuted.value, TerminalValue::Refuted);
    assert_eq!(refuted.basis, SettlementBasis::DecisiveCounterexample);
    assert!(refuted.counterexample.is_some());

    let outcome = case.check_bounded(
        &selected,
        ModelCheckItem::DeadlockFreedom,
        None,
        Some(1),
        None,
    );
    let inconclusive = case.settle_with_messages(&selected, &outcome, true, None, Some(1));
    assert!(matches!(
        inconclusive.value,
        TerminalValue::Inconclusive(InconclusiveCause::MemoryBoundReached { .. })
    ));
    assert_eq!(inconclusive.basis, SettlementBasis::Unsettled);
    assert!(inconclusive.counterexample.is_none());
    for (settled, primary) in [
        (refuted, CrossCheckVerdict::Refuted),
        (inconclusive, CrossCheckVerdict::Inconclusive),
    ] {
        assert!(!settled.warnings.is_empty());
        let terminal = settled
            .to_terminal(RequestIndex::new(9), BackendId::new("en-1"))
            .unwrap();
        let expected_warnings = terminal.warnings().collect::<Vec<_>>();
        let disagreed = terminal
            .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                tool: "z3".to_owned(),
                verdict: CrossCheckVerdict::Proved,
            }))
            .expect("the disagreement table has a row");
        assert_eq!(
            disagreed.value(),
            &TerminalValue::Inconclusive(InconclusiveCause::CrossCheckDisagreement {
                tool: "z3".to_owned(),
                primary,
                cross_check: CrossCheckVerdict::Proved,
            })
        );
        assert_eq!(disagreed.request_index(), RequestIndex::new(9));
        assert_eq!(disagreed.backend(), Some(&BackendId::new("en-1")));
        assert!(disagreed.replay_result().is_none());
        assert!(disagreed.cross_check().is_none());
        assert_eq!(disagreed.warnings().collect::<Vec<_>>(), expected_warnings);
        let wire = serde_json::to_value(OutcomeItem::from_terminal(&disagreed)).unwrap();
        assert_eq!(
            wire["accounting"]["warnings"],
            serde_json::to_value(expected_warnings).unwrap()
        );
        assert!(wire.get("basis").is_none());
        assert!(wire.get("counterexample").is_none());
    }
}

/// Warning count and both endpoint payloads participate in the reader's
/// structural byte bound before it clones any terminal records.
#[trace("FR-069-AC-4", "FR-226-AC-6")]
#[test]
fn load_buffering_warning_payloads_obey_the_envelope_input_bound() {
    use filament_semantic_value::model_transition::ModelTransition;
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay::{
        read_backend_provider_envelope, BackendProviderSource, BoundExceeded, ProofResultRefusal,
        RecordedWarning, ReplayLimits,
    };

    let shape = format!("{} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
    let case = Case::with_three_cells(&unit(&shape));
    let settled = record(&case, Ra);
    let [warning] = settled.warnings.as_slice() else {
        panic!("one real subject warning");
    };
    let source = |warnings| {
        let mut held = settled.clone();
        held.warnings = warnings;
        BackendProviderSource {
            backend_identity: "en-1".to_owned(),
            items: vec![held
                .to_terminal(RequestIndex::new(0), BackendId::new("en-1"))
                .unwrap()],
        }
    };
    let payload = |transition: &ModelTransition| {
        transition.operation().len()
            + transition.receiver().map_or(0, str::len)
            + std::mem::size_of_val(transition.arguments())
            + transition
                .arguments()
                .iter()
                .map(String::len)
                .sum::<usize>()
    };
    let RecordWarning::LoadBufferingShape { load, store } = warning;
    let base = "en-1".len() * 2
        + std::mem::size_of::<RequestIndex>()
        + std::mem::size_of::<TerminalValue>();
    let warning_bytes = std::mem::size_of::<RecordedWarning>() + payload(load) + payload(store);
    let at = base + warning_bytes;
    let limits = ReplayLimits::default().with_input_bytes(u64::try_from(at).unwrap());
    assert_eq!(
        read_backend_provider_envelope(&source(vec![]), limits)
            .unwrap()
            .len(),
        1,
        "warning-only below bound"
    );
    let accepted = read_backend_provider_envelope(&source(vec![warning.clone()]), limits)
        .expect("exact bound");
    assert_eq!(accepted.len(), 1);
    assert_eq!(accepted[0].record().value(), &settled.value);
    assert_eq!(accepted[0].record().warnings().count(), 1);
    let refuse = |warnings, extra: usize| {
        let result = read_backend_provider_envelope(&source(warnings), limits);
        assert_eq!(
            result,
            Err(ProofResultRefusal::BoundExceeded(BoundExceeded {
                bound: u64::try_from(at).unwrap(),
                actual: u128::try_from(at + extra).unwrap(),
            })),
            "oversized warnings yield no complete or partial envelope"
        );
    };
    refuse(vec![warning.clone(), warning.clone()], warning_bytes);

    let grow_reference = |text: &mut String| {
        let before = text.len();
        let mut value: serde_json::Value = serde_json::from_str(text).unwrap();
        let identity = value["identity"].as_str().expect("a reference identity");
        value["identity"] = serde_json::json!(format!("{identity}!"));
        *text = serde_json::to_string(&value).unwrap();
        assert_eq!(text.len(), before + 1);
    };
    let grow_receiver = |transition: &mut ModelTransition| {
        let mut receiver = transition.receiver().unwrap().to_owned();
        grow_reference(&mut receiver);
        *transition = ModelTransition::new(
            transition.operation().to_owned(),
            Some(receiver),
            transition.arguments().to_vec(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .unwrap();
    };
    let mut grown_load_receiver = warning.clone();
    let RecordWarning::LoadBufferingShape { load, .. } = &mut grown_load_receiver;
    grow_receiver(load);
    refuse(vec![grown_load_receiver], 1);
    let mut grown_store_receiver = warning.clone();
    let RecordWarning::LoadBufferingShape { store, .. } = &mut grown_store_receiver;
    grow_receiver(store);
    refuse(vec![grown_store_receiver], 1);
    let mut grown_load_argument = warning.clone();
    let RecordWarning::LoadBufferingShape { load, .. } = &mut grown_load_argument;
    let mut arguments = load.arguments().to_vec();
    grow_reference(&mut arguments[0]);
    *load = ModelTransition::new(
        load.operation().to_owned(),
        load.receiver().map(str::to_owned),
        arguments,
        filament_canonical::Limits::new(u64::MAX),
    )
    .unwrap();
    refuse(vec![grown_load_argument], 1);
    let mut grown_store_arguments = warning.clone();
    let RecordWarning::LoadBufferingShape { load, store } = &mut grown_store_arguments;
    let mut arguments = store.arguments().to_vec();
    arguments.push(load.arguments()[0].clone());
    *store = ModelTransition::new(
        store.operation().to_owned(),
        store.receiver().map(str::to_owned),
        arguments,
        filament_canonical::Limits::new(u64::MAX),
    )
    .unwrap();
    let extra = std::mem::size_of::<String>() + load.arguments()[0].len();
    refuse(vec![grown_store_arguments], extra);
}

#[trace(
    "FR-226-AC-13",
    "FSpec-FR-331-AC-78",
    "FSpec-FR-331-AC-79",
    "FSpec-FR-331-AC-83"
)]
#[test]
fn native_diagnostic_grant_and_usage_conform_to_the_delivered_shared_schema() {
    use filament_exact::{Cancel, Charge, ChargePoint, Integer, ScalarLimits};
    use fsl_foundation::budget::{DiagnosticGrant, DiagnosticUsage};

    let schema =
        crate::provider_schema_support::provider_definition("LoadBufferingDiagnosticGrant");
    let usage_schema = crate::provider_schema_support::provider_definition("DiagnosticUsage");
    for cap in [0, u64::MAX] {
        let grant = DiagnosticGrant {
            retained_bytes: cap,
            scalar_limits: ScalarLimits {
                integer_bits: cap,
                decimal_digits: cap,
                scale_expansion: cap,
                text_input_bytes: cap,
                text_scalars: cap,
                normalized_scalars: cap,
                unit_edges: cap,
                value_occurrences: cap,
                work_units: cap,
                result_units: cap,
                projection_bytes: cap,
            },
            max_candidates: cap,
        };
        let document = serde_json::to_value(grant).unwrap();
        crate::provider_schema_support::assert_valid(&schema, &document, "native diagnostic grant");
        assert_eq!(document["retained_bytes"], cap.to_string());
        assert_eq!(
            document["expansion_limits"]["max_candidates"],
            cap.to_string()
        );
        let scalars = document["scalar_limits"].as_object().unwrap();
        assert_eq!(scalars.len(), 11);
        assert_eq!(scalars["projection_bytes"], cap.to_string());
        assert!(scalars.values().all(|value| value == &cap.to_string()));
        assert_eq!(
            serde_json::from_value::<DiagnosticGrant>(document.clone()).unwrap(),
            grant
        );
        let mut malformed = document;
        malformed["scalar_limits"]["work_units"] = serde_json::json!(cap);
        assert!(!schema.is_valid(&malformed));
        assert!(serde_json::from_value::<DiagnosticGrant>(malformed).is_err());

        let owner = grant.budget(&Cancel::new());
        if cap > 0 {
            owner.retain(cap).expect("exact native retention charge");
            owner
                .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::from(cap)))
                .expect("exact native work charge");
        }
        let native_usage = owner.usage();
        assert_eq!(native_usage.work_units, cap);
        assert_eq!(native_usage.retained_bytes, cap);
        let written = serde_json::to_value(native_usage).unwrap();
        crate::provider_schema_support::assert_valid(
            &usage_schema,
            &written,
            "actual native diagnostic usage",
        );
        assert_eq!(
            serde_json::from_value::<DiagnosticUsage>(written.clone()).unwrap(),
            native_usage
        );
        let mut malformed = written;
        malformed["work_units"] = serde_json::json!(cap);
        assert!(!usage_schema.is_valid(&malformed));
        assert!(serde_json::from_value::<DiagnosticUsage>(malformed).is_err());
    }
}
