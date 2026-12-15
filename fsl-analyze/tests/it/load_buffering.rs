// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-226-AC-1 (TC-671 step 1): EN-1's pre-check warns of the
//! load-buffering shapes of a `parallel` resolved to `ra` in the item's
//! terminal record, and of nothing else.

use filament_semantic_value::memory::MemoryModelName::{self, Ra, Sc, Tso};
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
use fsl_eval::simulation::protocol::MemorySelection;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay::settle::TerminalRecordCrossCheck;
use fsl_replay::{
    Execution, InconclusiveCause, MemoryCause, ModelCheckItem, ModelCheckOutcome, ModelCheckRecord,
    RecordWarning, ResultLabel, SettlementBasis, TerminalValue, Truth,
};
use ix_trace_rs::trace;

use crate::litmus::{attempt, contracts, protocol, NO_BOTH_ZERO, NO_BOTH_ZERO_BOUNDED};
use crate::weak_memory_support::{select, Case};

// Finite calibration grant for the native warning frontier alone. Strict
// package evaluation must cover the full queue of application alternatives.
const NATIVE_DIAGNOSTIC_WORK: u64 = 10_000_000_000_000;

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
    output_admission: &mut OutputAdmission,
) -> ModelCheckRecord<fsl_eval::simulation::protocol::ProtocolTransition> {
    let selection = selection(model);
    let outcome = case.claim(&selection, None);
    case.settle(&selection, outcome, false, None, output_admission)
}

fn warnings(
    body: &str,
    model: MemoryModelName,
    output_admission: &mut OutputAdmission,
) -> fsl_replay::RecordWarnings {
    record(
        &Case::with_three_cells(&unit(body)),
        model,
        output_admission,
    )
    .warnings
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
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let shape = format!("{} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
    let case = Case::with_three_cells(&unit(&shape));
    let accesses = case.accesses(&selection(Ra));
    let transition = |node: &str| {
        let attempt = accesses.attempt(node).expect("a weak attempt");
        assert_eq!(attempt.instances.len(), 1, "{node}");
        attempt.instances[0].transition.clone()
    };
    let warned = record(&case, Ra, &mut output_admission);
    assert_native_warnings(
        &warned.warnings,
        &[RecordWarning::LoadBufferingShape {
            load: transition("Both/t/T/Lx"),
            store: transition("Both/t/T/Sy"),
        }],
        &mut output_admission,
    );
    assert_eq!(warned.warnings[0].code(), "memory.load-buffering-shape");

    // The warning is no member of the record's value: the item settles as
    // the engine's outcome says, a closed-scope proof, and
    // as the same shape with the load made `acquire` (no warning) does.
    let selection = selection(Ra);
    let outcome = case.claim(&selection, None);
    assert!(
        matches!(outcome, fsl_replay::ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
    let settled = case.settle(&selection, outcome, false, None, &mut output_admission);
    assert_native_warnings(&settled.warnings, &warned.warnings, &mut output_admission);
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
    let quiet = record(&quiet_case, Ra, &mut output_admission);
    assert!(quiet.warnings.is_empty(), "{:?}", quiet.warnings);
    match (warned.value.native_value(), quiet.value.native_value()) {
        (
            TerminalValue::Proved {
                basis,
                certification,
            },
            TerminalValue::Proved {
                basis: quiet_basis,
                certification: quiet_certification,
            },
        ) => {
            assert_eq!(basis, quiet_basis);
            assert_eq!(certification, quiet_certification);
        }
        _ => panic!("the warned and quiet closed-scope proofs must agree"),
    }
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
        assert!(
            warnings(&body, Ra, &mut output_admission).is_empty(),
            "{name}"
        );
    }
    // A release fence is no acquire: the shape stays.
    assert_eq!(
        warnings(&fence("release"), Ra, &mut output_admission).len(),
        1
    );

    for model in [Sc, Tso] {
        assert!(
            warnings(&shape, model, &mut output_admission).is_empty(),
            "{model:?}"
        );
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
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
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
        assert_eq!(
            warnings(&body, Ra, &mut output_admission).len(),
            expected,
            "{name}"
        );
    }
}

/// A pre-check that cannot classify a subject the run explored is an
/// internal fault: the item settles `failed`, with no value of the run
/// kept, instead of settling without the warnings it owes.
#[trace("TC-671")]
#[test]
fn a_pre_check_that_cannot_classify_the_subject_fails_the_item() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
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
    let ModelCheckOutcome::Memory {
        cause: MemoryCause::BoundReached { bound, states },
        stats,
    } = outcome
    else {
        panic!("the fixture must retain its exact fixed memory-bound outcome");
    };
    let settled = case.settle(
        &tso,
        ModelCheckOutcome::Memory {
            cause: MemoryCause::BoundReached { bound, states },
            stats,
        },
        true,
        Some(1),
        &mut output_admission,
    );
    assert!(matches!(
        settled.value,
        TerminalValue::Inconclusive(InconclusiveCause::MemoryBoundReached { .. })
    ));
    let failed = case.settle_naming(
        &tso,
        ModelCheckOutcome::Memory {
            cause: MemoryCause::BoundReached { bound, states },
            stats,
        },
        Some(1),
        "NoSuchProtocol",
        &mut output_admission,
    );
    assert!(matches!(failed.value.native_value(), TerminalValue::Failed));
    assert_eq!(failed.label, ResultLabel::Failed);
    assert_eq!(failed.execution, Execution::Failed);
    assert_eq!(failed.truth, Truth::Unavailable);
}

/// A `repeat` body runs at most `max` times: with `max 1` the load of the
/// only iteration cannot meet the store of another.
#[trace("TC-671")]
#[test]
fn a_repeat_body_runs_at_most_its_maximum() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let body = format!("{} {}", store("Sy", "Y"), load("Lx", "X", "relaxed"));
    let repeated = |max: u32| {
        format!(
            "repeat L by w visible () max {max} while {{ true }} sequence B {{ {body} }} exhausted sequence O {{ }}"
        )
    };
    assert!(warnings(&repeated(1), Ra, &mut output_admission).is_empty());
    assert_eq!(warnings(&repeated(2), Ra, &mut output_admission).len(), 1);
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
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    let shape = format!("{} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
    let case = Case::with_three_cells(&unit(&shape));
    for model in [Ra, Sc, Tso] {
        let settled = record(&case, model, &mut output_admission);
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
        let (terminal, settled) = fsl_replay::retain_model_terminal(
            settled,
            RequestIndex::new(0),
            BackendId::new("en-1"),
            &mut output_admission,
            |diagnostics| {
                assert!(
                    diagnostics.is_none(),
                    "legacy warning route has no diagnostic stream"
                );
                None::<fsl_replay::RecordedDiagnosticStream>
            },
        )
        .expect("a complete model settlement");
        assert!(
            matches!((terminal.value(), settled.value.native_value()), (TerminalValue::Proved { basis, certification }, TerminalValue::Proved { basis: native_basis, certification: native_certification }) if basis == native_basis && certification == native_certification)
        );
        let wire = OutcomeItem::wire_from_terminal_using(&terminal, &mut output_admission)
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
        assert!(
            matches!((with_cross_check.value(), settled.value.native_value()), (TerminalValue::Proved { basis, certification }, TerminalValue::Proved { basis: native_basis, certification: native_certification }) if basis == native_basis && certification == native_certification)
        );
        let combined =
            OutcomeItem::wire_from_terminal_using(&with_cross_check, &mut output_admission)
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

fn completed_shapes(
    terminal: fsl_replay::TerminalRecord,
    grant: &fsl_foundation::budget::DiagnosticGrant,
    applicable: bool,
    output_admission: &mut OutputAdmission,
) -> std::collections::BTreeSet<fsl_eval::simulation::protocol::LoadBufferingShape> {
    use fsl_eval::simulation::protocol::LoadBufferingShape;
    use fsl_foundation::budget::DiagnosticWarningStream;
    use fsl_replay::{
        BackendProviderSource, DiagnosticItemContext, DiagnosticReadContext, OutcomeItem,
        ReplayLimits, RequestIndex,
    };
    let facts = [DiagnosticItemContext {
        request_index: RequestIndex::new(0),
        applicable,
        disposition_settled: false,
    }];
    let context = DiagnosticReadContext {
        grant: Some(grant),
        items: &facts,
    };
    let shapes = if applicable {
        let stream = terminal
            .load_buffering_diagnostics()
            .expect("the real producer's stream reaches the original terminal");
        let DiagnosticWarningStream::Complete { warnings, .. } = stream.native() else {
            panic!("the actual Source/Bare native frontier must be Complete");
        };
        // Comparison copies run outside production, after its real stream is
        // owned by the terminal; these are not producer completion evidence.
        warnings
            .iter()
            .map(|warning| match warning {
                RecordWarning::LoadBufferingShape { load, store } => LoadBufferingShape {
                    load: load.clone(),
                    store: store.clone(),
                },
            })
            .collect()
    } else {
        // The finalizer already asserted the real non-RA H Complete/no-pair
        // result. Its inapplicable public field stays absent, as on the route.
        assert!(terminal.load_buffering_diagnostics().is_none());
        std::collections::BTreeSet::new()
    };
    let expected = terminal
        .load_buffering_diagnostics()
        .map(|stream| serde_json::to_value(stream).expect("the original Complete codec"));
    let mut provider = BackendProviderSource {
        backend_identity: "en-1".to_owned(),
        items: vec![terminal],
    };
    let read = fsl_replay::read_backend_provider_envelope_with_diagnostics(
        &provider,
        ReplayLimits::default(),
        &context,
    )
    .expect("the real contextual strict backend reader accepts the produced terminal");
    assert_eq!(read.len(), 1);
    let actual = read[0]
        .record()
        .load_buffering_diagnostics()
        .map(|stream| serde_json::to_value(stream).expect("the same admitted codec"));
    assert_eq!(actual, expected);
    drop(read);
    let mut terminal = provider.items.pop().expect("the same original terminal");
    let item = OutcomeItem::from_terminal_using(&mut terminal, output_admission)
        .expect("the original outcome projects under its request owner");
    let bytes =
        fsl_analyze::analyze::document::test_support_prove_item(&terminal, &item, output_admission)
            .expect("the actual produced terminal writes");
    if applicable {
        assert!(
            fsl_replay::read_outcome_document(&bytes).is_err(),
            "the diagnostic grant requires the original request context"
        );
    }
    let read = fsl_replay::read_outcome_document_with_diagnostics(
        &bytes,
        ReplayLimits::default(),
        &context,
    )
    .expect("the real contextual strict outcome reader accepts the produced record");
    assert_eq!(read.items().len(), 1);
    assert_eq!(
        read.items()[0].get("load_buffering_diagnostics"),
        expected.as_ref()
    );
    assert!(read.items()[0]["record"]
        .get("load_buffering_diagnostics")
        .is_none());
    shapes
}

/// The SAME original strict Bare intake, identity/equality supply and model
/// input stay alive around each caller. No Source fallback or second intake.
fn with_strict_package_input<Output>(
    case: &Case,
    run: impl FnOnce(&fsl_eval::simulation::model::PackageModelInput<'_>) -> Output,
) -> Output {
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    let emission = fsl_package::emit(
        case.checked(),
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("fixture package emits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &case.documents.packages,
        V2ReadLimits::fixture(),
    )
    .expect("strict package admission");
    let mut budget = V2ReadLimits::fixture().native_join_budget();
    let identities =
        fsl_package::identity_rows(&emission, &admitted, &mut budget).expect("identity supply");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, &mut budget).expect("equality supply");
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
    run(&input)
}

fn assert_source_and_package_shapes(
    case: &Case,
    model_name: MemoryModelName,
    expected: &[(&str, &str)],
    output_admission: &mut OutputAdmission,
) {
    use filament_exact::{Value, ValueType};
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_eval::simulation::protocol::{
        classify_package_accesses, Capacities, LoadBufferingShape, PackageProtocolProgram,
        ResolvedMemory,
    };

    let selected = selection(model_name);
    let subject = case.subject(&selected);
    let (source, source_grant, source_applicable) = case.diagnostic_terminal(
        || case.subject(&selected),
        NATIVE_DIAGNOSTIC_WORK,
        output_admission,
    );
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
        completed_shapes(source, &source_grant, source_applicable, output_admission),
        expected
    );

    with_strict_package_input(case, |input| {
        let mut package_subject = case.subject(&selected);
        package_subject.model.simulation.input = input.input();
        assert!(package_subject.model.simulation.source_package().is_none());
        let package_input = input.input();
        let program = PackageProtocolProgram::new(&package_input, "SB", &selected)
            .expect("package protocol program");
        let model =
            ModelSystem::new(package_subject.model.simulation.clone()).expect("package model");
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
        let package_accesses =
            classify_package_accesses(&model, &program, &over, false, &capacities)
                .expect("package enabled classification");
        assert_eq!(package_accesses.shared(), accesses.shared());
        let (package, package_grant, package_applicable) = case.diagnostic_terminal(
            || {
                let mut subject = case.subject(&selected);
                subject.model.simulation.input = input.input();
                let definition = subject
                    .model
                    .simulation
                    .input
                    .protocol_definition("SB")
                    .expect("the original strict Bare protocol definition");
                subject.memory = ResolvedMemory::resolve_definition(&definition, &selected)
                    .expect("the actual package memory selection");
                subject
            },
            NATIVE_DIAGNOSTIC_WORK,
            output_admission,
        );
        assert_eq!(
            completed_shapes(
                package,
                &package_grant,
                package_applicable,
                output_admission
            ),
            expected
        );
    });
}

/// Nested branch threads start their own pending-load paths, while the
/// parent preserves its own pending load until its later store. The one
/// cell's distinct v/w fields need no receiver-selecting preconditions.
#[trace("FR-226-AC-5", "FR-226-AC-15", "FSpec-FR-439-AC-13")]
#[test]
fn load_buffering_keeps_parent_and_sibling_thread_paths_separate() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let lx = |node| attempt(node, "c", "Core::read1", "relaxed", "Read1");
    let sy = |node| attempt(node, "w", "Cell::setw", "relaxed", "FlagOne");
    let nested = format!(
        "parallel Inner {{ branch a {} branch b {} }} join all [a, b];",
        sy("ChildSy"),
        lx("ChildLx"),
    );
    let body = format!("{} {nested} {}", lx("Lx"), sy("Sy"));
    let case = thread_case(&body);
    assert_source_and_package_shapes(&case, Ra, &[("Lx", "Sy")], &mut output_admission);
    let parent_without_later_store = format!("{} {nested}", lx("Lx"));
    let case = thread_case(&parent_without_later_store);
    assert_source_and_package_shapes(&case, Ra, &[], &mut output_admission);
    let case = thread_case(&nested);
    assert_source_and_package_shapes(&case, Ra, &[], &mut output_admission);
}

/// Subject warnings survive disagreement while the primary evidence is
/// re-settled by the existing cross-check table.
#[trace("FR-226-AC-6", "FR-290-AC-16", "FR-621-AC-37")]
#[test]
fn load_buffering_warnings_survive_cross_check_disagreement() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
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
    let refuted = record(&case, Ra, &mut output_admission);
    assert!(matches!(
        refuted.value.native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(refuted.basis, SettlementBasis::DecisiveCounterexample);
    assert!(refuted.counterexample.is_some());

    let outcome = case.check_bounded(
        &selected,
        ModelCheckItem::DeadlockFreedom,
        None,
        Some(1),
        None,
    );
    let inconclusive = case.settle_with_messages(
        &selected,
        outcome,
        true,
        None,
        Some(1),
        &mut output_admission,
    );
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
        let terminal =
            fsl_replay::model_terminal(settled, RequestIndex::new(9), BackendId::new("en-1"))
                .unwrap();
        let expected_warnings = terminal.warnings().collect::<Vec<_>>();
        let disagreed = terminal
            .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                tool: "z3".to_owned(),
                verdict: CrossCheckVerdict::Proved,
            }))
            .expect("the disagreement table has a row");
        assert!(
            matches!(disagreed.value(), TerminalValue::Inconclusive(InconclusiveCause::CrossCheckDisagreement { tool, primary: actual_primary, cross_check }) if tool == "z3" && *actual_primary == primary && *cross_check == CrossCheckVerdict::Proved)
        );
        assert_eq!(disagreed.request_index(), RequestIndex::new(9));
        assert_eq!(disagreed.backend(), Some(&BackendId::new("en-1")));
        assert!(disagreed.replay_result().is_none());
        assert!(disagreed.cross_check().is_none());
        let actual_warnings = disagreed.warnings().collect::<Vec<_>>();
        assert_eq!(actual_warnings.len(), expected_warnings.len());
        for (actual, expected) in actual_warnings.iter().zip(&expected_warnings) {
            assert!(actual
                .equal_using(expected, &mut output_admission)
                .expect("the original request admits warning parity"));
        }
        let wire =
            OutcomeItem::wire_from_terminal_using(&disagreed, &mut output_admission).unwrap();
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

    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let shape = format!("{} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
    let case = Case::with_three_cells(&unit(&shape));
    let settled = record(&case, Ra, &mut output_admission);
    let [warning] = &*settled.warnings else {
        panic!("one real subject warning");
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
    let mut candidates = vec![
        (Vec::new(), None),
        (vec![warning.clone()], None),
        (vec![warning.clone(), warning.clone()], Some(warning_bytes)),
    ];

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
    candidates.push((vec![grown_load_receiver], Some(1)));
    let mut grown_store_receiver = warning.clone();
    let RecordWarning::LoadBufferingShape { store, .. } = &mut grown_store_receiver;
    grow_receiver(store);
    candidates.push((vec![grown_store_receiver], Some(1)));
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
    candidates.push((vec![grown_load_argument], Some(1)));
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
    candidates.push((vec![grown_store_arguments], Some(extra)));

    let mut held = settled;
    for (index, (warnings, extra)) in candidates.into_iter().enumerate() {
        held.warnings = warnings.into();
        let (terminal, original) = fsl_replay::retain_model_terminal(
            held,
            RequestIndex::new(0),
            BackendId::new("en-1"),
            &mut output_admission,
            |diagnostics| {
                assert!(
                    diagnostics.is_none(),
                    "this legacy warning route has no diagnostic stream"
                );
                None::<fsl_replay::RecordedDiagnosticStream>
            },
        )
        .expect("the same original settlement retains its native fields");
        held = original;
        let source = BackendProviderSource {
            backend_identity: "en-1".to_owned(),
            items: vec![terminal],
        };
        match extra {
            None => {
                let accepted = read_backend_provider_envelope(&source, limits)
                    .expect("warning-only below or exact bound");
                assert_eq!(accepted.len(), 1);
                match (accepted[0].record().value(), held.value.native_value()) {
                    (
                        TerminalValue::Proved {
                            basis,
                            certification,
                        },
                        TerminalValue::Proved {
                            basis: expected_basis,
                            certification: expected_certification,
                        },
                    ) => {
                        assert_eq!(basis, expected_basis);
                        assert_eq!(certification, expected_certification);
                    }
                    _ => panic!("the authentic closed-scope proof must survive the envelope"),
                }
                assert_eq!(
                    accepted[0].record().warnings().count(),
                    usize::from(index == 1)
                );
            }
            Some(extra) => {
                let refusal = read_backend_provider_envelope(&source, limits)
                    .expect_err("oversized warnings yield no complete or partial envelope");
                assert_eq!(
                    refusal,
                    ProofResultRefusal::BoundExceeded(BoundExceeded {
                        bound: u64::try_from(at).unwrap(),
                        actual: u128::try_from(at + extra).unwrap(),
                    })
                );
            }
        }
    }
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

fn rmw_unit(body: &str) -> String {
    let rules = "pre RmwX using v on M::Cell::both { self.id = 0 }\n\
        pre RmwY using v on M::Cell::both { self.id = 1 }\n\
        pre RmwZ using v on M::Cell::both { self.id = 2 }\n\
        post Keep using v on M::Cell::both { self.v = pre(self.v) and self.w = 1 }\n\
        post Write using v on M::Cell::both { self.v != pre(self.v) and self.w = 1 }\n\
        post Either using v on M::Cell::both { (self.v = pre(self.v) or self.v - pre(self.v) = 1) and self.w = 1 }\n";
    let run = format!(
        "parallel Both {{ branch t sequence T {{ {body} }} \
         branch s sequence S {{ {} {} {} }} }} join all [t, s];",
        store("BackingSx", "X"),
        store("BackingSy", "Y"),
        store("BackingSz", "Z"),
    );
    contracts() + rules + &protocol("SB", &run) + NO_BOTH_ZERO
}

fn rmw(node: &str, cell: &str, ordering: &str, post: &str) -> String {
    attempt(
        node,
        "w",
        "Cell::both",
        ordering,
        &format!("Rmw{cell}, {post}"),
    )
}

/// Effective no-write applications use read ordering, with local changes
/// excluded from the shared-write decision, on both input routes.
#[trace("FR-226-AC-4", "FSpec-FR-439-AC-12")]
#[test]
#[ignore = "QSL-4351: post-alpha weak-memory and native-scope qualification remains deferred"]
fn load_buffering_uses_no_write_rmw_loads_and_their_read_barriers() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    for ordering in ["relaxed", "release", "", "acquire", "acq_rel", "seq_cst"] {
        let acquires = matches!(ordering, "acquire" | "acq_rel" | "seq_cst");
        let body = format!("{} {}", rmw("F", "X", ordering, "Keep"), store("Sy", "Y"));
        let case = Case::with_three_cells(&rmw_unit(&body));
        let expected = if acquires {
            &[][..]
        } else {
            &[("F", "Sy")][..]
        };
        assert_source_and_package_shapes(&case, Ra, expected, &mut output_admission);

        let body = format!(
            "{} {} {}",
            load("Lx", "X", "relaxed"),
            rmw("F", "Z", ordering, "Keep"),
            store("Sy", "Y")
        );
        let case = Case::with_three_cells(&rmw_unit(&body));
        let expected = if acquires {
            &[][..]
        } else {
            &[("Lx", "Sy"), ("F", "Sy")][..]
        };
        assert_source_and_package_shapes(&case, Ra, expected, &mut output_admission);
    }
}

/// Actual writing RMWs retain atomic execution; they are neither warning
/// endpoints nor the warning's acquire-load barrier.
#[trace("FR-226-AC-4", "FSpec-FR-439-AC-12")]
#[test]
#[ignore = "QSL-4351: post-alpha weak-memory and native-scope qualification remains deferred"]
fn load_buffering_distinguishes_writing_and_mixed_rmw_successors() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    use filament_checked::model::protocol::AccessClass;
    use fsl_eval::simulation::protocol::InstanceAccess;

    let lx = load("Lx", "X", "relaxed");
    let sy = store("Sy", "Y");
    let no_shapes: &[(&str, &str)] = &[];
    let cases = [
        (
            format!("{} {sy}", rmw("W", "X", "relaxed", "Write")),
            "W",
            no_shapes,
        ),
        (
            format!("{lx} {}", rmw("W", "Y", "relaxed", "Write")),
            "W",
            no_shapes,
        ),
        (
            format!("{lx} {} {sy}", rmw("W", "Z", "acquire", "Write")),
            "W",
            &[("Lx", "Sy")],
        ),
        (
            format!("{} {sy}", rmw("R", "X", "relaxed", "Either")),
            "R",
            &[("R", "Sy")],
        ),
        (
            format!("{lx} {} {sy}", rmw("R", "Z", "acquire", "Either")),
            "R",
            &[("Lx", "Sy")],
        ),
        (
            format!("{} {}", rmw("F", "X", "relaxed", "Keep"), store("Sx", "X")),
            "F",
            no_shapes,
        ),
    ];
    for (body, node, expected) in cases {
        let case = Case::with_three_cells(&rmw_unit(&body));
        let accesses = case.accesses(&selection(Ra));
        let attempt = accesses
            .attempt(&format!("Both/t/T/{node}"))
            .expect("the RMW fixture attempt");
        let [instance] = attempt.instances.as_slice() else {
            panic!("one selected RMW receiver");
        };
        assert!(
            matches!(
                &instance.access,
                InstanceAccess::Access {
                    class: AccessClass::Rmw,
                    ..
                }
            ),
            "{node} has a read/write footprint before its application effects"
        );
        assert_source_and_package_shapes(&case, Ra, expected, &mut output_admission);
    }
    let body = format!("{} {sy}", rmw("F", "X", "relaxed", "Keep"));
    let case = Case::with_three_cells(&rmw_unit(&body));
    for model in [Sc, Tso] {
        assert_source_and_package_shapes(&case, model, &[], &mut output_admission);
    }
}

/// A local post-state change does not make the unchanged shared RMW a
/// write: the real RA execution records a read and allocates no message.
#[trace("FR-226-AC-4", "FR-229-AC-3", "FSpec-FR-435-AC-5")]
#[test]
#[ignore = "QSL-4351: post-alpha weak-memory and native-scope qualification remains deferred"]
fn a_no_write_rmw_load_can_change_a_local_field_without_writing_shared_memory() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    use filament_semantic_value::protocol::AccessOrdering;
    use fsl_eval::simulation::protocol::{Ra as RaMemory, StepKind};
    use fsl_eval::simulation::TransitionSystem;

    let body = format!("{} {}", rmw("F", "X", "acq_rel", "Keep"), store("Sy", "Y"));
    let case = Case::with_three_cells(&rmw_unit(&body));
    let system = case
        .system(&selection(Ra), RaMemory::default())
        .expect("RA system");
    let initial = system.try_initial().expect("initial states").remove(0);
    let forked = system
        .successors(&initial)
        .expect("fork expansion")
        .successors
        .into_iter()
        .find_map(|(step, next)| (step.kind() == StepKind::Fork).then_some(next))
        .expect("the outer fork");
    let (step, after) = system
        .successors(&forked)
        .expect("application expansion")
        .successors
        .into_iter()
        .find(|(step, _)| {
            step.node() == Some("Both/t/T/F")
                && step.memory_choice().and_then(|choice| choice.read_depth) == Some(0)
        })
        .expect("the no-write RMW is enabled");
    assert_eq!(crate::litmus::field(forked.model(), "cells", "x", "v"), 0);
    assert_eq!(crate::litmus::field(after.model(), "cells", "x", "v"), 0);
    assert_eq!(crate::litmus::field(forked.model(), "cells", "x", "w"), 0);
    assert_eq!(crate::litmus::field(after.model(), "cells", "x", "w"), 1);
    let choice = step.memory_choice().expect("a real memory choice");
    assert_eq!((choice.read_depth, choice.slot_depth), (Some(0), None));
    let access = step.access().expect("the effective access");
    assert!(access.reads);
    assert!(!access.writes);
    assert_eq!(access.ordering, Some(AccessOrdering::Acquire));
    let accesses = case.accesses(&selection(Ra));
    let cell = accesses.cell(&access.location).expect("the shared x cell");
    assert_eq!(forked.memory().values(cell).len(), 1);
    assert_eq!(after.memory().values(cell).len(), 1);
    assert_source_and_package_shapes(&case, Ra, &[], &mut output_admission);
}

/// A writer's reserved potential backing is not enabled sharing evidence.
#[trace("FR-226-AC-4", "FR-226-AC-15", "FR-220-AC-11", "FSpec-FR-439-AC-12")]
#[test]
fn load_buffering_does_not_promote_disabled_writer_backing_to_sharing() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    use fsl_eval::simulation::model::Cell;
    use fsl_eval::simulation::protocol::{Ra as RaMemory, StepKind};
    use fsl_eval::simulation::TransitionSystem;

    let run = format!(
        "parallel Both {{ branch t sequence T {{ {} {} }} \
         branch s sequence S {{ {} }} }} join all [t, s];",
        load("Lx", "X", "relaxed"),
        store("Sy", "Y"),
        attempt("Disabled", "w", "Cell::set", "relaxed", "Never, StoreOne"),
    );
    let unit = contracts()
        + "pre Never using v on M::Cell::set { false }\n"
        + &protocol("SB", &run)
        + NO_BOTH_ZERO;
    let case = Case::with_three_cells(&unit);
    let selected = selection(Ra);
    assert!(case.accesses(&selected).shared().is_empty());
    let system = case
        .system(&selected, RaMemory::default())
        .expect("potential backing builds");
    let initial = system.try_initial().expect("initial states").remove(0);
    let forked = system
        .successors(&initial)
        .expect("fork expansion")
        .successors
        .into_iter()
        .find_map(|(step, next)| (step.kind() == StepKind::Fork).then_some(next))
        .expect("the outer fork");
    for key in ["x", "y"] {
        let cell = Cell {
            population: crate::litmus::key("cells"),
            key: key.to_owned(),
            field: crate::litmus::key("Cell/v"),
            name: "v".to_owned(),
        };
        assert_eq!(
            forked.memory().values(&cell).len(),
            1,
            "{key} has reserved potential backing"
        );
    }
    assert_source_and_package_shapes(&case, Ra, &[], &mut output_admission);
}

/// True operation preconditions do not enable an application rejected by
/// its attempt predicate, on either input route.
#[trace("FR-220-AC-11", "FR-226-AC-4")]
#[test]
#[ignore = "QSL-4351: post-alpha weak-memory and native-scope qualification remains deferred"]
fn load_buffering_attempt_constraints_decide_enabled_sharing() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    for admitted in [true, false] {
        let writer = |node, cell| {
            store(node, cell).replace("{ true }", if admitted { "{ true }" } else { "{ false }" })
        };
        let run = format!(
            "parallel Both {{ branch t sequence T {{ {} {} }} \
             branch s sequence S {{ {} {} }} }} join all [t, s];",
            load("Lx", "X", "relaxed"),
            store("Sy", "Y"),
            writer("OtherSx", "X"),
            writer("OtherSy", "Y"),
        );
        let source = contracts() + &protocol("SB", &run) + NO_BOTH_ZERO;
        let case = Case::with_three_cells(&source);
        let accesses = case.accesses(&selection(Ra));
        assert_eq!(accesses.shared().is_empty(), !admitted);
        for node in ["Both/s/S/OtherSx", "Both/s/S/OtherSy"] {
            assert_eq!(
                accesses.attempt(node).unwrap().instances.is_empty(),
                !admitted
            );
        }
        let expected = if admitted {
            &[("Lx", "Sy")][..]
        } else {
            &[][..]
        };
        assert_source_and_package_shapes(&case, Ra, expected, &mut output_admission);
    }
}

/// A rejected real no-write acquire application cannot clear a pending
/// load; the over reference is supplied through its declared population.
#[trace("FR-220-AC-11", "FR-226-AC-4")]
#[test]
#[ignore = "QSL-4351: post-alpha weak-memory and native-scope qualification remains deferred"]
fn load_buffering_rejects_acquire_applications_before_their_effects() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    use filament_checked::model::protocol::AccessClass;
    use fsl_eval::simulation::protocol::InstanceAccess;

    acquire_application_cases(|admitted, case, expected| {
        let accesses = case.accesses(&selection(Ra));
        let instances = &accesses.attempt("Both/t/T/F").unwrap().instances;
        if admitted {
            let [instance] = instances.as_slice() else {
                panic!("one real RMW receiver");
            };
            assert!(matches!(
                &instance.access,
                InstanceAccess::Access {
                    class: AccessClass::Rmw,
                    ..
                }
            ));
        } else {
            assert!(instances.is_empty());
        }
        assert_source_and_package_shapes(case, Ra, expected, &mut output_admission);
    });
}

/// This TC-671 fixture keeps the backing store to Z last. Its footprint determines
/// whether the intervening no-write RMW is an acquire load on shared storage.
#[trace("FR-226-AC-12", "FSpec-FR-439-AC-12")]
#[test]
fn source_acquire_application_clears_pending_only_when_admitted() {
    use fsl_foundation::budget::DiagnosticWarningStream;

    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let selected = selection(Ra);
    acquire_application_cases(|_, case, expected| {
        let (terminal, _, applicable) = case.diagnostic_terminal_with_limits(
            || case.subject(&selected),
            1_000_000_000_000,
            1_073_741_824,
            &mut output_admission,
        );
        assert!(applicable);
        let stream = terminal
            .load_buffering_diagnostics()
            .expect("RA diagnostics");
        let DiagnosticWarningStream::Complete { warnings, .. } = stream.native() else {
            panic!("the source diagnostic frontier must complete");
        };
        let accesses = case.accesses(&selected);
        let transition = |node: &str| {
            let attempt = accesses.attempt(&format!("Both/t/T/{node}")).unwrap();
            let [instance] = attempt.instances.as_slice() else {
                panic!("one enabled application of {node}");
            };
            instance.transition.clone()
        };
        let expected: Vec<_> = expected
            .iter()
            .map(|(load, store)| RecordWarning::LoadBufferingShape {
                load: transition(load),
                store: transition(store),
            })
            .collect();
        assert_native_warnings(warnings, &expected, &mut output_admission);
    });
}

fn acquire_application_cases(mut check: impl FnMut(bool, &Case, &[(&str, &str)])) {
    for admitted in [true, false] {
        let predicate = if admitted {
            "{ k.r2 = 3 }"
        } else {
            "{ k.r2 = 0 }"
        };
        let read = rmw("F", "Z", "acquire", "Keep").replace("{ true }", predicate);
        let body = format!("{} {read} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
        let case = Case::with_three_cells(&rmw_unit(&body));
        let expected = if admitted {
            &[][..]
        } else {
            &[("Lx", "Sy")][..]
        };
        check(admitted, &case, expected);
    }
}

/// Actual Analyze settlement retains its native incomplete field inline even
/// after the model/system owner drops; its main verdict and outcome were ready
/// before H. This is a real produced stream, not a supplied codec fixture.
#[trace("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-82")]
#[test]
fn scoped_native_settlement_keeps_original_budget_stop_and_main_fields_after_late_cancel() {
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::protocol::LoadBufferingDiagnostics;

    let body = format!("{} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
    let case = Case::with_three_cells(&unit(&body));
    let selected = selection(Ra);
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let mut execute = |retained_bytes: u64| {
        let certificate = fsl_analyze::model_check::protocol_certificate_request(
            case.subject(&selected),
            case.temporal_clock_selections(),
            ModelCheckItem::DeadlockFreedom,
            None,
            None,
            None,
            None,
        )
        .expect("actual original protocol certificate identity");
        let cancel = Cancel::new();
        let grant = native_stream_test_grant(retained_bytes);
        let owner = grant.budget(&cancel);
        let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
        let (record, outcome, previous, output) = case.scoped_diagnostic_record(
            case.subject(&selected),
            certificate,
            &cancel,
            &diagnostics,
            &mut output_admission,
        );
        assert!(previous.is_none());
        assert!(
            matches!(outcome, Some(Ok(_))),
            "main outcome is prepared before H"
        );
        let terminal = record
            .terminal_holder()
            .expect("actual supported native terminal");
        let stream = terminal
            .load_buffering_diagnostics()
            .expect("actual RA native stream");
        if retained_bytes == 0 {
            assert!(!stream.is_complete());
            assert_reservation_denied(stream.budget_stop());
            assert!(stream.warnings().is_empty());
            assert!(stream.point().is_none());
            assert_eq!(stream.usage().work_units, 0);
            assert_eq!(stream.usage().retained_bytes, 0);
            assert!(!stream.has_later_preparation_stop());
            assert!(output.is_none(), "denied retention yields no token");
        } else {
            assert!(matches!(output, Some(Ok(_))));
            assert!(
                stream.is_complete(),
                "incomplete settlement, usage={:?}, budget_stop={:?}",
                stream.usage(),
                stream.budget_stop()
            );
            assert_eq!(
                stream.warnings().len(),
                1,
                "same actually enabled load/store shape"
            );
        }
        owner.cancel(CancelCause::Requested);
        if retained_bytes == 0 {
            assert_reservation_denied(stream.budget_stop());
        }
        assert_eq!(
            cancel.tripped(),
            None,
            "diagnostic cancellation has no main-verdict authority"
        );
        // The operational owner/system drop while original native record and
        // pre-H outcome remain. No new native Box/point/cause was projected.
        drop(diagnostics);
        drop(owner);
        let fsl_analyze::analyze::AnalysisSettlement::Terminal(terminal) = record.settlement else {
            panic!("the actual native run settles one terminal");
        };
        let mut original_stream = None;
        let terminal = terminal
            .try_map_load_buffering_diagnostics(|original| {
                original_stream = original;
                Ok::<_, (Option<_>, ())>(None::<fsl_replay::RecordedDiagnosticStream>)
            })
            .expect("moving the original stream does not refuse or allocate");
        (
            terminal,
            original_stream
                .expect("the actual native stream stays owned after its operational owner drops"),
            outcome,
        )
    };
    let (zero, zero_stream, zero_outcome) = execute(0);
    let (complete, _, complete_outcome) = execute(268_435_456);
    for terminal in [&zero, &complete] {
        assert_eq!(
            terminal.request_index(),
            fsl_foundation::RequestIndex::new(0)
        );
        assert_eq!(
            terminal.backend().map(fsl_foundation::BackendId::as_str),
            Some("en-1")
        );
        assert!(matches!(
            terminal.value(),
            TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 0 })
        ));
        assert!(terminal.cross_check().is_none());
        assert!(terminal.replay_result().is_none());
        assert!(terminal.protocol_analysis_key().is_none());
        assert!(terminal.protocol_analysis_root().is_none());
        assert!(terminal.diagnostic().is_none());
        assert!(terminal.exact_certificate().is_none());
        assert!(terminal.exact_certificate_document().is_none());
        assert!(terminal.exact_counterpart_document().is_none());
        assert!(terminal.disposition_detail().is_none());
        assert!(!terminal.settled_by_disposition());
        assert!(terminal.diagnostic_detail().is_none());
    }
    let zero_outcome = zero_outcome
        .expect("the actual zero-grant prepared item")
        .expect("main spelling precedes H");
    let complete_outcome = complete_outcome
        .expect("the actual complete-grant prepared item")
        .expect("main spelling precedes H");
    for item in [&zero_outcome, &complete_outcome] {
        assert_eq!(item.result(), fsl_replay::ItemLabel::Inconclusive);
        assert_eq!(
            item.category(),
            filament_semantic_value::catalog::Category::Inconclusive
        );
        assert_eq!(item.request_index(), fsl_foundation::RequestIndex::new(0));
        assert_eq!(item.certification(), None);
        assert_eq!(item.clause(), None);
        assert!(item.load_buffering_diagnostics().is_none());
    }
    assert_eq!(
        serde_json::to_value(&zero_outcome).expect("the original pre-H outcome DTO"),
        serde_json::to_value(&complete_outcome).expect("the original pre-H outcome DTO"),
        "supplemental complete public DTO parity follows independent native main-field assertions"
    );
    assert!(!zero_stream.is_complete());
}

/// Real scoped Analyze settlement produces the native Incomplete field. Its
/// original fixed budget stop moves through all three existing result owners
/// and the contextual strict readers after diagnostic owners have dropped.
#[trace(
    "FR-226-AC-13",
    "FR-226-AC-16",
    "FSpec-FR-331-AC-80",
    "FSpec-FR-331-AC-81",
    "FSpec-FR-331-AC-82"
)]
#[test]
fn scoped_native_incomplete_reaches_recorded_terminal_and_prepared_outcome_without_replacement() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let body = format!("{} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
    let case = Case::with_three_cells(&unit(&body));
    let selected = selection(Ra);
    assert_scoped_native_incomplete(&case, || case.subject(&selected), &mut output_admission);
    with_strict_package_input(&case, |input| {
        assert_scoped_native_incomplete(
            &case,
            || {
                let mut subject = case.subject(&selected);
                subject.model.simulation.input = input.input();
                assert!(subject.model.simulation.source_package().is_none());
                let definition = subject
                    .model
                    .simulation
                    .input
                    .protocol_definition("SB")
                    .expect("the original strict Bare protocol definition");
                subject.memory =
                    fsl_eval::simulation::protocol::ResolvedMemory::resolve_definition(
                        &definition,
                        &selected,
                    )
                    .expect("the actual strict Bare memory selection");
                subject
            },
            &mut output_admission,
        );
    });
}

fn assert_reservation_denied(stop: Option<&fsl_foundation::budget::BudgetStop>) {
    let Some(fsl_foundation::budget::BudgetStop::Limit(limit)) = stop else {
        panic!("expected the stream reservation denial, got {stop:?}");
    };
    assert_eq!(
        limit.setting(),
        fsl_foundation::Setting::AnalysisRetainedBytes
    );
    assert_eq!(limit.configured_bound(), 0);
    assert_eq!(
        limit.actual(),
        u128::from(fsl_replay::DiagnosticStreamReservation::retained_bytes())
    );
}

/// Same actual native finalizer, holder moves and readers for each original
/// Source/Bare subject. Only the original subject constructor is lent here.
fn assert_scoped_native_incomplete<'scope>(
    case: &'scope Case,
    mut subject: impl FnMut() -> fsl_eval::model_subject::ProtocolSubject<'scope>,
    output_admission: &mut OutputAdmission,
) {
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::protocol::LoadBufferingDiagnostics;
    use fsl_foundation::budget::{DiagnosticStop, DiagnosticWarningStream};
    use fsl_replay::{
        BackendProviderSource, DiagnosticItemContext, DiagnosticReadContext, ReplayLimits,
        RequestIndex,
    };

    let certificate = fsl_analyze::model_check::protocol_certificate_request(
        subject(),
        case.temporal_clock_selections(),
        ModelCheckItem::DeadlockFreedom,
        None,
        None,
        None,
        None,
    )
    .expect("actual original request/certificate identity");
    let cancel = Cancel::new();
    let _polls = cancel.count_charges();
    let grant = native_stream_test_grant(0);
    let owner = grant.budget(&cancel);
    let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
    let (record, outcome, previous, output) = case.scoped_diagnostic_record(
        subject(),
        certificate,
        &cancel,
        &diagnostics,
        output_admission,
    );
    let settled_charges = cancel.charges();
    assert!(previous.is_none(), "no legacy collector ran");
    assert!(output.is_none(), "denied retention yields no token");
    let prepared = outcome
        .expect("actual supported main outcome")
        .expect("main spelling completes before diagnostic H");
    let main = serde_json::to_value(&prepared).expect("original prepared main fields");
    let raw = record
        .terminal_holder()
        .expect("actual native terminal")
        .load_buffering_diagnostics()
        .expect("actual RA produced diagnostic field");
    assert!(!raw.is_complete());
    assert_reservation_denied(raw.budget_stop());
    assert!(raw.warnings().is_empty());
    assert!(raw.point().is_none());
    let usage = raw.usage();
    assert_eq!(usage.work_units, 0);
    assert_eq!(usage.retained_bytes, 0);
    owner.cancel(CancelCause::Requested);
    drop(diagnostics);
    drop(owner);

    assert!(record
        .protocol_check
        .as_ref()
        .expect("actual original EN-1 model record")
        .load_buffering_diagnostics
        .is_none());
    let native = fsl_analyze::analyze::try_project_native_protocol_record((
        record,
        Some(Ok(prepared)),
        previous,
        output,
    ))
    .unwrap_or_else(|_| panic!("actual original retained-byte stop has its preserving codec"));
    let (record, outcome, previous, output) =
        fsl_analyze::analyze::try_record_native_protocol_record(native)
            .unwrap_or_else(|_| panic!("actual fixed empty stop uses original inline storage"));
    assert!(previous.is_none());
    assert!(output.is_none(), "no new reservation or token reuse");
    let prepared = outcome
        .expect("same original main outcome")
        .expect("same original main spelling");
    let recorded = record
        .terminal_holder()
        .expect("same actual terminal")
        .load_buffering_diagnostics()
        .expect("real recorded Incomplete field");
    let DiagnosticWarningStream::Incomplete {
        warnings,
        cause,
        usage: actual,
    } = recorded.native()
    else {
        panic!("original diagnostic denial cannot become Complete");
    };
    assert!(warnings.is_empty());
    assert_eq!(*actual, usage);
    assert!(
        cause.is_fixed_storage(),
        "original zero-grant inline policy"
    );
    let Some(DiagnosticStop::Budget(stop)) = cause.native_stop() else {
        panic!("recording must preserve the original reservation denial");
    };
    assert_reservation_denied(Some(stop));
    assert!(std::ptr::eq(
        record
            .protocol_load_buffering_diagnostics()
            .expect("the original terminal diagnostic link resolves")
            .expect("the protocol retains its canonical stream"),
        recorded,
    ));
    let fsl_analyze::analyze::AnalysisSettlement::Terminal(terminal) = record.settlement else {
        panic!("the actual scoped checker settled a terminal");
    };
    let expected = serde_json::to_value(
        terminal
            .load_buffering_diagnostics()
            .expect("original produced Incomplete field reaches actual terminal"),
    )
    .expect("the original Recorded stream writer");
    let facts = [DiagnosticItemContext {
        request_index: RequestIndex::new(0),
        applicable: true,
        disposition_settled: false,
    }];
    let context = DiagnosticReadContext {
        grant: Some(&grant),
        items: &facts,
    };
    let mut provider = BackendProviderSource {
        backend_identity: "en-1".to_owned(),
        items: vec![terminal],
    };
    let read = fsl_replay::read_backend_provider_envelope_with_diagnostics(
        &provider,
        ReplayLimits::default(),
        &context,
    )
    .expect("actual contextual backend reader accepts original produced Incomplete");
    assert_eq!(read.len(), 1);
    assert_eq!(
        serde_json::to_value(read[0].record().load_buffering_diagnostics().unwrap()).unwrap(),
        expected
    );
    let terminal = provider.items.pop().expect("same owned original terminal");
    let (terminal, item, previous) =
        fsl_replay::move_load_buffering_diagnostics_to_outcome(terminal, prepared);
    assert!(previous.is_none());
    assert!(
        terminal.load_buffering_diagnostics().is_none(),
        "one move, no native cause clone"
    );
    let mut actual_main = serde_json::to_value(&item).expect("actual original outcome writer");
    let moved = actual_main
        .as_object_mut()
        .expect("actual item object")
        .remove("load_buffering_diagnostics")
        .expect("same produced stream moved to outcome");
    assert_eq!(moved, expected);
    assert_eq!(
        actual_main, main,
        "every independent main verdict/evidence/identity field stays unchanged"
    );
    let bytes =
        fsl_analyze::analyze::document::test_support_prove_item(&terminal, &item, output_admission)
            .expect("actual produced outcome writes");
    assert!(
        fsl_replay::read_outcome_document(&bytes).is_err(),
        "contextless read cannot admit diagnostic grant authority"
    );
    let read = fsl_replay::read_outcome_document_with_diagnostics(
        &bytes,
        ReplayLimits::default(),
        &context,
    )
    .expect("actual contextual strict outcome reader accepts original Incomplete");
    assert_eq!(read.items().len(), 1);
    let item = &read.items()[0];
    assert_eq!(item.get("load_buffering_diagnostics"), Some(&expected));
    assert!(item["record"].is_object());
    assert!(item["record"].get("load_buffering_diagnostics").is_none());
    assert_eq!(
        cancel.charges(),
        settled_charges,
        "consuming projection never polls the independently settled verdict"
    );
    assert_eq!(cancel.tripped(), None);
}

/// Only the diagnostic owner receives the positive work grant.
fn native_stream_test_grant(retained_bytes: u64) -> fsl_foundation::budget::DiagnosticGrant {
    use fsl_foundation::budget::DiagnosticGrant;
    DiagnosticGrant {
        retained_bytes,
        scalar_limits: filament_exact::ScalarLimits {
            integer_bits: 1_048_576,
            decimal_digits: 1_048_576,
            scale_expansion: 1_048_576,
            text_input_bytes: 16_777_216,
            text_scalars: 16_777_216,
            normalized_scalars: 16_777_216,
            unit_edges: 1_048_576,
            value_occurrences: 16_777_216,
            work_units: NATIVE_DIAGNOSTIC_WORK,
            result_units: 16_777_216,
            projection_bytes: 16_777_216,
        },
        max_candidates: 1_000_000,
    }
}

#[trace(
    "FR-226-AC-13",
    "FR-226-AC-16",
    "FSpec-FR-331-AC-79",
    "FSpec-FR-331-AC-80"
)]
#[test]
fn scoped_native_storage_refusal_keeps_actual_prefix_and_unused_token_for_one_consuming_retry() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let body = format!("{} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
    let case = Case::with_three_cells(&unit(&body));
    let selected = selection(Ra);
    assert_scoped_native_storage_token(&case, || case.subject(&selected), &mut output_admission);
    with_strict_package_input(&case, |input| {
        assert_scoped_native_storage_token(
            &case,
            || {
                let mut subject = case.subject(&selected);
                subject.model.simulation.input = input.input();
                assert!(subject.model.simulation.source_package().is_none());
                let definition = subject
                    .model
                    .simulation
                    .input
                    .protocol_definition("SB")
                    .expect("actual admitted package protocol");
                subject.memory =
                    fsl_eval::simulation::protocol::ResolvedMemory::resolve_definition(
                        &definition,
                        &selected,
                    )
                    .expect("original strict Bare memory selection");
                subject
            },
            &mut output_admission,
        );
    });
}

fn assert_scoped_native_storage_token<'scope>(
    case: &'scope Case,
    mut subject: impl FnMut() -> fsl_eval::model_subject::ProtocolSubject<'scope>,
    output_admission: &mut OutputAdmission,
) {
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::protocol::LoadBufferingDiagnostics;
    use fsl_foundation::budget::DiagnosticWarningStream;
    let source = subject().model.simulation.source_package().is_some();
    let certificate = fsl_analyze::model_check::protocol_certificate_request(
        subject(),
        case.temporal_clock_selections(),
        ModelCheckItem::DeadlockFreedom,
        None,
        None,
        None,
        None,
    )
    .expect("actual source/package certificate request");
    let cancel = Cancel::new();
    let _polls = cancel.count_charges();
    let grant = native_stream_test_grant(268_435_456);
    let owner = grant.budget(&cancel);
    let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
    let (record, outcome, previous, mut output) = case.scoped_diagnostic_record(
        subject(),
        certificate,
        &cancel,
        &diagnostics,
        output_admission,
    );
    assert!(previous.is_none());
    let original = record
        .terminal_holder()
        .expect("actual native terminal")
        .load_buffering_diagnostics()
        .expect("actual RA native stream");
    assert!(
        original.is_complete(),
        "incomplete storage fixture, source={source}, usage={:?}, budget_stop={:?}",
        original.usage(),
        original.budget_stop()
    );
    assert_eq!(
        original.warnings().len(),
        1,
        "same actually enabled load/store pair"
    );
    let usage = original.usage();
    // Comparison copies occur AFTER real production and are never treated as
    // producer completion or funded copy evidence, just as in completed_shapes.
    let endpoints = original.warnings().to_vec();
    let settled_charges = cancel.charges();
    // Deliberate adverse CALLER withholding of the real unused token. This is
    // not a claim that this successful actual producer omitted its reservation.
    let withheld = output.take();
    assert!(matches!(withheld, Some(Ok(_))));
    owner.cancel(CancelCause::Deadline);
    drop(diagnostics);
    drop(owner);
    let native = fsl_analyze::analyze::try_project_native_protocol_record((
        record, outcome, previous, output,
    ))
    .unwrap_or_else(|_| panic!("true completed native cause phase moves without work"));
    let mut refused = match fsl_analyze::analyze::try_record_native_protocol_record(native) {
        Err(original) => original,
        Ok(_) => panic!("a nonempty actual native stream cannot get free shared storage"),
    };
    assert!(refused.3.is_none());
    let original = refused
        .0
        .terminal_holder()
        .expect("same original native terminal")
        .load_buffering_diagnostics()
        .expect("same native stream survives storage refusal");
    let DiagnosticWarningStream::Complete {
        warnings,
        usage: actual,
    } = original
    else {
        panic!("storage refusal cannot replace the original native completion");
    };
    assert_eq!(warnings, &endpoints);
    assert_eq!(*actual, usage);
    assert_eq!(cancel.charges(), settled_charges);
    // Restore ONLY that same still-unused original token, by MOVE. No new
    // reservation/allowance/VM is invoked and no consumed token can be reused.
    refused.3 = withheld;
    let (mut record, outcome, previous, output) =
        fsl_analyze::analyze::try_record_native_protocol_record(refused)
            .unwrap_or_else(|_| panic!("same original reservation finishes once"));
    assert!(previous.is_none());
    assert!(output.is_none(), "the original token was consumed once");
    assert!(matches!(outcome, Some(Ok(_))));
    let recorded = record
        .terminal_holder()
        .expect("same recorded terminal")
        .load_buffering_diagnostics()
        .expect("actual original output owner");
    let DiagnosticWarningStream::Complete {
        warnings,
        usage: actual,
    } = recorded.native()
    else {
        panic!("same genuine native completion, no replacement stop");
    };
    assert_eq!(warnings, &endpoints);
    assert_eq!(*actual, usage);
    assert!(std::ptr::eq(
        record
            .protocol_load_buffering_diagnostics()
            .expect("the original terminal diagnostic link resolves")
            .expect("the protocol retains its canonical stream"),
        recorded,
    ));
    assert_eq!(cancel.charges(), settled_charges);
    assert_eq!(cancel.tripped(), None);
    // A terminal marker is a checked source link, not an absent stream.
    // Reuse this same retained record to make its link deliberately invalid.
    record.settlement =
        fsl_analyze::analyze::AnalysisSettlement::Disposed(fsl_analyze::analyze::Disposed {
            kind: fsl_analyze::analyze::DispositionKind::InvalidRequest,
            backend: None,
            diagnostic: None,
        });
    let missing = record
        .protocol_load_buffering_diagnostics()
        .expect_err("a terminal source marker without its owner is invalid");
    assert_eq!(missing.request_index, record.request_index);
}

/// Withhold the paid output token from actual work denials. Recording must
/// preserve the native diagnostic and allow one retry with that same token.
#[trace("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
#[test]
fn scoped_native_early_accounting_without_token_keeps_original_incomplete_and_main_record() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let body = format!("{} {}", load("Lx", "X", "relaxed"), store("Sy", "Y"));
    let case = Case::with_three_cells(&unit(&body));
    let selected = selection(Ra);
    assert_scoped_native_accounting_storage(
        &case,
        || case.subject(&selected),
        &mut output_admission,
    );
    with_strict_package_input(&case, |input| {
        assert_scoped_native_accounting_storage(
            &case,
            || {
                let mut subject = case.subject(&selected);
                subject.model.simulation.input = input.input();
                assert!(subject.model.simulation.source_package().is_none());
                let definition = subject
                    .model
                    .simulation
                    .input
                    .protocol_definition("SB")
                    .expect("actual admitted package protocol");
                subject.memory =
                    fsl_eval::simulation::protocol::ResolvedMemory::resolve_definition(
                        &definition,
                        &selected,
                    )
                    .expect("same original strict Bare memory selection");
                subject
            },
            &mut output_admission,
        );
    });
}

fn assert_scoped_native_accounting_storage<'scope>(
    case: &'scope Case,
    mut subject: impl FnMut() -> fsl_eval::model_subject::ProtocolSubject<'scope>,
    output_admission: &mut OutputAdmission,
) {
    // Same three-cell fixture as the funded storage control. Change only work.
    for work_units in [0, 1_000_000_000] {
        assert_work_denial(case, &mut subject, output_admission, work_units);
    }
}

fn assert_work_denial<'scope>(
    case: &'scope Case,
    subject: &mut impl FnMut() -> fsl_eval::model_subject::ProtocolSubject<'scope>,
    output_admission: &mut OutputAdmission,
    work_units: u64,
) {
    use filament_exact::{Cancel, CancelCause, ChargePoint, Integer, LimitKind};
    use fsl_eval::simulation::protocol::LoadBufferingDiagnostics;
    use fsl_foundation::budget::{BudgetStop, DiagnosticStop, DiagnosticWarningStream};
    let source = subject().model.simulation.source_package().is_some();
    let certificate = fsl_analyze::model_check::protocol_certificate_request(
        subject(),
        case.temporal_clock_selections(),
        ModelCheckItem::DeadlockFreedom,
        None,
        None,
        None,
        None,
    )
    .expect("actual original certificate request");
    let cancel = Cancel::new();
    let _polls = cancel.count_charges();
    let mut grant = native_stream_test_grant(268_435_456);
    grant.scalar_limits.work_units = work_units;
    let owner = grant.budget(&cancel);
    let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
    let (record, outcome, previous, output) = case.scoped_diagnostic_record(
        subject(),
        certificate,
        &cancel,
        &diagnostics,
        output_admission,
    );
    assert!(previous.is_none());
    let Some(Ok(withheld)) = output else {
        panic!("the producer reserves output before its first work charge");
    };
    assert!(!withheld.is_for_recording_observation());
    let before_main = serde_json::to_value(outcome.as_ref().unwrap().as_ref().unwrap())
        .expect("actual independently prepared main outcome");
    let original = record
        .terminal_holder()
        .expect("actual native terminal")
        .load_buffering_diagnostics()
        .expect("actual native RA field");
    let Some(BudgetStop::Accounting(accounting)) = original.budget_stop() else {
        panic!("actual first diagnostic work denial owns its Accounting record");
    };
    assert!(!original.is_complete());
    assert!(original.warnings().is_empty());
    assert!(original.point().is_none());
    let usage = original.usage();
    assert_eq!(usage, owner.usage());
    let next = accounting.next_charge.clone();
    let reservation = fsl_replay::DiagnosticStreamReservation::retained_bytes();
    if work_units == 0 {
        assert_eq!(usage.work_units, 0);
        assert_eq!(usage.retained_bytes, reservation);
        assert_eq!(next, Integer::from(1_u64));
    } else {
        let (consumed, retained, attempted) = if source {
            (996_989_820, 717_073, 3_790_598_u64)
        } else {
            (996_371_474, 785_496, 81_528_192_u64)
        };
        assert_eq!(usage.work_units, consumed);
        assert_eq!(usage.retained_bytes, retained);
        assert_eq!(next, Integer::from(attempted));
        assert!(next > Integer::from(work_units - usage.work_units));
    }
    let assert_original = |stop: &filament_exact::Incomplete| {
        assert_eq!(stop.limit_kind, LimitKind::WorkUnits);
        assert_eq!(stop.limit, work_units);
        assert_eq!(stop.consumed, usage.work_units);
        assert_eq!(stop.charge_point, ChargePoint::GraphEdge);
        assert_eq!(stop.next_charge, next);
    };
    assert_original(accounting);
    let settled_charges = cancel.charges();
    owner.cancel(CancelCause::Requested);
    drop(diagnostics);
    drop(owner);
    let native =
        fsl_analyze::analyze::try_project_native_protocol_record((record, outcome, previous, None))
            .unwrap_or_else(|_| panic!("original nonnegative Accounting record projects by move"));
    let mut native = match fsl_analyze::analyze::try_record_native_protocol_record(native) {
        Err(original) => original,
        Ok(_) => {
            panic!("Accounting must not be treated as universally fixed, allocation-free data")
        }
    };
    assert!(native.2.is_none());
    assert!(
        native.3.is_none(),
        "no new grant, reservation or output token"
    );
    assert!(native
        .0
        .protocol_check
        .as_ref()
        .unwrap()
        .load_buffering_diagnostics
        .is_none());
    let original = native
        .0
        .terminal_holder()
        .expect("same retained native terminal")
        .load_buffering_diagnostics()
        .expect("same canonical native stream on storage refusal");
    let DiagnosticWarningStream::Incomplete {
        cause,
        warnings,
        usage: actual,
    } = original
    else {
        panic!("original early work denial remains native Incomplete");
    };
    assert!(warnings.is_empty());
    assert_eq!(*actual, usage);
    assert!(
        !cause.is_fixed_storage(),
        "actual original owner policy for Accounting"
    );
    let Some(DiagnosticStop::Budget(BudgetStop::Accounting(accounting))) = cause.native_stop()
    else {
        panic!("same original typed Accounting cause, not a later storage/cancellation cause");
    };
    assert_original(accounting);
    assert_eq!(
        serde_json::to_value(native.1.as_ref().unwrap().as_ref().unwrap()).unwrap(),
        before_main
    );
    assert_eq!(cancel.charges(), settled_charges);
    native.3 = Some(Ok(withheld));
    let (record, outcome, previous, output) =
        fsl_analyze::analyze::try_record_native_protocol_record(native)
            .unwrap_or_else(|_| panic!("the original reservation admits this accounting stop"));
    assert!(previous.is_none());
    assert!(output.is_none(), "the reservation was consumed once");
    let recorded = record
        .protocol_load_buffering_diagnostics()
        .expect("the terminal link resolves")
        .expect("the same recorded diagnostic");
    let DiagnosticWarningStream::Incomplete {
        cause,
        warnings,
        usage: actual,
    } = recorded.native()
    else {
        panic!("retry must preserve the diagnostic stop");
    };
    assert!(warnings.is_empty());
    assert_eq!(*actual, usage);
    let Some(DiagnosticStop::Budget(BudgetStop::Accounting(accounting))) = cause.native_stop()
    else {
        panic!("retry must retain the original accounting cause");
    };
    assert_original(accounting);
    assert_eq!(
        serde_json::to_value(outcome.as_ref().unwrap().as_ref().unwrap()).unwrap(),
        before_main
    );
    assert_eq!(cancel.charges(), settled_charges);
    assert_eq!(cancel.tripped(), None);
}

/// Source-only: the original strict Reader has no protocol-reference body arm.
/// The same native reference expression is already reached by native_points_tests;
/// this control reaches it through the actual scoped constructor/finalizer/H.
#[trace("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
#[test]
fn scoped_native_raw_family_keeps_original_refusal_prefix_point_and_projection_error() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::protocol::LoadBufferingDiagnostics;
    use fsl_foundation::diagnostic::DiagnosticEvaluation;

    let body = format!(
        "{} {} check Refusing using v {{ refers() }};",
        load("Lx", "X", "relaxed"),
        store("Sy", "Y")
    );
    let source = unit(&body)
        + "function refers using v(): Boolean pure { protocol Named }\n"
        + &protocol("Named", "sequence N { check Ready using v { true }; }");
    let mut case = Case::protocol_profiled(&source, &crate::weak_memory_support::NoBothZero);
    case.documents = crate::litmus::Documents::with_cells(&["x", "y", "z"]);
    let selected = selection(Ra);
    let certificate = fsl_analyze::model_check::protocol_certificate_request(
        case.subject(&selected),
        case.temporal_clock_selections(),
        ModelCheckItem::DeadlockFreedom,
        None,
        None,
        None,
        None,
    )
    .expect("actual original Source/certificate subject");
    let cancel = Cancel::new();
    let _polls = cancel.count_charges();
    let grant = native_stream_test_grant(268_435_456);
    let owner = grant.budget(&cancel);
    let diagnostics = LoadBufferingDiagnostics::new(&owner, &grant);
    let (record, outcome, previous, output) = case.scoped_diagnostic_record(
        case.subject(&selected),
        certificate,
        &cancel,
        &diagnostics,
        &mut output_admission,
    );
    assert!(previous.is_none());
    let main = serde_json::to_value(
        outcome
            .as_ref()
            .expect("original main outcome")
            .as_ref()
            .expect("actual original main spelling precedes H"),
    )
    .expect("original independent outcome writer");
    let original = record
        .terminal_holder()
        .expect("actual original Source terminal")
        .load_buffering_diagnostics()
        .expect("actual produced native RA stream");
    assert!(!original.is_complete());
    let Some(DiagnosticEvaluation::FamilyRefused {
        cause,
        location: Some(_),
        ..
    }) = original.native_evaluation()
    else {
        panic!("the actually reached value protocol reference owns its original native refusal");
    };
    assert_eq!(cause.catalog_code().code(), "unknown_required_feature");
    assert_eq!(cause.catalog_code().cause(), "unsupported-feature");
    assert!(
        original.has_family_projection_failure(),
        "actual foreign owner has no controlled hook"
    );
    assert!(original.wire_projection_error().is_none());
    assert!(
        original.budget_stop().is_none(),
        "the semantic native refusal remains first"
    );
    assert!(
        original.point().is_some(),
        "actual final native selector and pre-H Where column"
    );
    // These comparison copies/serialization occur after native production;
    // none is claimed as producer funding, projection or completion evidence.
    let prefix = original.warnings().to_vec();
    let point =
        serde_json::to_value(original.point().unwrap()).expect("actual prepared point writer");
    let usage = original.usage();
    let had_output = output.is_some();
    let settled_charges = cancel.charges();
    owner.cancel(CancelCause::Deadline);
    drop(diagnostics);
    drop(owner);
    drop(case);
    let original = match fsl_analyze::analyze::try_project_native_protocol_record((
        record, outcome, previous, output,
    )) {
        Err(original) => original,
        Ok(_) => {
            panic!("opaque unavailable projection cannot publish a fabricated projected cause")
        }
    };
    assert!(original.2.is_none());
    assert_eq!(
        original.3.is_some(),
        had_output,
        "same unused output token, no conversion/reservation"
    );
    let stream = original
        .0
        .terminal_holder()
        .expect("same native terminal")
        .load_buffering_diagnostics()
        .expect("same raw native field");
    let Some(DiagnosticEvaluation::FamilyRefused {
        cause,
        location: Some(_),
        ..
    }) = stream.native_evaluation()
    else {
        panic!("same original boxed native cause after full owner drop and late cancellation");
    };
    assert_eq!(cause.catalog_code().code(), "unknown_required_feature");
    assert_eq!(cause.catalog_code().cause(), "unsupported-feature");
    assert!(stream.has_family_projection_failure());
    assert!(stream.wire_projection_error().is_none());
    assert!(stream.budget_stop().is_none());
    assert_eq!(stream.warnings(), prefix.as_slice());
    assert_eq!(
        serde_json::to_value(stream.point().unwrap()).unwrap(),
        point
    );
    assert_eq!(stream.usage(), usage);
    assert_eq!(
        serde_json::to_value(original.1.as_ref().unwrap().as_ref().unwrap()).unwrap(),
        main
    );
    assert_eq!(cancel.charges(), settled_charges);
    assert_eq!(cancel.tripped(), None);
}

fn assert_native_warnings(
    actual: &[RecordWarning],
    expected: &[RecordWarning],
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    use fsl_replay::{shared_wire::TransitionIdentity, RecordedWarningView};
    fn view(warning: &RecordWarning) -> RecordedWarningView<TransitionIdentity<'_>> {
        match warning {
            RecordWarning::LoadBufferingShape { load, store } => {
                RecordedWarningView::LoadBufferingShape {
                    load: TransitionIdentity::borrowed(load),
                    store: TransitionIdentity::borrowed(store),
                }
            }
        }
    }
    assert_eq!(actual.len(), expected.len());
    for (actual, expected) in actual.iter().zip(expected) {
        assert!(view(actual)
            .equal_using(&view(expected), output_owner)
            .expect("the same parent request admits native warning comparison"));
    }
}
