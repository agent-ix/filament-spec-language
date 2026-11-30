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
#[trace("FR-226-AC-6", "FSpec-FR-331-AC-31", "FSpec-FR-439-AC-9")]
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
            assert!(wire.get("warnings").is_none(), "{model:?}: {wire}");
            continue;
        }
        assert_eq!(wire["warnings"], serde_json::json!(expected));
        let read: Vec<RecordedWarning> =
            serde_json::from_value(wire["warnings"].clone()).expect("shared warning reader");
        assert_eq!(read.len(), 1);
        assert_eq!(serde_json::to_value(&read).unwrap(), wire["warnings"]);

        let with_cross_check = terminal
            .with_cross_check(fsl_replay::CrossCheckRun::Absent {
                tool: "z3".to_owned(),
            })
            .expect("an absent cross-check retains the settlement");
        assert_eq!(with_cross_check.value(), &settled.value);
        let combined = serde_json::to_value(OutcomeItem::from_terminal(&with_cross_check))
            .expect("combined warnings write");
        assert_eq!(
            combined["warnings"],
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

fn assert_source_and_package_shapes(
    case: &Case,
    model_name: MemoryModelName,
    expected: &[(&str, &str)],
) {
    use filament_exact::{Value, ValueType};
    use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
    use fsl_eval::simulation::protocol::{
        load_buffering_shapes, package_load_buffering_shapes, Capacities, LoadBufferingShape,
        PackageProtocolProgram,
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
        accesses
            .attempt(&format!("Both/t/T/{node}"))
            .expect("named branch attempt")
            .instances[0]
            .transition
            .clone()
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

    let emission = fsl_package::emit_checked(case.checked(), EmitLimits::fixture())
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
    let package = package_load_buffering_shapes(&model, &program, Some(&over), &capacities)
        .expect("package warning pre-check");
    assert_eq!(
        package
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>(),
        expected
    );
}

/// Effective no-write applications use read ordering, with local changes
/// excluded from the shared-write decision, on both input routes.
#[trace("FR-226-AC-4", "FSpec-FR-439-AC-12")]
#[test]
fn load_buffering_uses_no_write_rmw_loads_and_their_read_barriers() {
    for ordering in ["relaxed", "release", "", "acquire", "acq_rel", "seq_cst"] {
        let acquires = matches!(ordering, "acquire" | "acq_rel" | "seq_cst");
        let body = format!("{} {}", rmw("F", "X", ordering, "Keep"), store("Sy", "Y"));
        let case = Case::with_three_cells(&rmw_unit(&body));
        let expected = if acquires {
            &[][..]
        } else {
            &[("F", "Sy")][..]
        };
        assert_source_and_package_shapes(&case, Ra, expected);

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
        assert_source_and_package_shapes(&case, Ra, expected);
    }
}

/// Actual writing RMWs retain atomic execution; they are neither warning
/// endpoints nor the warning's acquire-load barrier.
#[trace("FR-226-AC-4", "FSpec-FR-439-AC-12")]
#[test]
fn load_buffering_distinguishes_writing_and_mixed_rmw_successors() {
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
        assert_source_and_package_shapes(&case, Ra, expected);
    }
    let body = format!("{} {sy}", rmw("F", "X", "relaxed", "Keep"));
    let case = Case::with_three_cells(&rmw_unit(&body));
    for model in [Sc, Tso] {
        assert_source_and_package_shapes(&case, model, &[]);
    }
}

/// Nested branch threads start their own pending-load paths, while the
/// parent preserves its own pending load until its later store.
#[trace("FR-226-AC-5", "FSpec-FR-439-AC-13")]
#[test]
fn load_buffering_keeps_parent_and_sibling_thread_paths_separate() {
    let nested = format!(
        "parallel Inner {{ branch a {} branch b {} }} join all [a, b];",
        store("ChildSy", "Y"),
        load("ChildLx", "X", "relaxed"),
    );
    let body = format!(
        "{} {nested} {}",
        load("Lx", "X", "relaxed"),
        store("Sy", "Y")
    );
    let case = Case::with_three_cells(&rmw_unit(&body));
    assert_source_and_package_shapes(&case, Ra, &[("Lx", "Sy")]);
    let parent_without_later_store = format!("{} {nested}", load("Lx", "X", "relaxed"));
    let case = Case::with_three_cells(&rmw_unit(&parent_without_later_store));
    assert_source_and_package_shapes(&case, Ra, &[]);
    let case = Case::with_three_cells(&rmw_unit(&nested));
    assert_source_and_package_shapes(&case, Ra, &[]);
}

/// A local post-state change does not make the unchanged shared RMW a
/// write: the real RA execution records a read and allocates no message.
#[trace("FR-226-AC-4", "FR-229-AC-3", "FSpec-FR-435-AC-5")]
#[test]
fn a_no_write_rmw_load_can_change_a_local_field_without_writing_shared_memory() {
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
}

/// A writer's reserved potential backing is not enabled sharing evidence.
#[trace("FR-226-AC-4", "FR-220-AC-11", "FSpec-FR-439-AC-12")]
#[test]
fn load_buffering_does_not_promote_disabled_writer_backing_to_sharing() {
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
    assert_source_and_package_shapes(&case, Ra, &[]);
}
